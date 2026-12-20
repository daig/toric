#![allow(
    clippy::many_single_char_names,
    clippy::too_many_lines,
    clippy::needless_pass_by_value
)]
use isl::Context;
use poly_eval::*;
use poly_geom::{AmbientSpace, Complex, Lattice, Rat, RatVec};
use poly_ir::*;

fn function(
    p: &mut Program,
    name: &str,
    params: Vec<ParamDecl>,
    args: Vec<ArgDecl>,
    ret_ty: Ty,
    body: Expr,
) {
    p.add_function(FuncDef {
        name: name.into(),
        params,
        param_constraints: vec![],
        geo_obligations: vec![],
        args,
        ret_ty,
        body,
        span: Span::default(),
    });
}
fn setup(dim: usize) -> (Program, SpaceId, LatticeId) {
    let mut p = Program::new();
    let space = AmbientSpace::euclidean(dim);
    let s = p.add_space("R", space.clone());
    let l = p.add_lattice("Z", s, Lattice::standard(space));
    (p, s, l)
}
fn box_dom(s: SpaceId, l: LatticeId, bounds: &[(i64, i64)]) -> DomExpr {
    DomExpr::PolyAtLattice {
        lattice: l,
        poly: PolyExpr::BoxClosed {
            space: s,
            bounds: bounds
                .iter()
                .map(|(a, b)| (Rat::from_int(*a), Rat::from_int(*b)))
                .collect(),
        },
    }
}
fn table_ty(dom: DomExpr, elem: Ty) -> Ty {
    Ty::Table {
        dom,
        elem: Box::new(elem),
        layout: LayoutHint::Affine,
    }
}
fn index(n: &str, var: &str, offset: &[i64]) -> Expr {
    Expr::new(ExprKind::Index {
        table: Box::new(Expr::var(n)),
        index: IndexExpr::shifted(var, RatVec::from_ints(offset)),
    })
}
fn coord(var: &str, axis: usize) -> Expr {
    Expr::new(ExprKind::LatticeCoord {
        var: var.into(),
        axis,
    })
}
fn table(v: Value) -> TableValue {
    let Value::Table(t) = v else {
        panic!("expected table")
    };
    t
}
fn complex(v: Value) -> Complex {
    let Value::Complex(c) = v else {
        panic!("expected complex")
    };
    c
}

#[test]
fn wavefront_and_cycle() {
    let (mut p, s, l) = setup(2);
    let grid = box_dom(s, l, &[(0, 5), (0, 5)]);
    let interior = box_dom(s, l, &[(1, 5), (1, 5)]);
    let boundary = DomExpr::Subtract(Box::new(grid.clone()), Box::new(interior.clone()));
    let average = Expr::binary(
        BinaryOp::Mul,
        Expr::float(0.5),
        Expr::binary(
            BinaryOp::Add,
            index("dp", "n", &[-1, 0]),
            index("dp", "n", &[0, -1]),
        ),
    );
    for (name, body) in [("dp", average), ("cycle", index("dp", "n", &[0, 0]))] {
        function(
            &mut p,
            name,
            vec![],
            vec![],
            table_ty(grid.clone(), Ty::Float),
            Expr::new(ExprKind::RecTable {
                name: "dp".into(),
                elem_ty: Box::new(Ty::Float),
                var: "n".into(),
                dom: Box::new(grid.clone()),
                arms: vec![
                    (boundary.clone(), Expr::float(1.0)),
                    (interior.clone(), body),
                ],
                layout: LayoutHint::Packed,
                schedule_hint: None,
            }),
        );
    }
    let ctx = Context::new();
    let t = table(eval_function(&ctx, &p, "dp", &[], &[]).unwrap());
    assert_eq!(t.len(), 36);
    assert!(t.entries.values().all(|v| *v == Value::Float(1.0)));
    assert!(
        matches!(eval_function(&ctx,&p,"cycle",&[],&[]),Err(EvalError::CyclicRecurrence(n)) if n=="dp")
    );
}

#[test]
fn triangle_and_polynomial_sums() {
    let (mut p, s, l) = setup(2);
    let tri = DomExpr::PolyAtLattice {
        lattice: l,
        poly: PolyExpr::DilateParam {
            poly: Box::new(PolyExpr::Vertices {
                space: s,
                vertices: vec![
                    RatVec::zeros(2),
                    RatVec::new(vec![Rat::new(1, 2), Rat::zero()]),
                    RatVec::new(vec![Rat::zero(), Rat::new(1, 2)]),
                ],
            }),
            param: "t".into(),
        },
    };
    let params = vec![ParamDecl::new("t")];
    function(
        &mut p,
        "card",
        params.clone(),
        vec![],
        Ty::Int,
        Expr::new(ExprKind::Card(tri.clone())),
    );
    let phase = Expr::binary(
        BinaryOp::Mul,
        Expr::float(std::f64::consts::TAU),
        Expr::binary(
            BinaryOp::Dot,
            Expr::new(ExprKind::IndexToVecR("n".into())),
            Expr::var("xi"),
        ),
    );
    function(
        &mut p,
        "transform",
        params,
        vec![ArgDecl::new("xi", Ty::VecR { space: s, dim: 2 })],
        Ty::Complex,
        Expr::new(ExprKind::ClosedSum {
            var: "n".into(),
            dom: tri,
            body: Box::new(Expr::unary(UnaryOp::ExpI, phase)),
        }),
    );
    let ctx = Context::new();
    let mut fast = Evaluator::new(&ctx, &p);
    let mut slow = Evaluator::new(&ctx, &p).with_closed_sum_mode(ClosedSumMode::BruteForce);
    for t in (1..=10).chain([1_000_000]) {
        let n = t / 2;
        assert_eq!(
            fast.call("card", &[t], &[]).unwrap(),
            Value::Int((n + 1) * (n + 2) / 2)
        );
        if t == 1_000_000 {
            let args = [Value::VecR {
                space: s,
                coords: vec![0.0, 0.0],
            }];
            assert_eq!(
                complex(fast.call("transform", &[t], &args).unwrap()),
                Complex::from_real(((n + 1) * (n + 2) / 2) as f64)
            );
        }
        if t < 11 {
            for coords in [
                vec![0.13, 0.27],
                vec![0.0, 0.25],
                vec![1.0, 1.0],
                vec![0.0, 0.0],
            ] {
                let args = [Value::VecR { space: s, coords }];
                let a = complex(fast.call("transform", &[t], &args).unwrap());
                let b = complex(slow.call("transform", &[t], &args).unwrap());
                assert!((a - b).norm() < 1e-11, "{a} vs {b}");
            }
        }
    }
    let (mut p, s, l) = setup(1);
    let dom = DomExpr::PolyAtLattice {
        lattice: l,
        poly: PolyExpr::ParamBox {
            space: s,
            bounds: vec![(ParamAff::constant(0), ParamAff::var("N"))],
            half_open: false,
        },
    };
    let body = Box::new(Expr::binary(BinaryOp::Mul, coord("i", 0), coord("i", 0)));
    function(
        &mut p,
        "closed",
        vec![ParamDecl::new("N")],
        vec![],
        Ty::Int,
        Expr::new(ExprKind::ClosedSum {
            var: "i".into(),
            dom: dom.clone(),
            body: body.clone(),
        }),
    );
    function(
        &mut p,
        "sum",
        vec![ParamDecl::new("N")],
        vec![],
        Ty::Int,
        Expr::new(ExprKind::Sum {
            var: "i".into(),
            dom,
            body,
        }),
    );
    let mut eval = Evaluator::new(&ctx, &p);
    for n in [10, 100_000] {
        let expected = Value::Int(n * (n + 1) * (2 * n + 1) / 6);
        assert_eq!(eval.call("closed", &[n], &[]).unwrap(), expected);
        assert_eq!(eval.call("sum", &[n], &[]).unwrap(), expected);
    }
}

#[test]
fn coset_split() {
    let (mut p, s, l) = setup(2);
    let coarse = Lattice::from_int_cols(p.space(s).space.clone(), &[&[1, 1], &[1, 4]]).unwrap();
    let l2 = p.add_lattice("L2", s, coarse.clone());
    let dom = box_dom(s, l, &[(0, 5), (0, 5)]);
    let input = TableValue {
        lattice: l,
        entries: (0..6)
            .flat_map(|i| (0..6).map(move |j| (vec![i, j], Value::Int(10 * i + j))))
            .collect(),
    };
    let reps = coarse
        .cosets_in(&p.lattice(l).lattice)
        .unwrap()
        .representatives()
        .unwrap();
    for (i, rep) in reps.iter().enumerate() {
        let DomExpr::PolyAtLattice { poly, .. } = dom.clone() else {
            unreachable!()
        };
        let target = DomExpr::PolyAtLattice {
            lattice: l2,
            poly: PolyExpr::Translate {
                poly: Box::new(poly),
                shift: rep.neg(),
            },
        };
        function(
            &mut p,
            &format!("split{i}"),
            vec![],
            vec![ArgDecl::new("a", table_ty(dom.clone(), Ty::Int))],
            table_ty(target.clone(), Ty::Int),
            Expr::new(ExprKind::TableFor {
                var: "n".into(),
                dom: target,
                body: Box::new(Expr::new(ExprKind::Index {
                    table: Box::new(Expr::var("a")),
                    index: IndexExpr::shifted("n", rep.clone()),
                })),
                layout: LayoutHint::Packed,
            }),
        );
    }
    let ctx = Context::new();
    let mut seen = std::collections::BTreeSet::new();
    for (i, rep) in reps.iter().enumerate() {
        let t = table(
            eval_function(
                &ctx,
                &p,
                &format!("split{i}"),
                &[],
                &[Value::Table(input.clone())],
            )
            .unwrap(),
        );
        for (k, v) in t.entries {
            let x = coarse
                .to_ambient_coords(&RatVec::from_ints(&k))
                .unwrap()
                .add(rep)
                .unwrap();
            let key = x
                .as_slice()
                .iter()
                .map(|r| r.num().to_string().parse::<i64>().unwrap())
                .collect::<Vec<_>>();
            assert_eq!(input.get(&key), Some(&v));
            assert!(seen.insert(key));
        }
    }
    assert_eq!(seen.len(), input.len());
}

#[test]
fn hexagonal_sampling() {
    let ctx = Context::new();
    let mut p = Program::new();
    let a2 = Lattice::hexagonal_a2();
    let dual = a2.dual().unwrap();
    let s = p.add_space("A2 space", a2.space().clone());
    let primal = p.add_lattice("A2", s, a2.clone());
    let l = p.add_lattice("dual", s, dual.clone());
    let fine = p.add_lattice("fine", s, dual.scale(&Rat::new(1, 2)).unwrap());
    let hex = PolyExpr::Voronoi(primal);
    let window = PolyExpr::BoxClosed {
        space: s,
        bounds: vec![(Rat::from_int(-2), Rat::from_int(2)); 2],
    };
    let dom = DomExpr::PolyAtLattice {
        poly: window.clone(),
        lattice: l,
    };
    let field_ty = Ty::Bandlimited {
        poly: hex.clone(),
        lattice: l,
        window: window.clone(),
    };
    let x0 = dual
        .to_ambient_coords(&RatVec::from_ints(&[1, 0]))
        .unwrap()
        .to_f64_vec();
    let shifted = |coords: &[f64]| {
        coords
            .iter()
            .zip(&x0)
            .map(|(x, y)| x - y)
            .collect::<Vec<_>>()
    };
    let x0_expr = Expr::new(ExprKind::VecLit {
        space: s,
        elements: x0.iter().copied().map(Expr::float).collect(),
    });
    let samples = Expr::new(ExprKind::TableFor {
        var: "n".into(),
        dom,
        body: Box::new(Expr::new(ExprKind::FourierEval {
            poly: hex.clone(),
            arg: Box::new(Expr::binary(
                BinaryOp::VecSub,
                Expr::new(ExprKind::IndexToVecR("n".into())),
                x0_expr,
            )),
            inverse: true,
        })),
        layout: LayoutHint::Affine,
    });
    function(
        &mut p,
        "make",
        vec![],
        vec![],
        field_ty.clone(),
        Expr::new(ExprKind::BandlimitedMake {
            poly: hex.clone(),
            lattice: l,
            window: window.clone(),
            samples: Box::new(samples),
        }),
    );
    let product_ty = Ty::Bandlimited {
        poly: PolyExpr::MinkowskiSum(Box::new(hex.clone()), Box::new(hex)),
        lattice: fine,
        window,
    };
    function(
        &mut p,
        "product",
        vec![],
        vec![ArgDecl::new("f", field_ty.clone())],
        product_ty.clone(),
        Expr::new(ExprKind::BandlimitedMulResample {
            lhs: Box::new(Expr::var("f")),
            rhs: Box::new(Expr::var("f")),
            out_lattice: fine,
        }),
    );
    for (name, ty) in [("eval", field_ty), ("eval_product", product_ty)] {
        function(
            &mut p,
            name,
            vec![],
            vec![
                ArgDecl::new("f", ty),
                ArgDecl::new("x", Ty::VecR { space: s, dim: 2 }),
            ],
            Ty::Complex,
            Expr::new(ExprKind::BandlimitedEval {
                field: Box::new(Expr::var("f")),
                point: Box::new(Expr::var("x")),
            }),
        );
    }
    let mut eval = Evaluator::new(&ctx, &p);
    let field = eval.call("make", &[], &[]).unwrap();
    let kernel = poly_geom::PolyFourier::compile(&a2.voronoi_cell(&ctx).unwrap()).unwrap();
    for coords in [vec![0.19, -0.23], vec![0.0, 0.0], vec![0.5, 0.5]] {
        let expected = kernel.eval_inverse(&shifted(&coords)).unwrap();
        let actual = complex(
            eval.call(
                "eval",
                &[],
                &[field.clone(), Value::VecR { space: s, coords }],
            )
            .unwrap(),
        );
        assert!((actual - expected).norm() < 1e-10);
    }
    let product = eval.call("product", &[], &[field]).unwrap();
    let Value::Bandlimited(ref result) = product else {
        panic!("field")
    };
    assert_eq!(result.lattice, fine);
    assert!(
        result
            .poly
            .is_equal(
                &a2.voronoi_cell(&ctx)
                    .unwrap()
                    .scale(&Rat::from_int(2))
                    .unwrap()
            )
            .unwrap()
    );
    for k in [vec![0, 0], vec![1, 0], vec![0, 1]] {
        let coords = p
            .lattice(fine)
            .lattice
            .to_ambient_coords(&RatVec::from_ints(&k))
            .unwrap()
            .to_f64_vec();
        let expected = kernel.eval_inverse(&shifted(&coords)).unwrap();
        let actual = complex(
            eval.call(
                "eval_product",
                &[],
                &[product.clone(), Value::VecR { space: s, coords }],
            )
            .unwrap(),
        );
        assert!((actual - expected * expected).norm() < 1e-10);
    }
}

#[test]
fn empty_reductions_and_parameter_constraints() {
    let (mut program, space, lattice) = setup(1);
    let empty = DomExpr::Empty(lattice);
    let lookup = index("input", "n", &[0]);
    function(
        &mut program,
        "empty",
        vec![ParamDecl::new("N")],
        vec![ArgDecl::new("input", table_ty(empty.clone(), Ty::Complex))],
        Ty::Complex,
        Expr::new(ExprKind::Sum {
            var: "n".into(),
            dom: empty.clone(),
            body: Box::new(lookup),
        }),
    );
    program.functions[0]
        .param_constraints
        .push(ParamConstraint::ge("N", 1));
    let domain = box_dom(space, lattice, &[(0, 10)]);
    let float_coord = Expr::unary(UnaryOp::IntToFloat, coord("i", 0));
    function(
        &mut program,
        "float_moment",
        vec![],
        vec![],
        Ty::Float,
        Expr::new(ExprKind::ClosedSum {
            var: "i".into(),
            dom: domain,
            body: Box::new(Expr::binary(
                BinaryOp::Mul,
                Expr::float(0.25),
                Expr::binary(BinaryOp::Mul, float_coord.clone(), float_coord),
            )),
        }),
    );
    let ctx = Context::new();
    let mut evaluator = Evaluator::new(&ctx, &program);
    let args = [Value::Table(TableValue {
        lattice,
        entries: std::collections::BTreeMap::default(),
    })];
    assert_eq!(
        evaluator.call("empty", &[1], &args).unwrap(),
        Value::Complex(Complex::ZERO)
    );
    assert!(matches!(
        evaluator.call("empty", &[0], &args),
        Err(EvalError::ParamConstraintViolated(_))
    ));
    assert!(matches!(
        evaluator.call("empty", &[], &args),
        Err(EvalError::InvalidArgs(_))
    ));
    assert_eq!(
        evaluator.call("float_moment", &[], &[]).unwrap(),
        Value::Float(96.25)
    );
    evaluator.set_closed_sum_mode(ClosedSumMode::BruteForce);
    assert_eq!(
        evaluator.call("float_moment", &[], &[]).unwrap(),
        Value::Float(96.25)
    );
}

#[test]
fn recurrence_demands_later_points() {
    let (mut program, space, lattice) = setup(1);
    let domain = box_dom(space, lattice, &[(0, 199)]);
    let terminal = box_dom(space, lattice, &[(199, 199)]);
    let earlier = DomExpr::Subtract(Box::new(domain.clone()), Box::new(terminal.clone()));
    function(
        &mut program,
        "reverse",
        vec![],
        vec![],
        table_ty(domain.clone(), Ty::Int),
        Expr::new(ExprKind::RecTable {
            name: "r".into(),
            var: "i".into(),
            elem_ty: Box::new(Ty::Int),
            dom: Box::new(domain),
            arms: vec![
                (terminal, Expr::int(1)),
                (
                    earlier,
                    Expr::binary(BinaryOp::Add, Expr::int(1), index("r", "i", &[1])),
                ),
            ],
            layout: LayoutHint::Affine,
            schedule_hint: None,
        }),
    );
    let ctx = Context::new();
    let result = table(eval_function(&ctx, &program, "reverse", &[], &[]).unwrap());
    for i in 0..200 {
        assert_eq!(result.get(&[i]), Some(&Value::Int(200 - i)));
    }
}

#[test]
fn small_cardinality_and_scoped_quota() {
    let ctx = Context::new();
    let (mut p, s, l) = setup(8);
    let e8 = p.add_lattice("E8", s, Lattice::e8());
    let cell = DomExpr::PolyAtLattice {
        poly: PolyExpr::Voronoi(e8),
        lattice: e8,
    };
    function(
        &mut p,
        "cell",
        vec![],
        vec![],
        Ty::Int,
        Expr::new(ExprKind::Card(cell)),
    );
    function(
        &mut p,
        "cube",
        vec![],
        vec![],
        Ty::Int,
        Expr::new(ExprKind::Card(box_dom(s, l, &[(0, 1); 8]))),
    );
    let err = eval_function_with_max_ops(&ctx, &p, "cube", &[], &[], 1).unwrap_err();
    assert!(err.to_string().contains("quota"), "{err}");
    assert_eq!(
        eval_function(&ctx, &p, "cell", &[], &[]).unwrap(),
        Value::Int(1)
    );
}

#[test]
fn empty_mixed_reductions() {
    let ctx = Context::new();
    let (mut p, space, lattice) = setup(1);
    for (name, rhs, ty, zero) in [
        ("real", Expr::float(2.0), Ty::Float, Value::Float(0.0)),
        (
            "facet_normals",
            Expr::new(ExprKind::FacetSum {
                poly: PolyExpr::Voronoi(lattice),
                facet_poly: PolyId(0),
                normal_var: "n".into(),
                body: Box::new(Expr::var("n")),
            }),
            Ty::VecR { space, dim: 1 },
            Value::VecR {
                space,
                coords: vec![0.],
            },
        ),
        (
            "complex",
            Expr::complex(Complex::ONE),
            Ty::Complex,
            Value::Complex(Complex::ZERO),
        ),
        (
            "vector",
            Expr::new(ExprKind::IndexToVecR("n".into())),
            Ty::VecR { space, dim: 1 },
            Value::VecR {
                space,
                coords: vec![0.0],
            },
        ),
    ] {
        function(
            &mut p,
            name,
            vec![],
            vec![],
            ty,
            Expr::new(ExprKind::Sum {
                var: "n".into(),
                dom: DomExpr::Empty(lattice),
                body: Box::new(Expr::binary(BinaryOp::Mul, Expr::int(2), rhs)),
            }),
        );
        assert_eq!(eval_function(&ctx, &p, name, &[], &[]).unwrap(), zero);
    }
}

#[path = "common/oscillatory.rs"]
mod oscillatory;

#[test]
fn oscillatory_closed_sums() {
    let ctx = Context::new();
    for dim in [2, 3] {
        let (p, space) = oscillatory::moments(dim);
        for name in ["first", "second"] {
            for coords in oscillatory::frequencies(dim) {
                oscillatory::reference(&ctx, &p, name, &[3], &[Value::VecR { space, coords }]);
            }
            let result = complex(
                eval_function(
                    &ctx,
                    &p,
                    name,
                    &[100_000],
                    &[Value::VecR {
                        space,
                        coords: vec![0.0; dim],
                    }],
                )
                .unwrap(),
            );
            assert!(result.re.is_finite() && result.im == 0.0);
        }
    }
    let (p, space) = oscillatory::other_weights();
    for name in ["linear", "quadratic", "product", "nested", "mixed"] {
        oscillatory::reference(&ctx, &p, name, &[], &[Value::Float(0.13)]);
    }
    for name in ["gram", "invariant"] {
        oscillatory::reference(
            &ctx,
            &p,
            name,
            &[],
            &[Value::VecR {
                space,
                coords: vec![0.13, -0.27],
            }],
        );
    }
}

fn vertices3(space: SpaceId, points: &[[i64; 3]]) -> PolyExpr {
    PolyExpr::Vertices {
        space,
        vertices: points.iter().map(|v| RatVec::from_ints(v)).collect(),
    }
}

fn vector3(space: SpaceId, coords: [f64; 3]) -> Expr {
    Expr::new(ExprKind::VecLit {
        space,
        elements: coords.into_iter().map(Expr::float).collect(),
    })
}

fn assert_float(value: &Value, expected: f64) {
    let Value::Float(x) = value else {
        panic!("expected float, got {value:?}")
    };
    assert!((x - expected).abs() < 1e-11, "{x} != {expected}");
}

#[test]
fn perm3_intrinsic_measure_and_fourier_cache() {
    let (mut p, s, _) = setup(3);
    let perm = vertices3(
        s,
        &[
            [1, 2, 3],
            [1, 3, 2],
            [2, 1, 3],
            [2, 3, 1],
            [3, 1, 2],
            [3, 2, 1],
        ],
    );
    let intrinsic = |x, inverse| {
        Expr::new(ExprKind::HausdorffFourierEval {
            poly: perm.clone(),
            arg: Box::new(vector3(s, [x; 3])),
            inverse,
        })
    };
    let body = Expr::new(ExprKind::Tuple(vec![
        Expr::new(ExprKind::PolyDim(perm.clone())),
        Expr::new(ExprKind::Vol(perm.clone())),
        Expr::new(ExprKind::HausdorffVol(perm.clone())),
        Expr::new(ExprKind::HausdorffVol(PolyExpr::DilateParam {
            poly: Box::new(perm.clone()),
            param: "t".into(),
        })),
        Expr::new(ExprKind::HausdorffVol(PolyExpr::Boundary(Box::new(
            perm.clone(),
        )))),
        Expr::new(ExprKind::FourierEval {
            poly: perm.clone(),
            arg: Box::new(vector3(s, [0.; 3])),
            inverse: false,
        }),
        intrinsic(0., false),
        intrinsic(0.37, false),
        intrinsic(0.37, true),
    ]));
    function(
        &mut p,
        "perm3",
        vec![ParamDecl::new("t")],
        vec![],
        Ty::Tuple(vec![
            Ty::Int,
            Ty::Float,
            Ty::Float,
            Ty::Float,
            Ty::Float,
            Ty::Complex,
            Ty::Complex,
            Ty::Complex,
            Ty::Complex,
        ]),
        body,
    );
    let ctx = Context::new();
    let area = 3. * 3f64.sqrt();
    let phase = Complex::exp_i(-std::f64::consts::TAU * 6. * 0.37) * area;
    for t in [2, 3] {
        let Value::Tuple(v) = eval_function(&ctx, &p, "perm3", &[t], &[]).unwrap() else {
            panic!()
        };
        assert_eq!(v[0], Value::Int(2));
        assert_float(&v[1], 0.);
        assert_float(&v[2], area);
        assert_float(&v[3], (t * t) as f64 * area);
        assert_float(&v[4], 6. * 2f64.sqrt());
        for (value, expected) in
            v[5..]
                .iter()
                .zip([Complex::ZERO, Complex::from_real(area), phase, phase.conj()])
        {
            assert!((complex(value.clone()) - expected).norm() < 1e-11);
        }
    }
}

#[test]
fn polar_cube_and_bipolar_l_shape() {
    let ctx = Context::new();
    let (mut p, space, _) = setup(3);
    let cube = PolyExpr::BoxClosed {
        space,
        bounds: vec![(Rat::from_int(-1), Rat::one()); 3],
    };
    function(
        &mut p,
        "octahedron",
        vec![],
        vec![],
        Ty::Float,
        Expr::new(ExprKind::Vol(PolyExpr::Polar(Box::new(cube)))),
    );
    assert_float(
        &eval_function(&ctx, &p, "octahedron", &[], &[]).unwrap(),
        4. / 3.,
    );

    let (mut p, space, _) = setup(2);
    let rect = |x, y| {
        Box::new(PolyExpr::BoxClosed {
            space,
            bounds: [x, y]
                .map(|hi| (Rat::from_int(-1), Rat::from_int(hi)))
                .to_vec(),
        })
    };
    let shape = Box::new(PolyExpr::Union(rect(2, 1), rect(1, 2)));
    let bipolar = PolyExpr::Polar(Box::new(PolyExpr::Polar(shape.clone())));
    for (name, poly) in [("bipolar", bipolar), ("hull", PolyExpr::ConvexHull(shape))] {
        function(
            &mut p,
            name,
            vec![],
            vec![],
            Ty::Float,
            Expr::new(ExprKind::Vol(poly)),
        );
        // A 3 by 3 square with a unit right triangle removed.
        assert_float(&eval_function(&ctx, &p, name, &[], &[]).unwrap(), 8.5);
    }
}

#[test]
fn pyramid_stokes_complex_projection_and_real_vector() {
    let (mut p, space, _) = setup(3);
    let pyramid = vertices3(
        space,
        &[[0, 0, 0], [2, 0, 0], [0, 2, 0], [2, 2, 0], [1, 1, 2]],
    );
    let xi = [0.19, -0.21, 0.31];
    let w = [0.4, 0.7, -0.2];
    let arg = Box::new(vector3(space, xi));
    let facet_poly = PolyId(0);
    let surface = Expr::new(ExprKind::HausdorffFourierEval {
        poly: PolyExpr::Ref {
            id: facet_poly,
            param_args: vec![],
        },
        arg: arg.clone(),
        inverse: false,
    });
    let sum = |body| {
        Expr::new(ExprKind::FacetSum {
            poly: pyramid.clone(),
            facet_poly,
            normal_var: "n".into(),
            body: Box::new(body),
        })
    };
    let projected = Expr::binary(BinaryOp::Dot, vector3(space, w), Expr::var("n"));
    let body = Expr::new(ExprKind::Tuple(vec![
        Expr::new(ExprKind::FourierEval {
            poly: pyramid.clone(),
            arg,
            inverse: false,
        }),
        sum(Expr::binary(BinaryOp::Mul, projected, surface.clone())),
        sum(Expr::binary(
            BinaryOp::VecScale,
            Expr::unary(UnaryOp::Re, surface),
            Expr::var("n"),
        )),
    ]));
    function(
        &mut p,
        "stokes",
        vec![],
        vec![],
        Ty::Tuple(vec![Ty::Complex, Ty::Complex, Ty::VecR { space, dim: 3 }]),
        body,
    );
    let Value::Tuple(v) = eval_function(&Context::new(), &p, "stokes", &[], &[]).unwrap() else {
        panic!()
    };
    let factor = complex(v[0].clone()) * Complex::new(0., -std::f64::consts::TAU);
    let dot = xi.iter().zip(w).map(|(x, y)| x * y).sum::<f64>();
    assert!((complex(v[1].clone()) - factor * dot).norm() < 1e-11);
    let Value::VecR { space: s, coords } = &v[2] else {
        panic!()
    };
    assert_eq!(*s, space);
    assert_eq!(coords.len(), 3);
    for (actual, x) in coords.iter().zip(xi) {
        assert!((actual - factor.re * x).abs() < 1e-11);
    }
}
