#![allow(clippy::many_single_char_names, clippy::needless_pass_by_value)]
use isl::Context;
use std::collections::BTreeMap;
use toric_eval::*;
use toric_geom::{AmbientSpace, Complex, Lattice, Rat, RatVec};
use toric_ir::*;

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
}

#[test]
fn polynomial_sums() {
    let ctx = Context::new();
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

fn add_field_evaluator(p: &mut Program, name: &str, ty: Ty, s: SpaceId) {
    function(
        p,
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

fn hexagonal_program() -> (Program, SpaceId, LatticeId, Vec<f64>) {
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
    add_field_evaluator(&mut p, "eval", field_ty, s);
    add_field_evaluator(&mut p, "eval_product", product_ty, s);
    (p, s, fine, x0)
}

#[test]
fn hexagonal_sampling() {
    let ctx = Context::new();
    let a2 = Lattice::hexagonal_a2();
    let (p, s, fine, x0) = hexagonal_program();
    let shifted = |coords: &[f64]| {
        coords
            .iter()
            .zip(&x0)
            .map(|(x, y)| x - y)
            .collect::<Vec<_>>()
    };
    let mut eval = Evaluator::new(&ctx, &p);
    let field = eval.call("make", &[], &[]).unwrap();
    let kernel = toric_geom::PolyFourier::compile(&a2.voronoi_cell(&ctx).unwrap()).unwrap();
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
    let next = offset_map(&earlier, &domain, &[1]);
    let mapped = aff_index(Expr::var("r"), &next, IndexExpr::var("i", 1));
    let ctx = Context::new();
    for (name, read) in [("reverse", index("r", "i", &[1])), ("mapped", mapped)] {
        function(
            &mut program,
            name,
            vec![],
            vec![],
            table_ty(domain.clone(), Ty::Int),
            Expr::new(ExprKind::RecTable {
                name: "r".into(),
                var: "i".into(),
                elem_ty: Box::new(Ty::Int),
                dom: Box::new(domain.clone()),
                arms: vec![
                    (terminal.clone(), Expr::int(1)),
                    (
                        earlier.clone(),
                        Expr::binary(BinaryOp::Add, Expr::int(1), read),
                    ),
                ],
                layout: LayoutHint::Affine,
                schedule_hint: None,
            }),
        );
        let result = table(eval_function(&ctx, &program, name, &[], &[]).unwrap());
        for i in 0..200 {
            assert_eq!(result.get(&[i]), Some(&Value::Int(200 - i)));
        }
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

fn coset_table_ty(coset: CosetId) -> Ty {
    Ty::CosetTable {
        coset,
        elem: Box::new(Ty::Complex),
    }
}

fn tap(name: &str, index: Expr) -> Expr {
    Expr::new(ExprKind::CosetIndex {
        table: Box::new(Expr::var(name)),
        index: Box::new(index),
    })
}

fn transform(c: CosetId, d: CosetId, inverse: bool) -> Expr {
    let (outer, out, inner, input) = if inverse {
        ("g", c, "k", d)
    } else {
        ("k", d, "g", c)
    };
    let character = Expr::new(ExprKind::CosetCharacter {
        primal: Box::new(Expr::var("g")),
        dual: Box::new(Expr::var("k")),
        inverse,
    });
    let sum = Expr::new(ExprKind::CosetRuntimeSum {
        var: inner.into(),
        coset: input,
        body: Box::new(Expr::binary(
            BinaryOp::Mul,
            tap("f", Expr::var(inner)),
            character,
        )),
    });
    let body = if inverse {
        Expr::binary(BinaryOp::Div, sum, Expr::new(ExprKind::CosetOrder(c)))
    } else {
        sum
    };
    Expr::new(ExprKind::CosetFor {
        var: outer.into(),
        coset: out,
        body: Box::new(body),
    })
}

fn samples(value: &Value) -> Vec<Complex> {
    let Value::CosetTable { entries, .. } = value else {
        panic!("expected coset table")
    };
    entries.iter().map(|v| complex(v.clone())).collect()
}

const L2: &[&[i64]] = &[&[1, 1], &[1, 4]];

#[test]
fn finite_fourier_inversion_parseval_and_convolution() {
    let ctx = Context::new();
    for (cols, count) in [(L2, 3), (&[&[2, 1][..], &[0, 2][..]][..], 4)] {
        let (mut p, s, z) = setup(2);
        let lattice = Lattice::from_int_cols(AmbientSpace::euclidean(2), cols).unwrap();
        let dual = p.add_lattice("dual", s, lattice.dual().unwrap());
        let l = p.add_lattice("L", s, lattice);
        let c = p.add_coset("C", z, l);
        let d = p.add_coset("D", dual, z);
        for (name, input, out, inverse) in [("forward", c, d, false), ("inverse", d, c, true)] {
            function(
                &mut p,
                name,
                vec![],
                vec![ArgDecl::new("f", coset_table_ty(input))],
                coset_table_ty(out),
                transform(c, d, inverse),
            );
        }
        let diff = Expr::binary(BinaryOp::Sub, Expr::var("x"), Expr::var("g"));
        let product = Expr::binary(BinaryOp::Mul, tap("f", Expr::var("g")), tap("h", diff));
        function(
            &mut p,
            "convolve",
            vec![],
            vec![
                ArgDecl::new("f", coset_table_ty(c)),
                ArgDecl::new("h", coset_table_ty(c)),
            ],
            coset_table_ty(c),
            Expr::new(ExprKind::CosetFor {
                var: "x".into(),
                coset: c,
                body: Box::new(Expr::new(ExprKind::CosetRuntimeSum {
                    var: "g".into(),
                    coset: c,
                    body: Box::new(product),
                })),
            }),
        );
        let signal = |offset: f64| Value::CosetTable {
            coset: c,
            entries: (0..count)
                .map(|i| {
                    let x = f64::from(i);
                    Value::Complex(Complex::new(x * 0.25 + offset, x * x * 0.125 - offset))
                })
                .collect(),
        };
        let f = signal(0.5);
        let h = signal(-0.3);
        let apply =
            |name, v: &Value| eval_function(&ctx, &p, name, &[], std::slice::from_ref(v)).unwrap();
        let spectrum = apply("forward", &f);
        let recovered = apply("inverse", &spectrum);
        let energy = |v| samples(v).iter().map(|x| x.norm().powi(2)).sum::<f64>();
        assert!((energy(&f) - energy(&spectrum) / f64::from(count)).abs() < 1e-12);
        assert_eq!(samples(&recovered).len(), usize::try_from(count).unwrap());
        for (a, b) in samples(&f).into_iter().zip(samples(&recovered)) {
            assert!((a - b).norm() < 1e-12);
        }
        let h_hat = apply("forward", &h);
        let conv = eval_function(&ctx, &p, "convolve", &[], &[f, h]).unwrap();
        let actual = samples(&apply("forward", &conv));
        let a = samples(&spectrum);
        let b = samples(&h_hat);
        assert_eq!(actual.len(), usize::try_from(count).unwrap());
        for i in 0..actual.len() {
            assert!((actual[i] - a[i] * b[i]).norm() < 1e-12);
        }
    }
}

#[test]
fn static_periodic_taps_match_unsplit_exponential_sum() {
    let ctx = Context::new();
    let (mut p, s, z) = setup(2);
    let l = p.add_lattice(
        "L2",
        s,
        Lattice::from_int_cols(AmbientSpace::euclidean(2), L2).unwrap(),
    );
    let c = p.add_coset("C", z, l);
    let dom = box_dom(s, z, &[(-2, 4), (-3, 2)]);
    let shifted = DomExpr::Sublattice {
        dom: Box::new(DomExpr::ShiftCoset {
            dom: Box::new(dom.clone()),
            var: "g".into(),
            sign: -1,
        }),
        sublattice: l,
    };
    let vector = |name: &str| Expr::new(ExprKind::IndexToVecR(name.into()));
    let wave = |pt| {
        Expr::unary(
            UnaryOp::ExpI,
            Expr::binary(
                BinaryOp::Mul,
                Expr::float(std::f64::consts::TAU),
                Expr::binary(BinaryOp::Dot, pt, Expr::var("xi")),
            ),
        )
    };
    let phase = wave(Expr::binary(BinaryOp::VecAdd, vector("n"), vector("g")));
    let split = Expr::new(ExprKind::CosetStaticSum {
        var: "g".into(),
        coset: c,
        body: Box::new(Expr::new(ExprKind::ClosedSum {
            var: "n".into(),
            dom: shifted,
            body: Box::new(Expr::binary(
                BinaryOp::Mul,
                tap("taps", Expr::var("g")),
                phase,
            )),
        })),
    });
    let projected = Expr::new(ExprKind::CosetProject {
        coset: c,
        index: IndexExpr::var("n", 2),
    });
    let direct = Expr::new(ExprKind::Sum {
        var: "n".into(),
        dom,
        body: Box::new(Expr::binary(
            BinaryOp::Mul,
            tap("taps", projected),
            wave(vector("n")),
        )),
    });
    for (name, expr) in [("direct", direct), ("split", split)] {
        function(
            &mut p,
            name,
            vec![],
            vec![
                ArgDecl::new("taps", coset_table_ty(c)),
                ArgDecl::new("xi", Ty::VecR { space: s, dim: 2 }),
            ],
            Ty::Complex,
            expr,
        );
    }
    let taps = Value::CosetTable {
        coset: c,
        entries: [
            Complex::ONE,
            Complex::new(-0.25, 0.5),
            Complex::new(0.3, -0.7),
        ]
        .map(Value::Complex)
        .to_vec(),
    };
    let mut fast = Evaluator::new(&ctx, &p);
    let mut slow = Evaluator::new(&ctx, &p).with_closed_sum_mode(ClosedSumMode::BruteForce);
    for coords in [vec![0., 0.], vec![0.13, -0.27], vec![0.5, 0.5]] {
        let args = [taps.clone(), Value::VecR { space: s, coords }];
        let expected = complex(slow.call("direct", &[], &args).unwrap());
        let a = complex(fast.call("split", &[], &args).unwrap());
        let b = complex(slow.call("split", &[], &args).unwrap());
        assert!(
            (a - b).norm() < 1e-12 && (b - expected).norm() < 1e-12,
            "{a:?} {b:?} {expected:?}"
        );
    }
}

#[test]
fn checkerboard_congruences() {
    use PresburgerExpr as E;
    use PresburgerPred as P;
    let ctx = Context::new();
    let (mut p, _, z) = setup(2);
    let params = vec![ParamDecl::new("N")];
    for (name, color) in [("Red", 0), ("Black", 1)] {
        let mut pred = P::Compare {
            lhs: E::Mod(
                Box::new(E::Add(Box::new(E::Coord(0)), Box::new(E::Coord(1)))),
                2,
            ),
            rel: ConstraintRel::Eq,
            rhs: E::Const(Rat::from_int(color)),
        };
        for axis in 0..2 {
            for (rel, rhs) in [
                (ConstraintRel::Ge, E::Const(Rat::from_int(0))),
                (ConstraintRel::Lt, E::Param("N".into())),
            ] {
                pred = P::And(
                    Box::new(pred),
                    Box::new(P::Compare {
                        lhs: E::Coord(axis),
                        rel,
                        rhs,
                    }),
                );
            }
        }
        let id = p.add_dom(
            name,
            z,
            params.clone(),
            DomExpr::Presburger {
                lattice: z,
                param_names: vec!["N".into()],
                pred,
            },
        );
        function(
            &mut p,
            name,
            params.clone(),
            vec![],
            Ty::Int,
            Expr::new(ExprKind::ClosedSum {
                var: "n".into(),
                dom: DomExpr::Ref {
                    id,
                    param_args: vec![ParamAff::var("N")],
                },
                body: Box::new(Expr::int(1)),
            }),
        );
    }
    let mut fast = Evaluator::new(&ctx, &p);
    let mut slow = Evaluator::new(&ctx, &p).with_closed_sum_mode(ClosedSumMode::BruteForce);
    for n in [0, 1, 2, 5, 8] {
        for (name, count) in [("Red", n * n / 2 + n % 2), ("Black", n * n / 2)] {
            let expected = Value::Int(count);
            assert_eq!(fast.call(name, &[n], &[]).unwrap(), expected);
            assert_eq!(slow.call(name, &[n], &[]).unwrap(), expected);
        }
    }
}

#[test]
fn coset_representatives_and_group_checks() {
    let ctx = Context::new();
    let (mut p, s, z) = setup(2);
    let l = p.add_lattice(
        "L",
        s,
        Lattice::from_int_cols(AmbientSpace::euclidean(2), &[&[2, 1], &[0, 2]]).unwrap(),
    );
    let c = p.add_coset("C", z, l);
    let alias = p.add_coset("Alias", z, l);
    let trivial = p.add_coset("Trivial", z, z);
    let lit = |coset, x, y| {
        Expr::new(ExprKind::CosetLit {
            coset,
            coords: vec![x, y],
        })
    };
    let carry = Expr::binary(BinaryOp::Add, lit(c, 1, 0), lit(alias, 1, 0));
    let neg = Expr::unary(UnaryOp::Neg, lit(c, 1, 0));
    let check = Expr::binary(BinaryOp::Eq, carry, lit(alias, 2, 0));
    let zero = Expr::binary(BinaryOp::Add, neg, lit(c, 1, 0));
    let projected = Expr::new(ExprKind::CosetProject {
        coset: c,
        index: IndexExpr::shifted("g", RatVec::from_ints(&[1, 0])),
    });
    let offsets = Expr::new(ExprKind::CosetRuntimeSum {
        coset: c,
        var: "g".into(),
        body: Box::new(Expr::new(ExprKind::CosetToVecR(Box::new(projected)))),
    });
    let vec_ty = Ty::VecR { space: s, dim: 2 };
    let body = Expr::new(ExprKind::Tuple(vec![check, zero, offsets]));
    function(
        &mut p,
        "laws",
        vec![],
        vec![],
        Ty::Tuple(vec![Ty::Bool, Ty::Coset(c), vec_ty]),
        body,
    );
    function(
        &mut p,
        "mismatch",
        vec![],
        vec![],
        Ty::Bool,
        Expr::binary(
            BinaryOp::Ne,
            Expr::new(ExprKind::CosetZero(c)),
            Expr::new(ExprKind::CosetZero(trivial)),
        ),
    );
    assert_eq!(
        eval_function(&ctx, &p, "laws", &[], &[]).unwrap(),
        Value::Tuple(vec![
            Value::Bool(true),
            Value::Coset {
                coset: c,
                coords: vec![0, 0]
            },
            Value::VecR {
                space: s,
                coords: vec![2., 2.]
            }
        ])
    );
    assert!(matches!(
        eval_function(&ctx, &p, "mismatch", &[], &[]),
        Err(EvalError::TypeMismatch(_))
    ));
}

#[test]
fn runtime_count_drives_triangle_and_fourier() {
    let (mut p, space, lattice) = setup(2);
    let poly = PolyExpr::DilateParam {
        poly: Box::new(PolyExpr::Vertices {
            space,
            vertices: vec![
                RatVec::zeros(2),
                RatVec::from_ints(&[1, 0]),
                RatVec::from_ints(&[0, 1]),
            ],
        }),
        param: "n".into(),
    };
    let dom = DomExpr::PolyAtLattice {
        lattice,
        poly: poly.clone(),
    };
    let sum = Expr::new(ExprKind::ClosedSum {
        var: "i".into(),
        dom: dom.clone(),
        body: Box::new(coord("i", 0)),
    });
    let samples = Expr::new(ExprKind::TableFor {
        var: "i".into(),
        dom: dom.clone(),
        layout: LayoutHint::Affine,
        body: Box::new(Expr::new(ExprKind::ParamRef("n".into()))),
    });
    let transform = Expr::new(ExprKind::FourierEval {
        poly,
        inverse: false,
        arg: Box::new(Expr::new(ExprKind::VecLit {
            space,
            elements: vec![Expr::float(0.0); 2],
        })),
    });
    let count = Expr::new(ExprKind::Card(box_dom(space, lattice, &[(0, 1), (0, 1)])));
    let unpack = |value| {
        Expr::new(ExprKind::LetParam {
            name: "n".into(),
            value: Box::new(value),
            body: Box::new(Expr::new(ExprKind::Tuple(vec![
                sum.clone(),
                samples.clone(),
                transform.clone(),
            ]))),
        })
    };
    let ty = Ty::Tuple(vec![Ty::Int, table_ty(dom, Ty::Int), Ty::Complex]);
    function(
        &mut p,
        "count",
        vec![],
        vec![],
        ty.clone(),
        Expr::new(ExprKind::Let {
            name: "c".into(),
            ty: None,
            value: Box::new(count),
            body: Box::new(unpack(Expr::var("c"))),
        }),
    );
    function(
        &mut p,
        "dynamic",
        vec![],
        vec![ArgDecl::new("n", Ty::Int)],
        ty,
        unpack(Expr::var("n")),
    );
    let ctx = Context::new();
    let mut eval = Evaluator::new(&ctx, &p);
    for (name, n, args) in [
        ("count", 4, vec![]),
        ("dynamic", 2, vec![Value::Int(2)]),
        ("dynamic", 5, vec![Value::Int(5)]),
    ] {
        let Value::Tuple(values) = eval.call(name, &[], &args).unwrap() else {
            panic!()
        };
        assert_eq!(values[0], Value::Int(n * (n + 1) * (n + 2) / 6));
        let t = table(values[1].clone());
        assert_eq!(t.len(), usize::try_from((n + 1) * (n + 2) / 2).unwrap());
        assert_eq!(t.get(&[n, 0]), Some(&Value::Int(n)));
        assert!(
            (complex(values[2].clone()) - Complex::from_real((n * n) as f64 / 2.0)).norm() < 1e-12
        );
    }
    assert!(matches!(
        eval.call("dynamic", &[], &[Value::Float(2.0)]),
        Err(EvalError::TypeMismatch(_))
    ));
}

#[test]
fn lattice_invariants() {
    use LatticeInvariantOp::{KissingNumber, Lambda1, MinNormSq, PackingDensity, PackingRadius};
    use std::f64::consts::PI;
    let ctx = Context::new();
    for (lat, min_sq, kissing, density) in [
        (
            Lattice::hexagonal_a2(),
            1.0_f64,
            6,
            PI / (2.0 * 3.0_f64.sqrt()),
        ),
        (Lattice::fcc_3d(), 2.0, 12, PI / (3.0 * 2.0_f64.sqrt())),
        (Lattice::bcc_3d(), 0.75, 8, PI * 3.0_f64.sqrt() / 8.0),
        (Lattice::e8(), 2.0, 240, PI.powi(4) / 384.0),
    ] {
        let mut p = Program::new();
        let s = p.add_space("space", lat.space().clone());
        let lattice = p.add_lattice("L", s, lat);
        let ops = [
            MinNormSq,
            Lambda1,
            PackingRadius,
            PackingDensity,
            KissingNumber,
        ];
        function(
            &mut p,
            "metrics",
            vec![],
            vec![],
            Ty::Tuple(vec![Ty::Float, Ty::Float, Ty::Float, Ty::Float, Ty::Int]),
            Expr::new(ExprKind::Tuple(
                ops.map(|op| Expr::new(ExprKind::LatticeInvariant { op, lattice }))
                    .to_vec(),
            )),
        );
        let Value::Tuple(values) = Evaluator::new(&ctx, &p).call("metrics", &[], &[]).unwrap()
        else {
            panic!()
        };
        for (actual, expected) in
            values
                .iter()
                .zip([min_sq, min_sq.sqrt(), min_sq.sqrt() / 2.0, density])
        {
            let Value::Float(v) = actual else { panic!() };
            assert!((v - expected).abs() < 1e-12, "{v} vs {expected}");
        }
        assert_eq!(values[4], Value::Int(kissing));
    }
}

fn add_square_kernel(
    p: &mut Program,
    coarse: &Ty,
    lattice: LatticeId,
    poly: &PolyExpr,
    window: &PolyExpr,
) {
    let samples = Expr::new(ExprKind::TableFor {
        var: "k".into(),
        dom: DomExpr::PolyAtLattice {
            poly: window.clone(),
            lattice,
        },
        layout: LayoutHint::Affine,
        body: Box::new(Expr::new(ExprKind::FourierEval {
            poly: poly.clone(),
            inverse: true,
            arg: Box::new(Expr::new(ExprKind::IndexToVecR("k".into()))),
        })),
    });
    function(
        p,
        "make",
        vec![],
        vec![],
        coarse.clone(),
        Expr::new(ExprKind::BandlimitedMake {
            poly: poly.clone(),
            lattice,
            window: window.clone(),
            samples: Box::new(samples),
        }),
    );
}

fn field_inner(rhs: Expr) -> Expr {
    Expr::new(ExprKind::BandlimitedInner {
        lhs: Box::new(Expr::var("f")),
        rhs: Box::new(rhs),
    })
}

fn add_square_scalars(p: &mut Program, coarse: &Ty) {
    let f = || Expr::var("f");
    let scale = |c| {
        Expr::new(ExprKind::BandlimitedScale {
            scalar: Box::new(Expr::float(c)),
            field: Box::new(f()),
        })
    };
    for (name, ret, body) in [
        ("norm", Ty::Float, Expr::unary(UnaryOp::Norm, f())),
        ("energy", Ty::Complex, field_inner(f())),
        (
            "phase",
            Ty::Complex,
            field_inner(Expr::binary(BinaryOp::Mul, f(), Expr::complex(Complex::I))),
        ),
        (
            "raw",
            coarse.clone(),
            Expr::binary(
                BinaryOp::Sub,
                Expr::binary(BinaryOp::Mul, Expr::int(2), f()),
                Expr::binary(BinaryOp::Div, f(), Expr::int(2)),
            ),
        ),
        (
            "scaled",
            coarse.clone(),
            Expr::new(ExprKind::BandlimitedAdd {
                lhs: Box::new(scale(2.0)),
                rhs: Box::new(scale(0.5)),
                subtract: true,
            }),
        ),
        (
            "zero",
            coarse.clone(),
            Expr::binary(BinaryOp::Add, f(), Expr::unary(UnaryOp::Neg, f())),
        ),
        (
            "bad",
            coarse.clone(),
            Expr::binary(BinaryOp::Div, f(), Expr::int(0)),
        ),
    ] {
        function(
            p,
            name,
            vec![],
            vec![ArgDecl::new("f", coarse.clone())],
            ret,
            body,
        );
    }
}

fn square_program() -> (Program, SpaceId) {
    let (mut p, space, lattice) = setup(2);
    let fine = p.add_lattice(
        "fine",
        space,
        p.lattice(lattice).lattice.scale(&Rat::new(1, 2)).unwrap(),
    );
    let poly = PolyExpr::BoxClosed {
        space,
        bounds: vec![(Rat::new(-1, 2), Rat::new(1, 2)); 2],
    };
    let window = PolyExpr::BoxClosed {
        space,
        bounds: vec![(Rat::from_int(-6), Rat::from_int(6)); 2],
    };
    let field_ty = |lattice, poly: &PolyExpr| Ty::Bandlimited {
        poly: poly.clone(),
        lattice,
        window: window.clone(),
    };
    let coarse = field_ty(lattice, &poly);
    let fine_ty = field_ty(fine, &poly);
    let shift = RatVec::from_ints(&[1, 0]);
    let shifted = PolyExpr::Translate {
        poly: Box::new(poly.clone()),
        shift: shift.clone(),
    };
    // Exercise ambient coordinate conversion between distinct IDs for the same lattice.
    let alias = p.add_lattice("fine_alias", space, p.lattice(fine).lattice.clone());
    let alias_ty = field_ty(alias, &shifted);
    let mod_ty = field_ty(fine, &shifted);
    let combined = field_ty(
        fine,
        &PolyExpr::Union(Box::new(poly.clone()), Box::new(shifted)),
    );
    add_square_kernel(&mut p, &coarse, lattice, &poly, &window);
    add_square_scalars(&mut p, &coarse);
    let f = || Expr::var("f");
    let resample = |field, out_lattice| {
        Expr::new(ExprKind::BandlimitedResample {
            field: Box::new(field),
            out_lattice,
        })
    };
    let modulate = |field| {
        Expr::new(ExprKind::BandlimitedModulate {
            field: Box::new(field),
            shift: shift.clone(),
        })
    };
    for (name, ret, body) in [
        ("fine", fine_ty.clone(), resample(f(), fine)),
        ("shift", alias_ty.clone(), resample(modulate(f()), alias)),
    ] {
        function(
            &mut p,
            name,
            vec![],
            vec![ArgDecl::new("f", coarse.clone())],
            ret,
            body,
        );
    }
    for (name, ret, body) in [
        ("cross", Ty::Complex, field_inner(Expr::var("g"))),
        (
            "combined",
            combined.clone(),
            Expr::new(ExprKind::BandlimitedAdd {
                lhs: Box::new(f()),
                rhs: Box::new(Expr::var("g")),
                subtract: false,
            }),
        ),
    ] {
        function(
            &mut p,
            name,
            vec![],
            vec![
                ArgDecl::new("f", fine_ty.clone()),
                ArgDecl::new("g", alias_ty.clone()),
            ],
            ret,
            body,
        );
    }
    function(
        &mut p,
        "mod_fine",
        vec![],
        vec![ArgDecl::new("f", fine_ty)],
        mod_ty,
        modulate(f()),
    );
    add_field_evaluator(&mut p, "eval", coarse, space);
    add_field_evaluator(&mut p, "eval_both", combined, space);
    (p, space)
}

#[test]
fn square_bandlimited_hilbert_space() {
    use std::f64::consts::{PI, TAU};
    let (p, space) = square_program();
    let ctx = Context::new();
    let mut eval = Evaluator::new(&ctx, &p);
    let args = [eval.call("make", &[], &[]).unwrap()];
    let Value::Float(norm) = eval.call("norm", &[], &args).unwrap() else {
        panic!()
    };
    assert!((norm * norm - 1.0).abs() < 1e-12);
    assert!((complex(eval.call("energy", &[], &args).unwrap()) - Complex::ONE).norm() < 1e-12);
    assert!((complex(eval.call("phase", &[], &args).unwrap()) + Complex::I).norm() < 1e-12);
    assert!(matches!(
        eval.call("bad", &[], &args),
        Err(EvalError::DivisionByZero)
    ));
    let scaled = eval.call("scaled", &[], &args).unwrap();
    assert_eq!(scaled, eval.call("raw", &[], &args).unwrap());
    let zero = eval.call("zero", &[], &args).unwrap();
    let point = |x, y| Value::VecR {
        space,
        coords: vec![x, y],
    };
    let x = point(0.23, -0.37);
    let base = complex(
        eval.call("eval", &[], &[args[0].clone(), x.clone()])
            .unwrap(),
    );
    assert!(
        (complex(eval.call("eval", &[], &[scaled, x.clone()]).unwrap()) - base * 1.5).norm()
            < 1e-12
    );
    assert_eq!(
        complex(eval.call("eval", &[], &[zero, x]).unwrap()),
        Complex::ZERO
    );
    let fields = [
        eval.call("fine", &[], &args).unwrap(),
        eval.call("shift", &[], &args).unwrap(),
    ];
    for op in ["combined", "cross"] {
        assert!(
            matches!(eval.call(op,&[],&[args[0].clone(),fields[1].clone()]),Err(EvalError::TypeMismatch(msg)) if msg=="Bandlimited lattice mismatch")
        );
    }
    let shifted_fine = eval.call("mod_fine", &[], &fields[..1]).unwrap();
    let both = eval.call("combined", &[], &fields).unwrap();
    let sinc = |x: f64| {
        if x == 0.0 {
            1.0
        } else {
            (PI * x).sin() / (PI * x)
        }
    };
    let expected = |x, y| (Complex::ONE + Complex::exp_i(TAU * x)) * (sinc(x) * sinc(y));
    let (Value::Bandlimited(sum), Value::Bandlimited(other)) = (&both, &shifted_fine) else {
        panic!()
    };
    assert_eq!(sum.samples.len(), 625);
    for (k, v) in &sum.samples.entries {
        let (x, y) = (k[0] as f64 / 2.0, k[1] as f64 / 2.0);
        assert!((complex(v.clone()) - expected(x, y)).norm() < 1e-12);
        assert!(
            (complex(other.samples.get(k).unwrap().clone())
                - Complex::exp_i(TAU * x) * (sinc(x) * sinc(y)))
            .norm()
                < 1e-12
        );
    }
    for (x, y) in [(0.23, 0.5), (-0.32, -0.51), (0.75, 1.5)] {
        let val = complex(
            eval.call("eval_both", &[], &[both.clone(), point(x, y)])
                .unwrap(),
        );
        assert!(
            (val - expected(x, y)).norm() < 1e-3,
            "{val} vs {}",
            expected(x, y)
        );
    }
    // At half-grid points the even indices contribute 1 and odd indices
    // contribute +/- the truncated sinc-squared series along each axis.
    let odd = (1..=11)
        .step_by(2)
        .map(|i| 8.0 / (PI * f64::from(i)).powi(2))
        .sum::<f64>();
    let cross = complex(eval.call("cross", &[], &fields).unwrap());
    assert!(cross.norm() < 0.017);
    assert!((cross - Complex::from_real((1.0 - odd * odd) / 4.0)).norm() < 1e-12);
}

#[test]
fn squared_norms_and_ambient_coordinates() {
    let ctx = Context::new();
    let mut p = Program::new();
    let hex = Lattice::hexagonal_a2();
    let space = p.add_space("Hex2", hex.space().clone());
    let fine = p.add_lattice("Fine", space, hex.scale(&Rat::new(1, 2)).unwrap());
    let coarse = p.add_lattice("Coarse", space, hex);
    let coset = p.add_coset("C", fine, coarse);
    let vector = Expr::new(ExprKind::VecLit {
        space,
        elements: vec![Expr::float(2.0), Expr::float(3.0)],
    });
    let coordinate = |v, axis| {
        Expr::new(ExprKind::VecCoord {
            vec: Box::new(v),
            axis,
        })
    };
    let sum = |body| {
        Expr::new(ExprKind::ClosedSum {
            var: "n".into(),
            dom: box_dom(space, fine, &[(0, 1), (0, 0)]),
            body: Box::new(body),
        })
    };
    let representative = Expr::new(ExprKind::CosetLit {
        coset,
        coords: vec![0, 1],
    });
    let cases = [
        (
            "complex",
            Expr::unary(UnaryOp::NormSq, Expr::complex(Complex::new(3.0, -4.0))),
            25.0,
        ),
        ("vector", Expr::unary(UnaryOp::NormSq, vector.clone()), 19.0),
        ("component", coordinate(vector.clone(), 1), 3.0),
        ("index_component", sum(coordinate(Expr::var("n"), 0)), 1.5),
        (
            "index_norm",
            sum(Expr::unary(UnaryOp::Norm, Expr::var("n"))),
            1.5,
        ),
        (
            "index_squared",
            sum(Expr::unary(UnaryOp::NormSq, Expr::var("n"))),
            1.25,
        ),
        ("coset_component", coordinate(representative, 1), 0.5),
    ];
    for (name, body, _) in &cases {
        function(&mut p, name, vec![], vec![], Ty::Float, body.clone());
    }
    function(
        &mut p,
        "bad_axis",
        vec![],
        vec![],
        Ty::Float,
        coordinate(vector, 2),
    );
    let mut eval = Evaluator::new(&ctx, &p);
    for mode in [ClosedSumMode::DiscreteBrion, ClosedSumMode::BruteForce] {
        eval.set_closed_sum_mode(mode);
        for (name, _, expected) in &cases {
            assert_float(&eval.call(name, &[], &[]).unwrap(), *expected);
        }
    }
    assert!(
        eval.call("bad_axis", &[], &[])
            .unwrap_err()
            .to_string()
            .contains("vector coordinate out of range")
    );
}

#[test]
fn bandlimited_squared_norm_weights_samples_by_determinant() {
    let ctx = Context::new();
    let (mut p, space, z) = setup(1);
    let lattice = p.add_lattice(
        "Fine",
        space,
        p.lattice(z).lattice.scale(&Rat::new(1, 2)).unwrap(),
    );
    let window = PolyExpr::BoxClosed {
        space,
        bounds: vec![(Rat::from_int(-1), Rat::from_int(1))],
    };
    let field = Expr::new(ExprKind::BandlimitedMake {
        poly: PolyExpr::BoxClosed {
            space,
            bounds: vec![(Rat::new(-1, 4), Rat::new(1, 4))],
        },
        lattice,
        window,
        samples: Box::new(Expr::new(ExprKind::TableFor {
            var: "k".into(),
            dom: box_dom(space, lattice, &[(-1, 1)]),
            layout: LayoutHint::Affine,
            body: Box::new(Expr::complex(Complex::new(2.0, -1.0))),
        })),
    });
    function(
        &mut p,
        "energy",
        vec![],
        vec![],
        Ty::Float,
        Expr::unary(UnaryOp::NormSq, field),
    );
    let energy = Evaluator::new(&ctx, &p).call("energy", &[], &[]).unwrap();
    // Five samples with squared magnitude five and lattice determinant 1/2.
    assert_float(&energy, 12.5);
}

#[test]
fn assertions_report_spans_and_continue_after_failures() {
    let ctx = Context::new();
    let mut p = Program::new();
    let span = Span::new(7, 21);
    let space = p.add_space("Hex2", Lattice::hexagonal_a2().space().clone());
    let vector = |x, y| {
        Expr::new(ExprKind::VecLit {
            space,
            elements: vec![Expr::float(x), Expr::float(y)],
        })
    };
    let near = |a: Expr, b: Expr, tol: Expr| AssertKind::Near {
        lhs: a.into(),
        rhs: b.into(),
        tol: tol.into(),
    };
    let boolean = |ok| AssertKind::Bool(Expr::new(ExprKind::BoolLit(ok)).into());
    let equal = |a: Expr, b: Expr| AssertKind::Eq(a.into(), b.into());
    let mut add = |name: &str, kind| {
        p.add_test(TestDef {
            name: name.into(),
            body: Expr::with_span(ExprKind::Assert(kind), span),
            span: Span::default(),
        });
    };
    add("false", boolean(false));
    add("unequal", equal(Expr::int(3), Expr::float(4.0)));
    add(
        "far",
        near(vector(1.0, 1.0), vector(0.0, 0.0), Expr::float(1.5)),
    );
    for t in [-1.0, f64::INFINITY, f64::NAN] {
        add(
            &format!("invalid {t}"),
            near(Expr::int(0), Expr::int(0), Expr::float(t)),
        );
    }
    add(
        "nan",
        near(vector(f64::NAN, 0.0), vector(0.0, 0.0), Expr::int(0)),
    );
    add("true", boolean(true));
    add(
        "mixed",
        equal(Expr::int(3), Expr::complex(Complex::from_real(3.0))),
    );
    add(
        "boundary",
        near(
            Expr::float(1.0),
            Expr::complex(Complex::new(1.0, 2.0)),
            Expr::int(2),
        ),
    );
    add(
        "hex",
        near(vector(1.0, -1.0), vector(0.0, 0.0), Expr::int(1)),
    );

    let results = eval_all_tests_with_max_ops(&ctx, &p, 100_000);
    assert_eq!(results.len(), p.tests.len());
    for ((name, result), test) in results.iter().zip(&p.tests) {
        assert_eq!(name, &test.name);
        let expected = match name.as_str() {
            "false" => "condition evaluated to false",
            "unequal" => "left != right\n  left:  3\n  right: 4.0",
            "far" => "> tol = 1.5e0\n  left:  [1.0, 1.0]",
            "nan" => "|left - right| = NaN",
            n if n.starts_with("invalid") => "invalid negative or non-finite tolerance",
            _ => {
                result.as_ref().unwrap();
                continue;
            }
        };
        let err = result.as_ref().unwrap_err();
        let EvalError::AssertionFailed {
            span: actual,
            message,
        } = err
        else {
            panic!("{err}")
        };
        assert_eq!(*actual, span);
        assert!(message.contains(expected), "{message}");
        assert_eq!(err.to_string(), format!("assertion failed: {message}"));
    }
    eval_test_with_max_ops(&ctx, &p, 7, 0).unwrap();
    assert!(Evaluator::new(&ctx, &p).eval_test(p.tests.len()).is_err());
}

// Build these programs directly in the IR so the reference interpreter is
// tested independently of syntax lowering and code generation.
fn quasi(source: &DomExpr, target: &DomExpr, outputs: Vec<PresburgerExpr>) -> AffExpr {
    AffExpr::QuasiAffine {
        source: source.clone().into(),
        target: target.clone().into(),
        param_names: vec![],
        outputs,
        mode: AffCoordMode::Component,
    }
}

fn offset_map(source: &DomExpr, target: &DomExpr, delta: &[i64]) -> AffExpr {
    use PresburgerExpr::{Add, Const, Coord};
    let outputs = delta
        .iter()
        .enumerate()
        .map(|(axis, &d)| Add(Coord(axis).into(), Const(Rat::from_int(d)).into()))
        .collect();
    quasi(source, target, outputs)
}

fn aff_apply(aff: &AffExpr, arg: IndexExpr) -> Expr {
    Expr::new(ExprKind::AffApply {
        aff: aff.clone().into(),
        arg,
    })
}

fn aff_index(table: Expr, aff: &AffExpr, index: IndexExpr) -> Expr {
    Expr::new(ExprKind::AffIndex {
        table: table.into(),
        aff: aff.clone().into(),
        index,
    })
}

fn tabulate(var: &str, dom: &DomExpr, body: Expr) -> Expr {
    Expr::new(ExprKind::TableFor {
        var: var.into(),
        dom: dom.clone(),
        body: body.into(),
        layout: LayoutHint::Affine,
    })
}

// Check both directions at every source point. Give each destination its own
// tag so the lookup is checked independently of the returned Index value.
fn assert_bijection(
    program: &Program,
    aff: &AffExpr,
    lattices: (LatticeId, LatticeId),
    pairs: &[(Vec<i64>, Vec<i64>)],
) {
    let ctx = Context::new();
    for inverse in [false, true] {
        let mut p = program.clone();
        let (map, src, dst) = if inverse {
            (AffExpr::Inverse(aff.clone().into()), lattices.1, lattices.0)
        } else {
            (aff.clone(), lattices.0, lattices.1)
        };
        let (source, target) = p.aff_endpoints(&map);
        let arg = IndexExpr::var("x", p.lattice(src).lattice.dim());
        let body = Expr::new(ExprKind::Tuple(vec![
            aff_apply(&map, arg.clone()),
            aff_index(Expr::var("tags"), &map, arg),
        ]));
        function(
            &mut p,
            "map",
            vec![],
            vec![ArgDecl::new("tags", table_ty(target.clone(), Ty::Int))],
            table_ty(source.clone(), Ty::Tuple(vec![Ty::Index(target), Ty::Int])),
            tabulate("x", &source, body),
        );
        let mut tags = TableValue {
            lattice: dst,
            entries: BTreeMap::new(),
        };
        let mut expected = TableValue {
            lattice: src,
            entries: BTreeMap::new(),
        };
        for (i, (a, b)) in pairs.iter().enumerate() {
            let (x, y) = if inverse { (b, a) } else { (a, b) };
            let ambient = p
                .lattice(dst)
                .lattice
                .to_ambient_coords(&RatVec::from_ints(y))
                .unwrap();
            let point = Value::Index {
                lattice: dst,
                lattice_coords: y.clone(),
                ambient_coords: ambient.to_f64_vec(),
            };
            let tag = Value::Int(10 + i as i64);
            tags.entries.insert(y.clone(), tag.clone());
            expected
                .entries
                .insert(x.clone(), Value::Tuple(vec![point, tag]));
        }
        let result = eval_function(&ctx, &p, "map", &[], &[Value::Table(tags)]).unwrap();
        assert_eq!(table(result), expected, "inverse = {inverse}");
    }
}

fn tiling(p: &mut Program, s: SpaceId, line: LatticeId) -> (SpaceId, LatticeId, AffExpr) {
    use PresburgerExpr::{Coord, Div, Mod};
    let plane = p.add_space("R2", AmbientSpace::euclidean(2));
    let grid = p.add_lattice("Z2", plane, Lattice::standard(p.space(plane).space.clone()));
    let map = quasi(
        &box_dom(s, line, &[(0, 11)]),
        &box_dom(plane, grid, &[(0, 2), (0, 3)]),
        vec![Div(Coord(0).into(), 4), Mod(Coord(0).into(), 4)],
    );
    (plane, grid, map)
}

#[test]
fn cute_tiling_and_inverse() {
    let (mut p, s, line) = setup(1);
    let (_, grid, map) = tiling(&mut p, s, line);
    let pairs = (0..12)
        .map(|i| (vec![i], vec![i / 4, i % 4]))
        .collect::<Vec<_>>();
    assert_bijection(&p, &map, (line, grid), &pairs);
}

#[test]
fn piecewise_toroidal_wrap_east_and_inverse() {
    let (mut p, s, l) = setup(2);
    let grid = box_dom(s, l, &[(0, 3), (0, 2)]);
    let left = box_dom(s, l, &[(0, 2), (0, 2)]);
    let edge = box_dom(s, l, &[(3, 3), (0, 2)]);
    let wrap = AffExpr::Piecewise {
        source: grid.clone().into(),
        target: grid.clone().into(),
        arms: vec![
            (left.clone(), offset_map(&left, &grid, &[1, 0])),
            (edge.clone(), offset_map(&edge, &grid, &[-3, 0])),
        ],
    };
    let id = p.add_aff("wrap_east", vec![], grid.clone(), grid, wrap);
    let east = AffExpr::Ref {
        id,
        param_args: vec![],
    };
    let pairs = (0..4)
        .flat_map(|i| (0..3).map(move |j| (vec![i, j], vec![(i + 1) % 4, j])))
        .collect::<Vec<_>>();
    assert_bijection(&p, &east, (l, l), &pairs);
}

fn components(p: &Program, lattice: LatticeId, ambient: &RatVec) -> Vec<i64> {
    p.lattice(lattice)
        .lattice
        .to_lattice_coords(ambient)
        .unwrap()
        .as_slice()
        .iter()
        .map(|x| {
            assert!(x.is_integer());
            i64::try_from(x.num()).unwrap()
        })
        .collect()
}

#[test]
fn nonstandard_lattice_components_and_ambient_half_shifts() {
    use PresburgerExpr::{Add, Const, Coord};
    let (mut p, s, z) = setup(2);
    let l2 = p.add_lattice(
        "L2",
        s,
        Lattice::from_int_cols(p.space(s).space.clone(), &[&[1, 1], &[1, 4]]).unwrap(),
    );
    let src = box_dom(s, z, &[(0, 1), (0, 1)]);
    // Component identity changes the physical point on this index-three lattice.
    let map =
        AffExpr::OntoImage(quasi(&src, &DomExpr::Universe(l2), vec![Coord(0), Coord(1)]).into());
    let pairs = [[0, 0], [0, 1], [1, 0], [1, 1]].map(|k| (k.to_vec(), k.to_vec()));
    assert_bijection(&p, &map, (z, l2), &pairs);

    let (mut p, s, z) = setup(3);
    let bcc = p.add_lattice("BCC", s, Lattice::bcc_3d());
    let src = box_dom(s, z, &[(0, 1); 3]);
    let half = Rat::new(1, 2);
    let map = AffExpr::OntoImage(
        AffExpr::QuasiAffine {
            source: src.into(),
            target: DomExpr::Universe(bcc).into(),
            param_names: vec![],
            outputs: (0..3)
                .map(|axis| Add(Coord(axis).into(), Const(half.clone()).into()))
                .collect(),
            mode: AffCoordMode::Ambient,
        }
        .into(),
    );
    let shift = RatVec::new(vec![half; 3]);
    let pairs = (0..8)
        .map(|i| {
            let x = vec![i & 1, (i >> 1) & 1, i >> 2];
            let y = RatVec::from_ints(&x).add(&shift).unwrap();
            (x, components(&p, bcc, &y))
        })
        .collect::<Vec<_>>();
    assert_bijection(&p, &map, (z, bcc), &pairs);
}

// Compare the exact keys, the first moment and the cardinality across consumers.
fn check_domain(program: &Program, dom: &DomExpr, lattice: LatticeId, points: Vec<Vec<i64>>) {
    let mut p = program.clone();
    let moment = coord("p", 0);
    let body = Expr::new(ExprKind::Tuple(vec![
        tabulate("p", dom, moment.clone()),
        Expr::new(ExprKind::Sum {
            var: "p".into(),
            dom: dom.clone(),
            body: moment.clone().into(),
        }),
        Expr::new(ExprKind::ClosedSum {
            var: "p".into(),
            dom: dom.clone(),
            body: moment.into(),
        }),
        Expr::new(ExprKind::Card(dom.clone())),
    ]));
    function(
        &mut p,
        "measure",
        vec![],
        vec![],
        Ty::Tuple(vec![
            table_ty(dom.clone(), Ty::Int),
            Ty::Int,
            Ty::Int,
            Ty::Int,
        ]),
        body,
    );
    let sum = Value::Int(points.iter().map(|k| k[0]).sum());
    let count = Value::Int(points.len() as i64);
    let entries = points
        .into_iter()
        .map(|k| {
            let value = Value::Int(k[0]);
            (k, value)
        })
        .collect();
    let expected = Value::Table(TableValue { lattice, entries });
    assert_eq!(
        eval_function(&Context::new(), &p, "measure", &[], &[]).unwrap(),
        Value::Tuple(vec![expected, sum.clone(), sum, count])
    );
}

#[test]
fn tiling_image_and_preimage_choose_the_result_lattice() {
    let (mut p, s, line) = setup(1);
    let (plane, grid, aff) = tiling(&mut p, s, line);
    let image = DomExpr::Image {
        aff: aff.clone().into(),
        dom: box_dom(s, line, &[(3, 8)]).into(),
    };
    check_domain(
        &p,
        &image,
        grid,
        (3..=8).map(|i| vec![i / 4, i % 4]).collect(),
    );
    let preimage = DomExpr::Preimage {
        aff: aff.into(),
        dom: box_dom(plane, grid, &[(0, 2), (1, 2)]).into(),
    };
    check_domain(
        &p,
        &preimage,
        line,
        [1, 2, 5, 6, 9, 10].map(|i| vec![i]).into(),
    );
}

#[test]
fn stencil_halo_from_neighbor_images() {
    let (p, s, l) = setup(2);
    let tile = box_dom(s, l, &[(0, 4), (0, 2)]);
    let images = [[0, 1], [0, -1], [1, 0], [-1, 0]].map(|delta| DomExpr::Image {
        aff: offset_map(&tile, &DomExpr::Universe(l), &delta).into(),
        dom: tile.clone().into(),
    });
    let neighbors = images
        .into_iter()
        .reduce(|a, b| DomExpr::Union(a.into(), b.into()))
        .unwrap();
    let halo = DomExpr::Subtract(neighbors.into(), tile.into());
    let horizontal = (0..5).flat_map(|i| [vec![i, -1], vec![i, 3]]);
    let vertical = (0..3).flat_map(|j| [vec![-1, j], vec![5, j]]);
    check_domain(&p, &halo, l, horizontal.chain(vertical).collect());
}

#[test]
fn recurrence_through_mapped_neighbors() {
    let (mut p, s, l) = setup(2);
    let grid = box_dom(s, l, &[(0, 5); 2]);
    let interior = box_dom(s, l, &[(1, 5); 2]);
    let boundary = DomExpr::Subtract(grid.clone().into(), interior.clone().into());
    let mut neighbor = |name: &str, delta: &[i64]| {
        let shift = offset_map(&interior, &grid, delta);
        let id = p.add_aff(name, vec![], interior.clone(), grid.clone(), shift);
        AffExpr::Ref {
            id,
            param_args: vec![],
        }
    };
    let west = neighbor("west", &[-1, 0]);
    let south = neighbor("south", &[0, -1]);
    let mapped = Expr::binary(
        BinaryOp::Add,
        aff_index(Expr::var("dp"), &west, IndexExpr::var("p", 2)),
        aff_index(Expr::var("dp"), &south, IndexExpr::var("p", 2)),
    );
    let views = Expr::binary(
        BinaryOp::Add,
        at_point(pullback(Expr::var("dp"), &west), IndexExpr::var("p", 2)),
        at_point(pullback(Expr::var("dp"), &south), IndexExpr::var("p", 2)),
    );
    let direct = Expr::binary(
        BinaryOp::Add,
        index("dp", "p", &[-1, 0]),
        index("dp", "p", &[0, -1]),
    );
    let cycle = aff_index(
        Expr::var("dp"),
        &AffExpr::Identity(interior.clone().into()),
        IndexExpr::var("p", 2),
    );
    for (name, body) in [
        ("direct", direct),
        ("mapped", mapped),
        ("views", views),
        ("cycle", cycle),
    ] {
        function(
            &mut p,
            name,
            vec![],
            vec![],
            table_ty(grid.clone(), Ty::Int),
            Expr::new(ExprKind::RecTable {
                name: "dp".into(),
                var: "p".into(),
                elem_ty: Ty::Int.into(),
                dom: grid.clone().into(),
                arms: vec![(boundary.clone(), Expr::int(1)), (interior.clone(), body)],
                layout: LayoutHint::Affine,
                schedule_hint: None,
            }),
        );
    }
    let ctx = Context::new();
    let mut eval = Evaluator::new(&ctx, &p);
    let actual = table(eval.call("mapped", &[], &[]).unwrap());
    assert_eq!(actual, table(eval.call("direct", &[], &[]).unwrap()));
    assert_eq!(actual, table(eval.call("views", &[], &[]).unwrap()));
    assert_eq!(actual.get(&[5, 5]), Some(&Value::Int(252)));
    assert!(
        matches!(eval.call("cycle", &[], &[]), Err(EvalError::CyclicRecurrence(name)) if name == "dp")
    );
}

#[test]
fn oscillatory_closed_sum_hoists_aff_index() {
    let (mut p, s, l) = setup(1);
    let dom = DomExpr::PolyAtLattice {
        lattice: l,
        poly: PolyExpr::ParamBox {
            space: s,
            bounds: vec![(ParamAff::constant(0), ParamAff::var("N"))],
            half_open: true,
        },
    };
    let keys = box_dom(s, l, &[(1, 3)]);
    let shift = offset_map(&box_dom(s, l, &[(0, 2)]), &keys, &[1]);
    let coefficient = aff_index(
        Expr::var("weights"),
        &shift,
        IndexExpr::constant(RatVec::from_ints(&[1])),
    );
    let phase = Expr::binary(
        BinaryOp::Mul,
        Expr::float(std::f64::consts::FRAC_PI_2),
        Expr::unary(UnaryOp::IntToFloat, coord("i", 0)),
    );
    let body = Expr::binary(
        BinaryOp::Mul,
        coefficient.clone(),
        Expr::unary(UnaryOp::ExpI, phase),
    );
    let arg = ArgDecl::new("weights", table_ty(keys, Ty::Float));
    function(
        &mut p,
        "wave",
        vec![ParamDecl::new("N")],
        vec![arg.clone()],
        Ty::Complex,
        Expr::new(ExprKind::ClosedSum {
            var: "i".into(),
            dom,
            body: body.into(),
        }),
    );
    // With no iterations, the result type must come from both fields of
    // the (mapped index, weight) pair without evaluating either expression.
    let point = aff_apply(&shift, IndexExpr::var("i", 1));
    let pair = Expr::new(ExprKind::Tuple(vec![point, coefficient]));
    function(
        &mut p,
        "empty",
        vec![],
        vec![arg],
        Ty::Float,
        Expr::new(ExprKind::Sum {
            var: "i".into(),
            dom: DomExpr::Empty(l),
            body: Expr::new(ExprKind::TupleField(pair.into(), 1)).into(),
        }),
    );
    let ctx = Context::new();
    let args = [Value::Table(TableValue {
        lattice: l,
        entries: [
            (vec![1], Value::Float(1.)),
            (vec![2], Value::Float(3.25)),
            (vec![3], Value::Float(7.)),
        ]
        .into(),
    })];
    assert_eq!(
        eval_function(&ctx, &p, "empty", &[], &args).unwrap(),
        Value::Float(0.)
    );
    oscillatory::reference(&ctx, &p, "wave", &[10], &args);
    // Full periods cancel, leaving only the first sample. The operation
    // quota rules out falling back to a fresh table lookup at each point.
    let result = eval_function_with_max_ops(&ctx, &p, "wave", &[100_001], &args, 100_000).unwrap();
    assert!((complex(result) - Complex::from_real(3.25)).norm() < 1e-9);
}

#[test]
fn named_morphism_specializes_callee_arguments_and_declared_target() {
    use PresburgerExpr::{Add, Coord, Param};
    let (mut p, s, l) = setup(1);
    let source = box_dom(s, l, &[(0, 3)]);
    let target_id = p.add_dom_constrained(
        "range",
        l,
        vec![ParamDecl::new("start")],
        vec![ParamConstraint::le("start", 9)],
        DomExpr::PolyAtLattice {
            lattice: l,
            poly: PolyExpr::ParamBox {
                space: s,
                bounds: vec![(
                    ParamAff::var("start"),
                    ParamAff::new(vec![("start".into(), 1)], 3),
                )],
                half_open: false,
            },
        },
    );
    let target = DomExpr::Ref {
        id: target_id,
        param_args: vec![ParamAff::var("k")],
    };
    let id = p.add_aff_constrained(
        "shift",
        vec![ParamDecl::new("k")],
        vec![ParamConstraint::ge("k", 1)],
        source.clone(),
        target,
        AffExpr::QuasiAffine {
            source: source.clone().into(),
            target: DomExpr::Universe(l).into(),
            param_names: vec!["k".into()],
            outputs: vec![Add(Coord(0).into(), Param("k".into()).into())],
            mode: AffCoordMode::Component,
        },
    );
    let shift = AffExpr::Ref {
        id,
        param_args: vec![ParamAff::new(vec![("n".into(), 2)], 1)],
    };
    let forward = aff_apply(&shift, IndexExpr::constant(RatVec::from_ints(&[2])));
    // Inverting is valid only after narrowing the literal's target to the
    // declaration. The table expression is computed directly at the lookup.
    let mut arg = IndexExpr::constant(RatVec::from_ints(&[3]));
    arg.param_terms.push(("n".into(), RatVec::from_ints(&[2])));
    let read = aff_index(
        tabulate("i", &source, coord("i", 0)),
        &AffExpr::Inverse(shift.clone().into()),
        arg,
    );
    let ty = Ty::Tuple(vec![Ty::Index(p.aff_endpoints(&shift).1), Ty::Int]);
    function(
        &mut p,
        "map",
        vec![ParamDecl::new("n")],
        vec![],
        ty,
        Expr::new(ExprKind::Tuple(vec![forward, read])),
    );
    let ctx = Context::new();
    let mut eval = Evaluator::new(&ctx, &p);
    for n in [0, 4, 1] {
        let k = 2 * n + 3;
        let point = Value::Index {
            lattice: l,
            lattice_coords: vec![k],
            ambient_coords: vec![k as f64],
        };
        assert_eq!(
            eval.call("map", &[n], &[]).unwrap(),
            Value::Tuple(vec![point, Value::Int(2)])
        );
    }
    for n in [-1, 5] {
        assert!(matches!(
            eval.call("map", &[n], &[]),
            Err(EvalError::ParamConstraintViolated(_))
        ));
    }
}

#[test]
fn composed_restricted_morphism_checks_endpoints() {
    use PresburgerExpr::{Coord, Scale};
    let (mut p, s, l) = setup(1);
    let src = box_dom(s, l, &[(0, 2)]);
    let dst = box_dom(s, l, &[(2, 6)]);
    let all = DomExpr::Universe(l);
    let first = AffExpr::Restrict {
        aff: offset_map(&all, &all, &[1]).into(),
        subdomain: src.clone().into(),
    };
    let second = quasi(&all, &all, vec![Scale(Rat::from_int(2), Coord(0).into())]);
    let composed = AffExpr::Then(first.into(), second.into());
    let map = AffExpr::WithTarget {
        aff: composed.clone().into(),
        target: dst.clone().into(),
    };
    let pair = (0..=2)
        .map(|i| (vec![i], vec![2 * (i + 1)]))
        .collect::<Vec<_>>();
    assert_bijection(&p, &AffExpr::OntoImage(map.into()), (l, l), &pair);

    let wrong_source = p.add_aff("wrong_source", vec![], all.clone(), dst, composed.clone());
    let wrong_target = p.add_aff("wrong_target", vec![], src.clone(), src, composed);
    for (name, id) in [
        ("bad_source", wrong_source),
        ("bad_target", wrong_target),
        ("unknown", AffId(99)),
    ] {
        let aff = AffExpr::Ref {
            id,
            param_args: vec![],
        };
        function(
            &mut p,
            name,
            vec![],
            vec![],
            Ty::Index(all.clone()),
            aff_apply(&aff, IndexExpr::constant(RatVec::zeros(1))),
        );
    }
    let ctx = Context::new();
    let mut eval = Evaluator::new(&ctx, &p);
    assert!(
        matches!(eval.call("bad_source", &[], &[]), Err(EvalError::InvalidArgs(msg)) if msg.contains("source"))
    );
    assert!(matches!(
        eval.call("bad_target", &[], &[]),
        Err(EvalError::Geom(_))
    ));
    assert!(
        matches!(eval.call("unknown", &[], &[]), Err(EvalError::InvalidArgs(msg)) if msg == "unknown morphism")
    );
}

#[test]
fn domain_and_morphism_share_the_recursion_limit() {
    let (mut p, s, l) = setup(1);
    let singleton = box_dom(s, l, &[(0, 0)]);
    let mut deep = singleton.clone();
    for _ in 0..256 {
        let id = p.add_dom("alias", l, vec![], deep);
        deep = DomExpr::Ref {
            id,
            param_args: vec![],
        };
    }
    // Adding one more edge takes the leaf from depth 256 to depth 257.
    let too_deep = DomExpr::Image {
        aff: AffExpr::Identity(singleton.clone().into()).into(),
        dom: deep.clone().into(),
    };
    let id = p.add_aff(
        "cycle",
        vec![],
        singleton.clone(),
        singleton.clone(),
        AffExpr::Identity(singleton.clone().into()),
    );
    let cycle = DomExpr::Preimage {
        aff: AffExpr::Ref {
            id,
            param_args: vec![],
        }
        .into(),
        dom: singleton.into(),
    };
    // The recursive edge is in the declared source, before the body is resolved.
    p.affs[id.0].source = cycle.clone();
    for (name, dom) in [("allowed", deep), ("deep", too_deep), ("cycle", cycle)] {
        function(
            &mut p,
            name,
            vec![],
            vec![],
            Ty::Int,
            Expr::new(ExprKind::Card(dom)),
        );
    }
    let ctx = Context::new();
    let mut eval = Evaluator::new(&ctx, &p);
    assert_eq!(eval.call("allowed", &[], &[]).unwrap(), Value::Int(1));
    for name in ["deep", "cycle"] {
        assert!(
            matches!(eval.call(name, &[], &[]), Err(EvalError::InvalidArgs(msg))
            if msg == "recursive domain or morphism definition")
        );
    }
}

fn fiber(aff: &AffExpr, point: Vec<ParamAff>) -> DomExpr {
    DomExpr::Fiber {
        aff: aff.clone().into(),
        point,
    }
}

fn over_fibers(p: &Program, aff: &AffExpr, body: impl FnOnce(DomExpr) -> Expr) -> Expr {
    let target = p.aff_endpoints(aff).1;
    let dim = p.lattice(p.aff_lattices(aff).1).lattice.dim();
    let param_names: Vec<_> = (0..dim).map(|i| format_fiber_param("y", 0, i)).collect();
    let point = param_names.iter().map(ParamAff::var).collect();
    tabulate(
        "y",
        &target,
        Expr::new(ExprKind::WithIndexParams {
            index: "y".into(),
            dom: target.clone().into(),
            param_names,
            body: body(fiber(aff, point)).into(),
        }),
    )
}

fn clamp_west(s: SpaceId, l: LatticeId, last: i64) -> AffExpr {
    let grid = box_dom(s, l, &[(0, last); 2]);
    let edge = box_dom(s, l, &[(0, 0), (0, last)]);
    let rest = box_dom(s, l, &[(1, last), (0, last)]);
    AffExpr::Piecewise {
        source: grid.clone().into(),
        target: grid.clone().into(),
        arms: vec![
            (edge.clone(), offset_map(&edge, &grid, &[0, 0])),
            (rest.clone(), offset_map(&rest, &grid, &[-1, 0])),
        ],
    }
}

#[test]
fn clamp_fibers_share_a_morphism_under_quota() {
    let (mut p, s, l) = setup(2);
    let clamp = clamp_west(s, l, 49);
    let (source, target) = p.aff_endpoints(&clamp);
    let aff = AffExpr::Ref {
        id: p.add_aff("clamp", vec![], source, target.clone(), clamp),
        param_args: vec![],
    };
    check_domain(
        &p,
        &fiber(&aff, vec![ParamAff::constant(0), ParamAff::constant(7)]),
        l,
        vec![vec![0, 7], vec![1, 7]],
    );
    let counts = over_fibers(&p, &aff, |dom| {
        Expr::new(ExprKind::Sum {
            var: "x".into(),
            dom,
            body: Expr::int(1).into(),
        })
    });
    function(
        &mut p,
        "counts",
        vec![],
        vec![],
        table_ty(target, Ty::Int),
        counts,
    );
    let result = table(
        eval_function_with_max_ops(&Context::new(), &p, "counts", &[], &[], 500_000).unwrap(),
    );
    assert_eq!(result.len(), 2500);
    for i in 0..50 {
        let count = match i {
            0 => 2,
            49 => 0,
            _ => 1,
        };
        for j in 0..50 {
            assert_eq!(result.get(&[i, j]), Some(&Value::Int(count)));
        }
    }
}

fn stride_two(source: &DomExpr, target: &DomExpr) -> AffExpr {
    use PresburgerExpr::{Coord, Scale};
    quasi(
        source,
        target,
        vec![Scale(Rat::from_int(2), Coord(0).into())],
    )
}

#[test]
fn stage_one_fibers_distinguish_empty_from_out_of_bounds() {
    let (mut p, s, z) = setup(1);
    let even = p.add_lattice(
        "even",
        s,
        p.lattice(z).lattice.scale(&Rat::from(2)).unwrap(),
    );
    let source = box_dom(s, z, &[(0, 3)]);
    // The target's lattice components are 0..=6, its ambient points are 0, 2, ..., 12.
    let stride = stride_two(&source, &box_dom(s, even, &[(0, 12)]));
    check_domain(
        &p,
        &fiber(&stride, vec![ParamAff::constant(4)]),
        z,
        vec![vec![2]],
    );
    check_domain(&p, &fiber(&stride, vec![ParamAff::constant(5)]), z, vec![]);
    for (name, point) in [
        ("count", vec![ParamAff::new(vec![("k".into(), 1)], 1)]),
        ("bad_dim", vec![]),
    ] {
        function(
            &mut p,
            name,
            vec![ParamDecl::new("k")],
            vec![],
            Ty::Int,
            Expr::new(ExprKind::Card(fiber(&stride, point))),
        );
    }
    let ctx = Context::new();
    let mut eval = Evaluator::new(&ctx, &p);
    assert_eq!(eval.call("count", &[5], &[]).unwrap(), Value::Int(1));
    assert_eq!(eval.call("count", &[4], &[]).unwrap(), Value::Int(0));
    assert!(matches!(eval.call("count", &[6], &[]), Err(EvalError::OutOfBounds(y)) if y == [7]));
    assert!(
        matches!(eval.call("bad_dim", &[0], &[]), Err(EvalError::InvalidArgs(msg)) if msg == "fiber point dimension mismatch")
    );
}

fn addition(p: &mut Program, plane: SpaceId, grid: LatticeId) -> AffExpr {
    use PresburgerExpr::{Add, Coord};
    let line = p.add_space("R1", AmbientSpace::euclidean(1));
    let z = p.add_lattice("Z1", line, Lattice::standard(p.space(line).space.clone()));
    let source = DomExpr::PolyAtLattice {
        lattice: grid,
        poly: PolyExpr::ParamBox {
            space: plane,
            bounds: vec![(ParamAff::constant(0), ParamAff::var("N")); 2],
            half_open: true,
        },
    };
    let target = DomExpr::PolyAtLattice {
        lattice: z,
        poly: PolyExpr::ParamBox {
            space: line,
            bounds: vec![(
                ParamAff::constant(0),
                ParamAff::new(vec![("N".into(), 2)], -2),
            )],
            half_open: false,
        },
    };
    let add = quasi(
        &source,
        &target,
        vec![Add(Coord(0).into(), Coord(1).into())],
    );
    AffExpr::Ref {
        id: p.add_aff("add", vec![ParamDecl::new("N")], source, target, add),
        param_args: vec![ParamAff::var("size")],
    }
}

#[test]
fn promoted_fiber_cardinalities_follow_the_tent_distribution() {
    let (mut p, s, l) = setup(2);
    let add = addition(&mut p, s, l);
    let counts = over_fibers(&p, &add, |dom| Expr::new(ExprKind::Card(dom)));
    let target = p.aff_endpoints(&add).1;
    function(
        &mut p,
        "tent",
        vec![ParamDecl::new("size")],
        vec![],
        table_ty(target, Ty::Int),
        counts,
    );
    let ctx = Context::new();
    let mut eval = Evaluator::new(&ctx, &p);
    // The graph depends on size even though it does not depend on the promoted y.
    for n in [1_i64, 7, 3, 7] {
        let t = table(eval.call("tent", &[n], &[]).unwrap());
        assert_eq!(t.lattice, p.aff_lattices(&add).1);
        assert_eq!(t.len(), (2 * n - 1) as usize);
        for y in 0..=2 * (n - 1) {
            assert_eq!(t.get(&[y]), Some(&Value::Int(n - (n - 1 - y).abs())));
        }
    }
}

#[test]
fn promotion_keeps_the_index_and_specializes_dependent_morphisms() {
    let (mut p, s, l) = setup(1);
    let target = box_dom(s, l, &[(0, 3)]);
    let name = format_fiber_param("y", 0, 0);
    // Here the promoted value really is part of the morphism's cache key.
    let constant = AffExpr::QuasiAffine {
        source: box_dom(s, l, &[(0, 1)]).into(),
        target: target.clone().into(),
        param_names: vec![name.clone()],
        outputs: vec![PresburgerExpr::Param(name)],
        mode: AffCoordMode::Component,
    };
    let counts = over_fibers(&p, &constant, |dom| {
        Expr::new(ExprKind::Tuple(vec![
            Expr::var("y"),
            Expr::new(ExprKind::Card(dom)),
        ]))
    });
    let index_ty = Ty::Index(target.clone());
    function(
        &mut p,
        "dependent",
        vec![],
        vec![],
        table_ty(target.clone(), Ty::Tuple(vec![index_ty.clone(), Ty::Int])),
        counts,
    );
    function(
        &mut p,
        "arity",
        vec![],
        vec![ArgDecl::new("y", index_ty)],
        Ty::Int,
        Expr::new(ExprKind::WithIndexParams {
            index: "y".into(),
            dom: target.into(),
            param_names: vec![],
            body: Expr::int(0).into(),
        }),
    );
    let ctx = Context::new();
    let mut eval = Evaluator::new(&ctx, &p);
    let t = table(eval.call("dependent", &[], &[]).unwrap());
    for y in 0..4 {
        let index = Value::Index {
            lattice: l,
            lattice_coords: vec![y],
            ambient_coords: vec![y as f64],
        };
        assert_eq!(
            t.get(&[y]),
            Some(&Value::Tuple(vec![index.clone(), Value::Int(2)]))
        );
        assert!(
            matches!(eval.call("arity", &[], &[index]), Err(EvalError::InvalidArgs(msg)) if msg == "WithIndexParams arity mismatch")
        );
    }
}

fn closed_fiber_weights(dom: DomExpr) -> Expr {
    use BinaryOp::{Add, Mul, Sub};
    let polynomial = Expr::binary(
        Add,
        Expr::binary(Mul, coord("x", 0), coord("x", 1)),
        coord("y", 0),
    );
    let argument = Expr::binary(
        Add,
        Expr::binary(Sub, coord("x", 0), coord("x", 1)),
        coord("y", 0),
    );
    let angle = Expr::binary(
        Mul,
        Expr::float(0.25),
        Expr::unary(UnaryOp::IntToFloat, argument),
    );
    let closed = |body: Expr| {
        Expr::new(ExprKind::ClosedSum {
            var: "x".into(),
            dom: dom.clone(),
            body: body.into(),
        })
    };
    Expr::new(ExprKind::Tuple(vec![
        closed(polynomial),
        closed(Expr::unary(UnaryOp::ExpI, angle)),
        Expr::param(format_fiber_param("y", 0, 0)),
    ]))
}

#[test]
fn closed_fiber_sums_use_outer_coordinates_in_polynomials_and_phases() {
    let (mut p, s, l) = setup(2);
    let add = addition(&mut p, s, l);
    let body = over_fibers(&p, &add, closed_fiber_weights);
    let target = p.aff_endpoints(&add).1;
    function(
        &mut p,
        "weights",
        vec![ParamDecl::new("size")],
        vec![],
        table_ty(target, Ty::Tuple(vec![Ty::Int, Ty::Complex, Ty::Int])),
        body,
    );
    let ctx = Context::new();
    let mut fast = Evaluator::new(&ctx, &p).with_closed_sum_mode(ClosedSumMode::DiscreteBrion);
    let mut slow = Evaluator::new(&ctx, &p).with_closed_sum_mode(ClosedSumMode::BruteForce);
    let actual = table(fast.call("weights", &[8], &[]).unwrap());
    let expected = table(slow.call("weights", &[8], &[]).unwrap());
    assert_eq!(actual.len(), 15);
    for y in 0..15 {
        let (Some(Value::Tuple(a)), Some(Value::Tuple(b))) = (actual.get(&[y]), expected.get(&[y]))
        else {
            panic!("missing weights at {y}");
        };
        assert_eq!(a[0], b[0], "polynomial at {y}");
        assert!(
            (complex(a[1].clone()) - complex(b[1].clone())).norm() < 1e-10,
            "phase at {y}"
        );
        assert_eq!(a[2], Value::Int(y));
    }
}

#[test]
fn closed_sums_on_a_large_fiber_avoid_enumeration() {
    let (mut p, s, l) = setup(2);
    let add = addition(&mut p, s, l);
    let target = p.aff_endpoints(&add).1;
    let name = format_fiber_param("y", 0, 0);
    let slice = fiber(&add, vec![ParamAff::var(&name)]);
    function(
        &mut p,
        "diagonal",
        vec![ParamDecl::new("size")],
        vec![ArgDecl::new("y", Ty::Index(target.clone()))],
        Ty::Tuple(vec![Ty::Int, Ty::Complex, Ty::Int]),
        Expr::new(ExprKind::WithIndexParams {
            index: "y".into(),
            dom: target.into(),
            param_names: vec![name],
            body: closed_fiber_weights(slice).into(),
        }),
    );
    // On the central diagonal (i, n - i), the phase is exactly i/2.
    let n = 100_000;
    let y = Value::Index {
        lattice: p.aff_lattices(&add).1,
        lattice_coords: vec![n],
        ambient_coords: vec![n as f64],
    };
    let result =
        eval_function_with_max_ops(&Context::new(), &p, "diagonal", &[n + 1], &[y], 100_000)
            .unwrap();
    let Value::Tuple(weights) = result else {
        panic!("expected weights")
    };
    let polynomial = n * (n + 1) * (n - 1) / 6 + n * (n + 1);
    let wave = (Complex::ONE - Complex::exp_i(0.5 * (n + 1) as f64))
        / (Complex::ONE - Complex::exp_i(0.5));
    assert_eq!(weights[0], Value::Int(polynomial));
    assert!((complex(weights[1].clone()) - wave).norm() < 1e-9);
    assert_eq!(weights[2], Value::Int(n));
}

fn pullback(table: Expr, aff: &AffExpr) -> Expr {
    Expr::new(ExprKind::Pullback {
        table: table.into(),
        aff: aff.clone().into(),
    })
}

fn at_point(table: Expr, index: IndexExpr) -> Expr {
    Expr::new(ExprKind::Index {
        table: table.into(),
        index,
    })
}

#[test]
fn chained_pullbacks_apply_the_outer_map_first() {
    use PresburgerExpr::{Add, Coord, Scale};
    let (mut p, s, line) = setup(1);
    let (_, grid, g) = tiling(&mut p, s, line);
    let (source, middle) = p.aff_endpoints(&g);
    // Unpack k into (k / 4, k % 4), then repack in column-major order.
    let f = quasi(
        &middle,
        &source,
        vec![Add(
            Coord(0).into(),
            Scale(Rat::from_int(3), Coord(1).into()).into(),
        )],
    );
    let first = pullback(Expr::var("t"), &f);
    let chain = pullback(first.clone(), &g);
    let indexed = at_point(chain.clone(), IndexExpr::var("p", 1));
    let mapped = aff_index(first.clone(), &g, IndexExpr::var("p", 1));
    let ty = table_ty(source.clone(), Ty::Int);
    function(
        &mut p,
        "views",
        vec![],
        vec![ArgDecl::new("t", ty.clone())],
        Ty::Tuple(vec![table_ty(middle, Ty::Int), ty.clone(), ty.clone(), ty]),
        Expr::new(ExprKind::Tuple(vec![
            first,
            chain,
            tabulate("p", &source, indexed),
            tabulate("p", &source, mapped),
        ])),
    );
    let input = Value::Table(TableValue {
        lattice: line,
        entries: (0..12).map(|i| (vec![i], Value::Int(10 + i))).collect(),
    });
    let Value::Tuple(results) = eval_function(&Context::new(), &p, "views", &[], &[input]).unwrap()
    else {
        panic!("expected views");
    };
    let Value::Table(first) = &results[0] else {
        panic!("expected table");
    };
    assert_eq!(first.lattice, grid);
    assert_eq!(first.len(), 12);
    let mut expected = TableValue {
        lattice: line,
        entries: BTreeMap::new(),
    };
    for k in 0..12 {
        let (i, j) = (k / 4, k % 4);
        let value = Value::Int(10 + i + 3 * j);
        assert_eq!(first.get(&[i, j]), Some(&value));
        expected.entries.insert(vec![k], value);
    }
    let expected = Value::Table(expected);
    for view in &results[1..] {
        assert_eq!(view, &expected);
    }
}

#[test]
fn indexed_pullback_checks_the_view_source_without_materializing_it() {
    let (mut p, s, l) = setup(1);
    let source = box_dom(s, l, &[(0, 1_000_000)]);
    let target = box_dom(s, l, &[(0, 0)]);
    let constant = quasi(&source, &target, vec![PresburgerExpr::Const(Rat::zero())]);
    let view = pullback(tabulate("t", &target, Expr::int(42)), &constant);
    let mut point = IndexExpr::constant(RatVec::zeros(1));
    point
        .param_terms
        .push(("k".into(), RatVec::from_ints(&[1])));
    function(
        &mut p,
        "lookup",
        vec![ParamDecl::new("k")],
        vec![],
        Ty::Int,
        at_point(view, point),
    );
    let ctx = Context::new();
    let mut eval = Evaluator::new(&ctx, &p).with_max_operations(50_000);
    assert_eq!(
        eval.call("lookup", &[765_432], &[]).unwrap(),
        Value::Int(42)
    );
    assert!(matches!(eval.call("lookup", &[-1], &[]), Err(EvalError::OutOfBounds(k)) if k == [-1]));
}

fn push_add(table: Expr, aff: &AffExpr) -> Expr {
    Expr::new(ExprKind::PushAdd {
        table: table.into(),
        aff: aff.clone().into(),
        layout: LayoutHint::Packed,
    })
}

// Evaluate both inner products in the IR, with conjugation on the second
// argument. Also compare the whole pushforward to independent fiber sums.
fn check_adjoint(mut p: Program, aff: &AffExpr, ty: Ty, u: Expr, v: Expr, expected: TableValue) {
    let (source, target) = p.aff_endpoints(aff);
    let (a, b) = p.aff_lattices(aff);
    let x = IndexExpr::var("x", p.lattice(a).lattice.dim());
    let y = IndexExpr::var("y", p.lattice(b).lattice.dim());
    let inner = |var: &str, dom, left, right| {
        let right = if ty == Ty::Complex {
            Expr::unary(UnaryOp::Conj, right)
        } else {
            right
        };
        Expr::new(ExprKind::Sum {
            var: var.into(),
            dom,
            body: Expr::binary(BinaryOp::Mul, left, right).into(),
        })
    };
    let vx = at_point(Expr::var("v"), x.clone());
    let left = inner(
        "x",
        source,
        at_point(pullback(Expr::var("u"), aff), x),
        vx.clone(),
    );
    let right = inner(
        "y",
        target.clone(),
        at_point(Expr::var("u"), y.clone()),
        at_point(Expr::var("pushed"), y),
    );
    let by_fiber = over_fibers(&p, aff, |dom| {
        Expr::new(ExprKind::Sum {
            var: "x".into(),
            dom,
            body: vx.into(),
        })
    });
    let results = Expr::new(ExprKind::Tuple(vec![
        left,
        right,
        Expr::var("pushed"),
        by_fiber,
    ]));
    let bind = |name: &str, value: Expr, body: Expr| {
        Expr::new(ExprKind::Let {
            name: name.into(),
            ty: None,
            value: value.into(),
            body: body.into(),
        })
    };
    let pushed = bind("pushed", push_add(Expr::var("v"), aff), results);
    let out = table_ty(target, ty.clone());
    function(
        &mut p,
        "adjoint",
        vec![],
        vec![],
        Ty::Tuple(vec![ty.clone(), ty, out.clone(), out]),
        bind("u", u, bind("v", v, pushed)),
    );
    let Value::Tuple(values) = eval_function(&Context::new(), &p, "adjoint", &[], &[]).unwrap()
    else {
        panic!("expected inner products and tables");
    };
    assert_eq!(values[0], values[1]);
    assert_eq!(values[2], Value::Table(expected));
    assert_eq!(values[2], values[3]);
}

#[test]
fn push_add_accumulates_at_clamped_boundaries() {
    let (p, s, l) = setup(2);
    let clamp = clamp_west(s, l, 3);
    let grid = p.aff_endpoints(&clamp).0;
    let u = tabulate(
        "i",
        &grid,
        Expr::binary(BinaryOp::Add, coord("i", 0), coord("i", 1)),
    );
    let v = tabulate(
        "i",
        &grid,
        Expr::binary(
            BinaryOp::Add,
            Expr::binary(BinaryOp::Mul, Expr::int(10), coord("i", 0)),
            coord("i", 1),
        ),
    );
    let mut expected = TableValue {
        lattice: l,
        entries: BTreeMap::new(),
    };
    for j in 0..4 {
        for (i, n) in [10 + 2 * j, 20 + j, 30 + j, 0].into_iter().enumerate() {
            expected.entries.insert(vec![i as i64, j], Value::Int(n));
        }
    }
    check_adjoint(p, &clamp, Ty::Int, u, v, expected);
}

#[test]
fn push_add_zero_fills_stride_gaps() {
    let (p, s, l) = setup(1);
    let source = box_dom(s, l, &[(1, 4)]);
    let target = box_dom(s, l, &[(1, 8)]);
    let stride = stride_two(&source, &target);
    let u = tabulate("i", &target, coord("i", 0));
    let v = tabulate("i", &source, coord("i", 0));
    let expected = TableValue {
        lattice: l,
        entries: (1..=8)
            .map(|i| (vec![i], Value::Int(if i % 2 == 0 { i / 2 } else { 0 })))
            .collect(),
    };
    check_adjoint(p, &stride, Ty::Int, u, v, expected);
}

#[test]
fn complex_push_add_is_adjoint_across_different_dimensions() {
    use PresburgerExpr::{Add, Coord};
    let (mut p, s, z) = setup(1);
    let plane = p.add_space("R2", AmbientSpace::euclidean(2));
    let grid = p.add_lattice("Z2", plane, Lattice::standard(p.space(plane).space.clone()));
    let source = box_dom(plane, grid, &[(0, 1); 2]);
    let target = box_dom(s, z, &[(0, 3)]);
    let add = quasi(
        &source,
        &target,
        vec![Add(Coord(0).into(), Coord(1).into())],
    );
    let complex_weight = |real, imag| {
        Expr::binary(
            BinaryOp::Add,
            Expr::unary(UnaryOp::IntToFloat, real),
            Expr::binary(
                BinaryOp::Mul,
                Expr::complex(Complex::new(0., 1.)),
                Expr::unary(UnaryOp::IntToFloat, imag),
            ),
        )
    };
    let u = tabulate("i", &target, complex_weight(coord("i", 0), Expr::int(-1)));
    let v = tabulate("i", &source, complex_weight(coord("i", 0), coord("i", 1)));
    let expected = TableValue {
        lattice: z,
        entries: [
            (vec![0], Value::Complex(Complex::ZERO)),
            (vec![1], Value::Complex(Complex::new(1., 1.))),
            (vec![2], Value::Complex(Complex::new(1., 1.))),
            (vec![3], Value::Complex(Complex::ZERO)),
        ]
        .into(),
    };
    check_adjoint(p, &add, Ty::Complex, u, v, expected);
}

#[test]
fn push_add_from_an_empty_float_table_preserves_the_element_type() {
    let (p, s, l) = setup(1);
    let source = DomExpr::Empty(l);
    let target = box_dom(s, l, &[(0, 3)]);
    let aff = offset_map(&source, &target, &[0]);
    let u = tabulate("i", &target, Expr::float(2.5));
    let v = tabulate(
        "i",
        &source,
        Expr::unary(UnaryOp::IntToFloat, coord("i", 0)),
    );
    let expected = TableValue {
        lattice: l,
        entries: (0..4).map(|i| (vec![i], Value::Float(0.0))).collect(),
    };
    check_adjoint(p, &aff, Ty::Float, u, v, expected);
}
