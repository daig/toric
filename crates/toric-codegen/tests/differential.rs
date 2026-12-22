#![allow(clippy::many_single_char_names, clippy::needless_pass_by_value)]
use isl::Context;
use std::fmt::Write;
use toric_eval::{ClosedSumMode, Evaluator, TableValue, Value, eval_function};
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
        params: params.clone(),
        param_constraints: params
            .iter()
            .map(|p| ParamConstraint::ge(&p.name, 1))
            .collect(),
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

fn execute(ctx: &Context, p: &Program, driver: &str) {
    let emitted =
        toric_codegen::emit_rust(ctx, p, toric_codegen::CodegenOptions::default()).unwrap();
    execute_source(&emitted, driver);
}

fn execute_source(emitted: &str, driver: &str) {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let seq = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("toric-codegen-{}-{seq}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("main.rs");
    let binary = dir.join("main");
    std::fs::write(&src, format!("{emitted}\nfn main() {{ {driver} }}")).unwrap();
    let output = std::process::Command::new("rustc")
        .args(["--edition", "2024", "-O", "-D", "warnings"])
        .arg(&src)
        .arg("-o")
        .arg(&binary)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}: {}",
        src.display(),
        String::from_utf8_lossy(&output.stderr)
    );
    let output = std::process::Command::new(&binary).output().unwrap();
    assert!(
        output.status.success(),
        "{}: {}",
        src.display(),
        String::from_utf8_lossy(&output.stderr)
    );
    if !output.stdout.is_empty() {
        print!("{}", String::from_utf8_lossy(&output.stdout));
    }
    std::fs::remove_dir_all(dir).unwrap();
}
fn measure(kernel: &str, param: i64) -> String {
    format!(
        "let start=std::time::Instant::now(); for _ in 0..10000 {{ std::hint::black_box({kernel}(std::hint::black_box({param}))); }} println!(\"{kernel}({param}): {{:.3}} ns/call\",start.elapsed().as_nanos() as f64/10000.0);"
    )
}
fn checks(table: &TableValue, call: &str, len: usize) -> String {
    let mut driver = format!("let t={call}; assert_eq!(t.len(),{len});");
    for (k, v) in &table.entries {
        match v {
            Value::Int(n) => write!(driver, "assert_eq!(*t.get(&{k:?}),{n});").unwrap(),
            Value::Float(n) => write!(driver, "assert_eq!(*t.get(&{k:?}),{n:?});").unwrap(),
            _ => panic!("unexpected table element"),
        }
    }
    driver
}
#[test]
fn wavefront() {
    let (mut p, s, l) = setup(2);
    let grid = box_dom(s, l, &[(0, 5), (0, 5)]);
    let interior = box_dom(s, l, &[(1, 5), (1, 5)]);
    let boundary = DomExpr::Subtract(Box::new(grid.clone()), Box::new(interior.clone()));
    for (name, layout, tile) in [
        ("affine", LayoutHint::Affine, None),
        (
            "affine_tiled",
            LayoutHint::Affine,
            Some(ScheduleHint::Tile(vec![2, 2])),
        ),
        ("packed_untiled", LayoutHint::Packed, None),
        (
            "packed",
            LayoutHint::Packed,
            Some(ScheduleHint::Tile(vec![2, 2])),
        ),
    ] {
        let body = Expr::binary(
            BinaryOp::Add,
            index("dp", "n", &[-1, 0]),
            index("dp", "n", &[0, -1]),
        );
        function(
            &mut p,
            name,
            vec![],
            vec![],
            Ty::Table {
                dom: grid.clone(),
                elem: Box::new(Ty::Int),
                layout: layout.clone(),
            },
            Expr::new(ExprKind::RecTable {
                name: "dp".into(),
                elem_ty: Box::new(Ty::Int),
                var: "n".into(),
                dom: Box::new(grid.clone()),
                arms: vec![(boundary.clone(), Expr::int(1)), (interior.clone(), body)],
                layout,
                schedule_hint: tile,
            }),
        );
    }
    function(
        &mut p,
        "piecewise",
        vec![],
        vec![],
        table_ty(grid.clone(), Ty::Int),
        Expr::new(ExprKind::TableMatch {
            var: "n".into(),
            dom: grid,
            arms: vec![(boundary, Expr::int(1)), (interior, coord("n", 1))],
            layout: LayoutHint::Affine,
        }),
    );
    let ctx = Context::new();
    let source =
        toric_codegen::emit_rust(&ctx, &p, toric_codegen::CodegenOptions::default()).unwrap();
    assert!(
        source.contains("+= 2i128"),
        "tiled schedule must emit a tile stride"
    );
    let driver = [
        "affine",
        "affine_tiled",
        "packed",
        "packed_untiled",
        "piecewise",
    ]
    .iter()
    .map(|n| {
        checks(
            &table(eval_function(&ctx, &p, n, &[], &[]).unwrap()),
            &format!("{n}()"),
            36,
        )
    })
    .collect::<Vec<_>>()
    .join("\n");
    execute(&ctx, &p, &driver);
}

fn triangle_program() -> (Program, SpaceId) {
    let (mut p, s, l) = setup(2);
    let tri = DomExpr::PolyAtLattice {
        lattice: l,
        poly: PolyExpr::HalfSpaces {
            space: s,
            param_names: vec!["t".into()],
            halfspaces: vec![
                hs(&[1, 0], 0, 0, toric_geom::ConstraintRel::Ge),
                hs(&[0, 1], 0, 0, toric_geom::ConstraintRel::Ge),
                hs(&[2, 2], 1, 0, toric_geom::ConstraintRel::Le),
            ],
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
    (p, s)
}

#[test]
fn triangle_and_polynomial_sums() {
    let (p, s) = triangle_program();
    let ctx = Context::new();
    let checked =
        toric_typeck::check_program(&ctx, &p, toric_typeck::TypeckOptions::default()).unwrap();
    let lowered = toric_codegen::lower_program(&ctx, &p, &checked).unwrap();
    assert!(lowered.loops.is_empty());
    let mut driver = String::new();
    let mut fast = Evaluator::new(&ctx, &p);
    let mut slow = Evaluator::new(&ctx, &p).with_closed_sum_mode(ClosedSumMode::BruteForce);
    for t in (1..=10).chain([1_000_000]) {
        let n = t / 2;
        write!(
            driver,
            "assert_eq!(card(std::hint::black_box({t})), {});",
            (n + 1) * (n + 2) / 2
        )
        .unwrap();
        assert_eq!(
            fast.call("card", &[t], &[]).unwrap(),
            Value::Int((n + 1) * (n + 2) / 2)
        );
        if t == 1_000_000 {
            write!(
                driver,
                "assert_eq!(transform({t}, [0.0,0.0]),Complex::from_real({:?}));",
                ((n + 1) * (n + 2) / 2) as f64
            )
            .unwrap();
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
                vec![1e-12, 0.25],
                vec![1e-12, -2e-12],
                vec![0.25, 0.25],
                vec![0.0, 0.25],
                vec![1.0, 1.0],
                vec![0.0, 0.0],
            ] {
                let args = [Value::VecR { space: s, coords }];
                let a = complex(fast.call("transform", &[t], &args).unwrap());
                let Value::VecR { coords, .. } = &args[0] else {
                    unreachable!()
                };
                write!(driver,"assert!((transform({t}, {coords:?}) - Complex::new({:?},{:?})).norm() < 1e-11);",a.re,a.im).unwrap();
                let b = complex(slow.call("transform", &[t], &args).unwrap());
                assert!((a - b).norm() < 1e-11, "{a} vs {b}");
            }
        }
    }
    driver.push_str(&measure("card", 1_000_000));
    execute(&ctx, &p, &driver);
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
    let driver = format!(
        "assert_eq!(closed(10),385); assert_eq!(closed(std::hint::black_box(100000)),333338333350000); assert_eq!(sum(10),385); {}",
        measure("closed", 100_000)
    );
    execute(&ctx, &p, &driver);
    let mut eval = Evaluator::new(&ctx, &p);
    for n in [10, 100_000] {
        let expected = Value::Int(n * (n + 1) * (2 * n + 1) / 6);
        assert_eq!(eval.call("closed", &[n], &[]).unwrap(), expected);
        assert_eq!(eval.call("sum", &[n], &[]).unwrap(), expected);
    }
}

fn hs(
    coeff: &[i64],
    param: i64,
    constant: i64,
    rel: toric_geom::ConstraintRel,
) -> toric_geom::ParamHalfSpace {
    toric_geom::ParamHalfSpace::new(
        RatVec::from_ints(coeff),
        RatVec::from_ints(&[param]),
        rel,
        Rat::from_int(constant),
    )
}
#[test]
fn layouts() {
    use toric_geom::ConstraintRel::{Ge, Le};
    let (mut p, s, l) = setup(2);
    let box_bounds = vec![
        hs(&[1, 0], 0, 0, Ge),
        hs(&[0, 1], 0, 0, Ge),
        hs(&[1, 0], 1, -1, Le),
        hs(&[0, 1], 1, -1, Le),
    ];
    let mut triangle = box_bounds.clone();
    triangle.push(hs(&[-1, 1], 0, 0, Le));
    let mut band = box_bounds.clone();
    band.extend([hs(&[-1, 1], 0, 1, Le), hs(&[-1, 1], 0, -1, Ge)]);
    for (name, bounds, layout) in [
        ("packed", triangle, LayoutHint::Packed),
        ("band", band, LayoutHint::Affine),
        (
            "custom",
            box_bounds,
            LayoutHint::Custom {
                matrix: toric_geom::RatMat::from_rows(vec![
                    vec![Rat::from_int(1), Rat::from_int(0)],
                    vec![Rat::from_int(1), Rat::from_int(-1)],
                ])
                .unwrap(),
                offset: RatVec::from_ints(&[3, 5]),
            },
        ),
    ] {
        let dom = DomExpr::PolyAtLattice {
            lattice: l,
            poly: PolyExpr::HalfSpaces {
                space: s,
                param_names: vec!["N".into()],
                halfspaces: bounds,
            },
        };
        let body = Expr::binary(
            BinaryOp::Add,
            Expr::binary(BinaryOp::Mul, Expr::int(100), coord("n", 0)),
            coord("n", 1),
        );
        function(
            &mut p,
            name,
            vec![ParamDecl::new("N")],
            vec![],
            Ty::Table {
                dom: dom.clone(),
                elem: Box::new(Ty::Int),
                layout: layout.clone(),
            },
            Expr::new(ExprKind::TableFor {
                var: "n".into(),
                dom,
                body: Box::new(body),
                layout,
            }),
        );
    }
    let ctx = Context::new();
    let mut driver = String::new();
    let source =
        toric_codegen::emit_rust(&ctx, &p, toric_codegen::CodegenOptions::default()).unwrap();
    let index = source
        .split_once("fn __toric_layout_0_index(")
        .unwrap()
        .1
        .split_once("\n}")
        .unwrap()
        .0;
    assert!(!index.contains("if "), "{index}");
    for (name, n, len) in [("packed", 12, 78), ("band", 50, 150), ("custom", 6, 66)] {
        let t = table(eval_function(&ctx, &p, name, &[n], &[]).unwrap());
        driver.push_str(&checks(&t, &format!("{name}({n})"), len));
    }
    driver.push_str("let t=packed(12); for i in 0..12 { for j in 0..=i { assert_eq!((t.index)(&t.params,&[i,j]),(0,(i*(i+1)/2+j) as usize)); }}");
    execute(&ctx, &p, &driver);
}

fn table_ty(dom: DomExpr, elem: Ty) -> Ty {
    Ty::Table {
        dom,
        elem: Box::new(elem),
        layout: LayoutHint::Affine,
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
    function(
        &mut p,
        "input",
        vec![],
        vec![],
        table_ty(dom.clone(), Ty::Int),
        Expr::new(ExprKind::TableFor {
            var: "n".into(),
            dom: dom.clone(),
            body: Box::new(Expr::binary(
                BinaryOp::Add,
                Expr::binary(BinaryOp::Mul, Expr::int(10), coord("n", 0)),
                coord("n", 1),
            )),
            layout: LayoutHint::Affine,
        }),
    );
    let ctx = Context::new();
    let mut driver = String::new();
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
        driver.push_str(&checks(&t, &format!("split{i}(input())"), t.len()));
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
    execute(&ctx, &p, &driver);
}

fn hexagonal_program(a2: &Lattice) -> (Program, SpaceId, LatticeId, Vec<f64>) {
    let mut p = Program::new();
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
        dom: dom.clone(),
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
    for (name, inverse) in [("forward", false), ("inverse", true)] {
        function(
            &mut p,
            name,
            vec![],
            vec![ArgDecl::new("x", Ty::VecR { space: s, dim: 2 })],
            Ty::Complex,
            Expr::new(ExprKind::FourierEval {
                poly: hex.clone(),
                arg: Box::new(Expr::var("x")),
                inverse,
            }),
        );
    }
    function(
        &mut p,
        "samples",
        vec![],
        vec![ArgDecl::new("f", field_ty.clone())],
        table_ty(dom, Ty::Complex),
        Expr::new(ExprKind::BandlimitedSamples(Box::new(Expr::var("f")))),
    );
    add_hexagonal_product(&mut p, s, fine, field_ty, hex, window);
    (p, s, fine, x0)
}

fn add_hexagonal_product(
    p: &mut Program,
    s: SpaceId,
    fine: LatticeId,
    field_ty: Ty,
    hex: PolyExpr,
    window: PolyExpr,
) {
    let product_ty = Ty::Bandlimited {
        poly: PolyExpr::MinkowskiSum(Box::new(hex.clone()), Box::new(hex)),
        lattice: fine,
        window,
    };
    function(
        p,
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
}

#[test]
fn hexagonal_sampling() {
    let ctx = Context::new();
    let a2 = Lattice::hexagonal_a2();
    let (p, s, fine, x0) = hexagonal_program(&a2);
    let shifted = |coords: &[f64]| {
        coords
            .iter()
            .zip(&x0)
            .map(|(x, y)| x - y)
            .collect::<Vec<_>>()
    };
    let mut eval = Evaluator::new(&ctx, &p);
    let mut driver = String::from("let field=make(); let prod=product(field.clone());");
    let field = eval.call("make", &[], &[]).unwrap();
    let samples = eval
        .call("samples", &[], std::slice::from_ref(&field))
        .unwrap();
    driver.push_str("let sample_table=samples(field.clone());");
    compare_value(&mut driver, "sample_table", &samples);
    let kernel = toric_geom::PolyFourier::compile(&a2.voronoi_cell(&ctx).unwrap()).unwrap();
    for coords in [vec![0.19, -0.23], vec![0.0, 0.0], vec![0.5, 0.5]] {
        let input = coords.clone();
        for name in ["forward", "inverse"] {
            compare_at(&mut driver, &mut eval, name, s, &coords);
        }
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
        write!(
            driver,
            "assert!((eval(field.clone(),{input:?})-Complex::new({:?},{:?})).norm()<1e-11);",
            actual.re, actual.im
        )
        .unwrap();
    }
    let product = eval.call("product", &[], &[field]).unwrap();
    let Value::Bandlimited(ref result) = product else {
        panic!("field")
    };
    assert_eq!(result.lattice, fine);
    for (k, v) in &result.samples.entries {
        let c = complex(v.clone());
        write!(
            driver,
            "assert!((*prod.samples.get(&{k:?})-Complex::new({:?},{:?})).norm()<1e-11);",
            c.re, c.im
        )
        .unwrap();
    }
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
        let input = coords.clone();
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
        write!(
            driver,
            "assert!((eval_product(prod.clone(),{input:?})-Complex::new({:?},{:?})).norm()<1e-11);",
            actual.re, actual.im
        )
        .unwrap();
    }
    execute(&ctx, &p, &driver);
}

#[test]
fn volume_and_symbolic_coefficients() {
    let (mut p, s, l) = setup(1);
    let poly = PolyExpr::ParamBox {
        space: s,
        bounds: vec![(ParamAff::constant(0), ParamAff::var("N"))],
        half_open: false,
    };
    function(
        &mut p,
        "volume",
        vec![ParamDecl::new("N")],
        vec![],
        Ty::Float,
        Expr::new(ExprKind::Vol(poly.clone())),
    );
    let dom = DomExpr::PolyAtLattice { poly, lattice: l };
    function(
        &mut p,
        "weighted",
        vec![ParamDecl::new("N")],
        vec![ArgDecl::new("weight", Ty::Float)],
        Ty::Float,
        Expr::new(ExprKind::ClosedSum {
            var: "i".into(),
            dom,
            body: Box::new(Expr::binary(
                BinaryOp::Mul,
                Expr::var("weight"),
                Expr::unary(UnaryOp::IntToFloat, coord("i", 0)),
            )),
        }),
    );
    let ctx = Context::new();
    let mut driver = String::new();
    for n in [1, 10, 100_000] {
        let Value::Float(v) = eval_function(&ctx, &p, "volume", &[n], &[]).unwrap() else {
            panic!("volume")
        };
        let Value::Float(w) =
            eval_function(&ctx, &p, "weighted", &[n], &[Value::Float(0.125)]).unwrap()
        else {
            panic!("weighted sum")
        };
        write!(
            driver,
            "assert_eq!(volume({n}),{v:?});assert_eq!(weighted({n},0.125),{w:?});"
        )
        .unwrap();
    }
    execute(&ctx, &p, &driver);
}

#[test]
fn physical_layout_expressions() {
    use toric_codegen::layout::{LayoutStrategy, plan_layout};
    let ctx = Context::new();
    let lattice = Lattice::standard(AmbientSpace::euclidean(2));
    let names = vec!["N".into()];
    let triangle = toric_geom::Dom::from_lattice_coords(
        lattice.clone(),
        names.clone(),
        ctx.read_set("[N] -> { [i,j] : 0 <= j <= i < N }").unwrap(),
    )
    .unwrap();
    let packed = plan_layout(&triangle, &LayoutHint::Packed).unwrap();
    assert_eq!(packed.strategy, LayoutStrategy::PackedEhrhart);
    for n in 0..=12 {
        assert_eq!(packed.alloc_size(&[n]).unwrap(), (n * (n + 1) / 2) as usize);
        for i in 0..n {
            for j in 0..=i {
                assert_eq!(
                    packed.flat_index(&[n], &[i, j]).unwrap(),
                    (i * (i + 1) / 2 + j) as usize
                );
            }
        }
    }
    // The only nonzero piece is the constant one. Its formula cannot
    // replace the implicit zero at the first point.
    let pair = toric_geom::Dom::from_lattice_coords(
        lattice.clone(),
        vec![],
        ctx.read_set("{[i,j]: 0<=i<=1 and j=0}").unwrap(),
    )
    .unwrap();
    let pair = plan_layout(&pair, &LayoutHint::Packed).unwrap();
    assert_eq!(pair.flat_index(&[], &[0, 0]).unwrap(), 0);
    assert_eq!(pair.flat_index(&[], &[1, 0]).unwrap(), 1);
    let band = toric_geom::Dom::from_lattice_coords(
        lattice,
        names,
        ctx.read_set("[N] -> { [i,j] : 0 <= i,j < N and -1 <= j-i <= 1 }")
            .unwrap(),
    )
    .unwrap();
    let affine = plan_layout(&band, &LayoutHint::Affine).unwrap();
    assert_eq!(affine.strategy, LayoutStrategy::AffineBox);
    assert_eq!(affine.alloc_size(&[0]).unwrap(), 0);
    assert_eq!(affine.alloc_size(&[50]).unwrap(), 150);
    let mut addresses = std::collections::BTreeSet::new();
    for i in 0i64..50 {
        for j in (i - 1).max(0)..=(i + 1).min(49) {
            let address = affine.flat_index(&[50], &[i, j]).unwrap();
            assert!(address < 150 && addresses.insert(address));
        }
    }
}

#[test]
fn checked_entry_points_and_empty_domain() {
    use toric_codegen::{Backend, CodegenOptions, RustBackend};
    let (mut p, _, l) = setup(1);
    let dom = DomExpr::Empty(l);
    function(
        &mut p,
        "empty",
        vec![],
        vec![],
        Ty::Table {
            dom: dom.clone(),
            elem: Box::new(Ty::Int),
            layout: LayoutHint::Packed,
        },
        Expr::new(ExprKind::TableFor {
            var: "n".into(),
            dom: dom.clone(),
            body: Box::new(coord("n", 0)),
            layout: LayoutHint::Packed,
        }),
    );
    function(
        &mut p,
        "empty_sum",
        vec![],
        vec![],
        Ty::Int,
        Expr::new(ExprKind::Sum {
            var: "n".into(),
            dom,
            body: Box::new(coord("n", 0)),
        }),
    );
    let ctx = Context::new();
    let opts = CodegenOptions::default();
    let checked = toric_typeck::check_program(&ctx, &p, opts.typeck).unwrap();
    let module = toric_codegen::lower_program(&ctx, &p, &checked).unwrap();
    assert_eq!(module.layouts.len(), 1);
    assert!(module.loops.iter().all(|l| l.ast.is_none()));
    let standalone = RustBackend.emit_module(&module).unwrap();
    assert_eq!(
        standalone,
        toric_codegen::emit_rust_checked(&ctx, &p, &checked, true).unwrap()
    );
    let bare = toric_codegen::emit_rust_checked(&ctx, &p, &checked, false).unwrap();
    assert!(!bare.contains("pub struct Complex"));
    let expected = table(eval_function(&ctx, &p, "empty", &[], &[]).unwrap());
    assert_eq!(
        eval_function(&ctx, &p, "empty_sum", &[], &[]).unwrap(),
        Value::Int(0)
    );
    let mut driver = checks(&expected, "empty()", 0);
    driver.push_str("assert_eq!(empty_sum(),0);");
    execute(&ctx, &p, &driver);
}

#[test]
fn dilated_exponential_sums_and_quota() {
    let ctx = Context::new();
    let (mut p, s, l) = setup(2);
    let DomExpr::PolyAtLattice { poly, .. } = box_dom(s, l, &[(0, 1); 2]) else {
        unreachable!()
    };
    let dom = DomExpr::PolyAtLattice {
        poly: PolyExpr::DilateParam {
            poly: Box::new(poly),
            param: "t".into(),
        },
        lattice: l,
    };
    let params = vec![ParamDecl::new("t")];
    function(
        &mut p,
        "count",
        params.clone(),
        vec![],
        Ty::Int,
        Expr::new(ExprKind::Card(dom.clone())),
    );
    let phase = Expr::binary(
        BinaryOp::Dot,
        Expr::new(ExprKind::IndexToVecR("n".into())),
        Expr::new(ExprKind::VecLit {
            space: s,
            elements: vec![Expr::float(0.25), Expr::float(0.5)],
        }),
    );
    let exp = Expr::unary(UnaryOp::ExpI, phase);
    let bodies = [
        (
            "scaled",
            Expr::binary(BinaryOp::Mul, Expr::float(2.0), exp.clone()),
        ),
        (
            "added",
            Expr::binary(BinaryOp::Add, exp.clone(), exp.clone()),
        ),
        ("negative", Expr::unary(UnaryOp::Neg, exp.clone())),
        (
            "right",
            Expr::binary(BinaryOp::Mul, exp, Expr::complex(Complex::new(2.0, 1.0))),
        ),
    ];
    let mut driver = String::from("assert_eq!(count(100000),10000200001);");
    for (name, body) in bodies {
        function(
            &mut p,
            name,
            params.clone(),
            vec![],
            Ty::Complex,
            Expr::new(ExprKind::ClosedSum {
                var: "n".into(),
                dom: dom.clone(),
                body: Box::new(body),
            }),
        );
        let small = complex(eval_function(&ctx, &p, name, &[3], &[]).unwrap());
        let reference = complex(
            Evaluator::new(&ctx, &p)
                .with_closed_sum_mode(ClosedSumMode::BruteForce)
                .call(name, &[3], &[])
                .unwrap(),
        );
        assert!((reference - small).norm() < 1e-10);
        let v = complex(eval_function(&ctx, &p, name, &[100_000], &[]).unwrap());
        write!(
            driver,
            "assert!(({name}(100000)-Complex::new({:?},{:?})).norm()<1e-8);",
            v.re, v.im
        )
        .unwrap();
    }
    assert_eq!(
        eval_function(&ctx, &p, "count", &[100_000], &[]).unwrap(),
        Value::Int(10_000_200_001)
    );
    let checked =
        toric_typeck::check_program(&ctx, &p, toric_typeck::TypeckOptions::default()).unwrap();
    let err = toric_codegen::lower_program_with_options(
        &ctx,
        &p,
        &checked,
        toric_typeck::TypeckOptions { max_operations: 1 },
    )
    .unwrap_err();
    assert!(err.to_string().to_lowercase().contains("quota"), "{err}");
    execute(&ctx, &p, &driver);
}

#[test]
fn arithmetic_and_runtime_names() {
    let ctx = Context::new();
    let mut p = Program::new();
    let s = p.add_space("A2", AmbientSpace::hexagonal_a2());
    let vector = Expr::new(ExprKind::VecLit {
        space: s,
        elements: vec![Expr::float(1.0), Expr::float(1.0)],
    });
    let scaled = Expr::binary(
        BinaryOp::Mul,
        Expr::int(2),
        Expr::unary(UnaryOp::Neg, vector),
    );
    let norm = Expr::unary(
        UnaryOp::Norm,
        Expr::binary(BinaryOp::Mul, scaled, Expr::float(0.5)),
    );
    function(&mut p, "dot", vec![], vec![], Ty::Float, norm);
    let Value::Float(v) = eval_function(&ctx, &p, "dot", &[], &[]).unwrap() else {
        panic!()
    };
    assert!((v - 3f64.sqrt()).abs() < 1e-14);
    let mut driver = format!("assert!((dot()-{v:?}).abs()<1e-14);");
    for (name, op, a, b, expected) in [
        ("factorial", BinaryOp::Mod, -1, 2, 1),
        ("determinant", BinaryOp::Div, -7, 3, -3),
    ] {
        function(
            &mut p,
            name,
            vec![],
            vec![],
            Ty::Int,
            Expr::binary(op, Expr::int(a), Expr::int(b)),
        );
        assert_eq!(
            eval_function(&ctx, &p, name, &[], &[]).unwrap(),
            Value::Int(expected)
        );
        write!(driver, "assert_eq!({name}(),{expected});").unwrap();
    }
    let mixed = Expr::binary(
        BinaryOp::Add,
        Expr::binary(BinaryOp::Sub, Expr::int(2), Expr::float(1.0)),
        Expr::complex(Complex::new(0.0, 2.0)),
    );
    function(
        &mut p,
        "gen",
        vec![],
        vec![],
        Ty::Complex,
        Expr::unary(UnaryOp::Exp, mixed),
    );
    let c = complex(eval_function(&ctx, &p, "gen", &[], &[]).unwrap());
    write!(
        driver,
        "assert!((r#gen()-Complex::new({:?},{:?})).norm()<1e-12);",
        c.re, c.im
    )
    .unwrap();
    function(
        &mut p,
        "opitz",
        vec![],
        vec![],
        Ty::Int,
        Expr::binary(BinaryOp::Add, Expr::int(i64::MAX), Expr::int(1)),
    );
    assert!(eval_function(&ctx, &p, "opitz", &[], &[]).is_err());
    driver.push_str("assert!(std::panic::catch_unwind(opitz).is_err());");
    execute(&ctx, &p, &driver);
}

#[path = "../../toric-eval/tests/common/oscillatory.rs"]
mod oscillatory;

#[test]
fn oscillatory_closed_sums() {
    let ctx = Context::new();
    for dim in [2, 3] {
        let (p, space) = oscillatory::moments(dim);
        let mut driver = String::new();
        for name in ["first", "second"] {
            for coords in oscillatory::frequencies(dim) {
                let args = [Value::VecR {
                    space,
                    coords: coords.clone(),
                }];
                let v = complex(oscillatory::reference(&ctx, &p, name, &[3], &args));
                writeln!(
                    driver,
                    "assert!(({name}(3,{coords:?})-Complex::new({:?},{:?})).norm()<1e-10);",
                    v.re, v.im
                )
                .unwrap();
            }
            let coords = vec![0.0; dim];
            let v = complex(
                eval_function(
                    &ctx,
                    &p,
                    name,
                    &[100_000],
                    &[Value::VecR {
                        space,
                        coords: coords.clone(),
                    }],
                )
                .unwrap(),
            );
            writeln!(driver,"assert!(({name}(std::hint::black_box(100000),{coords:?})-Complex::new({:?},{:?})).norm()<1e-10);",v.re,v.im).unwrap();
        }
        execute(&ctx, &p, &driver);
    }
    let (p, space) = oscillatory::other_weights();
    let mut driver = String::new();
    for name in ["linear", "quadratic", "product", "nested", "mixed"] {
        let Value::Float(v) = oscillatory::reference(&ctx, &p, name, &[], &[Value::Float(0.13)])
        else {
            unreachable!()
        };
        writeln!(driver, "assert!(({name}(0.13)-({v:?})).abs()<1e-10);").unwrap();
    }
    for name in ["gram", "invariant"] {
        let v = complex(oscillatory::reference(
            &ctx,
            &p,
            name,
            &[],
            &[Value::VecR {
                space,
                coords: vec![0.13, -0.27],
            }],
        ));
        writeln!(
            driver,
            "assert!(({name}([0.13,-0.27])-Complex::new({:?},{:?})).norm()<1e-10);",
            v.re, v.im
        )
        .unwrap();
    }
    execute(&ctx, &p, &driver);
}

fn compare_value(driver: &mut String, actual: &str, expected: &Value) {
    match expected {
        Value::Index { lattice_coords, .. } => {
            writeln!(driver, "assert_eq!({actual}, {lattice_coords:?});").unwrap();
        }
        Value::Table(table) => {
            writeln!(
                driver,
                "{{ let mut count = 0; {actual}.for_each(|_, _| count += 1); assert_eq!(count, {}); }}",
                table.entries.len()
            ).unwrap();
            for (key, value) in &table.entries {
                writeln!(
                    driver,
                    "assert!(({actual}.contains)(&{actual}.params, &{key:?}));"
                )
                .unwrap();
                compare_value(driver, &format!("(*{actual}.get(&{key:?}))"), value);
            }
        }
        Value::Int(n) => writeln!(driver, "assert_eq!({actual}, {n});").unwrap(),
        Value::Float(x) => writeln!(driver, "assert!(({actual} - {x:?}).abs() < 1e-11);").unwrap(),
        Value::Complex(z) => writeln!(
            driver,
            "assert!(({actual} - Complex::new({:?}, {:?})).norm() < 1e-11);",
            z.re, z.im
        )
        .unwrap(),
        Value::VecR { coords, .. } => {
            for (i, x) in coords.iter().enumerate() {
                compare_value(driver, &format!("{actual}[{i}]"), &Value::Float(*x));
            }
        }
        Value::Tuple(values) => {
            for (i, v) in values.iter().enumerate() {
                compare_value(driver, &format!("{actual}.{i}"), v);
            }
        }
        _ => panic!("unexpected result {expected:?}"),
    }
}

fn compare_at(
    driver: &mut String,
    evaluator: &mut Evaluator<'_>,
    name: &str,
    space: SpaceId,
    xi: &[f64],
) {
    let expected = evaluator
        .call(
            name,
            &[],
            &[Value::VecR {
                space,
                coords: xi.to_vec(),
            }],
        )
        .unwrap();
    writeln!(driver, "let result = {name}({xi:?});").unwrap();
    compare_value(driver, "result", &expected);
}

fn permutohedron_program() -> (Program, SpaceId) {
    let (mut p, space, _) = setup(3);
    let perm = PolyExpr::Vertices {
        space,
        vertices: [
            [1, 2, 3],
            [1, 3, 2],
            [2, 1, 3],
            [2, 3, 1],
            [3, 1, 2],
            [3, 2, 1],
        ]
        .iter()
        .map(|v| RatVec::from_ints(v))
        .collect(),
    };
    let boundary = PolyExpr::Boundary(Box::new(perm.clone()));
    function(
        &mut p,
        "measures",
        vec![],
        vec![],
        Ty::Tuple(vec![Ty::Int, Ty::Float, Ty::Float, Ty::Float]),
        Expr::new(ExprKind::Tuple(vec![
            Expr::new(ExprKind::PolyDim(perm.clone())),
            Expr::new(ExprKind::Vol(perm.clone())),
            Expr::new(ExprKind::HausdorffVol(perm.clone())),
            Expr::new(ExprKind::HausdorffVol(boundary.clone())),
        ])),
    );
    let translated = PolyExpr::Translate {
        poly: Box::new(PolyExpr::DilateParam {
            poly: Box::new(perm.clone()),
            param: "t".into(),
        }),
        shift: RatVec::from_ints(&[1, -2, 3]),
    };
    function(
        &mut p,
        "area",
        vec![ParamDecl::new("t")],
        vec![],
        Ty::Float,
        Expr::new(ExprKind::HausdorffVol(translated)),
    );
    let point = PolyExpr::Vertices {
        space,
        vertices: vec![RatVec::from_ints(&[1, 2, 3])],
    };
    function(
        &mut p,
        "scaled_perm",
        vec![ParamDecl::new("t")],
        vec![ArgDecl::new("xi", Ty::VecR { space, dim: 3 })],
        Ty::Complex,
        Expr::new(ExprKind::HausdorffFourierEval {
            poly: PolyExpr::DilateParam {
                poly: Box::new(perm.clone()),
                param: "t".into(),
            },
            arg: Box::new(Expr::var("xi")),
            inverse: false,
        }),
    );
    let mut transforms = vec![];
    for poly in [perm, boundary, point] {
        for inverse in [false, true] {
            transforms.push(Expr::new(ExprKind::HausdorffFourierEval {
                poly: poly.clone(),
                arg: Box::new(Expr::var("xi")),
                inverse,
            }));
        }
    }
    function(
        &mut p,
        "transforms",
        vec![],
        vec![ArgDecl::new("xi", Ty::VecR { space, dim: 3 })],
        Ty::Tuple(vec![Ty::Complex; transforms.len()]),
        Expr::new(ExprKind::Tuple(transforms)),
    );
    (p, space)
}

#[test]
fn permutohedron_measures_and_transforms() {
    let (p, space) = permutohedron_program();
    let ctx = Context::new();
    let mut evaluator = Evaluator::new(&ctx, &p);
    let mut driver = String::from("let m = measures();");
    compare_value(
        &mut driver,
        "m",
        &evaluator.call("measures", &[], &[]).unwrap(),
    );
    driver.push_str(
        "assert_eq!((m.0,m.1),(2,0.0));
        assert!((m.2 - 3.0*3.0_f64.sqrt()).abs()<1e-11);
        assert!((m.3 - 6.0*2.0_f64.sqrt()).abs()<1e-11);",
    );
    for t in 1..=5 {
        writeln!(
            driver,
            "let a = area({t}); assert!((a - m.2*{:?}).abs()<1e-11);",
            (t * t) as f64
        )
        .unwrap();
        compare_value(
            &mut driver,
            "a",
            &evaluator.call("area", &[t], &[]).unwrap(),
        );
    }
    for xi in [
        [0.; 3],
        [0.37; 3],
        [0.2, 0.2 + 1e-13, -0.4],
        [-0.3, 0.1, 0.1 - 1e-13],
        [0.19, -0.41, 0.73],
    ] {
        compare_at(&mut driver, &mut evaluator, "transforms", space, &xi);
        compare_scaled(&mut driver, &mut evaluator, "scaled_perm", space, &xi);
    }
    execute(&ctx, &p, &driver);
}

fn centered_l(space: SpaceId) -> PolyExpr {
    let arm = |x, y| PolyExpr::BoxClosed {
        space,
        bounds: [x, y]
            .map(|hi| (Rat::from_int(-2), Rat::from_int(hi)))
            .to_vec(),
    };
    PolyExpr::Union(Box::new(arm(2, 1)), Box::new(arm(1, 2)))
}

fn hexagon(p: &mut Program) -> (SpaceId, PolyExpr) {
    let space = p.add_space("A2", AmbientSpace::hexagonal_a2());
    let lattice = p.add_lattice("A2 lattice", space, Lattice::hexagonal_a2());
    (space, PolyExpr::Voronoi(lattice))
}

#[test]
fn polar_and_convex_hull() {
    let (mut p, space, _) = setup(3);
    let cube = PolyExpr::BoxClosed {
        space,
        bounds: vec![(Rat::from_int(-1), Rat::one()); 3],
    };
    let polar = |x| PolyExpr::Polar(Box::new(x));
    let cross = polar(cube);
    let (_, hex) = hexagon(&mut p);
    let plane = p.add_space("plane", AmbientSpace::euclidean(2));
    let l = centered_l(plane);
    let shapes = [
        cross.clone(),
        hex.clone(),
        polar(hex.clone()),
        polar(polar(hex)),
        polar(polar(l.clone())),
        PolyExpr::ConvexHull(Box::new(l)),
    ];
    let volumes = shapes
        .into_iter()
        .map(|poly| Expr::new(ExprKind::Vol(poly)))
        .collect();
    function(
        &mut p,
        "volumes",
        vec![],
        vec![],
        Ty::Tuple(vec![Ty::Float; 6]),
        Expr::new(ExprKind::Tuple(volumes)),
    );
    function(
        &mut p,
        "cross_transform",
        vec![],
        vec![ArgDecl::new("xi", Ty::VecR { space, dim: 3 })],
        Ty::Complex,
        Expr::new(ExprKind::FourierEval {
            poly: cross,
            arg: Box::new(Expr::var("xi")),
            inverse: false,
        }),
    );
    let ctx = Context::new();
    let mut evaluator = Evaluator::new(&ctx, &p);
    let mut driver = String::from("let v = volumes();");
    compare_value(
        &mut driver,
        "v",
        &evaluator.call("volumes", &[], &[]).unwrap(),
    );
    driver.push_str(
        "assert!((v.0 - 4.0/3.0).abs()<1e-11);
        assert!((v.1-v.3).abs()<1e-11);
        assert!((v.2 - 6.0*3.0_f64.sqrt()).abs()<1e-11);
        assert!((v.4-v.5).abs()<1e-11);
        assert!((v.5 - 15.5).abs()<1e-11);",
    );
    for xi in [[0.; 3], [0.19, -0.41, 0.73]] {
        compare_at(&mut driver, &mut evaluator, "cross_transform", space, &xi);
    }
    execute(&ctx, &p, &driver);
}

#[test]
fn facet_stokes() {
    let (mut p, space, _) = setup(3);
    let pyramid = PolyExpr::Vertices {
        space,
        vertices: [[0, 0, 0], [2, 0, 0], [0, 2, 0], [2, 2, 0], [1, 1, 2]]
            .iter()
            .map(|v| RatVec::from_ints(v))
            .collect(),
    };
    let (a2, hex) = hexagon(&mut p);
    let plane = p.add_space("plane", AmbientSpace::euclidean(2));
    let ctx = Context::new();
    let mut driver = String::new();
    for (name, space, poly) in [
        ("pyramid", space, pyramid),
        ("hexagon", a2, hex),
        ("ell", plane, centered_l(plane)),
    ] {
        let dim = p.space(space).space.dim();
        let vector = Ty::VecR { space, dim };
        let w = &[0.4, 0.7, -0.2][..dim];
        let facet_poly = PolyId(0);
        let surface = Expr::new(ExprKind::HausdorffFourierEval {
            poly: PolyExpr::Ref {
                id: facet_poly,
                param_args: vec![],
            },
            arg: Box::new(Expr::var("xi")),
            inverse: false,
        });
        let sum = |body| {
            Expr::new(ExprKind::FacetSum {
                poly: poly.clone(),
                facet_poly,
                normal_var: "n".into(),
                body: Box::new(body),
            })
        };
        let projection = Expr::binary(
            BinaryOp::Dot,
            Expr::new(ExprKind::VecLit {
                space,
                elements: w.iter().copied().map(Expr::float).collect(),
            }),
            Expr::var("n"),
        );
        let component = |op| {
            sum(Expr::binary(
                BinaryOp::VecScale,
                Expr::unary(op, surface.clone()),
                Expr::var("n"),
            ))
        };
        let body = Expr::new(ExprKind::Tuple(vec![
            Expr::new(ExprKind::FourierEval {
                poly: poly.clone(),
                arg: Box::new(Expr::var("xi")),
                inverse: false,
            }),
            sum(Expr::binary(BinaryOp::Mul, projection, surface.clone())),
            component(UnaryOp::Re),
            component(UnaryOp::Im),
        ]));
        function(
            &mut p,
            name,
            vec![],
            vec![ArgDecl::new("xi", vector.clone())],
            Ty::Tuple(vec![Ty::Complex, Ty::Complex, vector.clone(), vector]),
            body,
        );
        let mut evaluator = Evaluator::new(&ctx, &p);
        let gram = p.space(space).space.gram();
        for frequency in [[0.; 3], [0.19, -0.21, 0.31], [-0.37, 0.11, 0.29]] {
            let xi = &frequency[..dim];
            compare_at(&mut driver, &mut evaluator, name, space, xi);
            let dot = w
                .iter()
                .enumerate()
                .map(|(i, w)| {
                    w * xi
                        .iter()
                        .enumerate()
                        .map(|(j, x)| gram.get(i, j).to_f64() * x)
                        .sum::<f64>()
                })
                .sum::<f64>();
            writeln!(
                driver,
                "let factor = result.0 * Complex::new(0.0,-std::f64::consts::TAU);
                assert!((result.1 - factor * {dot:?}).norm() < 1e-11);
                for (i,x) in {xi:?}.into_iter().enumerate() {{
                    assert!((Complex::new(result.2[i],result.3[i]) - factor*x).norm() < 1e-11);
                }}"
            )
            .unwrap();
        }
    }
    execute(&ctx, &p, &driver);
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
        let conv = eval_function(&ctx, &p, "convolve", &[], &[f.clone(), h.clone()]).unwrap();
        let mut driver = format!(
            "let f={}; let h={}; let spectrum=forward(f.clone()); let recovered=inverse(spectrum.clone()); let conv=convolve(f.clone(),h);",
            signal_literal(&f),
            signal_literal(&h)
        );
        for (name, reference) in [
            ("spectrum", spectrum),
            ("recovered", recovered),
            ("conv", conv),
        ] {
            writeln!(driver, "assert_eq!({name}.len(),{count});").unwrap();
            for (i, z) in samples(&reference).into_iter().enumerate() {
                compare_value(
                    &mut driver,
                    &format!("{name}.data[{i}]"),
                    &Value::Complex(z),
                );
            }
        }
        driver.push_str("let energy=|v:&CosetTable<Complex>|v.data.iter().map(|x|x.norm().powi(2)).sum::<f64>(); assert!((energy(&f)-energy(&spectrum)/f.len() as f64).abs()<1e-12);");
        execute(&ctx, &p, &driver);
    }
}

fn signal_literal(v: &Value) -> String {
    let values = samples(v)
        .iter()
        .map(|z| format!("Complex::new({:?},{:?})", z.re, z.im))
        .collect::<Vec<_>>()
        .join(",");
    format!("CosetTable{{data:vec![{values}]}}")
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
    let dom = grid(s, z, 2);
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
            vec![ParamDecl::new("N")],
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
    let mut driver = format!("let taps={};", signal_literal(&taps));
    let mut slow = Evaluator::new(&ctx, &p).with_closed_sum_mode(ClosedSumMode::BruteForce);
    for coords in [vec![0., 0.], vec![0.13, -0.27], vec![0.5, 0.5]] {
        let args = [
            taps.clone(),
            Value::VecR {
                space: s,
                coords: coords.clone(),
            },
        ];
        let expected = slow.call("direct", &[5], &args).unwrap();
        for name in ["direct", "split"] {
            compare_value(
                &mut driver,
                &format!("{name}(5,taps.clone(),{coords:?})"),
                &expected,
            );
        }
    }
    execute(&ctx, &p, &driver);
}

fn grid(space: SpaceId, lattice: LatticeId, dim: usize) -> DomExpr {
    let mut halfspaces = vec![];
    for axis in 0..dim {
        let mut a = vec![0; dim];
        a[axis] = 1;
        halfspaces.push(hs(&a, 0, 0, ConstraintRel::Ge));
        halfspaces.push(hs(&a, 1, 0, ConstraintRel::Lt));
    }
    DomExpr::PolyAtLattice {
        lattice,
        poly: PolyExpr::HalfSpaces {
            space,
            param_names: vec!["N".into()],
            halfspaces,
        },
    }
}

fn congruence(z: LatticeId, modulus: i64, upper: i64) -> DomExpr {
    use PresburgerExpr as E;
    use PresburgerPred as P;
    let mut pred = P::Compare {
        lhs: E::Mod(
            Box::new(E::Add(Box::new(E::Coord(0)), Box::new(E::Coord(1)))),
            modulus,
        ),
        rel: ConstraintRel::Le,
        rhs: E::Const(Rat::from_int(upper)),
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
    DomExpr::Presburger {
        lattice: z,
        param_names: vec!["N".into()],
        pred,
    }
}

#[test]
fn dense_coset_buffers() {
    let ctx = Context::new();
    for dim in [2, 3] {
        let (mut p, s, z) = setup(dim);
        let (dom, layout, count) = if dim == 3 {
            let bcc = p.add_lattice("BCC", s, Lattice::bcc_3d());
            (grid(s, bcc, dim), LayoutHint::Affine, 2)
        } else {
            let sub = p.add_lattice(
                "even",
                s,
                p.lattice(z).lattice.scale(&Rat::from_int(2)).unwrap(),
            );
            (
                congruence(z, 2, 0),
                LayoutHint::Coset { sublattice: sub },
                4,
            )
        };
        let body = (0..dim).fold(Expr::int(0), |acc, i| {
            Expr::binary(
                BinaryOp::Add,
                Expr::binary(BinaryOp::Mul, acc, Expr::int(100)),
                coord("x", i),
            )
        });
        function(
            &mut p,
            "dense",
            vec![ParamDecl::new("N")],
            vec![],
            Ty::Table {
                dom: dom.clone(),
                layout: layout.clone(),
                elem: Box::new(Ty::Int),
            },
            Expr::new(ExprKind::TableFor {
                var: "x".into(),
                dom,
                layout,
                body: Box::new(body),
            }),
        );
        let checked =
            toric_typeck::check_program(&ctx, &p, toric_typeck::TypeckOptions::default()).unwrap();
        let module = toric_codegen::lower_program(&ctx, &p, &checked).unwrap();
        let plan = &module.layouts[0].storage;
        assert_eq!(
            plan.strategy,
            toric_codegen::layout::LayoutStrategy::CosetSplit
        );
        assert_eq!(plan.num_buffers(), count);
        let mut driver = String::new();
        for n in [7, 8] {
            let expected = table(eval_function(&ctx, &p, "dense", &[n], &[]).unwrap());
            let len = if dim == 3 {
                2 * n * n * n
            } else {
                (n * n + 1) / 2
            };
            let sizes = plan.buffer_sizes(&[n]).unwrap();
            assert_eq!(plan.alloc_size(&[n]).unwrap(), expected.entries.len());
            writeln!(driver,"let t=dense({n});assert_eq!(t.num_buffers(),{count});assert_eq!(t.len(),{len});assert_eq!(t.buffers.iter().map(Vec::len).collect::<Vec<_>>(),{sizes:?});for (k,v,pos) in [").unwrap();
            for (k, value) in &expected.entries {
                let Value::Int(v) = value else { panic!() };
                let pos = plan.locate(&[n], k).unwrap();
                writeln!(driver, "({k:?},{v},{pos:?}),").unwrap();
            }
            driver.push_str("]{assert_eq!((t.index)(&t.params,&k),pos);assert_eq!(*t.get(&k),v);}");
        }
        execute(&ctx, &p, &driver);
    }
}

#[test]
fn lifted_congruence_sums() {
    let ctx = Context::new();
    let (mut p, s, z) = setup(2);
    let dom = congruence(z, 3, 1);
    let phase = Expr::binary(
        BinaryOp::Dot,
        Expr::new(ExprKind::IndexToVecR("x".into())),
        Expr::var("xi"),
    );
    let weight = Expr::binary(BinaryOp::Mul, coord("x", 0), coord("x", 1));
    for (name, ty, args, body) in [
        ("poly", Ty::Int, vec![], weight.clone()),
        (
            "wave",
            Ty::Complex,
            vec![ArgDecl::new("xi", Ty::VecR { space: s, dim: 2 })],
            Expr::binary(BinaryOp::Mul, weight, Expr::unary(UnaryOp::ExpI, phase)),
        ),
    ] {
        function(
            &mut p,
            name,
            vec![ParamDecl::new("N")],
            args,
            ty,
            Expr::new(ExprKind::ClosedSum {
                var: "x".into(),
                dom: dom.clone(),
                body: Box::new(body),
            }),
        );
    }
    let mut slow = Evaluator::new(&ctx, &p).with_closed_sum_mode(ClosedSumMode::BruteForce);
    let mut driver = String::new();
    for n in [5, 8] {
        compare_value(
            &mut driver,
            &format!("poly({n})"),
            &slow.call("poly", &[n], &[]).unwrap(),
        );
        for coords in [vec![0., 0.], vec![0.13, -0.27]] {
            let actual = format!("wave({n},{coords:?})");
            compare_value(
                &mut driver,
                &actual,
                &slow
                    .call("wave", &[n], &[Value::VecR { space: s, coords }])
                    .unwrap(),
            );
        }
    }
    execute(&ctx, &p, &driver);
}

#[test]
fn coset_arithmetic_and_vector_sum() {
    let ctx = Context::new();
    let (mut p, s, z) = setup(2);
    let l = p.add_lattice(
        "L",
        s,
        Lattice::from_int_cols(AmbientSpace::euclidean(2), &[&[2, 1], &[0, 2]]).unwrap(),
    );
    let c = p.add_coset("C", z, l);
    let lit = Expr::new(ExprKind::CosetLit {
        coset: c,
        coords: vec![1, 0],
    });
    let cancel = Expr::binary(BinaryOp::Add, lit.clone(), Expr::unary(UnaryOp::Neg, lit));
    let check = Expr::binary(BinaryOp::Eq, cancel, Expr::new(ExprKind::CosetZero(c)));
    let projected = Expr::new(ExprKind::CosetProject {
        coset: c,
        index: IndexExpr::shifted("g", RatVec::from_ints(&[-1, 0])),
    });
    let offsets = Expr::new(ExprKind::CosetRuntimeSum {
        coset: c,
        var: "g".into(),
        body: Box::new(Expr::new(ExprKind::CosetToVecR(Box::new(projected)))),
    });
    function(
        &mut p,
        "laws",
        vec![],
        vec![],
        Ty::Tuple(vec![Ty::Bool, Ty::VecR { space: s, dim: 2 }]),
        Expr::new(ExprKind::Tuple(vec![check, offsets])),
    );
    let Value::Tuple(result) = eval_function(&ctx, &p, "laws", &[], &[]).unwrap() else {
        panic!()
    };
    assert_eq!(result[0], Value::Bool(true));
    let mut driver = "let (ok,offsets)=laws();assert!(ok);".to_owned();
    compare_value(&mut driver, "offsets", &result[1]);
    execute(&ctx, &p, &driver);
}

fn compare_scaled(
    driver: &mut String,
    evaluator: &mut Evaluator<'_>,
    name: &str,
    space: SpaceId,
    xi: &[f64],
) {
    for t in [1, 2, 3] {
        let expected = evaluator
            .call(
                name,
                &[t],
                &[Value::VecR {
                    space,
                    coords: xi.to_vec(),
                }],
            )
            .unwrap();
        writeln!(driver, "let result = {name}({t},{xi:?});").unwrap();
        compare_value(driver, "result", &expected);
    }
}

#[test]
fn translated_transforms() {
    let (mut p, space, _) = setup(2);
    let base = PolyExpr::Vertices {
        space,
        vertices: vec![
            RatVec::zeros(2),
            RatVec::from_ints(&[1, 0]),
            RatVec::from_ints(&[0, 1]),
        ],
    };
    let forward = PolyExpr::DilateParam {
        poly: Box::new(base.clone()),
        param: "t".into(),
    };
    let reflected = PolyExpr::Scale {
        poly: Box::new(base),
        factor: Rat::from_int(-1),
    };
    let transform = |poly, shift, inverse| {
        Expr::new(ExprKind::FourierEval {
            poly: PolyExpr::Translate {
                poly: Box::new(poly),
                shift,
            },
            arg: Box::new(Expr::var("xi")),
            inverse,
        })
    };
    function(
        &mut p,
        "translated",
        vec![ParamDecl::new("t")],
        vec![ArgDecl::new("xi", Ty::VecR { space, dim: 2 })],
        Ty::Tuple(vec![Ty::Complex; 2]),
        Expr::new(ExprKind::Tuple(vec![
            transform(
                forward,
                RatVec::new(vec![Rat::one(), Rat::new(-1, 2)]),
                false,
            ),
            transform(
                reflected,
                RatVec::new(vec![Rat::new(1, 4), Rat::new(3, 4)]),
                true,
            ),
        ])),
    );
    let ctx = Context::new();
    let mut evaluator = Evaluator::new(&ctx, &p);
    let mut driver = String::new();
    for xi in [[0., 0.], [0., 0.31], [0.25, 0.25], [0.19, -0.42]] {
        compare_scaled(&mut driver, &mut evaluator, "translated", space, &xi);
    }
    execute(&ctx, &p, &driver);
}

#[test]
fn dynamic_parameter_branches() {
    let (mut p, space, lattice) = setup(1);
    let dom = DomExpr::PolyAtLattice {
        lattice,
        poly: PolyExpr::DilateParam {
            poly: Box::new(PolyExpr::BoxClosed {
                space,
                bounds: vec![(Rat::zero(), Rat::one())],
            }),
            param: "n".into(),
        },
    };
    let sum = Expr::new(ExprKind::ClosedSum {
        var: "i".into(),
        dom,
        body: Box::new(coord("i", 0)),
    });
    let branch = |op, a, b| {
        Expr::new(ExprKind::If {
            cond: Box::new(Expr::binary(
                op,
                Expr::new(ExprKind::ParamRef("n".into())),
                Expr::int(2),
            )),
            then_br: Box::new(a),
            else_br: Box::new(b),
        })
    };
    function(
        &mut p,
        "dynamic",
        vec![],
        vec![ArgDecl::new("n", Ty::Int)],
        Ty::Tuple(vec![Ty::Int; 2]),
        Expr::new(ExprKind::LetParam {
            name: "n".into(),
            value: Box::new(Expr::binary(BinaryOp::Add, Expr::var("n"), Expr::int(1))),
            body: Box::new(Expr::new(ExprKind::Tuple(vec![
                branch(BinaryOp::Ge, sum.clone(), Expr::int(-1)),
                branch(BinaryOp::Lt, Expr::int(-2), sum),
            ]))),
        }),
    );
    let ctx = Context::new();
    let mut eval = Evaluator::new(&ctx, &p);
    let mut driver = String::new();
    for n in [-2, 0, 1, 4] {
        let expected = eval.call("dynamic", &[], &[Value::Int(n)]).unwrap();
        compare_value(&mut driver, &format!("dynamic({n})"), &expected);
    }
    execute(&ctx, &p, &driver);
}

#[test]
fn lattice_metrics() {
    use LatticeInvariantOp::{KissingNumber, Lambda1, MinNormSq, PackingDensity, PackingRadius};
    let ctx = Context::new();
    let mut p = Program::new();
    let cases = [
        ("a2", Lattice::hexagonal_a2()),
        ("bcc", Lattice::bcc_3d()),
        ("e8", Lattice::e8()),
    ];
    for (name, lat) in cases {
        let space = p.add_space(format!("space_{name}"), lat.space().clone());
        let lattice = p.add_lattice(format!("lat_{name}"), space, lat);
        let ops = [
            MinNormSq,
            Lambda1,
            PackingRadius,
            KissingNumber,
            PackingDensity,
        ];
        function(
            &mut p,
            name,
            vec![],
            vec![],
            Ty::Tuple(vec![Ty::Float, Ty::Float, Ty::Float, Ty::Int, Ty::Float]),
            Expr::new(ExprKind::Tuple(
                ops.map(|op| Expr::new(ExprKind::LatticeInvariant { op, lattice }))
                    .to_vec(),
            )),
        );
    }
    let mut eval = Evaluator::new(&ctx, &p);
    let mut driver = String::new();
    for name in ["a2", "bcc", "e8"] {
        compare_value(
            &mut driver,
            &format!("{name}()"),
            &eval.call(name, &[], &[]).unwrap(),
        );
    }
    execute(&ctx, &p, &driver);
}

fn uniform_field(
    space: SpaceId,
    poly: PolyExpr,
    lattice: LatticeId,
    radius: i64,
    value: Complex,
) -> Expr {
    let window = PolyExpr::BoxClosed {
        space,
        bounds: vec![(Rat::from_int(-radius), Rat::from_int(radius))],
    };
    let samples = Expr::new(ExprKind::TableFor {
        var: "k".into(),
        dom: DomExpr::PolyAtLattice {
            poly: window.clone(),
            lattice,
        },
        layout: LayoutHint::Affine,
        body: Box::new(Expr::complex(value)),
    });
    Expr::new(ExprKind::BandlimitedMake {
        poly,
        lattice,
        window,
        samples: Box::new(samples),
    })
}

#[test]
fn field_algebra() {
    let (mut p, space, lattice) = setup(1);
    let fine = p.add_lattice(
        "Fine",
        space,
        p.lattice(lattice).lattice.scale(&Rat::new(1, 2)).unwrap(),
    );
    let base = PolyExpr::BoxClosed {
        space,
        bounds: vec![(Rat::new(-1, 4), Rat::new(1, 4))],
    };
    let f = || Expr::var("f");
    let g = || Expr::var("g");
    let shift = RatVec::new(vec![Rat::new(1, 8)]);
    let modulate = |field| {
        Expr::new(ExprKind::BandlimitedModulate {
            field: Box::new(field),
            shift: shift.clone(),
        })
    };
    let evaluate = |field| {
        Expr::new(ExprKind::BandlimitedEval {
            field: Box::new(field),
            point: Box::new(Expr::var("x")),
        })
    };
    let mut results = vec![
        Expr::unary(UnaryOp::Neg, f()),
        Expr::binary(BinaryOp::Mul, Expr::float(2.5), f()),
        Expr::binary(BinaryOp::Div, f(), Expr::float(2.0)),
        Expr::binary(BinaryOp::Add, f(), g()),
        Expr::binary(BinaryOp::Sub, f(), g()),
        modulate(f()),
        modulate(modulate(f())),
        Expr::binary(BinaryOp::Add, f(), modulate(g())),
        Expr::new(ExprKind::BandlimitedResample {
            field: Box::new(f()),
            out_lattice: fine,
        }),
    ]
    .into_iter()
    .map(evaluate)
    .collect::<Vec<_>>();
    results.push(Expr::new(ExprKind::BandlimitedInner {
        lhs: Box::new(f()),
        rhs: Box::new(g()),
    }));
    let mut types = vec![Ty::Complex; results.len()];
    results.push(Expr::unary(UnaryOp::Norm, f()));
    types.push(Ty::Float);
    let args = vec![ArgDecl::new("x", Ty::VecR { space, dim: 1 })];
    let first = uniform_field(space, base.clone(), lattice, 2, Complex::new(0.4, -0.8));
    let alias = p.add_lattice("Alias", space, p.lattice(lattice).lattice.clone());
    let second = uniform_field(space, base.clone(), alias, 1, Complex::new(1.2, 0.3));
    function(
        &mut p,
        "algebra",
        vec![],
        args.clone(),
        Ty::Tuple(types),
        bind(
            "f",
            first,
            bind("g", second, Expr::new(ExprKind::Tuple(results))),
        ),
    );
    let scaled = PolyExpr::DilateParam {
        poly: Box::new(base),
        param: "t".into(),
    };
    let translated = PolyExpr::Translate {
        poly: Box::new(scaled.clone()),
        shift: shift.clone(),
    };
    function(
        &mut p,
        "scaled_field",
        vec![ParamDecl::new("t")],
        args,
        Ty::Tuple(vec![Ty::Complex; 2]),
        Expr::new(ExprKind::Tuple(
            [scaled, translated]
                .map(|poly| evaluate(uniform_field(space, poly, fine, 1, Complex::I)))
                .to_vec(),
        )),
    );
    p.functions
        .last_mut()
        .unwrap()
        .param_constraints
        .push(ParamConstraint::le("t", 3));
    check_field_algebra(&p, space);
}

fn check_field_algebra(p: &Program, space: SpaceId) {
    let ctx = Context::new();
    let mut eval = Evaluator::new(&ctx, p);
    let mut driver = String::new();
    for x in [[0.], [0.37], [-0.5]] {
        compare_at(&mut driver, &mut eval, "algebra", space, &x);
        compare_scaled(&mut driver, &mut eval, "scaled_field", space, &x);
    }
    execute(&ctx, p, &driver);
}

fn constant_field(space: SpaceId, lattice: LatticeId) -> Expr {
    let window = PolyExpr::BoxClosed {
        space,
        bounds: vec![(Rat::from_int(-1), Rat::from_int(1))],
    };
    let samples = Expr::new(ExprKind::TableFor {
        var: "k".into(),
        dom: DomExpr::PolyAtLattice {
            poly: window.clone(),
            lattice,
        },
        layout: LayoutHint::Affine,
        body: Box::new(Expr::complex(Complex::new(2.0, -1.0))),
    });
    Expr::new(ExprKind::BandlimitedMake {
        poly: PolyExpr::BoxClosed {
            space,
            bounds: vec![(Rat::new(-1, 4), Rat::new(1, 4))],
        },
        lattice,
        window,
        samples: Box::new(samples),
    })
}

#[test]
fn squared_norms_and_coordinates() {
    let ctx = Context::new();
    let (mut p, line, z) = setup(1);
    let fine = p.add_lattice(
        "Fine",
        line,
        p.lattice(z).lattice.scale(&Rat::new(1, 2)).unwrap(),
    );
    let space = p.add_space("Hex2", AmbientSpace::hexagonal_a2());
    let v = || Expr::var("x");
    let component = Expr::new(ExprKind::VecCoord {
        vec: Box::new(v()),
        axis: 1,
    });
    let values = vec![
        Expr::unary(UnaryOp::Norm, Expr::complex(Complex::new(-3.0, 4.0))),
        Expr::unary(UnaryOp::Norm, v()),
        Expr::unary(UnaryOp::Norm, constant_field(line, fine)),
        component,
    ];
    function(
        &mut p,
        "metrics",
        vec![],
        vec![ArgDecl::new("x", Ty::VecR { space, dim: 2 })],
        Ty::Tuple(vec![Ty::Float; values.len()]),
        Expr::new(ExprKind::Tuple(values)),
    );
    let n = coord("n", 0);
    function(
        &mut p,
        "moment",
        vec![],
        vec![],
        Ty::Float,
        Expr::new(ExprKind::ClosedSum {
            var: "n".into(),
            dom: box_dom(line, z, &[(-2, 3)]),
            body: Box::new(Expr::unary(
                UnaryOp::IntToFloat,
                Expr::binary(BinaryOp::Mul, n.clone(), n),
            )),
        }),
    );

    // Until typeck accepts NormSq, obtain the same operand types and the
    // exact closed-sum plan for norm_sq(n) = n[0]^2 on the unit lattice.
    let mut checked =
        toric_typeck::check_program(&ctx, &p, toric_typeck::TypeckOptions::default()).unwrap();
    let functions = &mut checked.elaborated.functions;
    let ExprKind::Tuple(items) = &mut functions[0].body.kind else {
        panic!()
    };
    for item in &mut items[..3] {
        let ExprKind::Unary(op, _) = &mut item.kind else {
            panic!()
        };
        *op = UnaryOp::NormSq;
    }
    let ExprKind::ClosedSum { body, .. } = &mut functions[1].body.kind else {
        panic!()
    };
    **body = Expr::unary(UnaryOp::NormSq, Expr::var("n"));
    let program = &checked.elaborated;
    let mut eval = Evaluator::new(&ctx, program).with_closed_sum_mode(ClosedSumMode::BruteForce);
    let mut driver = String::new();
    for x in [[2.0, 3.0], [-0.5, 1.25]] {
        compare_at(&mut driver, &mut eval, "metrics", space, &x);
    }
    compare_value(
        &mut driver,
        "moment()",
        &eval.call("moment", &[], &[]).unwrap(),
    );
    let source = toric_codegen::emit_rust_checked(&ctx, program, &checked, true).unwrap();
    execute_source(&source, &driver);
}

#[test]
fn ambient_index_and_coset_operands() {
    let ctx = Context::new();
    let (mut p, space, z) = setup(1);
    let fine = p.add_lattice(
        "Fine",
        space,
        p.lattice(z).lattice.scale(&Rat::new(1, 2)).unwrap(),
    );
    let coset = p.add_coset("C", fine, z);
    let component = |v| {
        Expr::new(ExprKind::VecCoord {
            vec: Box::new(v),
            axis: 0,
        })
    };
    let sum = |body| {
        Expr::new(ExprKind::Sum {
            var: "n".into(),
            dom: box_dom(space, fine, &[(0, 1)]),
            body: Box::new(body),
        })
    };
    let metrics = |index: Expr, representative: Expr, op| {
        Expr::new(ExprKind::Tuple(vec![
            sum(Expr::unary(op, index.clone())),
            sum(Expr::unary(UnaryOp::Norm, index.clone())),
            sum(component(index)),
            component(representative),
        ]))
    };
    let representative = Expr::new(ExprKind::CosetLit {
        coset,
        coords: vec![1],
    });
    function(
        &mut p,
        "ambient",
        vec![],
        vec![],
        Ty::Tuple(vec![Ty::Float; 4]),
        metrics(
            Expr::new(ExprKind::IndexToVecR("n".into())),
            Expr::new(ExprKind::CosetToVecR(Box::new(representative.clone()))),
            UnaryOp::Norm,
        ),
    );
    let mut checked =
        toric_typeck::check_program(&ctx, &p, toric_typeck::TypeckOptions::default()).unwrap();
    // Exercise the backend with implicit ambient conversions on raw operands.
    checked.elaborated.functions[0].body = metrics(Expr::var("n"), representative, UnaryOp::NormSq);
    let program = &checked.elaborated;
    let expected = Evaluator::new(&ctx, program)
        .call("ambient", &[], &[])
        .unwrap();
    let mut driver = String::from("let result = ambient();");
    compare_value(&mut driver, "result", &expected);
    let source = toric_codegen::emit_rust_checked(&ctx, program, &checked, true).unwrap();
    execute_source(&source, &driver);
}

fn assertion_program() -> Program {
    let (mut p, space, lattice) = setup(1);
    let hex = p.add_space("Hex2", AmbientSpace::hexagonal_a2());
    let vector = |space, coords: &[f64]| {
        Expr::new(ExprKind::VecLit {
            space,
            elements: coords.iter().copied().map(Expr::float).collect(),
        })
    };
    let near = |lhs: Expr, rhs: Expr, tol| AssertKind::Near {
        lhs: lhs.into(),
        rhs: rhs.into(),
        tol: Expr::float(tol).into(),
    };
    let kernel = Expr::new(ExprKind::FourierEval {
        poly: PolyExpr::BoxClosed {
            space,
            bounds: vec![(Rat::zero(), Rat::one())],
        },
        arg: vector(space, &[0.0]).into(),
        inverse: false,
    });
    for (name, kind) in [
        (
            "truth",
            AssertKind::Bool(Expr::new(ExprKind::BoolLit(true)).into()),
        ),
        (
            "equal",
            AssertKind::Eq(Expr::int(3).into(), Expr::int(3).into()),
        ),
        ("real", near(Expr::float(1.0), Expr::float(1.25), 0.25)),
        (
            "kernel at 0!",
            near(kernel, Expr::complex(Complex::ONE), 1e-12),
        ),
        (
            "Hex2",
            near(vector(hex, &[1.0, -1.0]), vector(hex, &[0.0, 0.0]), 1.0),
        ),
        (
            "fails",
            near(vector(hex, &[1.0, 1.0]), vector(hex, &[0.0, 0.0]), 1.5),
        ),
    ] {
        p.add_test(TestDef {
            name: name.into(),
            body: Expr::new(ExprKind::Assert(kind)),
            span: Span::default(),
        });
    }
    p.add_test(TestDef {
        name: "table helpers".into(),
        body: Expr::new(ExprKind::Let {
            name: "values".into(),
            ty: None,
            value: Expr::new(ExprKind::TableFor {
                var: "n".into(),
                dom: box_dom(space, lattice, &[(0, 2)]),
                layout: LayoutHint::Affine,
                body: coord("n", 0).into(),
            })
            .into(),
            body: Expr::new(ExprKind::Tuple(vec![])).into(),
        }),
        span: Span::default(),
    });
    p
}

#[test]
fn generated_assertion_tests() {
    let ctx = Context::new();
    let p = assertion_program();
    let dir = std::env::temp_dir().join(format!("toric-assertions-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("assertions.rs");
    let binary = dir.join("assertions");
    for emit_tests in [false, true] {
        let options = toric_codegen::CodegenOptions {
            emit_tests,
            ..Default::default()
        };
        let source = toric_codegen::emit_rust(&ctx, &p, options).unwrap();
        assert!(source.contains("fn __toric_kernel_0"));
        assert!(source.contains("fn __toric_layout_0_sizes"));
        assert!(source.contains("fn __toric_loop_0"));
        assert_eq!(
            source.contains("fn __toric_test_3_kernel_at_0_"),
            emit_tests
        );
        std::fs::write(&src, source).unwrap();
        let flags = if emit_tests {
            ["--test", "-O"]
        } else {
            ["--crate-type", "lib"]
        };
        let output = std::process::Command::new("rustc")
            .args(["--edition", "2024", "-D", "warnings"])
            .args(flags)
            .arg(&src)
            .arg("-o")
            .arg(&binary)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let passing = std::process::Command::new(&binary)
        .args(["--skip", "fails"])
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&passing.stdout);
    assert!(
        passing.status.success() && stdout.contains("6 passed"),
        "{stdout}"
    );
    let failing = std::process::Command::new(&binary)
        .arg("fails")
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&failing.stdout);
    assert!(
        !failing.status.success() && stdout.contains("assert_near! failed"),
        "{stdout}"
    );
    std::fs::remove_dir_all(dir).unwrap();

    let options = toric_typeck::TypeckOptions::default();
    let checked = toric_typeck::check_program(&ctx, &p, options).unwrap();
    let plan =
        toric_codegen::inspect_program(&ctx, &p, &checked, Some("kernel at 0!"), options).unwrap();
    assert!(plan.contains("test \"kernel at 0!\"") && plan.contains("fourier kernel"));
}

#[test]
fn checked_test_kernels_follow_functions_in_operand_order() {
    let ctx = Context::new();
    let (mut p, space, _) = setup(1);
    // Obtain checked kernels independently of frontend support for test declarations.
    for width in 1..=4 {
        let body = Expr::new(ExprKind::FourierEval {
            poly: PolyExpr::BoxClosed {
                space,
                bounds: vec![(Rat::zero(), Rat::from_int(width))],
            },
            arg: Expr::new(ExprKind::VecLit {
                space,
                elements: vec![Expr::float(0.0)],
            })
            .into(),
            inverse: false,
        });
        function(
            &mut p,
            &format!("k{width}"),
            vec![],
            vec![],
            Ty::Complex,
            body,
        );
    }
    let options = toric_typeck::TypeckOptions::default();
    let mut checked = toric_typeck::check_program(&ctx, &p, options).unwrap();
    let mut operands = checked
        .elaborated
        .functions
        .split_off(1)
        .into_iter()
        .map(|f| f.body);
    let kind = AssertKind::Near {
        lhs: operands.next().unwrap().into(),
        rhs: operands.next().unwrap().into(),
        tol: Expr::unary(UnaryOp::Re, operands.next().unwrap()).into(),
    };
    checked.elaborated.add_test(TestDef {
        name: "ordered".into(),
        body: Expr::new(ExprKind::Assert(kind)),
        span: Span::default(),
    });
    let program = &checked.elaborated;
    let module = toric_codegen::lower_program(&ctx, program, &checked).unwrap();
    assert!(!module.emit_tests);
    let body = &module.tests[0].body;
    for (i, name) in ["__a", "__b", "__t"].iter().enumerate() {
        let statement = body
            .lines()
            .find(|line| line.contains(&format!("let {name} =")))
            .unwrap();
        assert!(
            statement.contains(&format!("__toric_kernel_{}", i + 1)),
            "{statement}"
        );
    }
    let plan =
        toric_codegen::inspect_program(&ctx, program, &checked, Some("ordered"), options).unwrap();
    assert!(!plan.contains("base_volume: 1"));
    assert_eq!(plan.matches("base_volume: ").count(), 3);
}

fn component_map(src: &DomExpr, dst: &DomExpr, outputs: Vec<PresburgerExpr>) -> AffExpr {
    AffExpr::QuasiAffine {
        source: src.clone().into(),
        target: dst.clone().into(),
        param_names: vec![],
        outputs,
        mode: AffCoordMode::Component,
    }
}

fn neighbor(src: &DomExpr, dst: &DomExpr, delta: [i64; 2]) -> AffExpr {
    use PresburgerExpr::{Add, Const, Coord};
    let outputs = delta
        .into_iter()
        .enumerate()
        .map(|(i, d)| Add(Coord(i).into(), Const(d.into()).into()))
        .collect();
    component_map(src, dst, outputs)
}

fn aff_apply(aff: &AffExpr, dim: usize) -> Expr {
    Expr::new(ExprKind::AffApply {
        aff: aff.clone().into(),
        arg: IndexExpr::var("p", dim),
    })
}

fn aff_index(table: &str, aff: &AffExpr) -> Expr {
    Expr::new(ExprKind::AffIndex {
        table: Expr::var(table).into(),
        aff: aff.clone().into(),
        index: IndexExpr::var("p", 2),
    })
}

fn tabulate(dom: &DomExpr, body: Expr) -> Expr {
    Expr::new(ExprKind::TableFor {
        var: "p".into(),
        dom: dom.clone(),
        body: body.into(),
        layout: LayoutHint::Affine,
    })
}

fn bind(name: &str, value: Expr, body: Expr) -> Expr {
    Expr::new(ExprKind::Let {
        name: name.into(),
        ty: None,
        value: value.into(),
        body: body.into(),
    })
}

fn tags(dom: &DomExpr) -> Expr {
    tags_with_layout(dom, LayoutHint::Affine)
}

fn tags_with_layout(dom: &DomExpr, layout: LayoutHint) -> Expr {
    Expr::new(ExprKind::TableFor {
        var: "p".into(),
        dom: dom.clone(),
        body: Expr::binary(
            BinaryOp::Add,
            Expr::binary(BinaryOp::Mul, Expr::int(100), coord("p", 0)),
            coord("p", 1),
        )
        .into(),
        layout,
    })
}

fn compare_call(ctx: &Context, p: &Program, func: &str, params: &[i64]) -> String {
    let expected = eval_function(ctx, p, func, params, &[]).unwrap();
    let args = params
        .iter()
        .map(i64::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let mut driver = format!("let result = {func}({args});");
    compare_value(&mut driver, "result", &expected);
    driver
}

#[test]
fn aff_tile4_and_inverse() {
    use PresburgerExpr::{Coord, Div, Mod};
    let (mut p, s, z) = setup(1);
    let plane = p.add_space("Plane", AmbientSpace::euclidean(2));
    let z2 = p.add_lattice("Z2", plane, Lattice::standard(p.space(plane).space.clone()));
    // Include negative indices to distinguish floor division from truncation.
    let line = box_dom(s, z, &[(-4, 7)]);
    let tiles = box_dom(plane, z2, &[(-1, 1), (0, 3)]);
    let map = component_map(
        &line,
        &tiles,
        vec![Div(Coord(0).into(), 4), Mod(Coord(0).into(), 4)],
    );
    let id = p.add_aff("tile4", vec![], line.clone(), tiles.clone(), map);
    let tile = AffExpr::Ref {
        id,
        param_args: vec![],
    };
    let inverse = AffExpr::Inverse(tile.clone().into());
    let shifted = box_dom(s, z, &[(0, 11)]);
    let read = Expr::new(ExprKind::AffIndex {
        table: tags(&tiles).into(),
        aff: tile.clone().into(),
        index: IndexExpr::shifted("p", RatVec::from_ints(&[-4])),
    });
    function(
        &mut p,
        "shifted",
        vec![],
        vec![],
        table_ty(shifted.clone(), Ty::Int),
        tabulate(&shifted, read),
    );
    let ctx = Context::new();
    let mut driver = compare_call(&ctx, &p, "shifted", &[]);
    for (name, aff, dim) in [("tiled", tile, 1), ("untiled", inverse, 2)] {
        let (source, target) = p.aff_endpoints(&aff);
        function(
            &mut p,
            name,
            vec![],
            vec![],
            table_ty(source.clone(), Ty::Index(target)),
            tabulate(&source, aff_apply(&aff, dim)),
        );
        driver.push_str(&compare_call(&ctx, &p, name, &[]));
    }
    // Even with no source pieces, lowering the loop body needs a typed index.
    let empty = DomExpr::Empty(z);
    let dead = component_map(&empty, &tiles, vec![Coord(0), Coord(0)]);
    function(
        &mut p,
        "empty",
        vec![],
        vec![],
        table_ty(empty.clone(), Ty::Index(tiles)),
        tabulate(&empty, aff_apply(&dead, 1)),
    );
    driver.push_str(&compare_call(&ctx, &p, "empty", &[]));
    execute(&ctx, &p, &driver);
}

fn wrap_east(p: &mut Program, s: SpaceId, z: LatticeId) -> AffExpr {
    use PresburgerExpr::{Const, Coord};
    let strip = |end| DomExpr::PolyAtLattice {
        lattice: z,
        poly: PolyExpr::ParamBox {
            space: s,
            bounds: vec![
                (ParamAff::constant(0), end),
                (ParamAff::constant(0), ParamAff::constant(3)),
            ],
            half_open: true,
        },
    };
    let all = strip(ParamAff::var("N"));
    let left = strip(ParamAff::new(vec![("N".into(), 1)], -1));
    let edge = DomExpr::Subtract(all.clone().into(), left.clone().into());
    let east = neighbor(&left, &all, [1, 0]);
    let wrap = component_map(&edge, &all, vec![Const(0.into()), Coord(1)]);
    let id = p.add_aff_constrained(
        "wrap_east",
        vec![ParamDecl::new("N")],
        vec![ParamConstraint::ge("N", 1)],
        all.clone(),
        all.clone(),
        AffExpr::Piecewise {
            source: all.clone().into(),
            target: all.into(),
            arms: vec![(left, east), (edge, wrap)],
        },
    );
    AffExpr::Ref {
        id,
        param_args: vec![ParamAff::var("width")],
    }
}

#[test]
fn aff_wrap_east_index_argument_and_result() {
    let (mut p, s, z) = setup(2);
    let east = wrap_east(&mut p, s, z);
    let (grid, _) = p.aff_endpoints(&east);
    let point = Ty::Index(grid.clone());
    let params = vec![ParamDecl::new("width")];
    function(
        &mut p,
        "step",
        params.clone(),
        vec![ArgDecl::new("p", point.clone())],
        point.clone(),
        aff_apply(&east, 2),
    );
    let call = Expr::new(ExprKind::Call {
        func: "step".into(),
        param_args: vec![ParamAff::var("width")],
        args: vec![Expr::var("p")],
    });
    let body = bind(
        "q",
        call,
        Expr::new(ExprKind::Tuple(vec![
            Expr::var("q"),
            index("tags", "q", &[0, 0]),
            aff_index("tags", &east),
        ])),
    );
    function(
        &mut p,
        "wrapped",
        params,
        vec![],
        table_ty(grid.clone(), Ty::Tuple(vec![point, Ty::Int, Ty::Int])),
        bind("tags", tags(&grid), tabulate(&grid, body)),
    );
    let ctx = Context::new();
    let source =
        toric_codegen::emit_rust(&ctx, &p, toric_codegen::CodegenOptions::default()).unwrap();
    assert!(!source.contains("v_tags.clone()"));
    let driver = [1, 2, 5]
        .map(|n| compare_call(&ctx, &p, "wrapped", &[n]))
        .join("\n");
    execute_source(&source, &driver);
}

#[test]
fn aff_cross_lattice_ambient_and_component() {
    use PresburgerExpr::{Coord, Scale};
    let (mut p, s, z) = setup(2);
    let l2 = p.add_lattice(
        "L2",
        s,
        Lattice::from_int_cols(p.space(s).space.clone(), &[&[1, 1], &[1, 4]]).unwrap(),
    );
    let even = p.add_lattice(
        "Even",
        s,
        p.lattice(z).lattice.scale(&Rat::from_int(2)).unwrap(),
    );
    let src = box_dom(s, l2, &[(-2, 2); 2]);
    let dst = box_dom(s, even, &[(-8, 8); 2]);
    let components = component_map(&src, &dst, vec![Coord(0), Coord(1)]);
    let ambient = AffExpr::QuasiAffine {
        source: src.clone().into(),
        target: dst.clone().into(),
        param_names: vec![],
        outputs: (0..2)
            .map(|axis| Scale(2.into(), Coord(axis).into()))
            .collect(),
        mode: AffCoordMode::Ambient,
    };
    let ctx = Context::new();
    let mut driver = String::new();
    for (name, map) in [("components", components), ("ambient", ambient)] {
        // Observe both the component key and the physical point of a bound index.
        let values = Expr::new(ExprKind::Tuple(vec![
            coord("q", 0),
            coord("q", 1),
            Expr::new(ExprKind::IndexToVecR("q".into())),
            index("tags", "q", &[0, 0]),
            aff_index("tags", &map),
        ]));
        let elem = Ty::Tuple(vec![
            Ty::Int,
            Ty::Int,
            Ty::VecR { space: s, dim: 2 },
            Ty::Int,
            Ty::Int,
        ]);
        let body = bind("q", aff_apply(&map, 2), values);
        function(
            &mut p,
            name,
            vec![],
            vec![],
            table_ty(src.clone(), elem),
            bind("tags", tags(&dst), tabulate(&src, body)),
        );
        driver.push_str(&compare_call(&ctx, &p, name, &[]));
    }
    execute(&ctx, &p, &driver);
}

#[test]
fn aff_stencil_halo_image_and_preimage_reductions() {
    let (mut p, s, z) = setup(2);
    let tile = box_dom(s, z, &[(0, 4), (0, 2)]);
    let shift = |delta| neighbor(&tile, &DomExpr::Universe(z), delta);
    let neighbors = [[1, 0], [-1, 0], [0, 1], [0, -1]]
        .into_iter()
        .map(|delta| DomExpr::Image {
            aff: shift(delta).into(),
            dom: tile.clone().into(),
        })
        .reduce(|a, b| DomExpr::Union(a.into(), b.into()))
        .unwrap();
    let halo = DomExpr::Subtract(neighbors.into(), tile.clone().into());
    let east_edge = DomExpr::Preimage {
        aff: shift([1, 0]).into(),
        dom: halo.clone().into(),
    };
    let sum = |dom| {
        Expr::new(ExprKind::Sum {
            var: "p".into(),
            dom,
            body: Expr::binary(BinaryOp::Mul, coord("p", 0), coord("p", 0)).into(),
        })
    };
    function(
        &mut p,
        "stencil",
        vec![],
        vec![],
        Ty::Tuple(vec![Ty::Int; 4]),
        Expr::new(ExprKind::Tuple(vec![
            Expr::new(ExprKind::Card(halo.clone())),
            sum(halo),
            Expr::new(ExprKind::Card(east_edge.clone())),
            sum(east_edge),
        ])),
    );
    let ctx = Context::new();
    execute(&ctx, &p, &compare_call(&ctx, &p, "stencil", &[]));
}

fn pullback(table: Expr, aff: &AffExpr) -> Expr {
    Expr::new(ExprKind::Pullback {
        table: table.into(),
        aff: aff.clone().into(),
    })
}

fn read_at_p(table: Expr) -> Expr {
    Expr::new(ExprKind::Index {
        table: table.into(),
        index: IndexExpr::var("p", 2),
    })
}

#[test]
fn aff_wavefront_recurrence() {
    let (mut p, s, z) = setup(2);
    let grid = box_dom(s, z, &[(0, 5); 2]);
    let interior = box_dom(s, z, &[(1, 5); 2]);
    let boundary = DomExpr::Subtract(grid.clone().into(), interior.clone().into());
    let mut direction = |name, delta| {
        let map = neighbor(&interior, &grid, delta);
        let id = p.add_aff(name, vec![], interior.clone(), grid.clone(), map);
        AffExpr::Ref {
            id,
            param_args: vec![],
        }
    };
    let west = direction("west", [-1, 0]);
    let south = direction("south", [0, -1]);
    let update = Expr::binary(
        BinaryOp::Add,
        read_at_p(pullback(Expr::var("dp"), &west)),
        aff_index("dp", &south),
    );
    for (name, layout) in [
        ("wave", LayoutHint::Affine),
        ("packed_wave", LayoutHint::Packed),
    ] {
        function(
            &mut p,
            name,
            vec![],
            vec![],
            Ty::Table {
                dom: grid.clone(),
                elem: Ty::Int.into(),
                layout: layout.clone(),
            },
            Expr::new(ExprKind::RecTable {
                name: "dp".into(),
                elem_ty: Ty::Int.into(),
                var: "p".into(),
                dom: grid.clone().into(),
                arms: vec![
                    (boundary.clone(), Expr::int(1)),
                    (interior.clone(), update.clone()),
                ],
                layout,
                schedule_hint: None,
            }),
        );
    }
    let ctx = Context::new();
    let module = lower_checked(&ctx, &p);
    assert_eq!(module.layouts.len(), 2);
    let mut driver = String::new();
    for (i, f) in module.functions.iter().enumerate() {
        assert!(!f.body.contains(&format!("buffer_{i}.clone()")));
        driver.push_str(&compare_call(&ctx, &p, &f.name, &[]));
    }
    execute_lowered(&module, &driver);
}

fn addition_program() -> (Program, AffExpr) {
    use PresburgerExpr::{Add, Coord};
    let (mut p, plane, lattice) = setup(2);
    let line = p.add_space("Line", AmbientSpace::euclidean(1));
    let z = p.add_lattice("Z1", line, Lattice::standard(p.space(line).space.clone()));
    let source = grid(plane, lattice, 2);
    let params = vec![ParamDecl::new("N")];
    let sums = p.add_dom(
        "SumDom",
        z,
        params.clone(),
        DomExpr::PolyAtLattice {
            lattice: z,
            poly: PolyExpr::ParamBox {
                space: line,
                bounds: vec![(
                    ParamAff::constant(0),
                    ParamAff::new(vec![("N".into(), 2)], -1),
                )],
                half_open: true,
            },
        },
    );
    let target = DomExpr::Ref {
        id: sums,
        param_args: vec![ParamAff::var("N")],
    };
    let add = component_map(
        &source,
        &target,
        vec![Add(Coord(0).into(), Coord(1).into())],
    );
    let id = p.add_aff_constrained(
        "add",
        params,
        vec![ParamConstraint::ge("N", 1)],
        source,
        target,
        add,
    );
    (
        p,
        AffExpr::Ref {
            id,
            param_args: vec![ParamAff::var("N")],
        },
    )
}

fn over_fibers(p: &Program, aff: &AffExpr, body: impl FnOnce(DomExpr) -> Expr) -> Expr {
    let target = p.aff_endpoints(aff).1;
    let dim = p.lattice(p.aff_lattices(aff).1).lattice.dim();
    let param_names: Vec<_> = (0..dim)
        .map(|axis| format_fiber_param("y", 0, axis))
        .collect();
    let fiber = DomExpr::Fiber {
        aff: aff.clone().into(),
        point: param_names.iter().map(ParamAff::var).collect(),
    };
    let promoted = Expr::new(ExprKind::WithIndexParams {
        index: "y".into(),
        dom: target.clone().into(),
        param_names,
        body: body(fiber).into(),
    });
    Expr::new(ExprKind::TableFor {
        var: "y".into(),
        dom: target,
        body: promoted.into(),
        layout: LayoutHint::Affine,
    })
}

fn lower_checked(ctx: &Context, p: &Program) -> toric_codegen::LoweredModule {
    let checked =
        toric_typeck::check_program(ctx, p, toric_typeck::TypeckOptions::default()).unwrap();
    toric_codegen::lower_program(ctx, p, &checked).unwrap()
}

fn execute_lowered(module: &toric_codegen::LoweredModule, driver: &str) {
    use toric_codegen::{Backend, RustBackend};
    execute_source(&RustBackend.emit_module(module).unwrap(), driver);
}

#[test]
fn fiber_card_and_closed_sums_use_no_inner_domain_loops() {
    use BinaryOp::{Add, Mul, Sub};
    let (mut p, add) = addition_program();
    let target = p.aff_endpoints(&add).1;
    let counts = over_fibers(&p, &add, |dom| Expr::new(ExprKind::Card(dom)));
    let weights = over_fibers(&p, &add, |dom| {
        let closed = |body: Expr| {
            Expr::new(ExprKind::ClosedSum {
                var: "x".into(),
                dom: dom.clone(),
                body: body.into(),
            })
        };
        let polynomial = Expr::binary(Add, coord("x", 0), coord("y", 0));
        let phase = Expr::binary(
            Add,
            Expr::binary(Sub, coord("x", 0), coord("x", 1)),
            coord("y", 0),
        );
        let angle = Expr::binary(
            Mul,
            Expr::float(0.25),
            Expr::unary(UnaryOp::IntToFloat, phase),
        );
        Expr::new(ExprKind::Tuple(vec![
            closed(polynomial),
            closed(Expr::unary(UnaryOp::ExpI, angle)),
            Expr::param(format_fiber_param("y", 0, 0)),
            Expr::new(ExprKind::IndexToVecR("y".into())),
        ]))
    });
    let point = Ty::VecR {
        space: p.lattice(p.aff_lattices(&add).1).space,
        dim: 1,
    };
    for (name, elem, body) in [
        ("tent", Ty::Int, counts),
        (
            "weights",
            Ty::Tuple(vec![Ty::Int, Ty::Complex, Ty::Int, point]),
            weights,
        ),
    ] {
        function(
            &mut p,
            name,
            vec![ParamDecl::new("N")],
            vec![],
            table_ty(target.clone(), elem),
            body,
        );
    }
    let ctx = Context::new();
    let module = lower_checked(&ctx, &p);
    // Only the output table's visitor and fill loop may iterate a domain.
    assert_eq!(module.loops.len(), 4);
    assert!(module.loops.iter().all(|l| l.params == ["N"]));
    let mut eval = Evaluator::new(&ctx, &p).with_closed_sum_mode(ClosedSumMode::BruteForce);
    let mut driver = String::new();
    for n in [1, 2, 7] {
        for name in ["tent", "weights"] {
            let expected = eval.call(name, &[n], &[]).unwrap();
            writeln!(driver, "let result = {name}({n});").unwrap();
            compare_value(&mut driver, "result", &expected);
        }
    }
    execute_lowered(&module, &driver);
}

#[test]
fn local_fiber_layout_keeps_all_scoped_parameters() {
    let (mut p, add) = addition_program();
    let target = p.aff_endpoints(&add).1;
    let body = over_fibers(&p, &add, |dom| {
        let local = Expr::new(ExprKind::TableFor {
            var: "x".into(),
            dom: dom.clone(),
            body: Expr::binary(BinaryOp::Add, coord("x", 1), Expr::param("bias")).into(),
            layout: LayoutHint::Packed,
        });
        let sum = sum_x(dom, index("local", "x", &[0, 0]));
        Expr::new(ExprKind::LetParam {
            name: "bias".into(),
            value: coord("y", 0).into(),
            body: bind("local", local, sum).into(),
        })
    });
    function(
        &mut p,
        "local_sum",
        vec![ParamDecl::new("N")],
        vec![],
        table_ty(target, Ty::Int),
        body,
    );
    let ctx = Context::new();
    let module = lower_checked(&ctx, &p);
    assert_eq!(
        module.layouts[0].params,
        ["N", &format_fiber_param("y", 0, 0), "bias"]
    );
    assert_eq!(module.layouts[1].params, ["N"]);
    let driver = [1, 3, 6]
        .map(|n| compare_call(&ctx, &p, "local_sum", &[n]))
        .join("\n");
    execute_lowered(&module, &driver);
}

fn push_add(table: Expr, aff: &AffExpr) -> Expr {
    Expr::new(ExprKind::PushAdd {
        table: table.into(),
        aff: aff.clone().into(),
        layout: LayoutHint::Affine,
    })
}

fn sum_x(dom: DomExpr, body: Expr) -> Expr {
    Expr::new(ExprKind::Sum {
        var: "x".into(),
        dom,
        body: body.into(),
    })
}

#[test]
fn fiber_stride_and_correlated_lookup_and_push_add() {
    use PresburgerExpr::{Coord, Mod, Scale};
    let (mut p, s, z) = setup(1);
    let source = box_dom(s, z, &[(0, 4)]);
    let target = box_dom(s, z, &[(0, 9)]);
    let upsample = component_map(&source, &target, vec![Scale(2.into(), Coord(0).into())]);
    // The bound -4 <= x - y <= 0 needs the correlation y = 2*x.
    let offsets = box_dom(s, z, &[(-4, 0)]);
    let tbl = tabulate(
        &offsets,
        Expr::binary(BinaryOp::Add, Expr::int(10), coord("p", 0)),
    );
    let direct = over_fibers(&p, &upsample, |dom| {
        let mut difference = IndexExpr::var("x", 1);
        difference.var_terms.push((
            "y".into(),
            toric_geom::RatMat::from_int_rows(&[&[-1]]).unwrap(),
        ));
        let read = Expr::new(ExprKind::Index {
            table: Expr::var("tbl").into(),
            index: difference,
        });
        sum_x(dom, read)
    });
    let values = tabulate(
        &source,
        Expr::binary(BinaryOp::Sub, Expr::int(10), coord("p", 0)),
    );
    for (name, body) in [
        ("gather", bind("tbl", tbl, direct)),
        ("upsampled", push_add(values, &upsample)),
    ] {
        function(
            &mut p,
            name,
            vec![],
            vec![],
            table_ty(target.clone(), Ty::Int),
            body,
        );
    }
    // Here the fiber itself is strided, with several points per output.
    let residues = box_dom(s, z, &[(0, 1)]);
    let parity = component_map(&target, &residues, vec![Mod(Coord(0).into(), 2)]);
    let strided = over_fibers(&p, &parity, |dom| sum_x(dom, coord("x", 0)));
    function(
        &mut p,
        "strided",
        vec![],
        vec![],
        table_ty(residues, Ty::Int),
        strided,
    );

    let ctx = Context::new();
    let module = lower_checked(&ctx, &p);
    for f in &module.functions {
        assert!(!f.body.contains(".to_vec()") && !f.body.contains("v_tbl.clone()"));
    }
    let mut driver = ["gather", "upsampled", "strided"]
        .map(|name| compare_call(&ctx, &p, name, &[]))
        .join("\n");
    driver.push_str(
        "let t = upsampled();
         for y in 0..10 {
             assert_eq!(*t.get(&[y]), if y % 2 == 0 { 10 - y/2 } else { 0 });
         }",
    );
    execute_lowered(&module, &driver);
}

#[test]
fn fused_and_materialized_pullbacks_follow_layouts() {
    use PresburgerExpr::Coord;
    use toric_codegen::layout::LayoutStrategy;
    let ctx = Context::new();
    for (layout, strategy) in [
        (LayoutHint::Affine, LayoutStrategy::AffineBox),
        (LayoutHint::Packed, LayoutStrategy::PackedEhrhart),
    ] {
        let (mut p, s, z) = setup(2);
        let a = box_dom(s, z, &[(1, 3), (0, 2)]);
        let cut = DomExpr::Subtract(
            box_dom(s, z, &[(0, 2); 2]).into(),
            box_dom(s, z, &[(2, 2); 2]).into(),
        );
        let b = DomExpr::Ref {
            id: p.add_dom_with_layout("B", z, vec![], vec![], cut, layout.clone()),
            param_args: vec![],
        };
        // Transposing before translating distinguishes the composition order.
        let f = neighbor(&b, &a, [1, 0]);
        let g = component_map(&b, &b, vec![Coord(1), Coord(0)]);
        let ty = |dom: &DomExpr| Ty::Table {
            dom: dom.clone(),
            elem: Ty::Float.into(),
            layout: layout.clone(),
        };
        let tab = |dom: &DomExpr, body: Expr| {
            Expr::new(ExprKind::TableFor {
                var: "p".into(),
                dom: dom.clone(),
                body: body.into(),
                layout: layout.clone(),
            })
        };
        let tag = Expr::binary(
            BinaryOp::Add,
            Expr::binary(BinaryOp::Mul, Expr::int(10), coord("p", 0)),
            coord("p", 1),
        );
        function(
            &mut p,
            "input",
            vec![],
            vec![],
            ty(&a),
            tab(&a, Expr::unary(UnaryOp::IntToFloat, tag)),
        );
        let view = pullback(Expr::var("t"), &f);
        let chain = tab(&b, read_at_p(pullback(view.clone(), &g)));
        for (name, body) in [("view", view), ("chain", chain)] {
            function(
                &mut p,
                name,
                vec![],
                vec![ArgDecl::new("t", ty(&a))],
                ty(&b),
                body,
            );
        }

        let module = lower_checked(&ctx, &p);
        // Each function has exactly its result table. Neither read clones t.
        assert_eq!(module.layouts.len(), 3);
        assert!(
            module
                .layouts
                .iter()
                .all(|l| l.storage.strategy == strategy)
        );
        for f in &module.functions[1..] {
            assert!(!f.body.contains("v_t.clone()") && !f.body.contains(".to_vec()"));
        }
        let input = eval_function(&ctx, &p, "input", &[], &[]).unwrap();
        let mut driver = String::new();
        for name in ["view", "chain"] {
            let expected =
                eval_function(&ctx, &p, name, &[], std::slice::from_ref(&input)).unwrap();
            writeln!(driver, "let result = {name}(input());").unwrap();
            compare_value(&mut driver, "result", &expected);
        }
        execute_lowered(&module, &driver);
    }
}

fn complex_adjoint(grid: &DomExpr, clamp: &AffExpr) -> Expr {
    use BinaryOp::{Add, Mul};
    let field = |real, imag| {
        let scalar = |axis| Expr::unary(UnaryOp::IntToFloat, coord("p", axis));
        let imaginary = Expr::binary(Mul, Expr::complex(Complex::new(0.0, 1.0)), scalar(imag));
        tabulate(grid, Expr::binary(Add, scalar(real), imaginary))
    };
    let inner = |left, right| {
        Expr::new(ExprKind::Sum {
            var: "p".into(),
            dom: grid.clone(),
            body: Expr::binary(Mul, left, Expr::unary(UnaryOp::Conj, right)).into(),
        })
    };
    let lhs = inner(
        read_at_p(pullback(Expr::var("u"), clamp)),
        read_at_p(Expr::var("v")),
    );
    let rhs = inner(read_at_p(Expr::var("u")), read_at_p(Expr::var("pushed")));
    let products = Expr::new(ExprKind::Tuple(vec![lhs, rhs]));
    let pushed = bind("pushed", push_add(Expr::var("v"), clamp), products);
    bind("u", field(0, 1), bind("v", field(1, 0), pushed))
}

#[test]
fn push_add_folds_clamped_boundary_and_is_complex_adjoint() {
    let (mut p, s, z) = setup(2);
    let grid = box_dom(s, z, &[(0, 3); 2]);
    let edge = box_dom(s, z, &[(0, 0), (0, 3)]);
    let rest = box_dom(s, z, &[(1, 3), (0, 3)]);
    let clamp = AffExpr::Piecewise {
        source: grid.clone().into(),
        target: grid.clone().into(),
        arms: vec![
            (edge.clone(), neighbor(&edge, &grid, [0, 0])),
            (rest.clone(), neighbor(&rest, &grid, [-1, 0])),
        ],
    };
    function(
        &mut p,
        "fold",
        vec![],
        vec![],
        table_ty(grid.clone(), Ty::Int),
        bind("tbl", tags(&grid), push_add(Expr::var("tbl"), &clamp)),
    );
    function(
        &mut p,
        "adjoint",
        vec![],
        vec![],
        Ty::Tuple(vec![Ty::Complex; 2]),
        complex_adjoint(&grid, &clamp),
    );
    let ctx = Context::new();
    let module = lower_checked(&ctx, &p);
    let mut driver = compare_call(&ctx, &p, "fold", &[]);
    driver.push_str(&compare_call(&ctx, &p, "adjoint", &[]));
    driver.push_str(
        "let t = fold();
         for j in 0..4 {
             assert_eq!(*t.get(&[0,j]), 100 + 2*j);
             assert_eq!(*t.get(&[3,j]), 0);
         }
         let (lhs, rhs) = adjoint();
         assert!((lhs - rhs).norm() < 1e-10);",
    );
    execute_lowered(&module, &driver);
}

fn standard_space(p: &mut Program, dim: usize) -> (SpaceId, LatticeId) {
    let space = AmbientSpace::euclidean(dim);
    let s = p.add_space(format!("R^{dim}"), space.clone());
    let z = p.add_lattice(format!("Z^{dim}"), s, Lattice::standard(space));
    (s, z)
}

fn int_table(dom: &DomExpr, layout: &LayoutHint) -> Ty {
    Ty::Table {
        dom: dom.clone(),
        elem: Ty::Int.into(),
        layout: layout.clone(),
    }
}

fn swizzle8(dom: &DomExpr) -> LayoutHint {
    use PresburgerExpr::{Add, Coord, Mod};
    let bank = Mod(Add(Coord(1).into(), Coord(0).into()).into(), 8);
    LayoutHint::CustomAff(component_map(dom, dom, vec![Coord(0), bank]).into())
}

#[test]
fn morphism_layout_tile4_index_pullback_and_push_add() {
    use PresburgerExpr::{Coord, Div, Mod};
    use toric_codegen::layout::LayoutStrategy;
    let (mut p, s, z) = setup(2);
    let (s4, z4) = standard_space(&mut p, 4);
    let grid = box_dom(s, z, &[(0, 7); 2]);
    let physical = box_dom(s4, z4, &[(0, 1), (0, 1), (0, 3), (0, 3)]);
    let tile = component_map(
        &grid,
        &physical,
        vec![
            Div(Coord(0).into(), 4),
            Div(Coord(1).into(), 4),
            Mod(Coord(0).into(), 4),
            Mod(Coord(1).into(), 4),
        ],
    );
    let id = p.add_aff("tile4", vec![], grid.clone(), physical, tile);
    let layout = LayoutHint::CustomAff(
        AffExpr::Ref {
            id,
            param_args: vec![],
        }
        .into(),
    );
    let dom = DomExpr::Ref {
        id: p.add_dom_with_layout("Grid", z, vec![], vec![], grid, layout.clone()),
        param_args: vec![],
    };
    let ty = int_table(&dom, &layout);
    let transpose = component_map(&dom, &dom, vec![Coord(1), Coord(0)]);
    let fold = component_map(&dom, &dom, vec![Coord(0), Mod(Coord(1).into(), 4)]);
    let result = Expr::new(ExprKind::Tuple(vec![
        Expr::var("t"),
        tabulate(&dom, read_at_p(Expr::var("t"))),
        pullback(Expr::var("t"), &transpose),
        push_add(Expr::var("t"), &fold),
    ]));
    function(
        &mut p,
        "tiled",
        vec![],
        vec![],
        Ty::Tuple(vec![
            ty.clone(),
            table_ty(dom.clone(), Ty::Int),
            ty.clone(),
            ty,
        ]),
        bind("t", tags_with_layout(&dom, layout), result),
    );
    let ctx = Context::new();
    let module = lower_checked(&ctx, &p);
    // The materialized pullback and pushforward inherit Grid's default layout.
    let tiled = module
        .layouts
        .iter()
        .filter(|l| l.storage.strategy == LayoutStrategy::CustomAffine);
    assert_eq!(tiled.clone().count(), 3);
    for l in tiled {
        assert_eq!(l.storage.buffer_sizes(&[]).unwrap(), [64]);
        for i in 0..8 {
            for j in 0..8 {
                let block = (i / 4) * 2 + j / 4;
                let offset = 16 * block + 4 * (i % 4) + j % 4;
                assert_eq!(
                    l.storage.locate(&[], &[i, j]).unwrap(),
                    (0, offset as usize)
                );
            }
        }
    }
    execute_lowered(&module, &compare_call(&ctx, &p, "tiled", &[]));
}

fn quadrant_map(grid: &DomExpr, s: SpaceId, z: LatticeId, target: &DomExpr) -> AffExpr {
    use PresburgerExpr::{Add, Const, Coord, Scale};
    let mut arms = Vec::new();
    for row in [0, 4] {
        for col in [0, 4] {
            let quadrant = box_dom(s, z, &[(row, row + 3), (col, col + 3)]);
            let start = 16 * (2 * (row / 4) + col / 4);
            let linear = Add(Scale(4.into(), Coord(0).into()).into(), Coord(1).into());
            let offset = Const((start - 4 * row - col).into());
            let arm = component_map(&quadrant, target, vec![Add(linear.into(), offset.into())]);
            arms.push((quadrant, arm));
        }
    }
    AffExpr::Piecewise {
        source: grid.clone().into(),
        target: target.clone().into(),
        arms,
    }
}

#[test]
fn morphism_layout_swizzle_padding_and_piecewise_quadrants() {
    use PresburgerExpr::{Add, Coord, Scale};
    let (mut p, s, z) = setup(2);
    let (line, z1) = standard_space(&mut p, 1);
    let grid = box_dom(s, z, &[(0, 7); 2]);
    let buffer = box_dom(line, z1, &[(0, 71)]);
    let stride = Add(Scale(9.into(), Coord(0).into()).into(), Coord(1).into());
    let padded = component_map(&grid, &buffer, vec![stride]);
    let quadrants = quadrant_map(&grid, s, z, &box_dom(line, z1, &[(0, 63)]));
    for (name, layout) in [
        ("swizzled", swizzle8(&grid)),
        ("padded", LayoutHint::CustomAff(padded.into())),
        ("blocked", LayoutHint::CustomAff(quadrants.into())),
    ] {
        function(
            &mut p,
            name,
            vec![],
            vec![],
            int_table(&grid, &layout),
            tags_with_layout(&grid, layout),
        );
    }
    let ctx = Context::new();
    let module = lower_checked(&ctx, &p);
    assert_eq!(module.layouts.len(), module.functions.len());
    let mut driver = String::new();
    for (f, l) in module.functions.iter().zip(&module.layouts) {
        let size = if f.name == "padded" { 72 } else { 64 };
        assert_eq!(l.storage.alloc_size(&[]).unwrap(), size);
        for i in 0..8 {
            for j in 0..8 {
                let offset = match f.name.as_str() {
                    "swizzled" => i * 8 + (i + j) % 8,
                    "padded" => i * 9 + j,
                    "blocked" => (i / 4) * 32 + (j / 4) * 16 + (i % 4) * 4 + j % 4,
                    _ => unreachable!(),
                };
                assert_eq!(
                    l.storage.locate(&[], &[i, j]).unwrap(),
                    (0, offset as usize)
                );
            }
        }
        let expected = table(eval_function(&ctx, &p, &f.name, &[], &[]).unwrap());
        driver.push_str(&checks(&expected, &format!("{}()", f.name), size));
    }
    execute_lowered(&module, &driver);
}

#[test]
fn morphism_layout_restricted_image_and_empty_parameters() {
    use PresburgerExpr::{Add, Coord, Scale};
    let (mut p, s, z) = setup(2);
    let (line, z1) = standard_space(&mut p, 1);
    let source = box_dom(s, z, &[(0, 7); 2]);
    let dom = grid(s, z, 2);
    for (name, target) in [
        ("tight", DomExpr::Universe(z1)),
        ("reserved", box_dom(line, z1, &[(0, 79)])),
    ] {
        let stride = Add(Scale(10.into(), Coord(0).into()).into(), Coord(1).into());
        let map = component_map(&source, &target, vec![stride]);
        let layout = LayoutHint::CustomAff(map.into());
        p.add_function(FuncDef {
            name: name.into(),
            params: vec![ParamDecl::new("N")],
            param_constraints: vec![ParamConstraint::ge("N", 0), ParamConstraint::le("N", 8)],
            geo_obligations: vec![],
            args: vec![],
            ret_ty: int_table(&dom, &layout),
            body: tags_with_layout(&dom, layout),
            span: Span::default(),
        });
    }
    let ctx = Context::new();
    let module = lower_checked(&ctx, &p);
    assert_eq!(module.layouts.len(), module.functions.len());
    let mut driver = String::new();
    for (f, l) in module.functions.iter().zip(&module.layouts) {
        for n in [0, 1, 4, 8] {
            let size = if n == 0 {
                0
            } else if f.name == "tight" {
                (11 * (n - 1) + 1) as usize
            } else {
                80
            };
            assert_eq!(l.storage.alloc_size(&[n]).unwrap(), size);
            for i in 0..n {
                for j in 0..n {
                    assert_eq!(
                        l.storage.locate(&[n], &[i, j]).unwrap(),
                        (0, (10 * i + j) as usize)
                    );
                }
            }
            let expected = table(eval_function(&ctx, &p, &f.name, &[n], &[]).unwrap());
            driver.push_str(&checks(&expected, &format!("{}({n})", f.name), size));
        }
    }
    execute_lowered(&module, &driver);
}

#[test]
fn morphism_layout_named_targets_and_zero_dimensions() {
    use toric_codegen::layout::plan_morphism_layout;
    use toric_geom::{Dom, Morphism};
    let ctx = Context::new();
    let domain = |dim, text| {
        Dom::from_lattice_coords(
            Lattice::standard(AmbientSpace::euclidean(dim)),
            vec!["N".into()],
            ctx.read_set(text).unwrap(),
        )
        .unwrap()
    };
    let point = domain(1, "[N] -> { Input[i] : i = 2 and N > 0 }");
    let empty = domain(1, "[N] -> { Input[i] : false }");
    for (target, map, size, offset) in [
        (
            domain(2, "[N] -> { Buffer[i,j] : 0 <= i,j < 4 }"),
            "[N] -> { Input[i] -> Buffer[i,1] }",
            16,
            9,
        ),
        (
            domain(0, "[N] -> { Scalar[] }"),
            "[N] -> { Input[i] -> Scalar[] }",
            1,
            0,
        ),
    ] {
        let m = Morphism::from_map(point.clone(), target, ctx.read_map(map).unwrap()).unwrap();
        let plan = plan_morphism_layout(&point, &m).unwrap();
        assert_eq!(plan.alloc_size(&[0]).unwrap(), 0);
        assert_eq!(plan.alloc_size(&[1]).unwrap(), size);
        assert_eq!(plan.locate(&[1], &[2]).unwrap(), (0, offset));
        let inactive = plan_morphism_layout(&empty, &m).unwrap();
        assert_eq!(inactive.alloc_size(&[1]).unwrap(), 0);
    }
}

#[test]
fn morphism_wavefront_schedules_lower_once_with_custom_storage() {
    use PresburgerExpr::{Add, Coord};
    let (mut p, s, z) = setup(2);
    let (_, z1) = standard_space(&mut p, 1);
    let grid = box_dom(s, z, &[(0, 7); 2]);
    let interior = box_dom(s, z, &[(1, 7); 2]);
    let boundary = DomExpr::Subtract(grid.clone().into(), interior.clone().into());
    let time = Add(Coord(0).into(), Coord(1).into());
    let wave1d = component_map(&grid, &DomExpr::Universe(z1), vec![time.clone()]);
    let wave2d = component_map(&grid, &DomExpr::Universe(z), vec![time, Coord(0)]);
    let schedule = |aff: &AffExpr, tile| ScheduleHint::Morph {
        aff: aff.clone().into(),
        tile,
    };
    let tiled = schedule(&wave2d, Some(vec![2, 2]));
    let update = Expr::binary(
        BinaryOp::Add,
        index("dp", "p", &[-1, 0]),
        index("dp", "p", &[0, -1]),
    );
    for (name, hint, layout) in [
        ("diagonal", schedule(&wave1d, None), LayoutHint::Affine),
        ("wave", schedule(&wave2d, None), LayoutHint::Affine),
        ("tiled", tiled.clone(), LayoutHint::Affine),
        ("combined", tiled, swizzle8(&grid)),
        (
            "automatic",
            ScheduleHint::Tile(vec![2, 2]),
            LayoutHint::Affine,
        ),
        (
            "matrix",
            ScheduleHint::Affine(toric_geom::RatMat::from_int_rows(&[&[1, 1], &[1, 0]]).unwrap()),
            LayoutHint::Affine,
        ),
    ] {
        function(
            &mut p,
            name,
            vec![],
            vec![],
            int_table(&grid, &layout),
            Expr::new(ExprKind::RecTable {
                name: "dp".into(),
                elem_ty: Ty::Int.into(),
                var: "p".into(),
                dom: grid.clone().into(),
                arms: vec![
                    (boundary.clone(), Expr::int(1)),
                    (interior.clone(), update.clone()),
                ],
                layout,
                schedule_hint: Some(hint),
            }),
        );
    }
    let ctx = Context::new();
    let checked =
        toric_typeck::check_program(&ctx, &p, toric_typeck::TypeckOptions::default()).unwrap();
    let module = toric_codegen::lower_program(&ctx, &p, &checked).unwrap();
    assert_eq!(module.layouts.len(), module.functions.len());
    // A second tiling pass can preserve results. Compare the actual loop trees
    // against direct lowering of the schedules the checker verified.
    let loops: Vec<_> = module
        .loops
        .iter()
        .filter(|l| !module.layouts.iter().any(|layout| layout.visitor == l.name))
        .collect();
    assert_eq!(loops.len(), checked.rec_schedules.len());
    for (l, (_, schedule)) in loops.iter().zip(&checked.rec_schedules) {
        let expected = isl::AstBuild::new(&ctx)
            .node_from_schedule(schedule)
            .unwrap();
        assert_eq!(
            l.ast.as_ref().unwrap().to_str().unwrap(),
            expected.to_str().unwrap()
        );
    }
    let mut driver = String::new();
    for (f, l) in module.functions.iter().zip(&module.layouts) {
        if f.name == "combined" {
            assert_eq!(l.storage.locate(&[], &[3, 7]).unwrap(), (0, 26));
        }
        let expected = table(eval_function(&ctx, &p, &f.name, &[], &[]).unwrap());
        driver.push_str(&checks(&expected, &format!("{}()", f.name), 64));
    }
    execute_lowered(&module, &driver);
}

#[test]
fn empty_morphism_recurrence_has_no_band_or_allocation() {
    let (mut p, s, z) = setup(2);
    let source = box_dom(s, z, &[(0, 7); 2]);
    let dom = DomExpr::Empty(z);
    let layout = swizzle8(&source);
    function(
        &mut p,
        "empty_wave",
        vec![],
        vec![],
        int_table(&dom, &layout),
        Expr::new(ExprKind::RecTable {
            name: "dp".into(),
            elem_ty: Ty::Int.into(),
            var: "p".into(),
            dom: dom.into(),
            arms: vec![],
            layout,
            schedule_hint: Some(ScheduleHint::Morph {
                aff: AffExpr::Identity(source.into()).into(),
                tile: Some(vec![2, 2]),
            }),
        }),
    );
    let ctx = Context::new();
    let options = toric_typeck::TypeckOptions::default();
    let checked = toric_typeck::check_program(&ctx, &p, options).unwrap();
    let out = toric_codegen::inspect_program(&ctx, &p, &checked, None, options).unwrap();
    assert!(
        out.contains("schedule: ") && out.contains("tile(2, 2)"),
        "{out}"
    );
    assert!(!out.contains("coincident:"), "{out}");
    let module = toric_codegen::lower_program(&ctx, &p, &checked).unwrap();
    let expected = table(eval_function(&ctx, &p, "empty_wave", &[], &[]).unwrap());
    execute_lowered(&module, &checks(&expected, "empty_wave()", 0));
}

#[test]
fn example_08_brute_force_vs_compiled_rust_differential() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/08_affine_morphisms_adjoints_cute.toric");
    let source = std::fs::read_to_string(path).unwrap();
    let raw = toric_syntax::parse_program(&source).unwrap();
    let ctx = Context::new();
    let checked =
        toric_typeck::check_program(&ctx, &raw, toric_typeck::TypeckOptions::default()).unwrap();
    let module = toric_codegen::lower_program(&ctx, &raw, &checked).unwrap();
    let mut brute =
        Evaluator::new(&ctx, &checked.elaborated).with_closed_sum_mode(ClosedSumMode::BruteForce);

    let mut driver = String::new();
    for (fn_name, params, args, rust_call) in [
        (
            "stencil_and_multigrid_adjoint_residual",
            &[5_i64][..],
            &[][..],
            "stencil_and_multigrid_adjoint_residual(5)",
        ),
        ("partition_tent", &[6], &[], "partition_tent(6)"),
        (
            "fiber_interaction_moment",
            &[6],
            &[],
            "fiber_interaction_moment(6)",
        ),
        (
            "fejer_fiber_residual",
            &[6],
            &[Value::Float(0.17)],
            "fejer_fiber_residual(6, 0.17f64)",
        ),
        ("halo_cardinality", &[10], &[], "halo_cardinality(10)"),
        (
            "ambient_sublattice_roundtrip",
            &[6],
            &[],
            "ambient_sublattice_roundtrip(6)",
        ),
        ("build_cute_tile", &[], &[], "build_cute_tile()"),
        (
            "cute_swizzle_roundtrip_check",
            &[],
            &[],
            "cute_swizzle_roundtrip_check()",
        ),
        ("delannoy_corner", &[4], &[], "delannoy_corner(4)"),
        ("delannoy_corner", &[5], &[], "delannoy_corner(5)"),
    ] {
        let expected = brute.call(fn_name, params, args).unwrap();
        writeln!(driver, "{{ let actual = {rust_call};").unwrap();
        compare_value(&mut driver, "actual", &expected);
        writeln!(driver, "}}").unwrap();
    }
    execute_lowered(&module, &driver);
}
