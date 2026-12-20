use poly_eval::{Value, eval_function};
use poly_geom::{Complex, Lattice};
use poly_ir::{Program, SpaceId};
use poly_syntax::{parse_program, render_type_error};
use poly_typeck::{TypeErrorKind, TypeckOptions, check_program};

fn checked(source: &str) -> Program {
    let p = parse_program(source).unwrap_or_else(|errors| panic!("{errors:?}"));
    check_program(&isl::Context::new(), &p, TypeckOptions::default())
        .unwrap_or_else(|errors| panic!("{errors:?}"));
    p
}

fn complex(value: &Value) -> Complex {
    let Value::Complex(value) = value else {
        panic!("expected complex")
    };
    *value
}

#[test]
fn triangle() {
    let p = checked(
        r"
        poly P = { [x,y] : R^2 | x >= 0 and y >= 0 and 2*x + 2*y <= 1 };
        dom Tri[t: Int] = (t * P) @ Z^2;
        fn count[t: Int | t >= 1]() -> Int { card(Tri[t]) }
        fn transform[t: Int | t >= 1](xi: R^2) -> Complex {
            closed_sum n in Tri[t] => exp(2.0 * pi * i * dot(n, xi))
        }
    ",
    );
    let ctx = isl::Context::new();
    for t in (1..=10).chain([1_000_000]) {
        let n = t / 2;
        let count = (n + 1) * (n + 2) / 2;
        assert_eq!(
            eval_function(&ctx, &p, "count", &[t], &[]).unwrap(),
            Value::Int(count)
        );
        let value = complex(
            &eval_function(
                &ctx,
                &p,
                "transform",
                &[t],
                &[Value::VecR {
                    space: SpaceId(0),
                    coords: vec![0., 0.],
                }],
            )
            .unwrap(),
        );
        assert_eq!(value, Complex::from_real(count as f64));
        if t <= 10 {
            let frequency = [0.13, 0.27];
            let mut expected = Complex::from_real(0.);
            for x in 0..=n {
                for y in 0..=n - x {
                    expected = expected
                        + Complex::exp_i(
                            std::f64::consts::TAU
                                * (x as f64 * frequency[0] + y as f64 * frequency[1]),
                        );
                }
            }
            let actual = complex(
                &eval_function(
                    &ctx,
                    &p,
                    "transform",
                    &[t],
                    &[Value::VecR {
                        space: SpaceId(0),
                        coords: frequency.to_vec(),
                    }],
                )
                .unwrap(),
            );
            assert!((actual - expected).norm() < 1e-10);
        }
    }
}

#[test]
fn fourier() {
    let p = checked(
        r"
        poly Delta = conv([0,0], [2,0], [0,3]);
        fn transform(xi: R^2) -> Complex { let k = fourier(Delta); k(xi) }
    ",
    );
    let ctx = isl::Context::new();
    for coords in [vec![0., 0.], vec![3., 2.]] {
        let dc = coords[0] == 0.;
        let v = complex(
            &eval_function(
                &ctx,
                &p,
                "transform",
                &[],
                &[Value::VecR {
                    space: SpaceId(0),
                    coords,
                }],
            )
            .unwrap(),
        );
        assert!(v.is_finite());
        if dc {
            assert!((v.re - 3.).abs() < 1e-12);
        } else {
            assert!(
                (v - Complex::new(0., 1. / std::f64::consts::TAU)).norm() < 1e-12,
                "{v:?}"
            );
        }
    }
}
const OCT: &str = r"
poly TruncOct = { [x,y,z] : R^3 |
 -2 <= x <= 2 and -2 <= y <= 2 and -2 <= z <= 2 and
 -3 <= x+y+z <= 3 and -3 <= x+y-z <= 3 and
 -3 <= x-y+z <= 3 and -3 <= -x+y+z <= 3 };
lattice L_rec = Lattice::from_cols([[2,2,-2],[2,-2,2],[-2,2,2]]);
";

#[test]
fn packing() {
    checked(&format!(
        "{OCT}static_assert!(packs(TruncOct, L_rec)); static_assert!(tiles(TruncOct, L_rec, level = 1));"
    ));
    let source = format!("{OCT}static_assert!(packs(2 * TruncOct, L_rec));");
    let p = parse_program(&source).unwrap();
    let errors = check_program(&isl::Context::new(), &p, TypeckOptions::default()).unwrap_err();
    assert!(matches!(
        errors[0].kind,
        TypeErrorKind::PackingFailed { .. }
    ));
    let rendered = render_type_error(&source, "packing.poly", &errors[0]);
    assert!(
        rendered.contains("packing.poly:")
            && rendered.contains("^^")
            && rendered.contains("packing failed")
            && rendered.contains("witness overlap point"),
        "{rendered}"
    );
}

#[test]
fn congruence() {
    let p = checked("lattice D3 = { [x,y,z] in Z^3 | (x+y+z) % 2 == 0 };");
    assert_eq!(p.lattices.last().unwrap().lattice, Lattice::fcc_3d());
}

const DP: &str = r"
dom Grid[N: Int] = { [i,j]: R^2 | 0 <= i < N and 0 <= j < N } @ Z^2;
dom Interior[N: Int] = { [i,j]: R^2 | 1 <= i < N and 1 <= j < N } @ Z^2;
dom Boundary[N: Int] = Grid[N] \ Interior[N];
static_assert!(subset(Interior[N], Grid[N]));
static_assert!(partition(Grid, [Interior, Boundary]));
fn init[N: Int | N >= 3]() -> Boundary[N] => f64 { for [i,j] in Boundary[N] => 1.0 }
fn wavefront[N: Int | N >= 3](init: Boundary[N] => f64) -> (Grid[N] => f64) {
 #[tile(4,4)] rec dp: Grid[N] => f64 = match [i,j] in Grid[N] {
 | Boundary[N] => init[i,j],
 | Interior[N] => 0.5 * (dp[i-1,j] + dp[i,j-1]),
 };
 dp
}
";
#[test]
fn wavefront() {
    let p = checked(DP);
    let ctx = isl::Context::new();
    let init = eval_function(&ctx, &p, "init", &[4], &[]).unwrap();
    let Value::Table(table) = eval_function(&ctx, &p, "wavefront", &[4], &[init]).unwrap() else {
        panic!("expected table")
    };
    assert_eq!(table.get(&[3, 3]), Some(&Value::Float(1.)));
    let bad = DP.replace("i-1", "i-2");
    let p = parse_program(&bad).unwrap();
    let errors = check_program(&ctx, &p, TypeckOptions::default()).unwrap_err();
    assert!(
        matches!(errors[0].kind, TypeErrorKind::IndexOutOfBounds { .. }),
        "{errors:?}"
    );
    assert!(render_type_error(&bad, "dp.poly", &errors[0]).contains("^^"));
}

#[test]
fn hexagonal() {
    let p = checked(
        r"
space Hex2 = Space<2>::with_gram([[1,1/2],[1/2,1]]);
lattice A2 = Lattice::standard(Hex2);
lattice L_sample = A2.dual();
lattice Fine = L_sample.scale(1/2);
poly Hex = voronoi(A2);
poly W = { [x,y]: Hex2 | -2 <= x <= 2 and -2 <= y <= 2 };
dom Samples = W @ L_sample;
fn make() -> Bandlimited<Hex,L_sample,W> {
 let s: Samples => Complex = for n in Samples => inv_fourier(Hex)(n);
 bandlimited(Hex,L_sample,W,s)
}
fn at(f: Bandlimited<Hex,L_sample,W>, x: VecR(Hex2)) -> Complex { f.eval(x) }
fn product(f: Bandlimited<Hex,L_sample,W>) -> Bandlimited<Hex+Hex,Fine,W> { f.mul_onto(f,Fine) }
fn at_product(f: Bandlimited<Hex+Hex,Fine,W>, x: VecR(Hex2)) -> Complex { eval(f,x) }
",
    );
    let ctx = isl::Context::new();
    let f = eval_function(&ctx, &p, "make", &[], &[]).unwrap();
    let v = complex(
        &eval_function(
            &ctx,
            &p,
            "at",
            &[],
            &[
                f.clone(),
                Value::VecR {
                    space: SpaceId(0),
                    coords: vec![0., 0.],
                },
            ],
        )
        .unwrap(),
    );
    let kernel =
        poly_geom::PolyFourier::compile(&Lattice::hexagonal_a2().voronoi_cell(&ctx).unwrap())
            .unwrap();
    let expected = kernel.eval_inverse(&[0., 0.]).unwrap();
    assert!((v - expected).norm() < 1e-10);
    let product = eval_function(&ctx, &p, "product", &[], &[f]).unwrap();
    let actual = complex(
        &eval_function(
            &ctx,
            &p,
            "at_product",
            &[],
            &[
                product,
                Value::VecR {
                    space: SpaceId(0),
                    coords: vec![0., 0.],
                },
            ],
        )
        .unwrap(),
    );
    assert!((actual - expected * expected).norm() < 1e-10);
}

#[test]
fn packed_layout_and_affine_index() {
    let p = checked(
        r"
        // Lower triangular storage
        dom LowerTri[N: Int] = { [i,j]: R^2 | 0 <= j <= i < N } @ Z^2;
        fn make[N: Int | N >= 1]() -> #[layout(packed)] LowerTri[N] => Int {
            #[layout(packed)] for [i,j] in LowerTri[N] => i+j
        }
        fn copy[N: Int | N >= 1](a: LowerTri[N] => Int) -> LowerTri[N] => Int {
            for n in LowerTri[N] => a[n + [0,0]]
        }
        fn coords[N: Int | N >= 1](a: LowerTri[N] => Int) -> LowerTri[N] => Int {
            for n in LowerTri[N] => a[n.0,n[1]]
        }
    ",
    );
    let ctx = isl::Context::new();
    let a = eval_function(&ctx, &p, "make", &[5], &[]).unwrap();
    let Value::Table(table) = &a else {
        panic!("table")
    };
    assert_eq!(table.len(), 15);
    assert_eq!(table.get(&[4, 3]), Some(&Value::Int(7)));
    for func in ["copy", "coords"] {
        assert_eq!(
            eval_function(&ctx, &p, func, &[5], std::slice::from_ref(&a)).unwrap(),
            a
        );
    }
}

#[test]
fn syntax_diagnostics() {
    let source = "// first line
poly P = { [x] : R^1 | x >= };";
    let errors = parse_program(source).unwrap_err();
    let rendered = poly_syntax::render_syntax_error(source, "broken.poly", &errors[0]);
    assert!(rendered.contains("broken.poly:2:"), "{rendered}");
    assert!(rendered.contains('^'));
    let errors = parse_program("/* incomplete").unwrap_err();
    assert_eq!(errors[0].span.start, 0);
    assert!(errors[0].message.contains("unterminated"));
}

#[test]
fn scalar_forms_and_local_bindings() {
    let p = checked(
        r"
        /* exact one-dimensional interval */
        dom Line = { [x]: R^1 | 0 <= x <= 3 } @ Z^1;
        fn values() -> Line => Int { for [j] in Line => j }
        fn scalar(a: Line => Int) -> Float {
            let total: Int = sum n in Line => a[n.0];
            let pair = (float(total), 2.0);
            if not false { pair.0 + pair.1 } else { 0.0 }
        }
        fn phasor(x: Float) -> Complex { exp(i * x) }
        fn shadow(i: Float) -> Float { exp(i) }
        fn nested() -> Float { 2.0 * (sum [j] in Line => float(j)) }
    ",
    );
    let ctx = isl::Context::new();
    let values = eval_function(&ctx, &p, "values", &[], &[]).unwrap();
    assert_eq!(
        eval_function(&ctx, &p, "scalar", &[], &[values]).unwrap(),
        Value::Float(8.0)
    );
    assert_eq!(
        eval_function(&ctx, &p, "nested", &[], &[]).unwrap(),
        Value::Float(12.0)
    );
    assert_eq!(
        eval_function(&ctx, &p, "shadow", &[], &[Value::Float(0.0)]).unwrap(),
        Value::Float(1.0)
    );
    let phase = complex(&eval_function(&ctx, &p, "phasor", &[], &[Value::Float(0.3)]).unwrap());
    assert!((phase - Complex::exp_i(0.3)).norm() < 1e-12);
}

#[test]
fn component_and_ambient_indices() {
    checked(
        r"
        lattice L2 = Lattice::from_cols([[1,1],[1,4]]);
        dom D = { [x,y]: R^2 | -4 <= x <= 4 and -4 <= y <= 4 } @ L2;
        dom Next = D + [1,1];
        fn copy(tbl: D => Int) -> D => Int { for [i,j] in D => tbl[i,j] }
        fn fields(tbl: D => Int) -> D => Int { for n in D => tbl[n.0,n[1]] }
        fn prev(tbl: D => Int) -> Next => Int { for [i,j] in Next => tbl[i-1,j] }
        fn ambient(tbl: D => Int) -> Next => Int { for p in Next => tbl[p - [1,1]] }
        fn constant(tbl: D => Int) -> Int { tbl[[1,4]] }
        fn param[t: Int | t == 1](tbl: D => Int) -> Int { tbl[t,0] }

        lattice Fine = (Z^1).scale(1/2);
        dom Line = { [x]: R^1 | -3 <= x <= -1 } @ Fine;
        dom Shift = Line + [1/2];
        fn fine(tbl: Line => Int) -> Line => Int { for [i] in Line => tbl[i] }
        fn back(tbl: Line => Int) -> Shift => Int { for [i] in Shift => tbl[i-1] }
        fn field(tbl: Line => Int) -> Line => Int { for p in Line => tbl[p.0] }
        fn point(tbl: Line => Int) -> Line => Int { for p in Line => tbl[p] }
        fn left(tbl: Line => Int) -> Int { tbl[-3] }
    ",
    );
}

#[test]
fn congruence_uses_base_lattice() {
    let p = checked("lattice TwoZ = (Z^1).scale(2); lattice Sub = { [x] in TwoZ | x % 3 == 0 };");
    assert_eq!(
        p.lattices.last().unwrap().lattice.basis().det().unwrap(),
        poly_geom::Rat::from(6)
    );
}

#[test]
fn declaration_and_assertion_constraints() {
    for binder in ["!", "[t: Int | t >= 1]!", "![t: Int | t >= 1]"] {
        let p = checked(&format!(
            r"
            poly P = {{ [x,y]: R^2 | x >= 0 and y >= 0 and x+y <= 1 }};
            poly Scaled[t: Int | t >= 1] = t * P;
            dom Tri[t: Int | t >= 1] = (t * P) @ Z^2;
            dom OpenTri[t: Int | t >= 1] = interior(t * P) @ Z^2;
            static_assert{binder}(subset(OpenTri[t], Tri[t]));
        "
        ));
        assert_eq!(p.functions, [] as [poly_ir::FuncDef; 0]);
        assert_eq!(p.total_static_asserts(), 1);
        assert_eq!(
            p.param_static_asserts[0].param_constraints.len(),
            usize::from(binder != "!")
        );
        assert_eq!(p.polys[1].param_constraints.len(), 1);
        assert_eq!(p.doms[0].param_constraints.len(), 1);
    }
    for src in [
        "space S[t: Int] = Space<1>::euclidean();",
        "lattice L[t: Int] = Z^1;",
    ] {
        assert!(
            parse_program(src).unwrap_err()[0]
                .message
                .contains("cannot take parameters")
        );
    }
}

#[test]
fn nested_expressions_and_numeric_types() {
    let p = checked(
        r"
        dom D = { [x]: R^1 | 0 <= x <= 2 } @ Z^1;
        fn add() -> Complex { 1.0 + 2.0i }
        fn pair() -> Complex { complex(1.0, 2.0) }
        fn real() -> Complex { complex(1) }
        fn exponential() -> Complex { exp(1.0 + 2.0i) }
        fn negate(v: R^2) -> R^2 { -v }
        fn scalar() -> Float { let x = { let y = 1; y }; x + 2.0 }
        fn table() -> Int { let t = { let a = for i in D => 7; a }; t[0] }
        fn branch() -> Int { 1 + (if true { 2 } else { 3 }) }
        fn total() -> Float { 0.5 * (sum n in D => { let v = 2.0; v }) }
        fn arm() -> Int { 1 + (match n in D { | D => { let x = 3; x }, })[0] }
        fn block() -> Int { { let x: Int = 2; x } + 3 }
        fn vector() -> R^2 { { [1,2] } }
    ",
    );
    let ctx = isl::Context::new();
    assert!(matches!(
        p.function("exponential").unwrap().body.kind,
        poly_ir::ExprKind::Unary(poly_ir::UnaryOp::Exp, _)
    ));
    let run = |name| eval_function(&ctx, &p, name, &[], &[]).unwrap();
    assert_eq!(run("pair"), Value::Complex(Complex::new(1., 2.)));
    assert_eq!(run("scalar"), Value::Float(3.));
    assert_eq!(run("table"), Value::Int(7));
    assert_eq!(run("branch"), Value::Int(3));
    assert_eq!(run("total"), Value::Float(3.));
    assert_eq!(run("arm"), Value::Int(4));
    assert_eq!(run("block"), Value::Int(5));
}

#[test]
fn translations_and_window_operators() {
    checked(
        r"
        lattice Fine = (Z^2).scale(1/2);
        poly Hex = voronoi(Z^2);
        poly W1 = { [x,y]: R^2 | -2 <= x <= 2 and -2 <= y <= 2 };
        poly W2 = W1 - [1,2];
        dom D = W1 @ Fine;
        dom E = D - [1,2];
        static_assert!(subset(E, W2 @ Fine));
        fn product(a: Bandlimited<Hex,Z^2,W1>, b: Bandlimited<Hex,Z^2,W2>)
            -> Bandlimited<Hex + Hex, Fine, W1 & W2> { a.mul_onto(b,Fine) }
        fn pass(a: Bandlimited<Hex | Hex,Fine,W1 \ W2>) -> Bandlimited<Hex | Hex,Fine,W1 \ W2> { a }
    ",
    );
}

#[test]
fn rational_witnesses() {
    use poly_geom::{CoverageError, OverlapWitness, Rat, RatVec, TilingFailure};
    let point = RatVec::new(vec![Rat::new(1, 2); 2]);
    for kind in [
        TypeErrorKind::TilingFailed {
            failure: TilingFailure::WrongMultiplicity {
                point: point.clone(),
                expected: 1,
                actual: 2,
            },
        },
        TypeErrorKind::TilingFailed {
            failure: TilingFailure::Overlap(OverlapWitness {
                shift: point.clone(),
                overlap_point: point.clone(),
            }),
        },
        TypeErrorKind::PartitionInvalid {
            coverage: Some(CoverageError::Uncovered {
                point: point.clone(),
            }),
            message: "invalid partition".into(),
        },
        TypeErrorKind::PartitionInvalid {
            coverage: Some(CoverageError::Overlap {
                first_piece: 0,
                second_piece: 1,
                point,
            }),
            message: "invalid partition".into(),
        },
    ] {
        let err = poly_typeck::TypeError {
            span: poly_ir::Span::new(0, 1),
            kind,
        };
        let rendered = render_type_error("x", "test.poly", &err);
        assert!(rendered.contains("[1/2, 1/2]"), "{rendered}");
        assert!(!rendered.contains("RatVec") && !rendered.contains("Some("));
    }
}
