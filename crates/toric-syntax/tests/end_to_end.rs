use toric_eval::{Value, eval_function};
use toric_geom::{Complex, Lattice};
use toric_ir::{Program, SpaceId};
use toric_syntax::{parse_program, render_type_error};
use toric_typeck::{TypeErrorKind, TypeckOptions, check_program};

fn checked(source: &str) -> Program {
    let p = parse_program(source).unwrap_or_else(|errors| panic!("{errors:?}"));
    check_program(&isl::Context::new(), &p, TypeckOptions::default())
        .unwrap_or_else(|errors| panic!("{errors:?}"))
        .elaborated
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
    let rendered = render_type_error(&source, "packing.toric", &errors[0]);
    assert!(
        rendered.contains("packing.toric:")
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
    assert!(render_type_error(&bad, "dp.toric", &errors[0]).contains("^^"));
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
        toric_geom::PolyFourier::compile(&Lattice::hexagonal_a2().voronoi_cell(&ctx).unwrap())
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
    let rendered = toric_syntax::render_syntax_error(source, "broken.toric", &errors[0]);
    assert!(rendered.contains("broken.toric:2:"), "{rendered}");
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
        toric_geom::Rat::from(6)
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
        assert_eq!(p.functions, [] as [toric_ir::FuncDef; 0]);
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
        toric_ir::ExprKind::Unary(toric_ir::UnaryOp::Exp, _)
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
    use toric_geom::{CoverageError, OverlapWitness, Rat, RatVec, TilingFailure};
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
        let err = toric_typeck::TypeError::new(toric_ir::Span::new(0, 1), kind);
        let rendered = render_type_error("x", "test.toric", &err);
        assert!(rendered.contains("[1/2, 1/2]"), "{rendered}");
        assert!(!rendered.contains("RatVec") && !rendered.contains("Some("));
    }
}

fn assert_float(value: &Value, expected: f64) {
    let Value::Float(x) = value else {
        panic!("expected float, got {value:?}")
    };
    assert!((x - expected).abs() < 1e-11, "{x} != {expected}");
}

#[test]
fn permutohedron_intrinsic_geometry() {
    let p = checked(
        r"
        poly Perm3 = conv([1,2,3], [1,3,2], [2,1,3], [2,3,1], [3,1,2], [3,2,1]);
        fn measures[t: Int | t >= 1]() -> (Int, Float, Float, Float, Int, Float) {
            (dim(Perm3), vol(Perm3), hausdorff_vol(Perm3), hausdorff_vol(t * Perm3),
             dim(boundary(Perm3)), hausdorff_vol(boundary(Perm3)))
        }
        fn transforms() -> (Complex, Complex, Complex, Complex) {
            let hf = hausdorff_fourier(Perm3);
            let inv = inv_hausdorff_fourier(Perm3);
            (hf([0,0,0]), hausdorff_fourier(Perm3)([0.37,0.37,0.37]),
             inv([0.37,0.37,0.37]), inv_hausdorff_fourier(Perm3)([0.37,0.37,0.37]))
        }
    ",
    );
    let ctx = isl::Context::new();
    let Value::Tuple(m) = eval_function(&ctx, &p, "measures", &[3], &[]).unwrap() else {
        panic!()
    };
    let area = 3. * 3f64.sqrt();
    assert_eq!(m[0], Value::Int(2));
    assert_float(&m[1], 0.);
    assert_float(&m[2], area);
    assert_float(&m[3], 9. * area);
    assert_eq!(m[4], Value::Int(1));
    assert_float(&m[5], 6. * 2f64.sqrt());
    let Value::Tuple(v) = eval_function(&ctx, &p, "transforms", &[], &[]).unwrap() else {
        panic!()
    };
    // Every point lies in x + y + z = 6, so this frequency has constant phase.
    let phase = Complex::exp_i(-std::f64::consts::TAU * 6. * 0.37) * area;
    assert!((complex(&v[0]) - Complex::from_real(area)).norm() < 1e-11);
    assert!((complex(&v[1]) - phase).norm() < 1e-11);
    assert!((complex(&v[2]) - phase.conj()).norm() < 1e-11);
    assert!((complex(&v[3]) - phase.conj()).norm() < 1e-11);
}

#[test]
fn picks_theorem() {
    let p = checked(
        r"
        poly TriPick = conv([0,0], [4,0], [0,3]);
        fn pick() -> Bool {
            vol(TriPick) == float(card(interior(TriPick) @ Z^2))
                + 0.5 * float(card(boundary(TriPick) @ Z^2)) - 1.0
        }
    ",
    );
    assert_eq!(
        eval_function(&isl::Context::new(), &p, "pick", &[], &[]).unwrap(),
        Value::Bool(true)
    );
}

#[test]
fn polar_and_convex_hull() {
    let p = checked(
        r"
        poly Cube = { [x,y,z]: R^3 | -1 <= x <= 1 and -1 <= y <= 1 and -1 <= z <= 1 };
        poly L_centered = { [x,y]: R^2 | -1 <= x <= 2 and -1 <= y <= 1 }
                        | { [x,y]: R^2 | -1 <= x <= 1 and -1 <= y <= 2 };
        fn duals() -> (Float, Float, Float) {
            (vol(polar(Cube)), vol(polar(polar(L_centered)) \ hull(L_centered)),
             vol(convex_hull(L_centered)))
        }
    ",
    );
    let Value::Tuple(v) = eval_function(&isl::Context::new(), &p, "duals", &[], &[]).unwrap()
    else {
        panic!()
    };
    assert_float(&v[0], 4. / 3.);
    assert_float(&v[1], 0.);
    assert_float(&v[2], 8.5);
}

#[test]
fn geometry_diagnostics() {
    let p = parse_program(
        "poly P = { [x,y]: R^2 | 0 <= x <= 1 and 0 <= y <= 1 };
        fn bad() -> Float { vol(polar(P)) }",
    )
    .unwrap();
    let errors = check_program(&isl::Context::new(), &p, TypeckOptions::default()).unwrap_err();
    assert!(errors[0].to_string().contains("origin"), "{errors:?}");
    for (body, message) in [
        (
            "facet_sum (F,F) in P => dim(F)",
            "duplicate facet_sum binding name",
        ),
        (
            "facet_sum (F,n) in P => dim(F[1])",
            "facet variable cannot take parameters",
        ),
    ] {
        let source = format!("poly P = conv([0,0],[1,0],[0,1]); fn bad() -> Int {{ {body} }}");
        assert_eq!(parse_program(&source).unwrap_err()[0].message, message);
    }
}

#[test]
fn assertion_parameters_inside_poly_operators() {
    for op in ["boundary", "hull", "convex_hull", "polar"] {
        let p = parse_program(&format!(
            r"
            poly P[t: Int] = {{ [x]: R^1 | -t <= x <= t }};
            static_assert!(packs({op}(P[k]), Z^1));
        "
        ))
        .unwrap();
        assert_eq!(p.param_static_asserts[0].params[0].name, "k");
    }
}

#[test]
fn pyramid_stokes() {
    let p = checked(
        r"
        poly Pyr = conv([0,0,0],[2,0,0],[0,2,0],[2,2,0],[1,1,2]);
        fn stokes(xi: R^3, w: R^3) -> (Complex, Complex, R^3) {
            let projected = facet_sum (F, n) in Pyr => dot(w, n) * hausdorff_fourier(F)(xi);
            let vector = facet_sum (F, n) in Pyr => re(hausdorff_fourier(F)(xi)) * n;
            (-2.0 * pi * i * fourier(Pyr)(xi), projected, vector)
        }
    ",
    );
    let xi = [0.19, -0.21, 0.31];
    let w = [0.4, 0.7, -0.2];
    let args = [xi, w].map(|v| Value::VecR {
        space: SpaceId(0),
        coords: v.to_vec(),
    });
    let Value::Tuple(v) = eval_function(&isl::Context::new(), &p, "stokes", &[], &args).unwrap()
    else {
        panic!()
    };
    let factor = complex(&v[0]);
    let dot = xi.iter().zip(w).map(|(x, y)| x * y).sum::<f64>();
    assert!((complex(&v[1]) - factor * dot).norm() < 1e-11);
    let Value::VecR { coords, .. } = &v[2] else {
        panic!()
    };
    assert_eq!(coords.len(), 3);
    for (actual, x) in coords.iter().zip(xi) {
        assert!((actual - factor.re * x).abs() < 1e-11);
    }
}

#[test]
fn facet_bindings_shadow_and_restore_outer_names() {
    let p = checked(
        r"
        poly F = conv([0,0], [1,0], [0,1]);
        fn scoped(n: Int) -> (Int, Int, Int) {
            let total = facet_sum (F, n) in F =>
                dim(F) + dim(boundary(F)) + card(F @ Z^2);
            (total, dim(F), n)
        }
    ",
    );
    // Each of the three edges has dimension one and two lattice points.
    assert_eq!(
        eval_function(&isl::Context::new(), &p, "scoped", &[], &[Value::Int(7)]).unwrap(),
        Value::Tuple(vec![Value::Int(9), Value::Int(2), Value::Int(7)])
    );
}

const QUOTIENT: &str = r"
lattice L2 = 2 * Z^2;
coset C = Z^2 / L2;
type CD = C.dual();
dom Grid[N: Int | N >= 1] = { [i,j] : R^2 | 0 <= i < N and 0 <= j < N } @ Z^2;
";

fn checked_quotient(source: &str) -> Program {
    checked(&[QUOTIENT, source].concat())
}

fn taps() -> Value {
    Value::CosetTable {
        coset: toric_ir::CosetId(0),
        entries: (1..=4)
            .map(|x| Value::Complex(Complex::new(f64::from(x), 0.5)))
            .collect(),
    }
}

#[test]
fn finite_fourier_and_convolution() {
    let p = checked_quotient(
        r"
        fn forward(f: C => Complex) -> CD => Complex {
            for gamma in CD => sum g in C => f[g] * character(g, gamma)
        }
        fn inverse(f: CD => Complex) -> C => Complex {
            for g in C => (sum gamma in C.dual() => f[gamma] * inv_character(g, gamma)) / card(C)
        }
        fn convolution(f: C => Complex, f2: C => Complex) -> C => Complex {
            for g in C => sum h in C => f[h] * f2[g - h]
        }
        fn group() -> Int {
            sum g in Z^2 / L2 => sum h in C =>
                if g + h - h == g and -g + g == C::zero() and g != zero(C) {1} else {0}
        }
    ",
    );
    assert_eq!(p.cosets.len(), 2);
    let ctx = isl::Context::new();
    let apply = |name, args: &[Value]| eval_function(&ctx, &p, name, &[], args).unwrap();
    assert_eq!(apply("group", &[]), Value::Int(12));
    let spectrum = apply("forward", &[taps()]);
    let recovered = apply("inverse", std::slice::from_ref(&spectrum));
    let conv = apply("convolution", &[taps(), taps()]);
    let transformed = apply("forward", &[conv]);
    let samples = |v: Value| {
        let Value::CosetTable { entries, .. } = v else {
            panic!()
        };
        assert_eq!(entries.len(), 4);
        entries.iter().map(complex).collect::<Vec<_>>()
    };
    for (actual, want) in samples(recovered).into_iter().zip(samples(taps())) {
        assert!((actual - want).norm() < 1e-10);
    }
    for (actual, x) in samples(transformed).into_iter().zip(samples(spectrum)) {
        assert!((actual - x * x).norm() < 1e-10);
    }
}

#[test]
fn periodic_indexing_and_closed_transform() {
    let p = checked_quotient(
        r"
        fn split[N: Int | N >= 1](taps: C => Complex, xi: R^2) -> Complex {
            coset_sum g in C => taps[g] *
                (closed_sum x in (Grid[N] - g) @ L2 =>
                    exp(2.0 * pi * i * dot(x + g.offset(), xi)))
        }
        fn brute(taps: C => Complex, xi: R^2) -> Complex {
            sum n in Grid[7] => taps[C(n)] * exp(2.0 * pi * i * dot(n, xi))
        }
        fn by_axis(taps: C => Complex, xi: R^2) -> Complex {
            sum [i, j] in Grid[7] => taps[C(i, j)] * exp_i(2.0 * pi * dot([i, j], xi))
        }
        fn phases() -> Int {
            let a = for [i, j] in Grid[8] => 10*i+j;
            sum g in C => sum x in Grid[8] @ L2 => a[x + g] + a[x + g.offset()]
        }
    ",
    );
    let ctx = isl::Context::new();
    let args = [
        taps(),
        Value::VecR {
            space: SpaceId(0),
            coords: vec![0.13, 0.27],
        },
    ];
    let apply =
        |name, params: &[i64]| complex(&eval_function(&ctx, &p, name, params, &args).unwrap());
    let expected = apply("brute", &[]);
    assert!((apply("split", &[7]) - expected).norm() < 1e-9);
    assert!((apply("by_axis", &[]) - expected).norm() < 1e-9);
    assert_eq!(
        eval_function(&ctx, &p, "phases", &[], &[]).unwrap(),
        Value::Int(4928)
    );
}

#[test]
fn congruence_partition_and_layouts() {
    let p = checked_quotient(
        r"
        dom Red[N: Int | N >= 1] = { [i, j] in Z^2 | 0 <= i < N and 0 <= j < N and (i+j)%2 == 0 };
        dom Black[N: Int | N >= 1] = { [i, j] in Z^2 | 0 <= i < N and 0 <= j < N and (i+j)%2 != 0 };
        static_assert!(partition(Grid[N], [Red[N], Black[N]]));
        fn colors[N: Int | N >= 1]() -> #[layout(coset(C))] Grid[N] => Int {
            #[layout(coset(2 * Z^2))]
            match x in Grid[N] { | Red[N] => 1, | Black[N] => 0, }
        }
        fn check[N: Int | N >= 1]() -> Int {
            let a=colors[N]();
            card(Red[N]) + (closed_sum x in Red[N] => 1) + (sum x in Grid[N] => a[x])
        }
    ",
    );
    assert_eq!(
        eval_function(&isl::Context::new(), &p, "check", &[7], &[]).unwrap(),
        Value::Int(75)
    );
}

#[test]
fn quotient_and_congruence_errors() {
    for source in [
        "type D[N: Int] = Z^2 / L2;",
        "fn f() -> Int { closed_sum g in C => 1 }",
        "fn f() -> Int { sum [i,j] in C => 1 }",
        "fn f() -> Int { coset_sum g in Grid[2] => 1 }",
        "fn f() -> #[layout(packed)] C => Int { for g in C => 1 }",
        "fn f() -> C => Int { #[layout(packed)] for g in C => 1 }",
        "fn f(C: Int) -> Int { order(C) }",
        "fn f() -> Int { coset_sum g in C => sum g in C => card(Grid[2] - g) }",
        "dom D = { [x] in Z^2 | x == 0 };",
        "dom D = { [x] in Z^1 | x % 0 == 0 };",
        "dom D = { [x] in Z^1 | x / 0 == 1 };",
        "dom D = { [x] in Z^1 | x / 0.5 == 1 };",
        "dom D = { [x] in Z^1 | x * x == 1 };",
    ] {
        assert!(
            parse_program(&[QUOTIENT, source].concat()).is_err(),
            "{source}"
        );
    }
}

#[test]
fn coset_shifts_and_presburger_arithmetic() {
    let p = checked_quotient(
        r"
        poly Box = { [x, y] : R^2 | 0 <= x < 5 and 0 <= y < 5 };
        fn count() -> Int {
            coset_sum g in C => card((Box - g.rep()) @ L2)
        }
        dom D = { [x] in Z^1 | -2 <= x < 6 and (not (x / 2 != 1) or !(2*x < 8)) };
        fn size() -> Int { card(D) }
        fn distance() -> Float {
            sum g in C => dot(g - C::zero(), vec(g))
        }
    ",
    );
    let ctx = isl::Context::new();
    let apply = |name| eval_function(&ctx, &p, name, &[], &[]).unwrap();
    assert_eq!(apply("count"), Value::Int(25));
    assert_eq!(apply("size"), Value::Int(4));
    assert_eq!(apply("distance"), Value::Float(4.0));
}

#[test]
fn parametric_fourier_kernels() {
    let p = checked(
        r"
        poly P = conv([0,0],[1,0],[0,1]);
        poly Perm3 = conv([1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]);
        fn planar[t: Int | t >= 1](xi: R^2) -> (Complex, Complex) {
            let k = fourier(t * P);
            (fourier(t * P + [1,-1])(xi), k(xi))
        }
        fn intrinsic[t: Int | t >= 1](xi: R^3) -> (Complex, Complex) {
            let k = hausdorff_fourier(t * Perm3);
            (hausdorff_fourier(t * Perm3)(xi), k(xi))
        }
    ",
    );
    let ctx = isl::Context::new();
    for (name, space, dim, area) in [
        ("planar", SpaceId(0), 2, 0.5),
        ("intrinsic", SpaceId(1), 3, 3. * 3f64.sqrt()),
    ] {
        for t in [2_i32, 3] {
            let xi = Value::VecR {
                space,
                coords: vec![0.; dim],
            };
            let Value::Tuple(pair) = eval_function(&ctx, &p, name, &[i64::from(t)], &[xi]).unwrap()
            else {
                panic!()
            };
            for value in pair {
                assert!(
                    (complex(&value) - Complex::from_real(area * f64::from(t * t))).norm() < 1e-10
                );
            }
        }
    }
    // Translation by [1,-1] contributes a phase of -1 at this frequency.
    let xi = Value::VecR {
        space: SpaceId(0),
        coords: vec![0.5, 0.],
    };
    let Value::Tuple(pair) = eval_function(&ctx, &p, "planar", &[2], &[xi]).unwrap() else {
        panic!()
    };
    assert!(complex(&pair[1]).norm() > 0.1);
    assert!((complex(&pair[0]) + complex(&pair[1])).norm() < 1e-10);
}

#[test]
fn unpack_runtime_parameter() {
    let p = checked(
        r"
        poly P = conv([0],[1]);
        dom D[t: Int] = (t * P) @ Z^1;
        fn count[t: Int | t >= 2]() -> Int { card(D[t]) }
        fn dynamic(n: Int) -> Int {
            #[param] let n: Int = n + 1;
            if n >= 2 { count[n]() + card(D[n]) } else { 0 }
        }
        fn alternate(x: Int) -> Int { let #[param] n = x; n + 1 }
    ",
    );
    let ctx = isl::Context::new();
    for (name, input, expected) in [("dynamic", 0, 0), ("dynamic", 2, 8), ("alternate", 2, 3)] {
        assert_eq!(
            eval_function(&ctx, &p, name, &[], &[Value::Int(input)]).unwrap(),
            Value::Int(expected)
        );
    }
}

#[test]
fn parameter_diagnostics() {
    for (body, message) in [
        (
            "#[param] let t = 1; t",
            "cannot shadow active Stage-1 parameter `t`",
        ),
        ("#[param] let n: Float = 1; n", "must have type Int"),
        ("#[param] 1", "requires a `let` binding"),
        (
            "#[layout(affine)] #[param] let n = 1; n",
            "only valid on `let` bindings",
        ),
        (
            "let #[param] #[tile(2)] n = 1; n",
            "only valid on `let` bindings",
        ),
        ("#[layout(packed)] let n = 1; n", "cannot annotate"),
    ] {
        let errors = parse_program(&format!("fn bad[t: Int]() -> Int {{ {body} }}")).unwrap_err();
        assert!(errors[0].message.contains(message), "{errors:?}");
    }
    let p = parse_program(
        r"
        dom D[t: Int] = { [x] in Z^1 | 0 <= x <= t };
        fn bad(x: Int) -> D[1] => Int { #[param] let n = x; for i in D[n] => 1 }
    ",
    )
    .unwrap();
    let errors = check_program(&isl::Context::new(), &p, TypeckOptions::default()).unwrap_err();
    assert!(
        errors[0].to_string().contains("cannot escape"),
        "{errors:?}"
    );
}

#[test]
fn bandlimited_algebra() {
    let geometry = r"
        poly P = { [x]: R^1 | -1 <= 2*x <= 1 };
        poly W = { [x]: R^1 | -2 <= x <= 2 };
        dom D = W @ Z^1;
    ";
    let source = r"
        fn algebra() -> (Complex,Complex,Complex,Complex,Complex,Complex,Complex,Float,Complex,Complex,Complex) {
            let s: D => Complex = for n in D => inv_fourier(P)(n);
            let f = bandlimited(P,Z^1,W,s);
            let g = 2.0 * f;
            ((-f).eval([0]), g.eval([0]), (f * 0.5).eval([0]), (f / 2.0).eval([0]),
             (f + g).eval([0]), (f - g).eval([0]), f.inner(g), norm(f),
             (f.resample(0.5 * Z^1) + f.modulate([1]).resample(0.5 * Z^1)).eval([0]),
             inner(resample(modulate(f,[1/2]),0.5 * Z^1), resample(modulate(f,[1/2]),0.5 * Z^1)),
             (2.0 * f + g).eval([0]))
        }
    ";
    let p = checked(&format!("{geometry}{source}"));
    let ctx = isl::Context::new();
    let Value::Tuple(values) = eval_function(&ctx, &p, "algebra", &[], &[]).unwrap() else {
        panic!()
    };
    // The nonzero sinc samples in [-2,2] are at 0, ±1/2 and ±3/2.
    let energy = 0.5 + 40.0 / (9.0 * std::f64::consts::PI.powi(2));
    for (value, expected) in values
        .iter()
        .zip([-1., 2., 0.5, 0.5, 3., -1., 2., 1., 2., energy, 4.])
    {
        if matches!(value, Value::Float(_)) {
            assert_float(value, expected);
        } else {
            assert!(
                (complex(value) - Complex::from_real(expected)).norm() < 1e-10,
                "{values:?}"
            );
        }
    }
    let bad = parse_program(&format!(
        "{geometry}
        fn bad(f: Bandlimited<P,Z^1,W>) -> Complex {{ (f + f.modulate([1])).eval([0]) }}"
    ))
    .unwrap();
    let errors = check_program(&ctx, &bad, TypeckOptions::default()).unwrap_err();
    assert!(
        matches!(errors[0].kind, TypeErrorKind::PackingFailed { .. }),
        "{errors:?}"
    );
}

#[test]
fn lattice_invariants() {
    use std::f64::consts::PI;
    let p = checked(
        r"
        lattice A_2 = Lattice::hexagonal_a2();
        lattice BCC = Lattice::bcc_3d();
        lattice E8 = Lattice::e8();
        fn invariants() -> (Float,Float,Float,Int,Float,Float,Float,Float,Int,Float) {
            (A_2.min_norm_sq(), lambda1(A_2), packing_radius(BCC), kissing_number(BCC),
             BCC.packing_density(), min_norm_sq(BCC), BCC.lambda1(), A_2.packing_radius(),
             E8.kissing_number(), packing_density(E8))
        }
    ",
    );
    let Value::Tuple(v) = eval_function(&isl::Context::new(), &p, "invariants", &[], &[]).unwrap()
    else {
        panic!()
    };
    assert_float(&v[0], 1.);
    assert_float(&v[1], 1.);
    assert_float(&v[2], 3f64.sqrt() / 4.);
    assert_eq!(v[3], Value::Int(8));
    assert_float(&v[4], PI * 3f64.sqrt() / 8.);
    assert_float(&v[5], 0.75);
    assert_float(&v[6], 3f64.sqrt() / 2.);
    assert_float(&v[7], 0.5);
    assert_eq!(v[8], Value::Int(240));
    assert_float(&v[9], PI.powi(4) / 384.);
}

fn rendered_failure(source: &str) -> String {
    let program = parse_program(source).unwrap();
    let errors =
        check_program(&isl::Context::new(), &program, TypeckOptions::default()).unwrap_err();
    render_type_error(source, "test.toric", &errors[0])
}

#[test]
fn precondition_diagnostic() {
    let source = "fn need_two[t: Int | t >= 2]() -> Int { t }
fn caller[n: Int | n >= 1]() -> Int { need_two[n]() }";
    let rendered = rendered_failure(source);
    for part in [
        "counterexample: n = 1",
        "unproven under active context `{ n : Int | n >= 1 }`",
        "1 | fn need_two[t: Int | t >= 2]() -> Int { t }\n   |                      ------ required by precondition on `need_two` here",
        "= help: refine parameter context with `if n >= 2 { ... }`",
    ] {
        assert!(rendered.contains(part), "{rendered}");
    }
}

#[test]
fn spectral_diagnostics() {
    let rendered = rendered_failure(
        "poly P = { [x]: R^1 | -1 <= 2*x <= 1 };
poly W = { [x]: R^1 | -2 <= x <= 2 };
fn bad(u: Bandlimited<P,Z^1,W>) -> Complex { (u + u.modulate([1])).eval([0]) }",
    );
    for part in [
        "witness lattice shift",
        "witness overlap point",
        "= note: cross-band Nyquist packing failed",
        "= help: resample both fields",
    ] {
        assert!(rendered.contains(part), "{rendered}");
    }
    let rendered = rendered_failure(
        "dom Line[N: Int | N >= 1] = { [k]: R^1 | 0 <= k < N } @ Z^1;
fn bad[N: Int | N >= 1]() -> Complex {
    closed_sum [k] in Line[N] => exp(i * float(k * k))
}",
    );
    assert!(
        rendered.contains(&format!("| {}^^^^^ type error", " ".repeat(47))),
        "{rendered}"
    );
    assert!(rendered.contains("--- in this `closed_sum`"), "{rendered}");
}

#[test]
fn explain_declarations() {
    use toric_ir::{CosetId, DomId, ExplainTarget as Target, LatticeId, PolyId};
    let program = parse_program(
        "
        #[explain] space S = Space<1>::euclidean();
        #[explain] lattice L = 2 * Z^1;
        #[explain] coset C = Z^1 / L;
        #[explain] type Dual = C.dual();
        #[explain] poly P = { [x]: R^1 | 0 <= x <= 1 };
        #[explain] dom D = P @ L;
        #[explain] fn f() -> Int { 1 }
    ",
    )
    .unwrap();
    assert_eq!(
        program.explain_targets,
        [
            Target::Space(SpaceId(0)),
            Target::Lattice(LatticeId(0)),
            Target::Coset(CosetId(0)),
            Target::Coset(CosetId(1)),
            Target::Poly(PolyId(0)),
            Target::Dom(DomId(0)),
            Target::Func("f".into()),
        ]
    );
    for (source, message) in [
        (
            "#[explain] static_assert!(true);",
            "only valid on declarations",
        ),
        (
            "fn f() -> Int { #[explain] let x = 1; x }",
            "only valid on top-level",
        ),
        ("#[explain] #[explain] fn f() -> Int { 1 }", "duplicate"),
        ("#[other] fn f() -> Int { 1 }", "unsupported"),
    ] {
        let errors = parse_program(source).unwrap_err();
        assert!(errors[0].message.contains(message), "{errors:?}");
    }
}

#[test]
fn recover_declarations_and_bindings() {
    let source = "fn bad() -> Int { let x = ; let y = ; 0 } poly P = ;";
    let errors = parse_program(source).unwrap_err();
    assert_eq!(
        errors.iter().map(|e| e.span.start).collect::<Vec<_>>(),
        source
            .match_indices(';')
            .map(|(i, _)| i)
            .collect::<Vec<_>>(),
        "{errors:?}"
    );
    let errors =
        parse_program("💥 β fn f() -> Int { rec a: Int = 0; let b = ; 0 } /*").unwrap_err();
    assert_eq!(errors.len(), 5, "{errors:?}");
    assert_eq!(errors[0].span.end, 4);
    assert_eq!(errors[1].span.end, 7);
    assert!(errors[2].message.contains("unterminated"));
}

#[test]
fn recover_nested_and_annotated_errors() {
    let source = "#[explain] poly P = ;
fn bad() -> Int { let x = { let y = ; 1 }; let z = ; 0 }
fn broken() -> Int { 0 + }
poly Q = ;";
    let errors = parse_program(source).unwrap_err();
    let lines = errors
        .iter()
        .map(|e| source[..e.span.start].lines().count())
        .collect::<Vec<_>>();
    assert_eq!(lines, [1, 2, 2, 3, 4], "{errors:?}");
}

#[test]
fn rich_diagnostic_aligns_gutter_to_last_label() {
    use toric_syntax::{Diagnostic, Span, render_rich_diagnostic};
    let source = "éx\n\n\n\n\n\n\n\n\nabc";
    let diag = Diagnostic {
        message: "failure".into(),
        primary_span: Span::new(2, 3),
        primary_label: "here".into(),
        secondary: vec![
            (Span::new(0, 2), "first".into()),
            (Span::new(12, 15), "last".into()),
        ],
        notes: vec!["detail".into()],
        helps: vec!["suggestion".into()],
    };
    assert_eq!(
        render_rich_diagnostic(source, "test.toric", &diag),
        "error: failure
  --> test.toric:1:2
    |
  1 | éx
    |  ^ here
  1 | éx
    | - first
 10 | abc
    | --- last
    = note: detail
    = help: suggestion
"
    );
}

#[test]
fn comparison_chains_and_refinement() {
    use toric_ir::{BinaryOp, ExprKind};
    let p = checked(
        r"
    fn bounded[n:Int | n >= 2 and n < 5]() -> Int { n }
    fn guard[n:Int]() -> Int { if 2 <= n < 5 { bounded() } else { 0 } }
    fn side_effect_expr() -> Float { 0.5 }
    fn once() -> Bool { 0 <= side_effect_expr() <= 10 }
    fn indicator(n:Int) -> Complex { if 0 <= n <= 1 { 1 } else { 0 } }
    fn real(n:Int) -> Float { if 0 <= n <= 1 { 1 } else { 0 } }
    ",
    );
    let ctx = isl::Context::new();
    for n in 0..7 {
        assert_eq!(
            eval_function(&ctx, &p, "guard", &[n], &[]).unwrap(),
            Value::Int(if (2..5).contains(&n) { n } else { 0 })
        );
        let arg = [Value::Int(n)];
        let v = if n <= 1 { 1. } else { 0. };
        assert_eq!(
            eval_function(&ctx, &p, "indicator", &[], &arg).unwrap(),
            Value::Complex(Complex::from_real(v))
        );
        assert_eq!(
            eval_function(&ctx, &p, "real", &[], &arg).unwrap(),
            Value::Float(v)
        );
    }
    let ExprKind::Let {
        name, value, body, ..
    } = &p.function("once").unwrap().body.kind
    else {
        panic!("expected a shared comparison operand")
    };
    assert!(matches!(&value.kind,ExprKind::Call{func,..} if func=="side_effect_expr"));
    let ExprKind::Binary(BinaryOp::And, left, right) = &body.kind else {
        panic!("expected conjunction")
    };
    let (ExprKind::Binary(BinaryOp::Le, _, lhs), ExprKind::Binary(BinaryOp::Le, rhs, _)) =
        (&left.kind, &right.kind)
    else {
        panic!("expected pairwise comparisons")
    };
    for operand in [lhs, rhs] {
        assert!(matches!(&operand.kind,ExprKind::Var(var) if var==name));
    }
    assert_eq!(
        eval_function(&ctx, &p, "once", &[], &[]).unwrap(),
        Value::Bool(true)
    );
}

#[test]
fn powers_and_phases() {
    let p = checked(
        r"
    fn squares[N:Int | N >= 1]() -> Int { closed_sum [i] in [0..N] @ Z^1 => i^2 }
    fn powers(a:Int,b:Int) -> Int { -a^2 + (a+b)^5 }
    fn large(x:Float) -> Float { x^64 }
    fn phase(x:Float) -> Complex { e2pi(x) * x.inv_e2pi() }
    fn constants() -> Float { tau + 0.5 + 1.25e-3 }
    fn energy() -> Float { complex(3,4).norm_sq() }
    fn unit(x:Complex) -> Complex { x^0 }
    ",
    );
    let ctx = isl::Context::new();
    assert_eq!(
        eval_function(&ctx, &p, "squares", &[10], &[]).unwrap(),
        Value::Int(285)
    );
    assert_eq!(
        eval_function(&ctx, &p, "powers", &[], &[Value::Int(2), Value::Int(1)]).unwrap(),
        Value::Int(239)
    );
    assert_eq!(
        eval_function(&ctx, &p, "large", &[], &[Value::Float(2.)]).unwrap(),
        Value::Float(2_f64.powi(64))
    );
    assert_eq!(
        eval_function(&ctx, &p, "phase", &[], &[Value::Float(0.25)]).unwrap(),
        Value::Complex(Complex::ONE)
    );
    assert_eq!(
        eval_function(&ctx, &p, "constants", &[], &[]).unwrap(),
        Value::Float(std::f64::consts::TAU + 0.5 + 1.25e-3)
    );
    assert_eq!(
        eval_function(&ctx, &p, "energy", &[], &[]).unwrap(),
        Value::Float(25.)
    );
}

#[test]
fn interval_geometry() {
    let p = checked(
        r"
    space Hex2 = Space<2>::with_gram([[1,1/2],[1/2,1]]);
    lattice H = Lattice::standard(Hex2);
    poly HexBox = [-2..=2]^2 in Hex2;
    poly Band = [-1/4..=1/4];
    fn cube() -> Int { card([-1..=1]^3 @ Z^3) }
    fn grid[N:Int]() -> Int { card([0..N]^2 @ Z^2) }
    fn mixed[N:Int]() -> Int { card([0..N,-1..=1] @ Z^2) }
    fn rational[t:Int]() -> Int { card([-t/2..=t/2] @ Z^1) }
    fn energy() -> Float { closed_sum n in HexBox @ H => norm_sq(n) }
    fn metric(v:Hex2) -> Float { norm_sq(v) }
    fn moment(dir:Hex2) -> Float { closed_sum n in HexBox @ H => dot(n,dir)^2 }
    ",
    );
    let ctx = isl::Context::new();
    for (name, args, result) in [
        ("cube", vec![], 27),
        ("grid", vec![4], 16),
        ("mixed", vec![4], 12),
        ("rational", vec![5], 5),
    ] {
        assert_eq!(
            eval_function(&ctx, &p, name, &args, &[]).unwrap(),
            Value::Int(result)
        );
    }
    assert_eq!(
        eval_function(&ctx, &p, "energy", &[], &[]).unwrap(),
        Value::Float(100.)
    );
}

#[test]
fn layouts_and_patterns() {
    let p = checked(
        r"
    #[explain] #[layout(packed)] dom LowerTri[N:Int] = { [i,j]: Z^2 | 0 <= j <= i < N };
    fn packed[N:Int | N>=1]() -> LowerTri => Int { for [i,j] in LowerTri => i+j }
    fn packed_sum[N:Int | N>=1]() -> Int { let t=packed(); sum n in LowerTri => t[n.x,n.y] }
    fn override[N:Int]() -> #[layout(affine)] LowerTri => Int { match n in LowerTri { | LowerTri => n.x, } }
    fn nested() -> Int {
        let _ = 12;
        let (a,(b,_)) = (2,(3,4));
        a+b
    }
    fn parts() -> Float {
        let v = [3,6] / 3;
        let [x,y] = v;
        (x+y)+(v.x+v[1])
    }
    fn coords() -> Int { sum n in [0..3]^2 @ Z^2 => { let [x,_] = n; x+n.y } }
    ",
    );
    let ctx = isl::Context::new();
    assert_eq!(
        eval_function(&ctx, &p, "packed_sum", &[3], &[]).unwrap(),
        Value::Int(12)
    );
    assert_eq!(
        eval_function(&ctx, &p, "parts", &[], &[]).unwrap(),
        Value::Float(6.)
    );
    assert_eq!(
        eval_function(&ctx, &p, "nested", &[], &[]).unwrap(),
        Value::Int(5)
    );
    assert_eq!(
        eval_function(&ctx, &p, "coords", &[], &[]).unwrap(),
        Value::Int(18)
    );
}

#[test]
fn inferred_windows() {
    let p = checked(
        r"
    poly Band = [-1/2..=1/2];
    poly W = [-2..=2];
    dom D = W @ Z^1;
    dom Alias = D;
    fn inline() -> Float { norm_sq(bandlimited(Band,for n in D => 1)) }
    fn named() -> Float { let s=for n in Alias => 1; bandlimited(Band,s).norm_sq() }
    fn joined() -> Float {
        let s = match n in D { | [-2..0] @ Z^1 => 1, | [0..=2] @ Z^1 => 1.0, };
        norm_sq(bandlimited(Band,s))
    }
    ",
    );
    let ctx = isl::Context::new();
    for name in ["inline", "named", "joined"] {
        assert_eq!(
            eval_function(&ctx, &p, name, &[], &[]).unwrap(),
            Value::Float(5.)
        );
    }
}

#[test]
fn surface_errors() {
    for (source, expected) in [
        ("poly P = [0..missing];", "unknown constraint variable"),
        ("poly P = [0..1] in R^2;", "dimension mismatch"),
        ("poly P = [0..1]^0;", "positive dimension"),
        ("fn bad(x:Int) -> Int { x^65 }", "power exponent"),
        ("fn bad(x:Int) -> Int { x^-1 }", "power exponent"),
        ("fn bad(x:Int) -> Int { x^x }", "power exponent"),
        ("fn bad(x:Int) -> Int { x^(1/2) }", "power exponent"),
        (
            "#[layout(affine)] fn f() -> Int { 0 }",
            "only valid on `dom`",
        ),
        (
            "fn f() -> Float { let [x,y] = [1]; x }",
            "pattern dimension",
        ),
        (
            "fn f() -> Float { norm_sq(bandlimited([0..1], 1)) }",
            "cannot infer continuous reconstruction window",
        ),
    ] {
        let errors = parse_program(source).unwrap_err();
        assert!(
            errors.iter().any(|err| err.message.contains(expected)),
            "{source} {errors:?}"
        );
    }
}

#[test]
fn phase_span() {
    let source = "fn bad() -> Complex { closed_sum [k] in [0..4] @ Z^1 => e2pi(float(k * k)) }";
    let rendered = rendered_failure(source);
    let offset = source.find("k * k").unwrap();
    assert!(
        rendered.contains(&format!("| {}^^^^^ type error", " ".repeat(offset))),
        "{rendered}"
    );
}

#[test]
fn generated_names_and_parameter_substitution() {
    let p = checked(
        r"
    fn hygiene(__let_0:Int) -> Int { let (a,b): (Int,Int) = (1,2); __let_0+a+b }
    coset C = Z^2 / (2 * Z^2);
    fn coset_parts() -> Float { let [a,b] = C::zero(); a+b }
    fn shadow(tau:Float) -> Float { tau }
    #[layout(packed)] #[explain] dom Line[N:Int] = [0..N] @ Z^1;
    fn fill[N:Int | N>=1]() -> Line => Int { for [i] in Line => i }
    fn last[M:Int | M>=1]() -> Int { let t=fill[M+1](); t[M] }
    ",
    );
    let ctx = isl::Context::new();
    assert_eq!(
        eval_function(&ctx, &p, "hygiene", &[], &[Value::Int(7)]).unwrap(),
        Value::Int(10)
    );
    assert_eq!(
        eval_function(&ctx, &p, "shadow", &[], &[Value::Float(1.)]).unwrap(),
        Value::Float(1.)
    );
    assert_eq!(
        eval_function(&ctx, &p, "last", &[4], &[]).unwrap(),
        Value::Int(4)
    );
}
