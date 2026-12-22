use isl::Context;
use toric_codegen::{IntegerExpr as I, Predicate as P, inspect_program, inspect_targets};
use toric_ir::{
    AffCoordMode, AffExpr, DomExpr, ExplainTarget, LayoutHint, ParamAff, ParamConstraint,
    ParamDecl, PresburgerExpr, Program, ScheduleHint,
};
use toric_typeck::{CheckedProgram, TypeckOptions, check_program};

fn checked(ctx: &Context, source: &str) -> (Program, CheckedProgram) {
    let p = toric_syntax::parse_program(source).unwrap();
    let checked = check_program(ctx, &p, TypeckOptions::default()).unwrap();
    (p, checked)
}
fn inspect(source: &str) -> String {
    let ctx = Context::new();
    let (p, c) = checked(&ctx, source);
    inspect_program(&ctx, &p, &c, None, TypeckOptions::default()).unwrap()
}
#[test]
fn triangle() {
    let out = inspect(
        "
    poly P = { [x,y]: R^2 | x >= 0 and y >= 0 and 2*x + 2*y <= 1 };
    dom Tri[t: Int | t >= 1] = (t * P) @ Z^2;",
    );
    assert_eq!(out.matches("when ").count(), 2);
    assert!(out.contains("t % 2 == 0 => (8 + 6*t + t^2) / 8"));
    assert!(out.contains("t % 2 == 1 => (3 + 4*t + t^2) / 8"));
    assert!(out.contains("vertices: 3, facets: 3"));
}
#[test]
fn moments() {
    let ctx = Context::new();
    let (p, c) = checked(
        &ctx,
        "
    dom Line[N: Int] = { [i]: R^1 | 0 <= i < N } @ Z^1;
    fn moment[N: Int | N >= 1]() -> Int { closed_sum [i] in Line[N] => i*i }
    poly BaseTri = { [x,y]: R^2 | x >= 0 and y >= 0 and x + y <= 1 };
    dom SimpGrid[t: Int | t >= 1] = (t * BaseTri) @ Z^2;
    fn total[t: Int | t >= 1]() -> Int { closed_sum [x,y] in SimpGrid[t] => x+y }",
    );
    let out = inspect_program(&ctx, &p, &c, None, TypeckOptions::default()).unwrap();
    assert!(out.contains("(N - 3*N^2 + 2*N^3) / 6"));
    assert!(out.contains("(2*t + 3*t^2 + t^3) / 3"));
    for n in 1_i64..=6 {
        assert_eq!(
            (n - 3 * n.pow(2) + 2 * n.pow(3)) / 6,
            (0..n).map(|i| i * i).sum::<i64>()
        );
        assert_eq!(
            (2 * n + 3 * n.pow(2) + n.pow(3)) / 3,
            (0..=n).map(|i| i * (i + 1)).sum::<i64>()
        );
        for (name, value) in [
            ("moment", (0..n).map(|i| i * i).sum()),
            ("total", (0..=n).map(|i| i * (i + 1)).sum()),
        ] {
            assert_eq!(
                toric_eval::eval_function(&ctx, &p, name, &[n], &[]).unwrap(),
                toric_eval::Value::Int(value)
            );
        }
    }
}
#[test]
fn layouts() {
    let out = inspect(
        "
    dom LowerTri[N: Int] = { [i,j]: R^2 | 0 <= j <= i < N } @ Z^2;
    fn packed[N: Int | N >= 1]() -> #[layout(packed)] LowerTri[N] => Int {
        #[layout(packed)] for [i,j] in LowerTri[N] => i+j
    }
    lattice BCC = Lattice::bcc_3d();
    dom Cube[N: Int] = { [x,y,z]: R^3 | 0 <= x < N and 0 <= y < N and 0 <= z < N } @ BCC;
    fn cube[N: Int | N >= 1]() -> Cube[N] => Int { for n in Cube[N] => 1 }",
    );
    assert!(out.contains("PackedEhrhart, 1 buffer") && out.contains("100% dense"));
    assert!(
        out.lines()
            .any(|l| l.contains("index(i, j)") && l.contains("i^2") && l.contains('j'))
    );
    assert!(out.contains("CosetSplit, 2 buffers"));
}
#[test]
fn schedules_and_transforms() {
    let ctx = Context::new();
    let (p, c) = checked(
        &ctx,
        r"
    dom Grid[N: Int] = { [i,j]: R^2 | 0 <= i < N and 0 <= j < N } @ Z^2;
    dom Interior[N: Int] = { [i,j]: R^2 | 1 <= i < N and 1 <= j < N } @ Z^2;
    dom Boundary[N: Int] = Grid[N] \ Interior[N];
    fn wavefront[N: Int | N >= 3]() -> Grid[N] => f64 {
        #[tile(4,4)] rec dp: Grid[N] => f64 = match [i,j] in Grid[N] {
        | Boundary[N] => 1.0,
        | Interior[N] => dp[i-1,j] + dp[i,j-1],
        };
        dp
    }
    fn skip[N: Int | N >= 1]() -> Int { closed_sum n in Grid[N] => 1 }
    fn transform[N: Int | N >= 1](xi: R^2) -> Complex {
        closed_sum n in Grid[N] => exp(2.0 * pi * i * dot(n, xi))
    }
    poly P = { [x,y]: R^2 | x >= 0 and y >= 0 and x+y <= 1 };
    fn kernel(xi: R^2) -> Complex { fourier(P)(xi) }",
    );
    let options = TypeckOptions::default();
    let targets = ["kernel", "wavefront", "transform"].map(|n| ExplainTarget::Func(n.into()));
    let out = inspect_targets(&ctx, &p, &c, &targets, options).unwrap();
    assert!(
        out.starts_with("fn kernel")
            && out.contains("fourier kernel")
            && out.contains("base_volume: 0.5")
    );
    assert!(out.contains("schedule:") && out.contains("tile(4, 4)"));
    assert!(out.contains("oscillatory Brion") && out.contains("cones:"));
    assert!(!out.contains("fn skip") && !out.contains("dom Grid"));
    assert_eq!(
        inspect_program(&ctx, &p, &c, Some("missing"), options)
            .unwrap_err()
            .to_string(),
        "unknown item `missing`"
    );
}
#[test]
fn math() {
    let names = ["t".into()];
    let t = I::Parameter(0);
    let e = I::Add(vec![
        I::Pow(Box::new(t.clone()), 2),
        I::Mul(vec![I::Constant(-3), t.clone()]),
        I::Constant(2),
    ]);
    assert_eq!(e.display_math(&names, &[]), "t^2 - 3*t + 2");
    assert_eq!(
        P::Nonnegative(I::Add(vec![I::Constant(-2), t])).display_math(&names, &[]),
        "t >= 2"
    );
}

#[test]
fn declarations_and_filters() {
    let ctx = Context::new();
    let (p, c) = checked(
        &ctx,
        "
        space Hex = Space<2>::with_gram([[1,1/2],[1/2,1]]);
        lattice L = Lattice::from_cols([[3,0],[0,3]]);
        coset C = Z^2 / L;
        poly Segment = { [x,y]: R^2 | 0 <= x <= 2 and y == 0 };
    ",
    );
    let options = TypeckOptions::default();
    let out = inspect_program(&ctx, &p, &c, None, options).unwrap();
    assert!(out.contains("metric: [[1, 1/2], [1/2, 1]]"));
    assert!(out.contains("det: 9 (9)") && out.contains("dual basis columns: [[1/3, 0], [0, 1/3]]"));
    assert!(out.contains("HNF diagonal: [3, 3]") && out.contains("… +1 more"));
    assert!(out.contains("hausdorff_vol: 2"));
    assert!(!out.contains("space R^2"));
    let explicit = inspect_program(&ctx, &p, &c, Some("R^2"), options).unwrap();
    assert_eq!(explicit, "space R^2\n  dim: 2\n  metric: Euclidean\n");
}

#[test]
fn scoped_parameter_and_runtime_coefficient() {
    let out = inspect(
        "
        dom Line[N: Int] = { [i]: R^1 | 0 <= i < N } @ Z^1;
        fn weighted(x: Int, a: Int) -> Int {
            let #[param] n = x;
            if n >= 2 { closed_sum [i] in Line[n] => a * i } else { 0 }
        }",
    );
    assert!(out.contains("when n >= 2") && out.contains("*a"), "{out}");
}

#[test]
fn math_precedence() {
    let coords = ["i".into()];
    let i = I::Coordinate(0);
    let next = I::Add(vec![i.clone(), I::Constant(1)]);
    let product = I::Mul(vec![i.clone(), next.clone()]);
    assert_eq!(product.display_math(&[], &coords), "i*(i + 1)");
    let floor = I::FloorDiv(Box::new(next), 2);
    assert_eq!(floor.display_math(&[], &coords), "floor((i + 1) / 2)");
    let even = P::EqualZero(I::Add(vec![
        i.clone(),
        I::Mul(vec![I::Constant(-2), I::FloorDiv(Box::new(i.clone()), 2)]),
    ]));
    let guard = P::And(vec![
        P::Or(vec![even, P::EqualZero(I::Parameter(1))]),
        P::Nonnegative(i),
    ]);
    assert_eq!(
        guard.display_math(&[], &coords),
        "(i % 2 == 0 or p1 == 0) and i >= 0"
    );
}

#[test]
fn domain_default_layouts() {
    use toric_geom::{RatMat, RatVec};

    let ctx = Context::new();
    let (mut p, _) = checked(&ctx, "dom Line = { [i]: R^1 | 0 <= i < 4 } @ Z^1;");
    let lattice = p.doms[0].lattice;
    let name = p.format_lattice(lattice);
    for (hint, expected) in [
        (LayoutHint::Affine, None),
        (LayoutHint::Packed, Some("packed".to_owned())),
        (
            LayoutHint::Coset {
                sublattice: lattice,
            },
            Some(format!("coset({name})")),
        ),
        (
            LayoutHint::Custom {
                matrix: RatMat::identity(1),
                offset: RatVec::from_ints(&[2]),
            },
            Some("custom([[1]], [2])".to_owned()),
        ),
    ] {
        p.doms[0].default_layout = hint;
        let c = check_program(&ctx, &p, TypeckOptions::default()).unwrap();
        let out = inspect_program(&ctx, &p, &c, Some("Line"), TypeckOptions::default()).unwrap();
        assert_eq!(
            out.lines()
                .find_map(|line| line.trim().strip_prefix("default_layout: ")),
            expected.as_deref()
        );
    }
}

fn line_map(source: &DomExpr, target: &DomExpr, output: PresburgerExpr) -> AffExpr {
    component_map(source, target, vec![output])
}

fn component_map(source: &DomExpr, target: &DomExpr, outputs: Vec<PresburgerExpr>) -> AffExpr {
    AffExpr::QuasiAffine {
        source: source.clone().into(),
        target: target.clone().into(),
        param_names: vec![],
        outputs,
        mode: AffCoordMode::Component,
    }
}

#[test]
fn parametric_aff_declarations_and_filters() {
    use PresburgerExpr::{Const, Coord, Param, Sub};
    let ctx = Context::new();
    let mut p = toric_syntax::parse_program(
        "dom Line[N: Int] = { [i]: R^1 | 0 <= i < N } @ Z^1;
         fn count() -> Int { 1 }",
    )
    .unwrap();
    let line = DomExpr::Ref {
        id: toric_ir::DomId(0),
        param_args: vec![ParamAff::var("N")],
    };
    let mirror = Sub(
        Sub(Param("N".into()).into(), Const(1.into()).into()).into(),
        Coord(0).into(),
    );
    let id = p.add_aff_constrained(
        "mirror",
        vec![ParamDecl::new("N")],
        vec![ParamConstraint::ge("N", 2)],
        line.clone(),
        line.clone(),
        AffExpr::QuasiAffine {
            source: line.clone().into(),
            target: line.into(),
            param_names: vec!["N".into()],
            outputs: vec![mirror],
            mode: AffCoordMode::Component,
        },
    );
    let options = TypeckOptions::default();
    let c = check_program(&ctx, &p, options).unwrap();
    let all = inspect_program(&ctx, &p, &c, None, options).unwrap();
    let out = inspect_program(&ctx, &p, &c, Some("mirror"), options).unwrap();
    assert_eq!(
        out,
        inspect_targets(&ctx, &p, &c, &[ExplainTarget::Aff(id)], options).unwrap()
    );
    assert!(
        out.starts_with("aff mirror[N | N >= 2]: Line[N] -> Line[N]"),
        "{out}"
    );
    assert!(
        out.contains("injective: true, surjective: true, bijective: true"),
        "{out}"
    );
    assert!(
        out.contains("when ") && out.contains("=> [-1 + N - i]"),
        "{out}"
    );
    let (before, after) = all.split_once(&out).unwrap();
    assert!(before.contains("dom Line") && after.contains("fn count"));
}

#[test]
fn piecewise_aff_guards_and_declared_ranges() {
    use PresburgerExpr::{Add, Const, Coord};
    let ctx = Context::new();
    let mut p = toric_syntax::parse_program(
        "dom Line = { [i]: R^1 | 0 <= i < 4 } @ Z^1;
         dom Left = { [i]: R^1 | 0 <= i < 3 } @ Z^1;
         dom Last = Line \\ Left;",
    )
    .unwrap();
    let [line, left, last] = [0, 1, 2].map(|i| DomExpr::Ref {
        id: toric_ir::DomId(i),
        param_args: vec![],
    });
    let step = line_map(&left, &line, Add(Coord(0).into(), Const(1.into()).into()));
    let wrap = line_map(&last, &line, Const(0.into()));
    p.add_aff(
        "east",
        vec![],
        line.clone(),
        line.clone(),
        AffExpr::Piecewise {
            source: line.clone().into(),
            target: line.clone().into(),
            arms: vec![(left.clone(), step), (last.clone(), wrap)],
        },
    );
    p.add_aff(
        "embed",
        vec![],
        left.clone(),
        line.clone(),
        AffExpr::Identity(left.into()),
    );
    p.add_aff(
        "collapse",
        vec![],
        line.clone(),
        last.clone(),
        line_map(&line, &last, Const(3.into())),
    );
    let options = TypeckOptions::default();
    let c = check_program(&ctx, &p, options).unwrap();
    let report = |name| inspect_program(&ctx, &p, &c, Some(name), options).unwrap();
    let out = report("east");
    assert!(out.contains("lattice coordinates [i]"), "{out}");
    assert_eq!(out.matches("when ").count(), 2, "{out}");
    assert!(
        out.contains("=> [1 + i]") && out.contains("i == 3 => [0]"),
        "{out}"
    );
    assert!(report("embed").contains("injective: true, surjective: false, bijective: false"));
    assert!(report("collapse").contains("injective: false, surjective: true, bijective: false"));
}

fn fiber_program() -> Program {
    use PresburgerExpr::{Add, Coord};
    use toric_ir::{ArgDecl, BinaryOp, Expr, ExprKind as E, FuncDef, Span, Ty, format_fiber_param};
    let mut p = toric_syntax::parse_program(
        "dom Grid[N: Int] = { [i,j]: R^2 | 0 <= i < N and 0 <= j < N } @ Z^2;
         dom SumDom[N: Int] = { [y]: R^1 | 0 <= y < 2*N-1 } @ Z^1;",
    )
    .unwrap();
    let [grid, sums] = [0, 1].map(|i| DomExpr::Ref {
        id: toric_ir::DomId(i),
        param_args: vec![ParamAff::var("N")],
    });
    let params = vec![ParamDecl::new("N")];
    let constraints = vec![ParamConstraint::ge("N", 1)];
    let id = p.add_aff_constrained(
        "add",
        params.clone(),
        constraints.clone(),
        grid.clone(),
        sums.clone(),
        line_map(&grid, &sums, Add(Coord(0).into(), Coord(1).into())),
    );
    let add = AffExpr::Ref {
        id,
        param_args: vec![ParamAff::var("N")],
    };
    let fiber = |point| DomExpr::Fiber {
        aff: add.clone().into(),
        point: vec![point],
    };
    p.add_dom_constrained(
        "Diag",
        p.doms[0].lattice,
        params.clone(),
        constraints.clone(),
        fiber(ParamAff::new(vec![("N".into(), 1)], -1)),
    );
    let param = format_fiber_param("y", 0, 0);
    let slice = fiber(ParamAff::var(&param));
    let coord = |var: &str| {
        Expr::new(E::LatticeCoord {
            var: var.into(),
            axis: 0,
        })
    };
    let promoted = |body: Expr| {
        Expr::new(E::WithIndexParams {
            index: "y".into(),
            dom: sums.clone().into(),
            param_names: vec![param.clone()],
            body: body.into(),
        })
    };
    let table = |dom| Ty::Table {
        dom,
        elem: Ty::Int.into(),
        layout: LayoutHint::Affine,
    };
    let mut function = |name: &str, args, ret_ty, body| {
        p.add_function(FuncDef {
            name: name.into(),
            params: params.clone(),
            param_constraints: constraints.clone(),
            geo_obligations: vec![],
            args,
            ret_ty,
            body,
            span: Span::default(),
        });
    };
    let y = ArgDecl::new("y", Ty::Index(sums.clone()));
    function(
        "count",
        vec![y.clone()],
        Ty::Int,
        promoted(Expr::new(E::Card(slice.clone()))),
    );
    let moment = Expr::new(E::ClosedSum {
        var: "x".into(),
        dom: slice,
        body: Expr::binary(BinaryOp::Add, coord("x"), coord("y")).into(),
    });
    function("moment", vec![y], Ty::Int, promoted(moment));
    function(
        "fold",
        vec![ArgDecl::new("t", table(grid))],
        table(sums),
        Expr::new(E::PushAdd {
            table: Expr::var("t").into(),
            aff: add.into(),
            layout: LayoutHint::Affine,
        }),
    );
    p
}

#[test]
fn fiber_domain_and_vector_partition_cardinality() {
    let ctx = Context::new();
    let p = fiber_program();
    let options = TypeckOptions::default();
    let checked = check_program(&ctx, &p, options).unwrap();
    let report = |name| inspect_program(&ctx, &p, &checked, Some(name), options).unwrap();
    let diag = report("Diag");
    assert!(
        diag.contains("bounded: true") && diag.contains("card: N"),
        "{diag}"
    );
    let out = report("count");
    assert!(out.contains("- card add[N].fiber(y)"), "{out}");
    assert!(
        out.contains("=> 1 + y.0") && out.contains("=> -1 + 2*N - y.0"),
        "{out}"
    );
    assert!(!out.contains("__fib_"), "{out}");
}

#[test]
fn fiber_polynomial_and_push_add_plan() {
    let ctx = Context::new();
    let p = fiber_program();
    let options = TypeckOptions::default();
    let checked = check_program(&ctx, &p, options).unwrap();
    let report = |name| inspect_program(&ctx, &p, &checked, Some(name), options).unwrap();
    let out = report("moment");
    assert!(
        out.contains("- closed_sum add[N].fiber(y)") && out.contains("mode: polynomial"),
        "{out}"
    );
    assert!(out.contains("N*y.0") && out.contains("y.0^2"), "{out}");
    assert!(!out.contains("__fib_"), "{out}");
    let out = report("fold");
    assert!(
        out.contains("- table SumDom[N]:") && out.contains("1 buffer"),
        "{out}"
    );
    assert!(
        !out.contains("__fib_") && !out.contains("__toric_"),
        "{out}"
    );
}

#[test]
fn empty_fibers_keep_guards_and_filtered_inspection_keeps_analysis_order() {
    use PresburgerExpr::{Coord, Scale};
    use toric_ir::{Expr, ExprKind as E, FuncDef, Span, Ty};
    let ctx = Context::new();
    let mut p = fiber_program();
    let line = DomExpr::Ref {
        id: toric_ir::DomId(1),
        param_args: vec![ParamAff::constant(4)],
    };
    // 0..=6 maps to the even points of 0..=12.
    let target = DomExpr::Ref {
        id: toric_ir::DomId(1),
        param_args: vec![ParamAff::constant(7)],
    };
    let double = line_map(&line, &target, Scale(2.into(), Coord(0).into()));
    let half = DomExpr::Fiber {
        aff: double.into(),
        point: vec![ParamAff::var("k")],
    };
    let params = vec![ParamDecl::new("k")];
    let constraints = vec![ParamConstraint::ge("k", 0), ParamConstraint::le("k", 12)];
    p.add_dom_constrained(
        "Half",
        p.doms[1].lattice,
        params.clone(),
        constraints.clone(),
        half.clone(),
    );
    // Inspect this function alone, skipping the promoted closed sum in moment.
    let nested = DomExpr::Intersect(line.clone().into(), half.into());
    p.add_function(FuncDef {
        name: "after".into(),
        params,
        param_constraints: constraints,
        geo_obligations: vec![],
        args: vec![],
        ret_ty: Ty::Tuple(vec![Ty::Int; 2]),
        body: Expr::new(E::Tuple(vec![
            Expr::new(E::Card(nested)),
            Expr::new(E::ClosedSum {
                var: "i".into(),
                dom: line,
                body: Expr::int(1).into(),
            }),
        ])),
        span: Span::default(),
    });
    let options = TypeckOptions::default();
    let checked = check_program(&ctx, &p, options).unwrap();
    let report = |name| inspect_program(&ctx, &p, &checked, Some(name), options).unwrap();
    let out = report("Half");
    assert!(
        out.contains("when ")
            && out.contains("=> 1")
            && (out.contains("floor(k / 2)") || out.contains("k % 2 == 0")),
        "{out}"
    );
    let out = report("after");
    assert!(
        out.contains("- card SumDom[4] &") && out.contains("=> 7"),
        "{out}"
    );
}

#[test]
fn custom_default_layout_prints_matrix_rows() {
    use toric_geom::{RatMat, RatVec};
    let ctx = Context::new();
    let mut p =
        toric_syntax::parse_program("dom Grid = { [i,j]: R^2 | 0 <= i < 8 and 0 <= j < 8 } @ Z^2;")
            .unwrap();
    p.doms[0].default_layout = LayoutHint::Custom {
        matrix: RatMat::from_int_rows(&[&[1, 2], &[0, 1]]).unwrap(),
        offset: RatVec::zeros(2),
    };
    let options = TypeckOptions::default();
    let c = check_program(&ctx, &p, options).unwrap();
    let out = inspect_program(&ctx, &p, &c, Some("Grid"), options).unwrap();
    assert!(
        out.contains("default_layout: custom([[1, 2], [0, 1]], [0, 0])"),
        "{out}"
    );
}

#[test]
fn morphism_layouts_report_capacity_density_and_index() {
    use PresburgerExpr::{Add, Coord, Div, Mod, Scale};
    use toric_ir::{ExprKind, Ty};
    let ctx = Context::new();
    let options = TypeckOptions::default();
    let base = toric_syntax::parse_program(
        "dom Grid = { [i,j]: R^2 | 0 <= i < 8 and 0 <= j < 8 } @ Z^2;
         dom Tiles = { [a,b,c,d]: R^4 | 0 <= a < 2 and 0 <= b < 2 and 0 <= c < 4 and 0 <= d < 4 } @ Z^4;
         dom Buffer = { [k]: R^1 | 0 <= k < 72 } @ Z^1;
         fn store() -> Grid => Int { for [i,j] in Grid => i+j }",
    ).unwrap();
    let [grid, tiles, buffer] = [0, 1, 2].map(|i| DomExpr::Ref {
        id: toric_ir::DomId(i),
        param_args: vec![],
    });
    let tile = vec![
        Div(Coord(0).into(), 4),
        Div(Coord(1).into(), 4),
        Mod(Coord(0).into(), 4),
        Mod(Coord(1).into(), 4),
    ];
    let bank = Mod(Add(Coord(1).into(), Coord(0).into()).into(), 8);
    let stride = Add(Scale(9.into(), Coord(0).into()).into(), Coord(1).into());
    for (name, target, outputs, size, density, formula) in [
        ("tile4", tiles, tile, 64, "100%", "floor(i / 4)"),
        (
            "swizzle",
            grid.clone(),
            vec![Coord(0), bank],
            64,
            "100%",
            "floor((i + j) / 8)",
        ),
        ("padded", buffer, vec![stride], 72, "88.89%", "9*i + j"),
    ] {
        let mut p = base.clone();
        let map = component_map(&grid, &target, outputs);
        let id = p.add_aff(name, vec![], grid.clone(), target, map);
        let hint = LayoutHint::CustomAff(
            AffExpr::Ref {
                id,
                param_args: vec![],
            }
            .into(),
        );
        p.doms[0].default_layout = hint.clone();
        let f = &mut p.functions[0];
        let Ty::Table { layout, .. } = &mut f.ret_ty else {
            unreachable!()
        };
        *layout = hint.clone();
        let ExprKind::TableFor { layout, .. } = &mut f.body.kind else {
            unreachable!()
        };
        *layout = hint;
        let c = check_program(&ctx, &p, options).unwrap();
        let out = inspect_program(&ctx, &p, &c, None, options).unwrap();
        assert!(
            out.contains(&format!("default_layout: custom({name})")),
            "{out}"
        );
        let plan = format!(
            "table Grid: CustomAffine, 1 buffer
    layout_morphism: {name}
    card: 64
    density: {density} dense
    buffer 0 alloc: {size}"
        );
        assert!(out.contains(&plan), "{out}");
        assert!(
            out.lines()
                .any(|line| line.contains("index(i, j): ") && line.contains(formula)),
            "{out}"
        );
    }
}

fn inspect_morph_schedule(update: &str, columns: bool, tiled: bool) -> String {
    use PresburgerExpr::{Add, Coord};
    use toric_ir::ExprKind;
    let mut p = toric_syntax::parse_program(&format!(
        r"dom Grid[N: Int] = {{ [i,j]: R^2 | 0 <= i < N and 0 <= j < N }} @ Z^2;
          dom Interior[N: Int] = {{ [i,j]: R^2 | 1 <= i < N and 1 <= j < N-1 }} @ Z^2;
          dom Boundary[N: Int] = Grid[N] \ Interior[N];
          fn solve[N: Int | N >= 4]() -> Grid[N] => Int {{
              rec dp: Grid[N] => Int = match [i,j] in Grid[N] {{
              | Boundary[N] => 1,
              | Interior[N] => {update},
              }};
              dp
          }}"
    ))
    .unwrap();
    let grid = DomExpr::Ref {
        id: toric_ir::DomId(0),
        param_args: vec![ParamAff::var("N")],
    };
    let target = DomExpr::Universe(p.doms[0].lattice);
    let (name, outputs) = if columns {
        ("columns", vec![Coord(0), Coord(1)])
    } else {
        (
            "wave2d",
            vec![Add(Coord(0).into(), Coord(1).into()), Coord(0)],
        )
    };
    let map = component_map(&grid, &target, outputs);
    let id = p.add_aff(name, vec![ParamDecl::new("N")], grid, target, map);
    let ExprKind::Let { value, .. } = &mut p.functions[0].body.kind else {
        unreachable!()
    };
    let ExprKind::RecTable { schedule_hint, .. } = &mut value.kind else {
        unreachable!()
    };
    *schedule_hint = Some(ScheduleHint::Morph {
        aff: AffExpr::Ref {
            id,
            param_args: vec![ParamAff::var("N")],
        }
        .into(),
        tile: tiled.then(|| vec![2, 2]),
    });
    let ctx = Context::new();
    let options = TypeckOptions::default();
    let c = check_program(&ctx, &p, options).unwrap();
    inspect_program(&ctx, &p, &c, Some("solve"), options).unwrap()
}

#[test]
fn morphism_schedule_reports_checked_band_coincidence() {
    let wave = "dp[i-1,j] + dp[i,j-1]";
    let out = inspect_morph_schedule(wave, false, false);
    assert!(out.contains("schedule: "), "{out}");
    assert!(
        out.contains("coincident: [false, true], permutable: true"),
        "{out}"
    );
    assert!(
        out.contains("schedule_hint: schedule(wave2d[N])\n"),
        "{out}"
    );

    let out = inspect_morph_schedule(wave, false, true);
    assert!(
        out.contains("tile_coincident: [false, false], point_coincident: [false, true]"),
        "{out}"
    );
    assert!(
        out.contains("schedule_hint: schedule(wave2d[N]), tile(2, 2)"),
        "{out}"
    );

    // An additional edge within an antidiagonal carries a dependence in
    // the final point dimension, even after both tile coordinates are fixed.
    let out = inspect_morph_schedule("dp[i-1,j] + dp[i,j-1] + dp[i-1,j+1]", false, true);
    assert!(
        out.contains("tile_coincident: [false, false], point_coincident: [false, false]"),
        "{out}"
    );
    assert!(
        out.contains("schedule_hint: schedule(wave2d[N]), tile(2, 2)"),
        "{out}"
    );

    let out = inspect_morph_schedule("dp[i-1,j]", true, true);
    assert!(
        out.contains("tile_coincident: [false, true], point_coincident: [false, true]"),
        "{out}"
    );
    assert!(
        out.contains("schedule_hint: schedule(columns[N]), tile(2, 2)"),
        "{out}"
    );
}
