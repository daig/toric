use poly_eval::{Value, eval_all_tests_with_max_ops, eval_function};
use poly_ir::{AffCoordMode, AffExpr, AffId, ExplainTarget, ExprKind, Program, Ty};
use poly_syntax::{format_source, parse_program, render_type_error};
use poly_typeck::{TypeckOptions, check_program};

fn checked(source: &str) -> Program {
    let program = parse_program(source).unwrap();
    let formatted = format_source(source).unwrap();
    assert_eq!(format_source(&formatted).unwrap(), formatted);
    check_program(&isl::Context::new(), &program, TypeckOptions::default())
        .unwrap_or_else(|errors| {
            for e in errors {
                eprintln!("{}", render_type_error(source, "test.poly", &e));
            }
            panic!("type checking failed")
        })
        .elaborated
}

fn run(program: &Program, name: &str, params: &[i64]) -> Value {
    eval_function(&isl::Context::new(), program, name, params, &[]).unwrap()
}

const WRAP: &str = r"
dom Grid[N: Int] = [0..N]^2 @ Z^2;
dom Prefix[N: Int] = [0..N-1, 0..N] @ Z^2;
dom Last[N: Int] = Grid \ Prefix;
#[explain]
aff wrap_east[N: Int | N >= 2]: Grid[N] -> Grid = match [i,j] in Grid {
    | Last => [0,j],
    | Prefix => [i+1,j],
};
aff west[N: Int | N >= 2] = wrap_east.inv();
aff swap[N: Int]: Grid -> Grid = [i,j] -> [j,i];
aff north[N: Int | N >= 2] = swap.then(wrap_east).then(swap);
";

#[test]
fn parametric_combinators_and_assertion_receivers() {
    let source = format!(
        r"{WRAP}
aff first[N:Int | N>=2] = wrap_east.restrict(Last).onto_image();
aff widened[N:Int | N>=2] = first.with_target(Grid);
aff ident[N:Int] = Aff::id(Grid[N]);
aff diagonal[N:Int | N>=2] = north.compose(west);
aff same[N:Int | N>=2] = compose(north, inv(wrap_east));
aff free[N:Int | N>=2] = with_target(onto_image(restrict(wrap_east,Last)),Grid);
static_assert!(bijective(wrap_east[N].inv()));
static_assert!(bijective(wrap_east[M].inv()));
static_assert!(injective(west));
static_assert!(surjective(wrap_east));
static_assert!(bijective(first));
static_assert!(injective(widened));
static_assert!(bijective(then(diagonal, same.inv())));
static_assert!(subset(free.image(),first.image(Last)));
fn probe[N:Int | N>=2]() -> Int {{
    let t = for [i,j] in Grid => 10*i+j;
    t[swap.compose(west)(0,1)] + t[ident(1,0)] + t[free(N-1,0)]
}}"
    );
    let p = checked(&source);
    assert_eq!(p.explain_targets, [ExplainTarget::Aff(AffId(0))]);
    for (assertion, name) in p.param_static_asserts.iter().zip(["N", "M", "N", "N"]) {
        assert_eq!(assertion.params.len(), 1);
        assert_eq!(assertion.params[0].name, name);
    }
    assert_eq!(run(&p, "probe", &[4]), Value::Int(13 + 10));
}

#[test]
fn runtime_index_arguments_and_mapped_access() {
    let source = format!(
        r"{WRAP}
fn step[N:Int | N>=2](p:Index<Grid[N]>) -> Index<Grid> {{ west(p) }}
fn nested[N:Int | N>=2](p:Index<Grid>) -> Index<Grid> {{ north(west(p)) }}
fn mapped[N:Int | N>=2](t: Grid => Int, p:Index<Grid>) -> Int {{ t[north(west(p))] }}
fn by_call[N:Int | N>=2](p:Index<Grid>) -> Index<Grid> {{ north(step(p)) }}
fn lookup[N:Int | N>=2](t: Grid => Int, p:Index<Grid>) -> Int {{ t[north(step(p))] }}
fn probe[N:Int | N>=2]() -> (Int, Int, Int, Int, Int, Int, Int) {{
    let t = for [i,j] in Grid => 10*i+j;
    let p: Index<Grid[N]> = Aff::id(Grid)(0,N-1);
    let q = nested(p);
    let r = by_call(p);
    let s = (west.then(north))(p);
    (t[q], t[r], mapped(t,p), lookup(t,p), t[s], t[swap(west[N](p))], t[west(north(step(p)))])
}}"
    );
    let raw = parse_program(&source).unwrap();
    let body = |name| &raw.function(name).unwrap().body.kind;
    assert!(matches!(raw.function("step").unwrap().ret_ty, Ty::Index(_)));
    assert!(
        matches!(body("nested"), ExprKind::AffApply { aff, .. } if matches!(**aff, AffExpr::Then(..)))
    );
    assert!(
        matches!(body("mapped"), ExprKind::AffIndex { aff, .. } if matches!(**aff, AffExpr::Then(..)))
    );
    assert!(
        matches!(body("by_call"), ExprKind::Let { body, .. } if matches!(body.kind, ExprKind::AffApply { .. }))
    );
    assert!(
        matches!(body("lookup"), ExprKind::Let { body, .. } if matches!(body.kind, ExprKind::AffIndex { .. }))
    );
    let p = checked(&source);
    let expected = [30, 30, 30, 30, 30, 33, 20]
        .into_iter()
        .map(Value::Int)
        .collect();
    assert_eq!(run(&p, "probe", &[4]), Value::Tuple(expected));
}

#[test]
fn local_morphisms_shadow_and_inherit_parameters() {
    let source = r#"
dom Grid[N:Int] = [0..N]^2 @ Z^2;
aff flip[N:Int]: Grid -> Grid = [i,j] -> [N-1-i,j];
fn probe[N:Int | N>=2]() -> Int {
    aff flip: Grid -> Grid = [i,j] -> [i,N-1-j];
    let t = for [i,j] in Grid => 10*i+j;
    let inner = {
        aff flip = Aff::id(Grid);
        t[flip(1,0)]
    };
    aff alias = flip;
    inner + t[alias(1,0)] + N
}
fn outer[N:Int | N>=2]() -> Int {
    let q = flip(1,0);
    q.x
}
fn dynamic(n:Int) -> Int {
    #[param] let N = n;
    aff mirror: Grid -> Grid = ambient [x,y] -> [N-1-x,y];
    aff local = mirror.then(flip);
    sum p in Grid => { let q = local(p); q.x }
}
test "local" {
    aff id = Aff::id(Grid[2]);
    aff first: Grid[1] -> Grid[2] = id.restrict(Grid[1]);
    aff piece: Grid[2] -> Grid[2] = match [i,j] in Grid[2] {
        | Grid[1] => first,
        | Grid[2] \ Grid[1] => [j,i],
    };
    let p = id(1,0);
    assert_eq!(p.x,1);
    assert_eq!(piece(p).y,1);
    assert_eq!(card(piece.image()),4);
}
"#;
    let p = checked(source);
    assert_eq!(p.affs.len(), 1);
    assert_eq!(p.function("probe").unwrap().params.len(), 1);
    assert_eq!(run(&p, "probe", &[4]), Value::Int(27));
    assert_eq!(run(&p, "outer", &[4]), Value::Int(2));
    let ctx = isl::Context::new();
    assert_eq!(
        eval_function(&ctx, &p, "dynamic", &[], &[Value::Int(3)]).unwrap(),
        Value::Int(9)
    );
    let results = eval_all_tests_with_max_ops(&ctx, &p, 1_000_000);
    assert!(results[0].1.is_ok(), "{results:?}");
}

#[test]
fn stencil_halo_and_affine_input_vectors() {
    let p = checked(
        r"
dom Grid = [0..3]^2 @ Z^2;
dom Expanded = [0..4]^2 @ Z^2;
aff east: Grid -> Expanded = [i,j] -> [i+1,j];
aff north: Grid -> Expanded = [i,j] -> [i,j+1];
dom Halo = (east.image() | north.image(Grid)) \ Grid;
dom Interior = east.preimage(Grid) & north.preimage(Grid);
static_assert!(disjoint(Halo, Grid));
static_assert!(subset(east.image(Interior), Grid));
fn stencil() -> (Int, Int, Int, Int) {
    let t = for [i,j] in Expanded => 10*i+j;
    let a = sum p in Interior => t[east(p + [1,0])];
    let b = sum [i,j] in Interior => t[north(i,j)];
    (card(Halo), card(Interior), a, b)
}",
    );
    let expected = [6, 4, 102, 26].into_iter().map(Value::Int).collect();
    assert_eq!(run(&p, "stencil", &[]), Value::Tuple(expected));
}

#[test]
fn bcc_ambient_piecewise_halo() {
    let p = checked(
        r"
lattice BCC = Lattice::bcc_3d();
dom Grid = [0..2]^3 @ BCC;
dom Expanded = [0..3]^3 @ BCC;
aff hop: Grid -> Expanded = ambient [x,y,z] -> [x+1/2,y+1/2,z+1/2];
dom Interior = hop.preimage(Grid);
dom Boundary = Grid \ Interior;
aff piece: Grid -> Expanded = ambient match [x,y,z] in Grid {
    | Interior => hop,
    | Boundary => [x+1/2,y+1/2,z+1/2],
};
dom Halo = piece.image() \ Grid;
static_assert!(injective(piece));
static_assert!(bijective(piece.onto_image()));
static_assert!(subset(hop.image(Boundary), Halo));
static_assert!(subset(Halo, hop.image(Boundary)));
fn stencil() -> (Int, Int, Int) {
    let t = for p in Halo => 1;
    let total = sum p in Boundary => t[piece(p)];
    (card(Interior), card(Halo), total)
}",
    );
    let AffExpr::Piecewise { arms, .. } = &p.affs[1].expr else {
        panic!("expected a piecewise morphism");
    };
    assert!(matches!(arms[0].1, AffExpr::Ref { .. }));
    assert!(matches!(
        arms[1].1,
        AffExpr::QuasiAffine {
            mode: AffCoordMode::Ambient,
            ..
        }
    ));
    let expected = [9, 7, 7].into_iter().map(Value::Int).collect();
    assert_eq!(run(&p, "stencil", &[]), Value::Tuple(expected));
}

#[test]
fn tile4_maps_linear_and_tiled_indices_in_both_directions() {
    let p = checked(
        r"
dom Linear = [0..12] @ Z^1;
dom Tiled = [0..3,0..4] @ Z^2;
aff tile4: Linear -> Tiled = [k] -> [k/4,k%4];
aff flatten = tile4.inv();
dom Tiles = tile4.image();
dom Back = tile4.preimage(Tiles);
static_assert!(bijective(tile4));
static_assert!(subset(Linear,Back));
static_assert!(subset(Tiled,Tiles));
fn load() -> (Int, Int, Int, Int) {
    let matrix = for [i,j] in Tiles => 10*i+j;
    let linear = for [k] in Back => k;
    let q: Index<Tiled> = tile4(7);
    let p: Index<Linear> = flatten(q);
    (matrix[tile4(p)], linear[tile4.inv()(q)], matrix[tile4(flatten(q))], linear[flatten(2,3)])
}",
    );
    assert_eq!(p.doms[2].lattice, p.doms[1].lattice);
    assert_eq!(p.doms[3].lattice, p.doms[0].lattice);
    let expected = [13, 7, 13, 11].into_iter().map(Value::Int).collect();
    assert_eq!(run(&p, "load", &[]), Value::Tuple(expected));
}

#[test]
fn wavefront_reads_are_recorded_as_recurrence_dependencies() {
    let p = checked(
        r"
dom Grid[N:Int] = [0..N]^2 @ Z^2;
dom Interior[N:Int] = [1..N]^2 @ Z^2;
dom Edge[N:Int] = Grid \ Interior;
aff west[N:Int]: Interior -> Grid = [i,j] -> [i-1,j];
aff south[N:Int]: Interior -> Grid = [i,j] -> [i,j-1];
fn paths[N:Int | N>=1]() -> Int {
    rec dp: Grid => Int = match p in Grid {
        | Edge => 1,
        | Interior => dp[west(p)] + dp[south(p)],
    };
    dp[N-1,N-1]
}",
    );
    for (n, expected) in [(1, 1), (2, 2), (4, 20), (6, 252)] {
        assert_eq!(run(&p, "paths", &[n]), Value::Int(expected));
    }
}

fn diagnostic(source: &str) -> String {
    let p = parse_program(source).unwrap();
    let errors = check_program(&isl::Context::new(), &p, TypeckOptions::default()).unwrap_err();
    assert_eq!(errors.len(), 1, "{errors:?}");
    render_type_error(source, "witness.poly", &errors[0])
}

#[test]
fn invalid_maps_show_concrete_witnesses() {
    let base = r"
lattice Even = 2 * Z^1;
dom D = [0..4] @ Even;
dom Zero = [0..1] @ Even;
";
    for (declaration, reason, witnesses) in [
        (
            "aff shift[N:Int | N==1]: D -> D = [i] -> [i+N];",
            "outside the target at N = 1",
            &[
                "source: lattice [1] (ambient [2])",
                "target: lattice [2] (ambient [4])",
            ][..],
        ),
        (
            "aff half: D -> D = [i] -> [(1/2)*i];",
            "no integer image",
            &["source: lattice [1] (ambient [2])"][..],
        ),
        (
            "aff gap[N:Int | N==3]: D -> D = match [i] in D { | Zero => [i] };",
            "do not partition the source at N = 3",
            &["(ambient coordinates): uncovered point [2]"][..],
        ),
    ] {
        let error = diagnostic(&format!("{base}{declaration}"));
        assert!(error.contains(reason), "{error}");
        for witness in witnesses {
            assert!(error.contains(&format!("\n  witness {witness}")), "{error}");
        }
        assert!(error.contains("witness.poly:5:1"), "{error}");
    }
}

#[test]
fn failed_injectivity_and_surjectivity_assertions() {
    let base = r"
dom D = [0..2] @ Z^1;
dom Zero = [0..1] @ Z^1;
aff collapse[N:Int | N==4]: D -> Zero = [_] -> [0];
aff embed[N:Int | N==4] = Aff::id(Zero).with_target(D);
";
    for predicate in [
        "injective(collapse)",
        "bijective(collapse[N])",
        "bijective(collapse.inv())",
    ] {
        let error = diagnostic(&format!("{base}static_assert!({predicate});"));
        for fragment in [
            "not injective",
            "at N = 4",
            "\n  witness first source: lattice [0] (ambient [0])",
            "\n  witness second source: lattice [1] (ambient [1])",
            "\n  witness target: lattice [0] (ambient [0])",
        ] {
            assert!(error.contains(fragment), "{error}");
        }
    }
    for predicate in ["surjective(embed)", "bijective(embed[N])"] {
        let error = diagnostic(&format!("{base}static_assert!({predicate});"));
        assert!(error.contains("not surjective"), "{error}");
        assert!(
            error.contains("at N = 4\n  witness uncovered target: lattice [1] (ambient [1])"),
            "{error}"
        );
    }
}

#[test]
fn malformed_declarations_and_domains_are_rejected() {
    let base = "dom D = [0..2]^2 @ Z^2; aff id = Aff::id(D);";
    for (declaration, reason) in [
        ("aff f = [i,j] -> [i,j];", "explicit"),
        ("aff f = ambient [x,y] -> [x,y];", "explicit"),
        ("aff f = match [i,j] in D { | D => [i,j] };", "explicit"),
        ("aff f: D -> D = [i] -> [i,0];", "input dimension"),
        ("aff f: D -> D = [i,i] -> [i,i];", "duplicate coordinate"),
        ("aff f: D -> D = [i,j] -> [i];", "output dimension"),
        (
            "aff f: D -> D = match [i,j] in D { | D => [i] };",
            "output dimension",
        ),
        (
            "aff f: D -> D = match [i,j] in D { | [0..2] @ Z^1 => [i,j] };",
            "arm input dimension",
        ),
        (
            "aff f: D -> D = match [i,j] in D \\ D { | D => id };",
            "match domain",
        ),
        (
            "aff f[N:Int]: D -> D = [i,j] -> [N*i,j];",
            "constant factor",
        ),
        ("aff f: D -> D = [i,j] -> [_,j];", "rational constant"),
        ("aff f = missing.inv();", "unknown morphism"),
        ("aff f = id[2];", "parameter arity"),
        ("aff f = id.then();", "argument count"),
        ("dom S = id.preimage();", "preimage expects"),
        ("dom S = id.image(D,D);", "image expects"),
        ("#[layout(packed)] aff f = id;", "only valid on `dom`"),
        (
            "fn f() -> Int { aff a[N:Int] = id; 1 }",
            "local `aff` declarations inherit enclosing Stage-1 parameters",
        ),
        (
            "fn f() -> Int { aff a = id; aff b = a[2]; 1 }",
            "do not take parameter arguments",
        ),
        (
            "fn f() -> Int { aff a: D -> D = id.restrict(D \\ D); 1 }",
            "source differs from its signature",
        ),
        (
            "fn f() -> Int { #[layout(packed)] aff a = id; 1 }",
            "cannot annotate",
        ),
        (
            "fn f() -> Int { {aff a = id; 1}; aff b = a; 1 }",
            "unknown morphism",
        ),
    ] {
        let errors = parse_program(&format!("{base}{declaration}")).unwrap_err();
        assert!(
            errors[0].message.contains(reason),
            "{declaration}: {errors:?}"
        );
    }
    let errors = parse_program("dom Bad = [0..1] @ Z^1 aff a = missing;").unwrap_err();
    assert_eq!(errors.len(), 2);
    assert!(errors[1].message.contains("unknown morphism"));
}

#[test]
fn wildcards_and_runtime_name_precedence() {
    let p = checked(
        r"
dom D = [0..2]^2 @ Z^2;
aff zero: D -> D = [_,_] -> [0,0];
aff keep_y: D -> D = [_,j] -> [0,j];
aff f = Aff::id(D);
aff later = Aff::id(D);
fn f(x:Int) -> Int { x+1 }
fn use_f() -> Int {
    let q = keep_y(1,1);
    let zero = for p in D => 3;
    zero[q] + f(3) + later(q.y)
}
fn later(x:Int) -> Int { x }",
    );
    assert_eq!(run(&p, "use_f", &[]), Value::Int(8));
}

#[test]
fn formatting_uses_tight_index_types_and_separates_match_arms() {
    let source = r#"import"grid.poly";dom Grid[N:Int]=[0..N]^2@Z^2;
dom Rest[N:Int]=[1..N,0..N]@Z^2;
#[explain]aff west[N:Int]:Rest->Grid=[i,j]->[i-1,j];
aff swap[N:Int]:Grid->Grid=ambient[x,y]->[y,x];
aff wrap[N:Int]:Grid->Grid=match[i,j]in Grid{|Rest=>west,|Grid\Rest=>[N-1,j],};
fn step[N:Int](p:Index < Grid[N] >)->Index<Grid[N]>{aff f=wrap.then(swap);f(p)}"#;
    let formatted = format_source(source).unwrap();
    let expected = r#"import "grid.poly";
dom Grid[N: Int] = [0..N]^2 @ Z^2;
dom Rest[N: Int] = [1..N, 0..N] @ Z^2;
#[explain]
aff west[N: Int]: Rest -> Grid = [i, j] -> [i - 1, j];
aff swap[N: Int]: Grid -> Grid = ambient [x, y] -> [y, x];
aff wrap[N: Int]: Grid -> Grid = match [i, j] in Grid {
    | Rest => west,
    | Grid \ Rest => [N - 1, j],
};
fn step[N: Int](p: Index<Grid[N]>) -> Index<Grid[N]> {
    aff f = wrap.then(swap);
    f(p)
}
"#;
    assert_eq!(formatted, expected);
    assert_eq!(format_source(&formatted).unwrap(), formatted);
    checked(formatted.split_once('\n').unwrap().1);
}

#[test]
fn projections_on_computed_indices_use_lattice_components() {
    let p = checked(
        r"
lattice L = 2 * Z^2;
dom D = [0..4]^2 @ L;
aff swap: D -> D = [i,j] -> [j,i];
fn step(p:Index<D>) -> Index<D> { swap(p) }
fn project() -> Int {
    let p = Aff::id(D)(0,1);
    swap(p).x + step(p)[0]
}",
    );
    assert_eq!(run(&p, "project", &[]), Value::Int(2));
}
