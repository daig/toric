use toric_eval::{Value, eval_all_tests_with_max_ops, eval_function};
use toric_geom::Complex;
use toric_ir::{
    AffCoordMode, AffExpr, AffId, DomExpr, ExplainTarget, ExprKind, LayoutHint, ParamAff, Program,
    ScheduleHint, Ty,
};
use toric_syntax::{format_source, parse_program, render_diagnostic, render_type_error};
use toric_typeck::{CheckedProgram, TypeckOptions, check_program};

fn checked(source: &str) -> Program {
    checked_program(source).elaborated
}

fn checked_program(source: &str) -> CheckedProgram {
    let program = parse_program(source).unwrap();
    let formatted = format_source(source).unwrap();
    assert_eq!(format_source(&formatted).unwrap(), formatted);
    check_program(&isl::Context::new(), &program, TypeckOptions::default()).unwrap_or_else(
        |errors| {
            for e in errors {
                eprintln!("{}", render_type_error(source, "test.toric", &e));
            }
            panic!("type checking failed")
        },
    )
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
    render_type_error(source, "witness.toric", &errors[0])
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
        assert!(error.contains("witness.toric:5:1"), "{error}");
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
    let source = r#"import"grid.toric";dom Grid[N:Int]=[0..N]^2@Z^2;
dom Rest[N:Int]=[1..N,0..N]@Z^2;
#[explain]aff west[N:Int]:Rest->Grid=[i,j]->[i-1,j];
aff swap[N:Int]:Grid->Grid=ambient[x,y]->[y,x];
aff wrap[N:Int]:Grid->Grid=match[i,j]in Grid{|Rest=>west,|Grid\Rest=>[N-1,j],};
fn step[N:Int](p:Index < Grid[N] >)->Index<Grid[N]>{aff f=wrap.then(swap);f(p)}"#;
    let formatted = format_source(source).unwrap();
    let expected = r#"import "grid.toric";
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

const VIEWS: &str = r"
dom A = [0..8] @ Z^1;
dom B = [0..7] @ Z^1;
dom C = [0..4] @ Z^1;
aff f: B -> A = [k] -> [k+1];
aff g: C -> B = [k] -> [2*k];
";

#[test]
fn contravariant_view_aliases_are_direct_reads() {
    let source = format!(
        r"{VIEWS}
fn fused(a:A => Int) -> Int {{
    let v = a.at(f);
    let w = v.at(g);
    sum p in C => w[p]
}}
fn step(p:Index<C>) -> Index<B> {{ g(p) }}
fn probe() -> (Int,Int,Int,Int,Int) {{
    let a = for k in A => k.0 * 10;
    let v = pullback(a, f);
    let x = sum p in C => a[f(g(p))];
    let y = sum p in C => v[g(p)];
    let z = sum p in C => v[step(p)];
    let h = sum [i] in [1..5] @ Z^1 => v[2*i-2];
    (fused(a), x, y, z, h)
}}"
    );
    let program = checked(&source);
    for p in [&parse_program(&source).unwrap(), &program] {
        let ExprKind::Sum { body, .. } = &p.function("fused").unwrap().body.kind else {
            panic!("view aliases should leave only the reduction")
        };
        let ExprKind::AffIndex { table, aff, .. } = &body.kind else {
            panic!("expected a fused read")
        };
        assert!(matches!(&table.kind, ExprKind::Var(name) if name == "a"));
        let AffExpr::Then(first, second) = aff.as_ref() else {
            panic!("expected g then f")
        };
        assert!(matches!(**first, AffExpr::Ref { id: AffId(1), .. }));
        assert!(matches!(**second, AffExpr::Ref { id: AffId(0), .. }));
    }
    assert_eq!(
        run(&program, "probe", &[]),
        Value::Tuple(vec![Value::Int(160); 5])
    );
}

#[test]
fn view_source_is_evaluated_once() {
    let source = format!(
        r"{VIEWS}
fn twice(p:Index<B>, q:Index<B>) -> Int {{
    let v = (for k in A => k.0 * 10).at(f);
    v[p] + v[q]
}}
fn probe() -> Int {{ twice(g(1),g(3)) }}"
    );
    let program = checked(&source);
    for p in [&parse_program(&source).unwrap(), &program] {
        let ExprKind::Let {
            name, value, body, ..
        } = &p.function("twice").unwrap().body.kind
        else {
            panic!("missing source binding")
        };
        assert!(name.starts_with("__toric_view_src_"));
        assert!(matches!(value.kind, ExprKind::TableFor { .. }));
        let ExprKind::Binary(_, left, right) = &body.kind else {
            panic!("expected two reads")
        };
        for read in [left, right] {
            assert!(matches!(&read.kind, ExprKind::AffIndex { table, .. }
                if matches!(&table.kind, ExprKind::Var(src) if src == name)));
        }
    }
    assert_eq!(run(&program, "probe", &[]), Value::Int(100));
}

#[test]
fn returning_or_annotating_a_view_materializes_it() {
    let source = format!(
        r"{VIEWS}
fn view(a:A => Int) -> B => Int {{ a.at(f) }}
fn free(a:A => Int) -> B => Int {{ pullback(a, f) }}
fn typed(a:A => Int) -> Int {{
    let v:B => Int = a.at(f);
    v[1]
}}
fn probe() -> Int {{
    let a = for k in A => k.0 * 10;
    view(a)[2] + free(a)[6] + typed(a)
}}"
    );
    let raw = parse_program(&source).unwrap();
    let program = checked(&source);
    for name in ["view", "free"] {
        assert!(matches!(
            raw.function(name).unwrap().body.kind,
            ExprKind::Pullback { .. }
        ));
        assert!(matches!(
            program.function(name).unwrap().body.kind,
            ExprKind::TableFor { .. }
        ));
    }
    assert!(matches!(&program.function("typed").unwrap().body.kind,
        ExprKind::Let { value, .. } if matches!(value.kind, ExprKind::TableFor { .. })));
    assert_eq!(run(&program, "probe", &[]), Value::Int(120));
}

#[test]
fn view_reads_preserve_causal_wavefront_dependencies() {
    let p = checked(
        r"
dom Grid[N:Int] = [0..N]^2 @ Z^2;
dom Step[N:Int] = [1..N]^2 @ Z^2;
dom Base[N:Int] = Grid \ Step;
aff west[N:Int]: Step -> Grid = [i,j] -> [i-1,j];
aff south[N:Int]: Step -> Grid = [i,j] -> [i,j-1];
fn paths[N:Int | N>=1]() -> Int {
    rec dp: Grid => Int = match p in Grid {
        | Base => 1,
        | Step => let west_dp = dp.at(west); west_dp[p] + dp.at(south)[p],
    };
    dp[N-1,N-1]
}",
    );
    for (n, expected) in [(1, 1), (4, 20), (6, 252)] {
        assert_eq!(run(&p, "paths", &[n]), Value::Int(expected));
    }
}

#[test]
fn view_names_are_lexically_scoped() {
    let p = checked(&format!(
        r"{VIEWS}
fn probe() -> (Int,Int,Int,Int,Int,Int,Int,Int) {{
    let a = for k in A => k.0;
    let v = a.at(f);
    let scalar = {{ let v = 42; v }};
    let typed = {{ let v: Int = 9; v }};
    let pair = {{ let (v, w) = (4, 3); v + w }};
    let param = {{ let #[param] v = 3; v }};
    let total = sum v in C => v.0;
    let coords = sum [v] in C => v;
    let t = match v in C {{ | C => v.0 }};
    (scalar, typed, pair, param, total, coords, t[2], v[3])
}}"
    ));
    let expected = [42, 9, 7, 3, 6, 6, 2, 4]
        .into_iter()
        .map(Value::Int)
        .collect();
    assert_eq!(run(&p, "probe", &[]), Value::Tuple(expected));
}

// Include N in the declared target even for N < 2 so Slice is defined for every Int.
const ADD: &str = r"
dom Grid[N:Int] = [0..N]^2 @ Z^2;
dom SumDom[N:Int] = ([0..2*N-1] @ Z^1) | ([N..N+1] @ Z^1);
aff add[N:Int]: Grid -> SumDom = [i,j] -> [i+j];
dom Slice[N:Int] = add[N].fiber([N]);
";

#[test]
fn diagonal_slices_and_vector_partition_counts() {
    let p = checked(&format!(
        r"{ADD}
fn slice[N:Int]() -> (Int,Int) {{ (card(Slice[N]),card(add[N].fiber(N))) }}
fn counts[N:Int | N>=2]() -> SumDom[N] => Int {{
    for y in SumDom[N] => card(add[N].fiber(y))
}}"
    ));
    assert!(
        matches!(&p.doms[2].expr, DomExpr::Fiber { point, .. } if point == &[ParamAff::var("N")])
    );
    for n in [2, 4, 7] {
        assert_eq!(
            run(&p, "slice", &[n]),
            Value::Tuple(vec![Value::Int(n - 1); 2])
        );
        let Value::Table(t) = run(&p, "counts", &[n]) else {
            panic!("expected partition counts")
        };
        assert_eq!(t.len(), (2 * n - 1) as usize);
        for y in 0..2 * n - 1 {
            assert_eq!(t.get(&[y]), Some(&Value::Int(n - (n - 1 - y).abs())));
        }
    }
}

#[test]
fn fibers_share_a_single_promotion_per_binder() {
    let source = format!(
        r"{ADD}
aff first[N:Int | N>=2]: Grid -> SumDom = [i,j] -> [i];
fn count[N:Int | N>=2](y:Index<SumDom>) -> Int {{
    card(add.fiber(y)) + card(first.fiber(y))
}}
fn probe[N:Int | N>=2]() -> Int {{
    let y = add(0,1);
    card(add.fiber(y)) + count(y)
}}"
    );
    let raw = parse_program(&source).unwrap();
    let ExprKind::WithIndexParams {
        index,
        param_names,
        body,
        ..
    } = &raw.function("count").unwrap().body.kind
    else {
        panic!("expected a function argument promotion")
    };
    assert_eq!(index, "y");
    assert_eq!(param_names.len(), 1);
    let ExprKind::Binary(_, lhs, rhs) = &body.kind else {
        panic!("expected the sum directly inside the promotion")
    };
    for term in [lhs, rhs] {
        assert!(
            matches!(&term.kind, ExprKind::Card(DomExpr::Fiber { point, .. })
            if point == &[ParamAff::var(&param_names[0])])
        );
    }
    assert!(matches!(&raw.function("probe").unwrap().body.kind,
        ExprKind::Let { body, .. } if matches!(body.kind, ExprKind::WithIndexParams { .. })));
    assert_eq!(run(&checked(&source), "probe", &[5]), Value::Int(9));
}

const CLAMP: &str = r"
dom Grid[N:Int] = [0..N]^2 @ Z^2;
dom Halo[N:Int] = [0..N+1,0..N] @ Z^2;
dom Right[N:Int] = Halo \ Grid;
aff clamp[N:Int | N>=1]: Halo -> Grid = match [i,j] in Halo {
    | Grid => [i,j],
    | Right => [N-1,j],
};
";

#[test]
fn destructured_fiber_coordinates_must_be_the_complete_ordered_pattern() {
    let source = format!(
        r"{CLAMP}
fn weights[N:Int | N>=1]() -> Grid => (Int,Int) {{
    let src = for [i,j] in Halo => 10*i+j;
    for [i,j] in Grid[N] => {{
        let total = sum u in clamp[N].fiber([i,j]) => src[u];
        (total,card(clamp.fiber(i,j)))
    }}
}}"
    );
    let p = checked(&source);
    let Value::Table(t) = run(&p, "weights", &[3]) else {
        panic!("expected weights")
    };
    for (point, total, count) in [([1, 2], 12, 1), ([2, 1], 52, 2)] {
        let expected = Value::Tuple(vec![Value::Int(total), Value::Int(count)]);
        assert_eq!(t.get(&point), Some(&expected));
    }
    for bad in ["[j,i]", "[i,i]", "[i]", "[i+1,j]"] {
        let errors = parse_program(&source.replace("[i,j])", &format!("{bad})"))).unwrap_err();
        assert!(errors[0].message.contains("fiber"), "{errors:?}");
    }
}

#[test]
fn each_match_arm_promotes_its_refined_domain() {
    let source = r"
dom Grid[N:Int] = [0..N]^2 @ Z^2;
dom Interior[N:Int] = [1..N-1]^2 @ Z^2;
dom Edge[N:Int] = Grid \ Interior;
aff inner_only[N:Int] = Aff::id(Interior);
fn probe[N:Int | N>=3]() -> Grid => Int {
    let t = for [i,j] in Grid => i*10+j;
    match y in Grid[N] {
        | Edge[N] => 0,
        | Interior[N] => sum x in inner_only[N].fiber(y) => t[x],
    }
}";
    let raw = parse_program(source).unwrap();
    let ExprKind::Let { body, .. } = &raw.function("probe").unwrap().body.kind else {
        panic!()
    };
    let ExprKind::TableMatch { arms, .. } = &body.kind else {
        panic!()
    };
    assert!(matches!(arms[0].1.kind, ExprKind::IntLit(0)));
    assert!(matches!(&arms[1].1.kind, ExprKind::WithIndexParams { dom, .. } if **dom == arms[1].0));
    let Value::Table(t) = run(&checked(source), "probe", &[5]) else {
        panic!()
    };
    assert_eq!(t.get(&[0, 2]), Some(&Value::Int(0)));
    assert_eq!(t.get(&[3, 2]), Some(&Value::Int(32)));
}

#[test]
fn computed_points_bind_at_their_domain_consumer() {
    let source = r"
dom Line = [0..5] @ Z^1;
dom Left = [0..4] @ Z^1;
dom Right = [1..5] @ Z^1;
aff east: Left -> Right = [i] -> [i+1];
aff west: Right -> Line = [i] -> [i-1];
fn probe() -> Left => (Int,Int,Int) {
    for p in Left => (
        card(west.fiber(east(p))),
        sum x in west.fiber(east(p)) => x.0,
        card(west.fiber(east(p)) | west.fiber(Aff::id(Line)(0)))
    )
}";
    let p = checked(source);
    let ExprKind::TableFor { body, .. } = &p.function("probe").unwrap().body.kind else {
        panic!()
    };
    let ExprKind::Tuple(items) = &body.kind else {
        panic!()
    };
    for item in items {
        let ExprKind::Let {
            name, value, body, ..
        } = &item.kind
        else {
            panic!()
        };
        assert!(matches!(value.kind, ExprKind::AffApply { .. }));
        assert!(matches!(&body.kind, ExprKind::WithIndexParams { index, .. } if name == index));
    }
    let Value::Table(t) = run(&p, "probe", &[]) else {
        panic!()
    };
    for i in 0..4 {
        let hit = i < 3;
        let expected = [
            i64::from(hit),
            if hit { i + 2 } else { 0 },
            1 + i64::from(hit),
        ];
        assert_eq!(
            t.get(&[i]),
            Some(&Value::Tuple(
                expected.into_iter().map(Value::Int).collect()
            ))
        );
    }
}

#[test]
fn closed_fiber_sums_use_outer_and_inner_coordinates() {
    let p = checked(&format!(
        r"{ADD}
fn weights[N:Int | N>=2]() -> SumDom => (Int, Complex) {{
    for y in SumDom[N] => (
        closed_sum x in add[N].fiber(y) => x.0 + y.0,
        closed_sum x in add[N].fiber(y) => exp_i(0.25 * float(x.0 - x.1 + y.0))
    )
}}"
    ));
    let Value::Table(t) = run(&p, "weights", &[6]) else {
        panic!()
    };
    for y in 0..11 {
        let mut polynomial = 0;
        let mut phase = Complex::ZERO;
        for i in 0..6 {
            let j = y - i;
            if (0..6).contains(&j) {
                polynomial += i + y;
                phase = phase + Complex::exp_i(0.25 * (i - j + y) as f64);
            }
        }
        let Some(Value::Tuple(values)) = t.get(&[y]) else {
            panic!()
        };
        assert_eq!(values[0], Value::Int(polynomial));
        let Value::Complex(actual) = values[1] else {
            panic!()
        };
        assert!((actual - phase).norm() < 1e-10, "phase at {y}");
    }
}

#[test]
fn fiber_predecessors_drive_the_recurrence_schedule() {
    let p = checked(
        r"
dom Grid[N:Int] = [0..N] @ Z^1;
dom Base[N:Int] = [0..1] @ Z^1;
dom Step[N:Int] = [1..N] @ Z^1;
dom Prev[N:Int] = [0..N-1] @ Z^1;
aff step_to[N:Int]: Prev -> Step = [i] -> [i+1];
fn chain[N:Int | N>=1]() -> Int {
    rec dp: Grid => Int = match p in Grid[N] {
        | Base[N] => 1,
        | Step[N] => sum q in step_to[N].fiber(p) => dp[q],
    };
    sum p in Grid => dp[p]
}",
    );
    for n in [1, 3, 8] {
        assert_eq!(run(&p, "chain", &[n]), Value::Int(n));
    }
}

#[test]
fn ragged_fiber_tables_cannot_escape() {
    let error = diagnostic(&format!(
        r"{ADD}
fn ragged[N:Int | N>=2]() -> SumDom => Grid => Int {{
    for y in SumDom[N] => for x in add[N].fiber(y) => x.0
}}"
    ));
    assert!(error.contains("fiber-dependent type"), "{error}");
    assert!(
        error.contains("cannot escape promoted index `y`"),
        "{error}"
    );
}

#[test]
fn invalid_fiber_arguments_and_call_arities_fail_in_syntax() {
    for (bad, message) in [
        ("dom D = f.fiber();", "expects 1 coordinates, got 0"),
        ("dom D = f.fiber([]);", "expects 1 coordinates, got 0"),
        ("dom D = f.fiber(0,1);", "expects 1 coordinates, got 2"),
        ("dom D = f.fiber(g(0));", "runtime Index"),
        ("static_assert!(subset(f.fiber(g(0)),B));", "runtime Index"),
        (
            "fn bad(y:Index<[0..2]^2 @ Z^2>) -> Int { card(f.fiber(y)) }",
            "expects 1 coordinates, got 2",
        ),
        (
            "fn bad() -> Int { card(f.fiber(Aff::id([0..2]^2 @ Z^2)(0,1))) }",
            "expects 1 coordinates, got 2",
        ),
        (
            "fn bad(y:Index<A>) -> Int { let y = 5; card(f.fiber(y)) }",
            "runtime Index",
        ),
        ("fn bad(a:A => Int) -> Int { pullback(a) }", "two arguments"),
        (
            "fn bad(a:A => Int) -> Int { a.at(f,g) }",
            "one morphism argument",
        ),
        (
            "fn bad(a:A => Int) -> Int { push_add(a,f,g) }",
            "two arguments",
        ),
        (
            "fn bad(a:A => Int) -> Int { a.push_add() }",
            "one morphism argument",
        ),
    ] {
        let errors = parse_program(&format!("{VIEWS}{bad}")).unwrap_err();
        assert!(errors[0].message.contains(message), "{bad}: {errors:?}");
    }
}

fn check_tests(source: &str) {
    let p = checked(source);
    let results = eval_all_tests_with_max_ops(&isl::Context::new(), &p, 1_000_000);
    assert_eq!(results.len(), 1);
    assert!(results[0].1.is_ok(), "{results:?}");
}

#[test]
fn clamped_stencil_and_push_add_are_adjoint() {
    check_tests(&format!(
        r#"{CLAMP}
test "clamp adjoint" {{
    let u = for [i,j] in Grid[4] => 0.25 * float(1+i-2*j);
    let v = for [i,j] in Halo[4] => 0.5 * float(3*i+j);
    let adj = v.push_add(clamp[4]);
    let lhs = sum p in Halo[4] => u.at(clamp[4])[p] * v[p];
    let rhs = sum q in Grid[4] => u[q] * adj[q];
    assert_near!(lhs,rhs);
    assert_near!(adj[3,1], v[3,1]+v[4,1]);
}}
"#
    ));
}

#[test]
fn stride_push_add_zero_fills_and_honors_layout() {
    let source = r#"
dom Small = [0..4] @ Z^1;
dom Large = [0..8] @ Z^1;
aff stride: Small -> Large = [i] -> [2*i];
fn hinted(v:Small => Float) -> #[layout(packed)] Large => Float { push_add(v,stride) }
fn explicit(v:Small => Float) -> #[layout(packed)] Large => Float {
    let result = #[layout(packed)] v.push_add(stride);
    result
}
test "stride adjoint" {
    let u = for [i] in Large => float(i*i+1);
    let v = for [j] in Small => float(2*j+1);
    let a = explicit(v);
    let b = hinted(v);
    let lhs = sum x in Small => pullback(u,stride)[x] * v[x];
    let rhs = sum y in Large => u[y] * a[y];
    assert_near!(lhs,rhs);
    assert_near!(a[3],0.0);
    assert_near!(b[7],0.0);
    assert_near!(a[6],v[3]);
    assert_near!(b[4],v[2]);
}
"#;
    let raw = parse_program(source).unwrap();
    let ExprKind::Let { value, .. } = &raw.function("explicit").unwrap().body.kind else {
        panic!()
    };
    for expr in [value.as_ref(), &raw.function("hinted").unwrap().body] {
        assert!(matches!(
            expr.kind,
            ExprKind::PushAdd {
                layout: LayoutHint::Packed,
                ..
            }
        ));
    }
    check_tests(source);
}

#[test]
fn formatting_table_morphisms_and_fibers_is_idempotent() {
    let source = r"
dom D=[0..4]@Z^1; aff f=Aff::id(D);dom S=f . fiber ( [ 2 ] );
fn test_fmt(t:D=>Int)->Int{
let a=t . at ( f );let b=pullback ( t , f );
let c=#[layout(packed)] t . push_add ( f );let d=push_add ( t , f );
sum y in D=>a[y]+b[y]+c[y]+d[y]+card(f . fiber ( y ))}";
    let formatted = format_source(source).unwrap();
    let expected = r"dom D = [0..4] @ Z^1;
aff f = Aff::id(D);
dom S = f.fiber([2]);
fn test_fmt(t: D => Int) -> Int {
    let a = t.at(f);
    let b = pullback(t, f);
    let c = #[layout(packed)] t.push_add(f);
    let d = push_add(t, f);
    sum y in D => a[y] + b[y] + c[y] + d[y] + card(f.fiber(y))
}
";
    assert_eq!(formatted, expected);
    assert_eq!(format_source(&formatted).unwrap(), formatted);
    checked(&formatted);
}

#[test]
fn empty_points_are_valid_for_zero_dimensional_targets() {
    let p = checked(
        r"
lattice Unit = Lattice::from_cols([]);
dom Point = conv([]) @ Unit;
dom Line = [0..4] @ Z^1;
aff collapse: Line -> Point = [i] -> [];
fn sizes() -> (Int, Int) { (card(collapse.fiber()), card(collapse.fiber([]))) }
",
    );
    assert_eq!(run(&p, "sizes", &[]), Value::Tuple(vec![Value::Int(4); 2]));
}

#[test]
fn a_view_keeps_its_source_when_the_source_name_is_rebound() {
    let p = checked(&format!(
        r"{VIEWS}
fn capture(a:A => Int) -> (Int,Int) {{
    let v = a.at(f);
    let inner = {{ let a = for k in A => 0; v[0] + a[0] }};
    (inner, sum a in C => v[g(a)])
}}
fn probe() -> (Int,Int) {{ capture(for k in A => k.0) }}"
    ));
    assert_eq!(
        run(&p, "probe", &[]),
        Value::Tuple(vec![Value::Int(1), Value::Int(16)])
    );
}

#[test]
fn layout_annotation_materializes_a_view_and_push_add_defaults_to_its_target() {
    let source = r"
#[layout(packed)] dom Target = [0..5] @ Z^1;
dom Source = [0..4] @ Z^1;
aff shift: Source -> Target = [x] -> [x+1];
fn pushed(t:Source => Int) -> Int {
    let u = t.push_add(shift);
    u[3]
}
fn materialize(t:Target => Int) -> Int {
    #[layout(packed)] let v = t.at(shift);
    v[1] + pushed(v)
}
fn probe() -> Int { materialize(for k in Target => k.0) }
";
    let raw = parse_program(source).unwrap();
    let ExprKind::Let { value, .. } = &raw.function("pushed").unwrap().body.kind else {
        panic!("missing pushforward")
    };
    assert!(matches!(
        value.kind,
        ExprKind::PushAdd {
            layout: LayoutHint::Packed,
            ..
        }
    ));
    let p = checked(source);
    let ExprKind::Let { value, .. } = &p.function("materialize").unwrap().body.kind else {
        panic!("missing materialization")
    };
    assert!(matches!(
        value.kind,
        ExprKind::TableFor {
            layout: LayoutHint::Packed,
            ..
        }
    ));
    assert_eq!(run(&p, "probe", &[]), Value::Int(5));
}

#[test]
fn computed_fibers_stay_with_nested_consumers_and_match_arms() {
    let source = r"
dom D = [0..4] @ Z^1;
aff id = Aff::id(D);
aff rev: D -> D = [i] -> [3-i];
fn probe() -> D => (Int,Int,Int) {
    for p in D => {
        let t = match x in D {
            | id.fiber(rev(p)) => 1,
            | D \ id.fiber(rev(p)) => 0,
        };
        let inner = sum y in id.fiber(rev(p)) => card(id.fiber(rev(y)));
        let both = closed_sum y in id.fiber(rev(p)) => y.0;
        (t[p],inner,both)
    }
}";
    let Value::Table(t) = run(&checked(source), "probe", &[]) else {
        panic!()
    };
    for p in 0..4 {
        let expected = Value::Tuple(vec![Value::Int(0), Value::Int(1), Value::Int(3 - p)]);
        assert_eq!(t.get(&[p]), Some(&expected));
    }
}

#[test]
fn affine_parameter_points_and_nested_index_shadowing() {
    let source = format!(
        r"{ADD}
aff id[N:Int] = Aff::id(Grid);
dom Corner[N:Int | N>=1] = id[2*N].fiber([2*N-1,0]);
fn outer[N:Int | N>=2](y:Index<SumDom>) -> (Int,Int,Int) {{
    let inner = {{
        let y:Index<SumDom> = add(1,0);
        card(add.fiber(y))
    }};
    (inner, card(add.fiber(y)), sum p in Corner[N] => p.0)
}}
fn probe() -> (Int,Int,Int) {{ outer[5](add[5](2,2)) }}"
    );
    let expected = [2, 5, 9].into_iter().map(Value::Int).collect();
    assert_eq!(run(&checked(&source), "probe", &[]), Value::Tuple(expected));
}

#[test]
fn hierarchical_layouts_keep_logical_indices() {
    let p = checked(
        r"
dom Grid = [0..8]^2 @ Z^2;
dom Blocks = [0..2,0..2,0..4,0..4] @ Z^4;
dom Sub = [4..8]^2 @ Z^2;
aff tile4: Grid -> Blocks = [i,j] -> [i/4,j/4,i%4,j%4];
fn tiled() -> Grid => Int {
    #[layout(custom(tile4))] for [i,j] in Grid => 10*i+j
}
fn probe() -> (Int,Int,Int) {
    let a = tiled();
    let b = #[layout(custom(tile4.inv()))] for p in Blocks => a[tile4.inv()(p)];
    let c = #[layout(custom(tile4.restrict(Sub).then(tile4.inv())))]
        match p in Sub { | Sub => b[tile4(p)] };
    let d = #[layout(custom([[0,1],[1,0]],[0,0]))] for p in Sub => c[p];
    (a[3,4], b[1,0,2,3], d[7,5])
}",
    );
    assert!(matches!(&p.function("tiled").unwrap().body.kind,
        ExprKind::TableFor { layout: LayoutHint::CustomAff(aff), .. }
            if matches!(**aff, AffExpr::Ref { id: AffId(0), .. })));
    let expected = [34, 63, 75].into_iter().map(Value::Int).collect();
    assert_eq!(run(&p, "probe", &[]), Value::Tuple(expected));
}

const SWIZZLE: &str = r"
dom Grid[N:Int] = [0..N]^2 @ Z^2;
dom Padded[N:Int] = [0..N,0..N+3] @ Z^2;
aff swizzle[N:Int | N>=1]: Grid -> Padded = [i,j] -> [i,4*(j/4)+(i+j)%4];
";

#[test]
fn custom_domain_layouts_bind_and_instantiate_their_own_parameters() {
    let source = format!(
        r"{SWIZZLE}
dom Other[K:Int] = [0..K] @ Z^1;
#[layout(custom(swizzle[N]))] dom Tile[N:Int | N>=1] = [0..N]^2 @ Z^2;
fn transform[N:Int | N>=1](a: #[layout(custom(swizzle[N]))] Tile[N] => Float)
    -> #[layout(custom(swizzle[N]))] Tile[N] => Float {{
    #[layout(custom(swizzle[N]))] match p in Tile[N] {{ | Tile[N] => a[p]+1.0 }}
}}
fn build[M:Int | M>=1]() -> Tile[2*M] => Float {{
    for [i,j] in Tile[2*M] => float(10*i+j)
}}
fn probe[M:Int | M>=1]() -> Float {{
    let a = build[M]();
    let b = transform[2*M](a);
    b[2*M-1,2*M-1]
}}"
    );
    let p = checked(&source);
    let transform = p.function("transform").unwrap();
    let tile = &p.doms.last().unwrap().default_layout;
    assert!(matches!(tile, LayoutHint::CustomAff(_)));
    for ty in [&transform.args[0].ty, &transform.ret_ty] {
        assert!(matches!(ty, Ty::Table { layout, .. } if layout == tile));
    }
    assert!(matches!(&transform.body.kind, ExprKind::TableMatch { layout, .. } if layout == tile));

    let build = p.function("build").unwrap();
    let expected = LayoutHint::CustomAff(Box::new(AffExpr::Ref {
        id: AffId(0),
        param_args: vec![ParamAff::new(vec![("M".into(), 2)], 0)],
    }));
    assert!(matches!(&build.ret_ty, Ty::Table { layout, .. } if *layout == expected));
    assert!(matches!(&build.body.kind, ExprKind::TableFor { layout, .. } if *layout == expected));
    assert_eq!(run(&p, "probe", &[3]), Value::Float(56.0));

    // Implicit arguments require the new declaration's scope even before its body.
    let implicit = source.replace("custom(swizzle[N]))] dom", "custom(swizzle))] dom");
    assert_eq!(
        checked(&implicit).doms.last().unwrap().default_layout,
        *tile
    );
    let leak = format!("{SWIZZLE}#[layout(custom(swizzle))] dom Plain = Grid[2];");
    assert!(
        parse_program(&leak).unwrap_err()[0]
            .message
            .contains("parameter arity")
    );
}

#[test]
fn local_morphism_layout_materializes_a_view_and_push_add() {
    for annotation in ["", ": Grid => Int"] {
        let source = format!(
            r"{SWIZZLE}
aff swap[N:Int]: Grid -> Grid = [i,j] -> [j,i];
fn probe[N:Int | N>=2]() -> (Int,Int) {{
    aff local_swizzle = swap.then(swizzle[N]);
    let a = for [i,j] in Grid => 10*i+j;
    #[layout(custom(local_swizzle))] let v{annotation} = a.at(swap);
    let b = #[layout(custom(swizzle[N]))] v.push_add(swap);
    (v[0,1],b[0,1])
}}"
        );
        let p = checked(&source);
        let ExprKind::Let { body, .. } = &p.function("probe").unwrap().body.kind else {
            panic!("missing source")
        };
        let ExprKind::Let { value, body, .. } = &body.kind else {
            panic!("missing view binding")
        };
        assert!(
            matches!(&value.kind, ExprKind::TableFor { layout: LayoutHint::CustomAff(aff), .. }
                if matches!(**aff, AffExpr::Then(..)))
        );
        let ExprKind::Let { value, .. } = &body.kind else {
            panic!("missing pushforward")
        };
        assert!(
            matches!(&value.kind, ExprKind::TableFor { layout: LayoutHint::CustomAff(aff), .. }
                if matches!(**aff, AffExpr::Ref { id: AffId(0), .. }))
        );
        assert_eq!(
            run(&p, "probe", &[3]),
            Value::Tuple(vec![Value::Int(10), Value::Int(1)])
        );
    }
}

#[test]
fn colliding_layout_reports_both_logical_coordinates_and_storage_location() {
    let error = diagnostic(
        r"
dom Grid = [0..1,0..2] @ Z^2;
aff bad_swizzle: Grid -> Grid = [i,j] -> [i,(i+2*j)%2];
#[layout(custom(bad_swizzle))] dom Tile = Grid;
",
    );
    assert!(
        error.contains("custom layout morphism `bad_swizzle` is not injective"),
        "{error}"
    );
    let (sources, target) = error.split_once(" both map to ").unwrap();
    assert!(sources.contains("lattice [0, 0]"), "{error}");
    assert!(sources.contains("lattice [0, 1]"), "{error}");
    assert!(target.starts_with("lattice [0, 0]"), "{error}");
}

fn scheduled_paths(leading: &str, before_match: &str) -> String {
    format!(
        r"
dom Grid[N:Int] = [0..N]^2 @ Z^2;
dom Step[N:Int] = [1..N]^2 @ Z^2;
dom Base[N:Int] = Grid \ Step;
dom Times[N:Int] = [0..2*N,-N..N] @ Z^2;
aff wave1d[N:Int]: Grid -> [0..2*N] @ Z^1 = [i,j] -> [i+j];
aff wave2d[N:Int]: Grid -> Times = [i,j] -> [i+j,i];
aff bad_wave[N:Int]: Grid -> Times = [i,j] -> [j,-i];
aff neg_skew[N:Int]: Grid -> Times = [i,j] -> [i+j,-i];
fn paths[N:Int | N>=1]() -> Int {{
    {leading} rec dp: Grid => Int = {before_match} match [i,j] in Grid {{
        | Base => 1,
        | Step => dp[i-1,j] + dp[i,j-1],
    }};
    dp[N-1,N-1]
}}"
    )
}

#[test]
fn wavefront_schedules_allow_shared_times_and_mark_parallel_members() {
    for (name, dim) in [("wave1d", 1), ("wave2d", 2)] {
        let source = scheduled_paths(&format!("#[schedule({name}[N])]"), "");
        let checked = checked_program(&source);
        assert_eq!(checked.rec_schedules.len(), 1);
        let (table, schedule) = &checked.rec_schedules[0];
        assert_eq!(table, "dp");
        let band = schedule.at([0]);
        assert_eq!(band.kind(), isl::ScheduleNodeKind::Band);
        assert_eq!(band.band_n_member(), dim);
        assert!(!band.band_member_is_coincident(0));
        if dim == 2 {
            assert!(band.band_member_is_coincident(1));
        }
        for (n, expected) in [(1, 1), (2, 2), (4, 20), (6, 252)] {
            assert_eq!(
                run(&checked.elaborated, "paths", &[n]),
                Value::Int(expected)
            );
        }
    }
}

#[test]
fn local_schedule_and_custom_layout_share_a_recurrence() {
    let source = scheduled_paths(
        r"aff local_wave: Grid -> Times = [i,j] -> [i+j,i];
    #[layout(custom(Aff::id(Grid)))] #[schedule(local_wave)]",
        "",
    );
    let checked = checked_program(&source);
    let ExprKind::Let { value, .. } = &checked.elaborated.function("paths").unwrap().body.kind
    else {
        panic!("missing recurrence binding")
    };
    assert!(
        matches!(&value.kind, ExprKind::RecTable { layout: LayoutHint::CustomAff(aff), .. }
        if matches!(**aff, AffExpr::Identity(_)))
    );
    assert!(
        checked.rec_schedules[0]
            .1
            .at([0])
            .band_member_is_coincident(1)
    );
    assert_eq!(run(&checked.elaborated, "paths", &[5]), Value::Int(70));
}

#[test]
fn schedule_and_tile_compose_in_either_order_across_rec_and_match() {
    for (leading, before_match) in [
        ("#[schedule(wave2d[N])] #[tile(2,2)]", ""),
        ("#[tile(2,2)] #[schedule(wave2d[N])]", ""),
        ("#[schedule(wave2d[N])]", "#[tile(2,2)]"),
        ("#[tile(2,2)]", "#[schedule(wave2d[N])]"),
        ("", "#[schedule(wave2d[N])] #[tile(2,2)]"),
        ("#[schedule(Aff::id(Grid).then(wave2d[N]))]", "#[tile(2,2)]"),
    ] {
        let source = scheduled_paths(leading, before_match);
        let checked = checked_program(&source);
        let ExprKind::Let { value, .. } = &checked.elaborated.function("paths").unwrap().body.kind
        else {
            panic!("missing recurrence binding")
        };
        assert!(matches!(&value.kind, ExprKind::RecTable {
            schedule_hint: Some(ScheduleHint::Morph { tile: Some(sizes), .. }), ..
        } if sizes == &[2, 2]));
        let schedule = &checked.rec_schedules[0].1;
        let outer = schedule.at([0]);
        let inner = schedule.at([0, 0]);
        for band in [&outer, &inner] {
            assert_eq!(band.kind(), isl::ScheduleNodeKind::Band);
            assert_eq!(band.band_n_member(), 2);
        }
        assert!(!outer.band_member_is_coincident(1));
        assert!(inner.band_member_is_coincident(1));
        assert_eq!(schedule.at([0, 0, 0]).kind(), isl::ScheduleNodeKind::Leaf);
        assert_eq!(run(&checked.elaborated, "paths", &[4]), Value::Int(20));
    }
}

#[test]
fn invalid_schedules_identify_the_edge_times_and_negative_step() {
    // At N=2 the interior has one point, with just one offending predecessor.
    let source = scheduled_paths("#[schedule(bad_wave[N])]", "").replace("N>=1", "N==2");
    let error = diagnostic(&source);
    assert!(error.contains("schedule morphism `bad_wave[N]`"), "{error}");
    assert!(
        error.contains(
            "violates dependence [0, 1] -> [1, 1] (schedule [1, 0] is not strictly before [1, -1])"
        ),
        "{error}"
    );

    let skew = "#[schedule(neg_skew[N])]";
    let checked = checked_program(&scheduled_paths(skew, ""));
    assert!(!checked.rec_schedules[0].1.at([0]).band_is_permutable());
    let source = scheduled_paths(skew, "#[tile(2,2)]").replace("N>=1", "N==2");
    let error = diagnostic(&source);
    assert!(error.contains("schedule morphism `neg_skew[N]`"), "{error}");
    assert!(
        error.contains(
            "is not tilable: dependence [0, 1] -> [1, 1] has negative step in schedule dimension 1"
        ),
        "{error}"
    );
}

fn assert_syntax_error(source: &str, expected: &str) {
    let errors = parse_program(source).unwrap_err();
    let err = &errors[0];
    let rendered = render_diagnostic(
        source,
        "attrs.toric",
        err.span,
        "syntax error",
        &err.message,
    );
    assert_eq!(err.message, expected, "{rendered}");
    assert!(rendered.contains("^ syntax error"), "{rendered}");
}

#[test]
fn schedules_and_tiles_only_annotate_recurrences() {
    let base = "dom D = [0..2]^2 @ Z^2; aff s = Aff::id(D);";
    for attr in ["#[schedule(s)]", "#[tile(2,2)]"] {
        for invalid in [
            "ATTR dom E = D;",
            "fn f(a: ATTR D => Int) -> Int { 1 }",
            "fn f() -> ATTR D => Int { for p in D => 1 }",
            "fn f() -> Int { ATTR aff local = s; 1 }",
            "fn f() -> Int { ATTR let x = 1; x }",
            "fn f() -> Int { let ATTR x = 1; x }",
            "fn f() -> Int { let x: ATTR Int = 1; x }",
            "fn f() -> Int { let t = ATTR for p in D => 1; t[0,0] }",
            "fn f() -> Int { ATTR for p in D => 1; 1 }",
            "fn f() -> D => Int { ATTR for p in D => 1 }",
            "fn f() -> D => Int { ATTR match p in D { | D => 1 } }",
            "fn f() -> D => Int { for p in D => ATTR 1 }",
            "fn f() -> Int { rec dp: ATTR D => Int = match p in D { | D => 1 }; 1 }",
        ] {
            assert_syntax_error(
                &format!("{base}{}", invalid.replace("ATTR", attr)),
                "#[schedule(...)] and #[tile(...)] attributes are only valid on `rec` recurrence tables",
            );
        }
    }
}

#[test]
fn duplicate_attributes_are_rejected_even_across_rec_and_match() {
    let schedule = "#[schedule(wave2d[N])]";
    let tile = "#[tile(2,2)]";
    let layout = "#[layout(packed)]";
    for (attr, message) in [
        (schedule, "duplicate schedule attribute"),
        (tile, "duplicate tile attribute"),
        (layout, "duplicate layout attribute"),
    ] {
        assert_syntax_error(&scheduled_paths(&format!("{attr} {attr}"), ""), message);
        assert_syntax_error(&scheduled_paths(attr, attr), message);
    }
    let both = format!("{schedule} {tile}");
    for (leading, rhs) in [(both.as_str(), tile), (tile, both.as_str())] {
        assert_syntax_error(&scheduled_paths(leading, rhs), "duplicate tile attribute");
    }
    assert_syntax_error(
        &scheduled_paths(&both, schedule),
        "duplicate schedule attribute",
    );
}

#[test]
fn formatting_morphism_attributes_is_idempotent() {
    let source = r"dom Grid[N:Int]=[0..N]^2@Z^2;
aff swizzle[N:Int]:Grid->Grid=[i,j]->[j,i];
aff wave[N:Int]:Grid->[0..2*N,0..N]@Z^2=[i,j]->[i+j,i];
#[layout ( custom(swizzle [ N ] ) )]dom Tile[N:Int]=Grid;
fn f[N:Int](a:#[layout(custom(swizzle[N]))]Tile[N]=>Int)->#[layout(custom(swizzle[N]))]Tile[N]=>Int{
let b=#[layout(custom(swizzle[N]))]for p in Tile=>a[p];
#[layout(custom(swizzle[N]))]let v=b.at(swizzle[N]);
#[schedule (wave [N])]#[tile(4,4)]rec dp:Tile=>Int=match p in Tile{|Tile=>v[p]};
dp}";
    let expected = r"dom Grid[N: Int] = [0..N]^2 @ Z^2;
aff swizzle[N: Int]: Grid -> Grid = [i, j] -> [j, i];
aff wave[N: Int]: Grid -> [0..2 * N, 0..N] @ Z^2 = [i, j] -> [i + j, i];
#[layout(custom(swizzle[N]))]
dom Tile[N: Int] = Grid;
fn f[N: Int](a: #[layout(custom(swizzle[N]))] Tile[N] => Int) -> #[layout(custom(swizzle[N]))] Tile[N] => Int {
    let b = #[layout(custom(swizzle[N]))] for p in Tile => a[p];
    #[layout(custom(swizzle[N]))] let v = b.at(swizzle[N]);
    #[schedule(wave[N])] #[tile(4, 4)] rec dp: Tile => Int = match p in Tile {
        | Tile => v[p]
    };
    dp
}
";
    let formatted = format_source(source).unwrap();
    assert_eq!(formatted, expected);
    assert_eq!(format_source(&formatted).unwrap(), formatted);
    checked(&formatted);
}

#[test]
fn inline_coordinate_attributes_use_stage_one_parameters() {
    let source = r"
dom Grid[K:Int] = [0..K]^2 @ Z^2;
#[layout(custom([i,j] in Grid[N] -> [j,N-1-i] in Grid[N]))]
dom Rotated[N:Int] = Grid[N];
fn build[M:Int | M>=1]() -> Rotated[2*M] => Int {
    for [i,j] in Rotated[2*M] => i*10+j
}";
    let p = checked(source);
    let Ty::Table { layout, .. } = &p.function("build").unwrap().ret_ty else {
        panic!("missing table")
    };
    assert!(layout.mentions_param("M") && !layout.mentions_param("N"));
    let Value::Table(table) = run(&p, "build", &[2]) else {
        panic!("missing table")
    };
    assert_eq!(table.get(&[2, 3]), Some(&Value::Int(23)));

    let paths = scheduled_paths(
        "#[layout(custom([i,j] -> [i,j/4,(i+j)%4]))]",
        "#[schedule([i,j] -> [i+j,i])]",
    );
    let checked = checked_program(&paths);
    assert!(
        checked.rec_schedules[0]
            .1
            .at([0])
            .band_member_is_coincident(1)
    );
    assert_eq!(run(&checked.elaborated, "paths", &[4]), Value::Int(20));
    assert_syntax_error(
        &paths.replace("schedule([i,j]", "schedule([i,i]"),
        "duplicate coordinate name `i`",
    );
}
