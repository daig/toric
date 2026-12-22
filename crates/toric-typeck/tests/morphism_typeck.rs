use toric_geom::{
    AmbientSpace, BijectivityFailure, CoverageError, Dom, Lattice, MorphismFailure, Rat, RatMat,
    RatVec,
};
use toric_ir::{
    AffCoordMode, AffExpr, AffId, ArgDecl, BinaryOp, DomExpr, Expr, ExprKind, FuncDef,
    GeoPredicate, IndexExpr, LatticeId, LayoutHint, ParamAff, ParamConstraint, ParamDecl,
    ParamStaticAssert, PolyExpr, PresburgerExpr as E, Program, ScheduleHint, SpaceId, Span, Ty,
    UnaryOp, format_fiber_param, parse_fiber_param,
};
use toric_typeck::{
    AnalyticKind, CheckedProgram, TypeError, TypeErrorKind as K, TypeckOptions,
    build_param_context, check_program, extend_index_param_context, resolve_aff_expr,
    resolve_dom_expr,
};

const DECL: Span = Span::new(10, 35);
const USE: Span = Span::new(50, 60);

fn standard_lattice(p: &mut Program, dim: usize) -> LatticeId {
    let space = AmbientSpace::euclidean(dim);
    let id = p.add_space(format!("R{dim}"), space.clone());
    p.add_lattice(format!("Z{dim}"), id, Lattice::standard(space))
}

fn program() -> Program {
    let mut p = Program::new();
    for dim in 1..=2 {
        standard_lattice(&mut p, dim);
    }
    p
}

fn check(p: &Program) -> Result<CheckedProgram, Vec<TypeError>> {
    check_program(&isl::Context::new(), p, TypeckOptions::default())
}

fn error(p: &Program) -> TypeError {
    let mut errors = check(p).unwrap_err();
    assert_eq!(errors.len(), 1, "{errors:?}");
    errors.pop().unwrap()
}

fn cube(dim: usize, lo: i64, hi: ParamAff) -> DomExpr {
    DomExpr::PolyAtLattice {
        poly: PolyExpr::ParamBox {
            space: SpaceId(dim - 1),
            bounds: vec![(ParamAff::constant(lo), hi); dim],
            half_open: true,
        },
        lattice: LatticeId(dim - 1),
    }
}

fn line(lo: i64, hi: i64) -> DomExpr {
    cube(1, lo, ParamAff::constant(hi))
}

fn components(src: &DomExpr, dst: &DomExpr, outputs: Vec<E>) -> AffExpr {
    AffExpr::QuasiAffine {
        source: Box::new(src.clone()),
        target: Box::new(dst.clone()),
        param_names: vec![],
        outputs,
        mode: AffCoordMode::Component,
    }
}

fn shift(axis: usize, by: i64) -> E {
    E::Add(Box::new(E::Coord(axis)), Box::new(E::Const(by.into())))
}

fn reference(id: AffId, arg: ParamAff) -> AffExpr {
    AffExpr::Ref {
        id,
        param_args: vec![arg],
    }
}

fn image(aff: &AffExpr, dom: &DomExpr) -> DomExpr {
    DomExpr::Image {
        aff: Box::new(aff.clone()),
        dom: Box::new(dom.clone()),
    }
}

fn preimage(aff: &AffExpr, dom: &DomExpr) -> DomExpr {
    DomExpr::Preimage {
        aff: Box::new(aff.clone()),
        dom: Box::new(dom.clone()),
    }
}

fn function(name: &str, args: Vec<ArgDecl>, ret_ty: Ty, body: Expr) -> FuncDef {
    FuncDef {
        name: name.into(),
        params: vec![],
        param_constraints: vec![],
        geo_obligations: vec![],
        args,
        ret_ty,
        body,
        span: USE,
    }
}

fn table(dom: &DomExpr) -> Ty {
    Ty::Table {
        dom: dom.clone(),
        elem: Box::new(Ty::Int),
        layout: LayoutHint::Affine,
    }
}

fn read(name: &str, aff: AffExpr, dim: usize) -> Expr {
    Expr::new(ExprKind::AffIndex {
        table: Box::new(Expr::var(name)),
        aff: Box::new(aff),
        index: IndexExpr::var("p", dim),
    })
}

fn apply(aff: AffExpr, dim: usize) -> Expr {
    Expr::new(ExprKind::AffApply {
        aff: Box::new(aff),
        arg: IndexExpr::var("p", dim),
    })
}

#[test]
fn unused_definitions_enforce_source_and_target_contracts() {
    let mut p = program();
    let src = line(0, 2);
    let half = E::Scale(Rat::new(1, 2), Box::new(E::Coord(0)));
    p.add_aff(
        "half",
        vec![],
        src.clone(),
        src.clone(),
        components(&src, &src, vec![half]),
    );
    p.affs[0].span = DECL;
    let err = error(&p);
    assert_eq!(err.span, DECL);
    let K::MorphismInvalid {
        failure: MorphismFailure::NotTotalOrNonIntegral { missing_source },
    } = err.kind
    else {
        panic!("{err}")
    };
    assert_eq!(missing_source.lattice_coords, [1]);

    // The body is valid into its own target, but violates the declared one.
    p.affs[0].expr = components(&src, &line(0, 3), vec![shift(0, 1)]);
    let K::MorphismInvalid {
        failure:
            MorphismFailure::OutOfTarget {
                source,
                target_point,
            },
    } = error(&p).kind
    else {
        panic!("missing range witness")
    };
    assert_eq!(source.lattice_coords, [1]);
    assert_eq!(target_point.lattice_coords, [2]);

    p.affs[0].expr = AffExpr::Identity(Box::new(line(0, 1)));
    assert!(matches!(error(&p).kind, K::InvalidOperation(s) if s.contains("source domain")));
    p.affs[0].expr = AffExpr::Identity(Box::new(src));
    check(&p).unwrap();
}

#[test]
fn duplicate_affs_and_parameters_point_to_redeclarations() {
    let mut p = program();
    for _ in 0..2 {
        p.add_aff(
            "same",
            vec![],
            line(0, 2),
            line(0, 2),
            AffExpr::Identity(Box::new(line(0, 2))),
        );
    }
    p.affs[1].span = DECL;
    p.affs[1].params = vec![
        ParamDecl::new("n"),
        ParamDecl {
            name: "n".into(),
            span: USE,
        },
    ];
    let errors = check(&p).unwrap_err();
    assert_eq!(errors.len(), 2);
    assert_eq!(errors[0].span, DECL);
    assert!(errors[0].to_string().contains("duplicate aff name"));
    assert_eq!(errors[1].span, USE);
    assert!(errors[1].to_string().contains("duplicate parameter name"));
}

#[test]
fn unused_piecewise_reports_overlap_and_gap() {
    let mut p = program();
    let all = line(0, 4);
    let id = AffExpr::Identity(Box::new(all.clone()));
    let pieces = |end| AffExpr::Piecewise {
        source: Box::new(all.clone()),
        target: Box::new(all.clone()),
        arms: vec![(line(0, end), id.clone()), (line(2, 4), id.clone())],
    };
    p.add_aff("split", vec![], all.clone(), all.clone(), pieces(2));
    check(&p).unwrap();
    for (end, expected) in [
        (
            1,
            CoverageError::Uncovered {
                point: RatVec::from_ints(&[1]),
            },
        ),
        (
            3,
            CoverageError::Overlap {
                first_piece: 0,
                second_piece: 1,
                point: RatVec::from_ints(&[2]),
            },
        ),
    ] {
        p.affs[0].expr = pieces(end);
        let K::MorphismInvalid {
            failure: MorphismFailure::InvalidPiecewisePartition { coverage, params },
        } = error(&p).kind
        else {
            panic!("missing partition witness")
        };
        assert_eq!(coverage, expected);
        assert_eq!(params, []);
    }
}

#[test]
fn recursive_morphism_through_an_image_is_rejected() {
    let mut p = program();
    let aff = AffExpr::Ref {
        id: AffId(0),
        param_args: vec![],
    };
    let src = image(&aff, &line(0, 2));
    p.add_aff(
        "loop",
        vec![],
        src.clone(),
        src.clone(),
        AffExpr::Identity(Box::new(src)),
    );
    assert!(matches!(error(&p).kind, K::InvalidOperation(s) if s.contains("recursive")));
}

fn wrap_east(p: &mut Program) -> AffId {
    let size = ParamAff::var("N");
    let all = cube(1, 0, size);
    let body = cube(1, 0, ParamAff::new(vec![("N".into(), 1)], -1));
    let last = DomExpr::Subtract(Box::new(all.clone()), Box::new(body.clone()));
    let wrap = AffExpr::QuasiAffine {
        source: Box::new(last.clone()),
        target: Box::new(all.clone()),
        param_names: vec!["N".into()],
        outputs: vec![E::Sub(
            Box::new(shift(0, 1)),
            Box::new(E::Param("N".into())),
        )],
        mode: AffCoordMode::Component,
    };
    let east = components(&body, &all, vec![shift(0, 1)]);
    p.add_aff_constrained(
        "wrap_east",
        vec![ParamDecl::new("N")],
        vec![ParamConstraint::ge("N", 2)],
        all.clone(),
        all.clone(),
        AffExpr::Piecewise {
            source: Box::new(all.clone()),
            target: Box::new(all),
            arms: vec![(body, east), (last, wrap)],
        },
    )
}

#[test]
fn public_resolver_scopes_endpoints_and_substitutes_outputs() {
    let mut p = program();
    let east = reference(wrap_east(&mut p), ParamAff::new(vec![("n".into(), 2)], 1));
    let ctx = isl::Context::new();
    let names = ["n".into()];
    let params = build_param_context(&ctx, &names, &[ParamConstraint::ge("n", 1)]).unwrap();
    let m = resolve_aff_expr(&ctx, &p, &east, &names, &params).unwrap();
    let expected = ctx
        .read_set("[n] -> { [x] : n >= 1 and 0 <= x <= 2*n }")
        .unwrap();
    for end in [m.source(), m.target()] {
        assert!(end.raw_coords().is_equal(&expected).unwrap());
    }
    assert_eq!(m.apply_lattice_point(&[3], &[5]).unwrap(), [6]);
    assert_eq!(m.apply_lattice_point(&[3], &[6]).unwrap(), [0]);
    let last = preimage(&east, &line(0, 1));
    let d = resolve_dom_expr(&ctx, &p, &last, &names, &params).unwrap();
    assert!(
        d.raw_coords()
            .is_equal(ctx.read_set("[n] -> { [2*n] : n >= 1 }").unwrap())
            .unwrap()
    );
}

#[test]
fn assertions_infer_constraints_through_morphisms_and_domains() {
    let mut p = program();
    let east = reference(wrap_east(&mut p), ParamAff::var("n"));
    let west = AffExpr::Inverse(Box::new(east.clone()));
    let first = line(0, 1);
    let last = preimage(&east, &first);
    for predicate in [
        GeoPredicate::AffBijective {
            aff: east.clone(),
            span: USE,
        },
        GeoPredicate::AffInjective {
            aff: AffExpr::Then(Box::new(east.clone()), Box::new(west.clone())),
            span: USE,
        },
        GeoPredicate::AffSurjective {
            aff: AffExpr::OntoImage(Box::new(AffExpr::Restrict {
                aff: Box::new(west),
                subdomain: Box::new(first.clone()),
            })),
            span: USE,
        },
        GeoPredicate::DomSubset {
            sub: image(&east, &last),
            sup: first,
            span: USE,
        },
        GeoPredicate::DomSubset {
            sub: fiber(east, ParamAff::constant(0)),
            sup: cube(1, 0, ParamAff::var("n")),
            span: USE,
        },
        GeoPredicate::DomDisjoint {
            lhs: last,
            rhs: line(0, 1),
            span: USE,
        },
    ] {
        p.add_param_static_assert(ParamStaticAssert {
            params: vec![ParamDecl::new("n")],
            param_constraints: vec![],
            predicate,
            span: DECL,
        });
    }
    check(&p).unwrap();
    p.param_static_asserts[0]
        .param_constraints
        .push(ParamConstraint::ge("n", 1));
    let err = error(&p);
    assert_eq!(err.span, USE);
    assert!(
        matches!(err.kind, K::PreconditionFailed { counterexample, .. }
        if counterexample == [("n".into(), "1".into())])
    );
}

#[test]
fn west_precondition_is_refined_at_the_use_site() {
    let mut p = program();
    let src = line(1, 3);
    let dst = cube(1, 0, ParamAff::var("N"));
    let west = p.add_aff_constrained(
        "west",
        vec![ParamDecl::new("N")],
        vec![ParamConstraint::ge("N", 2)],
        src.clone(),
        dst.clone(),
        components(&src, &dst, vec![shift(0, -1)]),
    );
    p.affs[west.0].span = DECL;
    let lookup = read("t", reference(west, ParamAff::var("n")), 1);
    let mut f = function(
        "f",
        vec![
            ArgDecl::new("p", Ty::Index(src)),
            ArgDecl::new("t", table(&cube(1, 0, ParamAff::var("n")))),
        ],
        Ty::Int,
        lookup.clone(),
    );
    f.params = vec![ParamDecl::new("n")];
    f.param_constraints = vec![ParamConstraint::ge("n", 1)];
    p.add_function(f);
    let err = error(&p);
    assert_eq!(err.secondary[0].span, DECL);
    assert!(
        matches!(err.kind, K::PreconditionFailed { target, counterexample, .. }
        if target == "west" && counterexample == [("n".into(), "1".into())])
    );
    p.functions[0].body = Expr::new(ExprKind::If {
        cond: Box::new(Expr::binary(BinaryOp::Ge, Expr::param("n"), Expr::int(2))),
        then_br: Box::new(lookup),
        else_br: Box::new(Expr::int(0)),
    });
    check(&p).unwrap();
}

#[test]
fn collision_and_uncovered_witnesses_use_the_declared_codomain() {
    let mut p = program();
    let two = line(0, 2);
    let singleton = line(0, 1);
    let constant = components(&two, &singleton, vec![E::Const(Rat::zero())]);
    let embed = AffExpr::WithTarget {
        aff: Box::new(AffExpr::Identity(Box::new(singleton))),
        target: Box::new(two),
    };
    p.add_static_assert(GeoPredicate::AffSurjective {
        aff: constant.clone(),
        span: USE,
    });
    p.add_static_assert(GeoPredicate::AffInjective {
        aff: embed.clone(),
        span: USE,
    });
    check(&p).unwrap();
    for pred in [
        GeoPredicate::AffInjective {
            aff: constant.clone(),
            span: USE,
        },
        GeoPredicate::AffBijective {
            aff: constant,
            span: USE,
        },
    ] {
        p.static_asserts = vec![pred];
        let err = error(&p);
        assert_eq!(err.span, USE);
        let K::MorphismNotBijective {
            failure: BijectivityFailure::NotInjective(collision),
        } = err.kind
        else {
            panic!("{err}")
        };
        assert_eq!(collision.first_source.lattice_coords, [0]);
        assert_eq!(collision.second_source.lattice_coords, [1]);
        assert_eq!(collision.target_point.lattice_coords, [0]);
    }
    for pred in [
        GeoPredicate::AffSurjective {
            aff: embed.clone(),
            span: USE,
        },
        GeoPredicate::AffBijective {
            aff: embed.clone(),
            span: USE,
        },
        GeoPredicate::AffBijective {
            aff: AffExpr::Inverse(Box::new(embed.clone())),
            span: USE,
        },
    ] {
        p.static_asserts = vec![pred];
        let K::MorphismNotBijective {
            failure: BijectivityFailure::NotSurjective { uncovered_target },
        } = error(&p).kind
        else {
            panic!("missing coverage witness")
        };
        assert_eq!(uncovered_target.lattice_coords, [1]);
    }
    p.static_asserts = vec![GeoPredicate::AffBijective {
        aff: AffExpr::Inverse(Box::new(AffExpr::OntoImage(Box::new(embed)))),
        span: USE,
    }];
    check(&p).unwrap();
}

#[test]
fn calls_instantiate_affine_arguments_in_obligations_and_signatures() {
    let mut p = program();
    let east = reference(wrap_east(&mut p), ParamAff::var("M"));
    let first = line(0, 1);
    let last = preimage(&east, &first);
    let reached = image(&east, &last);
    let restricted = AffExpr::Restrict {
        aff: Box::new(east.clone()),
        subdomain: Box::new(last.clone()),
    };
    let mut rotate = function(
        "rotate",
        vec![ArgDecl::new("p", Ty::Index(last))],
        Ty::Index(reached.clone()),
        apply(AffExpr::OntoImage(Box::new(restricted)), 1),
    );
    rotate.params = vec![ParamDecl::new("M")];
    rotate.param_constraints = vec![ParamConstraint::ge("M", 2)];
    rotate.geo_obligations = vec![
        GeoPredicate::AffBijective {
            aff: east.clone(),
            span: USE,
        },
        GeoPredicate::AffInjective {
            aff: east.clone(),
            span: USE,
        },
        GeoPredicate::AffSurjective {
            aff: AffExpr::Inverse(Box::new(east)),
            span: USE,
        },
        GeoPredicate::DomSubset {
            sub: reached,
            sup: first.clone(),
            span: USE,
        },
    ];
    p.add_function(rotate);
    let size = ParamAff::new(vec![("n".into(), 2)], 1);
    let caller_last = DomExpr::Subtract(
        Box::new(cube(1, 0, size.clone())),
        Box::new(cube(1, 0, ParamAff::new(vec![("n".into(), 2)], 0))),
    );
    let mut caller = function(
        "caller",
        vec![ArgDecl::new("q", Ty::Index(caller_last))],
        Ty::Index(first),
        Expr::new(ExprKind::Call {
            func: "rotate".into(),
            param_args: vec![size],
            args: vec![Expr::var("q")],
        }),
    );
    caller.params = vec![ParamDecl::new("n")];
    caller.param_constraints = vec![ParamConstraint::ge("n", 1)];
    p.add_function(caller);
    check(&p).unwrap();
    p.functions[1].args[0].ty = Ty::Index(line(0, 1));
    assert!(
        matches!(error(&p).kind, K::IndexOutOfBounds { witness_coords: Some(w), .. } if w == [0])
    );
}

#[test]
fn stencil_halo_and_preimage_partition() {
    let mut p = program();
    let tile = cube(2, 0, ParamAff::constant(3));
    let grid = cube(2, 0, ParamAff::constant(4));
    let north = components(&tile, &grid, vec![E::Coord(0), shift(1, 1)]);
    let east = components(&tile, &grid, vec![shift(0, 1), E::Coord(1)]);
    let neighbors = DomExpr::Union(
        Box::new(image(&north, &tile)),
        Box::new(image(&east, &tile)),
    );
    let halo = DomExpr::Subtract(Box::new(neighbors), Box::new(tile.clone()));
    let edge = preimage(&north, &halo);
    let rest = preimage(&north, &tile);
    p.add_static_assert(GeoPredicate::DomSubset {
        sub: halo.clone(),
        sup: grid,
        span: USE,
    });
    p.add_static_assert(GeoPredicate::DomDisjoint {
        lhs: halo.clone(),
        rhs: tile.clone(),
        span: USE,
    });
    p.add_static_assert(GeoPredicate::DomPartition {
        target: tile,
        pieces: vec![edge.clone(), rest],
        span: USE,
    });
    p.add_function(function(
        "halo",
        vec![],
        table(&halo),
        Expr::new(ExprKind::TableFor {
            var: "q".into(),
            dom: halo,
            body: Box::new(Expr::new(ExprKind::Card(edge))),
            layout: LayoutHint::Affine,
        }),
    ));
    check(&p).unwrap();
}

#[test]
fn index_coercion_and_semantic_equality() {
    let mut p = program();
    let grid = line(0, 4);
    let inside = line(1, 4);
    let shifted = components(&line(0, 3), &grid, vec![shift(0, 1)]);
    let equivalent = image(&shifted, &line(0, 3));
    p.add_function(function(
        "widen",
        vec![
            ArgDecl::new("a", Ty::Index(inside.clone())),
            ArgDecl::new("b", Ty::Index(equivalent)),
            ArgDecl::new("flag", Ty::Bool),
        ],
        Ty::Index(grid.clone()),
        Expr::new(ExprKind::If {
            cond: Box::new(Expr::var("flag")),
            then_br: Box::new(Expr::var("a")),
            else_br: Box::new(Expr::var("b")),
        }),
    ));
    check(&p).unwrap();
    p.functions[0].ret_ty = Ty::Index(inside);
    p.functions[0].args[0].ty = Ty::Index(grid);
    p.functions[0].body = Expr::var("a");
    assert!(
        matches!(error(&p).kind, K::IndexOutOfBounds { witness_coords: Some(w), .. } if w == [0])
    );
    p.functions[0].ret_ty = Ty::Index(cube(2, 0, ParamAff::constant(4)));
    assert!(matches!(error(&p).kind, K::TypeMismatch { .. }));
}

#[test]
fn apply_binds_a_checked_index_and_rejects_invalid_sources() {
    let mut p = program();
    let interior = line(1, 4);
    let grid = line(0, 4);
    let west = components(&interior, &grid, vec![shift(0, -1)]);
    let body = Expr::new(ExprKind::Let {
        name: "q".into(),
        ty: None,
        value: Box::new(apply(west, 1)),
        body: Box::new(Expr::new(ExprKind::Index {
            table: Box::new(Expr::var("t")),
            index: IndexExpr::var("q", 1),
        })),
    });
    p.add_function(function(
        "f",
        vec![
            ArgDecl::new("p", Ty::Index(interior)),
            ArgDecl::new("t", table(&grid)),
        ],
        Ty::Int,
        body,
    ));
    check(&p).unwrap();
    // The declared codomain also contains 3, but q only visits 0, 1, 2.
    p.functions[0].args[1].ty = table(&line(0, 3));
    check(&p).unwrap();
    p.functions[0].args[0].ty = Ty::Index(grid);
    assert!(
        matches!(error(&p).kind, K::IndexOutOfBounds { witness_coords: Some(w), .. } if w == [0])
    );
}

fn lookup(src: DomExpr, dst: &DomExpr, aff: AffExpr, dim: usize) -> FuncDef {
    function(
        "lookup",
        vec![
            ArgDecl::new("p", Ty::Index(src)),
            ArgDecl::new("t", table(dst)),
        ],
        Ty::Int,
        read("t", aff, dim),
    )
}

#[test]
fn mapped_access_checks_the_actual_range_in_both_dimensions() {
    let mut p = program();
    let flat = line(0, 9);
    let grid = cube(2, 0, ParamAff::constant(3));
    let tile = components(
        &flat,
        &grid,
        vec![
            E::Div(Box::new(E::Coord(0)), 3),
            E::Mod(Box::new(E::Coord(0)), 3),
        ],
    );
    p.add_function(lookup(flat, &grid, tile, 1));
    check(&p).unwrap();

    let diagonal = components(
        &grid,
        &line(0, 5),
        vec![E::Add(Box::new(E::Coord(0)), Box::new(E::Coord(1)))],
    );
    // The subdomain reaches only the first three diagonal numbers.
    p.functions[0] = lookup(cube(2, 0, ParamAff::constant(2)), &line(0, 3), diagonal, 2);
    check(&p).unwrap();
    p.functions[0].args[1].ty = table(&line(0, 2));
    assert!(
        matches!(error(&p).kind, K::IndexOutOfBounds { witness_coords: Some(w), message }
        if w == [2] && message.contains("mapped index"))
    );
}

#[test]
fn mapped_reads_distinguish_component_and_ambient_coordinates() {
    let mut p = program();
    let coarse_id = p.add_lattice(
        "L2",
        SpaceId(1),
        Lattice::from_int_cols(AmbientSpace::euclidean(2), &[&[2, 0], &[0, 2]]).unwrap(),
    );
    let grid = cube(2, 0, ParamAff::constant(4));
    let small = cube(2, 0, ParamAff::constant(2));
    let coarse = DomExpr::Sublattice {
        dom: Box::new(grid.clone()),
        sublattice: coarse_id,
    };
    let expand = components(&small, &coarse, vec![E::Coord(0), E::Coord(1)]);
    p.add_function(lookup(small, &coarse, expand, 2));
    check(&p).unwrap();
    p.functions[0].args[1].ty = table(&grid);
    assert!(matches!(error(&p).kind, K::InvalidOperation(s) if s.contains("target lattice")));

    let include = AffExpr::QuasiAffine {
        source: Box::new(coarse.clone()),
        target: Box::new(grid.clone()),
        param_names: vec![],
        outputs: vec![E::Coord(0), E::Coord(1)],
        mode: AffCoordMode::Ambient,
    };
    p.functions[0] = lookup(coarse, &grid, include, 2);
    check(&p).unwrap();
    p.functions[0].args[1].ty = table(&cube(2, 0, ParamAff::constant(2)));
    assert!(
        matches!(error(&p).kind, K::IndexOutOfBounds { witness_coords: Some(w), .. } if w.contains(&2))
    );
    p.functions[0].args[0].ty = Ty::Index(grid.clone());
    p.functions[0].args[1].ty = table(&grid);
    assert!(
        matches!(error(&p).kind, K::IndexOutOfBounds { message, .. } if message.contains("lattice"))
    );
}

#[test]
fn recurrence_uses_mapped_producers_and_projects_nested_indices() {
    let mut p = program();
    let grid = cube(2, 0, ParamAff::var("N"));
    let inside = cube(2, 1, ParamAff::var("N"));
    let boundary = DomExpr::Subtract(Box::new(grid.clone()), Box::new(inside.clone()));
    let mut neighbor = |name, outputs| {
        let id = p.add_aff_constrained(
            name,
            vec![ParamDecl::new("N")],
            vec![ParamConstraint::ge("N", 3)],
            inside.clone(),
            grid.clone(),
            components(&inside, &grid, outputs),
        );
        read("dp", reference(id, ParamAff::var("N")), 2)
    };
    let west = neighbor("west", vec![shift(0, -1), E::Coord(1)]);
    let south = neighbor("south", vec![E::Coord(0), shift(1, -1)]);
    // There is one index block on each side of the two-dimensional consumer.
    let update = Expr::new(ExprKind::Sum {
        var: "inner".into(),
        dom: line(0, 1),
        body: Box::new(Expr::binary(BinaryOp::Add, west, south)),
    });
    let mut f = function(
        "wavefront",
        vec![ArgDecl::new("outer", Ty::Index(line(0, 2)))],
        table(&grid),
        Expr::new(ExprKind::RecTable {
            name: "dp".into(),
            elem_ty: Box::new(Ty::Int),
            var: "p".into(),
            dom: Box::new(grid),
            arms: vec![(boundary, Expr::int(1)), (inside, update)],
            layout: LayoutHint::Affine,
            schedule_hint: None,
        }),
    );
    f.params = vec![ParamDecl::new("N")];
    f.param_constraints = vec![ParamConstraint::ge("N", 3)];
    p.add_function(f);
    let checked = check(&p).unwrap();
    assert_eq!(checked.rec_schedules.len(), 1);
    assert_eq!(checked.rec_schedules[0].0, "dp");

    // Dropping either dependence would admit a schedule increasing on just one axis.
    for row in [[1, 0], [0, 1], [-1, -1], [1, 1]] {
        let ExprKind::RecTable { schedule_hint, .. } = &mut p.functions[0].body.kind else {
            unreachable!()
        };
        *schedule_hint = Some(toric_ir::ScheduleHint::Affine(
            toric_geom::RatMat::from_int_rows(&[&row]).unwrap(),
        ));
        if row == [1, 1] {
            check(&p).unwrap();
        } else {
            assert!(matches!(error(&p).kind, K::RecurrenceCycle { .. }));
        }
    }
}

#[test]
fn let_bound_predecessor_preserves_causality() {
    let mut p = program();
    let grid = line(0, 5);
    let inside = line(1, 5);
    let step = |offset| {
        Expr::new(ExprKind::Let {
            name: "q".into(),
            ty: Some(Ty::Index(grid.clone())),
            value: Box::new(apply(components(&inside, &grid, vec![shift(0, offset)]), 1)),
            body: Box::new(Expr::new(ExprKind::Index {
                table: Box::new(Expr::var("dp")),
                index: IndexExpr::var("q", 1),
            })),
        })
    };
    p.add_function(function(
        "prefix",
        vec![],
        table(&grid),
        Expr::new(ExprKind::RecTable {
            name: "dp".into(),
            elem_ty: Box::new(Ty::Int),
            var: "p".into(),
            dom: Box::new(grid.clone()),
            arms: vec![(line(0, 1), Expr::int(1)), (inside.clone(), step(-1))],
            layout: LayoutHint::Affine,
            schedule_hint: None,
        }),
    ));
    assert_eq!(check(&p).unwrap().rec_schedules.len(), 1);
    let ExprKind::RecTable { arms, .. } = &mut p.functions[0].body.kind else {
        unreachable!()
    };
    arms[1].1 = step(0);
    assert!(matches!(error(&p).kind, K::RecurrenceCycle { .. }));
}

#[test]
fn mapped_two_cycle_is_rejected() {
    let mut p = program();
    let pair = line(0, 2);
    let swap = components(
        &pair,
        &pair,
        vec![E::Sub(
            Box::new(E::Const(Rat::one())),
            Box::new(E::Coord(0)),
        )],
    );
    p.add_function(function(
        "cycle",
        vec![],
        table(&pair),
        Expr::new(ExprKind::RecTable {
            name: "dp".into(),
            elem_ty: Box::new(Ty::Int),
            var: "p".into(),
            dom: Box::new(pair.clone()),
            arms: vec![(pair, read("dp", swap, 1))],
            layout: LayoutHint::Affine,
            schedule_hint: None,
        }),
    ));
    assert!(
        matches!(error(&p).kind, K::RecurrenceCycle { table, message }
        if table == "dp" && !message.contains("self dependence"))
    );
}

#[test]
fn excessive_morphism_depth_returns_a_diagnostic() {
    let p = program();
    let ctx = isl::Context::new();
    let params = build_param_context(&ctx, &[], &[]).unwrap();
    let mut nested = AffExpr::Identity(Box::new(line(0, 2)));
    for _ in 0..257 {
        nested = AffExpr::Inverse(Box::new(nested));
    }
    let err = resolve_aff_expr(&ctx, &p, &nested, &[], &params).unwrap_err();
    assert!(matches!(err.kind, K::InvalidOperation(s) if s.contains("recursive")));
}

#[test]
fn apply_instantiates_a_symbolic_dilation_in_the_target() {
    let mut p = program();
    let dst = DomExpr::PolyAtLattice {
        poly: PolyExpr::DilateParam {
            poly: Box::new(PolyExpr::BoxHalfOpen {
                space: SpaceId(0),
                bounds: vec![(Rat::zero(), Rat::one())],
            }),
            param: "N".into(),
        },
        lattice: LatticeId(0),
    };
    let src = line(0, 1);
    let id = p.add_aff_constrained(
        "embed",
        vec![ParamDecl::new("N")],
        vec![ParamConstraint::ge("N", 1)],
        src.clone(),
        dst,
        AffExpr::Identity(Box::new(src.clone())),
    );
    let size = ParamAff::new(vec![("n".into(), 2)], 1);
    let mut f = function(
        "f",
        vec![ArgDecl::new("p", Ty::Index(src))],
        Ty::Index(cube(1, 0, size.clone())),
        apply(reference(id, size), 1),
    );
    f.params = vec![ParamDecl::new("n")];
    f.param_constraints = vec![ParamConstraint::ge("n", 1)];
    p.add_function(f);
    check(&p).unwrap();
}

fn fiber(aff: AffExpr, point: ParamAff) -> DomExpr {
    DomExpr::Fiber {
        aff: Box::new(aff),
        point: vec![point],
    }
}

fn double() -> AffExpr {
    components(
        &line(0, 4),
        &line(0, 8),
        vec![E::Scale(2.into(), Box::new(E::Coord(0)))],
    )
}

#[test]
fn index_parameter_context_preserves_constraints_and_coordinate_order() {
    let ctx = isl::Context::new();
    let names = ["M".into(), "N".into()];
    let context = ctx.read_set("[M,N] -> { [] : M >= 2 and N > M }").unwrap();
    for (coords, params, expected) in [
        (
            "[N] -> { [] : N <= 5 }",
            vec![],
            "[M,N] -> { [] : 2 <= M < N <= 5 }",
        ),
        (
            "[N] -> { [u] : 0 <= u < N }",
            vec!["a".into()],
            "[M,N,a] -> { [] : 2 <= M < N and 0 <= a < N }",
        ),
        (
            "[N] -> { [u,v] : 0 <= u < v < N }",
            vec!["a".into(), "b".into()],
            "[M,N,a,b] -> { [] : 2 <= M < N and 0 <= a < b < N }",
        ),
    ] {
        let dom = Dom::from_lattice_coords(
            Lattice::standard(AmbientSpace::euclidean(params.len())),
            vec!["N".into()],
            ctx.read_set(coords).unwrap(),
        )
        .unwrap();
        let extended = extend_index_param_context(&context, &names, &dom, &params).unwrap();
        let expected = ctx.read_set(expected).unwrap();
        assert!(extended.space().is_proper_set());
        assert_eq!(extended.set_space().n_set(), 0);
        assert!(extended.space().has_equal_params(expected.space()));
        assert!(extended.is_equal(expected).unwrap());
    }
}

#[test]
fn index_parameter_context_validates_dimensions_and_names() {
    let ctx = isl::Context::new();
    let dom = Dom::universe(&ctx, Lattice::standard(AmbientSpace::euclidean(2)));
    let context = ctx.read_set("[N] -> { [] }").unwrap();
    let names = ["N".into()];
    let valid = ["x".into(), "y".into()];
    for params in [
        vec!["x".into()],
        vec!["x".into(), "x".into()],
        vec!["N".into(), "y".into()],
        vec!["x".into(), String::new()],
    ] {
        assert!(extend_index_param_context(&context, &names, &dom, &params).is_err());
    }
    assert!(extend_index_param_context(&context, &[], &dom, &valid).is_err());
    let nonempty_tuple = ctx.read_set("[N] -> { [x] }").unwrap();
    assert!(extend_index_param_context(&nonempty_tuple, &names, &dom, &valid).is_err());
    let foreign = isl::Context::new().read_set("[N] -> { [] }").unwrap();
    assert!(extend_index_param_context(&foreign, &names, &dom, &valid).is_err());
    let unnamed = isl::Set::universe(ctx.set_space(1, 0));
    assert!(extend_index_param_context(&unnamed, &names, &dom, &valid).is_err());
}

#[test]
fn stage_one_addition_fiber_is_the_exact_diagonal_slice() {
    let mut p = program();
    let square = cube(2, 0, ParamAff::var("N"));
    let sums = cube(1, 0, ParamAff::new(vec![("N".into(), 2)], 0));
    let add = p.add_aff_constrained(
        "add",
        vec![ParamDecl::new("N")],
        vec![ParamConstraint::ge("N", 1)],
        square.clone(),
        sums.clone(),
        components(
            &square,
            &sums,
            vec![E::Add(Box::new(E::Coord(0)), Box::new(E::Coord(1)))],
        ),
    );
    let slice = fiber(reference(add, ParamAff::var("N")), ParamAff::var("k"));
    let mut f = function(
        "count",
        vec![],
        Ty::Int,
        Expr::new(ExprKind::Card(slice.clone())),
    );
    f.params = vec![ParamDecl::new("N"), ParamDecl::new("k")];
    f.param_constraints = vec![
        ParamConstraint::ge("N", 3),
        ParamConstraint::ge("k", 0),
        ParamConstraint::le("k", 4),
    ];
    let ctx = isl::Context::new();
    let names = ["N".into(), "k".into()];
    let params = build_param_context(&ctx, &names, &f.param_constraints).unwrap();
    let d = resolve_dom_expr(&ctx, &p, &slice, &names, &params).unwrap();
    let expected = ctx
        .read_set(
            "[N,k] -> { [u,v] : N >= 3 and 0 <= k <= 4 and 0 <= u < N and 0 <= v < N and u+v=k }",
        )
        .unwrap();
    assert!(d.raw_coords().is_equal(expected).unwrap());
    p.add_function(f);
    check(&p).unwrap();
}

#[test]
fn fiber_checks_declared_target_and_samples_the_offending_point() {
    let mut p = program();
    let odd = fiber(double(), ParamAff::constant(3));
    let ctx = isl::Context::new();
    let params = build_param_context(&ctx, &[], &[]).unwrap();
    let empty = resolve_dom_expr(&ctx, &p, &odd, &[], &params).unwrap();
    assert_eq!(empty.count_val().unwrap().to_i64(), Some(0));
    p.add_function(function(
        "odd",
        vec![],
        Ty::Int,
        Expr::new(ExprKind::Card(odd)),
    ));
    check(&p).unwrap();

    let f = &mut p.functions[0];
    f.params = vec![ParamDecl::new("k")];
    f.param_constraints = vec![ParamConstraint::ge("k", 0), ParamConstraint::le("k", 4)];
    f.body = Expr::with_span(
        ExprKind::Card(fiber(double(), ParamAff::new(vec![("k".into(), 2)], 1))),
        USE,
    );
    let err = error(&p);
    assert_eq!(err.span, USE);
    assert!(
        matches!(err.kind, K::IndexOutOfBounds { witness_coords: Some(w), message }
        if w == [9] && message == "fiber point outside morphism target domain at k=4")
    );
    let wrong_dim = DomExpr::Fiber {
        aff: Box::new(double()),
        point: vec![],
    };
    let err = resolve_dom_expr(&ctx, &p, &wrong_dim, &[], &params).unwrap_err();
    assert!(matches!(err.kind, K::InvalidOperation(_)));
}

#[test]
fn calls_substitute_fiber_points_and_reject_unrepresentable_coefficients() {
    let mut p = program();
    let id = AffExpr::Identity(Box::new(DomExpr::Universe(LatticeId(0))));
    let point = fiber(id, ParamAff::new(vec![("k".into(), 2)], 1));
    let mut f = function(
        "at_k",
        vec![ArgDecl::new("i", Ty::Index(point.clone()))],
        Ty::Index(point),
        Expr::var("i"),
    );
    f.params = vec![ParamDecl::new("k")];
    p.add_function(f);
    let call = |scale| {
        Expr::new(ExprKind::Call {
            func: "at_k".into(),
            param_args: vec![ParamAff::new(vec![("n".into(), scale)], 1)],
            args: vec![Expr::var("j")],
        })
    };
    let mut caller = function(
        "caller",
        vec![ArgDecl::new("j", Ty::Index(line(11, 12)))],
        Ty::Index(line(11, 12)),
        call(2),
    );
    caller.params = vec![ParamDecl::new("n")];
    caller.param_constraints = vec![ParamConstraint::ge("n", 2), ParamConstraint::le("n", 2)];
    p.add_function(caller);
    check(&p).unwrap();
    p.functions[1].body = call(i64::MAX);
    assert!(matches!(error(&p).kind, K::InvalidOperation(s) if s.contains("Int range")));
}

fn promoted(index: &str, dom: &DomExpr, body: Expr) -> Expr {
    Expr::new(ExprKind::WithIndexParams {
        index: index.into(),
        dom: Box::new(dom.clone()),
        param_names: vec![format_fiber_param(index, 0, 0)],
        body: Box::new(body),
    })
}

fn at_index(aff: AffExpr, index: &str) -> DomExpr {
    fiber(aff, ParamAff::var(format_fiber_param(index, 0, 0)))
}

fn coord(var: &str) -> Expr {
    Expr::new(ExprKind::LatticeCoord {
        var: var.into(),
        axis: 0,
    })
}

fn index(table: Expr, var: &str) -> Expr {
    Expr::new(ExprKind::Index {
        table: Box::new(table),
        index: IndexExpr::var(var, 1),
    })
}

fn sum(var: &str, dom: DomExpr, body: Expr) -> Expr {
    Expr::new(ExprKind::Sum {
        var: var.into(),
        dom,
        body: Box::new(body),
    })
}

fn table_for(var: &str, dom: &DomExpr, body: Expr) -> Expr {
    Expr::new(ExprKind::TableFor {
        var: var.into(),
        dom: dom.clone(),
        body: Box::new(body),
        layout: LayoutHint::Affine,
    })
}

#[test]
fn promoted_coordinates_correlate_fiber_and_outer_index() {
    let mut p = program();
    let grid = cube(2, 0, ParamAff::constant(4));
    let zero = cube(2, 0, ParamAff::constant(1));
    let params = [0, 1].map(|i| format_fiber_param("y", 1, i));
    let slice = DomExpr::Fiber {
        aff: Box::new(AffExpr::Identity(Box::new(grid.clone()))),
        point: params.iter().map(ParamAff::var).collect(),
    };
    let mut difference = IndexExpr::var("x", 2);
    difference.var_terms.push((
        "y".into(),
        RatMat::from_int_rows(&[&[-1, 0], &[0, -1]]).unwrap(),
    ));
    let lookup = Expr::new(ExprKind::Index {
        table: Box::new(Expr::var("t")),
        index: difference,
    });
    let body = Expr::new(ExprKind::WithIndexParams {
        index: "y".into(),
        dom: Box::new(grid.clone()),
        param_names: params.to_vec(),
        body: Box::new(sum("x", slice, lookup)),
    });
    p.add_function(function(
        "delta",
        vec![
            ArgDecl::new("t", table(&zero)),
            ArgDecl::new("y", Ty::Index(grid)),
        ],
        Ty::Int,
        body,
    ));
    check(&p).unwrap();
    p.functions[0].args[0].ty = table(&cube(2, 1, ParamAff::constant(2)));
    assert!(
        matches!(error(&p).kind, K::IndexOutOfBounds { witness_coords: Some(w), .. } if w == [0,0])
    );
}

#[test]
fn promotion_uses_the_match_arm_domain() {
    let mut p = program();
    let grid = line(0, 5);
    let inside = line(1, 5);
    let slice = at_index(AffExpr::Identity(Box::new(inside.clone())), "y");
    let count = promoted("y", &grid, Expr::new(ExprKind::Card(slice)));
    p.add_function(function(
        "interior",
        vec![],
        table(&grid),
        Expr::new(ExprKind::TableMatch {
            var: "y".into(),
            dom: grid,
            arms: vec![(line(0, 1), Expr::int(0)), (inside.clone(), count)],
            layout: LayoutHint::Affine,
        }),
    ));
    let checked = check(&p).unwrap();
    let ExprKind::TableMatch { arms, .. } = &checked.elaborated.functions[0].body.kind else {
        panic!("expected match")
    };
    assert!(matches!(&arms[1].1.kind, ExprKind::WithIndexParams { dom, .. } if **dom == inside));
}

#[test]
fn promotion_rejects_non_indices_and_shadowing() {
    let mut p = program();
    let coset = p.add_coset("trivial", LatticeId(0), LatticeId(0));
    let dom = line(0, 4);
    p.add_function(function(
        "bad",
        vec![ArgDecl::new("y", Ty::Int)],
        Ty::Int,
        promoted("y", &dom, Expr::int(0)),
    ));
    for ty in [Ty::Int, Ty::Coset(coset)] {
        p.functions[0].args[0].ty = ty;
        assert!(matches!(error(&p).kind, K::InvalidOperation(s) if s.contains("index variable")));
    }
    p.functions[0].args[0].ty = Ty::Index(dom);
    p.functions[0].params.push(ParamDecl::new("N"));
    for params in [vec!["y".into()], vec!["N".into()], vec![]] {
        let ExprKind::WithIndexParams { param_names, .. } = &mut p.functions[0].body.kind else {
            unreachable!()
        };
        *param_names = params;
        assert!(matches!(error(&p).kind, K::InvalidOperation(_)));
    }
}

#[test]
fn promoted_coordinates_and_aliases_feed_both_closed_sum_plans() {
    let mut p = program();
    let dom = line(0, 4);
    let slice = at_index(AffExpr::Identity(Box::new(dom.clone())), "y");
    let closed = |body| {
        Expr::new(ExprKind::ClosedSum {
            var: "x".into(),
            dom: slice.clone(),
            body: Box::new(body),
        })
    };
    let poly = |y| closed(Expr::binary(BinaryOp::Mul, coord("x"), y));
    let wave = |y| {
        closed(Expr::unary(
            UnaryOp::ExpI,
            Expr::unary(
                UnaryOp::IntToFloat,
                Expr::binary(BinaryOp::Add, coord("x"), y),
            ),
        ))
    };
    let body = Expr::new(ExprKind::Let {
        name: "alias".into(),
        ty: None,
        value: Box::new(Expr::var("y")),
        body: Box::new(Expr::new(ExprKind::Tuple(vec![
            poly(coord("y")),
            wave(coord("alias")),
        ]))),
    });
    p.add_function(function(
        "plans",
        vec![ArgDecl::new("y", Ty::Index(dom.clone()))],
        Ty::Tuple(vec![Ty::Int, Ty::Complex]),
        promoted("y", &dom, body),
    ));
    let checked = check(&p).unwrap();
    assert_eq!(checked.closed_sums.len(), 2);
    assert!(matches!(
        checked.closed_sums[0].kind,
        AnalyticKind::Polynomial(_)
    ));
    assert!(matches!(
        checked.closed_sums[1].kind,
        AnalyticKind::Oscillatory(_)
    ));
    let ExprKind::WithIndexParams {
        body, param_names, ..
    } = &checked.elaborated.functions[0].body.kind
    else {
        panic!("missing promotion")
    };
    let ExprKind::Let { body, .. } = &body.kind else {
        panic!("missing alias")
    };
    let y = Expr::param(&param_names[0]);
    assert_eq!(body.kind, ExprKind::Tuple(vec![poly(y.clone()), wave(y)]));
}

#[test]
fn nested_promotions_restore_the_outer_binding() {
    let mut p = program();
    let dom = line(0, 3);
    let mut inner = promoted("y", &dom, coord("y"));
    let ExprKind::WithIndexParams { param_names, .. } = &mut inner.kind else {
        unreachable!()
    };
    let inner_name = format_fiber_param("y", 1, 0);
    param_names[0].clone_from(&inner_name);
    let outer = promoted("y", &dom, Expr::binary(BinaryOp::Add, inner, coord("y")));
    p.add_function(function(
        "nested",
        vec![ArgDecl::new("y", Ty::Index(dom))],
        Ty::Int,
        Expr::binary(BinaryOp::Add, outer, coord("y")),
    ));
    let checked = check(&p).unwrap();
    let ExprKind::Binary(_, outer, original) = &checked.elaborated.functions[0].body.kind else {
        unreachable!()
    };
    assert_eq!(**original, coord("y"));
    let ExprKind::WithIndexParams {
        body, param_names, ..
    } = &outer.kind
    else {
        unreachable!()
    };
    let ExprKind::Binary(_, inner, restored) = &body.kind else {
        unreachable!()
    };
    assert_eq!(**restored, Expr::param(&param_names[0]));
    assert!(
        matches!(&inner.kind, ExprKind::WithIndexParams { body, .. } if **body == Expr::param(inner_name))
    );
}

#[test]
fn fiber_table_may_be_used_locally_but_cannot_escape() {
    let mut p = program();
    let target = line(0, 8);
    let slice = at_index(double(), "y");
    let tmp = table_for("x", &slice, coord("x"));
    let local = Expr::new(ExprKind::Let {
        name: "tmp".into(),
        ty: None,
        value: Box::new(tmp.clone()),
        body: Box::new(sum("x", slice, index(Expr::var("tmp"), "x"))),
    });
    p.add_function(function(
        "local",
        vec![],
        table(&target),
        table_for("y", &target, promoted("y", &target, local)),
    ));
    check(&p).unwrap();
    p.functions[0].body = table_for("y", &target, promoted("y", &target, tmp));
    assert!(matches!(error(&p).kind, K::InvalidOperation(s)
        if s.contains("fiber-dependent type") && s.contains("cannot escape promoted index `y`")));
}

fn recurrence(grid: &DomExpr, step: DomExpr, update: Expr) -> FuncDef {
    function(
        "prefix",
        vec![],
        table(grid),
        Expr::new(ExprKind::RecTable {
            name: "dp".into(),
            elem_ty: Box::new(Ty::Int),
            var: "p".into(),
            dom: Box::new(grid.clone()),
            arms: vec![(line(0, 1), Expr::int(1)), (step, update)],
            layout: LayoutHint::Affine,
            schedule_hint: None,
        }),
    )
}

#[test]
fn fiber_recurrence_projects_local_parameters_and_checks_causality() {
    let mut p = program();
    let grid = cube(1, 0, ParamAff::var("N"));
    let step = cube(1, 1, ParamAff::var("N"));
    let producers = cube(1, 0, ParamAff::new(vec![("N".into(), 1)], -1));
    let pred = components(&producers, &step, vec![shift(0, 1)]);
    let update = |aff| {
        Expr::new(ExprKind::LetParam {
            name: "local".into(),
            value: Box::new(Expr::int(1)),
            body: Box::new(promoted(
                "p",
                &grid,
                sum("q", at_index(aff, "p"), index(Expr::var("dp"), "q")),
            )),
        })
    };
    let mut f = recurrence(&grid, step.clone(), update(pred));
    f.params = vec![ParamDecl::new("N")];
    f.param_constraints = vec![ParamConstraint::ge("N", 2)];
    p.add_function(f);
    let checked = check(&p).unwrap();
    assert_eq!(checked.rec_schedules.len(), 1);
    let map = checked.rec_schedules[0].1.map().unwrap();
    let schedule = map.entries().next().unwrap();
    assert_eq!(schedule.map_space().n_param(), 1);
    let ExprKind::RecTable { arms, .. } = &mut p.functions[0].body.kind else {
        unreachable!()
    };
    arms[1].1 = update(AffExpr::Identity(Box::new(step)));
    assert!(matches!(error(&p).kind, K::RecurrenceCycle { table, .. } if table == "dp"));
}

fn pullback(table: Expr, aff: AffExpr) -> Expr {
    Expr::new(ExprKind::Pullback {
        table: Box::new(table),
        aff: Box::new(aff),
    })
}

fn push_add(table: Expr, aff: AffExpr) -> Expr {
    Expr::new(ExprKind::PushAdd {
        table: Box::new(table),
        aff: Box::new(aff),
        layout: LayoutHint::Affine,
    })
}

#[test]
fn indexed_pullback_is_a_direct_recurrence_read() {
    let mut p = program();
    let grid = line(0, 5);
    let step = line(1, 5);
    let west = components(&step, &grid, vec![shift(0, -1)]);
    let update = index(pullback(Expr::var("dp"), west.clone()), "p");
    p.add_function(recurrence(&grid, step, update));
    let checked = check(&p).unwrap();
    assert_eq!(checked.rec_schedules.len(), 1);
    let ExprKind::RecTable { arms, .. } = &checked.elaborated.functions[0].body.kind else {
        panic!("missing recurrence")
    };
    assert_eq!(arms[1].1, read("dp", west, 1));
}

#[test]
fn nested_pullbacks_compose_from_the_index_towards_the_table() {
    let mut p = program();
    let f = components(&line(3, 5), &line(6, 8), vec![shift(0, 3)]);
    let g = components(&line(1, 3), &line(3, 5), vec![shift(0, 2)]);
    let h = components(&line(0, 2), &line(1, 3), vec![shift(0, 1)]);
    let view = pullback(pullback(Expr::var("t"), f.clone()), g.clone());
    let access = Expr::new(ExprKind::AffIndex {
        table: Box::new(view.clone()),
        aff: Box::new(h.clone()),
        index: IndexExpr::var("p", 1),
    });
    let arg = ArgDecl::new("t", table(&line(6, 8)));
    p.add_function(function(
        "lookup",
        vec![arg.clone(), ArgDecl::new("p", Ty::Index(line(0, 2)))],
        Ty::Int,
        access,
    ));
    p.add_function(function("view", vec![arg], table(&line(1, 3)), view));
    let checked = check(&p).unwrap();
    let then = |a, b| AffExpr::Then(Box::new(a), Box::new(b));
    assert_eq!(
        checked.elaborated.functions[0].body,
        read("t", then(then(h, g.clone()), f.clone()), 1)
    );
    let ExprKind::TableFor { var, dom, body, .. } = &checked.elaborated.functions[1].body.kind
    else {
        panic!("expected a single materialized view")
    };
    assert_eq!(*dom, line(1, 3));
    assert_eq!(
        body.kind,
        ExprKind::AffIndex {
            table: Box::new(Expr::var("t")),
            aff: Box::new(then(g, f)),
            index: IndexExpr::var(var, 1),
        }
    );
}

fn packed_line(p: &mut Program, hi: i64) -> DomExpr {
    let id = p.add_dom_with_layout(
        "packed",
        LatticeId(0),
        vec![],
        vec![],
        line(0, hi),
        LayoutHint::Packed,
    );
    DomExpr::Ref {
        id,
        param_args: vec![],
    }
}

#[test]
fn materialized_pullback_checks_the_image_and_inherits_source_layout() {
    let mut p = program();
    let src = packed_line(&mut p, 3);
    let shift = components(&src, &line(0, 5), vec![shift(0, 1)]);
    p.add_function(function(
        "view",
        vec![ArgDecl::new("t", table(&line(1, 4)))],
        table(&src),
        pullback(Expr::var("t"), shift.clone()),
    ));
    let checked = check(&p).unwrap();
    let ExprKind::TableFor {
        var,
        dom,
        body,
        layout,
    } = &checked.elaborated.functions[0].body.kind
    else {
        panic!("missing pullback comprehension")
    };
    assert_eq!(*dom, src);
    assert_eq!(*layout, LayoutHint::Packed);
    assert_eq!(
        body.kind,
        ExprKind::AffIndex {
            table: Box::new(Expr::var("t")),
            aff: Box::new(shift),
            index: IndexExpr::var(var, 1),
        }
    );
    p.functions[0].args[0].ty = table(&line(1, 3));
    assert!(
        matches!(error(&p).kind, K::IndexOutOfBounds { witness_coords: Some(w), message }
        if w == [3] && message.contains("mapped index"))
    );
}

#[test]
fn materialization_coerces_let_bodies_and_checks_source_once() {
    let mut p = program();
    let dom = line(0, 4);
    let id = AffExpr::Identity(Box::new(dom.clone()));
    let make_t = table_for(
        "i",
        &dom,
        Expr::new(ExprKind::ClosedSum {
            var: "j".into(),
            dom: line(0, 2),
            body: Box::new(coord("j")),
        }),
    );
    p.add_function(function("make_t", vec![], table(&dom), make_t.clone()));
    let call = Expr::new(ExprKind::Call {
        func: "make_t".into(),
        param_args: vec![],
        args: vec![],
    });
    let expected = Ty::Table {
        dom: dom.clone(),
        elem: Box::new(Ty::Float),
        layout: LayoutHint::Packed,
    };
    for (name, body) in [
        ("pull_call", pullback(call.clone(), id.clone())),
        ("push_call", push_add(call, id.clone())),
        ("pull_inline", pullback(make_t.clone(), id.clone())),
        ("push_inline", push_add(make_t, id)),
    ] {
        p.add_function(function(name, vec![], expected.clone(), body));
    }
    let checked = check(&p).unwrap();
    // One analysis in make_t and one for each inlined comprehension.
    assert_eq!(checked.closed_sums.len(), 3);
    assert_eq!(check(&checked.elaborated).unwrap().closed_sums.len(), 3);
    for f in &checked.elaborated.functions[1..] {
        let ExprKind::Let {
            ty: Some(ty),
            value,
            body,
            ..
        } = &f.body.kind
        else {
            panic!("expected a single evaluation of the table")
        };
        assert_eq!(*ty, table(&dom));
        assert!(matches!(
            value.kind,
            ExprKind::Call { .. } | ExprKind::TableFor { .. }
        ));
        let ExprKind::TableFor { layout, body, .. } = &body.kind else {
            panic!("missing result table")
        };
        assert_eq!(*layout, LayoutHint::Packed);
        assert!(matches!(body.kind, ExprKind::Unary(UnaryOp::IntToFloat, _)));
    }
}

#[test]
fn push_add_folds_many_sources_and_zero_fills_empty_fibers() {
    let mut p = program();
    let target = packed_line(&mut p, 2);
    let src = line(0, 4);
    let fold = components(&src, &target, vec![E::Mod(Box::new(E::Coord(0)), 2)]);
    let cases = [
        ("fold", target, fold, LayoutHint::Packed, vec![2, 2]),
        (
            "sparse",
            line(0, 8),
            double(),
            LayoutHint::Affine,
            vec![1, 0, 1, 0, 1, 0, 1, 0],
        ),
    ];
    for (name, dst, aff, _, _) in &cases {
        p.add_function(function(
            name,
            vec![ArgDecl::new("t", table(&src))],
            table(dst),
            push_add(Expr::var("t"), aff.clone()),
        ));
    }
    let checked = check(&p).unwrap();
    let ctx = isl::Context::new();
    let empty = build_param_context(&ctx, &[], &[]).unwrap();
    for (f, (_, dst, aff, expected_layout, counts)) in
        checked.elaborated.functions.iter().zip(cases)
    {
        let ExprKind::TableFor {
            var: y,
            dom,
            layout,
            body,
        } = &f.body.kind
        else {
            panic!("missing push_add table")
        };
        assert_eq!(*dom, dst);
        assert_eq!(*layout, expected_layout);
        let ExprKind::WithIndexParams {
            index: promoted_var,
            dom,
            param_names,
            body,
        } = &body.kind
        else {
            panic!("missing promoted output")
        };
        assert_eq!(promoted_var, y);
        assert_eq!(**dom, dst);
        assert_eq!(param_names.len(), 1);
        let (var, _, axis) = parse_fiber_param(&param_names[0]).unwrap();
        assert_eq!((var, axis), (y.as_str(), 0));
        let ExprKind::Sum {
            var: x,
            dom: slice,
            body,
        } = &body.kind
        else {
            panic!("missing fiber sum")
        };
        assert_eq!(*slice, fiber(aff, ParamAff::var(&param_names[0])));
        assert_eq!(**body, index(Expr::var("t"), x));

        let target = resolve_dom_expr(&ctx, &p, &dst, &[], &empty).unwrap();
        let params = extend_index_param_context(&empty, &[], &target, param_names).unwrap();
        let resolved = resolve_dom_expr(&ctx, &p, slice, param_names, &params).unwrap();
        for (i, count) in counts.into_iter().enumerate() {
            let d = resolved.fix_param(0, i as i64).unwrap();
            assert_eq!(d.count_val().unwrap().to_i64(), Some(count));
        }
    }
}

#[test]
fn push_add_rejects_out_of_bounds_and_non_numeric_sources() {
    let mut p = program();
    p.add_function(function(
        "scatter",
        vec![ArgDecl::new("t", table(&line(0, 3)))],
        table(&line(0, 8)),
        push_add(Expr::var("t"), double()),
    ));
    assert!(
        matches!(error(&p).kind, K::IndexOutOfBounds { witness_coords: Some(w), message }
        if w == [3] && message.contains("source exceeds table domain"))
    );
    p.functions[0].args[0].ty = Ty::Table {
        dom: line(0, 4),
        elem: Box::new(Ty::Bool),
        layout: LayoutHint::Affine,
    };
    assert!(
        matches!(error(&p).kind, K::InvalidOperation(s) if s == "push_add requires a numeric table")
    );
}

#[test]
fn unbounded_endpoints_are_rejected_only_when_materialized() {
    let mut p = program();
    let all = DomExpr::Universe(LatticeId(0));
    let src = line(0, 4);
    let constant = components(&all, &src, vec![E::Const(0.into())]);
    let view = pullback(Expr::var("t"), constant);
    p.add_function(function(
        "view",
        vec![
            ArgDecl::new("t", table(&src)),
            ArgDecl::new("p", Ty::Index(src.clone())),
        ],
        Ty::Int,
        index(view.clone(), "p"),
    ));
    check(&p).unwrap();
    p.functions[0].ret_ty = table(&all);
    p.functions[0].body = view;
    assert!(matches!(error(&p).kind, K::InvalidOperation(s) if s.contains("bounded source")));
    let include = components(&src, &all, vec![E::Coord(0)]);
    p.functions[0].body = push_add(Expr::var("t"), include);
    assert!(
        matches!(error(&p).kind, K::InvalidOperation(s) if s.contains("target domain must be bounded"))
    );
}

#[test]
fn push_add_to_a_zero_dimensional_target_sums_the_entire_source() {
    let mut p = program();
    let point = DomExpr::Universe(standard_lattice(&mut p, 0));
    let src = line(0, 4);
    let collapse = components(&src, &point, vec![]);
    let slice = DomExpr::Fiber {
        aff: Box::new(collapse.clone()),
        point: vec![],
    };
    let ctx = isl::Context::new();
    let context = build_param_context(&ctx, &[], &[]).unwrap();
    let all = resolve_dom_expr(&ctx, &p, &slice, &[], &context).unwrap();
    assert_eq!(all.count_val().unwrap().to_i64(), Some(4));
    p.add_function(function(
        "collapse",
        vec![ArgDecl::new("t", table(&src))],
        table(&point),
        push_add(Expr::var("t"), collapse),
    ));
    check(&p).unwrap();
}

#[test]
fn coset_table_coercion_reaches_the_comprehension_through_nested_lets() {
    let mut p = program();
    let coset = p.add_coset("trivial", LatticeId(0), LatticeId(0));
    let mut body = Expr::new(ExprKind::CosetFor {
        var: "g".into(),
        coset,
        body: Box::new(Expr::binary(BinaryOp::Add, Expr::var("a"), Expr::var("b"))),
    });
    for name in ["b", "a"] {
        body = Expr::new(ExprKind::Let {
            name: name.into(),
            ty: None,
            value: Box::new(Expr::int(1)),
            body: Box::new(body),
        });
    }
    let ty = Ty::CosetTable {
        coset,
        elem: Box::new(Ty::Float),
    };
    p.add_function(function("widen", vec![], ty, body));
    let checked = check(&p).unwrap();
    let mut result = &checked.elaborated.functions[0].body;
    while let ExprKind::Let { body, .. } = &result.kind {
        result = body;
    }
    let ExprKind::CosetFor { body, .. } = &result.kind else {
        panic!("missing coset table")
    };
    assert!(matches!(body.kind, ExprKind::Unary(UnaryOp::IntToFloat, _)));
}

fn custom_table(dom: &DomExpr, aff: AffExpr) -> Ty {
    Ty::Table {
        dom: dom.clone(),
        elem: Box::new(Ty::Int),
        layout: LayoutHint::CustomAff(Box::new(aff)),
    }
}

fn layout_program(dom: &DomExpr, aff: AffExpr) -> Program {
    let mut p = program();
    p.add_function(function(
        "store",
        vec![],
        custom_table(dom, aff),
        table_for("p", dom, Expr::int(0)),
    ));
    p
}

fn swizzle(grid: &DomExpr, stride: i64) -> AffExpr {
    let col = E::Scale(stride.into(), Box::new(E::Coord(1)));
    let bank = E::Mod(Box::new(E::Add(Box::new(col), Box::new(E::Coord(0)))), 8);
    components(grid, grid, vec![E::Coord(0), bank])
}

#[test]
fn tiled_and_swizzled_layouts_are_injective_on_the_table() {
    let grid = cube(2, 0, ParamAff::constant(8));
    let mut p = program();
    let storage = DomExpr::Universe(standard_lattice(&mut p, 4));
    let tiled = components(
        &grid,
        &storage,
        vec![
            E::Div(Box::new(E::Coord(0)), 4),
            E::Div(Box::new(E::Coord(1)), 4),
            E::Mod(Box::new(E::Coord(0)), 4),
            E::Mod(Box::new(E::Coord(1)), 4),
        ],
    );
    p.add_function(function(
        "tiled",
        vec![],
        custom_table(&grid, tiled),
        table_for("p", &grid, Expr::int(1)),
    ));
    check(&p).unwrap();
    check(&layout_program(&grid, swizzle(&grid, 1))).unwrap();

    // The stride-two map only collides for columns four apart.
    let small = cube(2, 0, ParamAff::constant(4));
    check(&layout_program(&small, swizzle(&grid, 2))).unwrap();
    let K::NonInjectiveLayout { message } = error(&layout_program(&grid, swizzle(&grid, 2))).kind
    else {
        panic!("missing collision")
    };
    let (sources, target) = message.split_once(" both map to ").unwrap();
    assert!(
        (0..8).any(|r| (0..4).any(|c| {
            sources.contains(&format!("lattice [{r}, {c}]"))
                && sources.contains(&format!("lattice [{r}, {}]", c + 4))
                && target.starts_with(&format!("lattice [{r}, {}]", (2 * c + r) % 8))
        })),
        "{message}"
    );
}

#[test]
fn custom_layout_checks_lattice_coverage_and_storage_bounds() {
    let grid = line(0, 5);
    let identity = |dom| AffExpr::Identity(Box::new(dom));
    let p = layout_program(&grid, identity(line(0, 4)));
    assert!(
        matches!(error(&p).kind, K::IndexOutOfBounds { witness_coords: Some(w), message }
        if w == [4] && message.contains("table domain exceeds custom layout morphism source"))
    );
    let p = layout_program(&grid, identity(DomExpr::Universe(LatticeId(1))));
    assert!(matches!(error(&p).kind, K::InvalidOperation(s) if s.contains("source lattice")));
    let all = DomExpr::Universe(LatticeId(0));
    check(&layout_program(&grid, identity(all.clone()))).unwrap();
    let p = layout_program(&all, identity(all.clone()));
    assert!(
        matches!(error(&p).kind, K::InvalidOperation(s) if s.contains("unbounded physical storage"))
    );
}

#[test]
fn unused_domain_checks_default_layout_at_declaration() {
    let mut p = program();
    let dom = cube(1, 0, ParamAff::var("N"));
    let collapse = components(&dom, &line(0, 1), vec![E::Const(Rat::zero())]);
    let id = p.add_dom_with_layout(
        "unused",
        LatticeId(0),
        vec![ParamDecl::new("N")],
        vec![ParamConstraint::ge("N", 2)],
        dom,
        LayoutHint::CustomAff(Box::new(collapse)),
    );
    p.doms[id.0].span = DECL;
    let err = error(&p);
    assert_eq!(err.span, DECL);
    assert!(matches!(err.kind, K::NonInjectiveLayout { message }
        if message.contains("both map to lattice [0]") && message.contains("at N=")));
}

#[test]
fn domain_defaults_and_call_signatures_instantiate_custom_layouts() {
    let mut p = program();
    let layout = reference(wrap_east(&mut p), ParamAff::var("N"));
    let dom = cube(1, 0, ParamAff::var("N"));
    let params = vec![ParamDecl::new("N")];
    let constraints = vec![ParamConstraint::ge("N", 2)];
    let id = p.add_dom_with_layout(
        "Tile",
        LatticeId(0),
        params.clone(),
        constraints.clone(),
        dom.clone(),
        LayoutHint::CustomAff(Box::new(layout.clone())),
    );
    let ty = custom_table(&dom, layout);
    let mut identity = function(
        "foo",
        vec![ArgDecl::new("t", ty.clone())],
        ty,
        Expr::var("t"),
    );
    identity.params = params;
    identity.param_constraints = constraints;
    p.add_function(identity);

    for (factor, offset) in [(1, 0), (2, 0), (2, 1)] {
        let size = ParamAff::new(vec![("M".into(), factor)], offset);
        let tile = DomExpr::Ref {
            id,
            param_args: vec![size.clone()],
        };
        let view = pullback(Expr::var("t"), AffExpr::Identity(Box::new(tile.clone())));
        let call = Expr::new(ExprKind::Call {
            func: "foo".into(),
            param_args: vec![size],
            args: vec![table_for("p", &tile, Expr::int(0))],
        });
        let mut caller = function(
            "caller",
            vec![ArgDecl::new("t", table(&tile))],
            Ty::Tuple(vec![table(&tile), table(&tile)]),
            Expr::new(ExprKind::Tuple(vec![view, call])),
        );
        caller.params = vec![ParamDecl::new("M")];
        caller.param_constraints = vec![ParamConstraint::ge("M", 2)];
        p.add_function(caller);
        let checked = check(&p).unwrap();
        let ExprKind::Tuple(items) = &checked.elaborated.functions[1].body.kind else {
            panic!("missing caller result")
        };
        let ExprKind::Call { args, .. } = &items[1].kind else {
            panic!("missing call")
        };
        let ctx = isl::Context::new();
        let names = ["M".into()];
        let context = build_param_context(&ctx, &names, &[ParamConstraint::ge("M", 2)]).unwrap();
        for expr in [&items[0], &args[0]] {
            let ExprKind::TableFor {
                layout: LayoutHint::CustomAff(aff),
                ..
            } = &expr.kind
            else {
                panic!("missing instantiated layout")
            };
            assert!(aff.mentions_param("M") && !aff.mentions_param("N"));
            let m = resolve_aff_expr(&ctx, &p, aff, &names, &context).unwrap();
            let last = factor * 3 + offset - 1;
            assert_eq!(m.apply_lattice_point(&[3], &[last]).unwrap(), [0]);
        }
        p.functions.pop();
    }
}

fn scheduled_table(dom: DomExpr, arms: Vec<(DomExpr, Expr)>, hint: ScheduleHint) -> Program {
    let mut p = program();
    p.add_function(function(
        "solve",
        vec![],
        table(&dom),
        Expr::new(ExprKind::RecTable {
            name: "dp".into(),
            elem_ty: Box::new(Ty::Int),
            var: "p".into(),
            dom: Box::new(dom),
            arms,
            layout: LayoutHint::Affine,
            schedule_hint: Some(hint),
        }),
    ));
    p
}

fn grid_recurrence(side: i64, both_axes: bool, hint: ScheduleHint) -> Program {
    let grid = cube(2, 0, ParamAff::constant(side));
    let interior = cube(2, 1, ParamAff::constant(side));
    let boundary = DomExpr::Subtract(Box::new(grid.clone()), Box::new(interior.clone()));
    let neighbor = |offset: &[i64]| {
        Expr::new(ExprKind::Index {
            table: Box::new(Expr::var("dp")),
            index: IndexExpr::shifted("p", RatVec::from_ints(offset)),
        })
    };
    let mut update = neighbor(&[-1, 0]);
    if both_axes {
        update = Expr::binary(BinaryOp::Add, update, neighbor(&[0, -1]));
    }
    scheduled_table(
        grid,
        vec![(boundary, Expr::int(1)), (interior, update)],
        hint,
    )
}

fn morph_schedule(outputs: Vec<E>, tile: Option<Vec<usize>>) -> ScheduleHint {
    let source = DomExpr::Universe(LatticeId(1));
    let target = DomExpr::Universe(LatticeId(outputs.len() - 1));
    ScheduleHint::Morph {
        aff: Box::new(components(&source, &target, outputs)),
        tile,
    }
}

fn wave_time() -> E {
    E::Add(Box::new(E::Coord(0)), Box::new(E::Coord(1)))
}

fn stored_schedule(p: &Program) -> isl::Schedule {
    let mut checked = check(p).unwrap();
    assert_eq!(checked.rec_schedules.len(), 1);
    let (name, schedule) = checked.rec_schedules.pop().unwrap();
    assert_eq!(name, "dp");
    schedule
}

fn assert_band(band: &isl::ScheduleNode, permutable: bool, coincident: &[bool]) {
    assert_eq!(band.kind(), isl::ScheduleNodeKind::Band);
    assert_eq!(band.band_is_permutable(), permutable);
    assert_eq!(band.band_n_member(), coincident.len());
    for (pos, &expected) in coincident.iter().enumerate() {
        assert_eq!(
            band.band_member_is_coincident(pos),
            expected,
            "member {pos}"
        );
    }
}

fn assert_grid_schedule(schedule: &isl::Schedule, outputs: &str) {
    let expected = schedule
        .ctx()
        .read_map(&format!(
            "{{ [i,j] -> [{outputs}] : 0 <= i < 8 and 0 <= j < 8 }}"
        ))
        .unwrap();
    let map = schedule.map().unwrap().entries().next().unwrap();
    assert!(map.is_equal(expected).unwrap(), "{map}");
}

#[test]
fn wavefront_schedules_preserve_time_and_parallel_antidiagonals() {
    let time = morph_schedule(vec![wave_time()], None);
    let schedule = stored_schedule(&grid_recurrence(8, true, time));
    assert_grid_schedule(&schedule, "i+j");
    assert_band(&schedule.at([0]), true, &[false]);

    let wave = morph_schedule(vec![wave_time(), E::Coord(0)], None);
    let schedule = stored_schedule(&grid_recurrence(8, true, wave));
    assert_grid_schedule(&schedule, "i+j, i");
    assert_band(&schedule.at([0]), true, &[false, true]);
}

#[test]
fn tiled_schedules_recompute_coincidence_across_both_bands() {
    // A step can cross an i tile boundary without leaving the i+j tile.
    let wave = morph_schedule(vec![wave_time(), E::Coord(0)], Some(vec![4, 4]));
    let schedule = stored_schedule(&grid_recurrence(8, true, wave));
    assert_grid_schedule(
        &schedule,
        "4*floor((i+j)/4), 4*floor(i/4), (i+j) % 4, i % 4",
    );
    assert_band(&schedule.at([0]), true, &[false, false]);
    assert_band(&schedule.at([0, 0]), true, &[false, true]);
    assert_eq!(schedule.at([0, 0, 0]).kind(), isl::ScheduleNodeKind::Leaf);

    let columns = morph_schedule(vec![E::Coord(0), E::Coord(1)], Some(vec![4, 4]));
    let schedule = stored_schedule(&grid_recurrence(8, false, columns));
    assert_band(&schedule.at([0]), true, &[false, true]);
    assert_band(&schedule.at([0, 0]), true, &[false, true]);
}

#[test]
fn noncausal_schedule_reports_the_violated_edge_and_both_timestamps() {
    let hint = morph_schedule(vec![E::Coord(1), E::Neg(Box::new(E::Coord(0)))], None);
    let K::RecurrenceCycle { table, message } = error(&grid_recurrence(2, true, hint)).kind else {
        panic!("missing causality witness")
    };
    assert_eq!(table, "dp");
    assert!(
        message.contains(
            "violates dependence [0, 1] -> [1, 1] (schedule [1, 0] is not strictly before [1, -1])"
        ),
        "{message}"
    );
}

#[test]
fn schedule_timestamps_use_the_sampled_parameters() {
    let difference = E::Sub(Box::new(E::Coord(0)), Box::new(E::Coord(1)));
    let shifted = E::Add(Box::new(E::Param("N".into())), Box::new(difference));
    let mut p = grid_recurrence(2, true, morph_schedule(vec![shifted], None));
    p.functions[0].params = vec![ParamDecl::new("N")];
    p.functions[0].param_constraints = vec![ParamConstraint::ge("N", 2)];
    let K::RecurrenceCycle { table, message } = error(&p).kind else {
        panic!("missing causality witness")
    };
    assert_eq!(table, "dp");
    let (_, value) = message.rsplit_once(" at N=").unwrap();
    let n: i64 = value.parse().unwrap();
    assert!(n >= 2);
    assert!(
        message.contains(&format!(
            "violates dependence [1, 0] -> [1, 1] (schedule [{}] is not strictly before [{n}])",
            n + 1
        )),
        "{message}"
    );
}

#[test]
fn quasi_affine_schedule_preserves_quotient_and_remainder() {
    let times = vec![
        E::Div(Box::new(E::Coord(0)), 4),
        E::Mod(Box::new(E::Coord(0)), 4),
    ];
    let schedule = stored_schedule(&grid_recurrence(8, false, morph_schedule(times, None)));
    assert_grid_schedule(&schedule, "floor(i/4), i % 4");
    // The remainder decreases when the quotient advances. Within a block,
    // consecutive points still depend on their immediate predecessors.
    assert_band(&schedule.at([0]), false, &[false, false]);
}

#[test]
fn negative_step_only_prevents_tiling_a_causal_schedule() {
    let outputs = vec![wave_time(), E::Neg(Box::new(E::Coord(0)))];
    let hint = morph_schedule(outputs.clone(), None);
    let schedule = stored_schedule(&grid_recurrence(8, true, hint));
    assert_grid_schedule(&schedule, "i+j, -i");
    assert_band(&schedule.at([0]), false, &[false, true]);

    let hint = morph_schedule(outputs, Some(vec![4, 4]));
    let K::RecurrenceCycle { table, message } = error(&grid_recurrence(2, true, hint)).kind else {
        panic!("missing tiling witness")
    };
    assert_eq!(table, "dp");
    assert!(
        message.contains(
            "is not tilable: dependence [0, 1] -> [1, 1] has negative step in schedule dimension 1"
        ),
        "{message}"
    );
}

#[test]
fn affine_and_automatic_schedules_store_the_final_bands() {
    let matrix = RatMat::from_rows(vec![vec![Rat::new(1, 2), Rat::one()]]).unwrap();
    let affine = grid_recurrence(8, true, ScheduleHint::Affine(matrix));
    let schedule = stored_schedule(&affine);
    assert_grid_schedule(&schedule, "i+2*j");
    assert_band(&schedule.at([0]), true, &[false]);

    let skew = RatMat::from_int_rows(&[&[1, 1], &[-1, 0]]).unwrap();
    let schedule = stored_schedule(&grid_recurrence(8, true, ScheduleHint::Affine(skew)));
    assert_grid_schedule(&schedule, "i+j, -i");
    assert_band(&schedule.at([0]), false, &[false, true]);

    let tiled = grid_recurrence(8, true, ScheduleHint::Tile(vec![4, 4]));
    let schedule = stored_schedule(&tiled);
    assert_band(&schedule.at([0]), true, &[false, false]);
    assert_band(&schedule.at([0, 0]), true, &[false, false]);
    let unmatched = grid_recurrence(8, true, ScheduleHint::Tile(vec![4]));
    let schedule = stored_schedule(&unmatched);
    assert_eq!(schedule.at([0, 0]).kind(), isl::ScheduleNodeKind::Leaf);
}

#[test]
fn empty_recurrences_still_validate_schedule_hints() {
    let empty = |hint| scheduled_table(DomExpr::Empty(LatticeId(1)), vec![], hint);
    let mut invalid_sizes = vec![vec![], vec![0]];
    if i64::try_from(usize::MAX).is_err() {
        invalid_sizes.push(vec![usize::MAX]);
    }
    for sizes in invalid_sizes {
        for hint in [
            ScheduleHint::Tile(sizes.clone()),
            morph_schedule(vec![wave_time()], Some(sizes)),
        ] {
            assert!(matches!(error(&empty(hint)).kind, K::InvalidOperation(s)
                if s == "tile sizes must be positive integers"));
        }
    }
    let mismatch = morph_schedule(vec![wave_time()], Some(vec![4, 4]));
    assert!(
        matches!(error(&empty(mismatch)).kind, K::InvalidOperation(s)
        if s == "tile arity 2 does not match schedule dimension 1")
    );
    let wrong_lattice = ScheduleHint::Morph {
        aff: Box::new(AffExpr::Identity(Box::new(line(0, 2)))),
        tile: None,
    };
    assert!(
        matches!(error(&empty(wrong_lattice)).kind, K::InvalidOperation(s)
        if s.contains("schedule morphism source lattice"))
    );
    let wrong_shape = ScheduleHint::Affine(RatMat::identity(1));
    assert!(
        matches!(error(&empty(wrong_shape)).kind, K::InvalidOperation(s)
        if s.contains("dimension mismatch"))
    );
    let hint = morph_schedule(vec![wave_time()], Some(vec![4]));
    let schedule = stored_schedule(&empty(hint));
    assert!(schedule.domain().is_empty().unwrap());
    assert_eq!(schedule.at([0]).kind(), isl::ScheduleNodeKind::Leaf);
}

#[test]
fn schedule_morphism_requires_coverage_of_the_recurrence() {
    let hint = ScheduleHint::Morph {
        aff: Box::new(AffExpr::Identity(Box::new(line(0, 4)))),
        tile: None,
    };
    let grid = line(0, 5);
    let p = scheduled_table(grid.clone(), vec![(grid, Expr::int(0))], hint);
    assert!(
        matches!(error(&p).kind, K::IndexOutOfBounds { witness_coords: Some(w), message }
        if w == [4] && message.contains("recurrence domain exceeds schedule morphism source"))
    );
}

#[test]
fn zero_dimensional_schedules_are_valid_exactly_without_dependences() {
    let grid = cube(2, 0, ParamAff::constant(2));
    for hint in [
        ScheduleHint::Affine(RatMat::zeros(0, 2)),
        ScheduleHint::Morph {
            aff: Box::new(components(&grid, &DomExpr::Universe(LatticeId(2)), vec![])),
            tile: None,
        },
    ] {
        let mut p = scheduled_table(
            grid.clone(),
            vec![(grid.clone(), Expr::int(1))],
            hint.clone(),
        );
        standard_lattice(&mut p, 0);
        let schedule = stored_schedule(&p);
        assert_eq!(schedule.at([0]).kind(), isl::ScheduleNodeKind::Leaf);
        let mut p = grid_recurrence(2, true, hint);
        standard_lattice(&mut p, 0);
        assert!(matches!(error(&p).kind, K::RecurrenceCycle { .. }));
    }
}
