use poly_geom::{
    AmbientSpace, BijectivityFailure, CoverageError, Lattice, MorphismFailure, Rat, RatVec,
};
use poly_ir::{
    AffCoordMode, AffExpr, AffId, ArgDecl, BinaryOp, DomExpr, Expr, ExprKind, FuncDef,
    GeoPredicate, IndexExpr, LatticeId, LayoutHint, ParamAff, ParamConstraint, ParamDecl,
    ParamStaticAssert, PolyExpr, PresburgerExpr as E, Program, SpaceId, Span, Ty,
};
use poly_typeck::{
    CheckedProgram, TypeError, TypeErrorKind as K, TypeckOptions, build_param_context,
    check_program, resolve_aff_expr, resolve_dom_expr,
};

const DECL: Span = Span::new(10, 35);
const USE: Span = Span::new(50, 60);

fn program() -> Program {
    let mut p = Program::new();
    for dim in 1..=2 {
        let space = AmbientSpace::euclidean(dim);
        let id = p.add_space(format!("R{dim}"), space.clone());
        p.add_lattice(format!("Z{dim}"), id, Lattice::standard(space));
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
        *schedule_hint = Some(poly_ir::ScheduleHint::Affine(
            poly_geom::RatMat::from_int_rows(&[&row]).unwrap(),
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
