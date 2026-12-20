use poly_geom::{AmbientSpace, Lattice, Rat, RatMat, RatVec};
use poly_ir::*;
use poly_typeck::{TypeErrorKind, TypeckOptions, check_program};

fn grid() -> (Program, DomExpr, DomExpr, DomExpr) {
    let mut p = Program::new();
    let space = p.add_space("R2", AmbientSpace::euclidean(2));
    let lattice = p.add_lattice("Z2", space, Lattice::standard(AmbientSpace::euclidean(2)));
    let domain = |lo| DomExpr::PolyAtLattice {
        poly: PolyExpr::ParamBox {
            space,
            bounds: vec![(ParamAff::constant(lo), ParamAff::var("N")); 2],
            half_open: true,
        },
        lattice,
    };
    let all = domain(0);
    let inside = domain(1);
    let boundary = DomExpr::Subtract(Box::new(all.clone()), Box::new(inside.clone()));
    (p, all, inside, boundary)
}
fn table(dom: DomExpr) -> Ty {
    Ty::Table {
        dom,
        elem: Box::new(Ty::Int),
        layout: LayoutHint::Affine,
    }
}
fn read(name: &str, offset: &[i64]) -> Expr {
    Expr::new(ExprKind::Index {
        table: Box::new(Expr::var(name)),
        index: IndexExpr::shifted("k", RatVec::from_ints(offset)),
    })
}
fn function(ret_ty: Ty, body: Expr) -> FuncDef {
    FuncDef {
        name: "f".into(),
        params: vec![ParamDecl::new("N")],
        param_constraints: vec![ParamConstraint::ge("N", 3)],
        geo_obligations: vec![],
        args: vec![],
        ret_ty,
        body,
        span: Span::default(),
    }
}
fn recurrence(offset: i64, cyclic: bool) -> Program {
    let (mut p, all, inside, boundary) = grid();
    let arm = if cyclic {
        let inner = DomExpr::Intersect(
            Box::new(inside.clone()),
            Box::new(DomExpr::Translate {
                dom: Box::new(all.clone()),
                shift: RatVec::from_ints(&[-1, 0]),
            }),
        );
        let boundary = DomExpr::Subtract(Box::new(all.clone()), Box::new(inner.clone()));
        vec![
            (boundary, read("init", &[0, 0])),
            (
                inner,
                Expr::binary(BinaryOp::Add, read("dp", &[-1, 0]), read("dp", &[1, 0])),
            ),
        ]
    } else {
        vec![
            (boundary, read("init", &[0, 0])),
            (
                inside,
                Expr::binary(
                    BinaryOp::Add,
                    read("dp", &[offset, 0]),
                    read("dp", &[0, -1]),
                ),
            ),
        ]
    };
    let init = table(arm[0].0.clone());
    let mut recurrence = function(
        table(all.clone()),
        Expr::new(ExprKind::RecTable {
            name: "dp".into(),
            elem_ty: Box::new(Ty::Int),
            var: "k".into(),
            dom: Box::new(all),
            arms: arm,
            layout: LayoutHint::Affine,
            schedule_hint: None,
        }),
    );
    recurrence.args.push(ArgDecl::new("init", init));
    p.add_function(recurrence);
    p
}
#[test]
fn wavefront_and_counterexamples() {
    let ctx = isl::Context::new();
    let result = check_program(&ctx, &recurrence(-1, false), TypeckOptions::default()).unwrap();
    assert_eq!(result.rec_schedules.len(), 1);
    let err = check_program(&ctx, &recurrence(-2, false), TypeckOptions::default()).unwrap_err();
    assert!(
        matches!(
            err[0].kind,
            TypeErrorKind::IndexOutOfBounds {
                witness_coords: Some(_),
                ..
            }
        ),
        "{err:?}"
    );
    let err = check_program(&ctx, &recurrence(-1, true), TypeckOptions::default()).unwrap_err();
    assert!(
        matches!(err[0].kind, TypeErrorKind::RecurrenceCycle { .. }),
        "{err:?}"
    );
}
#[test]
fn partition_and_layout() {
    let ctx = isl::Context::new();
    let (mut p, all, inside, boundary) = grid();
    let body = Expr::new(ExprKind::TableMatch {
        var: "k".into(),
        dom: all.clone(),
        arms: vec![(inside.clone(), Expr::int(1)), (boundary, Expr::int(0))],
        layout: LayoutHint::Affine,
    });
    p.add_function(function(table(all.clone()), body));
    check_program(&ctx, &p, TypeckOptions::default()).unwrap();
    if let ExprKind::TableMatch { arms, .. } = &mut p.functions[0].body.kind {
        arms.pop();
    }
    let err = check_program(&ctx, &p, TypeckOptions::default()).unwrap_err();
    assert!(
        matches!(
            err[0].kind,
            TypeErrorKind::PartitionInvalid {
                coverage: Some(_),
                ..
            }
        ),
        "{err:?}"
    );
    for (matrix, valid) in [
        (RatMat::from_int_rows(&[&[1, 1]]).unwrap(), false),
        (RatMat::from_int_rows(&[&[1, 1], &[0, 1]]).unwrap(), true),
    ] {
        let offset = RatVec::zeros(matrix.rows());
        p.functions[0].body = Expr::new(ExprKind::TableFor {
            var: "k".into(),
            dom: all.clone(),
            body: Box::new(Expr::int(0)),
            layout: LayoutHint::Custom { matrix, offset },
        });
        let result = check_program(&ctx, &p, TypeckOptions::default());
        if valid {
            result.unwrap();
        } else {
            assert!(matches!(
                result.unwrap_err()[0].kind,
                TypeErrorKind::NonInjectiveLayout { .. }
            ));
        }
    }
}
#[test]
fn triangle_closed_sum() {
    let ctx = isl::Context::new();
    let (mut p, _, _, _) = grid();
    let poly = PolyExpr::Vertices {
        space: SpaceId(0),
        vertices: vec![
            RatVec::zeros(2),
            RatVec::new(vec![Rat::new(1, 2), Rat::zero()]),
            RatVec::new(vec![Rat::zero(), Rat::new(1, 2)]),
        ],
    };
    let dom = DomExpr::PolyAtLattice {
        poly: PolyExpr::DilateParam {
            poly: Box::new(poly),
            param: "N".into(),
        },
        lattice: LatticeId(0),
    };
    p.add_function(function(Ty::Int, Expr::new(ExprKind::Card(dom.clone()))));
    p.add_function(function(
        Ty::Int,
        Expr::new(ExprKind::ClosedSum {
            var: "k".into(),
            dom: dom.clone(),
            body: Box::new(Expr::new(ExprKind::LatticeCoord {
                var: "k".into(),
                axis: 0,
            })),
        }),
    ));
    p.functions[1].name = "moment".into();
    let mut transform = function(
        Ty::Complex,
        Expr::new(ExprKind::ClosedSum {
            var: "k".into(),
            dom: dom.clone(),
            body: Box::new(Expr::unary(
                UnaryOp::ExpI,
                Expr::binary(
                    BinaryOp::Dot,
                    Expr::new(ExprKind::IndexToVecR("k".into())),
                    Expr::var("xi"),
                ),
            )),
        }),
    );
    transform.name = "transform".into();
    transform.args.push(ArgDecl::new(
        "xi",
        Ty::VecR {
            space: SpaceId(0),
            dim: 2,
        },
    ));
    p.add_function(transform);
    let result = check_program(&ctx, &p, TypeckOptions::default()).unwrap();
    assert_eq!(result.closed_sums.len(), 2);
    p.functions[1].args.push(ArgDecl::new("A", table(dom)));
    if let ExprKind::ClosedSum { body, .. } = &mut p.functions[1].body.kind {
        **body = read("A", &[0, 0]);
    }
    let err = check_program(&ctx, &p, TypeckOptions::default()).unwrap_err();
    assert!(
        matches!(err[0].kind, TypeErrorKind::NotAnalyticIntegrand { .. }),
        "{err:?}"
    );
}

#[test]
fn nyquist_and_minkowski_dealiasing() {
    let ctx = isl::Context::new();
    let mut p = Program::new();
    let space = p.add_space("R3", AmbientSpace::euclidean(3));
    let sampling = Lattice::bcc_3d();
    let lattice = p.add_lattice("BCC", space, sampling.clone());
    let refined = p.add_lattice("refined", space, sampling.scale(&Rat::new(1, 2)).unwrap());
    let poly = PolyExpr::Voronoi(lattice);
    let window = PolyExpr::BoxClosed {
        space,
        bounds: vec![(Rat::from(-1), Rat::one()); 3],
    };
    let field = Ty::Bandlimited {
        poly: poly.clone(),
        lattice,
        window: window.clone(),
    };
    let samples = Ty::Table {
        dom: DomExpr::PolyAtLattice {
            poly: window.clone(),
            lattice,
        },
        elem: Box::new(Ty::Complex),
        layout: LayoutHint::Affine,
    };
    let mut make = function(
        field.clone(),
        Expr::new(ExprKind::BandlimitedMake {
            poly: poly.clone(),
            lattice,
            window: window.clone(),
            samples: Box::new(Expr::var("samples")),
        }),
    );
    make.params.clear();
    make.param_constraints.clear();
    make.args.push(ArgDecl::new("samples", samples));
    p.add_function(make);
    p.add_static_assert(GeoPredicate::Tiles {
        poly: poly.clone(),
        lattice,
        level: 1,
        span: Span::default(),
    });
    check_program(&ctx, &p, TypeckOptions::default()).unwrap();
    let sum = PolyExpr::MinkowskiSum(Box::new(poly.clone()), Box::new(poly));
    let product = |out_lattice| {
        Expr::new(ExprKind::BandlimitedMulResample {
            lhs: Box::new(Expr::var("a")),
            rhs: Box::new(Expr::var("b")),
            out_lattice,
        })
    };
    let mut mul = function(
        Ty::Bandlimited {
            poly: sum,
            lattice: refined,
            window: window.clone(),
        },
        product(lattice),
    );
    mul.name = "mul".into();
    mul.params.clear();
    mul.param_constraints.clear();
    mul.args = vec![ArgDecl::new("a", field.clone()), ArgDecl::new("b", field)];
    p.add_function(mul);
    let err = check_program(&ctx, &p, TypeckOptions::default()).unwrap_err();
    assert!(
        matches!(err[0].kind, TypeErrorKind::PackingFailed { .. }),
        "{err:?}"
    );
    p.functions[1].body = product(refined);
    check_program(&ctx, &p, TypeckOptions::default()).unwrap();
    if let GeoPredicate::Tiles { level, .. } = &mut p.static_asserts[0] {
        *level = 2;
    }
    let err = check_program(&ctx, &p, TypeckOptions::default()).unwrap_err();
    assert!(matches!(err[0].kind, TypeErrorKind::TilingFailed { .. }));
}

#[test]
fn non_cartesian_index_and_fourier() {
    let ctx = isl::Context::new();
    let (mut p, all, _, _) = grid();
    let lattice = p.add_lattice(
        "coarse",
        SpaceId(0),
        Lattice::from_int_cols(AmbientSpace::euclidean(2), &[&[1, 1], &[1, 4]]).unwrap(),
    );
    let DomExpr::PolyAtLattice { poly, .. } = &all else {
        unreachable!()
    };
    let sub = DomExpr::PolyAtLattice {
        poly: poly.clone(),
        lattice,
    };
    let mut split = function(
        table(sub.clone()),
        Expr::new(ExprKind::TableFor {
            var: "k".into(),
            dom: sub,
            body: Box::new(read("A", &[0, 0])),
            layout: LayoutHint::Affine,
        }),
    );
    split.args.push(ArgDecl::new("A", table(all)));
    p.add_function(split);
    check_program(&ctx, &p, TypeckOptions::default()).unwrap();
    let triangle = PolyExpr::Vertices {
        space: SpaceId(0),
        vertices: vec![
            RatVec::zeros(2),
            RatVec::from_ints(&[2, 0]),
            RatVec::from_ints(&[0, 3]),
        ],
    };
    let mut f = function(
        Ty::Complex,
        Expr::new(ExprKind::FourierEval {
            poly: triangle,
            arg: Box::new(Expr::var("xi")),
            inverse: false,
        }),
    );
    f.name = "fourier".into();
    f.args.push(ArgDecl::new(
        "xi",
        Ty::VecR {
            space: SpaceId(0),
            dim: 2,
        },
    ));
    p.add_function(f);
    let result = check_program(&ctx, &p, TypeckOptions::default()).unwrap();
    assert_eq!(result.fourier_kernels, 1);
    assert_eq!(result.compiled_fourier.len(), result.fourier_kernels);
    if let ExprKind::FourierEval { arg, .. } = &mut p.functions[1].body.kind {
        **arg = Expr::int(0);
    }
    assert!(check_program(&ctx, &p, TypeckOptions::default()).is_err());
}

#[test]
fn affine_phase_and_symbolic_coefficients() {
    let ctx = isl::Context::new();
    let (mut p, all, _, _) = grid();
    let coord = Expr::new(ExprKind::LatticeCoord {
        var: "k".into(),
        axis: 0,
    });
    let float_coord = Expr::unary(UnaryOp::IntToFloat, coord);
    let theta = Expr::binary(
        BinaryOp::Dot,
        Expr::new(ExprKind::IndexToVecR("k".into())),
        Expr::var("xi"),
    );
    let mut exponential = function(
        Ty::Complex,
        Expr::new(ExprKind::ClosedSum {
            var: "k".into(),
            dom: all.clone(),
            body: Box::new(Expr::unary(UnaryOp::ExpI, theta)),
        }),
    );
    exponential.args.push(ArgDecl::new(
        "xi",
        Ty::VecR {
            space: SpaceId(0),
            dim: 2,
        },
    ));
    p.add_function(exponential);
    let mut polynomial = function(
        Ty::Float,
        Expr::new(ExprKind::ClosedSum {
            var: "k".into(),
            dom: all,
            body: Box::new(Expr::binary(
                BinaryOp::Mul,
                Expr::var("a"),
                Expr::binary(BinaryOp::Mul, Expr::float(0.25), float_coord.clone()),
            )),
        }),
    );
    polynomial.name = "moment".into();
    polynomial.args.push(ArgDecl::new("a", Ty::Float));
    p.add_function(polynomial);
    let checked = check_program(&ctx, &p, TypeckOptions::default()).unwrap();
    assert!(matches!(
        checked.closed_sums[0].kind,
        poly_typeck::AnalyticKind::Exponential { .. }
    ));
    assert!(matches!(
        checked.closed_sums[1].kind,
        poly_typeck::AnalyticKind::Polynomial(_)
    ));
    assert_eq!(checked.closed_sums[1].scalar_parameters.len(), 1);
    assert_eq!(checked.closed_sums[1].scalar_parameters[0].0, "a");
    if let ExprKind::ClosedSum { body, .. } = &mut p.functions[0].body.kind {
        **body = Expr::unary(
            UnaryOp::ExpI,
            Expr::binary(BinaryOp::Mul, float_coord.clone(), float_coord),
        );
    }
    let err = check_program(&ctx, &p, TypeckOptions::default()).unwrap_err();
    assert!(matches!(
        err[0].kind,
        TypeErrorKind::NotAnalyticIntegrand { .. }
    ));
}

#[test]
fn exact_partition_corner_and_schedule_hint() {
    let ctx = isl::Context::new();
    let (mut p, all, interior, boundary) = grid();
    let corner = DomExpr::PolyAtLattice {
        poly: PolyExpr::BoxClosed {
            space: SpaceId(0),
            bounds: vec![(Rat::zero(), Rat::zero()); 2],
        },
        lattice: LatticeId(0),
    };
    let boundary = DomExpr::Subtract(Box::new(boundary), Box::new(corner));
    p.add_function(function(
        table(all.clone()),
        Expr::new(ExprKind::TableMatch {
            var: "k".into(),
            dom: all,
            arms: vec![(boundary, Expr::int(0)), (interior, Expr::int(1))],
            layout: LayoutHint::Affine,
        }),
    ));
    let err = check_program(&ctx, &p, TypeckOptions::default()).unwrap_err();
    assert!(
        matches!(&err[0].kind, TypeErrorKind::PartitionInvalid { coverage: Some(poly_geom::CoverageError::Uncovered { point }), .. } if point == &RatVec::zeros(2))
    );
    let mut p = recurrence(-1, false);
    if let ExprKind::RecTable { schedule_hint, .. } = &mut p.functions[0].body.kind {
        *schedule_hint = Some(ScheduleHint::Affine(
            RatMat::from_int_rows(&[&[1, 1]]).unwrap(),
        ));
    }
    check_program(&ctx, &p, TypeckOptions::default()).unwrap();
    if let ExprKind::RecTable { schedule_hint, .. } = &mut p.functions[0].body.kind {
        *schedule_hint = Some(ScheduleHint::Affine(RatMat::zeros(1, 2)));
    }
    assert!(matches!(
        check_program(&ctx, &p, TypeckOptions::default()).unwrap_err()[0].kind,
        TypeErrorKind::RecurrenceCycle { .. }
    ));
}

#[test]
fn references_parameter_context_and_quota() {
    let ctx = isl::Context::new();
    let (mut p, all, _, _) = grid();
    let def = p.add_dom("Grid", LatticeId(0), vec![ParamDecl::new("N")], all);
    let domain = DomExpr::Ref {
        id: def,
        param_args: vec![ParamAff::var("N")],
    };
    let mut callee = function(table(domain.clone()), Expr::var("A"));
    callee.args.push(ArgDecl::new("A", table(domain)));
    p.add_function(callee);
    let shifted = DomExpr::Ref {
        id: def,
        param_args: vec![ParamAff::new(vec![("N".into(), 1)], 1)],
    };
    let mut forwarding = function(
        table(shifted.clone()),
        Expr::new(ExprKind::Call {
            func: "f".into(),
            param_args: vec![ParamAff::new(vec![("N".into(), 1)], 1)],
            args: vec![Expr::var("A")],
        }),
    );
    forwarding.name = "caller".into();
    forwarding.args.push(ArgDecl::new("A", table(shifted)));
    p.add_function(forwarding);
    check_program(&ctx, &p, TypeckOptions::default()).unwrap();
    let err = check_program(&ctx, &p, TypeckOptions { max_operations: 1 }).unwrap_err();
    assert!(
        err.iter().any(|error| matches!(
            error.kind,
            TypeErrorKind::QuotaExceeded { max_operations: 1 }
        )),
        "{err:?}"
    );
}

#[test]
fn nonintegral_lattice_lookup() {
    let ctx = isl::Context::new();
    let (mut p, all, _, _) = grid();
    let lattice = p.add_lattice(
        "even",
        SpaceId(0),
        Lattice::standard(AmbientSpace::euclidean(2))
            .scale(&Rat::from(2))
            .unwrap(),
    );
    let DomExpr::PolyAtLattice { poly, .. } = &all else {
        unreachable!()
    };
    let coarse = DomExpr::PolyAtLattice {
        poly: poly.clone(),
        lattice,
    };
    let mut f = function(
        table(all.clone()),
        Expr::new(ExprKind::TableFor {
            var: "k".into(),
            dom: all,
            body: Box::new(read("A", &[0, 0])),
            layout: LayoutHint::Affine,
        }),
    );
    f.args.push(ArgDecl::new("A", table(coarse)));
    p.add_function(f);
    let err = check_program(&ctx, &p, TypeckOptions::default()).unwrap_err();
    assert!(
        matches!(
            err[0].kind,
            TypeErrorKind::IndexOutOfBounds {
                witness_coords: Some(_),
                ..
            }
        ),
        "{err:?}"
    );
}

#[test]
fn symbolic_packing_context_and_witness() {
    let ctx = isl::Context::new();
    let (mut p, _, _, _) = grid();
    let poly = PolyExpr::ParamBox {
        space: SpaceId(0),
        bounds: vec![(ParamAff::constant(0), ParamAff::var("N")); 2],
        half_open: false,
    };
    let mut f = function(Ty::Int, Expr::int(0));
    f.param_constraints = vec![ParamConstraint::ge("N", 1), ParamConstraint::le("N", 1)];
    f.geo_obligations.push(GeoPredicate::Packs {
        poly,
        lattice: LatticeId(0),
        span: Span::new(10, 20),
    });
    p.add_function(f);
    check_program(&ctx, &p, TypeckOptions::default()).unwrap();
    p.functions[0].param_constraints.pop();
    let err = check_program(&ctx, &p, TypeckOptions::default()).unwrap_err();
    assert!(
        matches!(err[0].kind, TypeErrorKind::PackingFailed { .. }),
        "{err:?}"
    );
    assert_eq!(err[0].span, Span::new(10, 20));
}

#[test]
fn bandlimited_type_equality_under_fixed_parameter() {
    let ctx = isl::Context::new();
    let (mut p, _, _, _) = grid();
    let symbolic = PolyExpr::ParamBox {
        space: SpaceId(0),
        bounds: vec![(ParamAff::constant(0), ParamAff::var("N")); 2],
        half_open: false,
    };
    let fixed = PolyExpr::BoxClosed {
        space: SpaceId(0),
        bounds: vec![(Rat::zero(), Rat::one()); 2],
    };
    let field = |poly| Ty::Bandlimited {
        poly,
        lattice: LatticeId(0),
        window: fixed.clone(),
    };
    let mut f = function(field(fixed.clone()), Expr::var("a"));
    f.param_constraints = vec![ParamConstraint::ge("N", 1), ParamConstraint::le("N", 1)];
    f.args.push(ArgDecl::new("a", field(symbolic.clone())));
    f.geo_obligations.push(GeoPredicate::Tiles {
        poly: symbolic,
        lattice: LatticeId(0),
        level: 1,
        span: Span::default(),
    });
    p.add_function(f);
    check_program(&ctx, &p, TypeckOptions::default()).unwrap();
}

fn triangle() -> PolyExpr {
    PolyExpr::Vertices {
        space: SpaceId(0),
        vertices: vec![RatVec::zeros(2), RatVec::unit(2, 0), RatVec::unit(2, 1)],
    }
}

fn dilation() -> PolyExpr {
    PolyExpr::DilateParam {
        poly: Box::new(triangle()),
        param: "t".into(),
    }
}

fn check(p: &Program) -> Result<poly_typeck::CheckedProgram, Vec<poly_typeck::TypeError>> {
    check_program(&isl::Context::new(), p, TypeckOptions::default())
}

#[test]
fn unused_templates_are_checked() {
    let (mut p, ..) = grid();
    let hex = p.add_space("Hex2", AmbientSpace::hexagonal_a2());
    p.add_poly(
        "Bad",
        SpaceId(0),
        vec![ParamDecl::new("t")],
        PolyExpr::MinkowskiSum(
            Box::new(PolyExpr::Universe(SpaceId(0))),
            Box::new(PolyExpr::Universe(hex)),
        ),
    );
    p.polys[0].span = Span::new(8, 20);
    assert_eq!(check(&p).unwrap_err()[0].span, Span::new(8, 20));
    p.polys[0].expr = dilation();
    check(&p).unwrap();
    p.polys[0]
        .param_constraints
        .push(ParamConstraint::ge("t", 0));
    assert!(check(&p).unwrap_err()[0].to_string().contains("positive"));
    p.polys[0].param_constraints.clear();
    p.add_dom(
        "Indirect",
        LatticeId(0),
        vec![ParamDecl::new("t")],
        DomExpr::PolyAtLattice {
            poly: PolyExpr::Ref {
                id: PolyId(0),
                param_args: vec![ParamAff::var("t")],
            },
            lattice: LatticeId(0),
        },
    );
    assert!(check(&p).unwrap_err()[0].to_string().contains("positive"));
    p.doms[0]
        .param_constraints
        .push(ParamConstraint::ge("t", 1));
    check(&p).unwrap();
}

#[test]
fn inferred_and_explicit_assertion_contexts() {
    let (mut p, ..) = grid();
    let params = vec![ParamDecl::new("t")];
    let constraints = vec![ParamConstraint::ge("t", 1)];
    let id = p.add_poly_constrained(
        "Scaled",
        SpaceId(0),
        params.clone(),
        constraints.clone(),
        dilation(),
    );
    let poly = PolyExpr::Ref {
        id,
        param_args: vec![ParamAff::var("t")],
    };
    let mut domain = |name, poly| {
        let id = p.add_dom_constrained(
            name,
            LatticeId(0),
            params.clone(),
            constraints.clone(),
            DomExpr::PolyAtLattice {
                poly,
                lattice: LatticeId(0),
            },
        );
        DomExpr::Ref {
            id,
            param_args: vec![ParamAff::new(vec![("N".into(), 1)], -2)],
        }
    };
    let sub = domain("OpenTri", PolyExpr::Interior(Box::new(poly.clone())));
    let sup = domain("Tri", poly);
    p.add_param_static_assert(ParamStaticAssert {
        params: vec![ParamDecl::new("N")],
        param_constraints: vec![],
        predicate: GeoPredicate::DomSubset {
            sub,
            sup,
            span: Span::default(),
        },
        span: Span::new(4, 12),
    });
    assert_eq!(p.total_static_asserts(), 1);
    check(&p).unwrap();
    p.param_static_asserts[0].param_constraints = vec![ParamConstraint::ge("N", 3)];
    check(&p).unwrap();
    p.param_static_asserts[0].param_constraints = vec![ParamConstraint::ge("N", 2)];
    let errors = check(&p).unwrap_err();
    assert_eq!(errors[0].span, Span::new(4, 12));
    assert!(errors[0].to_string().contains("requires"));
    p.param_static_asserts.clear();
    p.doms[0].param_constraints = vec![ParamConstraint::ge("t", 0)];
    assert!(check(&p).unwrap_err()[0].to_string().contains("requires"));
}

#[test]
fn template_dilation_checked_at_each_use() {
    let (mut p, ..) = grid();
    let id = p.add_dom(
        "Tri",
        LatticeId(0),
        vec![ParamDecl::new("t")],
        DomExpr::PolyAtLattice {
            poly: dilation(),
            lattice: LatticeId(0),
        },
    );
    let card = |offset| {
        Expr::new(ExprKind::Card(DomExpr::Ref {
            id,
            param_args: vec![ParamAff::new(vec![("N".into(), 1)], offset)],
        }))
    };
    p.add_function(function(Ty::Int, card(-2)));
    check(&p).unwrap();
    p.functions[0].body = Expr::binary(BinaryOp::Add, card(-2), card(-3));
    assert!(check(&p).unwrap_err()[0].to_string().contains("positive"));
    p.functions.clear();
    p.doms[0].param_constraints = vec![ParamConstraint::ge("t", 0)];
    assert!(check(&p).unwrap_err()[0].to_string().contains("positive"));
}

#[test]
fn duplicates_point_to_second_declaration() {
    let (mut p, ..) = grid();
    let span = Span::new(10, 11);
    for _ in 0..2 {
        p.add_poly("P", SpaceId(0), vec![], triangle());
        p.add_dom("D", LatticeId(0), vec![], DomExpr::Empty(LatticeId(0)));
        p.add_function(function(Ty::Int, Expr::int(1)));
    }
    p.add_space("R2", AmbientSpace::euclidean(2));
    p.add_lattice(
        "Z2",
        SpaceId(0),
        Lattice::standard(AmbientSpace::euclidean(2)),
    );
    p.spaces[1].span = span;
    p.lattices[1].span = span;
    p.polys[1].span = span;
    p.doms[1].span = span;
    p.functions[1].span = span;
    p.functions[0].params.push(ParamDecl {
        name: "N".into(),
        span,
    });
    p.functions[0].args = vec![
        ArgDecl::new("a", Ty::Int),
        ArgDecl {
            name: "a".into(),
            ty: Ty::Float,
            span,
        },
    ];
    let errors = check(&p).unwrap_err();
    assert_eq!(errors.len(), 7);
    for e in errors {
        assert_eq!(e.span, span);
        assert!(
            matches!(e.kind,TypeErrorKind::InvalidOperation(ref msg) if msg.starts_with("duplicate "))
        );
    }
}

#[test]
fn elaborates_mixed_scalars_and_vectors() {
    let (mut p, ..) = grid();
    let vector = Ty::VecR {
        space: SpaceId(0),
        dim: 2,
    };
    let v = || Expr::var("v");
    let mut integer = Expr::int(2);
    integer.span = Span::new(7, 8);
    let scalar = Expr::binary(
        BinaryOp::Div,
        Expr::binary(BinaryOp::Add, integer.clone(), Expr::float(3.0)),
        Expr::unary(
            UnaryOp::Exp,
            Expr::binary(BinaryOp::Sub, Expr::var("z"), integer.clone()),
        ),
    );
    let mut f = function(
        Ty::Tuple(vec![
            Ty::Complex,
            vector.clone(),
            vector.clone(),
            vector.clone(),
        ]),
        Expr::new(ExprKind::Tuple(vec![
            scalar,
            Expr::binary(BinaryOp::Mul, Expr::int(2), Expr::unary(UnaryOp::Neg, v())),
            Expr::binary(BinaryOp::Mul, v(), Expr::float(3.0)),
            Expr::binary(BinaryOp::VecScale, Expr::int(1), v()),
        ])),
    );
    f.args = vec![ArgDecl::new("v", vector), ArgDecl::new("z", Ty::Complex)];
    p.add_function(f);
    let out = check(&p).unwrap().elaborated;
    let ExprKind::Tuple(items) = &out.functions[0].body.kind else {
        panic!()
    };
    let mut float = Expr::unary(UnaryOp::IntToFloat, integer.clone());
    float.span = integer.span;
    let mut complex = Expr::unary(UnaryOp::FloatToComplex, float.clone());
    complex.span = integer.span;
    assert_eq!(
        items[0],
        Expr::binary(
            BinaryOp::Div,
            Expr::unary(
                UnaryOp::FloatToComplex,
                Expr::binary(BinaryOp::Add, float, Expr::float(3.0))
            ),
            Expr::unary(
                UnaryOp::Exp,
                Expr::binary(BinaryOp::Sub, Expr::var("z"), complex)
            )
        )
    );
    assert_eq!(
        items[1],
        Expr::binary(
            BinaryOp::VecScale,
            Expr::unary(UnaryOp::IntToFloat, Expr::int(2)),
            Expr::unary(UnaryOp::Neg, v())
        )
    );
    assert_eq!(
        items[2],
        Expr::binary(BinaryOp::VecScale, Expr::float(3.0), v())
    );
    assert_eq!(
        items[3],
        Expr::binary(
            BinaryOp::VecScale,
            Expr::unary(UnaryOp::IntToFloat, Expr::int(1)),
            v()
        )
    );
    assert_eq!(check(&out).unwrap().elaborated, out);
}

#[test]
fn exponential_metadata_uses_elaborated_body() {
    let (mut p, dom, ..) = grid();
    let phase = Expr::unary(
        UnaryOp::ExpI,
        Expr::unary(
            UnaryOp::IntToFloat,
            Expr::new(ExprKind::LatticeCoord {
                var: "k".into(),
                axis: 0,
            }),
        ),
    );
    let sum = |body| {
        Expr::new(ExprKind::ClosedSum {
            var: "k".into(),
            dom: dom.clone(),
            body: Box::new(body),
        })
    };
    let neg = Expr::unary(UnaryOp::Neg, phase.clone());
    p.add_function(function(
        Ty::Tuple(vec![Ty::Complex, Ty::Complex]),
        Expr::new(ExprKind::Tuple(vec![
            sum(neg.clone()),
            sum(Expr::binary(BinaryOp::Mul, Expr::float(2.0), phase.clone())),
        ])),
    ));
    let checked = check(&p).unwrap();
    assert_eq!(checked.closed_sums.len(), 2);
    let scaled = Expr::binary(
        BinaryOp::Mul,
        Expr::unary(UnaryOp::FloatToComplex, Expr::float(2.0)),
        phase,
    );
    for (info, expected) in checked.closed_sums.iter().zip([neg, scaled]) {
        let poly_typeck::AnalyticKind::Exponential { freq_expr_kind } = &info.kind else {
            panic!()
        };
        assert_eq!(*freq_expr_kind, expected.kind);
    }
}

#[test]
fn repeated_vertex_references_share_hull() {
    let cost = |count| {
        let ctx = isl::Context::new();
        let (mut p, ..) = grid();
        let id = p.add_poly("P", SpaceId(0), vec![], triangle());
        let volume = Expr::new(ExprKind::Vol(PolyExpr::Ref {
            id,
            param_args: vec![],
        }));
        let mut f = function(
            Ty::Tuple(vec![Ty::Float; count]),
            Expr::new(ExprKind::Tuple(vec![volume; count])),
        );
        f.params.clear();
        f.param_constraints.clear();
        p.add_function(f);
        check_program(&ctx, &p, TypeckOptions::default()).unwrap();
        ctx.operations()
    };
    let once = cost(1);
    let repeated = cost(8);
    assert!(repeated < 3 * once, "{once} vs {repeated}");
}

#[test]
fn parameter_context_has_an_empty_set_tuple() {
    let ctx = isl::Context::new();
    let empty = poly_typeck::build_param_context(&ctx, &[], &[]).unwrap();
    assert!(empty.is_equal(ctx.read_set("{ [] }").unwrap()).unwrap());
    let params =
        poly_typeck::build_param_context(&ctx, &["t".into()], &[ParamConstraint::ge("t", 1)])
            .unwrap();
    assert!(
        params
            .is_equal(ctx.read_set("[t] -> { [] : t >= 1 }").unwrap())
            .unwrap()
    );
}

#[test]
fn fourier_order_follows_elaborated_vector_scaling() {
    let (mut p, ..) = grid();
    let vector = Ty::VecR {
        space: SpaceId(0),
        dim: 2,
    };
    let real = |poly| {
        Expr::unary(
            UnaryOp::Re,
            Expr::new(ExprKind::FourierEval {
                poly,
                arg: Box::new(Expr::var("v")),
                inverse: false,
            }),
        )
    };
    let lhs = Expr::new(ExprKind::VecLit {
        space: SpaceId(0),
        elements: vec![real(triangle()), Expr::float(0.0)],
    });
    let rhs = real(PolyExpr::BoxClosed {
        space: SpaceId(0),
        bounds: vec![(Rat::zero(), Rat::one()); 2],
    });
    let mut f = function(vector.clone(), Expr::binary(BinaryOp::Mul, lhs, rhs));
    f.args.push(ArgDecl::new("v", vector));
    p.add_function(f);
    let out = check(&p).unwrap();
    assert_eq!(out.fourier_kernels, 2);
    assert!((out.compiled_fourier[0].volume() - 1.0).abs() < 1e-10);
    assert!((out.compiled_fourier[1].volume() - 0.5).abs() < 1e-10);
}
