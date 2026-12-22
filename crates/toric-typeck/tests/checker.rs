use toric_geom::{AmbientSpace, Lattice, Rat, RatMat, RatVec};
use toric_ir::*;
use toric_typeck::{TypeErrorKind, TypeckOptions, check_program};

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
        toric_typeck::AnalyticKind::Oscillatory(_)
    ));
    assert!(matches!(
        checked.closed_sums[1].kind,
        toric_typeck::AnalyticKind::Polynomial(_)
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
        matches!(&err[0].kind, TypeErrorKind::PartitionInvalid { coverage: Some(toric_geom::CoverageError::Uncovered { point }), .. } if point == &RatVec::zeros(2))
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
    f.args.push(ArgDecl::new(
        "a",
        field(PolyExpr::DilateParam {
            poly: Box::new(fixed.clone()),
            param: "N".into(),
        }),
    ));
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

fn check(p: &Program) -> Result<toric_typeck::CheckedProgram, Vec<toric_typeck::TypeError>> {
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
    let err = &check(&p).unwrap_err()[0];
    assert!(err.to_string().contains("positive"));
    assert_eq!(
        err.kind,
        TypeErrorKind::PreconditionFailed {
            target: "dilation `t * ...`".into(),
            requirement: "t >= 1".into(),
            active_context: "{ t : Int | t >= 0 }".into(),
            counterexample: vec![("t".into(), "0".into())],
        }
    );
    assert!(err.helps[0].contains("if t >= 1"));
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
    let ExprKind::Unary(_, theta) = phase.kind else {
        panic!()
    };
    for info in &checked.closed_sums {
        let toric_typeck::AnalyticKind::Oscillatory(plan) = &info.kind else {
            panic!()
        };
        assert_eq!(plan.terms.len(), 1);
        assert_eq!(plan.terms[0].phase.as_ref(), Some(theta.as_ref()));
    }
    let toric_typeck::AnalyticKind::Oscillatory(plan) = &checked.closed_sums[1].kind else {
        panic!()
    };
    assert_eq!(
        plan.hoisted[0].1,
        Expr::unary(UnaryOp::FloatToComplex, Expr::float(2.0))
    );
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
    let empty = toric_typeck::build_param_context(&ctx, &[], &[]).unwrap();
    assert!(empty.is_equal(ctx.read_set("{ [] }").unwrap()).unwrap());
    let params =
        toric_typeck::build_param_context(&ctx, &["t".into()], &[ParamConstraint::ge("t", 1)])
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
    let mut f = function(vector.clone(), Expr::int(0));
    f.args.push(ArgDecl::new("v", vector));
    p.add_function(f);
    for op in [BinaryOp::Mul, BinaryOp::Div] {
        p.functions[0].body = Expr::binary(op, lhs.clone(), rhs.clone());
        let out = check(&p).unwrap();
        assert_eq!(out.fourier_kernels, 2);
        assert!((out.compiled_fourier[0].volume() - 1.0).abs() < 1e-10);
        assert!((out.compiled_fourier[1].volume() - 0.5).abs() < 1e-10);
    }
}

fn coordinate(axis: usize) -> Expr {
    Expr::new(ExprKind::LatticeCoord {
        var: "k".into(),
        axis,
    })
}
fn theta(axis: usize) -> Expr {
    Expr::unary(UnaryOp::IntToFloat, coordinate(axis))
}
fn closed(dom: &DomExpr, body: Expr) -> Expr {
    Expr::new(ExprKind::ClosedSum {
        var: "k".into(),
        dom: dom.clone(),
        body: Box::new(body),
    })
}
fn weight_program(ty: Ty, body: Expr) -> Program {
    let (mut p, dom, ..) = grid();
    let mut f = function(ty, closed(&dom, body));
    f.args.push(ArgDecl::new(
        "dir",
        Ty::VecR {
            space: SpaceId(0),
            dim: 2,
        },
    ));
    f.args.push(ArgDecl::new("A", table(dom)));
    p.add_function(f);
    p
}
fn plan_of(info: &toric_typeck::AnalyticSumInfo) -> &analytic::OscillatoryPlan {
    let toric_typeck::AnalyticKind::Oscillatory(plan) = &info.kind else {
        panic!("expected oscillatory plan")
    };
    assert_eq!(plan.ret_ty, info.ret_ty);
    assert!(
        plan.terms
            .iter()
            .all(|t| !analytic::contains_free_var(&t.coeff, "k"))
    );
    plan
}

#[test]
fn oscillatory_weights_and_projections() {
    use BinaryOp::{Dot, Mul};
    use UnaryOp::{Conj, Cos, Exp, ExpI, Im, Re, Sin};
    let wave = Expr::unary(ExpI, theta(0));
    let n = Expr::new(ExprKind::IndexToVecR("k".into()));
    let cosine = Expr::unary(Cos, theta(0));
    let imaginary = Expr::complex(toric_geom::Complex::new(0., 1.));
    for (ty, body, count, degree) in [
        (Ty::Complex, Expr::binary(Mul, theta(0), wave.clone()), 1, 1),
        (
            Ty::Complex,
            Expr::binary(
                Mul,
                Expr::binary(Dot, n.clone(), Expr::var("dir")),
                wave.clone(),
            ),
            2,
            1,
        ),
        (
            Ty::Complex,
            Expr::binary(Mul, Expr::binary(Dot, n.clone(), n), wave.clone()),
            3,
            2,
        ),
        (
            Ty::Complex,
            Expr::unary(Exp, Expr::binary(Mul, imaginary, theta(0))),
            1,
            0,
        ),
        (Ty::Float, Expr::binary(Mul, theta(0), cosine.clone()), 2, 1),
        (
            Ty::Float,
            Expr::binary(Mul, cosine, Expr::unary(Sin, theta(1))),
            4,
            0,
        ),
        (Ty::Float, Expr::unary(Re, wave.clone()), 2, 0),
        (Ty::Float, Expr::unary(Im, wave.clone()), 2, 0),
        (Ty::Complex, Expr::unary(Conj, wave), 1, 0),
    ] {
        let checked = check(&weight_program(ty.clone(), body)).unwrap();
        let plan = plan_of(&checked.closed_sums[0]);
        assert_eq!(plan.ret_ty, ty);
        assert_eq!(plan.terms.len(), count);
        assert!(
            plan.terms
                .iter()
                .all(|t| t.phase.is_some() && t.powers.iter().sum::<usize>() == degree)
        );
    }
}

#[test]
fn invariant_kernels_and_nested_sums() {
    let kernel = Expr::new(ExprKind::FourierEval {
        poly: triangle(),
        arg: Box::new(Expr::var("dir")),
        inverse: false,
    });
    let body = Expr::binary(
        BinaryOp::Mul,
        kernel.clone(),
        Expr::unary(UnaryOp::Cos, theta(0)),
    );
    let checked = check(&weight_program(Ty::Complex, body)).unwrap();
    let plan = plan_of(&checked.closed_sums[0]);
    assert_eq!(checked.compiled_fourier.len(), 1);
    assert_eq!(plan.hoisted.len(), 1);
    assert_eq!(plan.hoisted[0].1, kernel);
    assert_eq!(plan.terms.len(), 2);

    let (_, dom, ..) = grid();
    let inner = closed(&dom, coordinate(0));
    assert!(!analytic::contains_free_var(&inner, "k"));
    let body = Expr::binary(BinaryOp::Mul, inner, Expr::unary(UnaryOp::Cos, theta(0)));
    let checked = check(&weight_program(Ty::Float, body)).unwrap();
    assert_eq!(checked.closed_sums.len(), 2);
    assert_eq!(plan_of(&checked.closed_sums[0]).hoisted.len(), 1);
    assert_eq!(checked.closed_sums[1].ret_ty, Ty::Int);
    assert!(matches!(
        checked.closed_sums[1].kind,
        toric_typeck::AnalyticKind::Polynomial(_)
    ));
}

#[test]
fn analytic_rejections_and_exact_high_degree() {
    use BinaryOp::{Div, Mul};
    use UnaryOp::{Cos, Exp, IntToFloat};
    let high = (1..13).fold(coordinate(0), |p, _| Expr::binary(Mul, p, coordinate(0)));
    let checked = check(&weight_program(Ty::Int, high.clone())).unwrap();
    assert!(matches!(
        checked.closed_sums[0].kind,
        toric_typeck::AnalyticKind::Polynomial(_)
    ));
    for (ty, body) in [
        (
            Ty::Float,
            Expr::unary(
                Cos,
                Expr::unary(IntToFloat, Expr::binary(Mul, coordinate(0), coordinate(0))),
            ),
        ),
        (Ty::Float, Expr::unary(Exp, theta(0))),
        (
            Ty::Complex,
            Expr::unary(
                Exp,
                Expr::binary(
                    Mul,
                    Expr::complex(toric_geom::Complex::new(1., 1.)),
                    theta(0),
                ),
            ),
        ),
        (Ty::Float, Expr::binary(Div, Expr::float(1.), theta(0))),
        (Ty::Float, Expr::unary(IntToFloat, read("A", &[0, 0]))),
        (
            Ty::Float,
            Expr::binary(Mul, high, Expr::unary(Cos, theta(0))),
        ),
    ] {
        let errors = check(&weight_program(ty, body)).unwrap_err();
        assert!(
            matches!(errors[0].kind, TypeErrorKind::NotAnalyticIntegrand { .. }),
            "{errors:?}"
        );
    }
}

#[test]
fn invariant_phase_hoists_follow_source_order() {
    let first = Expr::unary(UnaryOp::Sin, Expr::float(0.25));
    let second = Expr::unary(UnaryOp::Cos, Expr::float(0.75));
    let phase = Expr::binary(BinaryOp::Mul, second.clone(), theta(0));
    let body = Expr::binary(
        BinaryOp::Mul,
        first.clone(),
        Expr::unary(UnaryOp::Sin, phase),
    );
    let mut p = weight_program(Ty::Float, body);
    p.functions[0]
        .args
        .push(ArgDecl::new("__toric_hoist_0", Ty::Float));
    let checked = check(&p).unwrap();
    let plan = plan_of(&checked.closed_sums[0]);
    assert_eq!(plan.hoisted.len(), 2);
    assert_ne!(plan.hoisted[0].0, "__toric_hoist_0");
    assert_eq!(plan.hoisted[0].1, first);
    assert_eq!(plan.hoisted[1].1, second);
    for term in &plan.terms {
        assert!(analytic::contains_free_var(
            term.phase.as_ref().unwrap(),
            &plan.hoisted[1].0
        ));
    }
    let div = Expr::binary(BinaryOp::Div, theta(0), Expr::float(2.));
    let float = check(&weight_program(Ty::Float, div)).unwrap();
    assert!(plan_of(&float.closed_sums[0]).terms[0].phase.is_none());
}

#[test]
fn basis_columns_and_real_part_cancellation() {
    let n = Expr::new(ExprKind::IndexToVecR("k".into()));
    let mut p = weight_program(Ty::Float, Expr::binary(BinaryOp::Dot, n.clone(), n));
    p.lattices[0].lattice =
        Lattice::from_int_cols(AmbientSpace::euclidean(2), &[&[1, 2], &[0, 3]]).unwrap();
    let checked = check(&p).unwrap();
    let plan = plan_of(&checked.closed_sums[0]);
    for (powers, value) in [([2, 0], 5.), ([0, 2], 9.)] {
        let term = plan.terms.iter().find(|t| t.powers == powers).unwrap();
        assert_eq!(
            term.coeff,
            Expr::unary(UnaryOp::FloatToComplex, Expr::float(value))
        );
    }
    let linear = Expr::binary(
        BinaryOp::Mul,
        Expr::complex(toric_geom::Complex::new(1., 1.)),
        theta(0),
    );
    let arg = Expr::binary(BinaryOp::Sub, linear, theta(0));
    let checked = check(&weight_program(Ty::Complex, Expr::unary(UnaryOp::Exp, arg))).unwrap();
    assert!(plan_of(&checked.closed_sums[0]).terms[0].phase.is_some());
}

fn geometry_program(dim: usize, ty: Ty, kind: ExprKind) -> Program {
    let mut p = Program::new();
    p.add_space("E", AmbientSpace::euclidean(dim));
    let mut f = function(ty, Expr::new(kind));
    f.params = vec![ParamDecl::new("t")];
    f.param_constraints = vec![ParamConstraint::ge("t", 1)];
    p.add_function(f);
    p
}

fn perm3() -> PolyExpr {
    PolyExpr::Vertices {
        space: SpaceId(0),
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
    }
}

fn cube(dim: usize, lo: i64) -> PolyExpr {
    PolyExpr::BoxClosed {
        space: SpaceId(0),
        bounds: vec![(Rat::from(lo), Rat::one()); dim],
    }
}

fn dilated(poly: PolyExpr) -> PolyExpr {
    PolyExpr::DilateParam {
        poly: Box::new(poly),
        param: "t".into(),
    }
}

fn measure(dim: usize, poly: PolyExpr) -> Expr {
    check(&geometry_program(
        dim,
        Ty::Float,
        ExprKind::HausdorffVol(poly),
    ))
    .unwrap()
    .elaborated
    .functions
    .remove(0)
    .body
}

fn assert_dim(poly: PolyExpr, expected: i64) {
    let checked = check(&geometry_program(3, Ty::Int, ExprKind::PolyDim(poly))).unwrap();
    assert_eq!(checked.elaborated.functions[0].body, Expr::int(expected));
}

#[test]
fn hull_boundary_and_static_polar() {
    let boundary = PolyExpr::Boundary(Box::new(cube(2, -1)));
    let hull = PolyExpr::ConvexHull(Box::new(boundary));
    let polar = PolyExpr::Polar(Box::new(hull));
    let ExprKind::FloatLit(area) = measure(2, polar).kind else {
        panic!()
    };
    assert!((area - 2.0).abs() < 1e-10);
    for (p, msg) in [
        (cube(2, 0), "origin"),
        (dilated(cube(2, -1)), "depends on parameter `t`"),
    ] {
        let err = check(&geometry_program(
            2,
            Ty::Int,
            ExprKind::PolyDim(PolyExpr::Polar(Box::new(p))),
        ))
        .unwrap_err();
        assert!(err[0].to_string().contains(msg), "{err:?}");
    }
}

fn assert_scaled(mut expr: &Expr, base: f64, factor: &Expr, power: usize) {
    for _ in 0..power {
        let ExprKind::Binary(BinaryOp::Mul, lhs, rhs) = &expr.kind else {
            panic!("{expr:?}")
        };
        assert_eq!(rhs.as_ref(), factor);
        expr = lhs;
    }
    let ExprKind::FloatLit(v) = expr.kind else {
        panic!()
    };
    assert!((v - base).abs() < 1e-10, "{v} != {base}");
}

#[test]
fn intrinsic_measures_peel_similarities() {
    let area = 3.0 * 3.0_f64.sqrt();
    let empty = PolyExpr::Empty(SpaceId(0));
    let shifted = PolyExpr::Translate {
        poly: Box::new(dilated(perm3())),
        shift: RatVec::from_ints(&[1, 0, 0]),
    };
    let boundary = PolyExpr::Boundary(Box::new(dilated(cube(3, 0))));
    let t = Expr::unary(UnaryOp::IntToFloat, Expr::param("t"));
    for (poly, k, volume, power) in [
        (perm3(), 2, area, 0),
        (empty, -1, 0.0, 0),
        (shifted, 2, area, 2),
        (boundary, 2, 6.0, 2),
    ] {
        assert_dim(poly.clone(), k);
        assert_scaled(&measure(3, poly), volume, &t, power);
    }
    assert_dim(PolyExpr::Universe(SpaceId(0)), 3);
    let zero = PolyExpr::Scale {
        poly: Box::new(dilated(perm3())),
        factor: Rat::zero(),
    };
    assert_dim(zero.clone(), 0);
    assert_eq!(measure(3, zero), Expr::float(1.0));
    let param = PolyExpr::ParamBox {
        space: SpaceId(0),
        bounds: vec![(ParamAff::constant(0), ParamAff::var("t")); 3],
        half_open: false,
    };
    for (ty, kind) in [
        (Ty::Int, ExprKind::PolyDim(param.clone())),
        (Ty::Float, ExprKind::HausdorffVol(param)),
    ] {
        let err = check(&geometry_program(3, ty, kind)).unwrap_err();
        assert!(err[0].to_string().contains("only supports Stage-0"));
    }
}

#[test]
fn similarity_substitutes_affine_arguments_and_checks_guards() {
    let mut p = geometry_program(3, Ty::Float, ExprKind::HausdorffVol(dilated(perm3())));
    p.functions[0].param_constraints.clear();
    assert!(check(&p).unwrap_err()[0].to_string().contains("positive"));
    let id = p.add_poly_constrained(
        "scaled",
        SpaceId(0),
        vec![ParamDecl::new("u")],
        vec![ParamConstraint::ge("u", 1)],
        PolyExpr::DilateParam {
            poly: Box::new(perm3()),
            param: "u".into(),
        },
    );
    p.functions[0]
        .param_constraints
        .push(ParamConstraint::ge("t", 1));
    p.functions[0].body = Expr::new(ExprKind::HausdorffVol(PolyExpr::Ref {
        id,
        param_args: vec![ParamAff::new(vec![("t".into(), 2)], 1)],
    }));
    let arg = Expr::binary(
        BinaryOp::Add,
        Expr::binary(BinaryOp::Mul, Expr::int(2), Expr::param("t")),
        Expr::int(1),
    );
    assert_scaled(
        &check(&p).unwrap().elaborated.functions[0].body,
        3.0 * 3.0_f64.sqrt(),
        &Expr::unary(UnaryOp::IntToFloat, arg),
        2,
    );
}

fn hfourier(poly: PolyExpr, arg: Expr) -> ExprKind {
    ExprKind::HausdorffFourierEval {
        poly,
        arg: Box::new(arg),
        inverse: false,
    }
}

#[test]
fn intrinsic_fourier_scales_by_intrinsic_dimension() {
    let arg = Expr::new(ExprKind::VecLit {
        space: SpaceId(0),
        elements: vec![Expr::float(0.0); 3],
    });
    let out = check(&geometry_program(
        3,
        Ty::Complex,
        hfourier(perm3(), arg.clone()),
    ))
    .unwrap();
    assert_eq!(out.fourier_kernels, 1);
    assert_eq!(out.compiled_fourier[0].intrinsic_dim(), 2);
    assert!((out.compiled_fourier[0].volume() - 3.0 * 3.0_f64.sqrt()).abs() < 1e-10);
    let mut program = geometry_program(3, Ty::Complex, hfourier(dilated(perm3()), arg));
    let result = check(&program).unwrap();
    assert_eq!(result.fourier_kernels, 1);
    let ExprKind::Let { body, .. } = &result.elaborated.functions[0].body.kind else {
        panic!()
    };
    let ExprKind::Binary(BinaryOp::Mul, factor, kernel) = &body.kind else {
        panic!()
    };
    let t = Expr::binary(
        BinaryOp::Mul,
        Expr::float(1.0),
        Expr::unary(UnaryOp::IntToFloat, Expr::param("t")),
    );
    assert_eq!(
        **factor,
        Expr::unary(
            UnaryOp::FloatToComplex,
            Expr::binary(BinaryOp::Mul, t.clone(), t)
        )
    );
    assert!(matches!(kernel.kind, ExprKind::HausdorffFourierEval { .. }));
    program.functions[0].param_constraints.clear();
    assert!(
        check(&program).unwrap_err()[0]
            .to_string()
            .contains("positive")
    );
}

#[test]
fn pyramid_unrolls_numeric_and_vector_facet_bodies() {
    let pyramid = PolyExpr::Vertices {
        space: SpaceId(0),
        vertices: [[0, 0, 0], [2, 0, 0], [2, 2, 0], [0, 2, 0], [1, 1, 1]]
            .iter()
            .map(|v| RatVec::from_ints(v))
            .collect(),
    };
    let facet_poly = PolyId(99);
    let facet = PolyExpr::Ref {
        id: facet_poly,
        param_args: vec![],
    };
    let kernel = Expr::new(hfourier(facet, Expr::var("n")));
    let vector = Expr::new(ExprKind::Let {
        name: "z".into(),
        ty: Some(Ty::Complex),
        value: Box::new(kernel.clone()),
        body: Box::new(Expr::var("n")),
    });
    for (ty, body, add) in [
        (Ty::Complex, kernel, BinaryOp::Add),
        (
            Ty::VecR {
                space: SpaceId(0),
                dim: 3,
            },
            vector,
            BinaryOp::VecAdd,
        ),
    ] {
        let sum = ExprKind::FacetSum {
            poly: pyramid.clone(),
            facet_poly,
            normal_var: "n".into(),
            body: Box::new(body),
        };
        let out = check(&geometry_program(3, ty, sum)).unwrap();
        assert_eq!(out.compiled_fourier.len(), 5);
        assert_eq!(out.fourier_kernels, 5);
        assert!(out.compiled_fourier.iter().all(|k| k.intrinsic_dim() == 2));
        let mut e = &out.elaborated.functions[0].body;
        for _ in 1..5 {
            let ExprKind::Binary(op, lhs, rhs) = &e.kind else {
                panic!()
            };
            assert_eq!(*op, add);
            assert!(matches!(rhs.kind, ExprKind::Let { .. }));
            e = lhs;
        }
        assert!(matches!(e.kind, ExprKind::Let { .. }));
        assert_eq!(check(&out.elaborated).unwrap().elaborated, out.elaborated);
    }
}

fn quotient_grid() -> (Program, DomExpr, LatticeId, CosetId) {
    let (mut p, all, ..) = grid();
    let coarse = p.lattices[0].lattice.scale(&Rat::from(2)).unwrap();
    let sub = p.add_lattice("L2", SpaceId(0), coarse);
    let coset = p.add_coset("C", LatticeId(0), sub);
    (p, all, sub, coset)
}

#[test]
fn coset_definitions_check_names_and_inclusion() {
    let (mut p, _, sub, _) = quotient_grid();
    check(&p).unwrap();
    p.add_coset("C", LatticeId(0), sub);
    assert!(check(&p).is_err());
    p.cosets.pop();
    p.add_coset("backwards", sub, LatticeId(0));
    let span = Span::new(10, 20);
    p.cosets[1].span = span;
    let err = check(&p).unwrap_err();
    assert_eq!(err[0].span, span);
    assert!(matches!(err[0].kind, TypeErrorKind::GeoError(_)));
}

#[test]
fn coset_tables_and_group_operations() {
    let (mut p, _, sub, coset) = quotient_grid();
    let alias = p.add_coset("other", LatticeId(0), sub);
    let body = Expr::binary(
        BinaryOp::Sub,
        Expr::binary(BinaryOp::Add, Expr::var("g"), Expr::var("h")),
        Expr::unary(UnaryOp::Neg, Expr::var("g")),
    );
    let tab = Expr::new(ExprKind::CosetFor {
        var: "g".into(),
        coset,
        body: Box::new(body),
    });
    let mut f = function(
        Ty::Coset(alias),
        Expr::new(ExprKind::Let {
            name: "t".into(),
            ty: Some(Ty::CosetTable {
                coset: alias,
                elem: Box::new(Ty::Coset(alias)),
            }),
            value: Box::new(tab),
            body: Box::new(Expr::new(ExprKind::CosetIndex {
                table: Box::new(Expr::var("t")),
                index: Box::new(Expr::new(ExprKind::CosetZero(alias))),
            })),
        }),
    );
    f.args.push(ArgDecl::new("h", Ty::Coset(alias)));
    p.add_function(f);
    check(&p).unwrap();
    p.functions[0].body = Expr::new(ExprKind::CosetLit {
        coset,
        coords: vec![2, 0],
    });
    assert!(check(&p).is_err());
}

#[test]
fn coset_character_and_projection() {
    let (mut p, _, sub, coset) = quotient_grid();
    let fine = p.add_lattice("half", SpaceId(0), p.lattice(sub).lattice.dual().unwrap());
    let dual = p.add_coset("dual", fine, LatticeId(0));
    let character = |id| {
        Expr::new(ExprKind::CosetCharacter {
            primal: Box::new(Expr::new(ExprKind::CosetZero(coset))),
            dual: Box::new(Expr::new(ExprKind::CosetZero(id))),
            inverse: false,
        })
    };
    p.add_function(function(Ty::Complex, character(dual)));
    check(&p).unwrap();
    p.functions[0].body = character(coset);
    assert!(check(&p).unwrap_err()[0].to_string().contains("Pontryagin"));
    let mut index = IndexExpr::var("x", 2);
    let span = Span::new(3, 7);
    index.span = span;
    let mut f = function(
        Ty::Coset(coset),
        Expr::new(ExprKind::CosetProject { coset, index }),
    );
    f.args.push(ArgDecl::new(
        "x",
        Ty::Index(DomExpr::Universe(LatticeId(0))),
    ));
    p.functions[0] = f;
    check(&p).unwrap();
    p.functions[0].args[0].ty = Ty::Index(DomExpr::Universe(fine));
    let errors = check(&p).unwrap_err();
    assert_eq!(errors[0].span, span);
    assert!(matches!(
        errors[0].kind,
        TypeErrorKind::IndexOutOfBounds {
            witness_coords: Some(_),
            ..
        }
    ));
}

#[test]
fn coset_representatives_in_affine_reads() {
    let (mut p, all, sub, coset) = quotient_grid();
    let mut index = IndexExpr::var("x", 2);
    index.var_terms.push(("g".into(), RatMat::identity(2)));
    let access = Expr::new(ExprKind::Index {
        table: Box::new(Expr::var("a")),
        index,
    });
    let mut f = function(
        Ty::Int,
        Expr::new(ExprKind::Let {
            name: "g".into(),
            ty: None,
            value: Box::new(Expr::var("h")),
            body: Box::new(access.clone()),
        }),
    );
    let coarse = |dom| {
        Ty::Index(DomExpr::Sublattice {
            dom: Box::new(dom),
            sublattice: sub,
        })
    };
    let inside = DomExpr::Intersect(
        Box::new(all.clone()),
        Box::new(DomExpr::Translate {
            dom: Box::new(all.clone()),
            shift: RatVec::from_ints(&[-1, -1]),
        }),
    );
    f.args = vec![
        ArgDecl::new("a", table(all.clone())),
        ArgDecl::new("x", coarse(inside)),
        ArgDecl::new("h", Ty::Coset(coset)),
    ];
    p.add_function(f);
    check(&p).unwrap();
    p.functions[0].args.pop();
    p.functions[0].body = Expr::new(ExprKind::CosetRuntimeSum {
        var: "g".into(),
        coset,
        body: Box::new(access),
    });
    check(&p).unwrap();
    p.functions[0].args[1].ty = coarse(all);
    assert!(matches!(
        check(&p).unwrap_err()[0].kind,
        TypeErrorKind::IndexOutOfBounds {
            witness_coords: Some(_),
            ..
        }
    ));
}

#[test]
fn coset_static_sum_expands_each_closed_sum() {
    let (mut p, all, sub, coset) = quotient_grid();
    let shifted = DomExpr::ShiftCoset {
        dom: Box::new(all),
        var: "g".into(),
        sign: -1,
    };
    let slice = DomExpr::Sublattice {
        dom: Box::new(shifted),
        sublattice: sub,
    };
    let body = closed(&slice, Expr::int(1));
    p.add_function(function(Ty::Int, body.clone()));
    assert!(
        check(&p).unwrap_err()[0]
            .to_string()
            .contains("coset shift")
    );
    p.functions[0].body = Expr::new(ExprKind::CosetStaticSum {
        var: "g".into(),
        coset,
        body: Box::new(body),
    });
    let checked = check(&p).unwrap();
    assert_eq!(checked.closed_sums.len(), 4);
    let tree = format!("{:?}", checked.elaborated.functions[0].body);
    assert!(!tree.contains("CosetStaticSum") && !tree.contains("ShiftCoset"));
    assert_eq!(tree.matches("Translate").count(), 4);
}

#[test]
fn coset_layout_and_unroll_limits() {
    let (mut p, all, sub, coset) = quotient_grid();
    let scaled = p.lattices[0].lattice.scale(&Rat::from(17)).unwrap();
    let big = p.add_lattice("large", SpaceId(0), scaled);
    let fine = p.add_lattice("fine", SpaceId(0), p.lattice(sub).lattice.dual().unwrap());
    let mut f = function(Ty::Int, Expr::new(ExprKind::CosetOrder(coset)));
    let layout = |sublattice| Ty::Table {
        dom: all.clone(),
        elem: Box::new(Ty::Int),
        layout: LayoutHint::Coset { sublattice },
    };
    f.args.push(ArgDecl::new("a", layout(sub)));
    p.add_function(f);
    check(&p).unwrap();
    for (id, message) in [(fine, "sublattice"), (big, "256")] {
        p.functions[0].args[0].ty = layout(id);
        assert!(check(&p).unwrap_err()[0].to_string().contains(message));
    }
    let large = p.add_coset("large_group", LatticeId(0), big);
    p.functions[0] = function(
        Ty::Int,
        Expr::new(ExprKind::CosetStaticSum {
            var: "g".into(),
            coset: large,
            body: Box::new(Expr::int(1)),
        }),
    );
    assert!(check(&p).unwrap_err()[0].to_string().contains("limit 64"));
}

#[test]
fn presburger_red_black_partition() {
    use PresburgerExpr as E;
    use PresburgerPred as P;
    let (mut p, all, ..) = grid();
    let lattice = LatticeId(0);
    let grid_id = p.add_dom("Grid", lattice, vec![ParamDecl::new("N")], all);
    let mut pieces = vec![];
    for (name, parity) in [("Red", 0), ("Black", 1)] {
        let mut pred = P::Compare {
            lhs: E::Mod(
                Box::new(E::Add(Box::new(E::Coord(0)), Box::new(E::Coord(1)))),
                2,
            ),
            rel: ConstraintRel::Eq,
            rhs: E::Const(Rat::from(parity)),
        };
        for axis in 0..2 {
            for (rel, rhs) in [
                (ConstraintRel::Ge, E::Const(Rat::zero())),
                (ConstraintRel::Le, E::Param("last".into())),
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
            lattice,
            vec![ParamDecl::new("last")],
            DomExpr::Presburger {
                lattice,
                param_names: vec!["last".into()],
                pred,
            },
        );
        pieces.push(DomExpr::Ref {
            id,
            param_args: vec![ParamAff {
                terms: vec![("N".into(), 1)],
                constant: -1,
            }],
        });
    }
    p.add_param_static_assert(ParamStaticAssert {
        params: vec![ParamDecl::new("N")],
        param_constraints: vec![],
        predicate: GeoPredicate::DomPartition {
            target: DomExpr::Ref {
                id: grid_id,
                param_args: vec![ParamAff::var("N")],
            },
            pieces,
            span: Span::default(),
        },
        span: Span::default(),
    });
    check(&p).unwrap();
    p.doms[2].expr = p.doms[1].expr.clone();
    assert!(matches!(
        check(&p).unwrap_err()[0].kind,
        TypeErrorKind::PredicateFailed { .. }
    ));
}

#[test]
fn coset_vector_conversion_is_elaborated() {
    let (mut p, _, _, coset) = quotient_grid();
    let ty = Ty::VecR {
        space: SpaceId(0),
        dim: 2,
    };
    let mut f = function(ty.clone(), Expr::new(ExprKind::IndexToVecR("g".into())));
    f.args.push(ArgDecl::new("g", Ty::Coset(coset)));
    p.add_function(f);
    assert!(matches!(
        check(&p).unwrap().elaborated.functions[0].body.kind,
        ExprKind::CosetToVecR(_)
    ));
    p.functions[0] = function(
        ty,
        Expr::new(ExprKind::CosetStaticSum {
            var: "g".into(),
            coset,
            body: Box::new(Expr::new(ExprKind::CosetToVecR(Box::new(Expr::var("g"))))),
        }),
    );
    assert!(matches!(
        check(&p).unwrap().elaborated.functions[0].body.kind,
        ExprKind::Binary(BinaryOp::VecAdd, ..)
    ));
}

#[test]
fn translated_fourier_binds_frequency_once_after_nested_kernel() {
    let nested = Expr::new(ExprKind::FourierEval {
        poly: triangle(),
        arg: Box::new(Expr::var("__toric_xi_0")),
        inverse: false,
    });
    let frequency = Expr::new(ExprKind::VecLit {
        space: SpaceId(0),
        elements: vec![Expr::unary(UnaryOp::Re, nested), Expr::float(0.0)],
    });
    for inverse in [false, true] {
        let mut program = geometry_program(
            2,
            Ty::Complex,
            ExprKind::FourierEval {
                poly: PolyExpr::Translate {
                    poly: Box::new(dilated(cube(2, 0))),
                    shift: RatVec::from_ints(&[1, -1]),
                },
                arg: Box::new(frequency.clone()),
                inverse,
            },
        );
        program.functions[0].args.push(ArgDecl::new(
            "__toric_xi_0",
            Ty::VecR {
                space: SpaceId(0),
                dim: 2,
            },
        ));
        let out = check(&program).unwrap();
        assert_eq!(out.fourier_kernels, 2);
        assert!((out.compiled_fourier[0].volume() - 0.5).abs() < 1e-10);
        assert!((out.compiled_fourier[1].volume() - 1.0).abs() < 1e-10);
        let ExprKind::Let {
            name, value, body, ..
        } = &out.elaborated.functions[0].body.kind
        else {
            panic!()
        };
        assert_ne!(name, "__toric_xi_0");
        assert_eq!(**value, frequency);
        let ExprKind::Binary(BinaryOp::Mul, phase, scaled) = &body.kind else {
            panic!()
        };
        let tau = std::f64::consts::TAU;
        let shift = Expr::new(ExprKind::VecLit {
            space: SpaceId(0),
            elements: vec![Expr::float(1.0), Expr::float(-1.0)],
        });
        assert_eq!(
            **phase,
            Expr::unary(
                UnaryOp::ExpI,
                Expr::binary(
                    BinaryOp::Mul,
                    Expr::float(if inverse { tau } else { -tau }),
                    Expr::binary(BinaryOp::Dot, shift, Expr::var(name))
                )
            )
        );
        let ExprKind::Binary(BinaryOp::Mul, _, kernel) = &scaled.kind else {
            panic!()
        };
        let ExprKind::FourierEval {
            poly,
            arg,
            inverse: sign,
        } = &kernel.kind
        else {
            panic!()
        };
        assert_eq!(*sign, inverse);
        assert!(!poly.mentions_param("t"));
        assert!(matches!(arg.kind, ExprKind::Binary(BinaryOp::VecScale, ..)));
        check(&out.elaborated).unwrap();
        program.functions[0].param_constraints.clear();
        assert!(
            check(&program).unwrap_err()[0]
                .to_string()
                .contains("positive")
        );
    }
}

fn unpack(name: &str, body: Expr) -> Expr {
    Expr::new(ExprKind::LetParam {
        name: name.into(),
        value: Box::new(Expr::int(1)),
        body: Box::new(body),
    })
}

#[test]
fn scoped_calls_require_the_correct_branch() {
    let mut program = Program::new();
    let mut needs = function(Ty::Int, Expr::param("N"));
    needs.name = "needs_two".into();
    needs.param_constraints = vec![ParamConstraint::ge("N", 2)];
    program.add_function(needs);
    let call = Expr::new(ExprKind::Call {
        func: "needs_two".into(),
        param_args: vec![ParamAff::var("n")],
        args: vec![],
    });
    program.add_function(function(Ty::Int, unpack("n", call.clone())));
    assert!(check(&program).is_err());
    for op in [BinaryOp::Ge, BinaryOp::Lt] {
        let (yes, no) = if op == BinaryOp::Ge {
            (call.clone(), Expr::int(0))
        } else {
            (Expr::int(0), call.clone())
        };
        program.functions[1].body = unpack(
            "n",
            Expr::new(ExprKind::If {
                cond: Box::new(Expr::binary(op, Expr::param("n"), Expr::int(2))),
                then_br: Box::new(yes),
                else_br: Box::new(no),
            }),
        );
        check(&program).unwrap();
    }
    program.functions[1].body = unpack("N", Expr::int(0));
    assert!(
        check(&program).unwrap_err()[0]
            .to_string()
            .contains("cannot shadow")
    );
}

#[test]
fn scoped_table_cannot_escape() {
    let (mut program, all, ..) = grid();
    let dom = DomExpr::PolyAtLattice {
        poly: PolyExpr::ParamBox {
            space: SpaceId(0),
            bounds: vec![(ParamAff::constant(0), ParamAff::var("n")); 2],
            half_open: true,
        },
        lattice: LatticeId(0),
    };
    program.add_function(function(
        table(all),
        unpack(
            "n",
            Expr::new(ExprKind::TableFor {
                var: "i".into(),
                dom,
                body: Box::new(Expr::int(1)),
                layout: LayoutHint::Affine,
            }),
        ),
    ));
    assert!(
        check(&program).unwrap_err()[0]
            .to_string()
            .contains("cannot escape")
    );
}

#[test]
fn partial_and_euclidean_guards() {
    use toric_typeck::{build_param_context, extend_param_context, refine_param_condition};
    let ctx = isl::Context::new();
    let parent = build_param_context(&ctx, &["N".into()], &[ParamConstraint::ge("N", 3)]).unwrap();
    assert!(extend_param_context(&parent, "").is_err());
    assert!(extend_param_context(&parent, "N").is_err());
    let context = extend_param_context(&parent, "n").unwrap();
    let expected = |pred: &str| {
        ctx.read_set(&format!("[N,n] -> {{ [] : N >= 3 and {pred} }}"))
            .unwrap()
    };
    let refine =
        |cond| refine_param_condition(&ctx, &["N".into(), "n".into()], &context, &cond).unwrap();
    let ge = Expr::binary(BinaryOp::Ge, Expr::param("n"), Expr::int(2));
    let partial = Expr::binary(BinaryOp::And, ge.clone(), Expr::var("flag"));
    let (yes, no) = refine(partial.clone());
    assert!(yes.is_equal(expected("n >= 2")).unwrap());
    assert!(no.is_equal(&context).unwrap());
    for guard in [
        Expr::unary(UnaryOp::Not, partial),
        Expr::binary(BinaryOp::Or, ge, Expr::var("flag")),
    ] {
        let (yes, no) = refine(guard);
        assert!(yes.is_equal(&context).unwrap() && no.is_equal(&context).unwrap());
    }
    let divisor = Expr::binary(BinaryOp::Sub, Expr::int(1), Expr::int(4));
    let test = |op| {
        Expr::binary(
            BinaryOp::Eq,
            Expr::binary(op, Expr::param("n"), divisor.clone()),
            Expr::int(1),
        )
    };
    let (yes, no) = refine(Expr::binary(
        BinaryOp::And,
        test(BinaryOp::Div),
        test(BinaryOp::Mod),
    ));
    assert!(yes.is_equal(expected("n = -2")).unwrap());
    assert!(no.is_equal(context.subtract(&yes).unwrap()).unwrap());
}

fn sampled_field() -> (Program, Ty, LatticeId) {
    let mut program = Program::new();
    let space = program.add_space("R", AmbientSpace::euclidean(1));
    let z = Lattice::standard(AmbientSpace::euclidean(1));
    let fine = program.add_lattice("fine", space, z.scale(&Rat::new(1, 2)).unwrap());
    let lattice = program.add_lattice("Z", space, z);
    let field = Ty::Bandlimited {
        poly: PolyExpr::BoxClosed {
            space,
            bounds: vec![(Rat::new(-1, 2), Rat::new(1, 2))],
        },
        lattice,
        window: cube(1, -1),
    };
    (program, field, fine)
}

#[test]
fn cross_band_packing_requires_finer_sampling() {
    let (mut program, field, fine) = sampled_field();
    let mut f = function(Ty::Complex, Expr::int(0));
    f.args.push(ArgDecl::new("signal", field));
    program.add_function(f);
    for inner in [false, true] {
        for resample in [false, true] {
            let sample = |field: Expr| {
                if resample {
                    Expr::new(ExprKind::BandlimitedResample {
                        field: Box::new(field),
                        out_lattice: fine,
                    })
                } else {
                    field
                }
            };
            let lhs = sample(Expr::var("signal"));
            let rhs = sample(Expr::new(ExprKind::BandlimitedModulate {
                field: Box::new(Expr::var("signal")),
                shift: RatVec::from_ints(&[1]),
            }));
            let f = &mut program.functions[0];
            f.body = if inner {
                f.ret_ty = Ty::Complex;
                Expr::new(ExprKind::BandlimitedInner {
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                })
            } else {
                f.ret_ty = Ty::Float;
                Expr::unary(UnaryOp::Norm, Expr::binary(BinaryOp::Add, lhs, rhs))
            };
            if resample {
                let result = check(&program).unwrap();
                check(&result.elaborated).unwrap();
            } else {
                let err = &check(&program).unwrap_err()[0];
                assert!(matches!(err.kind, TypeErrorKind::PackingFailed { .. }));
                assert!(
                    err.notes[0].contains("spectral union")
                        && err.notes[0].contains(" | ")
                        && err.notes[0].contains("Z.dual()")
                );
                assert!(err.helps[0].contains(".resample(...)"));
            }
        }
    }
}

#[test]
fn field_arithmetic_elaborates_and_rechecks() {
    let (mut program, field, _) = sampled_field();
    let signal = || Expr::var("signal");
    let mut f = function(field.clone(), signal());
    f.args.push(ArgDecl::new("signal", field));
    program.add_function(f);
    for body in [
        Expr::unary(UnaryOp::Neg, signal()),
        Expr::binary(BinaryOp::Mul, Expr::int(3), signal()),
        Expr::binary(BinaryOp::Mul, signal(), Expr::float(0.5)),
        Expr::binary(BinaryOp::Div, signal(), Expr::int(2)),
        Expr::binary(BinaryOp::Sub, signal(), signal()),
    ] {
        program.functions[0].body = body;
        let out = check(&program).unwrap();
        assert!(matches!(
            out.elaborated.functions[0].body.kind,
            ExprKind::BandlimitedScale { .. } | ExprKind::BandlimitedAdd { subtract: true, .. }
        ));
        check(&out.elaborated).unwrap();
    }
}

#[test]
fn invariant_types() {
    use LatticeInvariantOp as I;
    let (mut program, ..) = grid();
    for op in [
        I::KissingNumber,
        I::Lambda1,
        I::PackingRadius,
        I::PackingDensity,
        I::MinNormSq,
    ] {
        let ty = if op == I::KissingNumber {
            Ty::Int
        } else {
            Ty::Float
        };
        let mut f = function(
            ty,
            Expr::new(ExprKind::LatticeInvariant {
                op,
                lattice: LatticeId(0),
            }),
        );
        f.name = format!("{op:?}");
        program.add_function(f);
    }
    check(&program).unwrap();
}

#[test]
fn signed_similarity_and_zero_scale() {
    use toric_typeck::{build_param_context, resolve_similarity_expr};
    let ctx = isl::Context::new();
    let mut program = Program::new();
    program.add_space("E", AmbientSpace::euclidean(2));
    let names = ["t".to_owned()];
    let context = build_param_context(&ctx, &names, &[ParamConstraint::ge("t", 1)]).unwrap();
    let resolve = |factor| {
        resolve_similarity_expr(
            &ctx,
            &program,
            &PolyExpr::Scale {
                factor,
                poly: Box::new(PolyExpr::Translate {
                    poly: Box::new(dilated(triangle())),
                    shift: RatVec::from_ints(&[3, 1]),
                }),
            },
            &names,
            &context,
            "fourier",
        )
        .unwrap()
    };
    let negative = resolve(Rat::from(-2));
    let scale = Expr::binary(
        BinaryOp::Mul,
        Expr::float(1.0),
        Expr::unary(UnaryOp::IntToFloat, Expr::param("t")),
    );
    assert_eq!(
        negative.signed_scale,
        Expr::binary(BinaryOp::Mul, scale.clone(), Expr::float(-2.0))
    );
    assert_eq!(
        negative.abs_scale,
        Expr::binary(BinaryOp::Mul, scale, Expr::float(2.0))
    );
    assert_eq!(
        negative.shift.unwrap()[0],
        Expr::binary(BinaryOp::Mul, Expr::float(3.0), Expr::float(-2.0))
    );
    let zero = resolve(Rat::zero());
    assert!(zero.shift.is_none());
    assert_eq!(zero.base.intrinsic_dim().unwrap(), 0);
    assert_eq!(zero.signed_scale, Expr::float(1.0));
}

#[test]
fn empty_hausdorff_preserves_argument_without_kernel() {
    let arg = Expr::new(ExprKind::VecLit {
        space: SpaceId(0),
        elements: vec![Expr::float(0.0); 2],
    });
    let program = geometry_program(
        2,
        Ty::Complex,
        hfourier(dilated(PolyExpr::Empty(SpaceId(0))), arg.clone()),
    );
    let result = check(&program).unwrap();
    assert_eq!(result.fourier_kernels, 0);
    let ExprKind::Let { value, body, .. } = &result.elaborated.functions[0].body.kind else {
        panic!()
    };
    assert_eq!(**value, arg);
    assert_eq!(**body, Expr::complex(toric_geom::Complex::ZERO));
}

#[test]
fn mismatch_uses_declared_names() {
    let (mut program, field, _) = sampled_field();
    let space = program.add_space("Hex2", AmbientSpace::euclidean(2));
    let lattice = program.add_lattice("Grid", space, Lattice::standard(AmbientSpace::euclidean(2)));
    let id = program.add_dom(
        "Tri",
        lattice,
        vec![ParamDecl::new("t")],
        DomExpr::PolyAtLattice {
            poly: PolyExpr::BoxClosed {
                space,
                bounds: vec![(Rat::zero(), Rat::one()); 2],
            },
            lattice,
        },
    );
    let tri = table(DomExpr::Ref {
        id,
        param_args: vec![ParamAff::var("t")],
    });
    let mut f = function(tri, Expr::var("x"));
    f.params = vec![ParamDecl::new("t")];
    f.param_constraints.clear();
    f.args.push(ArgDecl::new("x", Ty::VecR { space, dim: 2 }));
    program.add_function(f);
    for (ty, name) in [(None, "Hex2"), (Some(field), "Bandlimited<")] {
        if let Some(ty) = ty {
            program.functions[0].args[0].ty = ty;
        }
        let err = &check(&program).unwrap_err()[0];
        let TypeErrorKind::TypeMismatch { expected, actual } = &err.kind else {
            panic!("{err:?}")
        };
        assert_eq!(expected, "Tri[t] => Int");
        assert!(actual.starts_with(name), "{actual}");
    }
}

#[test]
fn precondition_uses_caller_coordinates() {
    let mut p = Program::new();
    let mut needs_two = function(Ty::Int, Expr::param("t"));
    needs_two.name = "needs_two".into();
    needs_two.params = vec![ParamDecl::new("t")];
    needs_two.param_constraints = vec![ParamConstraint::ge("t", 1), ParamConstraint::ge("t", 2)];
    needs_two.span = Span::new(1, 30);
    let declaration = Span::new(12, 18);
    needs_two.param_constraints[1].span = declaration;
    p.add_function(needs_two);
    let mut caller = function(Ty::Int, Expr::int(0));
    caller.params = vec![ParamDecl::new("n")];
    p.add_function(caller);
    for offset in [0, 1] {
        let min = 1 - offset;
        let requirement = format!("n >= {}", min + 1);
        p.functions[1].param_constraints = vec![ParamConstraint::ge("n", min)];
        p.functions[1].body = Expr::new(ExprKind::Call {
            func: "needs_two".into(),
            param_args: vec![ParamAff::new(vec![("n".into(), 1)], offset)],
            args: vec![],
        });
        let err = &check(&p).unwrap_err()[0];
        assert_eq!(
            err.kind,
            TypeErrorKind::PreconditionFailed {
                target: "needs_two".into(),
                requirement: requirement.clone(),
                active_context: format!("{{ n : Int | n >= {min} }}"),
                counterexample: vec![("n".into(), min.to_string())]
            }
        );
        assert_eq!(err.secondary[0].span, declaration);
        assert!(err.helps[0].contains(&format!("if {requirement}")));
    }
}

#[test]
fn closed_sum_labels_inner_failure_and_outer_sum() {
    let inner = Span::new(20, 25);
    let outer = Span::new(1, 30);
    let mut square = Expr::binary(BinaryOp::Mul, theta(0), theta(0));
    square.span = inner;
    let mut lookup = read("A", &[0, 0]);
    lookup.span = inner;
    for (ty, body) in [
        (Ty::Complex, Expr::unary(UnaryOp::ExpI, square)),
        (Ty::Int, Expr::binary(BinaryOp::Add, Expr::int(1), lookup)),
    ] {
        let mut p = weight_program(ty, body);
        p.functions[0].body.span = outer;
        let err = &check(&p).unwrap_err()[0];
        assert!(
            matches!(err.kind, TypeErrorKind::NotAnalyticIntegrand { .. }),
            "{err:?}"
        );
        assert_eq!(err.span, inner);
        assert_eq!(err.secondary[0].span, outer);
        assert!(err.helps[0].contains("runtime `sum`"));
    }
}

#[test]
fn numeric_branch_joins() {
    for (target, other, cast) in [
        (Ty::Float, Expr::float(2.0), UnaryOp::IntToFloat),
        (
            Ty::Complex,
            Expr::complex(toric_geom::Complex::ONE),
            UnaryOp::FloatToComplex,
        ),
    ] {
        let (mut p, dom, inside, boundary) = grid();
        let branch = Expr::new(ExprKind::If {
            cond: Box::new(Expr::new(ExprKind::BoolLit(true))),
            then_br: Box::new(Expr::int(1)),
            else_br: Box::new(other.clone()),
        });
        let matched = Expr::new(ExprKind::TableMatch {
            var: "k".into(),
            dom: dom.clone(),
            layout: LayoutHint::Affine,
            arms: vec![(inside, other), (boundary, Expr::int(0))],
        });
        let ty = Ty::Table {
            dom,
            elem: Box::new(target.clone()),
            layout: LayoutHint::Affine,
        };
        p.add_function(function(
            Ty::Tuple(vec![target, ty]),
            Expr::new(ExprKind::Tuple(vec![branch, matched])),
        ));
        let out = check(&p).unwrap();
        let ExprKind::Tuple(items) = &out.elaborated.functions[0].body.kind else {
            panic!()
        };
        let ExprKind::If { then_br, .. } = &items[0].kind else {
            panic!()
        };
        let ExprKind::TableMatch { arms, .. } = &items[1].kind else {
            panic!()
        };
        for value in [then_br.as_ref(), &arms[1].1] {
            assert!(matches!(value.kind,ExprKind::Unary(op,_) if op==cast));
        }
        check(&out.elaborated).unwrap();
    }
}

#[test]
fn expected_types_and_implicit_call_parameters() {
    let (mut p, dom, ..) = grid();
    let mut callee = function(Ty::Complex, Expr::var("a"));
    callee.name = "convert".into();
    callee.args.push(ArgDecl::new("a", Ty::Float));
    callee.args.push(ArgDecl::new(
        "b",
        Ty::Table {
            dom: dom.clone(),
            elem: Box::new(Ty::Complex),
            layout: LayoutHint::Packed,
        },
    ));
    p.add_function(callee);
    let input = Expr::new(ExprKind::TableFor {
        var: "i".into(),
        dom,
        body: Box::new(Expr::int(1)),
        layout: LayoutHint::Affine,
    });
    let call = Expr::new(ExprKind::Call {
        func: "convert".into(),
        param_args: vec![],
        args: vec![Expr::int(2), input],
    });
    let body = Expr::new(ExprKind::Let {
        name: "x".into(),
        ty: Some(Ty::Float),
        value: Box::new(Expr::int(1)),
        body: Box::new(Expr::new(ExprKind::Tuple(vec![Expr::var("x"), call]))),
    });
    p.add_function(function(Ty::Tuple(vec![Ty::Float, Ty::Complex]), body));
    let out = check(&p).unwrap();
    let funcs = &out.elaborated.functions;
    assert!(matches!(
        funcs[0].body.kind,
        ExprKind::Unary(UnaryOp::FloatToComplex, _)
    ));
    let ExprKind::Let { value, body, .. } = &funcs[1].body.kind else {
        panic!()
    };
    assert!(matches!(
        value.kind,
        ExprKind::Unary(UnaryOp::IntToFloat, _)
    ));
    let ExprKind::Tuple(items) = &body.kind else {
        panic!()
    };
    let ExprKind::Call {
        param_args, args, ..
    } = &items[1].kind
    else {
        panic!()
    };
    assert_eq!(param_args, &[ParamAff::var("N")]);
    assert!(matches!(
        args[0].kind,
        ExprKind::Unary(UnaryOp::IntToFloat, _)
    ));
    let ExprKind::TableFor {
        layout: LayoutHint::Packed,
        body,
        ..
    } = &args[1].kind
    else {
        panic!()
    };
    assert!(matches!(
        body.kind,
        ExprKind::Unary(UnaryOp::FloatToComplex, _)
    ));
    check(&out.elaborated).unwrap();
    p.functions[1].params.clear();
    p.functions[1].param_constraints.clear();
    assert!(check(&p).is_err());
}

#[test]
fn bandlimited_sample_storage_and_promotion() {
    let (mut p, field, _) = sampled_field();
    let Ty::Bandlimited {
        poly,
        lattice,
        window,
    } = field.clone()
    else {
        panic!()
    };
    let dom = DomExpr::PolyAtLattice {
        poly: window.clone(),
        lattice,
    };
    let make = |samples| {
        Expr::new(ExprKind::BandlimitedMake {
            poly: poly.clone(),
            lattice,
            window: window.clone(),
            samples: Box::new(samples),
        })
    };
    let mut f = function(field, make(Expr::var("samples")));
    f.args.push(ArgDecl::new("samples", table(dom.clone())));
    p.add_function(f);
    for (elem, layout) in [
        (Ty::Int, LayoutHint::Affine),
        (Ty::Complex, LayoutHint::Packed),
    ] {
        p.functions[0].args[0].ty = Ty::Table {
            dom: dom.clone(),
            elem: Box::new(elem),
            layout,
        };
        let out = check(&p).unwrap();
        let ExprKind::BandlimitedMake { samples, .. } = &out.elaborated.functions[0].body.kind
        else {
            panic!()
        };
        let ExprKind::Let { value, body, .. } = &samples.kind else {
            panic!()
        };
        assert!(matches!(&value.kind,ExprKind::Var(n) if n=="samples"));
        assert!(matches!(
            body.kind,
            ExprKind::TableFor {
                layout: LayoutHint::Affine,
                ..
            }
        ));
        check(&out.elaborated).unwrap();
    }
    p.functions[0].body = make(Expr::new(ExprKind::TableFor {
        var: "n".into(),
        dom,
        layout: LayoutHint::Affine,
        body: Box::new(Expr::int(1)),
    }));
    let out = check(&p).unwrap();
    let ExprKind::BandlimitedMake { samples, .. } = &out.elaborated.functions[0].body.kind else {
        panic!()
    };
    let ExprKind::TableFor { body, .. } = &samples.kind else {
        panic!()
    };
    assert!(matches!(
        body.kind,
        ExprKind::Unary(UnaryOp::FloatToComplex, _)
    ));
    check(&out.elaborated).unwrap();
}

#[test]
fn vector_division_coordinates_and_squared_norms() {
    let (mut p, field, _) = sampled_field();
    let coord = |axis| {
        Expr::new(ExprKind::VecCoord {
            vec: Box::new(Expr::var("v")),
            axis,
        })
    };
    let squared = |x| Expr::unary(UnaryOp::NormSq, x);
    let quotient = Expr::binary(BinaryOp::Div, Expr::var("v"), Expr::int(3));
    let values = vec![
        coord(0),
        squared(Expr::var("v")),
        squared(quotient),
        squared(Expr::var("z")),
        squared(Expr::var("band")),
    ];
    let mut f = function(
        Ty::Tuple(vec![Ty::Float; values.len()]),
        Expr::new(ExprKind::Tuple(values)),
    );
    f.args.push(ArgDecl::new(
        "v",
        Ty::VecR {
            space: SpaceId(0),
            dim: 1,
        },
    ));
    f.args.push(ArgDecl::new("z", Ty::Complex));
    f.args.push(ArgDecl::new("band", field));
    p.add_function(f);
    let out = check(&p).unwrap();
    let ExprKind::Tuple(items) = &out.elaborated.functions[0].body.kind else {
        panic!()
    };
    assert!(matches!(items[1].kind, ExprKind::Binary(BinaryOp::Dot, ..)));
    let ExprKind::Let { value, body, .. } = &items[2].kind else {
        panic!()
    };
    assert!(matches!(body.kind, ExprKind::Binary(BinaryOp::Dot, ..)));
    let ExprKind::Binary(BinaryOp::VecScale, scalar, vector) = &value.kind else {
        panic!()
    };
    assert!(matches!(vector.kind, ExprKind::Var(_)));
    assert!(
        matches!(&scalar.kind,ExprKind::Binary(BinaryOp::Div,_,den) if matches!(den.kind,ExprKind::Unary(UnaryOp::IntToFloat,_)))
    );
    for item in &items[3..] {
        assert!(matches!(item.kind, ExprKind::Unary(UnaryOp::NormSq, _)));
    }
    check(&out.elaborated).unwrap();
    p.functions[0].ret_ty = Ty::Float;
    p.functions[0].body = coord(1);
    assert!(
        format!("{:?}", check(&p).unwrap_err())
            .contains("vector coordinate index 1 out of range for dimension 1")
    );
}

#[test]
fn closed_index_squared_norm_is_a_direct_dot_product() {
    let p = weight_program(Ty::Float, Expr::unary(UnaryOp::NormSq, Expr::var("k")));
    let out = check(&p).unwrap();
    assert_eq!(out.closed_sums.len(), 1);
    let ExprKind::ClosedSum { body, .. } = &out.elaborated.functions[0].body.kind else {
        panic!()
    };
    let ExprKind::Binary(BinaryOp::Dot, left, right) = &body.kind else {
        panic!()
    };
    for arg in [left, right] {
        assert!(matches!(&arg.kind,ExprKind::IndexToVecR(n) if n=="k"));
    }
    check(&out.elaborated).unwrap();
}

#[test]
fn coset_vector_operands_and_table_widening() {
    let (mut p, _, _, coset) = quotient_grid();
    let value = || Expr::var("g");
    for body in [
        Expr::unary(UnaryOp::Norm, value()),
        Expr::unary(UnaryOp::NormSq, value()),
        Expr::new(ExprKind::VecCoord {
            vec: Box::new(value()),
            axis: 1,
        }),
    ] {
        let ty = Ty::CosetTable {
            coset,
            elem: Box::new(Ty::Complex),
        };
        let expr = Expr::new(ExprKind::CosetFor {
            var: "g".into(),
            coset,
            body: Box::new(body),
        });
        p.functions = vec![function(ty, expr)];
        let out = check(&p).unwrap();
        let ExprKind::CosetFor { body, .. } = &out.elaborated.functions[0].body.kind else {
            panic!()
        };
        assert!(matches!(
            body.kind,
            ExprKind::Unary(UnaryOp::FloatToComplex, _)
        ));
        check(&out.elaborated).unwrap();
    }
}

#[test]
fn coercion_rejects_narrowing_and_wrong_domains() {
    let (mut p, all, inside, _) = grid();
    p.add_function(function(Ty::Int, Expr::float(1.0)));
    assert!(check(&p).is_err());
    p.functions[0] = function(
        Ty::Table {
            dom: all,
            elem: Box::new(Ty::Float),
            layout: LayoutHint::Packed,
        },
        Expr::new(ExprKind::TableFor {
            var: "i".into(),
            dom: inside,
            layout: LayoutHint::Affine,
            body: Box::new(Expr::int(1)),
        }),
    );
    assert!(check(&p).is_err());
}

fn test_block(body: Expr) -> TestDef {
    TestDef {
        name: "example".into(),
        body,
        span: Span::new(1, 20),
    }
}

fn near(lhs: Expr, rhs: Expr, tol: Expr) -> Expr {
    Expr::new(ExprKind::Assert(AssertKind::Near {
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
        tol: Box::new(tol),
    }))
}

fn equality(lhs: Expr, rhs: Expr) -> Expr {
    Expr::new(ExprKind::Assert(AssertKind::Eq(
        Box::new(lhs),
        Box::new(rhs),
    )))
}

#[test]
fn assertion_promotions_and_tuple_equality() {
    let boolean = Expr::new(ExprKind::BoolLit(true));
    let tuple = Expr::new(ExprKind::Tuple(vec![boolean.clone(), Expr::int(1)]));
    let real = Expr::unary(UnaryOp::IntToFloat, Expr::int(1));
    let complex = Expr::unary(UnaryOp::FloatToComplex, real.clone());
    for (body, expected) in [
        (
            equality(Expr::int(1), complex.clone()),
            equality(complex.clone(), complex.clone()),
        ),
        (
            near(Expr::int(1), Expr::float(1.), Expr::int(1)),
            near(real.clone(), Expr::float(1.), real.clone()),
        ),
        (
            near(Expr::int(1), Expr::int(1), Expr::int(1)),
            near(real.clone(), real.clone(), real.clone()),
        ),
        (
            near(complex.clone(), Expr::int(1), real.clone()),
            near(complex.clone(), complex, real),
        ),
    ] {
        let mut p = Program::new();
        p.tests.push(test_block(body));
        assert_eq!(check(&p).unwrap().elaborated.tests[0].body, expected);
    }
    let mut p = Program::new();
    p.tests.push(test_block(equality(tuple.clone(), tuple)));
    check(&p).unwrap();
    p.tests[0].body = Expr::new(ExprKind::Assert(AssertKind::Bool(Box::new(boolean))));
    check(&p).unwrap();
}

#[test]
fn invalid_assertions_and_test_results() {
    let boolean = Expr::new(ExprKind::BoolLit(false));
    for body in [
        Expr::new(ExprKind::Assert(AssertKind::Bool(Box::new(Expr::int(1))))),
        equality(boolean.clone(), Expr::int(1)),
        near(Expr::int(1), Expr::int(1), boolean.clone()),
        Expr::int(1),
    ] {
        let mut p = Program::new();
        p.tests.push(test_block(body));
        let errors = check(&p).unwrap_err();
        assert!(matches!(errors[0].kind, TypeErrorKind::TypeMismatch { .. }));
        assert_eq!(errors[0].span, p.tests[0].span);
        if matches!(p.tests[0].body.kind, ExprKind::IntLit(_)) {
            assert!(errors[0].to_string().contains("expected (), got Int"));
        }
    }
    let mut p = Program::new();
    p.tests
        .push(test_block(near(boolean.clone(), boolean, Expr::float(0.))));
    assert!(
        check(&p).unwrap_err()[0]
            .to_string()
            .contains("assert_near! expects")
    );
    let mut second = p.tests[0].clone();
    second.span = Span::new(30, 40);
    p.tests.push(second);
    let errors = check(&p).unwrap_err();
    assert_eq!(errors[0].span, p.tests[1].span);
    assert!(errors[0].to_string().contains("duplicate test `example`"));
}

fn zero_vector(dim: usize) -> Expr {
    Expr::new(ExprKind::VecLit {
        space: SpaceId(0),
        elements: vec![Expr::float(0.); dim],
    })
}

#[test]
fn near_converts_index_to_vector() {
    let (mut p, all, ..) = grid();
    let mut f = function(
        Ty::Tuple(vec![]),
        near(zero_vector(2), Expr::var("k"), Expr::float(0.)),
    );
    f.args.push(ArgDecl::new("k", Ty::Index(all)));
    p.add_function(f);
    assert_eq!(
        check(&p).unwrap().elaborated.functions[0].body,
        near(
            zero_vector(2),
            Expr::new(ExprKind::IndexToVecR("k".into())),
            Expr::float(0.)
        )
    );
}

#[test]
fn test_kernels_follow_assertion_operand_order() {
    let (mut p, ..) = grid();
    let kernel = |poly| {
        Expr::new(ExprKind::FourierEval {
            poly,
            arg: Box::new(zero_vector(2)),
            inverse: false,
        })
    };
    let dom = DomExpr::PolyAtLattice {
        poly: cube(2, 0),
        lattice: LatticeId(0),
    };
    p.tests.push(test_block(near(
        kernel(triangle()),
        kernel(cube(2, 0)),
        closed(&dom, Expr::int(1)),
    )));
    let out = check(&p).unwrap();
    assert_eq!(out.closed_sums.len(), 1);
    assert_eq!(out.compiled_fourier.len(), 2);
    assert!((out.compiled_fourier[0].volume() - 0.5).abs() < 1e-10);
    assert!((out.compiled_fourier[1].volume() - 1.).abs() < 1e-10);
}

#[test]
fn evaluation_entries_infer_and_record_result_types() {
    let (mut p, field, _) = sampled_field();
    let Ty::Bandlimited {
        poly,
        lattice,
        window,
    } = field.clone()
    else {
        panic!()
    };
    let dom = DomExpr::PolyAtLattice {
        poly: window.clone(),
        lattice,
    };
    let samples = Expr::new(ExprKind::TableFor {
        var: "n".into(),
        dom: dom.clone(),
        layout: LayoutHint::Affine,
        body: Box::new(Expr::int(1)),
    });
    let make = Expr::new(ExprKind::BandlimitedMake {
        poly,
        lattice,
        window,
        samples: Box::new(samples.clone()),
    });
    let mut expected = vec![];
    for (name, body, ty) in [
        ("__toric_eval_entry", Expr::int(1), Ty::Int),
        (
            "__toric_eval_entry1",
            zero_vector(1),
            Ty::VecR {
                space: SpaceId(0),
                dim: 1,
            },
        ),
        ("__toric_eval_entry2", samples, table(dom)),
        ("__toric_eval_entry3", make, field),
    ] {
        let mut f = function(Ty::Tuple(vec![]), body);
        f.name = name.into();
        f.params.clear();
        f.param_constraints.clear();
        p.add_function(f);
        expected.push((name.to_owned(), ty));
    }
    let out = check(&p).unwrap();
    assert_eq!(out.func_types, expected);
    for (f, (_, ty)) in out.elaborated.functions.iter().zip(expected) {
        assert_eq!(f.ret_ty, ty);
    }
    p.functions.push(p.functions[0].clone());
    assert!(
        check(&p).unwrap_err()[0]
            .to_string()
            .contains("duplicate function")
    );
}
