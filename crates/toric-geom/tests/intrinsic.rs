use isl::Context;
use std::f64::consts::TAU;
use toric_geom::*;

#[test]
fn dimensions() -> GeomResult<()> {
    let ctx = Context::new();
    assert_eq!(
        NncPoly::universe(&ctx, AmbientSpace::euclidean(8)).intrinsic_dim()?,
        8
    );
    let e8 = Lattice::e8().voronoi_cell(&ctx)?;
    assert_eq!(e8.intrinsic_dim()?, 8);
    assert_eq!(e8.boundary()?.intrinsic_dim()?, 7);
    Ok(())
}

fn hull(ctx: &Context, vs: &[[i64; 3]]) -> GeomResult<NncPoly> {
    NncPoly::from_vertices(
        ctx,
        AmbientSpace::euclidean(3),
        &vs.iter().map(|v| RatVec::from_ints(v)).collect::<Vec<_>>(),
    )
}

fn rect(ctx: &Context, bounds: &[(i64, i64)]) -> GeomResult<NncPoly> {
    NncPoly::box_closed(
        ctx,
        AmbientSpace::euclidean(bounds.len()),
        &bounds
            .iter()
            .map(|&(a, b)| (a.into(), b.into()))
            .collect::<Vec<_>>(),
    )
}

fn stokes(poly: &NncPoly, xi: &[f64], tangent: &[f64]) -> GeomResult<()> {
    let transform = PolyFourier::compile_hausdorff(poly)?;
    let value = transform.eval(xi)?;
    assert!((value - transform.eval_combinatorial_divergence(xi, 1e-13)?).norm() < 1e-11);
    let mut flux = vec![Complex::ZERO; xi.len()];
    for (facet, n) in poly.oriented_facets()? {
        let surface = PolyFourier::compile_hausdorff(&facet)?.eval(xi)?;
        for (x, u) in flux.iter_mut().zip(n) {
            *x = *x + surface * u;
        }
    }
    for (actual, t) in flux.iter().zip(tangent) {
        let expected = value * Complex::new(0., -TAU * t);
        assert!(
            (*actual - expected).norm() < 1e-11,
            "{actual} != {expected}"
        );
    }
    Ok(())
}

#[test]
fn permutohedron() -> GeomResult<()> {
    let ctx = Context::new();
    let p = hull(
        &ctx,
        &[
            [1, 2, 3],
            [1, 3, 2],
            [2, 1, 3],
            [2, 3, 1],
            [3, 1, 2],
            [3, 2, 1],
        ],
    )?;
    assert_eq!(p.intrinsic_dim()?, 2);
    assert_eq!(p.coord_volume()?, Rat::zero());
    let area = 3. * 3f64.sqrt();
    assert!((p.hausdorff_volume()? - area).abs() < 1e-12);
    let boundary = p.boundary()?;
    assert_eq!(boundary.intrinsic_dim()?, 1);
    assert!(boundary.is_equal(&p.closure()?.subtract(&p.rel_int()?)?)?);
    assert!((boundary.hausdorff_volume()? - 6. * 2f64.sqrt()).abs() < 1e-12);
    let f = PolyFourier::compile_hausdorff(&p)?;
    assert_eq!(f.intrinsic_dim(), 2);
    assert!((f.eval(&[0.; 3])? - Complex::from_real(area)).norm() < 1e-12);
    assert!((f.eval(&[0.37; 3])? - Complex::exp_i(-TAU * 6. * 0.37) * area).norm() < 1e-12);
    stokes(&p, &[0.13, 0.27, -0.1], &[0.03, 0.17, -0.2])
}

#[test]
fn points_and_overlaps() -> GeomResult<()> {
    let ctx = Context::new();
    let point = hull(&ctx, &[[1, 2, 3]])?;
    assert_eq!(point.intrinsic_dim()?, 0);
    assert_eq!(point.hausdorff_volume()?, 1.);
    let empty = point.boundary()?;
    assert_eq!(empty.intrinsic_dim()?, -1);
    assert!(empty.boundary()?.is_empty()?);
    assert_eq!(PolyFourier::compile_hausdorff(&empty)?.intrinsic_dim(), -1);
    let f = PolyFourier::compile_hausdorff(&point.union(&point)?)?;
    assert_eq!(f.simplices().len(), 1);
    assert!((f.eval(&[0.1, 0.2, 0.3])? - Complex::exp_i(-TAU * 1.4)).norm() < 1e-12);
    let a = hull(&ctx, &[[0, 0, 6], [3, 0, 3], [0, 3, 3]])?;
    let b = a.translate(&RatVec::from_ints(&[1, 0, -1]))?;
    let total =
        a.hausdorff_volume()? + b.hausdorff_volume()? - a.intersect(&b)?.hausdorff_volume()?;
    assert!((a.union(&b)?.union(&point)?.hausdorff_volume()? - total).abs() < 1e-12);
    let segment = hull(&ctx, &[[0, 0, 0], [1, 1, 0]])?;
    stokes(&segment, &[0.1, 0.3, 0.5], &[0.2, 0.2, 0.])
}

#[test]
fn vector_stokes() -> GeomResult<()> {
    let ctx = Context::new();
    let pyramid = hull(
        &ctx,
        &[[0, 0, 0], [2, 0, 0], [0, 2, 0], [2, 2, 0], [1, 1, 2]],
    )?;
    let xi = [0.19, -0.21, 0.31];
    stokes(&pyramid, &xi, &xi)?;
    let xi = [0.19, -0.21];
    let l = rect(&ctx, &[(0, 2), (0, 1)])?.union(&rect(&ctx, &[(0, 1), (0, 2)])?)?;
    stokes(&l, &xi, &xi)?;
    let adjacent = rect(&ctx, &[(0, 1), (0, 1)])?.union(&rect(&ctx, &[(1, 2), (0, 1)])?)?;
    assert!((adjacent.boundary()?.hausdorff_volume()? - 6.).abs() < 1e-12);
    stokes(&Lattice::hexagonal_a2().voronoi_cell(&ctx)?, &xi, &xi)
}

#[test]
fn polar_duality() -> GeomResult<()> {
    let ctx = Context::new();
    let cube = rect(&ctx, &[(-1, 1); 3])?;
    assert_eq!(cube.polar()?.coord_volume()?, Rat::new(4, 3));
    assert_eq!(cube.boundary()?.intrinsic_dim()?, 2);
    assert!((cube.boundary()?.hausdorff_volume()? - 24.).abs() < 1e-12);
    for p in [
        cube,
        Lattice::checkerboard_d(4)?.voronoi_cell(&ctx)?,
        Lattice::hexagonal_a2().voronoi_cell(&ctx)?,
    ] {
        assert!(p.polar()?.polar()?.is_equal(&p)?);
    }
    let l = rect(&ctx, &[(-1, 2), (-1, 1)])?.union(&rect(&ctx, &[(-1, 1), (-1, 2)])?)?;
    assert!(l.polar()?.polar()?.is_equal(&l.convex_hull()?)?);
    assert!(
        matches!(rect(&ctx,&[(0,1);2])?.polar(),Err(GeomError::InvalidInput(msg)) if msg.contains("origin"))
    );
    Ok(())
}

#[test]
fn coplanar_seams_and_parameter_fibers() -> GeomResult<()> {
    let ctx = Context::new();
    let left = rect(&ctx, &[(0, 1), (0, 1), (2, 2)])?;
    let both = left.union(&left.translate(&RatVec::from_ints(&[1, 0, 0]))?)?;
    assert!((both.boundary()?.hausdorff_volume()? - 6.).abs() < 1e-12);
    assert_eq!(both.oriented_facets()?.len(), 6);
    let interval = NncPoly::from_param_halfspaces(
        &ctx,
        AmbientSpace::euclidean(1),
        vec!["t".into()],
        &[
            ParamHalfSpace::new(
                RatVec::from_ints(&[1]),
                RatVec::zeros(1),
                ConstraintRel::Ge,
                Rat::zero(),
            ),
            ParamHalfSpace::new(
                RatVec::from_ints(&[1]),
                RatVec::from_ints(&[1]),
                ConstraintRel::Le,
                Rat::zero(),
            ),
        ],
    )?;
    assert!(interval.convex_hull()?.is_equal(&interval)?);
    let ends = interval.boundary()?.intersect_integer_lattice()?;
    for (t, count) in [(0, 0), (1, 2), (3, 2)] {
        let fiber = ends
            .clone()
            .fix_val(isl::SetDim::Param, 0, t)?
            .project_out(isl::SetDim::Param, 0, 1)?;
        assert_eq!(fiber.count_val()?, ctx.val(count));
    }
    Ok(())
}

#[test]
fn metric_jacobians_and_validation() -> GeomResult<()> {
    let ctx = Context::new();
    let space = AmbientSpace::hexagonal_a2();
    let segment = NncPoly::from_vertices(
        &ctx,
        space.clone(),
        &[RatVec::zeros(2), RatVec::from_ints(&[1, 1])],
    )?;
    let f = PolyFourier::compile_hausdorff(&segment)?;
    let s = &f.simplices()[0];
    assert_eq!(s.exact_det_abs, Rat::zero());
    assert_eq!(s.exact_jacobian_sq, Rat::from(3));
    assert_eq!(s.eval(&[0.; 2]), Complex::ZERO);
    assert_eq!(s.eval_metric(&[0.; 2]), Complex::from_real(3f64.sqrt()));
    let square = NncPoly::box_closed(
        &ctx,
        space.clone(),
        &[(0.into(), 1.into()), (0.into(), 1.into())],
    )?;
    for s in PolyFourier::compile(&square)?.simplices() {
        assert_eq!(s.exact_det_abs, Rat::one());
        assert_eq!(s.exact_jacobian_sq, Rat::new(3, 4));
    }
    let empty = NncPoly::empty(&ctx, space.clone());
    assert!(matches!(empty.polar(), Err(GeomError::InvalidInput(_))));
    assert!(matches!(
        empty.oriented_facets(),
        Err(GeomError::InvalidInput(_))
    ));
    let unbounded = NncPoly::universe(&ctx, space.clone());
    assert!(matches!(
        unbounded.polar(),
        Err(GeomError::UnboundedPolytope)
    ));
    assert!(matches!(
        PolyFourier::compile_hausdorff(&unbounded),
        Err(GeomError::UnboundedPolytope)
    ));
    let param = NncPoly::from_param_halfspaces(&ctx, space, vec!["t".into()], &[])?;
    assert!(matches!(
        param.intrinsic_dim(),
        Err(GeomError::ParametricNotSupported("intrinsic_dim"))
    ));
    assert!(matches!(
        param.polar(),
        Err(GeomError::ParametricNotSupported("polar"))
    ));
    assert!(matches!(
        param.oriented_facets(),
        Err(GeomError::ParametricNotSupported("oriented_facets"))
    ));
    assert!(matches!(
        param.hausdorff_volume(),
        Err(GeomError::ParametricNotSupported("fourier"))
    ));
    Ok(())
}
