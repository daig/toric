use isl::{Context, Map, Point, PwQPolynomial, QPolynomial, Set, SetDim, SpaceDim};
use toric_geom::{
    AffCoordMode::{Ambient, Component},
    AmbientSpace, BijectivityFailure, Complex, CoverageError, DiscreteBrion, Dom, GeomError,
    GeomResult, Lattice, Morphism, MorphismFailure, PresburgerExpr as E, Rat, RatVec, ehrhart_card,
};

fn standard(dim: usize) -> Lattice {
    Lattice::standard(AmbientSpace::euclidean(dim))
}

fn domain(ctx: &Context, lattice: Lattice, input: &str) -> Dom {
    let set = ctx.read_set(input).unwrap();
    let names = (0..set.space().n_param())
        .map(|i| set.space().dim_name(SpaceDim::Param, i).unwrap().to_owned())
        .collect();
    Dom::from_lattice_coords(lattice, names, set).unwrap()
}

fn components(source: &Dom, target: &Dom, outputs: &[E]) -> GeomResult<Morphism> {
    Morphism::from_quasi_affine(source.clone(), target.clone(), outputs, Component)
}

fn failure(result: GeomResult<Morphism>) -> MorphismFailure {
    match result.unwrap_err() {
        GeomError::Morphism(err) => *err,
        other => panic!("expected morphism failure, got {other}"),
    }
}

fn add(a: E, b: E) -> E {
    E::Add(Box::new(a), Box::new(b))
}

fn offset(i: usize, shift: i64) -> E {
    add(E::Coord(i), E::Const(shift.into()))
}

fn scale(factor: Rat, expr: E) -> E {
    E::Scale(factor, Box::new(expr))
}

fn div(i: usize, m: i64) -> E {
    E::Div(Box::new(E::Coord(i)), m)
}

fn modulo(i: usize, m: i64) -> E {
    E::Mod(Box::new(E::Coord(i)), m)
}

fn evaluate(poly: &PwQPolynomial, values: &[i64]) -> i64 {
    let space = poly.domain_space().clone().try_into_set().unwrap();
    let point = Point::new(space, 1, poly.ctx().int_vec(values.iter().copied()));
    poly.eval(&point).unwrap().to_i64().unwrap()
}

fn check_context(fiber: &Dom, context: &Set) -> GeomResult<()> {
    assert_eq!(fiber.param_names(), ["N", "y"]);
    assert!(context.space().is_proper_set());
    assert_eq!(context.set_space().n_set(), 0);
    assert!(context.space().has_equal_params(fiber.raw_coords().space()));
    let expected = fiber
        .ctx()
        .read_set("[N,y] -> { [] : 0 <= y <= 2*N }")
        .unwrap();
    assert!(context.is_equal(expected)?);
    assert!(fiber.is_equal(&fiber.intersect_params(context)?)?);
    Ok(())
}

#[test]
fn convolution_fibers() -> GeomResult<()> {
    let ctx = Context::new();
    let square = domain(&ctx, standard(2), "[N] -> { [u,v] : 0<=u<=N and 0<=v<=N }");
    let sums = domain(&ctx, standard(1), "[N] -> { [s] : 0<=s<=2*N }");
    let addition = components(&square, &sums, &[add(E::Coord(0), E::Coord(1))])?;
    let (fiber, context) = addition.fiber(&["y".into()])?;
    check_context(&fiber, &context)?;
    let brion = DiscreteBrion::compile(&fiber)?;
    let card = brion.ehrhart_card()?;
    let u = QPolynomial::var_on_domain(fiber.raw_coords().set_space(), SetDim::Set, 0);
    let moment = brion.polynomial_sum(&u)?;
    for n in 0..=8 {
        for y in -1..=2 * n + 1 {
            let params = [n, y];
            let count = (1 + y.min(2 * n - y)).max(0);
            assert_eq!(evaluate(&card, &params), count, "{params:?}");
            let expected = y * count / 2;
            assert_eq!(evaluate(&moment, &params), expected, "{params:?}");
            let actual = brion.eval_monomial_exp_sum_eta(&params, &[1, 0], &[0., 0.])?;
            assert!((actual - Complex::ONE * expected as f64).norm() < 1e-10);
        }
    }
    Ok(())
}

#[test]
fn parity_fibers_keep_the_whole_target_context() -> GeomResult<()> {
    let ctx = Context::new();
    let line = domain(&ctx, standard(1), "[N] -> { [u] : 0<=u<=N }");
    let target = domain(&ctx, standard(1), "[N] -> { [s] : 0<=s<=2*N }");
    let double = components(&line, &target, &[scale(2.into(), E::Coord(0))])?;
    let (fiber, context) = double.fiber(&["y".into()])?;
    check_context(&fiber, &context)?;
    let card = ehrhart_card(&fiber)?;
    let brion = DiscreteBrion::compile(&fiber)?;
    let u = QPolynomial::var_on_domain(fiber.raw_coords().set_space(), SetDim::Set, 0);
    let moment = brion.polynomial_sum(&u)?;
    for n in 0..=8 {
        for y in -2..=2 * n + 2 {
            let params = [n, y];
            let count = i64::from((0..=2 * n).contains(&y) && y % 2 == 0);
            assert_eq!(evaluate(&card, &params), count, "{params:?}");
            assert_eq!(evaluate(&moment, &params), y / 2 * count, "{params:?}");
            let actual = brion.eval_monomial_exp_sum_eta(&params, &[0], &[0.5])?;
            let sign = if y % 4 == 0 { 1. } else { -1. };
            assert!((actual - Complex::ONE * (count as f64 * sign)).norm() < 1e-10);
        }
    }
    Ok(())
}

#[test]
fn symbolic_tile_and_inverse() -> GeomResult<()> {
    let ctx = Context::new();
    let line = domain(&ctx, standard(1), "[N] -> { [i] : N>=1 and 0<=i<4*N }");
    let tile = domain(
        &ctx,
        standard(2),
        "[N] -> { [a,b] : N>=1 and 0<=a<N and 0<=b<4 }",
    );
    let tile4 = components(&line, &tile, &[div(0, 4), modulo(0, 4)])?;
    assert!(tile4.is_bijective()?);
    let (fiber, context) = tile4.fiber(&["q".into(), "r".into()])?;
    let expected = ctx
        .read_set("[N,q,r] -> { [i] : 0<=q<N and 0<=r<4 and i=4*q+r }")
        .unwrap();
    assert!(fiber.raw_coords().is_equal(expected)?);
    assert!(
        context.is_equal(
            ctx.read_set("[N,q,r] -> { [] : 0<=q<N and 0<=r<4 }")
                .unwrap()
        )?
    );
    let inv = tile4.inverse()?;
    assert!(
        tile4
            .then(&inv)?
            .graph()
            .is_equal(Morphism::identity(&line)?.graph())?
    );
    assert!(
        inv.then(&tile4)?
            .graph()
            .is_equal(Morphism::identity(&tile)?.graph())?
    );
    assert_eq!(inv.apply_lattice_point(&[3], &[2, 3])?, [11]);
    let roundtrip = Morphism::from_pw_multi_aff(line, tile, tile4.as_pw_multi_aff()?)?;
    assert!(roundtrip.graph().is_equal(tile4.graph())?);
    Ok(())
}

#[test]
fn euclidean_division_and_remainder() -> GeomResult<()> {
    let ctx = Context::new();
    let line = Dom::universe(&ctx, standard(1));
    let plane = Dom::universe(&ctx, standard(2));
    for m in [-4, 3, -1, 1, i64::MIN] {
        let f = components(&line, &plane, &[div(0, m), modulo(0, m)])?;
        for x in -12_i64..=12 {
            assert_eq!(
                f.apply_lattice_point(&[], &[x])?,
                [x.div_euclid(m), x.rem_euclid(m)]
            );
        }
    }
    let half = scale(Rat::new(1, 2), E::Coord(0));
    for bad in [
        div(0, 0),
        modulo(0, 0),
        E::Div(Box::new(half.clone()), 2),
        E::Mod(Box::new(half.clone()), -2),
        E::Param("missing".into()),
    ] {
        assert!(matches!(
            components(&line, &line, &[bad]),
            Err(GeomError::InvalidInput(_))
        ));
    }
    let whole = add(half.clone(), half.clone());
    let normalized = components(&line, &line, &[E::Div(Box::new(whole), -3)])?;
    assert_eq!(normalized.apply_lattice_point(&[], &[-7])?, [3]);
    let MorphismFailure::NotTotalOrNonIntegral { missing_source } =
        failure(components(&line, &line, &[half]))
    else {
        panic!()
    };
    assert_eq!(missing_source.lattice_coords[0].rem_euclid(2), 1);
    Ok(())
}

fn ambient_identity(source: &Dom, target: &Dom) -> GeomResult<Morphism> {
    let outputs = (0..source.dim()).map(E::Coord).collect::<Vec<_>>();
    Morphism::from_quasi_affine(source.clone(), target.clone(), &outputs, Ambient)
}

#[test]
fn ambient_and_component_modes_on_even_lattice() -> GeomResult<()> {
    let ctx = Context::new();
    let even = standard(2).scale(&2.into())?;
    let coarse = domain(&ctx, even, "{ [i,j] : -2<=i<=2 and -2<=j<=2 }");
    let fine = domain(&ctx, standard(2), "{ [i,j] : -4<=i<=4 and -4<=j<=4 }");
    let inclusion = ambient_identity(&coarse, &fine)?;
    let index_map = components(&coarse, &fine, &[E::Coord(0), E::Coord(1)])?;
    assert_eq!(index_map.apply_lattice_point(&[], &[2, -1])?, [2, -1]);
    assert_eq!(inclusion.apply_lattice_point(&[], &[2, -1])?, [4, -2]);
    let point = RatVec::from_ints(&[4, -2]);
    assert_eq!(inclusion.apply_ambient_point(&[], &point)?, point);
    assert!(
        inclusion
            .apply_ambient_point(&[], &RatVec::from_ints(&[3, 0]))
            .is_err()
    );
    assert!(inclusion.is_injective()?);
    assert!(!inclusion.is_surjective()?);
    assert!(!inclusion.is_bijective()?);
    let GeomError::NotBijective(err) = inclusion.inverse().unwrap_err() else {
        panic!()
    };
    let BijectivityFailure::NotSurjective { uncovered_target } = *err else {
        panic!()
    };
    assert!(fine.contains_point(&uncovered_target.ambient_coords)?);
    assert!(uncovered_target.lattice_coords.iter().any(|x| x % 2 != 0));
    let MorphismFailure::NotTotalOrNonIntegral { missing_source } =
        failure(ambient_identity(&fine, &coarse))
    else {
        panic!()
    };
    assert!(fine.contains_point(&missing_source.ambient_coords)?);
    assert!(missing_source.lattice_coords.iter().any(|x| x % 2 != 0));
    let congruence = domain(&ctx, standard(2), "{ [i,j] : i mod 2=0 and j mod 2=0 }");
    let restricted = fine.intersect(&congruence)?;
    let reverse = ambient_identity(&restricted, &coarse)?;
    assert!(reverse.is_bijective()?);
    assert!(inclusion.image()?.is_equal(&restricted)?);
    assert!(
        inclusion
            .onto_image()?
            .inverse()?
            .graph()
            .is_equal(reverse.graph())?
    );
    // The declared intermediate target is larger than the next source.
    assert!(
        reverse
            .compose(&inclusion)?
            .graph()
            .is_equal(Morphism::identity(&coarse)?.graph())?
    );
    Ok(())
}

#[test]
fn skew_congruence_and_floor_order() -> GeomResult<()> {
    let ctx = Context::new();
    let skew = Lattice::from_int_cols(AmbientSpace::euclidean(2), &[&[1, 1], &[1, 4]])?;
    let target = Dom::universe(&ctx, skew);
    let odd = Dom::singleton(&ctx, standard(2), &RatVec::from_ints(&[1, 0]))?;
    let MorphismFailure::NotTotalOrNonIntegral { missing_source } =
        failure(ambient_identity(&odd, &target))
    else {
        panic!()
    };
    assert_eq!(missing_source.lattice_coords, [1, 0]);
    let matching = domain(&ctx, standard(2), "{ [x,y] : (x-y) mod 3 = 0 }");
    assert!(ambient_identity(&matching, &target)?.is_bijective()?);
    let rounded = Morphism::from_quasi_affine(odd, target, &[div(0, 2), div(1, 2)], Ambient)?;
    assert_eq!(rounded.apply_lattice_point(&[], &[1, 0])?, [0, 0]);

    let even = Dom::universe(&ctx, standard(1).scale(&2.into())?);
    let three = Dom::singleton(&ctx, standard(1), &RatVec::from_ints(&[3]))?;
    let MorphismFailure::NotTotalOrNonIntegral { missing_source } = failure(
        Morphism::from_quasi_affine(three, even, &[div(0, 2)], Ambient),
    ) else {
        panic!()
    };
    assert_eq!(missing_source.lattice_coords, [3]);
    Ok(())
}

#[test]
fn bcc_floor_before_basis_conversion() -> GeomResult<()> {
    let ctx = Context::new();
    let cubic = Dom::universe(&ctx, standard(3));
    let bcc = Dom::universe(&ctx, Lattice::bcc_3d());
    let rounded = Morphism::from_quasi_affine(
        cubic.clone(),
        bcc.clone(),
        &[div(0, 2), div(1, 2), div(2, 2)],
        Ambient,
    )?;
    for x in [[1, 0, 0], [-3, 2, 5], [5, 7, -9]] {
        let expected = RatVec::from_ints(&x.map(|v: i64| v.div_euclid(2)));
        assert_eq!(
            rounded.apply_ambient_point(&[], &RatVec::from_ints(&x))?,
            expected
        );
    }
    let bad = Morphism::from_quasi_affine(
        bcc.clone(),
        cubic.clone(),
        &[div(0, 2), E::Coord(1), E::Coord(2)],
        Ambient,
    );
    assert!(matches!(bad, Err(GeomError::InvalidInput(_))));
    let outputs = (0..3)
        .map(|i| E::Div(Box::new(scale(2.into(), E::Coord(i))), 2))
        .collect::<Vec<_>>();
    let rounded = Morphism::from_quasi_affine(bcc, cubic, &outputs, Ambient)?;
    let p = RatVec::new(vec![Rat::new(-1, 2), Rat::new(1, 2), Rat::new(3, 2)]);
    assert_eq!(
        rounded.apply_ambient_point(&[], &p)?,
        RatVec::from_ints(&[-1, 0, 1])
    );
    Ok(())
}

fn wrap(grid: &Dom, edge: &Dom, replacement: E, shift: i64) -> GeomResult<Morphism> {
    let bulk = grid.subtract(edge)?;
    let boundary = components(edge, grid, &[replacement, E::Coord(1)])?;
    let interior = components(&bulk, grid, &[offset(0, shift), E::Coord(1)])?;
    Morphism::piecewise(
        grid.clone(),
        grid.clone(),
        &[(edge.clone(), boundary), (bulk, interior)],
    )
}

#[test]
fn toroidal_wrap_is_symbolically_invertible() -> GeomResult<()> {
    let ctx = Context::new();
    let grid = domain(
        &ctx,
        standard(2),
        "[N] -> { [i,j] : N>=2 and 0<=i<N and 0<=j<N }",
    );
    let right = domain(
        &ctx,
        standard(2),
        "[N] -> { [i,j] : N>=2 and i=N-1 and 0<=j<N }",
    );
    let left = domain(
        &ctx,
        standard(2),
        "[N] -> { [i,j] : N>=2 and i=0 and 0<=j<N }",
    );
    let east = wrap(&grid, &right, E::Const(0.into()), 1)?;
    let west = wrap(
        &grid,
        &left,
        add(E::Param("N".into()), E::Const((-1).into())),
        -1,
    )?;
    assert!(east.is_bijective()?);
    assert!(east.inverse()?.graph().is_equal(west.graph())?);
    assert!(east.preimage(&left)?.is_equal(&right)?);
    assert!(east.restrict(&right)?.image()?.is_equal(&left)?);
    assert_eq!(east.apply_lattice_point(&[7], &[6, 3])?, [0, 3]);
    assert_eq!(west.apply_lattice_point(&[7], &[0, 3])?, [6, 3]);
    assert!(west.apply_lattice_point(&[1], &[0, 0]).is_err());
    Ok(())
}

#[test]
fn partition_witnesses_include_the_parameter_assignment() -> GeomResult<()> {
    let ctx = Context::new();
    let grid = domain(&ctx, standard(1), "[N] -> { [x] : N>=2 and 0<=x<N }");
    let edge = domain(&ctx, standard(1), "[N] -> { [x] : N>=2 and x=N-1 }");
    let outside = domain(&ctx, standard(1), "[N] -> { [x] : N>=2 and x=N }");
    let all = grid.union(&outside)?;
    let id = Morphism::identity(&all)?;
    let invalid = |arms: &[Dom]| {
        let arms = arms
            .iter()
            .map(|arm| (arm.clone(), id.clone()))
            .collect::<Vec<_>>();
        let MorphismFailure::InvalidPiecewisePartition { coverage, params } =
            failure(Morphism::piecewise(grid.clone(), grid.clone(), &arms))
        else {
            panic!()
        };
        assert_eq!(params[0].0, "N");
        assert!(params[0].1 >= 2);
        (coverage, params[0].1)
    };
    let (overlap, n) = invalid(&[grid.clone(), edge.clone()]);
    assert_eq!(
        overlap,
        CoverageError::Overlap {
            first_piece: 0,
            second_piece: 1,
            point: RatVec::from_ints(&[n - 1]),
        }
    );
    let bulk = grid.subtract(&edge)?;
    let (gap, n) = invalid(std::slice::from_ref(&bulk));
    assert_eq!(
        gap,
        CoverageError::Uncovered {
            point: RatVec::from_ints(&[n - 1])
        }
    );
    let (extra, n) = invalid(&[grid.clone(), outside]);
    assert_eq!(
        extra,
        CoverageError::OutOfDomain {
            piece_index: 1,
            point: RatVec::from_ints(&[n])
        }
    );
    let valid = Morphism::piecewise(
        grid.clone(),
        grid.clone(),
        &[(bulk, id.clone()), (edge, id)],
    )?;
    assert!(valid.graph().is_equal(Morphism::identity(&grid)?.graph())?);
    Ok(())
}

#[test]
fn graph_validation_prioritizes_duplicate_then_missing_then_outside() -> GeomResult<()> {
    let ctx = Context::new();
    let line = domain(&ctx, standard(1), "[N] -> { [x] : N>=1 and 0<=x<=N }");
    let plane = domain(
        &ctx,
        standard(2).scale(&2.into())?,
        "[N] -> { [a,b] : a=N and b=0 }",
    );
    let validate =
        |input: &str| Morphism::from_map(line.clone(), plane.clone(), ctx.read_map(input).unwrap());
    let err = failure(validate("[N] -> { [0] -> [N,0]; [0] -> [N,1] }"));
    let message = err.to_string();
    assert_eq!(message.matches("N=").count(), 1);
    assert!(message.contains("ambient ["));
    let MorphismFailure::NotSingleValued {
        source,
        first_target,
        second_target,
    } = err
    else {
        panic!()
    };
    let n = source.params[0].1;
    assert!(n >= 1);
    assert_eq!(source.lattice_coords, [0]);
    assert_eq!(source.params, first_target.params);
    assert_eq!(source.params, second_target.params);
    assert_eq!(first_target.lattice_coords, [n, 0]);
    assert_eq!(second_target.lattice_coords, [n, 1]);
    assert_eq!(second_target.ambient_coords, RatVec::from_ints(&[2 * n, 2]));
    let err = failure(validate("[N] -> { [0] -> [N,1] }"));
    let MorphismFailure::NotTotalOrNonIntegral { missing_source } = err else {
        panic!()
    };
    assert!((1..=missing_source.params[0].1).contains(&missing_source.lattice_coords[0]));

    let err = failure(validate("[N] -> { [x] -> [N,x] }"));
    let MorphismFailure::OutOfTarget {
        source,
        target_point,
    } = err
    else {
        panic!()
    };
    assert_eq!(source.params, target_point.params);
    let n = source.params[0].1;
    let x = source.lattice_coords[0];
    assert!((1..=n).contains(&x));
    assert_eq!(target_point.lattice_coords, [n, x]);
    assert_eq!(
        target_point.ambient_coords,
        RatVec::from_ints(&[2 * n, 2 * x])
    );
    // Ambiguity outside the source must be ignored.
    let valid = validate("[N] -> { [x] -> [N,0]; [-1] -> [N,1] }")?;
    assert!(
        valid
            .graph()
            .clone()
            .domain()?
            .is_equal(line.raw_coords())?
    );
    assert!(valid.apply_lattice_point(&[4], &[-1]).is_err());
    Ok(())
}

#[test]
fn collision_witness_replays_on_both_sources() -> GeomResult<()> {
    let ctx = Context::new();
    let square = domain(
        &ctx,
        standard(2),
        "[N] -> { [i,j] : N>=2 and 0<=i<N and 0<=j<N }",
    );
    let line = domain(&ctx, standard(1), "[N] -> { [i] : N>=2 and 0<=i<N }");
    let project = components(&square, &line, &[E::Coord(0)])?;
    assert!(!project.is_injective()?);
    assert!(project.is_surjective()?);
    let collision = project.check_injective()?.unwrap_err();
    let params = [collision.params[0].1];
    assert!(params[0] >= 2);
    assert!(collision.first_source.lattice_coords < collision.second_source.lattice_coords);
    assert_eq!(collision.params, collision.target_point.params);
    for source in [&collision.first_source, &collision.second_source] {
        assert_eq!(source.params, collision.params);
        assert_eq!(
            project.apply_lattice_point(&params, &source.lattice_coords)?,
            collision.target_point.lattice_coords
        );
    }
    let GeomError::NotBijective(err) = project.inverse().unwrap_err() else {
        panic!()
    };
    assert!(matches!(*err, BijectivityFailure::NotInjective(_)));
    Ok(())
}

#[test]
fn composition_outside_middle_domain_reports_original_pair() -> GeomResult<()> {
    let ctx = Context::new();
    let line = domain(&ctx, standard(1), "{ [x] : 0<=x<=3 }");
    let smaller = domain(&ctx, standard(1), "{ [x] : 0<=x<=2 }");
    let reverse = components(
        &line,
        &line,
        &[add(E::Const(3.into()), E::Neg(Box::new(E::Coord(0))))],
    )?;
    let next = Morphism::identity(&smaller)?;
    for err in [
        failure(reverse.then(&next)),
        failure(reverse.with_target(smaller)),
    ] {
        let MorphismFailure::OutOfTarget {
            source,
            target_point,
        } = err
        else {
            panic!()
        };
        assert_eq!(source.lattice_coords, [0]);
        assert_eq!(target_point.lattice_coords, [3]);
    }
    assert!(next.restrict(&line).is_err());
    assert!(next.image_of(&line).is_err());
    assert!(next.preimage(&line)?.is_equal(next.source())?);
    let coarse = Dom::universe(&ctx, standard(1).scale(&2.into())?);
    assert!(reverse.then(&Morphism::identity(&coarse)?).is_err());
    assert!(reverse.preimage(&coarse).is_err());
    assert!(reverse.with_target(coarse).is_err());
    Ok(())
}

#[test]
fn graph_and_endpoint_compatibility() -> GeomResult<()> {
    let ctx = Context::new();
    let other = Context::new();
    let line = Dom::universe(&ctx, standard(1));
    let build = |graph: Map| Morphism::from_map(line.clone(), line.clone(), graph);
    assert!(matches!(
        build(ctx.read_map("{ rat: [x] -> [x] }").unwrap()),
        Err(GeomError::InvalidInput(_))
    ));
    for input in ["{ [x] -> [x,0] }", "{ [x,y] -> [y] }"] {
        assert!(matches!(
            build(ctx.read_map(input).unwrap()),
            Err(GeomError::DimensionMismatch { .. })
        ));
    }
    assert!(matches!(
        build(other.read_map("{ [x] -> [x] }").unwrap()),
        Err(GeomError::ContextMismatch)
    ));
    assert!(matches!(
        build(ctx.read_map("[P] -> { [x] -> [x] }").unwrap()),
        Err(GeomError::SpaceMismatch)
    ));
    assert!(matches!(
        components(&line, &Dom::universe(&other, standard(1)), &[E::Coord(0)]),
        Err(GeomError::ContextMismatch)
    ));
    let first = domain(&ctx, standard(1), "[P,Q] -> { [x] }");
    let second = domain(&ctx, standard(1), "[Q,P] -> { [x] }");
    assert!(matches!(
        components(&first, &second, &[E::Coord(0)]),
        Err(GeomError::SpaceMismatch)
    ));
    assert!(
        Morphism::from_map(
            first.clone(),
            first,
            ctx.read_map("[Q,P] -> { [x] -> [x] }").unwrap()
        )
        .is_err()
    );
    assert!(components(&line, &line, &[]).is_err());
    assert!(components(&line, &line, &[E::Coord(1)]).is_err());
    let id = Morphism::identity(&line)?;
    assert!(id.apply_lattice_point(&[1], &[1]).is_err());
    assert!(id.apply_lattice_point(&[], &[]).is_err());
    Ok(())
}

#[test]
fn parameter_alignment_and_fiber_names() -> GeomResult<()> {
    let ctx = Context::new();
    let base = domain(&ctx, standard(2), "[N,M] -> { [i,j] : 0<=i<N and 0<=j<M }");
    let params = ctx.read_set("[M,N] -> { [] : M=2 and N=3 }").unwrap();
    let scoped = base.intersect_params(&params)?;
    assert!(scoped.is_equal(&base.intersect_params(&params.params()?)?)?);
    assert_eq!(
        scoped
            .fix_param(0, 3)?
            .fix_param(0, 2)?
            .count_val()?
            .to_i64(),
        Some(6)
    );
    assert!(scoped.fix_param(0, 2)?.is_empty()?);
    for input in ["[N,M] -> { [x] }", "[N,Z] -> { [] }", "[N] -> { [] }"] {
        assert!(
            base.intersect_params(&ctx.read_set(input).unwrap())
                .is_err()
        );
    }
    assert!(
        base.intersect_params(&Context::new().read_set("[N,M] -> { [] }").unwrap())
            .is_err()
    );
    let id = Morphism::identity(&base)?;
    for bad in [
        vec!["x".into()],
        vec![String::new(), "y".into()],
        vec!["x".into(), "x".into()],
        vec!["N".into(), "y".into()],
    ] {
        assert!(id.fiber(&bad).is_err());
    }
    let (fiber, context) = id.fiber(&["x".into(), "y".into()])?;
    assert_eq!(fiber.param_names(), ["N", "M", "x", "y"]);
    assert!(
        context.is_equal(
            ctx.read_set("[N,M,x,y] -> { [] : 0<=x<N and 0<=y<M }")
                .unwrap()
        )?
    );
    let expected = ctx
        .read_set("[N,M,x,y] -> { [x,y] : 0<=x<N and 0<=y<M }")
        .unwrap();
    assert!(fiber.raw_coords().is_equal(expected)?);
    Ok(())
}

#[test]
fn empty_and_zero_dimensional_domains() -> GeomResult<()> {
    let ctx = Context::new();
    let empty = Dom::empty(&ctx, standard(2));
    let line = Dom::universe(&ctx, standard(1));
    let point = Dom::universe(&ctx, standard(0));
    let vacuous = Morphism::piecewise(empty.clone(), line.clone(), &[])?;
    assert!(vacuous.as_pw_multi_aff()?.plain_is_empty());
    let back =
        Morphism::from_pw_multi_aff(empty.clone(), line.clone(), vacuous.as_pw_multi_aff()?)?;
    assert!(back.image()?.is_empty()?);
    assert!(back.is_injective()?);
    assert!(!back.is_surjective()?);
    assert!(Morphism::identity(&empty)?.inverse()?.is_bijective()?);
    let id = Morphism::identity(&point)?;
    assert!(id.inverse()?.is_bijective()?);
    assert_eq!(id.apply_lattice_point(&[], &[])?, [] as [i64; 0]);
    assert!(
        Morphism::from_pw_multi_aff(point.clone(), point.clone(), id.as_pw_multi_aff()?)?
            .is_bijective()?
    );
    let forget = components(&line, &point, &[])?;
    assert!(!forget.is_injective()?);
    assert!(forget.is_surjective()?);
    let (fiber, context) = forget.fiber(&[])?;
    assert!(fiber.is_equal(&line)?);
    assert!(context.is_equal(point.raw_coords())?);
    let constant = components(&point, &line, &[E::Const(7.into())])?;
    assert_eq!(constant.apply_lattice_point(&[], &[])?, [7]);
    let inverse = constant.onto_image()?.inverse()?;
    assert_eq!(inverse.apply_lattice_point(&[], &[7])?, [] as [i64; 0]);
    Ok(())
}

fn stencil_halo(tile: &Dom, shifts: &[RatVec]) -> GeomResult<Dom> {
    let all = Dom::universe(tile.ctx(), tile.lattice().clone());
    let mut neighbors = Dom::empty(tile.ctx(), tile.lattice().clone());
    for shift in shifts {
        let outputs = shift
            .as_slice()
            .iter()
            .enumerate()
            .map(|(i, step)| add(E::Coord(i), E::Const(step.clone())))
            .collect::<Vec<_>>();
        let neighbor = Morphism::from_quasi_affine(all.clone(), all.clone(), &outputs, Ambient)?;
        let shifted = neighbor.image_of(tile)?;
        assert!(shifted.is_equal(&tile.translate(shift)?)?);
        assert!(neighbor.preimage(&shifted)?.is_equal(tile)?);
        neighbors = neighbors.union(&shifted)?;
    }
    neighbors.subtract(tile)
}

#[test]
fn square_stencil_halo() -> GeomResult<()> {
    let ctx = Context::new();
    let tile = domain(&ctx, standard(2), "{ [x,y] : 0<=x<5 and 0<=y<3 }");
    let shifts = [[1, 0], [-1, 0], [0, 1], [0, -1]].map(|shift| RatVec::from_ints(&shift));
    let halo = stencil_halo(&tile, &shifts)?;
    let expected = domain(
        &ctx,
        standard(2),
        "{ [x,y] : ((x=-1 or x=5) and 0<=y<3) or ((y=-1 or y=3) and 0<=x<5) }",
    );
    assert!(halo.is_equal(&expected)?);
    assert_eq!(halo.count_val()?.to_i64(), Some(2 * (5 + 3)));
    Ok(())
}

#[test]
fn bcc_stencil_halo() -> GeomResult<()> {
    let ctx = Context::new();
    let bcc = Lattice::bcc_3d();
    let cube = domain(
        &ctx,
        standard(3),
        "{ [x,y,z] : 0<=x<3 and 0<=y<3 and 0<=z<3 }",
    );
    let corners = ambient_identity(&cube, &Dom::universe(&ctx, bcc))?.image()?;
    let centers = corners.translate(&RatVec::new(vec![Rat::new(1, 2); 3]))?;
    let tile = corners.union(&centers)?;
    let mut shifts = Vec::new();
    for x in [-1, 1] {
        for y in [-1, 1] {
            for z in [-1, 1] {
                shifts.push(RatVec::from_ints(&[x, y, z]).scale(&Rat::new(1, 2)));
            }
        }
    }
    let halo = stencil_halo(&tile, &shifts)?;
    // Each of the two interleaved cubic grids grows from 3^3 to 4^3.
    assert_eq!(
        halo.count_val()?.to_i64(),
        Some(2 * (4_i64.pow(3) - 3_i64.pow(3)))
    );
    assert!(halo.is_disjoint_from(&tile)?);
    Ok(())
}

#[test]
fn parameter_precondition_restores_exact_integrality() -> GeomResult<()> {
    let ctx = Context::new();
    let source = domain(&ctx, standard(1), "[N] -> { [x] : x=N }");
    let target = domain(&ctx, standard(1), "[N] -> { [y] }");
    let half = scale(Rat::new(1, 2), E::Coord(0));
    let affine =
        isl::MultiAff::identity_on_domain(source.raw_coords().set_space()).scale_down_val(2);
    let pma = isl::PwMultiAff::from_multi_aff(affine);
    for invalid in [
        components(&source, &target, std::slice::from_ref(&half)),
        Morphism::from_pw_multi_aff(source.clone(), target.clone(), pma.clone()),
    ] {
        let MorphismFailure::NotTotalOrNonIntegral { missing_source } = failure(invalid) else {
            panic!()
        };
        let x = missing_source.lattice_coords[0];
        assert_eq!(missing_source.params, [("N".into(), x)]);
        assert_eq!(x.rem_euclid(2), 1);
    }
    let even = ctx.read_set("[N] -> { [] : N mod 2 = 0 }").unwrap();
    let scoped = source.intersect_params(&even)?;
    let exact = components(&scoped, &target, &[half])?;
    let from_pma = Morphism::from_pw_multi_aff(scoped, target, pma)?;
    assert!(exact.graph().is_equal(from_pma.graph())?);
    assert_eq!(exact.apply_lattice_point(&[-6], &[-6])?, [-3]);
    assert!(exact.apply_lattice_point(&[1], &[1]).is_err());
    Ok(())
}
