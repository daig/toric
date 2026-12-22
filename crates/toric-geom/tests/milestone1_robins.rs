use isl::{Context, Set};
use toric_geom::{
    AmbientSpace, ConstraintRel, CoverageError, Dom, GeomError, Lattice, NncPoly, ParamHalfSpace,
    Rat, RatVec, TilingFailure, packs, tiles,
};

fn count(dom: &Dom) -> Rat {
    Rat::from_isl_val(&dom.count_val().unwrap()).unwrap()
}

#[test]
fn coset_polyphase_partition() {
    let ctx = Context::new();
    let space = AmbientSpace::euclidean(2);
    let z2 = Lattice::standard(space.clone());
    let sub = Lattice::from_int_cols(space.clone(), &[&[1, 1], &[1, 4]]).unwrap();
    let group = sub.cosets_in(&z2).unwrap();
    let box_poly =
        NncPoly::box_half_open(&ctx, space, &[(0.into(), 6.into()), (0.into(), 6.into())]).unwrap();
    let target = box_poly.at(&z2).unwrap();
    let mut pieces = Vec::new();
    for offset in group.representatives().unwrap() {
        let local = box_poly.translate(&offset.neg()).unwrap().at(&sub).unwrap();
        assert_eq!(count(&local), 12.into());
        let mut piece = Dom::empty(&ctx, z2.clone());
        for point in local.points().unwrap() {
            let shifted = point.add(&offset).unwrap();
            assert_eq!(group.canonical_rep(&shifted).unwrap(), offset);
            piece = piece
                .union(&Dom::singleton(&ctx, z2.clone(), &shifted).unwrap())
                .unwrap();
        }
        pieces.push(piece);
    }
    assert_eq!(pieces.len(), 3);
    assert_eq!(count(&target), 36.into());
    assert_eq!(
        target
            .verify_partition(&pieces.iter().collect::<Vec<_>>())
            .unwrap(),
        Ok(())
    );
}

#[test]
fn bcc_voronoi_and_dealiasing() {
    let ctx = Context::new();
    let bcc = Lattice::bcc_3d();
    let rec = bcc.dual().unwrap();
    assert_eq!(rec, Lattice::fcc_3d());
    let vor = rec.voronoi_cell(&ctx).unwrap();
    assert_eq!(rec.voronoi_halfspaces().unwrap().len(), 12);
    assert_eq!(vor.coord_volume().unwrap(), 2.into());
    let bcc_vor = bcc.voronoi_cell(&ctx).unwrap();
    assert_eq!(bcc.voronoi_halfspaces().unwrap().len(), 14);
    assert_eq!(bcc_vor.coord_volume().unwrap(), Rat::new(1, 2));
    assert_eq!(packs(&bcc_vor, &bcc).unwrap(), Ok(()));
    assert_eq!(tiles(&bcc_vor, &bcc, 1).unwrap(), Ok(()));
    let double_band = bcc_vor.minkowski_sum(&bcc_vor).unwrap();
    let witness = packs(&double_band, &bcc).unwrap().unwrap_err();
    assert!(!witness.shift.is_zero());
    assert!(bcc.contains_point(&witness.shift).unwrap());
    let open = double_band.interior().unwrap();
    assert!(open.contains_point(&witness.overlap_point).unwrap());
    assert!(
        open.translate(&witness.shift)
            .unwrap()
            .contains_point(&witness.overlap_point)
            .unwrap()
    );
    let bcc_2x = bcc.scale(&2.into()).unwrap();
    assert_eq!(rec.scale(&Rat::new(1, 2)).unwrap().dual().unwrap(), bcc_2x);
    assert_eq!(packs(&double_band, &bcc_2x).unwrap(), Ok(()));
    assert_eq!(tiles(&double_band, &bcc_2x, 1).unwrap(), Ok(()));
}

#[test]
fn hexagonal_metric_and_multitiling() {
    let ctx = Context::new();
    let a2 = Lattice::hexagonal_a2();
    let hex = a2.voronoi_cell(&ctx).unwrap();
    assert_eq!(a2.voronoi_halfspaces().unwrap().len(), 6);
    assert_eq!(hex.coord_volume().unwrap(), Rat::one());
    assert_eq!(hex.volume_squared().unwrap(), Rat::new(3, 4));
    assert_eq!(hex.volume_squared().unwrap(), a2.det_squared().unwrap());
    assert_eq!(packs(&hex, &a2).unwrap(), Ok(()));
    assert_eq!(tiles(&hex, &a2, 1).unwrap(), Ok(()));
    assert_eq!(
        tiles(&hex.scale(&2.into()).unwrap(), &a2, 4).unwrap(),
        Ok(())
    );
}

#[test]
fn exact_multitiling_multiplicity() {
    let ctx = Context::new();
    let space = AmbientSpace::euclidean(2);
    let z2 = Lattice::standard(space.clone());
    let rect = NncPoly::box_closed(
        &ctx,
        space.clone(),
        &[(0.into(), 2.into()), (0.into(), 3.into())],
    )
    .unwrap();
    assert_eq!(tiles(&rect, &z2, 6).unwrap(), Ok(()));
    assert_eq!(
        tiles(&rect, &z2, 5).unwrap(),
        Err(TilingFailure::VolumeMismatch {
            poly_coord_volume: 6.into(),
            lattice_coord_det: 1.into(),
            expected_level: 5,
        })
    );
    // A triangle of area 2 with asymmetric slopes has nonconstant multiplicity.
    let triangle = NncPoly::from_vertices(
        &ctx,
        space,
        &[
            RatVec::from_ints(&[0, 0]),
            RatVec::from_ints(&[4, 0]),
            RatVec::from_ints(&[0, 1]),
        ],
    )
    .unwrap();
    let Err(TilingFailure::WrongMultiplicity {
        point,
        expected,
        actual,
    }) = tiles(&triangle, &z2, 2).unwrap()
    else {
        panic!("expected wrong multiplicity");
    };
    assert_eq!(expected, 2);
    assert_ne!(actual, expected);
    let mut observed = 0;
    for x in -4..=1 {
        for y in -1..=1 {
            let shift = RatVec::from_ints(&[x, y]);
            let shifted = triangle.translate(&shift).unwrap();
            let open = shifted.interior().unwrap();
            if open.contains_point(&point).unwrap() {
                observed += 1;
            } else {
                assert!(!shifted.contains_point(&point).unwrap());
            }
        }
    }
    assert_eq!(observed, actual);
}

#[test]
fn parametric_ehrhart_reciprocity() {
    let ctx = Context::new();
    let space = AmbientSpace::euclidean(2);
    let z2 = Lattice::standard(space.clone());
    let triangle = |strict| {
        let lower = if strict {
            ConstraintRel::Gt
        } else {
            ConstraintRel::Ge
        };
        let upper = if strict {
            ConstraintRel::Lt
        } else {
            ConstraintRel::Le
        };
        NncPoly::from_param_halfspaces(
            &ctx,
            space.clone(),
            vec!["t".into()],
            &[
                ParamHalfSpace::new(
                    RatVec::from_ints(&[1, 0]),
                    RatVec::zeros(1),
                    lower,
                    0.into(),
                ),
                ParamHalfSpace::new(
                    RatVec::from_ints(&[0, 1]),
                    RatVec::zeros(1),
                    lower,
                    0.into(),
                ),
                ParamHalfSpace::new(
                    RatVec::from_ints(&[2, 2]),
                    RatVec::from_ints(&[1]),
                    upper,
                    0.into(),
                ),
            ],
        )
        .unwrap()
        .at(&z2)
        .unwrap()
    };
    let closed = triangle(false);
    let open = triangle(true);
    let ehrhart = |t: i64| {
        if t % 2 == 0 {
            Rat::new(t * t + 6 * t + 8, 8)
        } else {
            Rat::new(t * t + 4 * t + 3, 8)
        }
    };
    for t in 1..=12 {
        assert_eq!(count(&closed.fix_param(0, t).unwrap()), ehrhart(t));
        assert_eq!(count(&open.fix_param(0, t).unwrap()), ehrhart(-t));
    }
}

#[test]
fn parametric_stencil_partition_with_witnesses() {
    let ctx = Context::new();
    let z2 = Lattice::standard(AmbientSpace::euclidean(2));
    let domain = |s: &str| {
        Dom::from_lattice_coords(
            z2.clone(),
            vec!["N".into()],
            Set::read_from_str(&ctx, s).unwrap(),
        )
        .unwrap()
    };
    let grid = domain("[N] -> { [i,j] : N >= 3 and 0 <= i,j < N }");
    let interior = domain("[N] -> { [i,j] : N >= 3 and 1 <= i,j < N }");
    let boundary = grid.subtract(&interior).unwrap();
    assert!(grid.is_valid_partition(&[&interior, &boundary]).unwrap());
    let grid = grid.fix_param(0, 5).unwrap();
    let interior = interior.fix_param(0, 5).unwrap();
    let boundary = boundary.fix_param(0, 5).unwrap();
    assert_eq!(
        grid.verify_partition(&[&interior, &boundary]).unwrap(),
        Ok(())
    );
    let corner = RatVec::zeros(2);
    let missing = boundary
        .subtract(&Dom::singleton(&ctx, z2.clone(), &corner).unwrap())
        .unwrap();
    assert_eq!(
        grid.verify_partition(&[&interior, &missing]).unwrap(),
        Err(CoverageError::Uncovered { point: corner })
    );
    let edge = Dom::from_lattice_coords(
        z2.clone(),
        vec![],
        Set::read_from_str(&ctx, "{ [i,j] : i = 1 and 1 <= j <= 4 }").unwrap(),
    )
    .unwrap();
    let overlapping = boundary.union(&edge).unwrap();
    let Err(CoverageError::Overlap {
        first_piece,
        second_piece,
        point,
    }) = grid.verify_partition(&[&interior, &overlapping]).unwrap()
    else {
        panic!("expected overlap");
    };
    assert_eq!((first_piece, second_piece), (0, 1));
    assert!(edge.contains_point(&point).unwrap());
    let outside = Dom::singleton(&ctx, z2, &RatVec::from_ints(&[5, 5])).unwrap();
    assert_eq!(
        grid.verify_partition(&[&outside]).unwrap(),
        Err(CoverageError::OutOfDomain {
            piece_index: 0,
            point: RatVec::from_ints(&[5, 5])
        })
    );
}

#[test]
fn rational_lattice_domain_operations() {
    let ctx = Context::new();
    let lattice = Lattice::standard(AmbientSpace::euclidean(2))
        .scale(&Rat::new(1, 2))
        .unwrap();
    let zero = Dom::singleton(&ctx, lattice.clone(), &RatVec::zeros(2)).unwrap();
    let shift = RatVec::new(vec![Rat::new(1, 2), Rat::new(-3, 2)]);
    let moved = zero.translate(&shift).unwrap();
    assert_eq!(moved.points().unwrap(), vec![shift.clone()]);
    assert!(moved.contains_point(&shift).unwrap());
    assert!(
        !moved
            .contains_point(&RatVec::new(vec![Rat::new(1, 3), Rat::zero()]))
            .unwrap()
    );
    assert!(zero.is_disjoint_from(&moved).unwrap());
    assert!(
        zero.union(&moved)
            .unwrap()
            .subtract(&moved)
            .unwrap()
            .is_equal(&zero)
            .unwrap()
    );
    let universe = Dom::universe(&ctx, lattice);
    assert!(!universe.is_bounded().unwrap());
    assert!(matches!(
        universe.points(),
        Err(GeomError::UnboundedPolytope)
    ));
    assert!(matches!(
        universe.count_val(),
        Err(GeomError::UnboundedPolytope)
    ));
}

#[test]
fn symbolic_translation_and_validation() {
    let ctx = Context::new();
    let lattice = Lattice::standard(AmbientSpace::euclidean(1));
    let dom = Dom::from_lattice_coords(
        lattice.clone(),
        vec!["N".into()],
        Set::read_from_str(&ctx, "[N] -> { [i] : 0 <= i < N }").unwrap(),
    )
    .unwrap();
    let shifted = dom.translate(&RatVec::from_ints(&[2])).unwrap();
    assert_eq!(shifted.param_names(), &["N"]);
    assert_eq!(
        shifted.fix_param(0, 2).unwrap().points().unwrap(),
        vec![RatVec::from_ints(&[2]), RatVec::from_ints(&[3])]
    );
    assert!(matches!(
        dom.count_val(),
        Err(GeomError::ParametricNotSupported(_))
    ));
    assert!(matches!(
        dom.fix_param(1, 2),
        Err(GeomError::InvalidInput(_))
    ));
    assert!(matches!(
        dom.translate(&RatVec::new(vec![Rat::new(1, 2)])),
        Err(GeomError::InvalidInput(_))
    ));
    let other_ctx = Context::new();
    let other = Dom::universe(&other_ctx, lattice.clone());
    assert!(matches!(dom.union(&other), Err(GeomError::ContextMismatch)));
    let poly = NncPoly::universe(&ctx, lattice.space().clone());
    assert!(matches!(
        packs(&poly, &lattice),
        Err(GeomError::UnboundedPolytope)
    ));
    assert!(matches!(
        tiles(&poly, &lattice, 0),
        Err(GeomError::InvalidInput(_))
    ));
}
