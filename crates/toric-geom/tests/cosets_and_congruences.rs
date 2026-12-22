use isl::{Context, Set, SetDim};
use toric_geom::{
    AmbientSpace, Complex,
    ConstraintRel::{self, Eq, Ge, Lt},
    CosetGroup, DiscreteBrion, Dom, GeomError, GeomResult, Lattice, PresburgerExpr as E,
    PresburgerPred as P, Rat, RatVec,
};

fn standard(dim: usize) -> Lattice {
    Lattice::standard(AmbientSpace::euclidean(dim))
}
fn cyclic() -> GeomResult<CosetGroup> {
    CosetGroup::new(
        standard(2),
        Lattice::from_int_cols(AmbientSpace::euclidean(2), &[&[2, 1], &[0, 2]])?,
    )
}

#[test]
fn cyclic_carries_and_group_laws() -> GeomResult<()> {
    let group = cyclic()?;
    assert_eq!(group.radices()?, [2, 2]);
    assert_eq!(group.add_coords(&[1, 0], &[1, 0])?, [0, 1]);
    let all = (0..4)
        .map(|i| group.coords_of_rank(i))
        .collect::<GeomResult<Vec<_>>>()?;
    for a in &all {
        assert_eq!(group.add_coords(a, &group.zero_coords())?, *a);
        assert_eq!(
            group.add_coords(a, &group.neg_coords(a)?)?,
            group.zero_coords()
        );
        for b in &all {
            let sum = group.add_coords(a, b)?;
            assert_eq!(sum, group.add_coords(b, a)?);
            assert_eq!(group.sub_coords(&sum, b)?, *a);
            for c in &all {
                assert_eq!(
                    group.add_coords(&sum, c)?,
                    group.add_coords(a, &group.add_coords(b, c)?)?
                );
            }
        }
    }
    assert_eq!(group.neg_coords(&[i64::MIN, 0])?, [0, 0]);
    assert_eq!(group.add_coords(&[i64::MAX, 0], &[1, 0])?, [0, 0]);
    assert_eq!(
        group.project_from_lattice(group.sublattice(), &[i64::MAX, i64::MIN])?,
        [0, 0]
    );
    assert!(group.coords_of_rank(4).is_err());
    assert!(group.rank_of_coords(&[0, -1]).is_err());
    assert!(group.rank_of_coords(&[2, 0]).is_err());
    assert!(matches!(
        group.reduce_coords(&[1]),
        Err(GeomError::DimensionMismatch { .. })
    ));
    assert!(group.character(&[0, 0], &group, &[0, 0], false).is_err());
    Ok(())
}

#[test]
fn characters_and_enumeration() -> GeomResult<()> {
    let ctx = Context::new();
    let hex = Lattice::hexagonal_a2();
    let robins = Lattice::from_int_cols(AmbientSpace::euclidean(2), &[&[1, 1], &[1, 4]])?;
    for (group, size) in [
        (cyclic()?, 4),
        (robins.cosets_in(&standard(2))?, 3),
        (standard(3).cosets_in(&Lattice::bcc_3d())?, 2),
        (Lattice::checkerboard_d(8)?.cosets_in(&Lattice::e8())?, 2),
        (hex.scale(&Rat::from(3))?.cosets_in(&hex)?, 9),
    ] {
        let dual = group.dual()?;
        assert_eq!(group.len_usize(), Some(size));
        assert_eq!(dual.order(), group.order());
        let reps = group.representatives()?;
        let dom = group.rep_dom(&ctx)?;
        assert_eq!(dom.points()?.len(), size);
        let mut rows = vec![Complex::ZERO; size];
        let mut cols = rows.clone();
        for (i, point) in reps.iter().enumerate() {
            let c = group.coords_of_rank(i)?;
            assert_eq!(group.rank_of_coords(&c)?, i);
            assert_eq!(
                &group
                    .superlattice()
                    .to_ambient_coords(&RatVec::from_ints(&c))?,
                point
            );
            assert!(dom.contains_point(point)?);
            for (j, col) in cols.iter_mut().enumerate() {
                let freq = dual.coords_of_rank(j)?;
                let value = group.character(&c, &dual, &freq, false)?;
                assert_eq!(group.character(&c, &dual, &freq, true)?, value.conj());
                if size == 4 {
                    assert!(
                        [Complex::ONE, Complex::I, -Complex::ONE, -Complex::I].contains(&value)
                    );
                }
                rows[i] = rows[i] + value;
                *col = *col + value;
            }
        }
        for sums in [rows, cols] {
            let order = f64::from(u32::try_from(size).unwrap());
            for (i, sum) in sums.iter().enumerate() {
                let expected = if i == 0 { Complex::ONE } else { Complex::ZERO };
                assert!((*sum * (1.0 / order) - expected).norm() < 1e-14);
            }
        }
    }
    Ok(())
}

#[test]
fn integer_intersections() -> GeomResult<()> {
    let bcc = Lattice::bcc_3d();
    assert!(bcc.has_off_diagonal_basis());
    assert_eq!(bcc.maximal_integer_sublattice()?, standard(3));
    assert_eq!(
        Lattice::e8().maximal_integer_sublattice()?,
        Lattice::checkerboard_d(8)?
    );
    let even = standard(2).scale(&Rat::from(2))?;
    assert!(!even.has_off_diagonal_basis());
    for lattice in [even, standard(0)] {
        assert_eq!(lattice.maximal_integer_sublattice()?, lattice);
    }
    Ok(())
}

fn int(n: i64) -> E {
    E::Const(Rat::from_int(n))
}
fn cmp(lhs: E, rel: ConstraintRel, rhs: E) -> P {
    P::Compare { lhs, rel, rhs }
}
fn and(a: P, b: P) -> P {
    P::And(a.into(), b.into())
}
fn bounds(dim: usize, end: &E) -> P {
    (0..dim).fold(P::True, |p, i| {
        and(
            p,
            and(
                cmp(E::Coord(i), Ge, int(0)),
                cmp(E::Coord(i), Lt, end.clone()),
            ),
        )
    })
}
fn param_dom(ctx: &Context, lattice: Lattice, pred: &P) -> GeomResult<Dom> {
    Dom::from_presburger(ctx, lattice, vec!["N".into()], pred)
}

#[test]
fn bcc_box_slices() -> GeomResult<()> {
    let ctx = Context::new();
    let fine = Lattice::bcc_3d();
    let coarse = standard(3);
    let group = coarse.cosets_in(&fine)?;
    let pred = bounds(3, &E::Param("N".into()));
    let dom = param_dom(&ctx, fine.clone(), &pred)?;
    let expected = param_dom(&ctx, coarse.clone(), &pred)?;
    assert!(dom.restrict_to_sublattice(&coarse)?.is_equal(&expected)?);
    assert!(expected.restrict_to_sublattice(&fine).is_err());
    assert!(expected.coset_slice(&group, 0).is_err());
    for rank in 0..2 {
        let slice = dom.coset_slice(&group, rank)?;
        assert!(slice.is_equal(&expected)?);
        for n in 0..5 {
            assert_eq!(
                slice.fix_param(0, n)?.points()?.len(),
                usize::try_from(n.pow(3)).unwrap()
            );
        }
    }
    for i in -5..=5 {
        let k = [i, 2 - i, -3];
        let (rank, rem, sub) = group.decompose_coords(&k)?;
        assert_eq!(group.coords_of_rank(rank)?, rem);
        assert_eq!(
            fine.to_ambient_coords(&RatVec::from_ints(&k))?,
            fine.to_ambient_coords(&RatVec::from_ints(&rem))?
                .add(&RatVec::from_ints(&sub))?
        );
    }
    Ok(())
}

fn modulo(expr: E, m: i64, value: i64) -> P {
    cmp(E::Mod(expr.into(), m), Eq, int(value))
}

#[test]
fn checkerboard_partition_and_brion() -> GeomResult<()> {
    let ctx = Context::new();
    let domain = bounds(2, &E::Param("N".into()));
    let square = param_dom(&ctx, standard(2), &domain)?;
    let sum = E::Add(E::Coord(0).into(), E::Coord(1).into());
    let red = param_dom(
        &ctx,
        standard(2),
        &and(domain.clone(), modulo(sum.clone(), 2, 0)),
    )?;
    let black = param_dom(&ctx, standard(2), &and(domain, modulo(sum, 2, 1)))?;
    assert!(square.is_valid_partition(&[&red, &black])?);
    for (parity, piece) in [(0, &red), (1, &black)] {
        let brion = DiscreteBrion::compile(piece)?;
        let card = brion.ehrhart_card()?;
        for n in 0..=6 {
            let point = Set::universe(card.domain_space().clone().try_into_set().unwrap())
                .fix_val(SetDim::Param, 0, n)?
                .sample_point()?
                .unwrap();
            let count = Rat::from_isl_val(&card.eval(&point)?).unwrap();
            assert_eq!(count, Rat::from_int((n * n + 1 - parity) / 2));
            let eta = [0.125, 0.25];
            let actual = brion.eval_monomial_exp_sum_eta(&[n], &[1, 0], &eta)?;
            let expected = piece
                .fix_param(0, n)?
                .points()?
                .iter()
                .fold(Complex::ZERO, |acc, p| {
                    let x = p[0].to_f64();
                    let phase = x * eta[0] + p[1].to_f64() * eta[1];
                    acc + Complex::exp_i(std::f64::consts::TAU * phase) * x
                });
            assert!(
                (actual - expected).norm() < 1e-10,
                "{n}: {actual} vs {expected}"
            );
        }
    }
    Ok(())
}

#[test]
fn ambient_congruences() -> GeomResult<()> {
    let ctx = Context::new();
    let even = standard(1).scale(&Rat::from(2))?;
    let pred = and(bounds(1, &int(12)), modulo(E::Coord(0), 3, 0));
    let dom = Dom::from_presburger(&ctx, even.clone(), vec![], &pred)?;
    assert!(dom.is_equal(
        &Dom::from_presburger(&ctx, standard(1), vec![], &pred)?.restrict_to_sublattice(&even)?
    )?);
    assert_eq!(dom.points()?.len(), 2);
    for x in [0, 6] {
        assert!(dom.contains_point(&RatVec::from_ints(&[x]))?);
    }
    let bcc = Lattice::bcc_3d();
    assert!(matches!(
        Dom::from_presburger(&ctx, bcc.clone(), vec![], &modulo(E::Coord(0), 2, 0)),
        Err(GeomError::InvalidInput(_))
    ));
    let doubled = E::Scale(Rat::from(2), E::Coord(0).into());
    let slice = Dom::from_presburger(&ctx, bcc, vec![], &modulo(doubled, 4, 1))?;
    for i in -6i64..=6 {
        assert_eq!(
            slice.contains_point(&RatVec::new(vec![Rat::new(i, 2); 3]))?,
            i.rem_euclid(4) == 1
        );
    }
    Ok(())
}

#[test]
fn euclidean_division_and_locals() -> GeomResult<()> {
    let ctx = Context::new();
    for m in [-3, i64::MIN] {
        for i in -7i64..=7 {
            let pred = and(
                cmp(E::Div(E::Coord(0).into(), m), Eq, int(i.div_euclid(m))),
                modulo(E::Coord(0), m, i.rem_euclid(m)),
            );
            assert!(
                Dom::from_presburger(&ctx, standard(1), vec![], &pred)?
                    .contains_point(&RatVec::from_ints(&[i]))?
            );
        }
    }
    let half = E::Scale(Rat::new(1, 2), E::Div(E::Coord(0).into(), 3).into());
    assert!(Dom::from_presburger(&ctx, standard(1), vec![], &modulo(half.clone(), 2, 0)).is_err());
    let restored = E::Add(half.clone().into(), half.into());
    let diff = E::Sub(restored.into(), E::Div(E::Coord(0).into(), 5).into());
    let dom = Dom::from_presburger(&ctx, standard(1), vec![], &modulo(diff, 2, 1))?;
    for i in -20i64..=20 {
        assert_eq!(
            dom.contains_point(&RatVec::from_ints(&[i]))?,
            (i.div_euclid(3) - i.div_euclid(5)).rem_euclid(2) == 1
        );
    }
    Ok(())
}

#[test]
fn boolean_operations_and_validation() -> GeomResult<()> {
    let ctx = Context::new();
    let pred = P::Not(
        P::Or(
            P::False.into(),
            P::NotEqual(E::Neg(E::Coord(0).into()), int(1)).into(),
        )
        .into(),
    );
    let dom = Dom::from_presburger(&ctx, standard(1), vec![], &pred)?;
    assert_eq!(dom.points()?, [RatVec::from_ints(&[-1])]);
    for names in [vec![String::new()], vec!["N".into(), "N".into()]] {
        assert!(Dom::from_presburger(&ctx, standard(1), names, &P::True).is_err());
    }
    for expr in [
        E::Param("N".into()),
        E::Coord(1),
        E::Div(int(0).into(), 0),
        E::Mod(int(0).into(), 0),
    ] {
        assert!(Dom::from_presburger(&ctx, standard(1), vec![], &cmp(expr, Eq, int(0))).is_err());
    }
    Ok(())
}

#[test]
fn large_indices_and_coarse_basis_change() -> GeomResult<()> {
    let fine = cyclic()?.sublattice().clone();
    let coarse = standard(2).scale(&Rat::from(4))?;
    let group = coarse.cosets_in(&fine)?;
    assert_eq!(
        group
            .inclusion_matrix()?
            .mul_mat(&group.quotient_to_sublattice_matrix()?)?,
        *group.hnf()
    );
    for k in [[-11, 5], [8, -9], [0, 0]] {
        let (_, rem, sub) = group.decompose_coords(&k)?;
        let point = coarse
            .to_ambient_coords(&RatVec::from_ints(&sub))?
            .add(&fine.to_ambient_coords(&RatVec::from_ints(&rem))?)?;
        assert_eq!(fine.to_ambient_coords(&RatVec::from_ints(&k))?, point);
    }
    let large = standard(2)
        .scale(&Rat::from_int(i64::MAX))?
        .cosets_in(&standard(2))?;
    assert!(large.rank_of_coords(&[0, i64::MAX - 1]).is_err());
    assert_eq!(
        large.rank_of_coords(&large.coords_of_rank(usize::MAX)?)?,
        usize::MAX
    );
    let huge = standard(1)
        .scale(&Rat::from_int(1_i128 << 80))?
        .cosets_in(&standard(1))?;
    assert!(huge.radices().is_err());
    assert!(huge.reduce_coords(&[-1]).is_err());
    Ok(())
}
