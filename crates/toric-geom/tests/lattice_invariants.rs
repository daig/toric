use std::collections::HashSet;
use std::f64::consts::{PI, SQRT_2};
use toric_geom::{AmbientSpace, GeomError, GeomResult, Lattice, Rat, RatMat, RatVec};

fn close(actual: f64, expected: f64) {
    assert!((actual - expected).abs() < 1e-15, "{actual} != {expected}");
}

fn check(lattice: &Lattice, squared: &Rat, count: usize, density: f64) -> GeomResult<()> {
    assert_eq!(&lattice.shortest_norm_sq()?, squared);
    assert_eq!(lattice.kissing_number()?, count);
    close(lattice.packing_density()?, density);
    Ok(())
}

#[test]
fn zero_dimension() {
    let lattice = Lattice::standard(AmbientSpace::euclidean(0));
    for error in [
        lattice.shortest_vectors().unwrap_err(),
        lattice.shortest_norm_sq().unwrap_err(),
        lattice.lambda1().unwrap_err(),
        lattice.packing_radius().unwrap_err(),
        lattice.kissing_number().unwrap_err(),
        lattice.packing_density().unwrap_err(),
    ] {
        assert!(matches!(error, GeomError::InvalidInput(message)
            if message == "lattice invariants require positive dimension"));
    }
}

#[test]
fn cubic() -> GeomResult<()> {
    for (d, density) in [(1, 1.0), (2, PI / 4.0), (3, PI / 6.0)] {
        let lattice = Lattice::standard(AmbientSpace::euclidean(d));
        check(&lattice, &Rat::one(), 2 * d, density)?;
    }
    Ok(())
}

#[test]
fn hexagonal_metric() -> GeomResult<()> {
    let lattice = Lattice::hexagonal_a2();
    check(&lattice, &Rat::one(), 6, PI / (2.0 * 3.0_f64.sqrt()))?;
    let (_, vectors) = lattice.shortest_vectors()?;
    assert!(vectors.contains(&RatVec::from_ints(&[1, -1])));
    assert!(vectors.contains(&RatVec::from_ints(&[-1, 1])));
    Ok(())
}

#[test]
fn checkerboards_and_dual() -> GeomResult<()> {
    check(
        &Lattice::fcc_3d(),
        &Rat::from_int(2),
        12,
        PI / (3.0 * SQRT_2),
    )?;
    check(
        &Lattice::bcc_3d(),
        &Rat::new(3, 4),
        8,
        PI * 3.0_f64.sqrt() / 8.0,
    )?;
    check(
        &Lattice::checkerboard_d(4)?,
        &Rat::from_int(2),
        24,
        PI.powi(2) / 16.0,
    )?;
    assert_eq!(Lattice::checkerboard_d(5)?.kissing_number()?, 40);
    Ok(())
}

#[test]
fn e8_minimal_vectors() -> GeomResult<()> {
    let lattice = Lattice::e8();
    check(&lattice, &Rat::from_int(2), 240, PI.powi(4) / 384.0)?;
    close(lattice.lambda1()?, SQRT_2);
    close(lattice.packing_radius()?, SQRT_2 / 2.0);
    let (norm, vectors) = lattice.shortest_vectors()?;
    assert_eq!(norm, Rat::from_int(2));
    assert_eq!(vectors.len(), 240);
    let unique: HashSet<_> = vectors.into_iter().collect();
    assert_eq!(unique.len(), 240);
    for vector in &unique {
        assert!(lattice.contains_point(vector)?);
        assert_eq!(lattice.space().norm_squared(vector)?, norm);
        assert!(unique.contains(&vector.neg()));
    }
    Ok(())
}

#[test]
fn unimodular_basis_change() -> GeomResult<()> {
    let space = AmbientSpace::euclidean(3);
    let basis =
        RatMat::from_int_rows(&[&[6, 5, -7], &[0, 4, 3], &[0, 0, 5]])?.scale(&Rat::new(1, 3));
    let change = RatMat::from_int_rows(&[&[1, 7, -3], &[0, 1, 4], &[0, 0, -1]])?;
    let changed = Lattice::from_cols(space.clone(), basis.mul_mat(&change)?)?;
    let original = Lattice::from_cols(space, basis)?;
    assert_eq!(original.shortest_norm_sq()?, changed.shortest_norm_sq()?);
    assert_eq!(original.kissing_number()?, changed.kissing_number()?);
    assert_eq!(
        original.packing_density()?.to_bits(),
        changed.packing_density()?.to_bits()
    );
    let vectors = |lattice: &Lattice| -> GeomResult<HashSet<_>> {
        Ok(lattice.shortest_vectors()?.1.into_iter().collect())
    };
    assert_eq!(vectors(&original)?, vectors(&changed)?);
    Ok(())
}
