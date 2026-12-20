//! Compile-time packing and multi-tiling verification with exact witnesses.

use std::fmt;

use crate::{Dom, GeomError, GeomResult, Lattice, NncPoly, Rat, RatVec};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverlapWitness {
    /// Nonzero lattice shift whose translate overlaps the original interior.
    pub shift: RatVec,
    /// Concrete point in both interiors.
    pub overlap_point: RatVec,
}

impl fmt::Display for OverlapWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "shift {:?} overlaps at {:?}",
            self.shift, self.overlap_point
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TilingFailure {
    /// Translates overlap on a set of positive measure.
    Overlap(OverlapWitness),
    /// The exact volume ratio differs from the requested level.
    VolumeMismatch {
        poly_coord_volume: Rat,
        lattice_coord_det: Rat,
        expected_level: usize,
    },
    /// Multiplicity differs from the requested level at an interior point.
    WrongMultiplicity {
        point: RatVec,
        expected: usize,
        actual: usize,
    },
}

impl fmt::Display for TilingFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Overlap(witness) => witness.fmt(f),
            Self::VolumeMismatch {
                poly_coord_volume,
                lattice_coord_det,
                expected_level,
            } => {
                write!(
                    f,
                    "volume ratio {poly_coord_volume} / {lattice_coord_det} differs from {expected_level}"
                )
            }
            Self::WrongMultiplicity {
                point,
                expected,
                actual,
            } => {
                write!(f, "multiplicity {actual} at {point:?}, expected {expected}")
            }
        }
    }
}

fn validate(poly: &NncPoly, lattice: &Lattice, operation: &'static str) -> GeomResult<()> {
    if poly.space() != lattice.space() {
        return Err(GeomError::SpaceMismatch);
    }
    if poly.n_params() != 0 {
        return Err(GeomError::ParametricNotSupported(operation));
    }
    if !poly.is_bounded()? {
        return Err(GeomError::UnboundedPolytope);
    }
    Ok(())
}

/// Check whether lattice translates have disjoint interiors.
pub fn packs(poly: &NncPoly, lattice: &Lattice) -> GeomResult<Result<(), OverlapWitness>> {
    validate(poly, lattice, "packs")?;
    // Taking interiors first also handles unions and lower-dimensional pieces.
    let interior = poly.interior()?;
    let diff_int = interior.minkowski_diff(&interior)?;
    let hits = diff_int.at(lattice)?.subtract(&Dom::singleton(
        poly.ctx(),
        lattice.clone(),
        &RatVec::zeros(poly.dim()),
    )?)?;
    let Some(shift) = hits.sample_point()? else {
        return Ok(Ok(()));
    };
    let overlap_region = interior.intersect(&interior.translate(&shift)?)?;
    let overlap_point = overlap_region
        .sample_rational_point()?
        .expect("shift in interior difference");
    Ok(Err(OverlapWitness {
        shift,
        overlap_point,
    }))
}

/// Check almost-everywhere tiling at the specified positive multiplicity.
pub fn tiles(
    poly: &NncPoly,
    lattice: &Lattice,
    level: usize,
) -> GeomResult<Result<(), TilingFailure>> {
    if level == 0 {
        return Err(GeomError::InvalidInput(
            "tiling level must be positive".into(),
        ));
    }
    validate(poly, lattice, "tiles")?;
    let vol = poly.coord_volume()?;
    let det = lattice.coord_det()?;
    if vol != &Rat::from_int(level) * &det {
        return Ok(Err(TilingFailure::VolumeMismatch {
            poly_coord_volume: vol,
            lattice_coord_det: det,
            expected_level: level,
        }));
    }
    if level == 1 {
        return Ok(packs(poly, lattice)?.map_err(TilingFailure::Overlap));
    }
    let fund = NncPoly::parallelepiped_half_open(
        poly.ctx(),
        poly.space().clone(),
        &RatVec::zeros(poly.dim()),
        lattice.basis(),
    )?
    .interior()?;
    let candidates = fund
        .minkowski_diff(poly)?
        .closure()?
        .at(lattice)?
        .points()?;
    let interior = poly.interior()?;
    let mut cells = vec![(fund, 0)];
    for shift in candidates {
        let shifted_open = interior.translate(&shift)?;
        if shifted_open.is_empty()? {
            continue;
        }
        let shifted_outside = shifted_open.closure()?.complement()?;
        let mut next = Vec::new();
        for (cell, count) in cells {
            let inside = cell.intersect(&shifted_open)?;
            if !inside.is_empty()? {
                next.push((inside, count + 1));
            }
            let outside = cell.intersect(&shifted_outside)?;
            if !outside.is_empty()? {
                next.push((outside, count));
            }
        }
        cells = next;
    }
    for (cell, actual) in cells {
        if actual != level {
            let point = cell.sample_rational_point()?.expect("nonempty open cell");
            return Ok(Err(TilingFailure::WrongMultiplicity {
                point,
                expected: level,
                actual,
            }));
        }
    }
    Ok(Ok(()))
}
