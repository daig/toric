//! Discrete Presburger lattice domains `Dom = P @ L` (`NncPoly ∩ Lattice`).

use std::fmt;

use isl::{Aff, Context, LocalSpace, Map, MapSpace, MultiAff, Point, ScanError, Set, SetDim, Val};

use crate::{AmbientSpace, GeomError, GeomResult, Lattice, NncPoly, Rat, RatVec};

/// A concrete counterexample to a domain partition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoverageError {
    /// A lattice point in the target domain is not covered by any piece.
    Uncovered { point: RatVec },
    /// A piece contains a point outside the target domain.
    OutOfDomain { piece_index: usize, point: RatVec },
    /// Two pieces overlap at a concrete lattice point.
    Overlap {
        first_piece: usize,
        second_piece: usize,
        point: RatVec,
    },
}

impl fmt::Display for CoverageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Uncovered { point } => write!(f, "uncovered point {point:?}"),
            Self::OutOfDomain { piece_index, point } => {
                write!(
                    f,
                    "piece {piece_index} contains out-of-domain point {point:?}"
                )
            }
            Self::Overlap {
                first_piece,
                second_piece,
                point,
            } => {
                write!(
                    f,
                    "pieces {first_piece} and {second_piece} overlap at {point:?}"
                )
            }
        }
    }
}

/// A discrete subset of a lattice, stored in integer basis coordinates.
#[derive(Clone, Debug)]
pub struct Dom {
    lattice: Lattice,
    param_names: Vec<String>,
    coords: Set,
}

fn scan_error(err: ScanError) -> GeomError {
    match err {
        ScanError::Unbounded => GeomError::UnboundedPolytope,
        ScanError::Limit(err) => err.into(),
    }
}

impl Dom {
    pub fn from_poly_at_lattice(poly: &NncPoly, lattice: &Lattice) -> GeomResult<Self> {
        if poly.space() != lattice.space() {
            return Err(GeomError::SpaceMismatch);
        }
        let coords = poly
            .preimage_linear(lattice.basis())?
            .intersect_integer_lattice()?;
        Self::from_lattice_coords(lattice.clone(), poly.param_names().to_vec(), coords)
    }

    pub fn from_lattice_coords(
        lattice: Lattice,
        param_names: Vec<String>,
        coords: Set,
    ) -> GeomResult<Self> {
        if coords.basic_sets().any(|basic| basic.is_rational()) {
            return Err(GeomError::InvalidInput(
                "lattice coordinates must be integer".into(),
            ));
        }
        for (expected, actual) in [
            (lattice.dim(), coords.set_space().n_set()),
            (param_names.len(), coords.space().n_param()),
        ] {
            if expected != actual {
                return Err(GeomError::DimensionMismatch { expected, actual });
            }
        }
        Ok(Self {
            lattice,
            param_names,
            coords,
        })
    }

    pub fn empty(ctx: &Context, lattice: Lattice) -> Self {
        let coords = Set::empty(ctx.set_space(0, lattice.dim()));
        Self {
            lattice,
            param_names: Vec::new(),
            coords,
        }
    }

    pub fn universe(ctx: &Context, lattice: Lattice) -> Self {
        let coords = Set::universe(ctx.set_space(0, lattice.dim()));
        Self {
            lattice,
            param_names: Vec::new(),
            coords,
        }
    }

    pub fn singleton(ctx: &Context, lattice: Lattice, point: &RatVec) -> GeomResult<Self> {
        if point.len() != lattice.dim() || !lattice.contains_point(point)? {
            return Err(GeomError::InvalidInput(
                "point must belong to the lattice".into(),
            ));
        }
        let dom = Self::universe(ctx, lattice);
        Ok(dom.with_coords(dom.fix_point(point)?))
    }

    pub fn dim(&self) -> usize {
        self.lattice.dim()
    }
    pub fn space(&self) -> &AmbientSpace {
        self.lattice.space()
    }
    pub fn lattice(&self) -> &Lattice {
        &self.lattice
    }
    pub fn ctx(&self) -> &Context {
        self.coords.ctx()
    }
    pub fn param_names(&self) -> &[String] {
        &self.param_names
    }
    pub fn n_params(&self) -> usize {
        self.param_names.len()
    }
    pub fn raw_coords(&self) -> &Set {
        &self.coords
    }

    fn with_coords(&self, coords: Set) -> Self {
        Self {
            lattice: self.lattice.clone(),
            param_names: self.param_names.clone(),
            coords,
        }
    }

    fn compatible(&self, other: &Self) -> GeomResult<()> {
        if !self.ctx().same_context(other.ctx()) {
            return Err(GeomError::ContextMismatch);
        }
        if self.lattice != other.lattice
            || self.param_names != other.param_names
            || !self.coords.space().has_equal_params(other.coords.space())
            || !self.coords.space().has_equal_tuples(other.coords.space())
        {
            return Err(GeomError::SpaceMismatch);
        }
        Ok(())
    }

    fn nonparametric(&self, operation: &'static str) -> GeomResult<()> {
        if self.n_params() != 0 {
            return Err(GeomError::ParametricNotSupported(operation));
        }
        Ok(())
    }

    fn fix_point(&self, point: &RatVec) -> GeomResult<Set> {
        let k = self.lattice.to_lattice_coords(point)?;
        let mut coords = self.coords.clone();
        for (i, value) in k.as_slice().iter().enumerate() {
            coords = coords.fix_val(SetDim::Set, i, value.to_isl_val(self.ctx())?)?;
        }
        Ok(coords)
    }

    fn ambient_point(&self, point: &Point) -> GeomResult<RatVec> {
        let k = (0..self.dim())
            .map(|i| {
                Rat::from_isl_val(&point.coordinate(SetDim::Set, i))
                    .ok_or_else(|| GeomError::InvalidInput("nonfinite lattice coordinate".into()))
            })
            .collect::<GeomResult<Vec<_>>>()?;
        self.lattice.to_ambient_coords(&RatVec::new(k))
    }

    pub fn is_empty(&self) -> GeomResult<bool> {
        Ok(self.coords.is_empty()?)
    }
    pub fn is_bounded(&self) -> GeomResult<bool> {
        Ok(self.coords.is_bounded()?)
    }

    pub fn contains_point(&self, point: &RatVec) -> GeomResult<bool> {
        self.nonparametric("contains_point")?;
        if !self.lattice.contains_point(point)? {
            return Ok(false);
        }
        Ok(!self.fix_point(point)?.is_empty()?)
    }

    pub fn count_val(&self) -> GeomResult<Val> {
        self.nonparametric("count_val")?;
        self.coords.count_val().map_err(scan_error)
    }

    pub fn sample_point(&self) -> GeomResult<Option<RatVec>> {
        self.nonparametric("sample_point")?;
        self.coords
            .sample_point()?
            .as_ref()
            .map(|p| self.ambient_point(p))
            .transpose()
    }

    pub fn points(&self) -> GeomResult<Vec<RatVec>> {
        self.nonparametric("points")?;
        self.coords
            .points()
            .map_err(scan_error)?
            .map(|p| self.ambient_point(&p?))
            .collect()
    }

    pub fn is_subset(&self, other: &Self) -> GeomResult<bool> {
        self.compatible(other)?;
        Ok(self.coords.is_subset(&other.coords)?)
    }

    pub fn is_disjoint_from(&self, other: &Self) -> GeomResult<bool> {
        self.compatible(other)?;
        Ok(self.coords.is_disjoint_from(&other.coords)?)
    }

    pub fn is_equal(&self, other: &Self) -> GeomResult<bool> {
        self.compatible(other)?;
        Ok(self.coords.is_equal(&other.coords)?)
    }

    pub fn intersect(&self, other: &Self) -> GeomResult<Self> {
        self.compatible(other)?;
        Ok(self.with_coords(self.coords.clone().intersect(&other.coords)?))
    }

    pub fn union(&self, other: &Self) -> GeomResult<Self> {
        self.compatible(other)?;
        Ok(self.with_coords(self.coords.clone().union(&other.coords)?))
    }

    pub fn subtract(&self, other: &Self) -> GeomResult<Self> {
        self.compatible(other)?;
        Ok(self.with_coords(self.coords.clone().subtract(&other.coords)?))
    }

    pub fn translate(&self, shift: &RatVec) -> GeomResult<Self> {
        let k = self.lattice.to_lattice_coords(shift)?;
        if !k.is_integer() {
            return Err(GeomError::InvalidInput(
                "shift must belong to the lattice".into(),
            ));
        }
        let space = self.coords.set_space();
        let local = LocalSpace::from(space.clone().into_space());
        let affs = k
            .as_slice()
            .iter()
            .enumerate()
            .map(|(i, value)| {
                Ok(Aff::var_on_domain(local.clone(), SetDim::Set, i)
                    .add_constant(value.to_isl_val(self.ctx())?))
            })
            .collect::<GeomResult<Vec<_>>>()?;
        let map = Map::from_multi_aff(MultiAff::new(MapSpace::from_set(space), affs))?;
        Ok(self.with_coords(self.coords.clone().apply(map)?))
    }

    pub fn fix_param(&self, param_idx: usize, value: i64) -> GeomResult<Self> {
        if param_idx >= self.n_params() {
            return Err(GeomError::InvalidInput(
                "parameter index out of bounds".into(),
            ));
        }
        let coords = self
            .coords
            .clone()
            .fix_val(SetDim::Param, param_idx, value)?
            .project_out(SetDim::Param, param_idx, 1)?;
        let mut param_names = self.param_names.clone();
        param_names.remove(param_idx);
        Self::from_lattice_coords(self.lattice.clone(), param_names, coords)
    }

    /// Check a partition for all parameter values, including non-parametric domains.
    pub fn is_valid_partition(&self, pieces: &[&Self]) -> GeomResult<bool> {
        for piece in pieces {
            self.compatible(piece)?;
        }
        let mut covered = self.subtract(self)?;
        for piece in pieces {
            if !piece.is_subset(self)? || !piece.is_disjoint_from(&covered)? {
                return Ok(false);
            }
            covered = covered.union(piece)?;
        }
        covered.is_equal(self)
    }

    /// Verify a non-parametric partition, returning a concrete ambient point on failure.
    /// For symbolic parameters, use `is_valid_partition` or fix the parameters first.
    pub fn verify_partition(&self, pieces: &[&Self]) -> GeomResult<Result<(), CoverageError>> {
        for piece in pieces {
            self.compatible(piece)?;
        }
        self.nonparametric("verify_partition")?;
        for (piece_index, piece) in pieces.iter().enumerate() {
            if let Some(point) = piece.subtract(self)?.sample_point()? {
                return Ok(Err(CoverageError::OutOfDomain { piece_index, point }));
            }
        }
        for (first_piece, first) in pieces.iter().enumerate() {
            for (second_piece, second) in pieces.iter().enumerate().skip(first_piece + 1) {
                if let Some(point) = first.intersect(second)?.sample_point()? {
                    return Ok(Err(CoverageError::Overlap {
                        first_piece,
                        second_piece,
                        point,
                    }));
                }
            }
        }
        let mut covered = self.subtract(self)?;
        for piece in pieces {
            covered = covered.union(piece)?;
        }
        if let Some(point) = self.subtract(&covered)?.sample_point()? {
            return Ok(Err(CoverageError::Uncovered { point }));
        }
        Ok(Ok(()))
    }
}
