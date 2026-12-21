//! Discrete Presburger lattice domains `Dom = P @ L` (`NncPoly ∩ Lattice`).

use std::fmt;

use isl::{
    Aff, Context, LocalSpace, Map, MapSpace, MultiAff, Point, ScanError, Set, SetDim, SetSpace,
    SpaceDim, Val,
};
use num_bigint::BigInt;
use num_traits::One;

use crate::{
    AmbientSpace, ConstraintRel, GeomError, GeomResult, Lattice, NncPoly, PresburgerExpr as Expr,
    PresburgerPred as Pred, Rat, RatMat, RatVec,
};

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
            Self::Uncovered { point } => write!(f, "uncovered point {point}"),
            Self::OutOfDomain { piece_index, point } => {
                write!(
                    f,
                    "piece {piece_index} contains out-of-domain point {point}"
                )
            }
            Self::Overlap {
                first_piece,
                second_piece,
                point,
            } => {
                write!(
                    f,
                    "pieces {first_piece} and {second_piece} overlap at {point}"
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

fn linear_form(local: &LocalSpace, coeffs: impl IntoIterator<Item = BigInt>) -> GeomResult<Aff> {
    let mut aff = Aff::zero_on_domain(local.clone());
    for (i, n) in coeffs.into_iter().enumerate() {
        let x = Aff::var_on_domain(local.clone(), SetDim::Set, i);
        aff = aff.add(x.scale_val(Rat::from_int(n).to_isl_val(local.ctx())?));
    }
    Ok(aff)
}

/// Coordinate interpretation for quasi-affine morphism expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AffCoordMode {
    /// `Coord(i)` reads source lattice component `k_i`. Each output specifies
    /// an integer component of the target lattice.
    Component,
    /// `Coord(i)` reads `(B_source * k)_i`. Convert the physical outputs
    /// to target components with `B_target^-1` after evaluating all expressions.
    Ambient,
}

pub(crate) struct AffBuilder<'a> {
    mode: AffCoordMode,
    space: SetSpace,
    local: LocalSpace,
    names: &'a [String],
    basis: &'a RatMat,
}

impl<'a> AffBuilder<'a> {
    pub(crate) fn new(
        space: SetSpace,
        names: &'a [String],
        basis: &'a RatMat,
        mode: AffCoordMode,
    ) -> Self {
        let local = LocalSpace::from(space.clone().into_space());
        Self {
            mode,
            space,
            local,
            names,
            basis,
        }
    }

    pub(crate) fn outputs(&self, exprs: &[Expr], target: &Lattice) -> GeomResult<Vec<Aff>> {
        let values = exprs
            .iter()
            .map(|expr| {
                let (num, den) = self.expr(expr)?;
                Ok(num.scale_down_val(self.val(&den)?))
            })
            .collect::<GeomResult<Vec<_>>>()?;
        if self.mode == AffCoordMode::Component {
            return Ok(values);
        }
        // Apply the inverse basis to the finished expressions. In particular,
        // no coefficient from the target basis may enter a local floor.
        (0..target.dim())
            .map(|j| {
                let mut component = Aff::zero_on_domain(self.local.clone());
                for (r, value) in values.iter().enumerate() {
                    let coeff = target.basis_inv().get(j, r);
                    if !coeff.is_zero() {
                        component = component
                            .add(value.clone().scale_val(coeff.to_isl_val(self.local.ctx())?));
                    }
                }
                Ok(component)
            })
            .collect()
    }

    fn val(&self, n: &BigInt) -> GeomResult<Val> {
        Rat::from_int(n.clone()).to_isl_val(self.local.ctx())
    }

    // ISL normalizes scaling by the gcd of the denominator and the complete
    // coefficient row, including the constant and all lifted local divisions.
    fn normalize(&self, aff: Aff, den: BigInt) -> GeomResult<(Aff, BigInt)> {
        if den.is_one() {
            return Ok((aff, den));
        }
        let rational = aff.scale_down_val(self.val(&den)?);
        let divisor = rational
            .denominator()
            .ok_or_else(|| GeomError::InvalidInput("nonfinite expression".into()))?;
        let reduced = Rat::from_isl_val(&divisor)
            .ok_or_else(|| GeomError::InvalidInput("invalid denominator".into()))?;
        Ok((rational.scale_val(divisor), reduced.num().clone()))
    }

    fn combine(&self, lhs: &Expr, rhs: &Expr, subtract: bool) -> GeomResult<(Aff, BigInt)> {
        let (left, left_den) = self.expr(lhs)?;
        let (right, right_den) = self.expr(rhs)?;
        let left = left.scale_val(self.val(&right_den)?);
        let right = right.scale_val(self.val(&left_den)?);
        self.normalize(
            if subtract {
                left.sub(right)
            } else {
                left.add(right)
            },
            left_den * right_den,
        )
    }

    fn expr(&self, expr: &Expr) -> GeomResult<(Aff, BigInt)> {
        match expr {
            Expr::Const(r) => Ok((
                Aff::val_on_domain(self.local.clone(), self.val(r.num())?),
                r.den().clone(),
            )),
            Expr::Coord(i) => {
                if *i >= self.basis.rows() {
                    return Err(GeomError::DimensionMismatch {
                        expected: self.basis.rows(),
                        actual: i.saturating_add(1),
                    });
                }
                if self.mode == AffCoordMode::Component {
                    return Ok((
                        Aff::var_on_domain(self.local.clone(), SetDim::Set, *i),
                        BigInt::one(),
                    ));
                }
                let (row, den) = self.basis.row(*i).clear_denominators();
                Ok((linear_form(&self.local, row)?, den))
            }
            Expr::Param(name) => {
                let index = self.names.iter().position(|n| n == name).ok_or_else(|| {
                    GeomError::InvalidInput(format!("unknown parameter `{name}`"))
                })?;
                Ok((
                    Aff::var_on_domain(self.local.clone(), SetDim::Param, index),
                    BigInt::one(),
                ))
            }
            Expr::Neg(e) => {
                let (a, d) = self.expr(e)?;
                Ok((a.neg(), d))
            }
            Expr::Add(a, b) | Expr::Sub(a, b) => self.combine(a, b, matches!(expr, Expr::Sub(..))),
            Expr::Scale(r, e) => {
                let (a, d) = self.expr(e)?;
                self.normalize(a.scale_val(self.val(r.num())?), d * r.den())
            }
            Expr::Div(e, m) | Expr::Mod(e, m) => {
                if *m == 0 {
                    return Err(GeomError::InvalidInput(
                        "division or modulo by zero in Presburger expression".into(),
                    ));
                }
                let (aff, den) = self.expr(e)?;
                if !den.is_one() {
                    return Err(GeomError::InvalidInput(
                        "division or modulo requires an integer-valued operand".into(),
                    ));
                }
                let magnitude = Rat::from_int(i128::from(*m).abs()).to_isl_val(self.local.ctx())?;
                let quotient = aff.clone().scale_down_val(magnitude).floor();
                let quotient = if *m > 0 { quotient } else { quotient.neg() };
                Ok((
                    if matches!(expr, Expr::Div(..)) {
                        quotient
                    } else {
                        aff.sub(quotient.scale_val(self.local.ctx().val(*m)))
                    },
                    den,
                ))
            }
        }
    }

    fn compare(mut diff: Aff, rel: ConstraintRel) -> GeomResult<Set> {
        use ConstraintRel::{Eq, Gt, Le, Lt};
        if rel == Eq {
            return Ok(Set::from_basic_set(diff.zero_basic_set()?));
        }
        if matches!(rel, Le | Lt) {
            diff = diff.neg();
        }
        if matches!(rel, Lt | Gt) {
            diff = diff.add_constant_val(-1);
        }
        Ok(Set::from_basic_set(diff.nonneg_basic_set()?))
    }

    fn pred(&self, pred: &Pred) -> GeomResult<Set> {
        Ok(match pred {
            Pred::True => Set::universe(self.space.clone()),
            Pred::False => Set::empty(self.space.clone()),
            Pred::Compare { lhs, rel, rhs } => {
                Self::compare(self.combine(lhs, rhs, true)?.0, *rel)?
            }
            Pred::NotEqual(a, b) => {
                let (diff, _) = self.combine(a, b, true)?;
                Self::compare(diff.clone(), ConstraintRel::Lt)?
                    .union(Self::compare(diff, ConstraintRel::Gt)?)?
            }
            Pred::And(a, b) => self.pred(a)?.intersect(self.pred(b)?)?,
            Pred::Or(a, b) => self.pred(a)?.union(self.pred(b)?)?,
            Pred::Not(a) => Set::universe(self.space.clone()).subtract(&self.pred(a)?)?,
        })
    }
}

impl Dom {
    /// Interpret coordinate expressions in ambient space.
    pub fn from_presburger(
        ctx: &Context,
        lattice: Lattice,
        param_names: Vec<String>,
        pred: &Pred,
    ) -> GeomResult<Self> {
        let mut space = ctx.set_space(param_names.len(), lattice.dim());
        for (i, name) in param_names.iter().enumerate() {
            if name.is_empty() || param_names[..i].contains(name) {
                return Err(GeomError::InvalidInput(
                    "parameter names must be nonempty and unique".into(),
                ));
            }
            space = space.set_dim_name(SetDim::Param, i, name.as_str());
        }
        let coords = AffBuilder::new(space, &param_names, lattice.basis(), AffCoordMode::Ambient)
            .pred(pred)?;
        Self::from_lattice_coords(lattice, param_names, coords)
    }

    fn pullback(&self, lattice: &Lattice, inclusion: &RatMat, offset: &[i64]) -> GeomResult<Self> {
        let space = self.coords.set_space();
        let local = LocalSpace::from(space.clone().into_space());
        let affs = offset
            .iter()
            .enumerate()
            .map(|(i, &c)| {
                let row = inclusion.row(i);
                let coeffs = row.as_slice().iter().map(|x| x.num().clone());
                Ok(linear_form(&local, coeffs)?.add_constant(self.ctx().val(c)))
            })
            .collect::<GeomResult<Vec<_>>>()?;
        let ma = MultiAff::new(MapSpace::from_set(space), affs);
        let coords = self.coords.clone().preimage_multi_aff(ma)?;
        Self::from_lattice_coords(lattice.clone(), self.param_names.clone(), coords)
    }

    pub fn restrict_to_sublattice(&self, sublattice: &Lattice) -> GeomResult<Self> {
        if !sublattice.is_sublattice_of(&self.lattice)? {
            return Err(GeomError::IncommensurateLattices);
        }
        let inclusion = self.lattice.basis_inv().mul_mat(sublattice.basis())?;
        self.pullback(sublattice, &inclusion, &vec![0; self.dim()])
    }

    /// Return coarse coordinates after subtracting the ranked representative.
    pub fn coset_slice(&self, group: &crate::CosetGroup, rank: usize) -> GeomResult<Self> {
        if group.superlattice() != &self.lattice {
            return Err(GeomError::SpaceMismatch);
        }
        let c = group.coords_of_rank(rank)?;
        self.pullback(group.sublattice(), &group.inclusion_matrix()?, &c)
    }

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

    pub(crate) fn with_coords(&self, coords: Set) -> Self {
        Self {
            lattice: self.lattice.clone(),
            param_names: self.param_names.clone(),
            coords,
        }
    }

    pub(crate) fn compatible(&self, other: &Self) -> GeomResult<()> {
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

    pub(crate) fn ambient_point(&self, point: &Point) -> GeomResult<RatVec> {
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

    /// Restrict the domain to a parameter set or zero-dimensional set tuple.
    /// Named parameters can be supplied in a different order.
    pub fn intersect_params(&self, params: &Set) -> GeomResult<Self> {
        if !self.ctx().same_context(params.ctx()) {
            return Err(GeomError::ContextMismatch);
        }
        if params.set_space().n_set() != 0 || params.basic_sets().any(|b| b.is_rational()) {
            return Err(GeomError::InvalidInput(
                "expected integer parameter constraints".into(),
            ));
        }
        let model = self.coords.space();
        let mut aligned = params.clone();
        if !model.has_equal_params(params.space()) {
            if model.n_param() != params.space().n_param()
                || (0..self.n_params()).any(|i| {
                    !model.has_dim_name(SpaceDim::Param, i)
                        || !params.space().has_dim_name(SpaceDim::Param, i)
                })
            {
                return Err(GeomError::SpaceMismatch);
            }
            aligned = aligned.align_params(model);
            if !model.has_equal_params(aligned.space()) {
                return Err(GeomError::SpaceMismatch);
            }
        }
        Ok(self.with_coords(self.coords.clone().intersect_params(aligned)?))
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
        Ok(self
            .partition_failure(pieces)?
            .map_or(Ok(()), |(err, _)| Err(err)))
    }

    // Keep the raw sample so parametric callers can also decode the parameters.
    pub(crate) fn partition_failure(
        &self,
        pieces: &[&Self],
    ) -> GeomResult<Option<(CoverageError, Point)>> {
        for (piece_index, piece) in pieces.iter().enumerate() {
            if let Some(sample) = piece.subtract(self)?.coords.sample_point()? {
                let point = self.ambient_point(&sample)?;
                return Ok(Some((
                    CoverageError::OutOfDomain { piece_index, point },
                    sample,
                )));
            }
        }
        for (first_piece, first) in pieces.iter().enumerate() {
            for (second_piece, second) in pieces.iter().enumerate().skip(first_piece + 1) {
                if let Some(sample) = first.intersect(second)?.coords.sample_point()? {
                    let point = self.ambient_point(&sample)?;
                    return Ok(Some((
                        CoverageError::Overlap {
                            first_piece,
                            second_piece,
                            point,
                        },
                        sample,
                    )));
                }
            }
        }
        let mut covered = self.subtract(self)?;
        for piece in pieces {
            covered = covered.union(piece)?;
        }
        if let Some(sample) = self.subtract(&covered)?.coords.sample_point()? {
            let point = self.ambient_point(&sample)?;
            return Ok(Some((CoverageError::Uncovered { point }, sample)));
        }
        Ok(None)
    }
}
