//! Continuous Not-Necessarily-Closed (NNC) rational polyhedra (`NncPoly`).
//!
//! Backed by a rational `isl::Set` in `Q^{D+1}` where the last set dimension is an
//! `epsilon` slack variable (`0 <= epsilon <= 1`), downward-closed on `(0, 1]`.
//! A point `x ∈ Q^D` belongs to `P` iff there exists `epsilon > 0` such that
//! `(x, epsilon)` belongs to the backing `isl::Set`.

use crate::{AmbientSpace, GeomError, GeomResult, HalfSpace, ParamHalfSpace, Rat, RatMat, RatVec};
use isl::{BasicSet, Constraint, Context, LocalSpaceDim, LpResult, Set, SetDim, SetSpace};

#[derive(Clone, Debug)]
pub struct NncPoly {
    space: AmbientSpace,
    param_names: Vec<String>,
    set: Set,
}

fn check_dim(expected: usize, actual: usize) -> GeomResult<()> {
    if expected != actual {
        return Err(GeomError::DimensionMismatch { expected, actual });
    }
    Ok(())
}

fn rational(value: &isl::Val) -> Rat {
    Rat::from_isl_val(value).expect("finite rational solver coefficient")
}

// Rows are stored in constant, parameter, coordinate order.
fn row(constraint: &Constraint) -> Vec<Rat> {
    let coefficients = constraint.coefficients();
    (0..coefficients.len())
        .map(|i| rational(&coefficients.element(i)))
        .collect()
}

fn add_row(basic: BasicSet, coefficients: Vec<Rat>, equality: bool) -> GeomResult<BasicSet> {
    let (ints, _) = RatVec::new(coefficients).clear_denominators();
    let space = basic.set_space();
    let mut constraint = if equality {
        Constraint::equality_zero(space.clone())
    } else {
        Constraint::inequality_zero(space.clone())
    };
    constraint = constraint.set_constant(Rat::from(ints[0].clone()).to_isl_val(basic.ctx())?);
    for (i, value) in ints.into_iter().skip(1).enumerate() {
        let (dim, pos) = if i < space.n_param() {
            (LocalSpaceDim::Param, i)
        } else {
            (LocalSpaceDim::Set, i - space.n_param())
        };
        constraint =
            constraint.set_coefficient(dim, pos, Rat::from(value).to_isl_val(basic.ctx())?);
    }
    Ok(basic.add_constraint(constraint))
}

fn slack_bounds(space: SetSpace) -> BasicSet {
    let pos = space.n_set() - 1;
    let lower =
        Constraint::inequality_zero(space.clone()).set_coefficient(LocalSpaceDim::Set, pos, 1);
    let upper = Constraint::inequality_zero(space.clone())
        .set_constant(1)
        .set_coefficient(LocalSpaceDim::Set, pos, -1);
    BasicSet::universe(space)
        .set_rational(true)
        .add_constraint(lower)
        .add_constraint(upper)
}

fn empty_set(space: SetSpace) -> Set {
    Set::from_basic_set(BasicSet::empty(space).set_rational(true))
}

fn positive_witness(basic: &BasicSet) -> GeomResult<Option<RatVec>> {
    let space = basic.set_space();
    let mut objective = vec![0; 1 + space.n_param() + space.n_set()];
    *objective.last_mut().unwrap() = 1;
    match basic.solve_lp(true, &basic.ctx().int_vec(objective), 1)? {
        LpResult::Optimal { value, witness } if rational(&value).is_positive() => {
            let den = rational(&witness.element(0));
            Ok(Some(RatVec::new(
                (1..witness.len())
                    .map(|i| rational(&witness.element(i)) / den.clone())
                    .collect(),
            )))
        }
        _ => Ok(None),
    }
}

// Downward closure guarantees that a live disjunct has only zero-slack
// equalities and nonpositive slack inequalities (apart from redundant rows).
// Eliminate slack exactly over integer coordinates, including general lower bounds.
fn integer_basic(basic: &BasicSet) -> GeomResult<BasicSet> {
    let space = basic.set_space();
    let dim = space.n_set() - 1;
    let mut result = BasicSet::universe(space.drop_set_dims(dim, 1));
    let mut upper = Vec::new();
    let mut lower = Vec::new();
    for c in basic.constraints() {
        let mut coefficients = row(&c);
        let eps = coefficients.pop().unwrap();
        if eps.is_zero() {
            result = add_row(result, coefficients, c.is_equality())?;
        } else {
            if c.is_equality() {
                if eps.is_positive() {
                    upper.push((coefficients.iter().map(|v| -v).collect(), eps.clone()));
                } else {
                    lower.push((coefficients.iter().map(|v| -v).collect(), -&eps));
                }
            }
            if eps.is_positive() {
                lower.push((coefficients, eps));
            } else {
                upper.push((coefficients, -eps));
            }
        }
    }
    for (u, k) in upper {
        let mut strict = u.clone();
        strict[0] = &strict[0] - &Rat::one();
        result = add_row(result, strict, false)?;
        for (l, m) in &lower {
            result = add_row(
                result,
                u.iter().zip(l).map(|(a, b)| a * m + b * &k).collect(),
                false,
            )?;
        }
    }
    Ok(result)
}

// The caller supplies a nonparametric rational closure, without slack.
pub(crate) fn piece_dim(basic: &BasicSet) -> GeomResult<isize> {
    if basic.is_empty()? {
        return Ok(-1);
    }
    let d = basic.set_space().n_set();
    let equations: Vec<_> = basic
        .clone()
        .detect_equalities()?
        .constraints()
        .into_iter()
        .filter(Constraint::is_equality)
        .collect();
    let mut matrix = isl::IntMat::zero(basic.ctx(), equations.len(), d);
    for (i, eq) in equations.iter().enumerate() {
        let coefficients = eq.coefficients();
        for j in 0..d {
            matrix = matrix.set_element(i, j, coefficients.element(j + 1));
        }
    }
    Ok((d - matrix.rank()) as isize)
}

impl NncPoly {
    /// Discretize this polyhedron on a lattice.
    pub fn at(&self, lattice: &crate::Lattice) -> GeomResult<crate::Dom> {
        crate::Dom::from_poly_at_lattice(self, lattice)
    }

    pub fn dim(&self) -> usize {
        self.space.dim()
    }
    pub fn space(&self) -> &AmbientSpace {
        &self.space
    }
    pub fn ctx(&self) -> &Context {
        self.set.ctx()
    }
    pub fn param_names(&self) -> &[String] {
        &self.param_names
    }
    pub fn n_params(&self) -> usize {
        self.param_names.len()
    }
    pub fn raw_eps_set(&self) -> &Set {
        &self.set
    }

    fn with_set(&self, set: Set) -> Self {
        Self {
            space: self.space.clone(),
            param_names: self.param_names.clone(),
            set,
        }
    }

    fn compatible(&self, other: &Self) -> GeomResult<()> {
        if !self.ctx().same_context(other.ctx()) {
            return Err(GeomError::ContextMismatch);
        }
        if self.space != other.space || self.param_names != other.param_names {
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

    pub fn universe(ctx: &Context, space: AmbientSpace) -> Self {
        let set = Set::from_basic_set(slack_bounds(ctx.set_space(0, space.dim() + 1)));
        Self {
            space,
            param_names: Vec::new(),
            set,
        }
    }

    pub fn empty(ctx: &Context, space: AmbientSpace) -> Self {
        let set = empty_set(ctx.set_space(0, space.dim() + 1));
        Self {
            space,
            param_names: Vec::new(),
            set,
        }
    }

    pub fn from_halfspaces(
        ctx: &Context,
        space: AmbientSpace,
        halfspaces: &[HalfSpace],
    ) -> GeomResult<Self> {
        let parametric = halfspaces
            .iter()
            .map(|h| ParamHalfSpace::new(h.coeffs.clone(), RatVec::zeros(0), h.rel, h.rhs.clone()))
            .collect::<Vec<_>>();
        Self::from_param_halfspaces(ctx, space, Vec::new(), &parametric)
    }

    pub fn from_param_halfspaces(
        ctx: &Context,
        space: AmbientSpace,
        param_names: Vec<String>,
        halfspaces: &[ParamHalfSpace],
    ) -> GeomResult<Self> {
        let mut isl_space = ctx.set_space(param_names.len(), space.dim() + 1);
        for (i, name) in param_names.iter().enumerate() {
            if name.is_empty() || param_names[..i].contains(name) {
                return Err(GeomError::InvalidInput(
                    "parameter names must be nonempty and unique".into(),
                ));
            }
            isl_space = isl_space.set_dim_name(SetDim::Param, i, name.as_str());
        }
        let mut basic = slack_bounds(isl_space);
        for h in halfspaces {
            h.validate_dims(space.dim(), param_names.len())?;
            let (a, c, eq, strict) =
                HalfSpace::new(h.var_coeffs.clone(), h.rel, h.rhs.clone()).normalized_ge_zero();
            let p = match h.rel {
                crate::ConstraintRel::Le | crate::ConstraintRel::Lt => h.param_coeffs.clone(),
                _ => h.param_coeffs.neg(),
            };
            let mut coefficients = vec![c];
            coefficients.extend(p.into_vec());
            coefficients.extend(a.into_vec());
            let (ints, _) = RatVec::new(coefficients).clear_denominators();
            let mut coefficients: Vec<_> = ints.into_iter().map(Rat::from).collect();
            coefficients.push(Rat::from(if strict { -1 } else { 0 }));
            basic = add_row(basic, coefficients, eq)?;
        }
        Ok(Self {
            space,
            param_names,
            set: Set::from_basic_set(basic),
        })
    }

    pub fn from_vertices(
        ctx: &Context,
        space: AmbientSpace,
        vertices: &[RatVec],
    ) -> GeomResult<Self> {
        let dim = space.dim();
        for v in vertices {
            check_dim(dim, v.len())?;
        }
        if vertices.is_empty() {
            return Ok(Self::empty(ctx, space));
        }
        let flat = RatVec::new(
            vertices
                .iter()
                .flat_map(|v| v.as_slice().iter().cloned())
                .collect(),
        );
        let (scaled, lcm) = flat.clear_denominators();
        let coords = ctx.set_space(0, dim);
        let mut points = empty_set(coords.clone());
        for (idx, _) in vertices.iter().enumerate() {
            let mut point = BasicSet::universe(coords.clone()).set_rational(true);
            for i in 0..dim {
                let val = Rat::from(-scaled[idx * dim + i].clone()).to_isl_val(ctx)?;
                let eq = Constraint::equality_zero(coords.clone())
                    .set_constant(val)
                    .set_coefficient(LocalSpaceDim::Set, i, ctx.val(1));
                point = point.add_constraint(eq);
            }
            points = points.union(Set::from_basic_set(point))?;
        }
        let hull = points
            .convex_hull()?
            .set_rational(true)
            .insert_set_dims(dim, 1);
        let bounds = slack_bounds(hull.set_space());
        let mut poly = Self {
            space,
            param_names: Vec::new(),
            set: Set::from_basic_set(hull.intersect(bounds)?),
        };
        let inv = Rat::new(1, lcm);
        if !inv.is_one() {
            poly = poly.scale(&inv)?;
        }
        Ok(poly)
    }

    fn box_impl(
        ctx: &Context,
        space: AmbientSpace,
        bounds: &[(Rat, Rat)],
        open: bool,
    ) -> GeomResult<Self> {
        check_dim(space.dim(), bounds.len())?;
        let mut rows = Vec::new();
        for (i, (lo, hi)) in bounds.iter().enumerate() {
            let axis = RatVec::unit(space.dim(), i);
            rows.push(HalfSpace::ge(axis.clone(), lo.clone()));
            rows.push(if open {
                HalfSpace::lt(axis, hi.clone())
            } else {
                HalfSpace::le(axis, hi.clone())
            });
        }
        Self::from_halfspaces(ctx, space, &rows)
    }

    pub fn box_closed(
        ctx: &Context,
        space: AmbientSpace,
        bounds: &[(Rat, Rat)],
    ) -> GeomResult<Self> {
        Self::box_impl(ctx, space, bounds, false)
    }

    pub fn box_half_open(
        ctx: &Context,
        space: AmbientSpace,
        bounds: &[(Rat, Rat)],
    ) -> GeomResult<Self> {
        Self::box_impl(ctx, space, bounds, true)
    }

    pub fn parallelepiped_half_open(
        ctx: &Context,
        space: AmbientSpace,
        origin: &RatVec,
        edges: &RatMat,
    ) -> GeomResult<Self> {
        check_dim(space.dim(), origin.len())?;
        check_dim(space.dim(), edges.rows())?;
        check_dim(space.dim(), edges.cols())?;
        edges.inv()?;
        let dim = space.dim();
        Self::box_half_open(ctx, space, &vec![(Rat::zero(), Rat::one()); dim])?
            .apply_linear(edges)?
            .translate(origin)
    }

    fn live(&self, basic: &BasicSet) -> GeomResult<bool> {
        if self.n_params() == 0 {
            return Ok(positive_witness(basic)?.is_some());
        }
        // Project continuous coordinates before enforcing integrality of parameters.
        let params = basic.clone().project_out(SetDim::Set, 0, self.dim())?;
        Ok(!integer_basic(&params)?.is_empty()?)
    }

    pub fn is_empty(&self) -> GeomResult<bool> {
        for basic in self.set.basic_sets() {
            if self.live(&basic)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub fn contains_point(&self, point: &RatVec) -> GeomResult<bool> {
        self.nonparametric("contains_point")?;
        check_dim(self.dim(), point.len())?;
        let rows = point
            .as_slice()
            .iter()
            .enumerate()
            .map(|(i, v)| HalfSpace::eq(RatVec::unit(self.dim(), i), v.clone()))
            .collect::<Vec<_>>();
        let singleton = Self::from_halfspaces(self.ctx(), self.space.clone(), &rows)?;
        Ok(!self.intersect(&singleton)?.is_empty()?)
    }

    pub fn sample_rational_point(&self) -> GeomResult<Option<RatVec>> {
        self.nonparametric("sample_rational_point")?;
        for basic in self.set.basic_sets() {
            if let Some(point) = positive_witness(&basic)? {
                return Ok(Some(RatVec::new(point.as_slice()[..self.dim()].to_vec())));
            }
        }
        Ok(None)
    }

    pub fn intersect(&self, other: &Self) -> GeomResult<Self> {
        self.compatible(other)?;
        Ok(self.with_set(self.set.clone().intersect(&other.set)?))
    }

    pub fn union(&self, other: &Self) -> GeomResult<Self> {
        self.compatible(other)?;
        Ok(self.with_set(self.set.clone().union(&other.set)?))
    }

    pub fn complement(&self) -> GeomResult<Self> {
        let space = self.set.set_space();
        let mut result = Set::from_basic_set(slack_bounds(space.clone()));
        for basic in self.set.basic_sets() {
            if !self.live(&basic)? {
                continue;
            }
            let mut negated = empty_set(space.clone());
            for constraint in basic.remove_redundancies()?.constraints() {
                let mut coefficients = row(&constraint);
                let eps = coefficients.pop().unwrap();
                if eps.is_positive() {
                    continue;
                } // Redundant lower slack bounds.
                if constraint.is_equality() {
                    let mut positive = coefficients.clone();
                    positive.push(Rat::from(-1));
                    negated = negated.union(Set::from_basic_set(add_row(
                        slack_bounds(space.clone()),
                        positive,
                        false,
                    )?))?;
                }
                let mut negative: Vec<_> = coefficients.into_iter().map(|v| -v).collect();
                negative.push(if eps.is_negative() {
                    Rat::zero()
                } else {
                    Rat::from(-1)
                });
                negated = negated.union(Set::from_basic_set(add_row(
                    slack_bounds(space.clone()),
                    negative,
                    false,
                )?))?;
            }
            result = result.intersect(negated)?;
        }
        Ok(self.with_set(result))
    }

    pub fn subtract(&self, other: &Self) -> GeomResult<Self> {
        self.intersect(&other.complement()?)
    }

    pub fn is_subset(&self, other: &Self) -> GeomResult<bool> {
        self.subtract(other)?.is_empty()
    }
    pub fn is_equal(&self, other: &Self) -> GeomResult<bool> {
        Ok(self.is_subset(other)? && other.is_subset(self)?)
    }

    /// Rational relaxation of the closure, pruning globally empty disjuncts.
    /// For parametric fiberwise closure, use the closure method to retain slack
    /// feasibility at each parameter value.
    pub fn closure_rational_set(&self) -> GeomResult<Set> {
        let mut result = empty_set(self.set.set_space().drop_set_dims(self.dim(), 1));
        for basic in self.set.basic_sets() {
            if self.live(&basic)? {
                let closed = basic.fix_val(SetDim::Set, self.dim(), 0)?.project_out(
                    SetDim::Set,
                    self.dim(),
                    1,
                )?;
                result = result.union(Set::from_basic_set(closed))?;
            }
        }
        Ok(result)
    }

    pub fn closure(&self) -> GeomResult<Self> {
        let mut result = empty_set(self.set.set_space());
        for basic in self.set.basic_sets() {
            if !self.live(&basic)? {
                continue;
            }
            let mut closed = basic
                .clone()
                .fix_val(SetDim::Set, self.dim(), 0)?
                .project_out(SetDim::Set, self.dim(), 1)?
                .add_set_dims(1)
                .intersect(slack_bounds(self.set.set_space()))?;
            if self.n_params() > 0 {
                // At a fixed parameter value a disjunct can collapse to an
                // empty strict fiber. Retain its positive-slack feasibility.
                let guard = basic
                    .project_out(SetDim::Set, 0, self.dim())?
                    .insert_set_dims(0, self.dim());
                closed = closed.intersect(guard)?;
            }
            result = result.union(Set::from_basic_set(closed))?;
        }
        Ok(self.with_set(result))
    }

    pub(crate) fn live_pieces(&self) -> GeomResult<Vec<BasicSet>> {
        let mut pieces = Vec::new();
        for basic in self.set.basic_sets() {
            if self.live(&basic)? {
                pieces.push(basic);
            }
        }
        Ok(pieces)
    }

    pub fn interior(&self) -> GeomResult<Self> {
        if self.n_params() == 0 {
            let mut pieces = self.live_pieces()?;
            let empty = || Self::empty(self.ctx(), self.space.clone());
            if pieces.is_empty() {
                return Ok(empty());
            }
            if pieces.len() == 1 {
                let piece = self.with_set(Set::from_basic_set(pieces.pop().unwrap()));
                let mut open = slack_bounds(self.set.set_space());
                for basic in piece.closure_rational_set()?.basic_sets() {
                    for c in basic
                        .detect_equalities()?
                        .remove_redundancies()?
                        .constraints()
                    {
                        if c.is_equality() {
                            return Ok(empty());
                        }
                        let mut coefficients = row(&c);
                        coefficients.push(Rat::from(-1));
                        open = add_row(open, coefficients, false)?;
                    }
                }
                return Ok(if self.live(&open)? {
                    self.with_set(Set::from_basic_set(open))
                } else {
                    empty()
                });
            }
        }
        self.complement()?.closure()?.complement()
    }

    pub fn rel_int(&self) -> GeomResult<Self> {
        if self.n_params() == 0 && self.set.n_basic_set() > 1 {
            // Adjacent pieces can contain neighborhoods across a seam. Group
            // by affine hull before taking interiors, preserving strict fibers.
            // Positive slack varies over an interval in every live disjunct,
            // so the lifted affine hull has a free slack coordinate.
            let mut groups = Vec::<(BasicSet, Self)>::new();
            for basic in self.live_pieces()? {
                let hull = basic.clone().affine_hull()?;
                let piece = self.with_set(Set::from_basic_set(basic));
                if let Some((_, group)) = groups.iter_mut().find(|(a, _)| a.plain_is_equal(&hull)) {
                    *group = group.union(&piece)?;
                } else {
                    groups.push((hull, piece));
                }
            }
            let mut result = Self::empty(self.ctx(), self.space.clone());
            for (hull, group) in groups {
                let inner = if group.set.n_basic_set() == 1 {
                    group.rel_int()?
                } else {
                    let flat = self.with_set(Set::from_basic_set(
                        hull.intersect(slack_bounds(self.set.set_space()))?,
                    ));
                    group.subtract(&flat.subtract(&group)?.closure()?)?
                };
                result = result.union(&inner)?;
            }
            return Ok(result);
        }
        let space = self.set.set_space();
        let mut result = empty_set(space.clone());
        for original in self.set.basic_sets() {
            if !self.live(&original)? {
                continue;
            }
            let piece = self.with_set(Set::from_basic_set(original));
            let mut inner = piece.closure()?;
            for basic in piece.closure_rational_set()?.basic_sets() {
                for c in basic
                    .detect_equalities()?
                    .remove_redundancies()?
                    .constraints()
                {
                    if c.is_equality() {
                        continue;
                    }
                    let mut coefficients = row(&c);
                    coefficients.push(Rat::from(-1));
                    let strict = self.with_set(Set::from_basic_set(add_row(
                        slack_bounds(space.clone()),
                        coefficients,
                        false,
                    )?));
                    let mut allowed = strict.clone();
                    if self.n_params() > 0 {
                        // A facet can become an equality on a special fiber.
                        // Require strictness only when it is feasible there.
                        let feasible = piece
                            .intersect(&strict)?
                            .set
                            .project_out(SetDim::Set, 0, self.dim())?
                            .insert_set_dims(0, self.dim());
                        allowed = allowed.union(&self.with_set(feasible).complement()?)?;
                    }
                    inner = inner.intersect(&allowed)?;
                }
            }
            result = result.union(inner.set)?;
        }
        Ok(self.with_set(result))
    }

    /// Relative boundary, retaining the parameter space.
    pub fn boundary(&self) -> GeomResult<Self> {
        if self.n_params() != 0 || self.set.basic_sets().len() != 1 {
            return self.closure()?.subtract(&self.rel_int()?);
        }
        // For one convex piece, subtracting the relative interior amounts
        // to making each non-universal inequality tight in turn. Avoid
        // constructing and simplifying a large strict complement.
        let mut result = empty_set(self.set.set_space());
        for basic in self.closure_rational_set()?.basic_sets() {
            let closed = basic.detect_equalities()?;
            let lifted = closed
                .clone()
                .add_set_dims(1)
                .intersect(slack_bounds(self.set.set_space()))?;
            for c in closed.constraints() {
                if !c.is_equality() {
                    let mut coefficients = row(&c);
                    coefficients.push(Rat::zero());
                    let face = add_row(lifted.clone(), coefficients, true)?;
                    result = result.add_basic_set(face);
                }
            }
        }
        Ok(self.with_set(result))
    }

    /// Closed rational convex hull, computed before lifting back to slack space.
    pub fn convex_hull(&self) -> GeomResult<Self> {
        let closed = self.closure()?.closure_rational_set()?;
        if closed.is_empty()? {
            return Ok(self.with_set(empty_set(self.set.set_space())));
        }
        let lifted = closed
            .convex_hull()?
            .set_rational(true)
            .add_set_dims(1)
            .intersect(slack_bounds(self.set.set_space()))?;
        Ok(self.with_set(Set::from_basic_set(lifted)))
    }

    /// Maximum affine dimension of a live piece, or -1 for the empty set.
    pub fn intrinsic_dim(&self) -> GeomResult<isize> {
        self.nonparametric("intrinsic_dim")?;
        let mut k = -1;
        for basic in self.set.basic_sets() {
            // A visible coordinate equality bounds the dimension even
            // before solving for positive slack (common on large boundaries).
            if k >= 0
                && k == self.dim() as isize - 1
                && basic.n_equality() > 0
                && basic
                    .constraints()
                    .iter()
                    .any(|c| c.is_equality() && row(c)[1..=self.dim()].iter().any(|a| !a.is_zero()))
            {
                continue;
            }
            let piece = self.with_set(Set::from_basic_set(basic));
            for closed in piece.closure_rational_set()?.basic_sets() {
                k = k.max(piece_dim(&closed)?);
            }
            if k == self.dim() as isize {
                break;
            }
        }
        Ok(k)
    }

    /// Hausdorff measure in the highest dimension present.
    pub fn hausdorff_volume(&self) -> GeomResult<f64> {
        Ok(crate::PolyFourier::compile_hausdorff(self)?.volume())
    }

    /// Polar with respect to the ambient inner product.
    pub fn polar(&self) -> GeomResult<Self> {
        self.nonparametric("polar")?;
        if self.is_empty()? {
            return Err(GeomError::InvalidInput(
                "polar requires a non-empty bounded polytope".into(),
            ));
        }
        if !self.is_bounded()? {
            return Err(GeomError::UnboundedPolytope);
        }
        let hull = self.convex_hull()?;
        if !hull
            .interior()?
            .contains_point(&RatVec::zeros(self.dim()))?
        {
            return Err(GeomError::InvalidInput(
                "polar(P) requires the origin 0 to lie strictly inside interior(hull(P))".into(),
            ));
        }
        let mut halfspaces = Vec::new();
        for basic in hull.closure_rational_set()?.basic_sets() {
            for v in crate::fourier::vertices(&basic, self.dim())? {
                halfspaces.push(HalfSpace::le(self.space.gram().mul_vec(&v)?, Rat::one()));
            }
        }
        Self::from_halfspaces(self.ctx(), self.space.clone(), &halfspaces)
    }

    pub fn is_bounded(&self) -> GeomResult<bool> {
        Ok(self.closure_rational_set()?.is_bounded()?)
    }

    pub fn intersect_integer_lattice(&self) -> GeomResult<Set> {
        let mut result = Set::empty(self.set.set_space().drop_set_dims(self.dim(), 1));
        for basic in self.set.basic_sets() {
            if self.live(&basic)? {
                result = result.union(Set::from_basic_set(integer_basic(&basic)?))?;
            }
        }
        Ok(result.coalesce()?)
    }

    // Work in (input, output, slack) coordinates and eliminate the unwanted
    // tuple over Q. Sharing slack preserves the positive-witness semantics.
    fn linear_relation(&self, mat: &RatMat, shift: &RatVec, preimage: bool) -> GeomResult<Self> {
        let input = mat.cols();
        let output = mat.rows();
        check_dim(output, shift.len())?;
        check_dim(self.dim(), if preimage { output } else { input })?;
        let offset = 1 + self.n_params();
        let count = if preimage { input } else { output };
        let removed = if preimage { output } else { input };
        let start = if preimage { input } else { 0 };
        let mut result = empty_set(
            self.set
                .set_space()
                .drop_set_dims(0, self.dim())
                .insert_set_dims(0, count),
        );
        for basic in self.set.basic_sets() {
            let mut lifted = basic.insert_set_dims(if preimage { 0 } else { input }, count);
            for i in 0..output {
                let mut coefficients = vec![Rat::zero(); offset + input + output + 1];
                coefficients[0] = shift[i].clone();
                for j in 0..input {
                    coefficients[offset + j] = mat.get(i, j).clone();
                }
                coefficients[offset + input + i] = Rat::from(-1);
                lifted = add_row(lifted, coefficients, true)?;
            }
            result = result.union(Set::from_basic_set(lifted.project_out(
                SetDim::Set,
                start,
                removed,
            )?))?;
        }
        let space = if count == self.dim() {
            self.space.clone()
        } else {
            AmbientSpace::euclidean(count)
        };
        Ok(Self {
            space,
            param_names: self.param_names.clone(),
            set: result,
        })
    }

    pub fn translate(&self, shift: &RatVec) -> GeomResult<Self> {
        self.linear_relation(&RatMat::identity(self.dim()), shift, false)
    }

    pub fn scale(&self, factor: &Rat) -> GeomResult<Self> {
        self.apply_linear(&RatMat::identity(self.dim()).scale(factor))
    }

    /// A linear image in the existing metric for square maps, or standard
    /// Euclidean coordinates when the ambient dimension changes.
    pub fn apply_linear(&self, mat: &RatMat) -> GeomResult<Self> {
        self.linear_relation(mat, &RatVec::zeros(mat.rows()), false)
    }

    /// A linear preimage, using standard Euclidean coordinates if the
    /// input dimension differs from the existing ambient dimension.
    pub fn preimage_linear(&self, mat: &RatMat) -> GeomResult<Self> {
        self.linear_relation(mat, &RatVec::zeros(mat.rows()), true)
    }

    pub fn minkowski_sum(&self, other: &Self) -> GeomResult<Self> {
        self.compatible(other)?;
        let d = self.dim();
        let offset = 1 + self.n_params();
        let mut result = empty_set(self.set.set_space());
        for a in self.set.basic_sets() {
            for b in other.set.basic_sets() {
                let mut lifted = a
                    .clone()
                    .insert_set_dims(d, 2 * d)
                    .intersect(b.insert_set_dims(0, d).insert_set_dims(2 * d, d))?;
                for i in 0..d {
                    let mut coefficients = vec![Rat::zero(); offset + 3 * d + 1];
                    coefficients[offset + i] = Rat::one();
                    coefficients[offset + d + i] = Rat::one();
                    coefficients[offset + 2 * d + i] = Rat::from(-1);
                    lifted = add_row(lifted, coefficients, true)?;
                }
                result = result.union(Set::from_basic_set(lifted.project_out(
                    SetDim::Set,
                    0,
                    2 * d,
                )?))?;
            }
        }
        Ok(self.with_set(result))
    }

    pub fn minkowski_diff(&self, other: &Self) -> GeomResult<Self> {
        self.minkowski_sum(&other.scale(&Rat::from(-1))?)
    }

    pub fn coord_volume(&self) -> GeomResult<Rat> {
        self.nonparametric("coord_volume")?;
        if !self.is_bounded()? {
            return Err(GeomError::UnboundedPolytope);
        }
        let d = self.dim();
        let factorial = (1..=d).fold(Rat::one(), |v, i| v * Rat::from_int(i));
        let mut volume = Rat::zero();
        // Subtract previous pieces in NNC arithmetic to avoid integer strict
        // inequalities in isl's disjointification of rational sets.
        let closed = self.closure_rational_set()?;
        let mut pieces = Vec::new();
        let mut previous = Vec::<BasicSet>::new();
        for basic in closed.basic_sets() {
            let lifted = basic
                .clone()
                .add_set_dims(1)
                .intersect(slack_bounds(self.set.set_space()))?;
            let mut pending = vec![self.with_set(Set::from_basic_set(lifted))];
            for earlier in &previous {
                let mut next = Vec::new();
                for mut rest in pending {
                    // First violated constraint gives a disjoint partition.
                    for constraint in earlier.constraints() {
                        let mut coefficients = row(&constraint);
                        coefficients.push(Rat::zero());
                        let single = self.with_set(Set::from_basic_set(add_row(
                            slack_bounds(self.set.set_space()),
                            coefficients,
                            constraint.is_equality(),
                        )?));
                        let outside = rest.subtract(&single)?;
                        for b in outside.set.basic_sets() {
                            let part = self.with_set(Set::from_basic_set(b));
                            if !part.is_empty()? {
                                next.push(part);
                            }
                        }
                        rest = rest.intersect(&single)?;
                    }
                }
                pending = next;
            }
            previous.push(basic);
            pieces.extend(pending);
        }
        for piece in pieces {
            for basic in piece.closure_rational_set()?.basic_sets() {
                if d == 0 {
                    volume = volume + Rat::one();
                    continue;
                }
                let basic = basic.detect_equalities()?;
                if basic.constraints().iter().any(Constraint::is_equality) {
                    continue;
                }
                let vertices = basic.compute_vertices()?;
                let mut simplices = Vec::new();
                vertices.foreach_cell(|cell| {
                    cell.foreach_simplex(|simplex| {
                        let mut points = Vec::new();
                        simplex.foreach_vertex(|vertex| {
                            let expr = vertex.expr()?;
                            points.push(RatVec::new(
                                (0..d)
                                    .map(|i| {
                                        let aff = expr.at(i);
                                        rational(&aff.coefficients().unwrap().element(0))
                                            / rational(&aff.denominator().unwrap())
                                    })
                                    .collect(),
                            ));
                            Ok(())
                        })?;
                        simplices.push(points);
                        Ok(())
                    })
                })?;
                for points in simplices {
                    if points.len() != d + 1 {
                        continue;
                    }
                    let cols = points[1..]
                        .iter()
                        .map(|p| p.sub(&points[0]).map(RatVec::into_vec))
                        .collect::<GeomResult<Vec<_>>>()?;
                    volume = volume + RatMat::from_cols(cols)?.det()?.abs() / factorial.clone();
                }
            }
        }
        Ok(volume)
    }

    pub fn volume_squared(&self) -> GeomResult<Rat> {
        let volume = self.coord_volume()?;
        Ok(&(&volume * &volume) * self.space.gram_det())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn closed(ctx: &Context, bounds: &[(i64, i64)]) -> NncPoly {
        let bounds = bounds
            .iter()
            .map(|&(a, b)| (Rat::from(a), Rat::from(b)))
            .collect::<Vec<_>>();
        NncPoly::box_closed(ctx, AmbientSpace::euclidean(bounds.len()), &bounds).unwrap()
    }

    #[test]
    fn strict_intervals() {
        let ctx = Context::new();
        let space = AmbientSpace::euclidean(1);
        let axis = RatVec::from_ints(&[1]);
        let open = NncPoly::from_halfspaces(
            &ctx,
            space.clone(),
            &[
                HalfSpace::gt(axis.clone(), Rat::zero()),
                HalfSpace::lt(axis.clone(), Rat::new(1, 2)),
            ],
        )
        .unwrap();
        assert!(!open.is_empty().unwrap());
        assert!(
            open.contains_point(&RatVec::new(vec![Rat::new(1, 4)]))
                .unwrap()
        );
        for endpoint in [Rat::zero(), Rat::new(1, 2)] {
            assert!(!open.contains_point(&RatVec::new(vec![endpoint])).unwrap());
        }
        assert!(
            open.intersect_integer_lattice()
                .unwrap()
                .is_empty()
                .unwrap()
        );
        assert!(
            open.closure()
                .unwrap()
                .is_equal(
                    &NncPoly::box_closed(&ctx, space.clone(), &[(Rat::zero(), Rat::new(1, 2))])
                        .unwrap()
                )
                .unwrap()
        );
        assert_eq!(open.coord_volume().unwrap(), Rat::new(1, 2));
        let empty = NncPoly::from_halfspaces(
            &ctx,
            space,
            &[
                HalfSpace::gt(axis.clone(), Rat::zero()),
                HalfSpace::lt(axis, Rat::zero()),
            ],
        )
        .unwrap();
        assert!(empty.is_empty().unwrap());
        assert!(empty.closure().unwrap().is_empty().unwrap());
    }

    #[test]
    fn adjacent_squares_and_l_shape() {
        let ctx = Context::new();
        let a = closed(&ctx, &[(0, 1), (0, 1)]);
        let b = closed(&ctx, &[(1, 2), (0, 1)]);
        let interior = a.union(&b).unwrap().interior().unwrap();
        assert!(
            interior
                .is_equal(&closed(&ctx, &[(0, 2), (0, 1)]).interior().unwrap())
                .unwrap()
        );
        assert!(
            interior
                .contains_point(&RatVec::new(vec![Rat::one(), Rat::new(1, 2)]))
                .unwrap()
        );
        let l = closed(&ctx, &[(0, 2), (0, 1)])
            .union(&closed(&ctx, &[(0, 1), (0, 2)]))
            .unwrap();
        assert_eq!(l.coord_volume().unwrap(), Rat::from(3));
    }

    #[test]
    fn parametric_triangle() {
        let ctx = Context::new();
        let triangle = NncPoly::from_param_halfspaces(
            &ctx,
            AmbientSpace::euclidean(2),
            vec!["t".into()],
            &[
                ParamHalfSpace::new(
                    RatVec::from_ints(&[1, 0]),
                    RatVec::zeros(1),
                    crate::ConstraintRel::Ge,
                    Rat::zero(),
                ),
                ParamHalfSpace::new(
                    RatVec::from_ints(&[0, 1]),
                    RatVec::zeros(1),
                    crate::ConstraintRel::Ge,
                    Rat::zero(),
                ),
                ParamHalfSpace::new(
                    RatVec::from_ints(&[2, 2]),
                    RatVec::from_ints(&[1]),
                    crate::ConstraintRel::Le,
                    Rat::zero(),
                ),
            ],
        )
        .unwrap();
        let relative = triangle
            .rel_int()
            .unwrap()
            .intersect_integer_lattice()
            .unwrap();
        let zero_fiber = relative
            .fix_val(SetDim::Param, 0, 0)
            .unwrap()
            .project_out(SetDim::Param, 0, 1)
            .unwrap();
        assert_eq!(zero_fiber.count_val().unwrap(), ctx.val(1));
        for (poly, counts) in [
            (triangle.clone(), vec![1, 3, 3, 6, 6]),
            (triangle.interior().unwrap(), vec![0, 0, 0, 0, 1, 1, 3]),
        ] {
            let lattice = poly.intersect_integer_lattice().unwrap();
            for (i, count) in counts.into_iter().enumerate() {
                let fiber = lattice
                    .clone()
                    .fix_val(SetDim::Param, 0, (i + 1) as i64)
                    .unwrap()
                    .project_out(SetDim::Param, 0, 1)
                    .unwrap();
                assert_eq!(fiber.count_val().unwrap(), ctx.val(count));
            }
        }
    }

    #[test]
    fn hull_before_lifting() -> GeomResult<()> {
        let ctx = Context::new();
        let space = AmbientSpace::euclidean(3);
        let reeve = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 1, 17]].map(|v| RatVec::from_ints(&v));
        let tetra = ctx.with_max_operations(12_000, |ctx| {
            NncPoly::from_vertices(ctx, space.clone(), &reeve)
        })?;
        assert_eq!(tetra.coord_volume()?, Rat::new(17, 6));
        let perm = [
            [1, 2, 3],
            [1, 3, 2],
            [2, 1, 3],
            [2, 3, 1],
            [3, 1, 2],
            [3, 2, 1],
        ]
        .map(|v| RatVec::from_ints(&v));
        let segment = [
            RatVec::new(vec![Rat::new(1, 2), Rat::new(2, 3), Rat::zero()]),
            RatVec::zeros(3),
        ];
        for points in [&segment[..1], &segment[..], &perm[..], &reeve[..]] {
            let hull = NncPoly::from_vertices(&ctx, space.clone(), points)?;
            let mut lifted = NncPoly::empty(&ctx, space.clone());
            for v in points {
                let eqs = (0..3)
                    .map(|i| HalfSpace::eq(RatVec::unit(3, i), v[i].clone()))
                    .collect::<Vec<_>>();
                lifted = lifted.union(&NncPoly::from_halfspaces(&ctx, space.clone(), &eqs)?)?;
            }
            lifted.set = Set::from_basic_set(lifted.set.convex_hull()?.set_rational(true));
            assert!(hull.is_equal(&lifted)?);
            assert_eq!(hull.interior()?.is_empty()?, points.len() != 4);
        }
        Ok(())
    }

    #[test]
    fn hull_volumes_and_difference() {
        let ctx = Context::new();
        for (points, expected) in [
            (vec![vec![0, 0], vec![3, 0], vec![0, 2]], Rat::from(3)),
            (
                vec![vec![0, 0, 0], vec![1, 0, 0], vec![0, 1, 0], vec![0, 0, 1]],
                Rat::new(1, 6),
            ),
        ] {
            let vertices = points
                .iter()
                .map(|p| RatVec::from_ints(p))
                .collect::<Vec<_>>();
            let poly =
                NncPoly::from_vertices(&ctx, AmbientSpace::euclidean(points[0].len()), &vertices)
                    .unwrap();
            assert_eq!(poly.coord_volume().unwrap(), expected);
        }
        let half_tri = NncPoly::from_vertices(
            &ctx,
            AmbientSpace::euclidean(2),
            &[
                RatVec::zeros(2),
                RatVec::new(vec![Rat::new(1, 2), Rat::zero()]),
                RatVec::new(vec![Rat::zero(), Rat::new(1, 2)]),
            ],
        )
        .unwrap();
        assert_eq!(half_tri.coord_volume().unwrap(), Rat::new(1, 8));
        assert_eq!(half_tri.oriented_facets().unwrap().len(), 3);
        let mut vertices = Vec::new();
        for zero in 0..3 {
            for a in [-1, 1] {
                for b in [-2, 2] {
                    for swap in [false, true] {
                        let mut v = vec![0; 3];
                        v[(zero + 1) % 3] = if swap { b } else { a };
                        v[(zero + 2) % 3] = if swap { a } else { b };
                        vertices.push(RatVec::from_ints(&v));
                    }
                }
            }
        }
        let poly = NncPoly::from_vertices(&ctx, AmbientSpace::euclidean(3), &vertices).unwrap();
        assert_eq!(poly.coord_volume().unwrap(), Rat::from(32));
        let interior = poly.minkowski_diff(&poly).unwrap().interior().unwrap();
        for point in [[0, 0, 0], [3, 0, 0]] {
            assert!(interior.contains_point(&RatVec::from_ints(&point)).unwrap());
        }
        for point in [[4, 0, 0], [3, 3, 0]] {
            assert!(!interior.contains_point(&RatVec::from_ints(&point)).unwrap());
        }
    }

    #[test]
    fn lattice_parallelepiped() {
        let ctx = Context::new();
        let poly = NncPoly::parallelepiped_half_open(
            &ctx,
            AmbientSpace::euclidean(2),
            &RatVec::zeros(2),
            &RatMat::from_int_cols(&[&[3, 1], &[1, 2]]).unwrap(),
        )
        .unwrap();
        assert_eq!(
            poly.intersect_integer_lattice()
                .unwrap()
                .count_val()
                .unwrap(),
            ctx.val(5)
        );
    }

    #[test]
    fn parameter_feasibility_and_affine_maps() {
        let ctx = Context::new();
        let impossible = NncPoly::from_param_halfspaces(
            &ctx,
            AmbientSpace::euclidean(1),
            vec!["p".into()],
            &[ParamHalfSpace::new(
                RatVec::zeros(1),
                RatVec::from_ints(&[2]),
                crate::ConstraintRel::Eq,
                Rat::from(-1),
            )],
        )
        .unwrap();
        assert!(impossible.is_empty().unwrap());
        assert!(
            impossible
                .intersect_integer_lattice()
                .unwrap()
                .is_empty()
                .unwrap()
        );
        let p = NncPoly::box_half_open(
            &ctx,
            AmbientSpace::euclidean(1),
            &[(Rat::zero(), Rat::new(1, 2))],
        )
        .unwrap();
        let negative = p.scale(&Rat::from(-2)).unwrap();
        assert!(negative.contains_point(&RatVec::from_ints(&[0])).unwrap());
        assert!(!negative.contains_point(&RatVec::from_ints(&[-1])).unwrap());
        let zero = p.scale(&Rat::zero()).unwrap();
        assert!(zero.is_equal(&closed(&ctx, &[(0, 0)])).unwrap());
        let projection = RatMat::from_int_rows(&[&[1, 0]]).unwrap();
        let preimage = p.preimage_linear(&projection).unwrap();
        assert!(!preimage.is_bounded().unwrap());
        assert!(
            preimage
                .contains_point(&RatVec::new(vec![Rat::new(1, 4), Rat::from(10)]))
                .unwrap()
        );
        assert!(
            preimage
                .apply_linear(&projection)
                .unwrap()
                .is_equal(&p)
                .unwrap()
        );
        assert!(
            NncPoly::empty(&ctx, AmbientSpace::euclidean(1))
                .scale(&Rat::zero())
                .unwrap()
                .is_empty()
                .unwrap()
        );
        assert_eq!(closed(&ctx, &[(0, 0)]).coord_volume().unwrap(), Rat::zero());
    }

    proptest! {
        #[test]
        fn boolean_topology(a in -5i64..5,b in 0i64..5,c in -5i64..5,d in 0i64..5) {
            let ctx = Context::new();
            let p = closed(&ctx,&[(a,a+b)]);
            let q = NncPoly::box_half_open(&ctx,AmbientSpace::euclidean(1),&[(Rat::from(c),Rat::from(c+d))]).unwrap();
            prop_assert!(p.union(&q).unwrap().complement().unwrap().is_equal(&p.complement().unwrap().intersect(&q.complement().unwrap()).unwrap()).unwrap());
            prop_assert!(p.intersect(&q).unwrap().complement().unwrap().is_equal(&p.complement().unwrap().union(&q.complement().unwrap()).unwrap()).unwrap());
            let union = p.union(&q).unwrap();
            prop_assert!(union.is_subset(&union.closure().unwrap()).unwrap());
            prop_assert!(union.interior().unwrap().is_subset(&union).unwrap());
            if let Some(point) = union.sample_rational_point().unwrap() {
                prop_assert!(union.contains_point(&point).unwrap());
            } else {
                prop_assert!(union.is_empty().unwrap());
            }
        }
    }
}
