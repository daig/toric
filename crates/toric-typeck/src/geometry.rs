use crate::{Result, TypeErrorKind};
use isl::{Aff, LocalSpace, Map, MapDim, MapSpace, MultiAff, Set, SetDim};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use toric_geom::{
    AmbientSpace, ConstraintRel, CosetGroup, Dom, Lattice, Morphism, NncPoly, ParamHalfSpace,
    PresburgerExpr, PresburgerPred, Rat, RatVec,
};
use toric_ir::{
    AffExpr, AffId, BinaryOp, CosetId, DomExpr, DomId, Expr, ExprKind, GeoPredicate, LatticeId,
    LayoutHint, ParamAff, ParamConstraint, ParamDecl, PolyExpr, PolyId, Program, SpaceId, Span,
    UnaryOp,
};

pub(crate) fn invalid(message: impl Into<String>) -> crate::TypeError {
    TypeErrorKind::InvalidOperation(message.into()).into()
}
fn unbound_shift(var: &str) -> crate::TypeError {
    invalid(format!(
        "coset shift `{var}` may only appear inside `coset_sum {var} in ...`"
    ))
}
pub(crate) fn unknown(message: impl Into<String>) -> crate::TypeError {
    TypeErrorKind::UnknownIdentifier(message.into()).into()
}
pub(crate) fn prefix(names: &[String]) -> String {
    if names.is_empty() {
        String::new()
    } else {
        format!("[{}] -> ", names.join(", "))
    }
}
pub(crate) fn sample_parameters(point: &isl::Point, names: &[String]) -> String {
    if names.is_empty() {
        return String::new();
    }
    let values = names
        .iter()
        .enumerate()
        .map(|(i, name)| format!("{name}={}", point.coordinate(SetDim::Param, i)))
        .collect::<Vec<_>>();
    format!(" at {}", values.join(", "))
}
/// Construct a parameter context with an explicit zero-dimensional set tuple.
pub fn build_param_context(
    ctx: &isl::Context,
    names: &[String],
    constraints: &[ParamConstraint],
) -> Result<isl::Set> {
    for (i, name) in names.iter().enumerate() {
        if name.is_empty() || names[..i].contains(name) {
            return Err(invalid("duplicate or empty parameter name"));
        }
    }
    param_context_with(ctx, names, constraints, |a| {
        let mut expr = a.constant.to_string();
        for (name, coefficient) in &a.terms {
            if !names.contains(name) {
                return Err(unknown(name));
            }
            write!(expr, " + {coefficient} * {name}").unwrap();
        }
        Ok(expr)
    })
}

// Substituted coefficients are arbitrary precision, so render them without
// narrowing them back to the i64 coefficients of ParamAff.
fn param_context_with(
    ctx: &isl::Context,
    names: &[String],
    constraints: &[ParamConstraint],
    render: impl Fn(&ParamAff) -> Result<String>,
) -> Result<isl::Set> {
    let mut predicates = Vec::new();
    for c in constraints {
        let rel = match c.rel {
            ConstraintRel::Ge => ">=",
            ConstraintRel::Gt => ">",
            ConstraintRel::Le => "<=",
            ConstraintRel::Lt => "<",
            ConstraintRel::Eq => "=",
        };
        predicates.push(format!("{} {rel} 0", render(&c.lhs)?));
    }
    let guard = if predicates.is_empty() {
        String::new()
    } else {
        format!(": {}", predicates.join(" and "))
    };
    Ok(ctx.read_set(&format!("{}{{ [] {guard} }}", prefix(names)))?)
}
// Constant arguments and plain renamings can use the IR's symbolic substitution.
fn simple_arguments(args: &[ParamAff]) -> bool {
    args.iter()
        .all(|a| a.terms.is_empty() || (a.constant == 0 && a.terms.len() == 1 && a.terms[0].1 == 1))
}

type Env = HashMap<String, (RatVec, Rat)>;
// Raw geometry is independent of the parameter space. Instantiated references
// are cached separately for each proof context.
type ScopeKey = (Vec<String>, String);
type RefKey<I> = (I, Vec<(RatVec, Rat)>, bool);
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Definition {
    Dom(DomId),
    Aff(AffId),
}
#[derive(Default)]
struct ScopedReferences {
    polys: HashMap<RefKey<PolyId>, NncPoly>,
    doms: HashMap<RefKey<DomId>, Dom>,
    affs: HashMap<RefKey<AffId>, Morphism>,
    custom_layouts: Vec<(String, AffExpr)>,
}
#[derive(Default)]
pub(crate) struct Primitives {
    vertices: HashMap<(SpaceId, Vec<RatVec>), NncPoly>,
    voronoi: HashMap<LatticeId, NncPoly>,
    scoped: HashMap<ScopeKey, ScopedReferences>,
}
pub(crate) struct Resolver<'a> {
    pub ctx: &'a isl::Context,
    pub program: &'a Program,
    pub names: Vec<String>,
    pub context: isl::Set,
    scope_key: ScopeKey,
    primitives: &'a RefCell<Primitives>,
    active: RefCell<HashSet<Definition>>,
    pub enforce_unconstrained_dilation: bool,
}
/// Reusable per-program geometry resolution cache across lowering and inspection passes.
#[derive(Default)]
pub struct GeometryCache(RefCell<Primitives>);

impl GeometryCache {
    pub fn resolve_poly(
        &self,
        ctx: &isl::Context,
        program: &Program,
        expr: &PolyExpr,
        param_names: &[String],
        param_context: &isl::Set,
    ) -> Result<NncPoly> {
        Resolver::new(ctx, program, param_names, param_context, &self.0).poly(expr)
    }
    pub fn resolve_dom(
        &self,
        ctx: &isl::Context,
        program: &Program,
        expr: &DomExpr,
        param_names: &[String],
        param_context: &isl::Set,
    ) -> Result<Dom> {
        Resolver::new(ctx, program, param_names, param_context, &self.0).dom(expr)
    }
    pub fn resolve_aff(
        &self,
        ctx: &isl::Context,
        program: &Program,
        expr: &AffExpr,
        param_names: &[String],
        param_context: &isl::Set,
    ) -> Result<Morphism> {
        Resolver::new(ctx, program, param_names, param_context, &self.0).morphism(expr)
    }
    pub fn resolve_similarity(
        &self,
        ctx: &isl::Context,
        program: &Program,
        expr: &PolyExpr,
        param_names: &[String],
        param_context: &isl::Set,
        op: &str,
    ) -> Result<SimilaritySpec> {
        Resolver::new(ctx, program, param_names, param_context, &self.0)
            .similarity_with_shift(op, expr)
    }
}

/// Resolve a continuous polyhedron in the supplied named parameter context.
pub fn resolve_poly_expr(
    ctx: &isl::Context,
    program: &Program,
    expr: &PolyExpr,
    param_names: &[String],
    param_context: &isl::Set,
) -> Result<NncPoly> {
    Resolver::new(
        ctx,
        program,
        param_names,
        param_context,
        &RefCell::default(),
    )
    .poly(expr)
}
/// Resolve integer lattice coordinates and restrict their parameters to the context.
pub fn resolve_dom_expr(
    ctx: &isl::Context,
    program: &Program,
    expr: &DomExpr,
    param_names: &[String],
    param_context: &isl::Set,
) -> Result<Dom> {
    Resolver::new(
        ctx,
        program,
        param_names,
        param_context,
        &RefCell::default(),
    )
    .dom(expr)
}
/// Resolve and validate a morphism under the supplied parameter constraints.
pub fn resolve_aff_expr(
    ctx: &isl::Context,
    program: &Program,
    expr: &AffExpr,
    param_names: &[String],
    param_context: &isl::Set,
) -> Result<Morphism> {
    Resolver::new(
        ctx,
        program,
        param_names,
        param_context,
        &RefCell::default(),
    )
    .morphism(expr)
}
impl<'a> Resolver<'a> {
    pub fn new(
        ctx: &'a isl::Context,
        program: &'a Program,
        names: &[String],
        context: &isl::Set,
        primitives: &'a RefCell<Primitives>,
    ) -> Self {
        let names = names.to_vec();
        let scope_key = (names.clone(), context.to_string());
        Self {
            ctx,
            program,
            names,
            context: context.clone(),
            scope_key,
            primitives,
            active: RefCell::default(),
            enforce_unconstrained_dilation: true,
        }
    }

    pub fn is_custom_layout_verified(&self, dom_key: &str, aff: &AffExpr) -> bool {
        self.primitives
            .borrow()
            .scoped
            .get(&self.scope_key)
            .is_some_and(|s| {
                s.custom_layouts
                    .iter()
                    .any(|(d, a)| d == dom_key && a == aff)
            })
    }

    pub fn mark_custom_layout_verified(&self, dom_key: String, aff: AffExpr) {
        let mut cache = self.primitives.borrow_mut();
        let layouts = &mut cache
            .scoped
            .entry(self.scope_key.clone())
            .or_default()
            .custom_layouts;
        if !layouts.iter().any(|(d, a)| d == &dom_key && a == &aff) {
            layouts.push((dom_key, aff));
        }
    }

    pub fn constant_poly(&self, expr: &PolyExpr) -> Result<NncPoly> {
        if self.names.is_empty() {
            return self.poly(expr);
        }
        let empty = build_param_context(self.ctx, &[], &[])?;
        Resolver::new(self.ctx, self.program, &[], &empty, self.primitives).poly(expr)
    }

    fn env(&self) -> Env {
        self.names
            .iter()
            .enumerate()
            .map(|(i, n)| (n.clone(), (RatVec::unit(self.names.len(), i), Rat::zero())))
            .collect()
    }
    pub fn space(&self, id: SpaceId) -> Result<AmbientSpace> {
        self.program
            .spaces
            .get(id.0)
            .map(|s| s.space.clone())
            .ok_or_else(|| unknown(format!("space {}", id.0)))
    }
    pub fn lattice(&self, id: LatticeId) -> Result<&Lattice> {
        self.program
            .lattices
            .get(id.0)
            .map(|l| &l.lattice)
            .ok_or_else(|| unknown(format!("lattice {}", id.0)))
    }
    pub fn coset(&self, id: CosetId) -> Result<CosetGroup> {
        let def = self
            .program
            .cosets
            .get(id.0)
            .ok_or_else(|| unknown(format!("coset {}", id.0)))?;
        Ok(CosetGroup::new(
            self.lattice(def.superlattice)?.clone(),
            self.lattice(def.sublattice)?.clone(),
        )?)
    }
    pub fn coset_rep_dom(&self, id: CosetId) -> Result<Dom> {
        let rep = self.coset(id)?.rep_dom(self.ctx)?;
        if self.names.is_empty() {
            return Ok(rep);
        }
        let coords = rep.raw_coords().clone().align_params(self.context.space());
        Ok(Dom::from_lattice_coords(
            rep.lattice().clone(),
            self.names.clone(),
            coords.intersect_params(&self.context)?,
        )?)
    }
    pub fn universe_dom(&self, id: LatticeId) -> Result<Dom> {
        self.dom(&DomExpr::Universe(id))
    }

    fn presburger_expr(&self, expr: &PresburgerExpr, env: &Env) -> Result<PresburgerExpr> {
        use PresburgerExpr as E;
        let sub = |e| self.presburger_expr(e, env).map(Box::new);
        Ok(match expr {
            E::Const(_) | E::Coord(_) => expr.clone(),
            E::Param(name) => {
                let (coeffs, constant) = env.get(name).ok_or_else(|| unknown(name))?;
                let mut sum = E::Const(constant.clone());
                for (name, k) in self.names.iter().zip(coeffs.as_slice()) {
                    if !k.is_zero() {
                        let term = E::Scale(k.clone(), Box::new(E::Param(name.clone())));
                        sum = E::Add(Box::new(sum), Box::new(term));
                    }
                }
                sum
            }
            E::Neg(x) => E::Neg(sub(x)?),
            E::Add(x, y) => E::Add(sub(x)?, sub(y)?),
            E::Sub(x, y) => E::Sub(sub(x)?, sub(y)?),
            E::Scale(k, x) => E::Scale(k.clone(), sub(x)?),
            E::Div(x, k) => E::Div(sub(x)?, *k),
            E::Mod(x, k) => E::Mod(sub(x)?, *k),
        })
    }
    fn presburger(&self, pred: &PresburgerPred, env: &Env) -> Result<PresburgerPred> {
        use PresburgerPred as P;
        let sub = |p| self.presburger(p, env).map(Box::new);
        let expr = |e| self.presburger_expr(e, env);
        Ok(match pred {
            P::True | P::False => pred.clone(),
            P::Compare { lhs, rel, rhs } => P::Compare {
                lhs: expr(lhs)?,
                rel: *rel,
                rhs: expr(rhs)?,
            },
            P::NotEqual(x, y) => P::NotEqual(expr(x)?, expr(y)?),
            P::And(x, y) => P::And(sub(x)?, sub(y)?),
            P::Or(x, y) => P::Or(sub(x)?, sub(y)?),
            P::Not(x) => P::Not(sub(x)?),
        })
    }
    #[allow(clippy::many_single_char_names)]
    fn aff(&self, a: &ParamAff, env: &Env) -> Result<(RatVec, Rat)> {
        let mut p = RatVec::zeros(self.names.len());
        let mut c = Rat::from(a.constant);
        for (n, k) in &a.terms {
            let (v, b) = env.get(n).ok_or_else(|| unknown(n))?;
            let k = Rat::from(*k);
            p = p.add(&v.scale(&k))?;
            c = c + b * &k;
        }
        Ok((p, c))
    }
    fn args(&self, params: &[toric_ir::ParamDecl], args: &[ParamAff], env: &Env) -> Result<Env> {
        if params.len() != args.len() {
            return Err(invalid("incorrect parameter arity"));
        }
        params
            .iter()
            .zip(args)
            .map(|(p, a)| Ok((p.name.clone(), self.aff(a, env)?)))
            .collect()
    }
    fn hs(&self, space: AmbientSpace, hs: &[ParamHalfSpace]) -> Result<NncPoly> {
        Ok(NncPoly::from_param_halfspaces(
            self.ctx,
            space,
            self.names.clone(),
            hs,
        )?)
    }
    // Rebuild the disjuncts of a nonparametric NNC set, optionally scaling RHS by a symbolic positive factor.
    fn lift(&self, p: &NncPoly, factor: Option<&(RatVec, Rat)>) -> Result<NncPoly> {
        if self.names.is_empty() && factor.is_none() {
            return Ok(p.clone());
        }
        let mut result = self.hs(
            p.space().clone(),
            &[ParamHalfSpace::new(
                RatVec::zeros(p.dim()),
                RatVec::zeros(self.names.len()),
                ConstraintRel::Ge,
                Rat::one(),
            )],
        )?;
        for rows in projected_halfspaces(p) {
            let hs = rows
                .into_iter()
                .map(|h| {
                    let (params, constant) = factor.map_or_else(
                        || (RatVec::zeros(self.names.len()), h.rhs.clone()),
                        |(v, c)| (v.scale(&h.rhs), c * &h.rhs),
                    );
                    ParamHalfSpace::new(h.var_coeffs, params, h.rel, constant)
                })
                .collect::<Vec<_>>();
            result = result.union(&self.hs(p.space().clone(), &hs)?)?;
        }
        Ok(result)
    }
    pub fn poly(&self, e: &PolyExpr) -> Result<NncPoly> {
        self.poly_in(e, &self.env(), 0, self.enforce_unconstrained_dilation)
    }

    #[allow(clippy::many_single_char_names)]
    fn primitive_poly(&self, e: &PolyExpr, env: &Env) -> Result<NncPoly> {
        Ok(match e {
            PolyExpr::Universe(s) => self.hs(self.space(*s)?, &[])?,
            PolyExpr::Empty(s) => self.lift(&NncPoly::empty(self.ctx, self.space(*s)?), None)?,
            PolyExpr::HalfSpaces {
                space,
                param_names,
                halfspaces,
            } => {
                let mut hs = Vec::new();
                for h in halfspaces {
                    if h.param_coeffs.len() != param_names.len() {
                        return Err(invalid("halfspace parameter dimension"));
                    }
                    let mut p = RatVec::zeros(self.names.len());
                    let mut c = h.rhs.clone();
                    for (n, k) in param_names.iter().zip(h.param_coeffs.as_slice()) {
                        if k.is_zero() {
                            continue;
                        }
                        let (v, b) = env.get(n).ok_or_else(|| unknown(n))?;
                        p = p.add(&v.scale(k))?;
                        c = c + b * k;
                    }
                    hs.push(ParamHalfSpace::new(h.var_coeffs.clone(), p, h.rel, c));
                }
                self.hs(self.space(*space)?, &hs)?
            }
            PolyExpr::Vertices { space, vertices } => {
                let mut cache = self.primitives.borrow_mut();
                let key = (*space, vertices.clone());
                let p = match cache.vertices.entry(key) {
                    std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
                    std::collections::hash_map::Entry::Vacant(e) => e.insert(
                        NncPoly::from_vertices(self.ctx, self.space(*space)?, vertices)?,
                    ),
                };
                self.lift(p, None)?
            }
            PolyExpr::BoxClosed { space, bounds } => self.lift(
                &NncPoly::box_closed(self.ctx, self.space(*space)?, bounds)?,
                None,
            )?,
            PolyExpr::BoxHalfOpen { space, bounds } => self.lift(
                &NncPoly::box_half_open(self.ctx, self.space(*space)?, bounds)?,
                None,
            )?,
            PolyExpr::ParamBox {
                space,
                bounds,
                half_open,
            } => {
                let s = self.space(*space)?;
                if s.dim() != bounds.len() {
                    return Err(invalid("box dimension"));
                }
                let mut hs = Vec::new();
                for (i, (lo, hi)) in bounds.iter().enumerate() {
                    for (a, rel) in [
                        (lo, ConstraintRel::Ge),
                        (
                            hi,
                            if *half_open {
                                ConstraintRel::Lt
                            } else {
                                ConstraintRel::Le
                            },
                        ),
                    ] {
                        let (p, c) = self.aff(a, env)?;
                        hs.push(ParamHalfSpace::new(RatVec::unit(s.dim(), i), p, rel, c));
                    }
                }
                self.hs(s, &hs)?
            }
            PolyExpr::Voronoi(l) => {
                let mut cache = self.primitives.borrow_mut();
                let p = match cache.voronoi.entry(*l) {
                    std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
                    std::collections::hash_map::Entry::Vacant(e) => {
                        e.insert(self.lattice(*l)?.voronoi_cell(self.ctx)?)
                    }
                };
                self.lift(p, None)?
            }
            _ => unreachable!("expected primitive polytope"),
        })
    }
    fn poly_in(&self, e: &PolyExpr, env: &Env, depth: usize, enforce: bool) -> Result<NncPoly> {
        if depth > 256 {
            return Err(invalid("recursive geometry definition"));
        }
        let sub = |e| self.poly_in(e, env, depth + 1, enforce);
        Ok(match e {
            PolyExpr::ShiftCoset { var, .. } => return Err(unbound_shift(var)),
            PolyExpr::Ref { id, param_args } => {
                let d = self
                    .program
                    .polys
                    .get(id.0)
                    .ok_or_else(|| unknown(format!("poly {}", id.0)))?;
                let args = self.args(&d.params, param_args, env)?;
                // References always enter strict mode, even inside a template.
                let key = (
                    *id,
                    d.params.iter().map(|p| args[&p.name].clone()).collect(),
                    enforce,
                );
                if let Some(value) = self
                    .primitives
                    .borrow()
                    .scoped
                    .get(&self.scope_key)
                    .and_then(|s| s.polys.get(&key))
                    .cloned()
                {
                    return Ok(value);
                }
                self.require(&d.name, d.span, &d.param_constraints, &args)?;
                let resolved = self.poly_in(&d.expr, &args, depth + 1, true)?;
                if resolved.space() != &self.space(d.space)? {
                    return Err(invalid("polytope definition ambient space mismatch"));
                }
                self.primitives
                    .borrow_mut()
                    .scoped
                    .entry(self.scope_key.clone())
                    .or_default()
                    .polys
                    .insert(key, resolved.clone());
                resolved
            }
            PolyExpr::Universe(_)
            | PolyExpr::Empty(_)
            | PolyExpr::HalfSpaces { .. }
            | PolyExpr::Vertices { .. }
            | PolyExpr::BoxClosed { .. }
            | PolyExpr::BoxHalfOpen { .. }
            | PolyExpr::ParamBox { .. }
            | PolyExpr::Voronoi(_) => self.primitive_poly(e, env)?,
            PolyExpr::Interior(p) => sub(p)?.interior()?,
            PolyExpr::RelInt(p) => sub(p)?.rel_int()?,
            PolyExpr::Closure(p) => sub(p)?.closure()?,
            PolyExpr::Boundary(p) => sub(p)?.boundary()?,
            PolyExpr::ConvexHull(p) => sub(p)?.convex_hull()?,
            PolyExpr::Polar(p) => {
                let base = self.static_poly_in(p, env, depth + 1, enforce).map_err(|err| {
                    if let TypeErrorKind::UnknownIdentifier(name) = &err.kind
                        && (self.names.contains(name) || env.contains_key(name))
                    {
                        return invalid(format!("polar requires a non-parametric (Stage-0) polytope, but depends on parameter `{name}`"));
                    }
                    err
                })?;
                self.lift(&base.polar()?, None)?
            }
            PolyExpr::Complement(p) => sub(p)?.complement()?,
            PolyExpr::Intersect(a, b) => sub(a)?.intersect(&sub(b)?)?,
            PolyExpr::Union(a, b) => sub(a)?.union(&sub(b)?)?,
            PolyExpr::Subtract(a, b) => sub(a)?.subtract(&sub(b)?)?,
            PolyExpr::Translate { poly, shift } => sub(poly)?.translate(shift)?,
            PolyExpr::Scale { poly, factor } => sub(poly)?.scale(factor)?,
            PolyExpr::MinkowskiSum(a, b) => sub(a)?.minkowski_sum(&sub(b)?)?,
            PolyExpr::MinkowskiDiff(a, b) => sub(a)?.minkowski_diff(&sub(b)?)?,
            PolyExpr::DilateParam { poly, param } => {
                let factor = env.get(param).ok_or_else(|| unknown(param))?;
                if enforce {
                    self.require(
                        &format!("dilation `{param} * ...`"),
                        Span::default(),
                        &[ParamConstraint::ge(param, 1)],
                        env,
                    )?;
                }
                self.lift(
                    &self.static_poly_in(poly, env, depth + 1, enforce)?,
                    Some(factor),
                )?
            }
        })
    }
    fn static_poly_in(
        &self,
        poly: &PolyExpr,
        env: &Env,
        depth: usize,
        enforce: bool,
    ) -> Result<NncPoly> {
        let (resolver, constants) = self.static_scope(env)?;
        resolver.poly_in(poly, &constants, depth, enforce)
    }

    fn static_scope(&self, env: &Env) -> Result<(Self, Env)> {
        let empty = build_param_context(self.ctx, &[], &[])?;
        let resolver = Resolver::new(self.ctx, self.program, &[], &empty, self.primitives);
        let constants = env
            .iter()
            .filter(|(_, (v, _))| v.is_zero())
            .map(|(n, (_, c))| (n.clone(), (RatVec::zeros(0), c.clone())))
            .collect();
        Ok((resolver, constants))
    }

    pub fn similarity(&self, op: &str, poly: &PolyExpr) -> Result<(NncPoly, Vec<Expr>)> {
        // Validate the entire expression, including contracts and positivity,
        // before discarding translations or replacing any dilation.
        let resolved = self.poly(poly)?;
        let mut factors = Vec::new();
        let base = if self.names.is_empty() {
            resolved
        } else {
            self.peel(op, poly, &self.env(), &mut factors)?
        };
        Ok((base, factors))
    }

    fn peel(
        &self,
        op: &str,
        poly: &PolyExpr,
        env: &Env,
        factors: &mut Vec<Expr>,
    ) -> Result<NncPoly> {
        use PolyExpr as P;
        match self.static_poly_in(poly, env, 0, true) {
            Err(err) if matches!(&err.kind, TypeErrorKind::UnknownIdentifier(n) if env.contains_key(n)) =>
                {}
            result => return result,
        }
        let mut sub = |p| self.peel(op, p, env, factors);
        Ok(match poly {
            P::Ref { id, param_args } => {
                let def = &self.program.polys[id.0];
                let args = self.args(&def.params, param_args, env)?;
                self.peel(op, &def.expr, &args, factors)?
            }
            P::Translate { poly, .. } => sub(poly)?,
            P::Scale { poly, factor } => {
                let base = sub(poly)?;
                if factor.is_zero() {
                    factors.clear();
                    base.scale(factor)?
                } else {
                    factors.push(Expr::float(factor.abs().to_f64()));
                    base
                }
            }
            P::DilateParam { poly, param } => {
                let base = sub(poly)?;
                let (coeffs, constant) = &env[param];
                factors.push(self.affine_factor(coeffs, constant)?);
                base
            }
            P::Boundary(p) => sub(p)?.boundary()?,
            P::ConvexHull(p) => sub(p)?.convex_hull()?,
            P::Closure(p) => sub(p)?.closure()?,
            P::Interior(p) => sub(p)?.interior()?,
            P::RelInt(p) => sub(p)?.rel_int()?,
            _ => {
                return Err(invalid(format!(
                    "{op} only supports Stage-0 polytopes or positive Stage-1 dilations/translations (t * P + v)"
                )));
            }
        })
    }

    fn affine_factor(&self, coeffs: &RatVec, constant: &Rat) -> Result<Expr> {
        let literal = |v: &Rat| {
            i64::try_from(v.num())
                .map(Expr::int)
                .map_err(|_| invalid("dilation coefficient exceeds Int range"))
        };
        let mut sum = None;
        for (name, k) in self.names.iter().zip(coeffs.as_slice()) {
            if k.is_zero() {
                continue;
            }
            let mut term = Expr::param(name);
            if !k.is_one() {
                term = Expr::binary(BinaryOp::Mul, literal(k)?, term);
            }
            sum = Some(match sum {
                Some(lhs) => Expr::binary(BinaryOp::Add, lhs, term),
                None => term,
            });
        }
        let value = match sum {
            Some(lhs) if constant.is_zero() => lhs,
            Some(lhs) => Expr::binary(BinaryOp::Add, lhs, literal(constant)?),
            None => literal(constant)?,
        };
        Ok(Expr::unary(UnaryOp::IntToFloat, value))
    }

    pub fn dom(&self, e: &DomExpr) -> Result<Dom> {
        let d = self.dom_in(e, &self.env(), 0, self.enforce_unconstrained_dilation)?;
        Ok(d.intersect_params(&self.context)?)
    }

    // Morphism constructors check totality and range immediately, so both
    // endpoints must already be restricted to the active parameter context.
    fn scoped_dom(&self, d: &DomExpr, env: &Env, depth: usize, enforce: bool) -> Result<Dom> {
        Ok(self
            .dom_in(d, env, depth + 1, enforce)?
            .intersect_params(&self.context)?)
    }

    pub fn morphism(&self, e: &AffExpr) -> Result<Morphism> {
        self.aff_in(e, &self.env(), 0, self.enforce_unconstrained_dilation)
    }

    // A reference cycle is invalid even if each step changes its arguments.
    // Release the borrow before descending into other domains or morphisms.
    fn resolving<T>(&self, id: Definition, resolve: impl FnOnce() -> Result<T>) -> Result<T> {
        if !self.active.borrow_mut().insert(id) {
            return Err(invalid("recursive domain or morphism definition"));
        }
        let result = resolve();
        self.active.borrow_mut().remove(&id);
        result
    }

    fn aff_def(&self, id: AffId) -> Result<&toric_ir::AffDef> {
        self.program
            .affs
            .get(id.0)
            .ok_or_else(|| unknown(format!("aff {}", id.0)))
    }

    fn aff_ref(
        &self,
        id: AffId,
        param_args: &[ParamAff],
        env: &Env,
        depth: usize,
        enforce: bool,
    ) -> Result<Morphism> {
        let def = self.aff_def(id)?;
        let args = self.args(&def.params, param_args, env)?;
        let key = (
            id,
            def.params.iter().map(|p| args[&p.name].clone()).collect(),
            enforce,
        );
        if let Some(value) = self
            .primitives
            .borrow()
            .scoped
            .get(&self.scope_key)
            .and_then(|s| s.affs.get(&key))
            .cloned()
        {
            return Ok(value);
        }
        self.require(&def.name, def.span, &def.param_constraints, &args)?;
        let source = self.scoped_dom(&def.source, &args, depth, true)?;
        let target = self.scoped_dom(&def.target, &args, depth, true)?;
        let m = self.aff_in(&def.expr, &args, depth + 1, true)?;
        if m.source().lattice() != source.lattice() || !m.source().is_equal(&source)? {
            return Err(invalid(format!(
                "morphism `{}` source domain differs from its declaration",
                def.name
            )));
        }
        let resolved = m.with_target(target)?;
        self.primitives
            .borrow_mut()
            .scoped
            .entry(self.scope_key.clone())
            .or_default()
            .affs
            .insert(key, resolved.clone());
        Ok(resolved)
    }

    // Composition chains can be long. Keep their intermediate graphs on the
    // heap so even debug builds can reach the recursion limit safely.
    fn aff_in(&self, e: &AffExpr, env: &Env, depth: usize, enforce: bool) -> Result<Morphism> {
        use AffExpr as A;
        enum Step<'a> {
            Eval(&'a AffExpr, usize),
            Then,
            Inverse,
            Restrict(&'a DomExpr, usize),
            OntoImage,
            WithTarget(&'a DomExpr, usize),
        }
        let mut steps = vec![Step::Eval(e, depth)];
        let mut values: Vec<Morphism> = Vec::new();
        while let Some(step) = steps.pop() {
            let mut pop = || values.pop().expect("evaluated morphism operand");
            let value = match step {
                Step::Eval(e, depth) => {
                    if depth > 256 {
                        return Err(invalid("recursive domain or morphism definition"));
                    }
                    let next = depth + 1;
                    match e {
                        A::Then(first, second) => {
                            steps.extend([
                                Step::Then,
                                Step::Eval(second, next),
                                Step::Eval(first, next),
                            ]);
                        }
                        A::Inverse(inner) => steps.extend([Step::Inverse, Step::Eval(inner, next)]),
                        A::Restrict { aff, subdomain } => {
                            steps.extend([Step::Restrict(subdomain, depth), Step::Eval(aff, next)]);
                        }
                        A::OntoImage(inner) => {
                            steps.extend([Step::OntoImage, Step::Eval(inner, next)]);
                        }
                        A::WithTarget { aff, target } => {
                            steps.extend([Step::WithTarget(target, depth), Step::Eval(aff, next)]);
                        }
                        _ => values.push(self.aff_base(e, env, depth, enforce)?),
                    }
                    continue;
                }
                Step::Then => {
                    let second = pop();
                    pop().then(&second)?
                }
                Step::Inverse => pop().inverse()?,
                Step::Restrict(d, depth) => {
                    pop().restrict(&self.scoped_dom(d, env, depth, enforce)?)?
                }
                Step::OntoImage => pop().onto_image()?,
                Step::WithTarget(d, depth) => {
                    pop().with_target(self.scoped_dom(d, env, depth, enforce)?)?
                }
            };
            values.push(value);
        }
        Ok(values.pop().expect("resolved morphism"))
    }

    fn aff_base(&self, e: &AffExpr, env: &Env, depth: usize, enforce: bool) -> Result<Morphism> {
        use AffExpr as A;
        let dom = |d| self.scoped_dom(d, env, depth, enforce);
        let sub = |a| self.aff_in(a, env, depth + 1, enforce);
        Ok(match e {
            A::Ref { id, param_args } => {
                return self.resolving(Definition::Aff(*id), || {
                    self.aff_ref(*id, param_args, env, depth, enforce)
                });
            }
            A::Identity(d) => Morphism::identity(&dom(d)?)?,
            A::QuasiAffine {
                source,
                target,
                outputs,
                mode,
                ..
            } => {
                let src = dom(source)?;
                let dst = dom(target)?;
                let outputs = outputs
                    .iter()
                    .map(|o| self.presburger_expr(o, env))
                    .collect::<Result<Vec<_>>>()?;
                Morphism::from_quasi_affine(src, dst, &outputs, *mode)?
            }
            A::Piecewise {
                source,
                target,
                arms,
            } => {
                let src = dom(source)?;
                let dst = dom(target)?;
                let arms = arms
                    .iter()
                    .map(|(d, a)| Ok((dom(d)?, sub(a)?)))
                    .collect::<Result<Vec<_>>>()?;
                Morphism::piecewise(src, dst, &arms)?
            }
            _ => unreachable!("composition handled by aff_in"),
        })
    }

    pub fn morphism_source(&self, expr: &AffExpr) -> Result<DomExpr> {
        self.endpoint(expr, false)
    }

    pub fn morphism_target(&self, expr: &AffExpr) -> Result<DomExpr> {
        self.endpoint(expr, true)
    }

    /// Instantiate only the selected endpoint. A symbolic dilation by an
    /// expression like 2*n+1 cannot be represented by renaming its parameter.
    fn endpoint(&self, expr: &AffExpr, target: bool) -> Result<DomExpr> {
        use AffExpr as A;
        match expr {
            A::Ref { id, param_args } if !simple_arguments(param_args) => {
                let def = self.aff_def(*id)?;
                let dom = if target { &def.target } else { &def.source };
                let env = self.args(&def.params, param_args, &self.env())?;
                self.dom_ir(dom, &env, 0)
            }
            A::Then(a, b) => self.endpoint(if target { b } else { a }, target),
            A::Inverse(inner) => self.endpoint(inner, !target),
            A::Restrict { aff, .. } if target => self.endpoint(aff, true),
            A::Restrict { subdomain, .. } => Ok((**subdomain).clone()),
            A::WithTarget { aff, .. } if !target => self.endpoint(aff, false),
            A::WithTarget { target, .. } => Ok((**target).clone()),
            A::OntoImage(inner) => {
                let source = self.endpoint(inner, false)?;
                if target {
                    Ok(DomExpr::Image {
                        aff: inner.clone(),
                        dom: Box::new(source),
                    })
                } else {
                    Ok(source)
                }
            }
            _ => {
                let (src, dst) = self.program.aff_endpoints(expr);
                Ok(if target { dst } else { src })
            }
        }
    }

    fn dom_in(&self, e: &DomExpr, env: &Env, depth: usize, enforce: bool) -> Result<Dom> {
        if depth > 256 {
            return Err(invalid("recursive domain or morphism definition"));
        }
        let sub = |e| self.dom_in(e, env, depth + 1, enforce);
        Ok(match e {
            DomExpr::Presburger { lattice, pred, .. } => Dom::from_presburger(
                self.ctx,
                self.lattice(*lattice)?.clone(),
                self.names.clone(),
                &self.presburger(pred, env)?,
            )?,
            DomExpr::Sublattice { dom, sublattice } => {
                sub(dom)?.restrict_to_sublattice(self.lattice(*sublattice)?)?
            }
            DomExpr::ShiftCoset { var, .. } => return Err(unbound_shift(var)),
            DomExpr::Ref { id, param_args } => {
                let d = self
                    .program
                    .doms
                    .get(id.0)
                    .ok_or_else(|| unknown(format!("domain {}", id.0)))?;
                let args = self.args(&d.params, param_args, env)?;
                // References always enter strict mode, even inside a template.
                let key = (
                    *id,
                    d.params.iter().map(|p| args[&p.name].clone()).collect(),
                    enforce,
                );
                if let Some(value) = self
                    .primitives
                    .borrow()
                    .scoped
                    .get(&self.scope_key)
                    .and_then(|s| s.doms.get(&key))
                    .cloned()
                {
                    return Ok(value);
                }
                self.require(&d.name, d.span, &d.param_constraints, &args)?;
                let resolved = self.resolving(Definition::Dom(*id), || {
                    self.dom_in(&d.expr, &args, depth + 1, true)
                })?;
                if resolved.lattice() != self.lattice(d.lattice)? {
                    return Err(invalid("domain definition lattice mismatch"));
                }
                self.primitives
                    .borrow_mut()
                    .scoped
                    .entry(self.scope_key.clone())
                    .or_default()
                    .doms
                    .insert(key, resolved.clone());
                resolved
            }
            DomExpr::PolyAtLattice { poly, lattice } => self
                .poly_in(poly, env, depth + 1, enforce)?
                .at(self.lattice(*lattice)?)?,
            DomExpr::Empty(l) | DomExpr::Universe(l) => {
                let lat = self.lattice(*l)?;
                let coords = (0..lat.dim())
                    .map(|i| format!("x{i}"))
                    .collect::<Vec<_>>()
                    .join(",");
                let guard = if matches!(e, DomExpr::Empty(_)) {
                    ": 1 = 0"
                } else {
                    ""
                };
                Dom::from_lattice_coords(
                    lat.clone(),
                    self.names.clone(),
                    self.ctx
                        .read_set(&format!("{}{{ [{coords}] {guard} }}", prefix(&self.names)))?,
                )?
            }
            DomExpr::Intersect(a, b) => sub(a)?.intersect(&sub(b)?)?,
            DomExpr::Union(a, b) => sub(a)?.union(&sub(b)?)?,
            DomExpr::Subtract(a, b) => sub(a)?.subtract(&sub(b)?)?,
            DomExpr::Translate { dom, shift } => sub(dom)?.translate(shift)?,
            DomExpr::Image { aff, dom } => self
                .aff_in(aff, env, depth + 1, enforce)?
                .image_of(&self.scoped_dom(dom, env, depth, enforce)?)?,
            DomExpr::Preimage { aff, dom } => self
                .aff_in(aff, env, depth + 1, enforce)?
                .preimage(&self.scoped_dom(dom, env, depth, enforce)?)?,
            DomExpr::Fiber { aff, point } => {
                let m = self.aff_in(aff, env, depth + 1, enforce)?;
                self.fiber(&m, point, env)?
            }
        })
    }

    fn fiber_coordinate(&self, p: &ParamAff, env: &Env) -> Result<(RatVec, Rat)> {
        let (coeffs, constant) = self.aff(p, env)?;
        if !coeffs.is_integer() || !constant.is_integer() {
            return Err(invalid("fiber point must have integral affine coordinates"));
        }
        Ok((coeffs, constant))
    }

    fn fiber(&self, m: &Morphism, point: &[ParamAff], env: &Env) -> Result<Dom> {
        let target = m.target();
        if point.len() != target.dim() {
            return Err(invalid(
                "fiber point dimension does not match morphism target",
            ));
        }
        // The map [] -> point is defined even at parameters outside the target.
        let local = LocalSpace::from(self.context.space().clone());
        let mut outputs = Vec::with_capacity(point.len());
        for p in point {
            let (coeffs, constant) = self.fiber_coordinate(p, env)?;
            let mut value = Aff::val_on_domain(local.clone(), constant.to_isl_val(self.ctx)?);
            for (i, k) in coeffs.as_slice().iter().enumerate() {
                if !k.is_zero() {
                    let param = Aff::var_on_domain(local.clone(), SetDim::Param, i);
                    value = value.add(param.scale_val(k.to_isl_val(self.ctx)?));
                }
            }
            outputs.push(value);
        }
        let space = MapSpace::from_domain_and_range(
            self.context.set_space(),
            target.raw_coords().set_space(),
        );
        let point = MultiAff::new(space, outputs);
        let target_pt = Map::from_multi_aff(point.clone())?.range()?;
        // Check the declared target, since an in-bounds point can have no preimage.
        let hit = target_pt
            .clone()
            .intersect(target.raw_coords())?
            .project_out(SetDim::Set, 0, target.dim())?;
        let bad = self.context.clone().subtract(&hit)?;
        if let Some(sample) = bad.sample_point()? {
            return Err(TypeErrorKind::IndexOutOfBounds {
                witness_coords: point.iter().map(|p| p.eval(&sample).to_i64()).collect(),
                message: format!(
                    "fiber point outside morphism target domain{}",
                    sample_parameters(&sample, &self.names)
                ),
            }
            .into());
        }
        let coords = m.graph().clone().intersect_range(target_pt)?.domain()?;
        Ok(Dom::from_lattice_coords(
            m.source().lattice().clone(),
            self.names.clone(),
            coords,
        )?)
    }
}

impl Resolver<'_> {
    /// Instantiate a callee signature in the caller's parameter space.
    pub fn instantiate_type(
        &self,
        ty: &toric_ir::Ty,
        params: &[toric_ir::ParamDecl],
        args: &[ParamAff],
    ) -> Result<toric_ir::Ty> {
        let env = self.args(params, args, &self.env())?;
        let resolved = self.type_in(ty, &env)?;
        if simple_arguments(args) {
            Ok(ty.substitute_params(params, args))
        } else {
            Ok(resolved)
        }
    }

    pub fn instantiate_layout(
        &self,
        layout: &LayoutHint,
        params: &[ParamDecl],
        args: &[ParamAff],
    ) -> Result<LayoutHint> {
        if simple_arguments(args) {
            return Ok(layout.substitute_params(params, args));
        }
        self.layout_in(layout, &self.args(params, args, &self.env())?)
    }

    pub fn instantiate_predicate(
        &self,
        predicate: &toric_ir::GeoPredicate,
        params: &[toric_ir::ParamDecl],
        args: &[ParamAff],
    ) -> Result<toric_ir::GeoPredicate> {
        use toric_ir::GeoPredicate as P;
        let env = self.args(params, args, &self.env())?;
        Ok(match predicate {
            P::Packs {
                poly,
                lattice,
                span,
            } => P::Packs {
                poly: self.toric_ir(poly, &env)?,
                lattice: *lattice,
                span: *span,
            },
            P::Tiles {
                poly,
                lattice,
                level,
                span,
            } => P::Tiles {
                poly: self.toric_ir(poly, &env)?,
                lattice: *lattice,
                level: *level,
                span: *span,
            },
            P::DomSubset { sub, sup, span } => P::DomSubset {
                sub: self.dom_ir(sub, &env, 0)?,
                sup: self.dom_ir(sup, &env, 0)?,
                span: *span,
            },
            P::DomDisjoint { lhs, rhs, span } => P::DomDisjoint {
                lhs: self.dom_ir(lhs, &env, 0)?,
                rhs: self.dom_ir(rhs, &env, 0)?,
                span: *span,
            },
            P::DomPartition {
                target,
                pieces,
                span,
            } => P::DomPartition {
                target: self.dom_ir(target, &env, 0)?,
                pieces: pieces
                    .iter()
                    .map(|piece| self.dom_ir(piece, &env, 0))
                    .collect::<Result<_>>()?,
                span: *span,
            },
            P::AffInjective { aff, span } => P::AffInjective {
                aff: self.aff_ir(aff, &env, 0)?,
                span: *span,
            },
            P::AffSurjective { aff, span } => P::AffSurjective {
                aff: self.aff_ir(aff, &env, 0)?,
                span: *span,
            },
            P::AffBijective { aff, span } => P::AffBijective {
                aff: self.aff_ir(aff, &env, 0)?,
                span: *span,
            },
        })
    }

    pub fn prove_call_context(&self, func: &toric_ir::FuncDef, args: &[ParamAff]) -> Result<()> {
        let env = self.args(&func.params, args, &self.env())?;
        self.require(&func.name, func.span, &func.param_constraints, &env)
    }

    fn format_active_context(&self) -> String {
        if self.names.is_empty() {
            return "{}".into();
        }
        let names = self.names.join(", ");
        if self.context.is_empty().unwrap_or(false) {
            return format!("{{ {names} : unsatisfiable }}");
        }
        let mut pieces = Vec::new();
        for basic in self.context.basic_sets() {
            let mut clauses = Vec::new();
            for constraint in basic.constraints() {
                let row = constraint.coefficients();
                // Preserve the full isl representation for local divisions or large integers.
                if row.len() != self.names.len() + 1 {
                    return self.context.to_string();
                }
                let Some(values) = (0..row.len())
                    .map(|i| row.element(i).to_i64())
                    .collect::<Option<Vec<_>>>()
                else {
                    return self.context.to_string();
                };
                let lhs = ParamAff::new(
                    self.names
                        .iter()
                        .cloned()
                        .zip(values[1..].iter().copied())
                        .collect(),
                    values[0],
                );
                let rel = if constraint.is_equality() {
                    ConstraintRel::Eq
                } else {
                    ConstraintRel::Ge
                };
                clauses.push(self.program.format_param_constraint(&ParamConstraint {
                    lhs,
                    rel,
                    span: Span::default(),
                }));
            }
            if clauses.is_empty() {
                return format!("{{ {names} : Int }}");
            }
            pieces.push(clauses.join(" and "));
        }
        format!("{{ {names} : Int | {} }}", pieces.join(" or "))
    }

    fn require(
        &self,
        name: &str,
        decl_span: Span,
        constraints: &[ParamConstraint],
        env: &Env,
    ) -> Result<()> {
        for c in constraints {
            let required = self
                .required(std::slice::from_ref(c), env)?
                .expect("one constraint");
            if self.context.is_subset(&required)? {
                continue;
            }
            let (coeffs, constant) = self.aff(&c.lhs, env)?;
            let values = coeffs
                .as_slice()
                .iter()
                .chain([&constant])
                .map(|v| i64::try_from(v.num()).ok())
                .collect::<Option<Vec<_>>>();
            let requirement = if let Some(values) = values {
                let lhs = ParamAff::new(
                    self.names
                        .iter()
                        .cloned()
                        .zip(values.iter().copied())
                        .collect(),
                    values[self.names.len()],
                );
                self.program
                    .format_param_constraint(&ParamConstraint { lhs, ..*c })
            } else {
                required.to_string()
            };
            let difference = self.context.clone().subtract(&required)?;
            let counterexample = difference
                .sample_point()?
                .map(|point| {
                    self.names
                        .iter()
                        .enumerate()
                        .map(|(i, n)| (n.clone(), point.coordinate(SetDim::Param, i).to_string()))
                        .collect()
                })
                .unwrap_or_default();
            let label_span = if c.span == Span::default() {
                decl_span
            } else {
                c.span
            };
            let mut error = crate::TypeError::from(TypeErrorKind::PreconditionFailed {
                target: name.to_owned(),
                requirement: requirement.clone(),
                active_context: self.format_active_context(),
                counterexample,
            })
            .with_secondary(
                label_span,
                format!("required by precondition on `{name}` here"),
            );
            if !self.names.is_empty() {
                error = error.with_help(format!(
                    "refine parameter context with `if {requirement} {{ ... }}`"
                ));
            }
            return Err(error);
        }
        Ok(())
    }

    fn required(&self, constraints: &[ParamConstraint], env: &Env) -> Result<Option<isl::Set>> {
        if constraints.is_empty() {
            return Ok(None);
        }
        param_context_with(self.ctx, &self.names, constraints, |lhs| {
            let (coefficients, constant) = self.aff(lhs, env)?;
            let mut expr = constant.to_string();
            for (name, coefficient) in self.names.iter().zip(coefficients.as_slice()) {
                write!(expr, " + {coefficient} * {name}").unwrap();
            }
            Ok(expr)
        })
        .map(Some)
    }

    fn infer_aff_constraints<'b>(
        &self,
        aff: &'b AffExpr,
        doms: &mut Vec<&'b DomExpr>,
        mut assume: impl FnMut(&[ParamDecl], &[ParamAff], &[ParamConstraint]) -> Result<()>,
    ) -> Result<()> {
        use AffExpr as A;
        let mut affs = vec![aff];
        while let Some(aff) = affs.pop() {
            match aff {
                A::Ref { id, param_args } => {
                    let def = self.aff_def(*id)?;
                    assume(&def.params, param_args, &def.param_constraints)?;
                }
                A::Identity(d) => doms.push(d),
                A::QuasiAffine { source, target, .. } => {
                    doms.extend([source.as_ref(), target.as_ref()]);
                }
                A::Piecewise {
                    source,
                    target,
                    arms,
                } => {
                    doms.extend([source.as_ref(), target.as_ref()]);
                    for (d, a) in arms {
                        doms.push(d);
                        affs.push(a);
                    }
                }
                A::Then(a, b) => affs.extend([a.as_ref(), b.as_ref()]),
                A::Inverse(a) | A::OntoImage(a) => affs.push(a),
                A::Restrict {
                    aff,
                    subdomain: dom,
                }
                | A::WithTarget { aff, target: dom } => {
                    affs.push(aff);
                    doms.push(dom);
                }
            }
        }
        Ok(())
    }

    // Gather only the contracts visible at the assertion site. Each referenced
    // definition must independently justify references within its own body.
    pub fn inferred_context(&self, predicate: &GeoPredicate) -> Result<isl::Set> {
        use DomExpr as D;
        use GeoPredicate as G;
        use PolyExpr as P;
        let mut polys = Vec::new();
        let mut doms = Vec::new();
        let env = self.env();
        let mut context = self.context.clone();
        let mut assume = |params: &[ParamDecl],
                          args: &[ParamAff],
                          constraints: &[ParamConstraint]|
         -> Result<()> {
            let args = self.args(params, args, &env)?;
            if let Some(required) = self.required(constraints, &args)? {
                context = context.clone().intersect(required)?;
            }
            Ok(())
        };
        match predicate {
            G::Packs { poly, .. } | G::Tiles { poly, .. } => polys.push(poly),
            G::DomSubset { sub, sup, .. } => doms.extend([sub, sup]),
            G::DomDisjoint { lhs, rhs, .. } => doms.extend([lhs, rhs]),
            G::DomPartition { target, pieces, .. } => {
                doms.push(target);
                doms.extend(pieces);
            }
            G::AffInjective { aff, .. }
            | G::AffSurjective { aff, .. }
            | G::AffBijective { aff, .. } => {
                self.infer_aff_constraints(aff, &mut doms, &mut assume)?;
            }
        }
        while let Some(dom) = doms.pop() {
            match dom {
                D::Ref { id, param_args } => {
                    let d = self
                        .program
                        .doms
                        .get(id.0)
                        .ok_or_else(|| unknown(format!("domain {}", id.0)))?;
                    assume(&d.params, param_args, &d.param_constraints)?;
                }
                D::PolyAtLattice { poly, .. } => polys.push(poly),
                D::Intersect(a, b) | D::Union(a, b) | D::Subtract(a, b) => {
                    doms.extend([a.as_ref(), b.as_ref()]);
                }
                D::ShiftCoset { var, .. } => return Err(unbound_shift(var)),
                D::Sublattice { dom, .. } | D::Translate { dom, .. } => doms.push(dom),
                D::Image { aff, dom } | D::Preimage { aff, dom } => {
                    doms.push(dom);
                    self.infer_aff_constraints(aff, &mut doms, &mut assume)?;
                }
                D::Fiber { aff, .. } => {
                    self.infer_aff_constraints(aff, &mut doms, &mut assume)?;
                }
                D::Presburger { .. } | D::Universe(_) | D::Empty(_) => {}
            }
        }
        while let Some(poly) = polys.pop() {
            match poly {
                P::Ref { id, param_args } => {
                    let d = self
                        .program
                        .polys
                        .get(id.0)
                        .ok_or_else(|| unknown(format!("poly {}", id.0)))?;
                    assume(&d.params, param_args, &d.param_constraints)?;
                }
                P::ShiftCoset { var, .. } => return Err(unbound_shift(var)),
                P::Interior(a)
                | P::RelInt(a)
                | P::Closure(a)
                | P::Boundary(a)
                | P::ConvexHull(a)
                | P::Polar(a)
                | P::Complement(a)
                | P::Translate { poly: a, .. }
                | P::Scale { poly: a, .. }
                | P::DilateParam { poly: a, .. } => polys.push(a),
                P::Intersect(a, b)
                | P::Union(a, b)
                | P::Subtract(a, b)
                | P::MinkowskiSum(a, b)
                | P::MinkowskiDiff(a, b) => polys.extend([a.as_ref(), b.as_ref()]),
                _ => {}
            }
        }
        Ok(context)
    }

    fn layout_in(&self, layout: &LayoutHint, env: &Env) -> Result<LayoutHint> {
        if let LayoutHint::CustomAff(aff) = layout {
            Ok(LayoutHint::CustomAff(Box::new(self.aff_ir(aff, env, 0)?)))
        } else {
            Ok(layout.clone())
        }
    }

    fn type_in(&self, ty: &toric_ir::Ty, env: &Env) -> Result<toric_ir::Ty> {
        use toric_ir::Ty;
        Ok(match ty {
            Ty::CosetTable { coset, elem } => Ty::CosetTable {
                coset: *coset,
                elem: Box::new(self.type_in(elem, env)?),
            },
            Ty::Index(dom) => Ty::Index(self.dom_ir(dom, env, 0)?),
            Ty::Table { dom, elem, layout } => Ty::Table {
                dom: self.dom_ir(dom, env, 0)?,
                elem: Box::new(self.type_in(elem, env)?),
                layout: self.layout_in(layout, env)?,
            },
            Ty::Bandlimited {
                poly,
                lattice,
                window,
            } => Ty::Bandlimited {
                poly: self.toric_ir(poly, env)?,
                lattice: *lattice,
                window: self.toric_ir(window, env)?,
            },
            Ty::Tuple(items) => Ty::Tuple(
                items
                    .iter()
                    .map(|item| self.type_in(item, env))
                    .collect::<Result<_>>()?,
            ),
            _ => ty.clone(),
        })
    }

    // Re-express the resolved NNC constraints in the caller's named parameter
    // space. The positive epsilon witness is equivalent to strict facets.
    fn toric_ir(&self, expr: &PolyExpr, env: &Env) -> Result<PolyExpr> {
        let poly = self.poly_in(expr, env, 0, true)?;
        let space = SpaceId(
            self.program
                .spaces
                .iter()
                .position(|space| &space.space == poly.space())
                .ok_or_else(|| invalid("unknown polytope ambient space"))?,
        );
        let mut result = PolyExpr::Empty(space);
        for halfspaces in projected_halfspaces(&poly) {
            result = PolyExpr::Union(
                Box::new(result),
                Box::new(PolyExpr::HalfSpaces {
                    space,
                    param_names: self.names.clone(),
                    halfspaces,
                }),
            );
        }
        Ok(result)
    }

    fn aff_ir(&self, expr: &AffExpr, env: &Env, depth: usize) -> Result<AffExpr> {
        use AffExpr as A;
        if depth > 256 {
            return Err(invalid("recursive domain or morphism definition"));
        }
        let sub = |a| self.aff_ir(a, env, depth + 1).map(Box::new);
        let dom = |d| self.dom_ir(d, env, depth + 1).map(Box::new);
        Ok(match expr {
            A::Ref { id, param_args } => {
                let def = self.aff_def(*id)?;
                let args = self.args(&def.params, param_args, env)?;
                self.require(&def.name, def.span, &def.param_constraints, &args)?;
                // Inlining keeps arbitrary-precision substitutions exact. Preserve
                // the declared codomain even if the body has a narrower target.
                self.resolving(Definition::Aff(*id), || {
                    Ok(A::WithTarget {
                        aff: Box::new(self.aff_ir(&def.expr, &args, depth + 1)?),
                        target: Box::new(self.dom_ir(&def.target, &args, depth + 1)?),
                    })
                })?
            }
            A::Identity(d) => A::Identity(dom(d)?),
            A::QuasiAffine {
                source,
                target,
                outputs,
                mode,
                ..
            } => A::QuasiAffine {
                source: dom(source)?,
                target: dom(target)?,
                param_names: self.names.clone(),
                outputs: outputs
                    .iter()
                    .map(|o| self.presburger_expr(o, env))
                    .collect::<Result<_>>()?,
                mode: *mode,
            },
            A::Piecewise {
                source,
                target,
                arms,
            } => A::Piecewise {
                source: dom(source)?,
                target: dom(target)?,
                arms: arms
                    .iter()
                    .map(|(d, a)| {
                        Ok((
                            self.dom_ir(d, env, depth + 1)?,
                            self.aff_ir(a, env, depth + 1)?,
                        ))
                    })
                    .collect::<Result<_>>()?,
            },
            A::Then(first, second) => A::Then(sub(first)?, sub(second)?),
            A::Inverse(inner) => A::Inverse(sub(inner)?),
            A::Restrict { aff, subdomain } => A::Restrict {
                aff: sub(aff)?,
                subdomain: dom(subdomain)?,
            },
            A::OntoImage(inner) => A::OntoImage(sub(inner)?),
            A::WithTarget { aff, target } => A::WithTarget {
                aff: sub(aff)?,
                target: dom(target)?,
            },
        })
    }

    fn dom_ir(&self, expr: &DomExpr, env: &Env, depth: usize) -> Result<DomExpr> {
        if depth > 256 {
            return Err(invalid("recursive domain or morphism definition"));
        }
        let sub = |expr| self.dom_ir(expr, env, depth + 1);
        Ok(match expr {
            DomExpr::Presburger { lattice, pred, .. } => DomExpr::Presburger {
                lattice: *lattice,
                param_names: self.names.clone(),
                pred: self.presburger(pred, env)?,
            },
            DomExpr::Sublattice { dom, sublattice } => DomExpr::Sublattice {
                dom: Box::new(sub(dom)?),
                sublattice: *sublattice,
            },
            DomExpr::ShiftCoset { var, .. } => return Err(unbound_shift(var)),
            DomExpr::Ref { id, param_args } => {
                let definition = self
                    .program
                    .doms
                    .get(id.0)
                    .ok_or_else(|| unknown(format!("domain {}", id.0)))?;
                let env = self.args(&definition.params, param_args, env)?;
                self.require(
                    &definition.name,
                    definition.span,
                    &definition.param_constraints,
                    &env,
                )?;
                self.resolving(Definition::Dom(*id), || {
                    self.dom_ir(&definition.expr, &env, depth + 1)
                })?
            }
            DomExpr::PolyAtLattice { poly, lattice } => DomExpr::PolyAtLattice {
                poly: self.toric_ir(poly, env)?,
                lattice: *lattice,
            },
            DomExpr::Intersect(lhs, rhs) => {
                DomExpr::Intersect(Box::new(sub(lhs)?), Box::new(sub(rhs)?))
            }
            DomExpr::Union(lhs, rhs) => DomExpr::Union(Box::new(sub(lhs)?), Box::new(sub(rhs)?)),
            DomExpr::Subtract(lhs, rhs) => {
                DomExpr::Subtract(Box::new(sub(lhs)?), Box::new(sub(rhs)?))
            }
            DomExpr::Translate { dom, shift } => DomExpr::Translate {
                dom: Box::new(sub(dom)?),
                shift: shift.clone(),
            },
            DomExpr::Image { aff, dom } => DomExpr::Image {
                aff: Box::new(self.aff_ir(aff, env, depth + 1)?),
                dom: Box::new(sub(dom)?),
            },
            DomExpr::Preimage { aff, dom } => DomExpr::Preimage {
                aff: Box::new(self.aff_ir(aff, env, depth + 1)?),
                dom: Box::new(sub(dom)?),
            },
            DomExpr::Fiber { aff, point } => DomExpr::Fiber {
                aff: Box::new(self.aff_ir(aff, env, depth + 1)?),
                point: point
                    .iter()
                    .map(|p| self.fiber_coordinate_ir(p, env))
                    .collect::<Result<_>>()?,
            },
            DomExpr::Empty(_) | DomExpr::Universe(_) => expr.clone(),
        })
    }

    fn fiber_coordinate_ir(&self, p: &ParamAff, env: &Env) -> Result<ParamAff> {
        let (coeffs, constant) = self.fiber_coordinate(p, env)?;
        let integer = |r: &Rat| {
            i64::try_from(r.num()).map_err(|_| invalid("fiber point coefficient exceeds Int range"))
        };
        let terms = self
            .names
            .iter()
            .zip(coeffs.as_slice())
            .filter(|(_, k)| !k.is_zero())
            .map(|(name, k)| Ok((name.clone(), integer(k)?)))
            .collect::<Result<_>>()?;
        Ok(ParamAff::new(terms, integer(&constant)?))
    }
}

pub(crate) fn facet_expr(poly: &NncPoly, space: SpaceId) -> Result<PolyExpr> {
    let closed = poly.closure_rational_set()?;
    Ok(closed
        .basic_sets()
        .map(|basic| {
            let halfspaces = basic
                .constraints()
                .into_iter()
                .map(|constraint| {
                    let row = constraint.coefficients();
                    let coeff = |i| Rat::from_isl_val(&row.element(i)).expect("finite coefficient");
                    let rel = if constraint.is_equality() {
                        ConstraintRel::Eq
                    } else {
                        ConstraintRel::Ge
                    };
                    ParamHalfSpace::new(
                        RatVec::new((1..row.len()).map(coeff).collect()),
                        RatVec::zeros(0),
                        rel,
                        -coeff(0),
                    )
                })
                .collect();
            PolyExpr::HalfSpaces {
                space,
                param_names: vec![],
                halfspaces,
            }
        })
        .reduce(|a, b| PolyExpr::Union(Box::new(a), Box::new(b)))
        .unwrap_or(PolyExpr::Empty(space)))
}

/// Eliminate the positive rational slack of each disjunct. Upper bounds must
/// admit a strictly positive value, and every lower bound must fit under
/// every upper bound. Equalities involving slack contribute both signs.
fn projected_halfspaces(poly: &NncPoly) -> Vec<Vec<ParamHalfSpace>> {
    let offset = 1 + poly.n_params();
    let to_halfspace = |row: &[Rat], rel| {
        ParamHalfSpace::new(
            RatVec::new(row[offset..].to_vec()),
            RatVec::new(row[1..offset].iter().map(|v| -v).collect()),
            rel,
            -&row[0],
        )
    };
    poly.raw_eps_set()
        .basic_sets()
        .map(|basic| {
            let mut halfspaces = Vec::new();
            let mut upper = Vec::new();
            let mut lower = Vec::new();
            for constraint in basic.constraints() {
                let coefficients = constraint.coefficients();
                let mut row = (0..coefficients.len())
                    .map(|i| {
                        Rat::from_isl_val(&coefficients.element(i)).expect("finite coefficient")
                    })
                    .collect::<Vec<_>>();
                let eps = row.pop().unwrap();
                if eps.is_zero() {
                    halfspaces.push(to_halfspace(
                        &row,
                        if constraint.is_equality() {
                            ConstraintRel::Eq
                        } else {
                            ConstraintRel::Ge
                        },
                    ));
                } else {
                    if constraint.is_equality() {
                        let opposite = row.iter().map(|v| -v).collect::<Vec<_>>();
                        if eps.is_positive() {
                            upper.push((opposite, eps.clone()));
                        } else {
                            lower.push((opposite, -&eps));
                        }
                    }
                    if eps.is_positive() {
                        lower.push((row, eps));
                    } else {
                        upper.push((row, -eps));
                    }
                }
            }
            for (u, k) in &upper {
                halfspaces.push(to_halfspace(u, ConstraintRel::Gt));
                for (l, m) in &lower {
                    let combined = u
                        .iter()
                        .zip(l)
                        .map(|(a, b)| a * m + b * k)
                        .collect::<Vec<_>>();
                    halfspaces.push(to_halfspace(&combined, ConstraintRel::Ge));
                }
            }
            halfspaces
        })
        .collect()
}

impl Resolver<'_> {
    pub fn specialize(&self, poly: &NncPoly, parameters: &[Rat]) -> Result<NncPoly> {
        let mut result = NncPoly::empty(self.ctx, poly.space().clone());
        for piece in projected_halfspaces(poly) {
            let halfspaces = piece
                .into_iter()
                .map(|h| {
                    let rhs = h.rhs + h.param_coeffs.dot(&RatVec::new(parameters.to_vec()))?;
                    Ok(toric_geom::HalfSpace::new(h.var_coeffs, h.rel, rhs))
                })
                .collect::<Result<Vec<_>>>()?;
            result = result.union(&NncPoly::from_halfspaces(
                self.ctx,
                poly.space().clone(),
                &halfspaces,
            )?)?;
        }
        Ok(result)
    }
}

/// Append `new_param_names` (one per coordinate of `index_dom`) to `context`,
/// preserving all Presburger constraints on `index_dom` and `context`.
pub fn extend_index_param_context(
    context: &Set,
    existing_names: &[String],
    index_dom: &Dom,
    new_param_names: &[String],
) -> Result<Set> {
    let n = existing_names.len();
    let dim = index_dom.dim();
    if context.set_space().n_set() != 0 || context.space().n_param() != n {
        return Err(invalid("parameter context dimension mismatch"));
    }
    if new_param_names.len() != dim {
        return Err(invalid("index parameter dimension mismatch"));
    }
    // isl alignment panics on different contexts or unnamed parameters.
    if !index_dom.ctx().same_context(context.ctx()) {
        return Err(toric_geom::GeomError::ContextMismatch.into());
    }
    for space in [context.space(), index_dom.raw_coords().space()] {
        if (0..space.n_param()).any(|i| !space.has_dim_name(isl::SpaceDim::Param, i)) {
            return Err(invalid(
                "index parameter alignment requires named parameters",
            ));
        }
    }
    for (i, name) in new_param_names.iter().enumerate() {
        if name.is_empty() || existing_names.contains(name) || new_param_names[..i].contains(name) {
            return Err(invalid("duplicate or empty index parameter name"));
        }
    }
    let coords = index_dom.raw_coords().clone().align_params(context.space());
    if coords.space().n_param() != n {
        return Err(invalid(
            "index domain has parameters outside the active context",
        ));
    }
    let coords = coords.intersect_params(context)?;
    if dim == 0 {
        return Ok(coords);
    }
    // Name the output tuple of the identity before moving it to parameters.
    let mut space = MapSpace::from_set(coords.set_space());
    for (axis, name) in new_param_names.iter().enumerate() {
        space = space.set_dim_name(MapDim::Out, axis, name.as_str());
    }
    let rename = Map::from_multi_aff(MultiAff::identity(space))?;
    Ok(coords
        .apply(rename)?
        .move_dims((SetDim::Param, n), (SetDim::Set, 0), dim))
}

/// Append an unconstrained parameter while preserving existing constraints.
pub fn extend_param_context(context: &Set, name: &str) -> Result<Set> {
    let space = context.space();
    let idx = space.n_param();
    if name.is_empty() || (0..idx).any(|i| space.dim_name(isl::SpaceDim::Param, i) == Some(name)) {
        return Err(invalid("duplicate or empty parameter name"));
    }
    let model = space
        .clone()
        .insert_dims(isl::SpaceDim::Param, idx, 1)
        .set_dim_name(isl::SpaceDim::Param, idx, name);
    Ok(context.clone().align_params(&model))
}

struct Guard<'a> {
    ctx: &'a isl::Context,
    names: &'a [String],
    local: LocalSpace,
    universe: Set,
}

impl Guard<'_> {
    fn integer(&self, e: &Expr) -> Option<Aff> {
        use BinaryOp as B;
        Some(match &e.kind {
            ExprKind::IntLit(n) => Aff::val_on_domain(self.local.clone(), self.ctx.val(*n)),
            ExprKind::ParamRef(name) => Aff::var_on_domain(
                self.local.clone(),
                SetDim::Param,
                self.names.iter().position(|n| n == name)?,
            ),
            ExprKind::Unary(UnaryOp::Neg, x) => self.integer(x)?.neg(),
            ExprKind::Binary(op, a, b) => {
                let left = self.integer(a)?;
                let right = self.integer(b)?;
                match op {
                    B::Add => left.add(right),
                    B::Sub => left.sub(right),
                    B::Mul if left.is_cst() => right.scale_val(left.coefficients()?.element(0)),
                    B::Mul if right.is_cst() => left.scale_val(right.coefficients()?.element(0)),
                    B::Div | B::Mod if right.is_cst() => {
                        let divisor = right.coefficients()?.element(0);
                        if divisor.is_zero() {
                            return None;
                        }
                        let q = left.clone().scale_down_val(divisor.clone().abs()).floor();
                        let q = if divisor.is_negative() { q.neg() } else { q };
                        if *op == B::Div {
                            q
                        } else {
                            left.sub(q.scale_val(divisor))
                        }
                    }
                    _ => return None,
                }
            }
            _ => return None,
        })
    }

    // An exact fact always equals the then fact. Only exact facts can be negated.
    fn fact(&self, condition: &Expr) -> Result<(Option<Set>, bool)> {
        use BinaryOp as B;
        let set = match &condition.kind {
            ExprKind::BoolLit(true) => self.universe.clone(),
            ExprKind::BoolLit(false) => Set::empty(self.universe.set_space()),
            ExprKind::Unary(UnaryOp::Not, x) => {
                let (Some(s), true) = self.fact(x)? else {
                    return Ok((None, false));
                };
                self.universe.clone().subtract(s)?
            }
            ExprKind::Binary(op @ (B::And | B::Or), a, b) => {
                let (left, l_exact) = self.fact(a)?;
                let (right, r_exact) = self.fact(b)?;
                let fact = match (left, right) {
                    (Some(x), Some(y)) => Some(if *op == B::And {
                        x.intersect(y)?
                    } else {
                        x.union(y)?
                    }),
                    (x, y) if *op == B::And => x.or(y),
                    _ => None,
                };
                return Ok((fact, l_exact && r_exact));
            }
            ExprKind::Binary(op, a, b) => {
                let (Some(left), Some(right)) = (self.integer(a), self.integer(b)) else {
                    return Ok((None, false));
                };
                match op {
                    B::Eq => left.eq_set(right)?,
                    B::Ne => left.ne_set(right)?,
                    B::Lt => left.lt_set(right)?,
                    B::Le => left.le_set(right)?,
                    B::Gt => left.gt_set(right)?,
                    B::Ge => left.ge_set(right)?,
                    _ => return Ok((None, false)),
                }
            }
            _ => return Ok((None, false)),
        };
        Ok((Some(set), true))
    }
}

/// Restrict both arms to parameter values consistent with the guard.
pub fn refine_param_condition(
    ctx: &isl::Context,
    names: &[String],
    context: &Set,
    cond: &Expr,
) -> Result<(Set, Set)> {
    if context.space().n_param() != names.len() {
        return Err(invalid("parameter context dimension mismatch"));
    }
    let guard = Guard {
        ctx,
        names,
        local: LocalSpace::from(context.space().clone()),
        universe: Set::universe(context.set_space()),
    };
    let (Some(fact), exact) = guard.fact(cond)? else {
        return Ok((context.clone(), context.clone()));
    };
    let otherwise = if exact {
        context.clone().subtract(&fact)?
    } else {
        context.clone()
    };
    Ok((context.clone().intersect(fact)?, otherwise))
}

/// A Stage-0 kernel domain and the runtime similarity applied to it.
#[derive(Clone, Debug)]
pub struct SimilaritySpec {
    pub base: NncPoly,
    pub base_expr: PolyExpr,
    /// Signed, nonzero scale.
    pub signed_scale: Expr,
    /// Positive magnitude of the scale.
    pub abs_scale: Expr,
    /// Ambient translation coordinates, omitted for the zero translation.
    pub shift: Option<Vec<Expr>>,
}

impl SimilaritySpec {
    fn identity(base: NncPoly, base_expr: PolyExpr) -> Self {
        Self {
            base,
            base_expr,
            signed_scale: Expr::float(1.0),
            abs_scale: Expr::float(1.0),
            shift: None,
        }
    }
    fn scaled(mut self, signed: Expr, magnitude: Expr) -> Self {
        self.abs_scale = Expr::binary(BinaryOp::Mul, self.abs_scale, magnitude);
        self.shift = self.shift.map(|v| {
            v.into_iter()
                .map(|x| Expr::binary(BinaryOp::Mul, x, signed.clone()))
                .collect()
        });
        self.signed_scale = Expr::binary(BinaryOp::Mul, self.signed_scale, signed);
        self
    }
}

/// Resolve a Fourier-compatible similarity in the supplied proof context.
pub fn resolve_similarity_expr(
    ctx: &isl::Context,
    program: &Program,
    expr: &PolyExpr,
    param_names: &[String],
    param_context: &Set,
    op: &str,
) -> Result<SimilaritySpec> {
    Resolver::new(
        ctx,
        program,
        param_names,
        param_context,
        &RefCell::default(),
    )
    .similarity_with_shift(op, expr)
}

impl Resolver<'_> {
    pub fn with_scope(&self, names: Vec<String>, context: Set) -> Self {
        let scope_key = (names.clone(), context.to_string());
        Self {
            names,
            context,
            scope_key,
            active: RefCell::default(),
            ..*self
        }
    }

    pub fn similarity_with_shift(&self, op: &str, poly: &PolyExpr) -> Result<SimilaritySpec> {
        self.poly(poly)?;
        self.decompose(op, poly, &self.env())
    }

    fn decompose(&self, op: &str, poly: &PolyExpr, env: &Env) -> Result<SimilaritySpec> {
        use PolyExpr as P;
        let (static_resolver, constants) = self.static_scope(env)?;
        match static_resolver.poly_in(poly, &constants, 0, true) {
            Ok(base) => {
                return Ok(SimilaritySpec::identity(
                    base,
                    static_resolver.toric_ir(poly, &constants)?,
                ));
            }
            Err(err) if matches!(&err.kind, TypeErrorKind::UnknownIdentifier(n) if env.contains_key(n)) =>
                {}
            Err(err) => return Err(err),
        }
        let sub = |p| self.decompose(op, p, env);
        Ok(match poly {
            P::Ref { id, param_args } => {
                let def = &self.program.polys[id.0];
                self.decompose(op, &def.expr, &self.args(&def.params, param_args, env)?)?
            }
            P::Translate { poly, shift } => {
                let mut sim = sub(poly)?;
                if !shift.is_zero() {
                    let delta = shift.as_slice().iter().map(|r| Expr::float(r.to_f64()));
                    sim.shift = Some(match sim.shift {
                        None => delta.collect(),
                        Some(v) => v
                            .into_iter()
                            .zip(delta)
                            .map(|(x, d)| Expr::binary(BinaryOp::Add, x, d))
                            .collect(),
                    });
                }
                sim
            }
            P::Scale { poly, factor } => {
                let sim = sub(poly)?;
                if factor.is_zero() {
                    SimilaritySpec::identity(
                        sim.base.scale(factor)?,
                        P::Scale {
                            poly: Box::new(sim.base_expr),
                            factor: Rat::zero(),
                        },
                    )
                } else {
                    sim.scaled(
                        Expr::float(factor.to_f64()),
                        Expr::float(factor.abs().to_f64()),
                    )
                }
            }
            P::DilateParam { poly, param } => {
                let (coeffs, c) = &env[param];
                let f = self.affine_factor(coeffs, c)?;
                sub(poly)?.scaled(f.clone(), f)
            }
            P::Interior(p) | P::RelInt(p) | P::Closure(p) | P::Boundary(p) | P::ConvexHull(p) => {
                let mut sim = sub(p)?;
                let ir = Box::new(sim.base_expr);
                (sim.base, sim.base_expr) = match poly {
                    P::Interior(_) => (sim.base.interior()?, P::Interior(ir)),
                    P::RelInt(_) => (sim.base.rel_int()?, P::RelInt(ir)),
                    P::Closure(_) => (sim.base.closure()?, P::Closure(ir)),
                    P::Boundary(_) => (sim.base.boundary()?, P::Boundary(ir)),
                    _ => (sim.base.convex_hull()?, P::ConvexHull(ir)),
                };
                sim
            }
            P::Union(a, b) | P::Intersect(a, b) | P::Subtract(a, b) | P::MinkowskiSum(a, b) => {
                sub(a)?.combine_binary(op, poly, sub(b)?)?
            }
            _ => {
                return Err(invalid(format!(
                    "{op} only supports Stage-0 polytopes or Stage-1 similarities (s * P + v)"
                )));
            }
        })
    }
}

impl SimilaritySpec {
    fn combine_binary(mut self, op: &str, poly: &PolyExpr, rhs: Self) -> Result<Self> {
        use PolyExpr as P;
        let mismatch = || {
            invalid(format!(
                "{op} only supports Stage-0 polytopes or Stage-1 similarities (s * P + v)"
            ))
        };
        if self.signed_scale != rhs.signed_scale || self.abs_scale != rhs.abs_scale {
            return Err(mismatch());
        }
        if matches!(poly, P::MinkowskiSum(..)) {
            self.base = self.base.minkowski_sum(&rhs.base)?;
            self.base_expr = P::MinkowskiSum(Box::new(self.base_expr), Box::new(rhs.base_expr));
            self.shift = match (self.shift, rhs.shift) {
                (None, s) | (s, None) => s,
                (Some(u), Some(v)) => Some(
                    u.into_iter()
                        .zip(v)
                        .map(|(x, y)| Expr::binary(BinaryOp::Add, x, y))
                        .collect(),
                ),
            };
            return Ok(self);
        }
        if self.shift != rhs.shift {
            return Err(mismatch());
        }
        let lhs = Box::new(self.base_expr);
        let other = Box::new(rhs.base_expr);
        (self.base, self.base_expr) = match poly {
            P::Union(..) => (self.base.union(&rhs.base)?, P::Union(lhs, other)),
            P::Intersect(..) => (self.base.intersect(&rhs.base)?, P::Intersect(lhs, other)),
            _ => (self.base.subtract(&rhs.base)?, P::Subtract(lhs, other)),
        };
        Ok(self)
    }
}
