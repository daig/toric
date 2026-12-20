use crate::{Result, TypeErrorKind};
use poly_geom::{AmbientSpace, ConstraintRel, Dom, Lattice, NncPoly, ParamHalfSpace, Rat, RatVec};
use poly_ir::{DomExpr, LatticeId, ParamAff, PolyExpr, Program, SpaceId};
use std::collections::HashMap;
use std::fmt::Write;

pub(crate) fn invalid(message: impl Into<String>) -> crate::TypeError {
    TypeErrorKind::InvalidOperation(message.into()).into()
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
pub(crate) fn affine_text(a: &ParamAff) -> String {
    let mut s = a.constant.to_string();
    for (name, c) in &a.terms {
        write!(s, " + {c} * {name}").unwrap();
    }
    s
}
type Env = HashMap<String, (RatVec, Rat)>;
pub(crate) struct Resolver<'a> {
    pub ctx: &'a isl::Context,
    pub program: &'a Program,
    pub names: &'a [String],
    pub context: &'a isl::Set,
}
/// Resolve a continuous polyhedron in the supplied named parameter context.
pub fn resolve_poly_expr(
    ctx: &isl::Context,
    program: &Program,
    expr: &PolyExpr,
    param_names: &[String],
    param_context: &isl::Set,
) -> Result<NncPoly> {
    Resolver {
        ctx,
        program,
        names: param_names,
        context: param_context,
    }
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
    Resolver {
        ctx,
        program,
        names: param_names,
        context: param_context,
    }
    .dom(expr)
}
impl Resolver<'_> {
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
    fn args(&self, params: &[poly_ir::ParamDecl], args: &[ParamAff], env: &Env) -> Result<Env> {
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
            self.names.to_vec(),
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
        self.poly_in(e, &self.env(), 0)
    }
    #[allow(clippy::too_many_lines, clippy::many_single_char_names)]
    fn poly_in(&self, e: &PolyExpr, env: &Env, depth: usize) -> Result<NncPoly> {
        if depth > 256 {
            return Err(invalid("recursive geometry definition"));
        }
        let sub = |e| self.poly_in(e, env, depth + 1);
        Ok(match e {
            PolyExpr::Ref { id, param_args } => {
                let d = self
                    .program
                    .polys
                    .get(id.0)
                    .ok_or_else(|| unknown(format!("poly {}", id.0)))?;
                let resolved =
                    self.poly_in(&d.expr, &self.args(&d.params, param_args, env)?, depth + 1)?;
                if resolved.space() != &self.space(d.space)? {
                    return Err(invalid("polytope definition ambient space mismatch"));
                }
                resolved
            }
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
            PolyExpr::Vertices { space, vertices } => self.lift(
                &NncPoly::from_vertices(self.ctx, self.space(*space)?, vertices)?,
                None,
            )?,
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
            PolyExpr::Voronoi(l) => self.lift(&self.lattice(*l)?.voronoi_cell(self.ctx)?, None)?,
            PolyExpr::Interior(p) => sub(p)?.interior()?,
            PolyExpr::RelInt(p) => sub(p)?.rel_int()?,
            PolyExpr::Closure(p) => sub(p)?.closure()?,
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
                let mut expr = factor.1.to_string();
                for (n, c) in self.names.iter().zip(factor.0.as_slice()) {
                    write!(expr, " + {c} * {n}").unwrap();
                }
                let positive = self
                    .ctx
                    .read_set(&format!("{}{{ [] : {expr} >= 1 }}", prefix(self.names)))?;
                if !self.context.is_subset(&positive)? {
                    return Err(invalid("dilation parameter must be positive"));
                }
                let empty = self.ctx.read_set("{ [] }")?;
                let r = Resolver {
                    ctx: self.ctx,
                    program: self.program,
                    names: &[],
                    context: &empty,
                };
                let constants = env
                    .iter()
                    .filter(|(_, (v, _))| v.is_zero())
                    .map(|(n, (_, c))| (n.clone(), (RatVec::zeros(0), c.clone())))
                    .collect();
                self.lift(&r.poly_in(poly, &constants, depth + 1)?, Some(factor))?
            }
        })
    }
    pub fn dom(&self, e: &DomExpr) -> Result<Dom> {
        let d = self.dom_in(e, &self.env(), 0)?;
        Ok(Dom::from_lattice_coords(
            d.lattice().clone(),
            self.names.to_vec(),
            d.raw_coords().clone().intersect_params(self.context)?,
        )?)
    }
    fn dom_in(&self, e: &DomExpr, env: &Env, depth: usize) -> Result<Dom> {
        if depth > 256 {
            return Err(invalid("recursive domain definition"));
        }
        let sub = |e| self.dom_in(e, env, depth + 1);
        Ok(match e {
            DomExpr::Ref { id, param_args } => {
                let d = self
                    .program
                    .doms
                    .get(id.0)
                    .ok_or_else(|| unknown(format!("domain {}", id.0)))?;
                let resolved =
                    self.dom_in(&d.expr, &self.args(&d.params, param_args, env)?, depth + 1)?;
                if resolved.lattice() != self.lattice(d.lattice)? {
                    return Err(invalid("domain definition lattice mismatch"));
                }
                resolved
            }
            DomExpr::PolyAtLattice { poly, lattice } => self
                .poly_in(poly, env, depth + 1)?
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
                    self.names.to_vec(),
                    self.ctx
                        .read_set(&format!("{}{{ [{coords}] {guard} }}", prefix(self.names)))?,
                )?
            }
            DomExpr::Intersect(a, b) => sub(a)?.intersect(&sub(b)?)?,
            DomExpr::Union(a, b) => sub(a)?.union(&sub(b)?)?,
            DomExpr::Subtract(a, b) => sub(a)?.subtract(&sub(b)?)?,
            DomExpr::Translate { dom, shift } => sub(dom)?.translate(shift)?,
        })
    }
}

impl Resolver<'_> {
    /// Instantiate a callee signature in the caller's parameter space.
    pub fn instantiate_type(
        &self,
        ty: &poly_ir::Ty,
        params: &[poly_ir::ParamDecl],
        args: &[ParamAff],
    ) -> Result<poly_ir::Ty> {
        let env = self.args(params, args, &self.env())?;
        self.type_in(ty, &env)
    }

    pub fn instantiate_predicate(
        &self,
        predicate: &poly_ir::GeoPredicate,
        params: &[poly_ir::ParamDecl],
        args: &[ParamAff],
    ) -> Result<poly_ir::GeoPredicate> {
        use poly_ir::GeoPredicate as P;
        let env = self.args(params, args, &self.env())?;
        Ok(match predicate {
            P::Packs {
                poly,
                lattice,
                span,
            } => P::Packs {
                poly: self.poly_ir(poly, &env)?,
                lattice: *lattice,
                span: *span,
            },
            P::Tiles {
                poly,
                lattice,
                level,
                span,
            } => P::Tiles {
                poly: self.poly_ir(poly, &env)?,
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
        })
    }

    pub fn prove_call_context(&self, func: &poly_ir::FuncDef, args: &[ParamAff]) -> Result<()> {
        let env = self.args(&func.params, args, &self.env())?;
        for constraint in &func.param_constraints {
            let (coefficients, constant) = self.aff(&constraint.lhs, &env)?;
            let mut expr = constant.to_string();
            for (name, coefficient) in self.names.iter().zip(coefficients.as_slice()) {
                write!(expr, " + {coefficient} * {name}").unwrap();
            }
            let rel = match constraint.rel {
                ConstraintRel::Ge => ">=",
                ConstraintRel::Gt => ">",
                ConstraintRel::Le => "<=",
                ConstraintRel::Lt => "<",
                ConstraintRel::Eq => "=",
            };
            let required = self
                .ctx
                .read_set(&format!("{}{{ [] : {expr} {rel} 0 }}", prefix(self.names)))?;
            if !self.context.is_subset(&required)? {
                return Err(TypeErrorKind::PredicateFailed {
                    message: format!("call to {} requires {expr} {rel} 0", func.name),
                }
                .into());
            }
        }
        Ok(())
    }

    fn type_in(&self, ty: &poly_ir::Ty, env: &Env) -> Result<poly_ir::Ty> {
        use poly_ir::Ty;
        Ok(match ty {
            Ty::Index(dom) => Ty::Index(self.dom_ir(dom, env, 0)?),
            Ty::Table { dom, elem, layout } => Ty::Table {
                dom: self.dom_ir(dom, env, 0)?,
                elem: Box::new(self.type_in(elem, env)?),
                layout: layout.clone(),
            },
            Ty::Bandlimited {
                poly,
                lattice,
                window,
            } => Ty::Bandlimited {
                poly: self.poly_ir(poly, env)?,
                lattice: *lattice,
                window: self.poly_ir(window, env)?,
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
    fn poly_ir(&self, expr: &PolyExpr, env: &Env) -> Result<PolyExpr> {
        let poly = self.poly_in(expr, env, 0)?;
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
                    param_names: self.names.to_vec(),
                    halfspaces,
                }),
            );
        }
        Ok(result)
    }

    fn dom_ir(&self, expr: &DomExpr, env: &Env, depth: usize) -> Result<DomExpr> {
        if depth > 256 {
            return Err(invalid("recursive domain definition"));
        }
        let sub = |expr| self.dom_ir(expr, env, depth + 1);
        Ok(match expr {
            DomExpr::Ref { id, param_args } => {
                let definition = self
                    .program
                    .doms
                    .get(id.0)
                    .ok_or_else(|| unknown(format!("domain {}", id.0)))?;
                let env = self.args(&definition.params, param_args, env)?;
                self.dom_ir(&definition.expr, &env, depth + 1)?
            }
            DomExpr::PolyAtLattice { poly, lattice } => DomExpr::PolyAtLattice {
                poly: self.poly_ir(poly, env)?,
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
            _ => expr.clone(),
        })
    }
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
                    Ok(poly_geom::HalfSpace::new(h.var_coeffs, h.rel, rhs))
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
