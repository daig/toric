//! Canonical polynomial and affine-phase weights for closed sums.
use crate::{BinaryOp as B, DomExpr, Expr, ExprKind as E, LatticeId, Program, Ty, UnaryOp as U};
use crate::{LatticeInvariantOp, PolyExpr, SpaceId, Span};
use std::collections::HashMap;
use toric_geom::Complex;

pub const MAX_OSCILLATORY_DEGREE: usize = 12;

#[derive(Clone, Debug, PartialEq)]
pub struct OscillatoryTerm {
    /// Loop-invariant complex coefficient.
    pub coeff: Expr,
    /// Exponents in lattice coordinate order.
    pub powers: Vec<usize>,
    /// Real affine phase in radians, with None denoting zero.
    pub phase: Option<Expr>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct OscillatoryPlan {
    pub ret_ty: Ty,
    /// Evaluate once in order before evaluating any terms.
    pub hoisted: Vec<(String, Expr, Ty)>,
    /// Sum of coeff * k^powers * exp(i * phase).
    pub terms: Vec<OscillatoryTerm>,
}

fn poly_uses(poly: &PolyExpr, target: &str) -> bool {
    use PolyExpr as P;
    match poly {
        P::ShiftCoset { poly, var, .. } => var == target || poly_uses(poly, target),
        P::Interior(x)
        | P::RelInt(x)
        | P::Closure(x)
        | P::Boundary(x)
        | P::ConvexHull(x)
        | P::Polar(x)
        | P::Complement(x)
        | P::Translate { poly: x, .. }
        | P::Scale { poly: x, .. }
        | P::DilateParam { poly: x, .. } => poly_uses(x, target),
        P::Intersect(a, b)
        | P::Union(a, b)
        | P::Subtract(a, b)
        | P::MinkowskiSum(a, b)
        | P::MinkowskiDiff(a, b) => poly_uses(a, target) || poly_uses(b, target),
        P::Ref { .. }
        | P::Universe(_)
        | P::Empty(_)
        | P::HalfSpaces { .. }
        | P::Vertices { .. }
        | P::BoxClosed { .. }
        | P::BoxHalfOpen { .. }
        | P::ParamBox { .. }
        | P::Voronoi(_) => false,
    }
}

fn dom_uses(dom: &DomExpr, target: &str) -> bool {
    use DomExpr as D;
    match dom {
        D::ShiftCoset { dom, var, .. } => var == target || dom_uses(dom, target),
        D::Sublattice { dom, .. } | D::Translate { dom, .. } => dom_uses(dom, target),
        D::PolyAtLattice { poly, .. } => poly_uses(poly, target),
        D::Intersect(a, b) | D::Union(a, b) | D::Subtract(a, b) => {
            dom_uses(a, target) || dom_uses(b, target)
        }
        D::Image { aff, dom } | D::Preimage { aff, dom } => {
            aff_uses(aff, target) || dom_uses(dom, target)
        }
        D::Fiber { aff, .. } => aff_uses(aff, target),
        D::Ref { .. } | D::Presburger { .. } | D::Universe(_) | D::Empty(_) => false,
    }
}

fn aff_uses(aff: &crate::AffExpr, target: &str) -> bool {
    use crate::AffExpr as A;
    match aff {
        A::Identity(d) => dom_uses(d, target),
        A::QuasiAffine {
            source, target: t, ..
        } => dom_uses(source, target) || dom_uses(t, target),
        A::Piecewise {
            source,
            target: t,
            arms,
        } => {
            dom_uses(source, target)
                || dom_uses(t, target)
                || arms
                    .iter()
                    .any(|(d, a)| dom_uses(d, target) || aff_uses(a, target))
        }
        A::Then(a, b) => aff_uses(a, target) || aff_uses(b, target),
        A::Inverse(a) | A::OntoImage(a) => aff_uses(a, target),
        A::Restrict { aff, subdomain } => aff_uses(aff, target) || dom_uses(subdomain, target),
        A::WithTarget { aff, target: t } => aff_uses(aff, target) || dom_uses(t, target),
        A::Ref { .. } => false,
    }
}

fn layout_uses(layout: &crate::LayoutHint, target: &str) -> bool {
    match layout {
        crate::LayoutHint::CustomAff(aff) => aff_uses(aff, target),
        crate::LayoutHint::Affine
        | crate::LayoutHint::Packed
        | crate::LayoutHint::Coset { .. }
        | crate::LayoutHint::Custom { .. } => false,
    }
}

fn schedule_uses(hint: &crate::ScheduleHint, target: &str) -> bool {
    match hint {
        crate::ScheduleHint::Morph { aff, .. } => aff_uses(aff, target),
        crate::ScheduleHint::Tile(_) | crate::ScheduleHint::Affine(_) => false,
    }
}

fn ty_uses(ty: &Ty, target: &str) -> bool {
    match ty {
        Ty::Index(dom) => dom_uses(dom, target),
        Ty::Table { dom, elem, layout } => {
            dom_uses(dom, target) || ty_uses(elem, target) || layout_uses(layout, target)
        }
        Ty::CosetTable { elem, .. } => ty_uses(elem, target),
        Ty::Bandlimited { poly, window, .. } => {
            poly_uses(poly, target) || poly_uses(window, target)
        }
        Ty::Tuple(items) => items.iter().any(|t| ty_uses(t, target)),
        Ty::Coset(_) | Ty::Int | Ty::Float | Ty::Complex | Ty::Bool | Ty::VecR { .. } => false,
    }
}

pub fn contains_free_var(expr: &Expr, target: &str) -> bool {
    let free = |x: &Expr| contains_free_var(x, target);
    match &expr.kind {
        E::Var(v) | E::IndexToVecR(v) | E::LatticeCoord { var: v, .. } => v == target,
        E::Unary(_, x)
        | E::TupleField(x, _)
        | E::VecCoord { vec: x, .. }
        | E::Assert(crate::AssertKind::Bool(x))
        | E::CosetToVecR(x)
        | E::BandlimitedResample { field: x, .. }
        | E::BandlimitedModulate { field: x, .. }
        | E::BandlimitedSamples(x) => free(x),
        E::FourierEval { poly, arg, .. } | E::HausdorffFourierEval { poly, arg, .. } => {
            poly_uses(poly, target) || free(arg)
        }
        E::BandlimitedMake {
            poly,
            window,
            samples,
            ..
        } => poly_uses(poly, target) || poly_uses(window, target) || free(samples),
        E::CosetProject { index, .. } => index.var_terms.iter().any(|(v, _)| v == target),
        E::Assert(crate::AssertKind::Eq(a, b))
        | E::CosetCharacter {
            primal: a, dual: b, ..
        }
        | E::CosetIndex { table: a, index: b }
        | E::Binary(_, a, b)
        | E::BandlimitedScale {
            scalar: a,
            field: b,
        }
        | E::BandlimitedAdd { lhs: a, rhs: b, .. }
        | E::BandlimitedInner { lhs: a, rhs: b }
        | E::BandlimitedEval { field: a, point: b }
        | E::BandlimitedMulResample { lhs: a, rhs: b, .. } => free(a) || free(b),
        E::Assert(crate::AssertKind::Near {
            lhs: cond,
            rhs: then_br,
            tol: else_br,
        })
        | E::If {
            cond,
            then_br,
            else_br,
        } => free(cond) || free(then_br) || free(else_br),
        E::VecLit { elements, .. } | E::Tuple(elements) | E::Call { args: elements, .. } => {
            elements.iter().any(free)
        }
        E::Index { table, index } => {
            free(table) || index.var_terms.iter().any(|(v, _)| v == target)
        }
        E::AffApply { aff, arg } => {
            aff_uses(aff, target) || arg.var_terms.iter().any(|(v, _)| v == target)
        }
        E::AffIndex { table, aff, index } => {
            free(table) || aff_uses(aff, target) || index.var_terms.iter().any(|(v, _)| v == target)
        }
        E::Pullback { table, aff } => free(table) || aff_uses(aff, target),
        E::PushAdd { table, aff, layout } => {
            free(table) || aff_uses(aff, target) || layout_uses(layout, target)
        }
        E::WithIndexParams {
            index, dom, body, ..
        } => index == target || dom_uses(dom, target) || free(body),
        E::LetParam { .. }
        | E::Let { .. }
        | E::FacetSum { .. }
        | E::CosetFor { .. }
        | E::CosetRuntimeSum { .. }
        | E::CosetStaticSum { .. }
        | E::TableFor { .. }
        | E::Sum { .. }
        | E::ClosedSum { .. }
        | E::RecTable { .. }
        | E::TableMatch { .. } => binder_uses(&expr.kind, target),
        E::Card(dom) => dom_uses(dom, target),
        E::Vol(p) | E::PolyDim(p) | E::HausdorffVol(p) => poly_uses(p, target),
        E::CosetLit { .. }
        | E::CosetOrder(_)
        | E::CosetZero(_)
        | E::IntLit(_)
        | E::FloatLit(_)
        | E::ComplexLit(_)
        | E::BoolLit(_)
        | E::ParamRef(_)
        | E::LatticeInvariant { .. }
        | E::LatticeDet(_) => false,
    }
}

fn binder_uses(kind: &E, target: &str) -> bool {
    let free = |x: &Expr| contains_free_var(x, target);
    match kind {
        E::LetParam { name, value, body } => free(value) || (name != target && free(body)),
        E::Let {
            name,
            ty,
            value,
            body,
        } => {
            ty.as_ref().is_some_and(|t| ty_uses(t, target))
                || free(value)
                || (name != target && free(body))
        }
        E::FacetSum {
            poly,
            normal_var,
            body,
            ..
        } => poly_uses(poly, target) || (normal_var != target && free(body)),
        E::CosetFor { var, body, .. }
        | E::CosetRuntimeSum { var, body, .. }
        | E::CosetStaticSum { var, body, .. } => var != target && free(body),
        E::TableFor {
            var,
            dom,
            body,
            layout,
        } => dom_uses(dom, target) || layout_uses(layout, target) || (var != target && free(body)),
        E::Sum { var, dom, body } | E::ClosedSum { var, dom, body } => {
            dom_uses(dom, target) || (var != target && free(body))
        }
        E::RecTable {
            name,
            elem_ty,
            dom,
            var,
            arms,
            layout,
            schedule_hint,
        } => {
            ty_uses(elem_ty, target)
                || dom_uses(dom, target)
                || layout_uses(layout, target)
                || schedule_hint
                    .as_ref()
                    .is_some_and(|h| schedule_uses(h, target))
                || arms.iter().any(|(d, x)| {
                    dom_uses(d, target) || (name != target && var != target && free(x))
                })
        }
        E::TableMatch {
            dom,
            var,
            arms,
            layout,
        } => {
            dom_uses(dom, target)
                || layout_uses(layout, target)
                || arms
                    .iter()
                    .any(|(d, x)| dom_uses(d, target) || (var != target && free(x)))
        }
        _ => unreachable!(),
    }
}

pub fn domain_lattice(program: &Program, dom: &DomExpr) -> LatticeId {
    match dom {
        DomExpr::Ref { id, .. } => program.dom(*id).lattice,
        DomExpr::Sublattice { sublattice, .. } => *sublattice,
        DomExpr::Presburger { lattice, .. }
        | DomExpr::PolyAtLattice { lattice, .. }
        | DomExpr::Empty(lattice)
        | DomExpr::Universe(lattice) => *lattice,
        DomExpr::Intersect(d, _)
        | DomExpr::Union(d, _)
        | DomExpr::Subtract(d, _)
        | DomExpr::ShiftCoset { dom: d, .. }
        | DomExpr::Translate { dom: d, .. } => domain_lattice(program, d),
        DomExpr::Image { aff, .. } => program.aff_lattices(aff).1,
        DomExpr::Preimage { aff, .. } | DomExpr::Fiber { aff, .. } => program.aff_lattices(aff).0,
    }
}

fn poly_space(program: &Program, poly: &PolyExpr) -> SpaceId {
    use PolyExpr as P;
    match poly {
        P::Ref { id, .. } => program.poly(*id).space,
        P::Voronoi(id) => program.lattice(*id).space,
        P::Universe(space)
        | P::Empty(space)
        | P::HalfSpaces { space, .. }
        | P::Vertices { space, .. }
        | P::BoxClosed { space, .. }
        | P::BoxHalfOpen { space, .. }
        | P::ParamBox { space, .. } => *space,
        P::Interior(x)
        | P::RelInt(x)
        | P::Closure(x)
        | P::Boundary(x)
        | P::ConvexHull(x)
        | P::Polar(x)
        | P::Complement(x)
        | P::ShiftCoset { poly: x, .. }
        | P::Translate { poly: x, .. }
        | P::Scale { poly: x, .. }
        | P::DilateParam { poly: x, .. }
        | P::Intersect(x, _)
        | P::Union(x, _)
        | P::Subtract(x, _)
        | P::MinkowskiSum(x, _)
        | P::MinkowskiDiff(x, _) => poly_space(program, x),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnalyticError {
    pub span: Span,
    pub reason: String,
}
impl AnalyticError {
    pub fn new(span: Span, reason: impl Into<String>) -> Self {
        Self {
            span,
            reason: reason.into(),
        }
    }
    #[must_use]
    pub fn with_fallback_span(mut self, span: Span) -> Self {
        if self.span == Span::default() {
            self.span = span;
        }
        self
    }
}
impl std::fmt::Display for AnalyticError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.reason)
    }
}
impl std::error::Error for AnalyticError {}
impl From<String> for AnalyticError {
    fn from(reason: String) -> Self {
        Self::new(Span::default(), reason)
    }
}
impl From<&str> for AnalyticError {
    fn from(reason: &str) -> Self {
        Self::new(Span::default(), reason)
    }
}
type Result<T> = std::result::Result<T, AnalyticError>;

// Spans must not distinguish otherwise equal phases during term merging.
fn phase_expr(x: &Expr) -> Expr {
    fn clear(e: &mut Expr) {
        e.span = Span::default();
        match &mut e.kind {
            E::Unary(_, x) => clear(x),
            E::Binary(_, a, b) => {
                clear(a);
                clear(b);
            }
            E::VecLit { elements, .. } => elements.iter_mut().for_each(clear),
            _ => {}
        }
    }
    let mut phase = x.clone();
    clear(&mut phase);
    phase
}

type Terms = Vec<OscillatoryTerm>;
struct Normalizer<'a> {
    program: &'a Program,
    var: &'a str,
    lattice: LatticeId,
    dim: usize,
    vars: HashMap<String, Ty>,
    hoisted: Vec<(String, Expr, Ty)>,
    next: usize,
}

/// Normalize an elaborated Float or Complex body. Hoist maximal invariant
/// subtrees before distribution so each source occurrence retains its slot.
#[allow(clippy::implicit_hasher)]
pub fn normalize_oscillatory(
    program: &Program,
    var: &str,
    lattice_id: LatticeId,
    body: &Expr,
    ret_ty: Ty,
    var_types: &HashMap<String, Ty>,
) -> Result<OscillatoryPlan> {
    if !matches!(ret_ty, Ty::Float | Ty::Complex) {
        return Err(AnalyticError::new(
            body.span,
            "expected Float or Complex closed_sum",
        ));
    }
    let mut n = Normalizer {
        program,
        var,
        lattice: lattice_id,
        dim: program.lattice(lattice_id).lattice.dim(),
        vars: var_types.clone(),
        hoisted: vec![],
        next: 0,
    };
    let mut clean = body.clone();
    n.hoist(&mut clean)?;
    let terms = n.scalar(&clean)?;
    Ok(OscillatoryPlan {
        ret_ty,
        hoisted: n.hoisted,
        terms,
    })
}

impl Normalizer<'_> {
    // Recover only the result type of already checked expressions. Arithmetic
    // operands have been promoted to their common type by elaboration.
    #[allow(clippy::too_many_lines)]
    fn ty(&self, e: &Expr, vars: &HashMap<String, Ty>) -> Result<Ty> {
        let ty = |x: &Expr| self.ty(x, vars);
        Ok(match &e.kind {
            E::Var(v) => vars
                .get(v)
                .cloned()
                .ok_or_else(|| format!("unknown variable {v}"))?,
            E::IntLit(_) | E::ParamRef(_) | E::LatticeCoord { .. } | E::Card(_) | E::PolyDim(_) => {
                Ty::Int
            }
            E::LatticeInvariant { op, .. } => {
                if *op == LatticeInvariantOp::KissingNumber {
                    Ty::Int
                } else {
                    Ty::Float
                }
            }
            E::FloatLit(_)
            | E::Vol(_)
            | E::HausdorffVol(_)
            | E::LatticeDet(_)
            | E::VecCoord { .. }
            | E::Binary(B::Dot, ..) => Ty::Float,
            E::ComplexLit(_)
            | E::CosetCharacter { .. }
            | E::FourierEval { .. }
            | E::HausdorffFourierEval { .. }
            | E::BandlimitedInner { .. }
            | E::BandlimitedEval { .. }
            | E::Unary(U::ExpI | U::Conj | U::FloatToComplex, _) => Ty::Complex,
            E::BoolLit(_)
            | E::Unary(U::Not, _)
            | E::Binary(B::Eq | B::Ne | B::Lt | B::Le | B::Gt | B::Ge | B::And | B::Or, ..) => {
                Ty::Bool
            }

            E::Unary(U::Neg | U::Exp, x)
            | E::If { then_br: x, .. }
            | E::Binary(B::VecScale, _, x) => ty(x)?,
            E::Binary(_, a, b) => match (ty(a)?, ty(b)?) {
                (v @ Ty::VecR { .. }, _) | (_, v @ Ty::VecR { .. }) => v,
                (Ty::Complex, _) | (_, Ty::Complex) => Ty::Complex,
                (Ty::Float, _) | (_, Ty::Float) => Ty::Float,
                (x, _) => x,
            },
            E::Unary(..) => Ty::Float,
            E::VecLit { space, elements } => Ty::VecR {
                space: *space,
                dim: elements.len(),
            },
            E::CosetOrder(_) => Ty::Int,
            E::CosetLit { coset, .. } | E::CosetZero(coset) | E::CosetProject { coset, .. } => {
                Ty::Coset(*coset)
            }
            E::CosetToVecR(x) => {
                let Ty::Coset(cid) = ty(x)? else {
                    return Err("expected coset".into());
                };
                let l = self.program.lattice(self.program.coset(cid).superlattice);
                Ty::VecR {
                    space: l.space,
                    dim: l.lattice.dim(),
                }
            }
            E::CosetIndex { table, .. } => {
                let Ty::CosetTable { elem, .. } = ty(table)? else {
                    return Err("expected coset table".into());
                };
                *elem
            }
            E::CosetFor { var, coset, body }
            | E::CosetRuntimeSum { var, coset, body }
            | E::CosetStaticSum { var, coset, body } => {
                let mut local = vars.clone();
                local.insert(var.clone(), Ty::Coset(*coset));
                let elem = self.ty(body, &local)?;
                if matches!(e.kind, E::CosetFor { .. }) {
                    Ty::CosetTable {
                        coset: *coset,
                        elem: Box::new(elem),
                    }
                } else {
                    elem
                }
            }
            E::IndexToVecR(v) => {
                let id = if let Some(Ty::Coset(cid)) = vars.get(v) {
                    self.program.coset(*cid).superlattice
                } else if v == self.var {
                    self.lattice
                } else if let Some(Ty::Index(dom)) = vars.get(v) {
                    domain_lattice(self.program, dom)
                } else {
                    return Err(format!("unknown index {v}").into());
                };
                let l = self.program.lattice(id);
                Ty::VecR {
                    space: l.space,
                    dim: l.lattice.dim(),
                }
            }
            E::LetParam { name, body, .. } => {
                let mut local = vars.clone();
                local.insert(name.clone(), Ty::Int);
                self.ty(body, &local)?
            }
            E::WithIndexParams { body, .. } => ty(body)?,
            E::Let {
                name, value, body, ..
            } => {
                let mut local = vars.clone();
                local.insert(name.clone(), ty(value)?);
                self.ty(body, &local)?
            }
            E::FacetSum {
                poly,
                normal_var,
                body,
                ..
            } => {
                let space = poly_space(self.program, poly);
                let dim = self.program.space(space).space.dim();
                let mut local = vars.clone();
                local.insert(normal_var.clone(), Ty::VecR { space, dim });
                self.ty(body, &local)?
            }
            E::Sum { var, dom, body } | E::ClosedSum { var, dom, body } => {
                let mut local = vars.clone();
                local.insert(var.clone(), Ty::Index(dom.clone()));
                self.ty(body, &local)?
            }
            E::Call { func, .. } => self
                .program
                .functions
                .iter()
                .find(|f| f.name == *func)
                .ok_or_else(|| format!("unknown function {func}"))?
                .ret_ty
                .clone(),
            E::Tuple(xs) => Ty::Tuple(xs.iter().map(ty).collect::<Result<_>>()?),
            E::Assert(_) => Ty::Tuple(Vec::new()),
            E::TupleField(x, i) => {
                let Ty::Tuple(xs) = ty(x)? else {
                    return Err("expected tuple".into());
                };
                xs[*i].clone()
            }
            E::AffApply { aff, .. } => Ty::Index(self.program.aff_endpoints(aff).1),
            E::Pullback { table, aff } => {
                let Ty::Table { elem, layout, .. } = ty(table)? else {
                    return Err("expected table".into());
                };
                Ty::Table {
                    dom: self.program.aff_endpoints(aff).0,
                    elem,
                    layout,
                }
            }
            E::PushAdd { table, aff, layout } => {
                let Ty::Table { elem, .. } = ty(table)? else {
                    return Err("expected table".into());
                };
                Ty::Table {
                    dom: self.program.aff_endpoints(aff).1,
                    elem,
                    layout: layout.clone(),
                }
            }
            E::Index { table, .. } | E::AffIndex { table, .. } => {
                let Ty::Table { elem, .. } = ty(table)? else {
                    return Err("expected table".into());
                };
                *elem
            }
            E::TableFor {
                var,
                dom,
                body,
                layout,
            } => {
                let mut local = vars.clone();
                local.insert(var.clone(), Ty::Index(dom.clone()));
                Ty::Table {
                    dom: dom.clone(),
                    elem: Box::new(self.ty(body, &local)?),
                    layout: layout.clone(),
                }
            }
            E::TableMatch {
                var,
                dom,
                arms,
                layout,
            } => {
                let mut local = vars.clone();
                local.insert(var.clone(), Ty::Index(dom.clone()));
                Ty::Table {
                    dom: dom.clone(),
                    elem: Box::new(self.ty(&arms[0].1, &local)?),
                    layout: layout.clone(),
                }
            }
            E::RecTable {
                dom,
                elem_ty,
                layout,
                ..
            } => Ty::Table {
                dom: *dom.clone(),
                elem: elem_ty.clone(),
                layout: layout.clone(),
            },
            E::BandlimitedScale { field, .. } => ty(field)?,
            E::BandlimitedAdd { lhs, rhs, .. } => {
                let Ty::Bandlimited {
                    poly: p,
                    lattice,
                    window: w1,
                } = ty(lhs)?
                else {
                    return Err("expected field".into());
                };
                let Ty::Bandlimited {
                    poly: q,
                    window: w2,
                    ..
                } = ty(rhs)?
                else {
                    return Err("expected field".into());
                };
                Ty::Bandlimited {
                    poly: if p == q {
                        p
                    } else {
                        PolyExpr::Union(Box::new(p), Box::new(q))
                    },
                    lattice,
                    window: if w1 == w2 {
                        w1
                    } else {
                        PolyExpr::Intersect(Box::new(w1), Box::new(w2))
                    },
                }
            }
            E::BandlimitedResample { field, out_lattice } => {
                let Ty::Bandlimited { poly, window, .. } = ty(field)? else {
                    return Err("expected field".into());
                };
                Ty::Bandlimited {
                    poly,
                    lattice: *out_lattice,
                    window,
                }
            }
            E::BandlimitedModulate { field, shift } => {
                let Ty::Bandlimited {
                    poly,
                    lattice,
                    window,
                } = ty(field)?
                else {
                    return Err("expected field".into());
                };
                Ty::Bandlimited {
                    poly: PolyExpr::Translate {
                        poly: Box::new(poly),
                        shift: shift.clone(),
                    },
                    lattice,
                    window,
                }
            }
            E::BandlimitedSamples(field) => {
                let Ty::Bandlimited {
                    window, lattice, ..
                } = ty(field)?
                else {
                    return Err("expected field".into());
                };
                Ty::Table {
                    dom: DomExpr::PolyAtLattice {
                        poly: window,
                        lattice,
                    },
                    elem: Box::new(Ty::Complex),
                    layout: crate::LayoutHint::Affine,
                }
            }
            E::BandlimitedMake {
                poly,
                lattice,
                window,
                ..
            } => Ty::Bandlimited {
                poly: poly.clone(),
                lattice: *lattice,
                window: window.clone(),
            },
            E::BandlimitedMulResample {
                lhs,
                rhs,
                out_lattice,
            } => {
                let Ty::Bandlimited { poly, window, .. } = ty(lhs)? else {
                    return Err("expected field".into());
                };
                let Ty::Bandlimited {
                    poly: q, window: v, ..
                } = ty(rhs)?
                else {
                    return Err("expected field".into());
                };
                Ty::Bandlimited {
                    poly: crate::PolyExpr::MinkowskiSum(Box::new(poly), Box::new(q)),
                    lattice: *out_lattice,
                    window: crate::PolyExpr::Intersect(Box::new(window), Box::new(v)),
                }
            }
        })
    }

    fn hoist(&mut self, e: &mut Expr) -> Result<()> {
        self.hoist_inner(e)
            .map_err(|err| err.with_fallback_span(e.span))
    }
    fn hoist_inner(&mut self, e: &mut Expr) -> Result<()> {
        if !contains_free_var(e, self.var) {
            if matches!(
                e.kind,
                E::IntLit(_) | E::FloatLit(_) | E::ComplexLit(_) | E::ParamRef(_) | E::Var(_)
            ) {
                return Ok(());
            }
            let ty = self.ty(e, &self.vars)?;
            let name = loop {
                let name = format!("__toric_hoist_{}", self.next);
                self.next += 1;
                if name != self.var && !self.vars.contains_key(&name) {
                    break name;
                }
            };
            self.vars.insert(name.clone(), ty.clone());
            let original = std::mem::replace(e, Expr::var(&name));
            e.span = original.span;
            self.hoisted.push((name, original, ty));
            return Ok(());
        }

        match &mut e.kind {
            E::Unary(_, x) => self.hoist(x)?,
            E::Binary(_, a, b) => {
                self.hoist(a)?;
                self.hoist(b)?;
            }
            E::VecLit { elements, .. } => {
                for x in elements {
                    self.hoist(x)?;
                }
            }
            E::LatticeCoord { .. } | E::IndexToVecR(_) => {}
            other => {
                return Err(AnalyticError::new(
                    e.span,
                    format!("unsupported expression depending on summation variable: {other:?}"),
                ));
            }
        }
        Ok(())
    }
}

fn complex(re: f64, im: f64) -> Expr {
    Expr::complex(Complex::new(re, im))
}
fn neg(x: Expr) -> Expr {
    if let E::ComplexLit(z) = x.kind {
        Expr::complex(-z)
    } else if let E::Unary(U::Neg, y) = x.kind {
        *y
    } else {
        Expr::unary(U::Neg, x)
    }
}
fn mul(a: Expr, b: Expr) -> Expr {
    match (&a.kind, &b.kind) {
        (E::ComplexLit(x), E::ComplexLit(y)) => Expr::complex(*x * *y),
        (E::FloatLit(x), E::FloatLit(y)) => Expr::float(x * y),
        _ => Expr::binary(B::Mul, a, b),
    }
}
fn product(a: &[usize], b: &[usize]) -> Result<Vec<usize>> {
    let powers: Vec<_> = a.iter().zip(b).map(|(x, y)| x + y).collect();
    let degree = powers.iter().sum::<usize>();
    if degree > MAX_OSCILLATORY_DEGREE {
        return Err(format!(
            "polynomial degree {degree} in oscillatory closed_sum exceeds maximum ({MAX_OSCILLATORY_DEGREE})"
        ).into());
    }
    Ok(powers)
}
fn insert(out: &mut Terms, t: OscillatoryTerm) {
    if let Some(old) = out
        .iter_mut()
        .find(|x| x.powers == t.powers && x.phase == t.phase)
    {
        old.coeff = match (&old.coeff.kind, &t.coeff.kind) {
            (E::ComplexLit(x), E::ComplexLit(y)) => Expr::complex(*x + *y),
            _ => Expr::binary(B::Add, old.coeff.clone(), t.coeff),
        };
    } else {
        out.push(t);
    }
}
fn conjugate(t: &mut OscillatoryTerm) {
    t.coeff = Expr::unary(U::Conj, t.coeff.clone());
    t.phase = t.phase.take().map(neg);
}
fn affine(ts: &Terms) -> Result<()> {
    if ts
        .iter()
        .any(|t| t.phase.is_some() || t.powers.iter().sum::<usize>() > 1)
    {
        return Err("exponential phase must be affine (degree <= 1) in summation variable".into());
    }
    Ok(())
}
fn combine(a: Option<Expr>, b: Option<Expr>) -> Option<Expr> {
    match (a, b) {
        (Some(x), Some(y)) if neg(x.clone()) == y => None,
        (Some(x), Some(y)) => Some(Expr::binary(B::Add, x, y)),
        (x, y) => x.or(y),
    }
}

impl Normalizer<'_> {
    fn unit(&self, axis: usize) -> Vec<usize> {
        let mut p = vec![0; self.dim];
        p[axis] = 1;
        p
    }
    fn term(&self, coeff: Expr, phase: Option<Expr>) -> OscillatoryTerm {
        OscillatoryTerm {
            coeff,
            powers: vec![0; self.dim],
            phase,
        }
    }
    fn scalar(&self, e: &Expr) -> Result<Terms> {
        self.scalar_inner(e)
            .map_err(|err| err.with_fallback_span(e.span))
    }
    fn scalar_inner(&self, e: &Expr) -> Result<Terms> {
        match &e.kind {
            E::LatticeCoord { axis, .. } => Ok(vec![OscillatoryTerm {
                coeff: complex(1., 0.),
                powers: self.unit(*axis),
                phase: None,
            }]),
            E::Unary(op, x) => self.unary(*op, x),
            E::Binary(B::Dot, a, b) => self.dot(a, b),
            E::Binary(op @ (B::Add | B::Sub | B::Mul | B::Div), a, b) => {
                if *op == B::Div && contains_free_var(b, self.var) {
                    return Err(AnalyticError::new(
                        b.span,
                        "division by expression depending on summation variable",
                    ));
                }
                let mut left = self.scalar(a)?;
                let right = self.scalar(b)?;
                if *op == B::Mul {
                    let mut out = vec![];
                    for x in left {
                        for y in &right {
                            insert(
                                &mut out,
                                OscillatoryTerm {
                                    coeff: mul(x.coeff.clone(), y.coeff.clone()),
                                    powers: product(&x.powers, &y.powers)?,
                                    phase: combine(x.phase.clone(), y.phase.clone()),
                                },
                            );
                        }
                    }
                    return Ok(out);
                }
                if *op == B::Div {
                    for t in &mut left {
                        t.coeff = Expr::binary(B::Div, t.coeff.clone(), right[0].coeff.clone());
                    }
                } else {
                    for mut t in right {
                        if *op == B::Sub {
                            t.coeff = neg(t.coeff);
                        }
                        insert(&mut left, t);
                    }
                }
                Ok(left)
            }
            E::Var(_) | E::IntLit(_) | E::FloatLit(_) | E::ComplexLit(_) | E::ParamRef(_) => {
                let ty = self.ty(e, &self.vars)?;
                let value = Expr::new(e.kind.clone());
                let c = match ty {
                    Ty::Int => Expr::unary(U::FloatToComplex, Expr::unary(U::IntToFloat, value)),
                    Ty::Float => Expr::unary(U::FloatToComplex, value),
                    Ty::Complex => value,
                    _ => return Err("expected numeric coefficient".into()),
                };
                Ok(vec![self.term(c, None)])
            }
            _ => Err(format!("unsupported polynomial operand {:?}", e.kind).into()),
        }
    }
    fn unary(&self, op: U, x: &Expr) -> Result<Terms> {
        let mut ts = self.scalar(x)?;
        match op {
            U::IntToFloat | U::FloatToComplex => {}
            U::Neg => {
                for t in &mut ts {
                    t.coeff = neg(t.coeff.clone());
                }
            }
            U::Conj => ts.iter_mut().for_each(conjugate),
            U::Re | U::Im => {
                let mut out = vec![];
                for mut t in ts {
                    let mut other = t.clone();
                    conjugate(&mut other);
                    let (a, b) = if op == U::Re {
                        (complex(0.5, 0.), complex(0.5, 0.))
                    } else {
                        (complex(0., -0.5), complex(0., 0.5))
                    };
                    t.coeff = mul(a, t.coeff);
                    other.coeff = mul(b, other.coeff);
                    insert(&mut out, t);
                    insert(&mut out, other);
                }
                return Ok(out);
            }
            U::ExpI | U::Cos | U::Sin => {
                affine(&ts).map_err(|err| err.with_fallback_span(x.span))?;
                let x = phase_expr(x);
                let (a, b) = match op {
                    U::ExpI => return Ok(vec![self.term(complex(1., 0.), Some(x.clone()))]),
                    U::Cos => (complex(0.5, 0.), complex(0.5, 0.)),
                    _ => (complex(0., -0.5), complex(0., 0.5)),
                };
                return Ok(vec![
                    self.term(a, Some(x.clone())),
                    self.term(b, Some(neg(x))),
                ]);
            }
            U::Exp => {
                if self.ty(x, &self.vars)? != Ty::Complex {
                    return Err("real exponential in summation variable is unbounded; use exp(i * phase), cos(phase), or sin(phase)".into());
                }
                affine(&ts).map_err(|err| err.with_fallback_span(x.span))?;
                let mut coeff = complex(1., 0.);
                let mut phase = None;
                for t in ts {
                    if let Some(axis) = t.powers.iter().position(|p| *p == 1) {
                        if self.components(&t.coeff).0 {
                            return Err(
                                "exponential real part must not depend on summation variable"
                                    .into(),
                            );
                        }
                        let k = Expr::new(E::LatticeCoord {
                            var: self.var.into(),
                            axis,
                        });
                        phase = combine(
                            phase,
                            Some(mul(
                                Expr::unary(U::Im, t.coeff),
                                Expr::unary(U::IntToFloat, k),
                            )),
                        );
                    } else {
                        coeff = Expr::unary(U::Exp, t.coeff);
                    }
                }
                return Ok(vec![self.term(coeff, phase)]);
            }
            _ => {
                return Err(format!("unsupported {op:?} depending on summation variable").into());
            }
        }
        Ok(ts)
    }

    // Which components can be nonzero? Inspect hoisted definitions only for
    // this proof, never substitute them into the runtime expression.
    fn components(&self, x: &Expr) -> (bool, bool) {
        match &x.kind {
            E::ComplexLit(z) => (z.re != 0., z.im != 0.),
            E::Unary(U::FloatToComplex, _) => (true, false),
            E::Unary(U::Neg | U::Conj, a) => self.components(a),
            E::Var(v) => self
                .hoisted
                .iter()
                .find(|(n, ..)| n == v)
                .map_or((true, true), |(_, e, _)| self.components(e)),
            E::Binary(op, a, b) => {
                // Both subtraction in a hoisted definition and the normalized
                // sum a + (-b) can cancel the real part of a - conj(a).
                let subtrahend = match (op, &b.kind) {
                    (B::Sub, _) => Some(b),
                    (B::Add, E::Unary(U::Neg, inner)) => Some(inner),
                    _ => None,
                };
                if let Some(rhs) = subtrahend {
                    if a == rhs {
                        return (false, false);
                    }
                    if matches!(&rhs.kind, E::Unary(U::Conj, inner) if inner == a)
                        || matches!(&a.kind, E::Unary(U::Conj, inner) if inner == rhs)
                    {
                        return (false, true);
                    }
                }
                let (ar, ai) = self.components(a);
                let (br, bi) = self.components(b);
                match op {
                    B::Add | B::Sub => (ar || br, ai || bi),
                    B::Mul | B::Div => (ar && br || ai && bi, ar && bi || ai && br),
                    _ => (true, true),
                }
            }
            _ => (true, true),
        }
    }
}

// Keep invariant vectors intact so no coordinate projection is needed.
struct VectorTerm {
    scale: Expr,
    powers: Vec<usize>,
    vector: Expr,
}
fn real_terms(ts: Terms) -> Result<Vec<(Expr, Vec<usize>)>> {
    ts.into_iter()
        .map(|t| {
            if t.phase.is_some() {
                return Err("vector elements and scales must be real polynomials".into());
            }
            Ok((Expr::unary(U::Re, t.coeff), t.powers))
        })
        .collect()
}
impl Normalizer<'_> {
    fn vector(&self, e: &Expr) -> Result<Vec<VectorTerm>> {
        self.vector_inner(e)
            .map_err(|err| err.with_fallback_span(e.span))
    }
    fn vector_inner(&self, e: &Expr) -> Result<Vec<VectorTerm>> {
        match &e.kind {
            E::Var(_) => Ok(vec![VectorTerm {
                scale: Expr::float(1.),
                powers: vec![0; self.dim],
                vector: Expr::new(e.kind.clone()),
            }]),
            E::IndexToVecR(_) => {
                let l = self.program.lattice(self.lattice);
                Ok((0..self.dim)
                    .map(|j| VectorTerm {
                        scale: Expr::float(1.),
                        powers: self.unit(j),
                        vector: Expr::new(E::VecLit {
                            space: l.space,
                            elements: (0..self.dim)
                                .map(|i| Expr::float(l.lattice.basis().get(i, j).to_f64()))
                                .collect(),
                        }),
                    })
                    .collect())
            }
            E::VecLit { space, elements } => {
                let mut out = vec![];
                for (i, x) in elements.iter().enumerate() {
                    let mut unit = vec![Expr::float(0.); elements.len()];
                    unit[i] = Expr::float(1.);
                    let vector = Expr::new(E::VecLit {
                        space: *space,
                        elements: unit,
                    });
                    for (scale, powers) in real_terms(self.scalar(x)?)? {
                        out.push(VectorTerm {
                            scale,
                            powers,
                            vector: vector.clone(),
                        });
                    }
                }
                Ok(out)
            }
            E::Unary(U::Neg, x) => {
                let mut ts = self.vector(x)?;
                for t in &mut ts {
                    t.scale = neg(t.scale.clone());
                }
                Ok(ts)
            }
            E::Binary(op @ (B::VecAdd | B::VecSub), a, b) => {
                let mut out = self.vector(a)?;
                for mut t in self.vector(b)? {
                    if *op == B::VecSub {
                        t.scale = neg(t.scale);
                    }
                    out.push(t);
                }
                Ok(out)
            }
            E::Binary(B::VecScale, a, b) => {
                let scalars = real_terms(self.scalar(a)?)?;
                let mut out = vec![];
                for t in self.vector(b)? {
                    for (scale, powers) in &scalars {
                        out.push(VectorTerm {
                            scale: mul(scale.clone(), t.scale.clone()),
                            powers: product(powers, &t.powers)?,
                            vector: t.vector.clone(),
                        });
                    }
                }
                Ok(out)
            }
            _ => Err("expected polynomial vector in summation variable".into()),
        }
    }
    fn dot(&self, a: &Expr, b: &Expr) -> Result<Terms> {
        let left = self.vector(a)?;
        let right = self.vector(b)?;
        let mut out = vec![];
        for x in left {
            for y in &right {
                let dot = if let (E::VecLit { space, elements: u }, E::VecLit { elements: v, .. }) =
                    (&x.vector.kind, &y.vector.kind)
                {
                    let gram = self.program.space(*space).space.gram();
                    let mut value = 0.;
                    for (i, r) in u.iter().enumerate() {
                        for (j, s) in v.iter().enumerate() {
                            // Only basis columns and unit vectors are constructed above.
                            if let (E::FloatLit(r), E::FloatLit(s)) = (&r.kind, &s.kind) {
                                value += r * gram.get(i, j).to_f64() * s;
                            }
                        }
                    }
                    Expr::float(value)
                } else {
                    Expr::binary(B::Dot, x.vector.clone(), y.vector.clone())
                };
                let c = mul(mul(x.scale.clone(), y.scale.clone()), dot);
                insert(
                    &mut out,
                    OscillatoryTerm {
                        coeff: Expr::unary(U::FloatToComplex, c),
                        powers: product(&x.powers, &y.powers)?,
                        phase: None,
                    },
                );
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use toric_geom::{AmbientSpace, Lattice};

    #[test]
    fn phase_and_divisor_errors_use_argument_spans() {
        let mut program = Program::new();
        let space = program.add_space("R", AmbientSpace::euclidean(1));
        let lattice =
            program.add_lattice("Z", space, Lattice::standard(AmbientSpace::euclidean(1)));
        let k = Expr::new(E::LatticeCoord {
            var: "k".into(),
            axis: 0,
        });
        let square = Expr::binary(B::Mul, k.clone(), k.clone());
        let mut phase = Expr::binary(
            B::Mul,
            complex(0., 1.),
            Expr::unary(U::FloatToComplex, Expr::unary(U::IntToFloat, square)),
        );
        phase.span = Span::new(5, 21);
        let mut divisor = Expr::unary(U::IntToFloat, k);
        divisor.span = Span::new(6, 14);
        for (span, ty, mut body) in [
            (phase.span, Ty::Complex, Expr::unary(U::Exp, phase)),
            (
                divisor.span,
                Ty::Float,
                Expr::binary(B::Div, Expr::float(1.), divisor),
            ),
        ] {
            body.span = Span::new(1, 24);
            let err = normalize_oscillatory(&program, "k", lattice, &body, ty, &HashMap::new())
                .unwrap_err();
            assert_eq!(err.span, span);
        }
    }

    #[test]
    fn hoists_field_inner_product_and_lattice_invariant_with_their_scalar_types() {
        let mut program = Program::new();
        let space = program.add_space("R", AmbientSpace::euclidean(1));
        let lattice =
            program.add_lattice("Z", space, Lattice::standard(AmbientSpace::euclidean(1)));
        let field = Ty::Bandlimited {
            poly: PolyExpr::Empty(space),
            lattice,
            window: PolyExpr::Universe(space),
        };
        let vars = HashMap::from([("f".into(), field)]);
        let inner = Expr::new(E::BandlimitedInner {
            lhs: Box::new(Expr::var("f")),
            rhs: Box::new(Expr::var("f")),
        });
        let radius = Expr::new(E::LatticeInvariant {
            op: LatticeInvariantOp::PackingRadius,
            lattice,
        });
        let k = Expr::unary(
            U::IntToFloat,
            Expr::new(E::LatticeCoord {
                var: "k".into(),
                axis: 0,
            }),
        );
        let body = mul(
            inner.clone(),
            Expr::unary(U::FloatToComplex, mul(k, radius.clone())),
        );
        let plan =
            normalize_oscillatory(&program, "k", lattice, &body, Ty::Complex, &vars).unwrap();
        assert_eq!(plan.hoisted.len(), 2);
        for ((name, value, ty), (expected, expected_ty)) in plan
            .hoisted
            .iter()
            .zip([(inner, Ty::Complex), (radius, Ty::Float)])
        {
            assert_eq!(value, &expected);
            assert_eq!(ty, &expected_ty);
            assert!(contains_free_var(&plan.terms[0].coeff, name));
        }
    }

    #[test]
    fn hoists_kernels_once_in_source_order_before_cosine_expansion() {
        let mut program = Program::new();
        let space = program.add_space("R", AmbientSpace::euclidean(1));
        let lattice =
            program.add_lattice("Z", space, Lattice::standard(AmbientSpace::euclidean(1)));
        let poly = PolyExpr::Empty(space);
        let arg = Box::new(Expr::new(E::VecLit {
            space,
            elements: vec![Expr::float(0.)],
        }));
        let intrinsic = Expr::new(E::HausdorffFourierEval {
            poly: poly.clone(),
            arg: arg.clone(),
            inverse: true,
        });
        let ambient = Expr::new(E::FourierEval {
            poly,
            arg,
            inverse: false,
        });
        let theta = Expr::unary(
            U::IntToFloat,
            Expr::new(E::LatticeCoord {
                var: "k".into(),
                axis: 0,
            }),
        );
        let cosine = Expr::unary(U::FloatToComplex, Expr::unary(U::Cos, theta));
        let body = mul(mul(intrinsic.clone(), cosine), ambient.clone());
        let plan =
            normalize_oscillatory(&program, "k", lattice, &body, Ty::Complex, &HashMap::new())
                .unwrap();
        assert_eq!(plan.terms.len(), 2);
        assert_eq!(plan.hoisted.len(), 2);
        for ((name, value, ty), expected) in plan.hoisted.iter().zip([intrinsic, ambient]) {
            assert_eq!(value, &expected);
            assert_eq!(ty, &Ty::Complex);
            assert!(
                plan.terms
                    .iter()
                    .all(|term| contains_free_var(&term.coeff, name))
            );
        }
    }

    #[test]
    fn hoists_outer_coset_lookup_and_character() {
        let mut program = Program::new();
        let space = program.add_space("R", AmbientSpace::euclidean(1));
        let lattice =
            program.add_lattice("Z", space, Lattice::standard(AmbientSpace::euclidean(1)));
        let coset = program.add_coset("C", lattice, lattice);
        let vars = HashMap::from([
            (
                "taps".into(),
                Ty::CosetTable {
                    coset,
                    elem: Box::new(Ty::Complex),
                },
            ),
            ("g".into(), Ty::Coset(coset)),
            ("gamma".into(), Ty::Coset(coset)),
        ]);
        let lookup = Expr::new(E::CosetIndex {
            table: Box::new(Expr::var("taps")),
            index: Box::new(Expr::var("g")),
        });
        let character = Expr::new(E::CosetCharacter {
            primal: Box::new(Expr::var("g")),
            dual: Box::new(Expr::var("gamma")),
            inverse: false,
        });
        let x = Expr::new(E::LatticeCoord {
            var: "x".into(),
            axis: 0,
        });
        let weight = Expr::unary(U::FloatToComplex, Expr::unary(U::IntToFloat, x));
        let body = mul(mul(lookup.clone(), weight), character.clone());
        let plan =
            normalize_oscillatory(&program, "x", lattice, &body, Ty::Complex, &vars).unwrap();
        assert_eq!(plan.hoisted.len(), 2);
        for ((name, value, ty), expected) in plan.hoisted.iter().zip([lookup, character]) {
            assert_eq!(value, &expected);
            assert_eq!(ty, &Ty::Complex);
            assert!(contains_free_var(&plan.terms[0].coeff, name));
        }
    }

    #[test]
    fn shifts_in_outer_domains_remain_free_under_shadowing() {
        let dom = DomExpr::ShiftCoset {
            dom: Box::new(DomExpr::PolyAtLattice {
                poly: PolyExpr::ShiftCoset {
                    poly: Box::new(PolyExpr::Empty(SpaceId(0))),
                    var: "h".into(),
                    sign: -1,
                },
                lattice: LatticeId(0),
            }),
            var: "g".into(),
            sign: 1,
        };
        let sum = Expr::new(E::Sum {
            var: "g".into(),
            dom,
            body: Box::new(Expr::int(1)),
        });
        assert!(contains_free_var(&sum, "g"));
        assert!(contains_free_var(&sum, "h"));
        assert!(!contains_free_var(&sum, "x"));
    }
}
