use super::{
    DiscreteBrion, Dom, DomExpr, EvalResult, Evaluator, LatticeId, NncPoly, Params, PolyExpr,
    PolyFourier, Rat, RatVec, affine, param, parameters,
};
use poly_geom::{CosetGroup, HalfSpace, PresburgerExpr, PresburgerPred};
use poly_ir::{CosetId, Program};

pub(super) fn coset_group(program: &Program, id: CosetId) -> EvalResult<CosetGroup> {
    let def = program.coset(id);
    Ok(CosetGroup::new(
        program.lattice(def.superlattice).lattice.clone(),
        program.lattice(def.sublattice).lattice.clone(),
    )?)
}

fn specialize_expr(expr: &mut PresburgerExpr, params: &Params) -> EvalResult<()> {
    use PresburgerExpr::*;
    match expr {
        Param(name) => *expr = Const(Rat::from_int(param(params, name)?)),
        Neg(a) | Scale(_, a) | Div(a, _) | Mod(a, _) => specialize_expr(a, params)?,
        Add(a, b) | Sub(a, b) => {
            specialize_expr(a, params)?;
            specialize_expr(b, params)?;
        }
        Const(_) | Coord(_) => {}
    }
    Ok(())
}
fn specialize_pred(pred: &mut PresburgerPred, params: &Params) -> EvalResult<()> {
    use PresburgerPred::*;
    match pred {
        Compare { lhs, rhs, .. } | NotEqual(lhs, rhs) => {
            specialize_expr(lhs, params)?;
            specialize_expr(rhs, params)?;
        }
        And(a, b) | Or(a, b) => {
            specialize_pred(a, params)?;
            specialize_pred(b, params)?;
        }
        Not(p) => specialize_pred(p, params)?,
        True | False => {}
    }
    Ok(())
}

impl Evaluator<'_> {
    pub(super) fn resolve_coset(&self, id: CosetId) -> EvalResult<CosetGroup> {
        coset_group(self.program, id)
    }
    pub(super) fn resolve_poly(&self, expr: &PolyExpr, params: &Params) -> EvalResult<NncPoly> {
        use PolyExpr::*;
        let space = |id| self.program.space(id).space.clone();
        let resolve = |e| self.resolve_poly(e, params);
        Ok(match expr {
            ShiftCoset { var, .. } => {
                return Err(super::invalid(&format!("unbound coset shift `{var}`")));
            }
            Ref { id, param_args } => {
                let def = self.program.poly(*id);
                let values = param_args
                    .iter()
                    .map(|p| affine(p, params))
                    .collect::<EvalResult<Vec<_>>>()?;
                self.resolve_poly(&def.expr, &parameters(&def.params, &values)?)?
            }
            Universe(s) => NncPoly::universe(self.ctx, space(*s)),
            Empty(s) => NncPoly::empty(self.ctx, space(*s)),
            HalfSpaces {
                space: s,
                param_names,
                halfspaces,
            } => {
                let p = RatVec::from_ints(
                    &param_names
                        .iter()
                        .map(|n| param(params, n))
                        .collect::<EvalResult<Vec<_>>>()?,
                );
                let hs = halfspaces
                    .iter()
                    .map(|h| {
                        Ok(HalfSpace::new(
                            h.var_coeffs.clone(),
                            h.rel,
                            &h.rhs + &h.param_coeffs.dot(&p)?,
                        ))
                    })
                    .collect::<EvalResult<Vec<_>>>()?;
                NncPoly::from_halfspaces(self.ctx, space(*s), &hs)?
            }
            Vertices { space: s, vertices } => {
                NncPoly::from_vertices(self.ctx, space(*s), vertices)?
            }
            BoxClosed { space: s, bounds } => NncPoly::box_closed(self.ctx, space(*s), bounds)?,
            BoxHalfOpen { space: s, bounds } => {
                NncPoly::box_half_open(self.ctx, space(*s), bounds)?
            }
            ParamBox {
                space: s,
                bounds,
                half_open,
            } => {
                let bounds = bounds
                    .iter()
                    .map(|(l, h)| {
                        Ok((
                            Rat::from_int(affine(l, params)?),
                            Rat::from_int(affine(h, params)?),
                        ))
                    })
                    .collect::<EvalResult<Vec<_>>>()?;
                if *half_open {
                    NncPoly::box_half_open(self.ctx, space(*s), &bounds)?
                } else {
                    NncPoly::box_closed(self.ctx, space(*s), &bounds)?
                }
            }
            Voronoi(l) => self.program.lattice(*l).lattice.voronoi_cell(self.ctx)?,
            Interior(p) => resolve(p)?.interior()?,
            RelInt(p) => resolve(p)?.rel_int()?,
            Closure(p) => resolve(p)?.closure()?,
            Boundary(p) => resolve(p)?.boundary()?,
            ConvexHull(p) => resolve(p)?.convex_hull()?,
            Polar(p) => resolve(p)?.polar()?,
            Complement(p) => resolve(p)?.complement()?,
            Intersect(a, b) => resolve(a)?.intersect(&resolve(b)?)?,
            Union(a, b) => resolve(a)?.union(&resolve(b)?)?,
            Subtract(a, b) => resolve(a)?.subtract(&resolve(b)?)?,
            Translate { poly, shift } => resolve(poly)?.translate(shift)?,
            Scale { poly, factor } => resolve(poly)?.scale(factor)?,
            DilateParam { poly, param: n } => {
                resolve(poly)?.scale(&Rat::from_int(param(params, n)?))?
            }
            MinkowskiSum(a, b) => resolve(a)?.minkowski_sum(&resolve(b)?)?,
            MinkowskiDiff(a, b) => resolve(a)?.minkowski_diff(&resolve(b)?)?,
        })
    }
    pub(super) fn resolve_dom(
        &self,
        expr: &DomExpr,
        params: &Params,
    ) -> EvalResult<(LatticeId, Dom)> {
        use DomExpr::*;
        let resolve = |e| self.resolve_dom(e, params);
        Ok(match expr {
            ShiftCoset { var, .. } => {
                return Err(super::invalid(&format!("unbound coset shift `{var}`")));
            }
            Ref { id, param_args } => {
                let def = self.program.dom(*id);
                let values = param_args
                    .iter()
                    .map(|p| affine(p, params))
                    .collect::<EvalResult<Vec<_>>>()?;
                self.resolve_dom(&def.expr, &parameters(&def.params, &values)?)?
            }
            Presburger { lattice, pred, .. } => {
                let mut concrete = pred.clone();
                specialize_pred(&mut concrete, params)?;
                (
                    *lattice,
                    Dom::from_presburger(
                        self.ctx,
                        self.program.lattice(*lattice).lattice.clone(),
                        Vec::new(),
                        &concrete,
                    )?,
                )
            }
            Sublattice { dom, sublattice } => {
                let (_, d) = resolve(dom)?;
                (
                    *sublattice,
                    d.restrict_to_sublattice(&self.program.lattice(*sublattice).lattice)?,
                )
            }
            PolyAtLattice { poly, lattice } => (
                *lattice,
                self.resolve_poly(poly, params)?
                    .at(&self.program.lattice(*lattice).lattice)?,
            ),
            Empty(l) => (
                *l,
                Dom::empty(self.ctx, self.program.lattice(*l).lattice.clone()),
            ),
            Universe(l) => (
                *l,
                Dom::universe(self.ctx, self.program.lattice(*l).lattice.clone()),
            ),
            Intersect(a, b) => {
                let (l, d) = resolve(a)?;
                (l, d.intersect(&resolve(b)?.1)?)
            }
            Union(a, b) => {
                let (l, d) = resolve(a)?;
                (l, d.union(&resolve(b)?.1)?)
            }
            Subtract(a, b) => {
                let (l, d) = resolve(a)?;
                (l, d.subtract(&resolve(b)?.1)?)
            }
            Translate { dom, shift } => {
                let (l, d) = resolve(dom)?;
                (l, d.translate(shift)?)
            }
            Image { .. } | Preimage { .. } => {
                return Err(crate::invalid("morphism domain not yet implemented"));
            }
        })
    }
    pub(super) fn fourier(
        &mut self,
        expr: &PolyExpr,
        intrinsic: bool,
        params: &Params,
    ) -> EvalResult<&PolyFourier> {
        if let Some(i) = self
            .fourier_cache
            .iter()
            .position(|(e, mode, p, _)| e == expr && *mode == intrinsic && p == params)
        {
            return Ok(&self.fourier_cache[i].3);
        }
        let poly = self.resolve_poly(expr, params)?;
        let compiled = if intrinsic {
            PolyFourier::compile_hausdorff(&poly)?
        } else {
            PolyFourier::compile(&poly)?
        };
        self.fourier_cache
            .push((expr.clone(), intrinsic, params.clone(), compiled));
        Ok(&self.fourier_cache.last().unwrap().3)
    }
    pub(super) fn brion(&mut self, expr: &DomExpr, params: &Params) -> EvalResult<&DiscreteBrion> {
        if let Some(i) = self
            .brion_cache
            .iter()
            .position(|(e, p, _)| e == expr && p == params)
        {
            return Ok(&self.brion_cache[i].2);
        }
        let compiled = DiscreteBrion::compile(&self.resolve_dom(expr, params)?.1)?;
        self.brion_cache
            .push((expr.clone(), params.clone(), compiled));
        Ok(&self.brion_cache.last().unwrap().2)
    }
}
