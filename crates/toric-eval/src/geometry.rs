use super::{
    AffExpr, CachedMorphism, DiscreteBrion, Dom, DomExpr, EvalError, EvalResult, Evaluator,
    LatticeId, NncPoly, ParamAff, ParamConstraint, ParamDecl, Params, PolyExpr, PolyFourier, Rat,
    RatVec, affine, invalid, param, parameters,
};
use std::{cell::OnceCell, rc::Rc};
use toric_geom::{CosetGroup, HalfSpace, Morphism, PresburgerExpr, PresburgerPred};
use toric_ir::{CosetId, Program};

// A promoted fiber point usually changes on each iteration, independently
// of the morphism whose graph is being sliced.
fn relevant_params(expr: &AffExpr, params: &Params) -> Params {
    params
        .iter()
        .filter(|(name, _)| expr.mentions_param(name))
        .map(|(name, &value)| (name.clone(), value))
        .collect()
}

pub(super) fn coset_group(program: &Program, id: CosetId) -> EvalResult<CosetGroup> {
    let def = program.coset(id);
    Ok(CosetGroup::new(
        program.lattice(def.superlattice).lattice.clone(),
        program.lattice(def.sublattice).lattice.clone(),
    )?)
}

fn callee_params(
    decls: &[ParamDecl],
    constraints: &[ParamConstraint],
    args: &[ParamAff],
    params: &Params,
) -> EvalResult<Params> {
    let values = args
        .iter()
        .map(|p| affine(p, params))
        .collect::<EvalResult<Vec<_>>>()?;
    parameters(decls, constraints, &values)
}

fn child_depth(depth: usize) -> EvalResult<usize> {
    if depth > 256 {
        return Err(invalid("recursive domain or morphism definition"));
    }
    Ok(depth + 1)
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
                let args = callee_params(&def.params, &def.param_constraints, param_args, params)?;
                self.resolve_poly(&def.expr, &args)?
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
    pub(super) fn cached_morphism(
        &self,
        expr: &AffExpr,
        params: &Params,
    ) -> EvalResult<Rc<CachedMorphism>> {
        Ok(self.resolve_geometry(Step::Aff(expr, 0), params)?.entry())
    }

    fn find_morphism(&self, expr: &AffExpr, key: &Params) -> Option<Rc<CachedMorphism>> {
        self.morphism_cache
            .borrow()
            .iter()
            .find(|c| &c.expr == expr && &c.params == key)
            .cloned()
    }

    pub(super) fn resolve_dom(
        &self,
        expr: &DomExpr,
        params: &Params,
    ) -> EvalResult<(LatticeId, Dom)> {
        Ok(self.resolve_geometry(Step::Dom(expr, 0), params)?.domain())
    }

    // Domains and morphisms can refer to one another. Visit operands in order
    // and build their parent last, without growing the native stack at each edge.
    fn resolve_geometry<'a>(&'a self, root: Step<'a>, params: &Params) -> EvalResult<Operands> {
        use Step::{Aff, Dom, FinishAff, FinishDom, LeaveScope};
        use toric_ir::{AffExpr as A, DomExpr as D};
        let mut work = vec![root];
        let mut scopes = Vec::new();
        let mut values = Operands::default();
        while let Some(step) = work.pop() {
            let args = scopes.last().unwrap_or(params);
            match step {
                LeaveScope => {
                    scopes.pop();
                }
                FinishDom(expr) => {
                    let d = self.build_domain(expr, args, &mut values)?;
                    values.domains.push(d);
                }
                FinishAff(expr, key) => {
                    let entry = Rc::new(CachedMorphism {
                        expr: expr.clone(),
                        params: key,
                        morphism: values.build_morphism(expr, args)?,
                        outputs: OnceCell::new(),
                    });
                    self.morphism_cache.borrow_mut().push(Rc::clone(&entry));
                    values.morphisms.push(entry);
                }
                Dom(expr, depth) => {
                    let next = child_depth(depth)?;
                    if let D::Ref { id, param_args } = expr {
                        let Some(def) = self.program.doms.get(id.0) else {
                            return Err(invalid("unknown domain"));
                        };
                        scopes.push(callee_params(
                            &def.params,
                            &def.param_constraints,
                            param_args,
                            args,
                        )?);
                        work.extend([LeaveScope, Dom(&def.expr, next)]);
                        continue;
                    }
                    work.push(FinishDom(expr));
                    domain_operands(expr, next, &mut work);
                }
                Aff(expr, depth) => {
                    let key = relevant_params(expr, args);
                    if let Some(entry) = self.find_morphism(expr, &key) {
                        values.morphisms.push(entry);
                        continue;
                    }
                    let next = child_depth(depth)?;
                    work.push(FinishAff(expr, key));
                    match expr {
                        A::Ref { id, param_args } => {
                            let Some(def) = self.program.affs.get(id.0) else {
                                return Err(invalid("unknown morphism"));
                            };
                            scopes.push(callee_params(
                                &def.params,
                                &def.param_constraints,
                                param_args,
                                args,
                            )?);
                            work.extend([
                                LeaveScope,
                                Aff(&def.expr, next),
                                Dom(&def.target, next),
                                Dom(&def.source, next),
                            ]);
                        }
                        A::Identity(dom) => work.push(Dom(dom, next)),
                        A::QuasiAffine { source, target, .. } => {
                            work.extend([Dom(target, next), Dom(source, next)]);
                        }
                        A::Piecewise {
                            source,
                            target,
                            arms,
                        } => {
                            for (d, a) in arms.iter().rev() {
                                work.extend([Aff(a, next), Dom(d, next)]);
                            }
                            work.extend([Dom(target, next), Dom(source, next)]);
                        }
                        A::Then(a, b) => work.extend([Aff(b, next), Aff(a, next)]),
                        A::Inverse(a) | A::OntoImage(a) => work.push(Aff(a, next)),
                        A::Restrict {
                            aff,
                            subdomain: dom,
                        }
                        | A::WithTarget { aff, target: dom } => {
                            work.extend([Dom(dom, next), Aff(aff, next)]);
                        }
                    }
                }
            }
        }
        Ok(values)
    }

    fn build_domain(
        &self,
        expr: &DomExpr,
        params: &Params,
        values: &mut Operands,
    ) -> EvalResult<(LatticeId, Dom)> {
        use DomExpr::*;
        Ok(match expr {
            Ref { .. } => unreachable!("references evaluate their definition directly"),
            ShiftCoset { var, .. } => {
                return Err(invalid(&format!("unbound coset shift `{var}`")));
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
            Sublattice { sublattice, .. } => {
                let (_, d) = values.domain();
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
            Intersect(..) | Union(..) | Subtract(..) => {
                let (_, rhs) = values.domain();
                let (lattice, lhs) = values.domain();
                let d = match expr {
                    Intersect(..) => lhs.intersect(&rhs)?,
                    Union(..) => lhs.union(&rhs)?,
                    _ => lhs.subtract(&rhs)?,
                };
                (lattice, d)
            }
            Translate { shift, .. } => {
                let (lattice, d) = values.domain();
                (lattice, d.translate(shift)?)
            }
            Image { aff, .. } => {
                let (_, target) = self.program.aff_lattices(aff);
                (target, values.morphism().image_of(&values.domain().1)?)
            }
            Preimage { aff, .. } => {
                let (source, _) = self.program.aff_lattices(aff);
                (source, values.morphism().preimage(&values.domain().1)?)
            }
            Fiber { aff, point } => {
                let m = values.morphism();
                let (source_lattice, _) = self.program.aff_lattices(aff);
                (source_lattice, fiber_domain(&m, point, params)?)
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

fn fiber_domain(m: &Morphism, point: &[ParamAff], params: &Params) -> EvalResult<Dom> {
    if point.len() != m.target().dim() {
        return Err(invalid("fiber point dimension mismatch"));
    }
    let coords: Vec<i64> = point
        .iter()
        .map(|p| affine(p, params))
        .collect::<EvalResult<_>>()?;
    let target = m.target().raw_coords();
    let y = isl::Point::new(
        target.set_space(),
        1,
        m.ctx().int_vec(coords.iter().copied()),
    );
    let singleton = isl::UnionSet::from_point(y)?.as_set()?;
    let fiber = m.graph().clone().intersect_range(singleton)?.domain()?;
    // A known preimage proves target membership by construction.
    // Otherwise distinguish holes from out-of-bounds points.
    if super::singleton_point(&fiber).is_none() {
        let ambient_y = m
            .target()
            .lattice()
            .to_ambient_coords(&RatVec::from_ints(&coords))?;
        if !m.target().contains_point(&ambient_y)? {
            return Err(EvalError::OutOfBounds(coords));
        }
    }
    Ok(Dom::from_lattice_coords(
        m.source().lattice().clone(),
        Vec::new(),
        fiber,
    )?)
}

enum Step<'a> {
    Dom(&'a DomExpr, usize),
    Aff(&'a AffExpr, usize),
    FinishDom(&'a DomExpr),
    FinishAff(&'a AffExpr, Params),
    LeaveScope,
}

fn domain_operands<'a>(expr: &'a DomExpr, depth: usize, work: &mut Vec<Step<'a>>) {
    use DomExpr as D;
    use Step::{Aff, Dom};
    match expr {
        D::Intersect(a, b) | D::Union(a, b) | D::Subtract(a, b) => {
            work.extend([Dom(b, depth), Dom(a, depth)]);
        }
        D::Sublattice { dom, .. } | D::Translate { dom, .. } => work.push(Dom(dom, depth)),
        D::Image { aff, dom } | D::Preimage { aff, dom } => {
            work.extend([Dom(dom, depth), Aff(aff, depth)]);
        }
        D::Fiber { aff, .. } => work.push(Aff(aff, depth)),
        _ => {}
    }
}

// Each completed expression leaves exactly one value on its corresponding stack.
#[derive(Default)]
struct Operands {
    domains: Vec<(LatticeId, Dom)>,
    morphisms: Vec<Rc<CachedMorphism>>,
}

impl Operands {
    fn domain(&mut self) -> (LatticeId, Dom) {
        self.domains.pop().expect("resolved domain operand")
    }

    fn entry(&mut self) -> Rc<CachedMorphism> {
        self.morphisms.pop().expect("resolved morphism operand")
    }

    fn morphism(&mut self) -> Morphism {
        self.entry().morphism.clone()
    }

    fn endpoints(&mut self) -> (Dom, Dom) {
        let (_, target) = self.domain();
        (self.domain().1, target)
    }

    fn build_morphism(&mut self, expr: &AffExpr, params: &Params) -> EvalResult<Morphism> {
        use AffExpr::*;
        Ok(match expr {
            Ref { .. } => {
                let (src, dst) = self.endpoints();
                let m = self.morphism();
                if !m.source().is_equal(&src)? {
                    return Err(invalid("morphism source does not match declaration"));
                }
                m.with_target(dst)?
            }
            Identity(_) => Morphism::identity(&self.domain().1)?,
            QuasiAffine { outputs, mode, .. } => {
                let (src, dst) = self.endpoints();
                let mut concrete = outputs.clone();
                for output in &mut concrete {
                    specialize_expr(output, params)?;
                }
                Morphism::from_quasi_affine(src, dst, &concrete, *mode)?
            }
            Piecewise { arms, .. } => {
                let mut resolved = Vec::with_capacity(arms.len());
                for _ in arms {
                    resolved.push((self.domain().1, self.morphism()));
                }
                resolved.reverse();
                let (src, dst) = self.endpoints();
                Morphism::piecewise(src, dst, &resolved)?
            }
            Then(..) => {
                let second = self.morphism();
                self.morphism().then(&second)?
            }
            Inverse(_) => self.morphism().inverse()?,
            Restrict { .. } => self.morphism().restrict(&self.domain().1)?,
            OntoImage(_) => self.morphism().onto_image()?,
            WithTarget { .. } => self.morphism().with_target(self.domain().1)?,
        })
    }
}
