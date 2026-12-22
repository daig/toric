use super::{
    BinaryOp, Binding, ClosedSumMode, Complex, Dom, DomExpr, Env, EvalResult, Evaluator, Expr,
    ExprKind, Params, Ty, UnaryOp, Value, bind, invalid, lookup, mismatch, param, points, scalar,
};
use isl::{PwQPolynomial, QPolynomial, SetDim};
use std::rc::Rc;
use toric_geom::{ConstraintRel, NncPoly, ParamHalfSpace, Rat, RatVec};
use toric_ir::{PolyExpr, PolyId, SpaceId};

pub(super) fn eval_poly(poly: &PwQPolynomial) -> EvalResult<isl::Val> {
    let space = poly
        .domain_space()
        .clone()
        .try_into_set()
        .expect("set domain");
    let point = isl::Set::universe(space)
        .sample_point()?
        .ok_or_else(|| invalid("missing parameter point"))?;
    Ok(poly.eval(&point)?)
}

impl Evaluator<'_> {
    pub(super) fn facet_sum(
        &mut self,
        poly: &PolyExpr,
        facet_poly: PolyId,
        normal_var: &str,
        body: &Expr,
        params: &Params,
        env: &Env,
    ) -> EvalResult<Value> {
        let p = self.resolve_poly(poly, params)?;
        let space = SpaceId(
            self.program
                .spaces
                .iter()
                .position(|s| &s.space == p.space())
                .ok_or_else(|| invalid("unknown ambient space"))?,
        );
        let mut acc = None;
        for (facet, coords) in p.oriented_facets()? {
            let arm_body = body.substitute_poly_ref(facet_poly, &facet_expr(&facet, space)?);
            let mut arm_env = env.clone();
            bind(&mut arm_env, normal_var, Value::VecR { space, coords });
            let val = self.eval(&arm_body, params, &arm_env)?;
            acc = Some(match acc {
                None => val,
                Some(sum) => scalar::binary(self.program, BinaryOp::Add, sum, val)?,
            });
        }
        if let Some(total) = acc {
            return Ok(total);
        }
        zero_ty(
            &self
                .facet_body_ty(space, facet_poly, normal_var, body, env)
                .ok_or_else(|| mismatch("empty facet reduction element type"))?,
        )
    }

    fn facet_body_ty(
        &self,
        space: SpaceId,
        facet_poly: PolyId,
        normal_var: &str,
        body: &Expr,
        env: &Env,
    ) -> Option<Ty> {
        let dim = self.program.space(space).space.dim();
        let mut inner = env.clone();
        bind(
            &mut inner,
            normal_var,
            Value::VecR {
                space,
                coords: vec![0.; dim],
            },
        );
        // Nested sums can use the facet as their domain. Only its space matters here.
        self.expr_ty(
            &body.substitute_poly_ref(facet_poly, &PolyExpr::Empty(space)),
            &inner,
        )
    }

    pub(super) fn sum(
        &mut self,
        var: &str,
        expr: &DomExpr,
        body: &Expr,
        params: &Params,
        env: &Env,
        closed: bool,
    ) -> EvalResult<Value> {
        let (lattice, dom) = self.resolve_dom(expr, params)?;
        if closed && self.closed_sum_mode == ClosedSumMode::DiscreteBrion {
            if !contains_oscillatory_ops(body)
                && let Some((weight, is_float)) = Self::polynomial(var, body, &dom, params, env)?
            {
                let sum = self.brion(expr, params)?.polynomial_sum(&weight)?;
                let value = eval_poly(&sum)?;
                if is_float {
                    return Ok(Value::Float(value.to_f64()));
                }
                return Ok(Value::Int(
                    value
                        .to_i64()
                        .ok_or_else(|| invalid("integer sum overflow"))?,
                ));
            }
            let mut inner = env.clone();
            bind(
                &mut inner,
                var,
                self.index_value(lattice, &vec![0; dom.dim()])?,
            );
            let ret_ty = self.expr_ty(body, &inner);
            let mut types = env
                .iter()
                .filter_map(|(name, binding)| Some((name.clone(), binding_ty(binding)?)))
                .collect::<std::collections::HashMap<_, _>>();
            types.extend(params.keys().map(|name| (name.clone(), Ty::Int)));
            types.insert(var.into(), Ty::Index(expr.clone()));
            if let Some(ty) = ret_ty
                && let Ok(plan) = toric_ir::analytic::normalize_oscillatory(
                    self.program,
                    var,
                    lattice,
                    body,
                    ty,
                    &types,
                )
            {
                let mut eval_env = env.clone();
                for (name, value, ty) in plan.hoisted {
                    let val = self.eval(&value, params, &eval_env)?;
                    eval_env.insert(name, Binding::Value(Rc::new(val), Some(Rc::new(ty))));
                }
                let mut total = Complex::ZERO;
                for term in plan.terms {
                    let coeff = self
                        .eval(&term.coeff, params, &eval_env)?
                        .promoted_complex()?;
                    let (origin, eta) = self.phase_cycles(
                        var,
                        lattice,
                        dom.dim(),
                        term.phase.as_ref(),
                        params,
                        &eval_env,
                    )?;
                    let cone = self.brion(expr, params)?.eval_monomial_exp_sum_eta(
                        &[],
                        &term.powers,
                        &eta,
                    )?;
                    total = total + coeff * Complex::exp_i(origin) * cone;
                }
                return Ok(if plan.ret_ty == Ty::Float {
                    Value::Float(total.re)
                } else {
                    Value::Complex(total)
                });
            }
        }
        self.enumerate_sum(var, lattice, &dom, body, params, env)
    }

    fn enumerate_sum(
        &mut self,
        var: &str,
        lattice: toric_ir::LatticeId,
        dom: &Dom,
        body: &Expr,
        params: &Params,
        env: &Env,
    ) -> EvalResult<Value> {
        let mut inner = env.clone();
        let mut total = None;
        for k in points(dom)? {
            bind(&mut inner, var, self.index_value(lattice, &k)?);
            let v = self.eval(body, params, &inner)?;
            total = Some(match total {
                Some(t) => scalar::binary(self.program, BinaryOp::Add, t, v)?,
                None => v,
            });
        }
        if let Some(v) = total {
            return Ok(v);
        }
        bind(
            &mut inner,
            var,
            self.index_value(lattice, &vec![0; dom.dim()])?,
        );
        zero_ty(
            &self
                .expr_ty(body, &inner)
                .ok_or_else(|| mismatch("empty reduction element type"))?,
        )
    }

    fn phase_cycles(
        &mut self,
        var: &str,
        lattice: toric_ir::LatticeId,
        dim: usize,
        phase: Option<&Expr>,
        params: &Params,
        eval_env: &Env,
    ) -> EvalResult<(f64, Vec<f64>)> {
        let mut eta = vec![0.0; dim];
        let mut origin = 0.0;
        if let Some(phase) = phase {
            let mut scratch = eval_env.clone();
            let mut k = vec![0; dim];
            bind(&mut scratch, var, self.index_value(lattice, &k)?);
            origin = self.eval(phase, params, &scratch)?.float()?;
            for (i, frequency) in eta.iter_mut().enumerate() {
                k[i] = 1;
                bind(&mut scratch, var, self.index_value(lattice, &k)?);
                *frequency =
                    (self.eval(phase, params, &scratch)?.float()? - origin) / std::f64::consts::TAU;
                k[i] = 0;
            }
        }
        Ok((origin, eta))
    }

    fn polynomial(
        var: &str,
        expr: &Expr,
        dom: &Dom,
        params: &Params,
        env: &Env,
    ) -> EvalResult<Option<(QPolynomial, bool)>> {
        use ExprKind::*;
        let space = dom.raw_coords().set_space();
        let constant = |v: i64| (QPolynomial::val_on_domain(space.clone(), v), false);
        let float_constant = |v: f64| -> EvalResult<(QPolynomial, bool)> {
            Ok((
                QPolynomial::val_on_domain(space.clone(), float_rat(v).to_isl_val(dom.ctx())?),
                true,
            ))
        };
        Ok(Some(match &expr.kind {
            IntLit(v) => constant(*v),
            FloatLit(v) if v.is_finite() => float_constant(*v)?,
            ParamRef(n) => constant(param(params, n)?),
            Var(n) => match lookup(env, n)? {
                Binding::Value(v, _) => match v.as_ref() {
                    Value::Int(v) => constant(*v),
                    Value::Float(v) if v.is_finite() => float_constant(*v)?,
                    _ => return Ok(None),
                },
                Binding::Rec(_) => return Ok(None),
            },
            LatticeCoord { var: n, axis } if n == var => {
                (QPolynomial::var_on_domain(space, SetDim::Set, *axis), false)
            }
            LatticeCoord { var: n, axis } => constant(super::lattice_coord(env, n, *axis)?),
            Unary(UnaryOp::NormSq, e) if matches!(&e.kind, Var(n) | IndexToVecR(n) if n == var) => {
                // Lattice coordinates k have squared length k^T (B^T G B) k.
                let gram = dom.lattice().gram()?;
                let coord = |i| QPolynomial::var_on_domain(space.clone(), SetDim::Set, i);
                let mut sum = QPolynomial::val_on_domain(space.clone(), 0);
                for i in 0..dom.dim() {
                    for j in 0..dom.dim() {
                        let coefficient = gram.get(i, j);
                        if !coefficient.is_zero() {
                            let c = QPolynomial::val_on_domain(
                                space.clone(),
                                coefficient.to_isl_val(dom.ctx())?,
                            );
                            sum = sum.add(c.mul(coord(i))?.mul(coord(j))?)?;
                        }
                    }
                }
                (sum, true)
            }
            Unary(UnaryOp::Neg | UnaryOp::IntToFloat, e) => {
                let Some((p, is_float)) = Self::polynomial(var, e, dom, params, env)? else {
                    return Ok(None);
                };
                if matches!(&expr.kind, Unary(UnaryOp::Neg, _)) {
                    (p.neg()?, is_float)
                } else {
                    (p, true)
                }
            }
            Binary(op @ (BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul), a, b) => {
                let (Some((a, a_float)), Some((b, b_float))) = (
                    Self::polynomial(var, a, dom, params, env)?,
                    Self::polynomial(var, b, dom, params, env)?,
                ) else {
                    return Ok(None);
                };
                if a_float != b_float {
                    return Ok(None);
                }
                (
                    match op {
                        BinaryOp::Add => a.add(b)?,
                        BinaryOp::Sub => a.sub(b)?,
                        _ => a.mul(b)?,
                    },
                    a_float,
                )
            }
            _ => return Ok(None),
        }))
    }

    fn coset_vec_ty(&self, id: toric_ir::CosetId) -> Ty {
        let space = self
            .program
            .lattice(self.program.coset(id).superlattice)
            .space;
        Ty::VecR {
            space,
            dim: self.program.space(space).space.dim(),
        }
    }
    fn poly_space(&self, poly: &PolyExpr) -> Option<SpaceId> {
        use PolyExpr::*;
        Some(match poly {
            Ref { id, .. } => self.program.polys.get(id.0)?.space,
            Voronoi(id) => self.program.lattices.get(id.0)?.space,
            Universe(space)
            | Empty(space)
            | HalfSpaces { space, .. }
            | Vertices { space, .. }
            | BoxClosed { space, .. }
            | BoxHalfOpen { space, .. }
            | ParamBox { space, .. } => *space,
            Interior(p)
            | RelInt(p)
            | Closure(p)
            | Boundary(p)
            | ConvexHull(p)
            | Polar(p)
            | Complement(p)
            | Intersect(p, _)
            | Union(p, _)
            | Subtract(p, _)
            | MinkowskiSum(p, _)
            | MinkowskiDiff(p, _)
            | ShiftCoset { poly: p, .. }
            | Translate { poly: p, .. }
            | Scale { poly: p, .. }
            | DilateParam { poly: p, .. } => self.poly_space(p)?,
        })
    }

    pub(super) fn expr_ty(&self, expr: &Expr, env: &Env) -> Option<Ty> {
        use ExprKind::*;
        Some(match &expr.kind {
            CosetLit { .. }
            | CosetZero(_)
            | CosetProject { .. }
            | CosetToVecR(_)
            | CosetFor { .. }
            | CosetRuntimeSum { .. }
            | CosetStaticSum { .. }
            | CosetIndex { .. }
            | IndexToVecR(_) => self.coordinate_ty(expr, env)?,
            CosetOrder(_)
            | IntLit(_)
            | ParamRef(_)
            | LatticeCoord { .. }
            | Card(_)
            | LatticeInvariant {
                op: toric_ir::LatticeInvariantOp::KissingNumber,
                ..
            }
            | PolyDim(_) => Ty::Int,
            FloatLit(_)
            | Vol(_)
            | HausdorffVol(_)
            | LatticeInvariant { .. }
            | VecCoord { .. }
            | LatticeDet(_)
            | Binary(BinaryOp::Dot, _, _) => Ty::Float,
            CosetCharacter { .. }
            | ComplexLit(_)
            | HausdorffFourierEval { .. }
            | FourierEval { .. }
            | BandlimitedInner { .. }
            | BandlimitedEval { .. } => Ty::Complex,
            VecLit { space, elements } => Ty::VecR {
                space: *space,
                dim: elements.len(),
            },
            Unary(..) | BoolLit(_) | Binary(..) => self.operator_ty(expr, env)?,
            If { then_br, .. } => self.expr_ty(then_br, env)?,
            Sum { body, .. } | ClosedSum { body, .. } | WithIndexParams { body, .. } => {
                self.expr_ty(body, env)?
            }
            FacetSum {
                poly,
                normal_var,
                facet_poly,
                body,
            } => self.facet_body_ty(self.poly_space(poly)?, *facet_poly, normal_var, body, env)?,
            Call { func, .. } => self.program.function(func)?.ret_ty.clone(),
            Var(n) => binding_ty(env.get(n)?)?,
            Let {
                name,
                ty,
                value,
                body,
            } => {
                let ty = ty.clone().or_else(|| self.expr_ty(value, env)).map(Rc::new);
                let mut inner = env.clone();
                let placeholder = Rc::new(Value::Tuple(vec![]));
                inner.insert(name.clone(), Binding::Value(placeholder, ty));
                self.expr_ty(body, &inner)?
            }
            Tuple(items) => Ty::Tuple(
                items
                    .iter()
                    .map(|e| self.expr_ty(e, env))
                    .collect::<Option<_>>()?,
            ),
            Assert(_) => Ty::Tuple(Vec::new()),
            TupleField(e, i) => {
                let Ty::Tuple(items) = self.expr_ty(e, env)? else {
                    return None;
                };
                items.get(*i)?.clone()
            }
            TableFor { .. }
            | TableMatch { .. }
            | RecTable { .. }
            | Pullback { .. }
            | PushAdd { .. }
            | Index { .. }
            | AffIndex { .. }
            | AffApply { .. } => self.table_ty(expr, env)?,
            LetParam { name, body, .. } => {
                let mut inner = env.clone();
                inner.remove(name);
                self.expr_ty(body, &inner)?
            }
            BandlimitedScale { .. }
            | BandlimitedAdd { .. }
            | BandlimitedResample { .. }
            | BandlimitedModulate { .. }
            | BandlimitedMake { .. }
            | BandlimitedSamples(_)
            | BandlimitedMulResample { .. } => self.field_ty(expr, env)?,
        })
    }

    fn coordinate_ty(&self, expr: &Expr, env: &Env) -> Option<Ty> {
        use ExprKind::*;
        Some(match &expr.kind {
            CosetLit { coset, .. } | CosetZero(coset) | CosetProject { coset, .. } => {
                Ty::Coset(*coset)
            }
            CosetToVecR(e) => {
                let Ty::Coset(id) = self.expr_ty(e, env)? else {
                    return None;
                };
                self.coset_vec_ty(id)
            }
            CosetFor { var, coset, body }
            | CosetRuntimeSum { var, coset, body }
            | CosetStaticSum { var, coset, body } => {
                let mut inner = env.clone();
                inner.insert(
                    var.clone(),
                    Binding::Value(
                        Rc::new(Value::Tuple(vec![])),
                        Some(Rc::new(Ty::Coset(*coset))),
                    ),
                );
                let ty = self.expr_ty(body, &inner)?;
                if matches!(expr.kind, CosetFor { .. }) {
                    Ty::CosetTable {
                        coset: *coset,
                        elem: Box::new(ty),
                    }
                } else {
                    ty
                }
            }
            CosetIndex { table, .. } => {
                let Ty::CosetTable { elem, .. } = self.expr_ty(table, env)? else {
                    return None;
                };
                *elem
            }
            IndexToVecR(n) => {
                if let Ty::Coset(id) = binding_ty(env.get(n)?)? {
                    return Some(self.coset_vec_ty(id));
                }
                let Binding::Value(v, _) = env.get(n)? else {
                    return None;
                };
                let Value::Index {
                    lattice,
                    ambient_coords,
                    ..
                } = v.as_ref()
                else {
                    return None;
                };
                Ty::VecR {
                    space: self.program.lattice(*lattice).space,
                    dim: ambient_coords.len(),
                }
            }
            _ => return None,
        })
    }

    fn operator_ty(&self, expr: &Expr, env: &Env) -> Option<Ty> {
        use ExprKind::*;
        Some(match &expr.kind {
            Unary(op, e) => match op {
                UnaryOp::ExpI | UnaryOp::FloatToComplex | UnaryOp::Conj => Ty::Complex,
                UnaryOp::IntToFloat
                | UnaryOp::Re
                | UnaryOp::Im
                | UnaryOp::Norm
                | UnaryOp::NormSq
                | UnaryOp::Sin
                | UnaryOp::Cos
                | UnaryOp::Sqrt => Ty::Float,
                UnaryOp::Not => Ty::Bool,
                _ => self.expr_ty(e, env)?,
            },
            BoolLit(_)
            | Binary(
                BinaryOp::Eq
                | BinaryOp::Ne
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge
                | BinaryOp::And
                | BinaryOp::Or,
                _,
                _,
            ) => Ty::Bool,
            Binary(
                BinaryOp::VecScale | BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div,
                a,
                b,
            ) => match (self.expr_ty(a, env)?, self.expr_ty(b, env)?) {
                (a @ Ty::Bandlimited { .. }, b @ Ty::Bandlimited { .. }) => field_sum_ty(a, b)?,
                (v @ (Ty::Bandlimited { .. } | Ty::VecR { .. }), _)
                | (_, v @ (Ty::Bandlimited { .. } | Ty::VecR { .. })) => v,
                (Ty::Complex, _) | (_, Ty::Complex) => Ty::Complex,
                (Ty::Float, _) | (_, Ty::Float) => Ty::Float,
                (t, _) => t,
            },
            Binary(_, a, _) => self.expr_ty(a, env)?,
            _ => return None,
        })
    }

    fn table_ty(&self, expr: &Expr, env: &Env) -> Option<Ty> {
        use ExprKind::*;
        Some(match &expr.kind {
            TableFor {
                dom, body, layout, ..
            } => Ty::Table {
                dom: dom.clone(),
                elem: Box::new(self.expr_ty(body, env)?),
                layout: layout.clone(),
            },
            TableMatch {
                dom, arms, layout, ..
            } => Ty::Table {
                dom: dom.clone(),
                elem: Box::new(self.expr_ty(&arms.first()?.1, env)?),
                layout: layout.clone(),
            },
            RecTable {
                dom,
                elem_ty,
                layout,
                ..
            } => Ty::Table {
                dom: dom.as_ref().clone(),
                elem: elem_ty.clone(),
                layout: layout.clone(),
            },
            Pullback { table, aff } => {
                let Ty::Table { elem, layout, .. } = self.expr_ty(table, env)? else {
                    return None;
                };
                Ty::Table {
                    dom: self.program.aff_endpoints(aff).0,
                    elem,
                    layout,
                }
            }
            PushAdd { table, aff, layout } => {
                let Ty::Table { elem, .. } = self.expr_ty(table, env)? else {
                    return None;
                };
                Ty::Table {
                    dom: self.program.aff_endpoints(aff).1,
                    elem,
                    layout: layout.clone(),
                }
            }
            Index { table, .. } | AffIndex { table, .. } => {
                let Ty::Table { elem, .. } = self.expr_ty(table, env)? else {
                    return None;
                };
                *elem
            }
            AffApply { aff, .. } => Ty::Index(self.program.aff_endpoints(aff).1),
            _ => return None,
        })
    }

    fn field_ty(&self, expr: &Expr, env: &Env) -> Option<Ty> {
        use ExprKind::*;
        Some(match &expr.kind {
            BandlimitedScale { field, .. } => self.expr_ty(field, env)?,
            BandlimitedAdd { lhs, rhs, .. } => {
                field_sum_ty(self.expr_ty(lhs, env)?, self.expr_ty(rhs, env)?)?
            }
            BandlimitedResample { field, out_lattice } => {
                let Ty::Bandlimited { poly, window, .. } = self.expr_ty(field, env)? else {
                    return None;
                };
                Ty::Bandlimited {
                    poly,
                    window,
                    lattice: *out_lattice,
                }
            }
            BandlimitedModulate { field, shift } => {
                let Ty::Bandlimited {
                    poly,
                    window,
                    lattice,
                } = self.expr_ty(field, env)?
                else {
                    return None;
                };
                Ty::Bandlimited {
                    poly: PolyExpr::Translate {
                        poly: Box::new(poly),
                        shift: shift.clone(),
                    },
                    window,
                    lattice,
                }
            }
            BandlimitedMake {
                poly,
                lattice,
                window,
                ..
            } => Ty::Bandlimited {
                poly: poly.clone(),
                lattice: *lattice,
                window: window.clone(),
            },
            BandlimitedSamples(field) => {
                let Ty::Bandlimited {
                    lattice, window, ..
                } = self.expr_ty(field, env)?
                else {
                    return None;
                };
                Ty::Table {
                    dom: DomExpr::PolyAtLattice {
                        poly: window,
                        lattice,
                    },
                    elem: Box::new(Ty::Complex),
                    layout: toric_ir::LayoutHint::Affine,
                }
            }
            _ => return None,
        })
    }
}
fn facet_expr(facet: &NncPoly, space: SpaceId) -> EvalResult<PolyExpr> {
    let mut pieces = Vec::new();
    for basic in facet.closure_rational_set()?.basic_sets() {
        let mut halfspaces = Vec::new();
        for constraint in basic.constraints() {
            // ISL rows encode c + a.x = 0 or c + a.x >= 0.
            let row = constraint.coefficients();
            let coeff = |i| {
                Rat::from_isl_val(&row.element(i))
                    .ok_or_else(|| invalid("nonfinite facet coefficient"))
            };
            halfspaces.push(ParamHalfSpace::new(
                RatVec::new((1..row.len()).map(coeff).collect::<EvalResult<_>>()?),
                RatVec::zeros(0),
                if constraint.is_equality() {
                    ConstraintRel::Eq
                } else {
                    ConstraintRel::Ge
                },
                -coeff(0)?,
            ));
        }
        pieces.push(PolyExpr::HalfSpaces {
            space,
            param_names: vec![],
            halfspaces,
        });
    }
    Ok(pieces
        .into_iter()
        .reduce(|a, b| PolyExpr::Union(Box::new(a), Box::new(b)))
        .unwrap_or(PolyExpr::Empty(space)))
}

pub(super) fn zero_ty(ty: &Ty) -> EvalResult<Value> {
    match ty {
        Ty::VecR { space, dim } => Ok(Value::VecR {
            space: *space,
            coords: vec![0.0; *dim],
        }),
        Ty::Int => Ok(Value::Int(0)),
        Ty::Float => Ok(Value::Float(0.0)),
        Ty::Complex => Ok(Value::Complex(Complex::ZERO)),
        _ => Err(mismatch("scalar reduction")),
    }
}
fn binding_ty(binding: &Binding) -> Option<Ty> {
    Some(match binding {
        Binding::Value(v, ty) => ty.as_deref().cloned().or_else(|| value_ty(v))?,
        Binding::Rec(rec) => Ty::Table {
            dom: DomExpr::Empty(rec.lattice),
            elem: Box::new(rec.elem_ty.clone()),
            layout: toric_ir::LayoutHint::Affine,
        },
    })
}

pub(super) fn value_ty(v: &Value) -> Option<Ty> {
    Some(match v {
        Value::Int(_) => Ty::Int,
        Value::Float(_) => Ty::Float,
        Value::Complex(_) => Ty::Complex,
        Value::Bool(_) => Ty::Bool,
        Value::VecR { space, coords } => Ty::VecR {
            space: *space,
            dim: coords.len(),
        },
        Value::Coset { coset, .. } => Ty::Coset(*coset),
        Value::CosetTable { coset, entries } => Ty::CosetTable {
            coset: *coset,
            elem: Box::new(value_ty(entries.first()?)?),
        },
        Value::Index { lattice, .. } => Ty::Index(DomExpr::Empty(*lattice)),
        Value::Table(t) => Ty::Table {
            dom: DomExpr::Empty(t.lattice),
            elem: Box::new(value_ty(t.entries.values().next()?)?),
            layout: toric_ir::LayoutHint::Affine,
        },
        Value::Tuple(items) => Ty::Tuple(items.iter().map(value_ty).collect::<Option<_>>()?),
        Value::Bandlimited(_) => return None,
    })
}

fn field_sum_ty(lhs: Ty, rhs: Ty) -> Option<Ty> {
    let (
        Ty::Bandlimited {
            poly: p,
            lattice,
            window: w,
        },
        Ty::Bandlimited {
            poly: q, window: v, ..
        },
    ) = (lhs, rhs)
    else {
        return None;
    };
    Some(Ty::Bandlimited {
        poly: PolyExpr::Union(Box::new(p), Box::new(q)),
        lattice,
        window: PolyExpr::Intersect(Box::new(w), Box::new(v)),
    })
}

fn contains_oscillatory_ops(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::BandlimitedModulate { .. }
        | ExprKind::BandlimitedResample { .. }
        | ExprKind::BandlimitedEval { .. }
        | ExprKind::FourierEval { .. }
        | ExprKind::HausdorffFourierEval { .. }
        | ExprKind::CosetCharacter { .. }
        | ExprKind::Unary(
            UnaryOp::ExpI
            | UnaryOp::Exp
            | UnaryOp::Cos
            | UnaryOp::Sin
            | UnaryOp::Re
            | UnaryOp::Im
            | UnaryOp::Conj,
            _,
        ) => true,
        ExprKind::CosetToVecR(x)
        | ExprKind::CosetFor { body: x, .. }
        | ExprKind::CosetRuntimeSum { body: x, .. }
        | ExprKind::CosetStaticSum { body: x, .. }
        | ExprKind::Unary(_, x) => contains_oscillatory_ops(x),
        ExprKind::LetParam {
            value: a, body: b, ..
        }
        | ExprKind::BandlimitedScale {
            scalar: a,
            field: b,
        }
        | ExprKind::BandlimitedAdd { lhs: a, rhs: b, .. }
        | ExprKind::BandlimitedInner { lhs: a, rhs: b }
        | ExprKind::CosetIndex { table: a, index: b }
        | ExprKind::Binary(_, a, b) => contains_oscillatory_ops(a) || contains_oscillatory_ops(b),
        _ => false,
    }
}

// Convert finite binary64 coefficients to their exact rational representation.
fn float_rat(value: f64) -> toric_geom::Rat {
    use toric_geom::Rat;
    let bits = value.to_bits();
    let exponent = ((bits >> 52) & 0x7ff) as i32;
    let fraction = bits & ((1_u64 << 52) - 1);
    let (mantissa, power) = if exponent == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1_u64 << 52), exponent - 1075)
    };
    let mut result = Rat::from_int(mantissa);
    let mut factor = if power < 0 {
        Rat::new(1, 2)
    } else {
        Rat::from_int(2)
    };
    let mut power = power.unsigned_abs();
    while power > 0 {
        if power & 1 != 0 {
            result = &result * &factor;
        }
        factor = &factor * &factor;
        power >>= 1;
    }
    if value.is_sign_negative() {
        -result
    } else {
        result
    }
}
