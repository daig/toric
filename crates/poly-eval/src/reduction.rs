use super::{
    BinaryOp, Binding, ClosedSumMode, Complex, Dom, DomExpr, Env, EvalResult, Evaluator, Expr,
    ExprKind, Params, Ty, UnaryOp, Value, bind, invalid, lookup, mismatch, param, points, scalar,
};
use isl::{PwQPolynomial, QPolynomial, SetDim};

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
            if let Some((weight, is_float)) = Self::polynomial(var, body, &dom, params, env)? {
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
            if let Some(value) =
                self.eval_exponential_closed_sum(var, expr, body, params, &inner, (lattice, &dom))?
            {
                return Ok(Value::Complex(value));
            }
        }
        let mut inner = env.clone();
        let mut total = None;
        for k in points(&dom)? {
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

    fn eval_exponential_closed_sum(
        &mut self,
        var: &str,
        expr: &DomExpr,
        body: &Expr,
        params: &Params,
        env: &Env,
        domain: (poly_ir::LatticeId, &Dom),
    ) -> EvalResult<Option<Complex>> {
        use ExprKind::{Binary, Unary};
        let rec = |this: &mut Self, x: &Expr| {
            this.eval_exponential_closed_sum(var, expr, x, params, env, domain)
        };
        Ok(match &body.kind {
            Unary(UnaryOp::ExpI, phase) if degree(phase, var).is_some_and(|d| d <= 1) => {
                let (lattice, dom) = domain;
                let mut inner = env.clone();
                let zero = vec![0; dom.dim()];
                let offset = self.eval(phase, params, &inner)?.float()?;
                let mut eta = Vec::new();
                for i in 0..dom.dim() {
                    let mut k = zero.clone();
                    k[i] = 1;
                    bind(&mut inner, var, self.index_value(lattice, &k)?);
                    eta.push(
                        (self.eval(phase, params, &inner)?.float()? - offset)
                            / std::f64::consts::TAU,
                    );
                }
                let metric = dom
                    .lattice()
                    .basis()
                    .transpose()
                    .mul_mat(dom.space().gram())?
                    .inv()?;
                let xi = (0..dom.dim())
                    .map(|i| {
                        (0..dom.dim())
                            .map(|j| metric.get(i, j).to_f64() * eta[j])
                            .sum()
                    })
                    .collect::<Vec<f64>>();
                Some(self.brion(expr, params)?.eval_exp_sum(&[], &xi)? * Complex::exp_i(offset))
            }
            Unary(UnaryOp::Neg, x) => rec(self, x)?.map(std::ops::Neg::neg),
            Unary(UnaryOp::FloatToComplex, x) if degree(x, var) == Some(0) => {
                let c = self.eval(body, params, env)?.complex()?;
                let count = eval_poly(&self.brion(expr, params)?.ehrhart_card()?)?.to_f64();
                Some(c * count)
            }
            Binary(op @ (BinaryOp::Add | BinaryOp::Sub), a, b) => rec(self, a)?
                .zip(rec(self, b)?)
                .map(|(x, y)| if *op == BinaryOp::Add { x + y } else { x - y }),
            Binary(BinaryOp::Mul, a, b) => {
                let (factor, term) = if degree(a, var) == Some(0) {
                    (a, b)
                } else if degree(b, var) == Some(0) {
                    (b, a)
                } else {
                    return Ok(None);
                };
                let Some(sum) = rec(self, term)? else {
                    return Ok(None);
                };
                Some(self.eval(factor, params, env)?.promoted_complex()? * sum)
            }
            _ => None,
        })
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

    #[allow(clippy::too_many_lines)]
    pub(super) fn expr_ty(&self, expr: &Expr, env: &Env) -> Option<Ty> {
        use ExprKind::*;
        Some(match &expr.kind {
            IntLit(_) | ParamRef(_) | LatticeCoord { .. } | Card(_) => Ty::Int,
            FloatLit(_) | Vol(_) | LatticeDet(_) | Binary(BinaryOp::Dot, _, _) => Ty::Float,
            ComplexLit(_) | FourierEval { .. } | BandlimitedEval { .. } => Ty::Complex,
            VecLit { space, elements } => Ty::VecR {
                space: *space,
                dim: elements.len(),
            },
            Unary(op, e) => match op {
                UnaryOp::ExpI | UnaryOp::FloatToComplex | UnaryOp::Conj => Ty::Complex,
                UnaryOp::IntToFloat
                | UnaryOp::Re
                | UnaryOp::Im
                | UnaryOp::Norm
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
                (v @ Ty::VecR { .. }, _) | (_, v @ Ty::VecR { .. }) => v,
                (Ty::Complex, _) | (_, Ty::Complex) => Ty::Complex,
                (Ty::Float, _) | (_, Ty::Float) => Ty::Float,
                (t, _) => t,
            },
            Binary(_, a, _) => self.expr_ty(a, env)?,
            If { then_br, .. } => self.expr_ty(then_br, env)?,
            Sum { body, .. } | ClosedSum { body, .. } => self.expr_ty(body, env)?,
            Call { func, .. } => self.program.function(func)?.ret_ty.clone(),
            Var(n) => match env.get(n)? {
                Binding::Value(v, ty) => ty.clone().or_else(|| value_ty(v))?,
                Binding::Rec(rec) => Ty::Table {
                    dom: DomExpr::Empty(rec.lattice),
                    elem: Box::new(rec.elem_ty.clone()),
                    layout: poly_ir::LayoutHint::Affine,
                },
            },
            Let {
                name,
                ty,
                value,
                body,
            } => {
                let mut inner = env.clone();
                inner.insert(
                    name.clone(),
                    Binding::Value(
                        std::rc::Rc::new(Value::Tuple(vec![])),
                        ty.clone().or_else(|| self.expr_ty(value, env)),
                    ),
                );
                self.expr_ty(body, &inner)?
            }
            Tuple(items) => Ty::Tuple(
                items
                    .iter()
                    .map(|e| self.expr_ty(e, env))
                    .collect::<Option<_>>()?,
            ),
            TupleField(e, i) => {
                let Ty::Tuple(items) = self.expr_ty(e, env)? else {
                    return None;
                };
                items.get(*i)?.clone()
            }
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
            Index { table, .. } => {
                let Ty::Table { elem, .. } = self.expr_ty(table, env)? else {
                    return None;
                };
                *elem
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
                    layout: poly_ir::LayoutHint::Affine,
                }
            }
            IndexToVecR(n) => {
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
            BandlimitedMulResample { .. } => return None,
        })
    }
}
fn zero_ty(ty: &Ty) -> EvalResult<Value> {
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
fn value_ty(v: &Value) -> Option<Ty> {
    Some(match v {
        Value::Int(_) => Ty::Int,
        Value::Float(_) => Ty::Float,
        Value::Complex(_) => Ty::Complex,
        Value::Bool(_) => Ty::Bool,
        Value::VecR { space, coords } => Ty::VecR {
            space: *space,
            dim: coords.len(),
        },
        Value::Table(t) => Ty::Table {
            dom: DomExpr::Empty(t.lattice),
            elem: Box::new(value_ty(t.entries.values().next()?)?),
            layout: poly_ir::LayoutHint::Affine,
        },
        Value::Tuple(items) => Ty::Tuple(items.iter().map(value_ty).collect::<Option<_>>()?),
        _ => return None,
    })
}

// A conservative structural degree test prevents using finite differences on nonlinear phases.
fn degree(e: &Expr, var: &str) -> Option<usize> {
    use ExprKind::*;
    match &e.kind {
        ComplexLit(_) | FloatLit(_) | IntLit(_) | ParamRef(_) => Some(0),
        Var(n) | LatticeCoord { var: n, .. } | IndexToVecR(n) => Some(usize::from(n == var)),
        VecLit { elements, .. } => elements
            .iter()
            .try_fold(0, |d, e| Some(d.max(degree(e, var)?))),
        Unary(UnaryOp::Neg | UnaryOp::IntToFloat | UnaryOp::FloatToComplex, e) => degree(e, var),
        Binary(BinaryOp::Add | BinaryOp::Sub | BinaryOp::VecAdd | BinaryOp::VecSub, a, b) => {
            Some(degree(a, var)?.max(degree(b, var)?))
        }
        Binary(BinaryOp::Mul | BinaryOp::Dot | BinaryOp::VecScale, a, b) => {
            Some(degree(a, var)? + degree(b, var)?)
        }
        _ => None,
    }
}

// Convert finite binary64 coefficients to their exact rational representation.
fn float_rat(value: f64) -> poly_geom::Rat {
    use poly_geom::Rat;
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
