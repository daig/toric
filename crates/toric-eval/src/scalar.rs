use super::geometry::coset_group;
use super::{BinaryOp, Complex, EvalError, EvalResult, Program, UnaryOp, Value, invalid, mismatch};

impl Value {
    pub(super) fn promoted_complex(&self) -> EvalResult<Complex> {
        match self {
            Self::Int(n) => Ok(Complex::from_real(*n as f64)),
            Self::Float(x) => Ok(Complex::from_real(*x)),
            _ => self.complex(),
        }
    }
    pub(super) fn float(&self) -> EvalResult<f64> {
        match self {
            Self::Float(v) => Ok(*v),
            _ => Err(mismatch("Float")),
        }
    }
    pub(super) fn complex(&self) -> EvalResult<Complex> {
        match self {
            Self::Complex(v) => Ok(*v),
            _ => Err(mismatch("Complex")),
        }
    }
}

pub(super) fn unary(program: &Program, op: UnaryOp, value: Value) -> EvalResult<Value> {
    use UnaryOp::*;
    use Value::*;
    let norm = |squared: f64| {
        let sq = squared.max(0.0);
        Float(if op == Norm { sq.sqrt() } else { sq })
    };
    Ok(match (op, value) {
        (Neg, Coset { coset, coords }) => Coset {
            coset,
            coords: coset_group(program, coset)?.neg_coords(&coords)?,
        },
        (Neg, Bandlimited(mut f)) => {
            for v in f.samples.entries.values_mut() {
                *v = Complex(-v.complex()?);
            }
            Bandlimited(f)
        }
        (Norm | NormSq, Bandlimited(f)) => {
            let det = program.lattice(f.lattice).lattice.det_f64()?;
            let mut sum = 0.0;
            for v in f.samples.entries.values() {
                sum += v.complex()?.norm_sqr();
            }
            norm(det * sum)
        }
        (Neg, Int(v)) => Int(v.checked_neg().ok_or_else(|| invalid("integer overflow"))?),
        (Neg, Float(v)) => Float(-v),
        (Neg, Complex(v)) => Complex(-v),
        (Neg, VecR { space, coords }) => VecR {
            space,
            coords: coords.into_iter().map(|v| -v).collect(),
        },
        (Not, Bool(v)) => Bool(!v),
        (Conj, Complex(v)) => Complex(v.conj()),
        (Re, Complex(v)) => Float(v.re),
        (Im, Complex(v)) => Float(v.im),
        (Norm | NormSq, VecR { space, coords }) => norm(dot(program, space, &coords, &coords)?),
        (
            Norm | NormSq,
            Index {
                lattice,
                ambient_coords,
                ..
            },
        ) => {
            let space = program.lattice(lattice).space;
            norm(dot(program, space, &ambient_coords, &ambient_coords)?)
        }
        (NormSq, Complex(v)) => Float(v.norm_sqr()),
        (Norm, Complex(v)) => Float(v.norm()),
        (Exp, Complex(v)) => Complex(v.exp()),
        (Exp, Float(v)) => Float(v.exp()),
        (ExpI, Float(v)) => Complex(toric_geom::Complex::exp_i(v)),
        (Sin, Float(v)) => Float(v.sin()),
        (Cos, Float(v)) => Float(v.cos()),
        (Sqrt, Float(v)) => Float(v.sqrt()),
        (IntToFloat, Int(v)) => Float(v as f64),
        (FloatToComplex, Float(v)) => Complex(toric_geom::Complex::from_real(v)),
        _ => return Err(mismatch("unary operand")),
    })
}

pub(super) fn binary(program: &Program, op: BinaryOp, lhs: Value, rhs: Value) -> EvalResult<Value> {
    use BinaryOp::*;
    use Value::*;
    Ok(match (op, lhs, rhs) {
        (
            op,
            Coset { coset, coords: a },
            Coset {
                coset: other,
                coords: b,
            },
        ) => {
            let group = coset_group(program, coset)?;
            if group != coset_group(program, other)? {
                return Err(mismatch("coset group mismatch"));
            }
            let coords = match op {
                Eq => return Ok(Bool(a == b)),
                Ne => return Ok(Bool(a != b)),
                Add => group.add_coords(&a, &b)?,
                Sub => group.sub_coords(&a, &b)?,
                _ => return Err(mismatch("coset operator")),
            };
            Coset { coset, coords }
        }
        (Add | Sub, Bandlimited(a), Bandlimited(b)) => a.add(program, &b, op == Sub)?,
        (Mul, Bandlimited(f), c) | (Mul, c, Bandlimited(f)) => f.scale(c.promoted_complex()?)?,
        (Div, Bandlimited(f), c) => {
            let c = c.promoted_complex()?;
            if c == toric_geom::Complex::ZERO {
                return Err(EvalError::DivisionByZero);
            }
            f.scale(toric_geom::Complex::ONE / c)?
        }
        (Eq, a, b) => Bool(a == b),
        (Ne, a, b) => Bool(a != b),
        (op, Int(a), Int(b)) => return integer_binary(op, a, b),
        (op, Float(a), Float(b)) => return float_binary(op, a, b),
        (op, Complex(a), Complex(b)) => match op {
            Add => Complex(a + b),
            Sub => Complex(a - b),
            Mul => Complex(a * b),
            Div if b == toric_geom::Complex::ZERO => return Err(EvalError::DivisionByZero),
            Div => Complex(a / b),
            _ => return Err(mismatch("complex operator")),
        },
        (Add | Sub | Mul | Div, Int(a), Float(b)) => {
            return binary(program, op, Float(a as f64), Float(b));
        }
        (Add | Sub | Mul | Div, Float(a), Int(b)) => {
            return binary(program, op, Float(a), Float(b as f64));
        }
        (Add | Sub | Mul | Div, a @ Complex(_), b) | (Add | Sub | Mul | Div, a, b @ Complex(_)) => {
            return binary(
                program,
                op,
                Complex(a.promoted_complex()?),
                Complex(b.promoted_complex()?),
            );
        }
        (And, Bool(a), Bool(b)) => Bool(a && b),
        (Or, Bool(a), Bool(b)) => Bool(a || b),
        (VecScale | Mul, Int(n), v @ VecR { .. }) | (VecScale | Mul, v @ VecR { .. }, Int(n)) => {
            return binary(program, VecScale, Float(n as f64), v);
        }
        (VecScale | Mul, Float(a), VecR { space, coords })
        | (VecScale | Mul, VecR { space, coords }, Float(a)) => VecR {
            space,
            coords: coords.into_iter().map(|v| a * v).collect(),
        },
        (
            op,
            VecR { space, coords: a },
            VecR {
                space: s,
                coords: b,
            },
        ) if s == space && a.len() == b.len() => match op {
            VecAdd | Add => VecR {
                space,
                coords: a.iter().zip(b).map(|(x, y)| x + y).collect(),
            },
            VecSub | Sub => VecR {
                space,
                coords: a.iter().zip(b).map(|(x, y)| x - y).collect(),
            },
            Dot => Float(dot(program, space, &a, &b)?),
            _ => return Err(mismatch("vector operator")),
        },
        _ => return Err(mismatch("binary operands")),
    })
}

fn integer_binary(op: BinaryOp, a: i64, b: i64) -> EvalResult<Value> {
    use BinaryOp::*;
    use Value::{Bool, Int};
    let result = match op {
        Add => a.checked_add(b),
        Sub => a.checked_sub(b),
        Mul => a.checked_mul(b),
        Div | Mod if b == 0 => return Err(EvalError::DivisionByZero),
        Div => a.checked_div_euclid(b),
        Mod => a.checked_rem_euclid(b),
        Lt => return Ok(Bool(a < b)),
        Le => return Ok(Bool(a <= b)),
        Gt => return Ok(Bool(a > b)),
        Ge => return Ok(Bool(a >= b)),
        _ => return Err(mismatch("integer operator")),
    };
    Ok(Int(result.ok_or_else(|| invalid("integer overflow"))?))
}

fn float_binary(op: BinaryOp, a: f64, b: f64) -> EvalResult<Value> {
    use BinaryOp::*;
    use Value::{Bool, Float};
    Ok(match op {
        Add => Float(a + b),
        Sub => Float(a - b),
        Mul => Float(a * b),
        Div if b == 0.0 => return Err(EvalError::DivisionByZero),
        Div => Float(a / b),
        Lt => Bool(a < b),
        Le => Bool(a <= b),
        Gt => Bool(a > b),
        Ge => Bool(a >= b),
        _ => return Err(mismatch("float operator")),
    })
}

fn dot(program: &Program, space: toric_ir::SpaceId, a: &[f64], b: &[f64]) -> EvalResult<f64> {
    let g = program.space(space).space.gram();
    if a.len() != g.rows() || b.len() != g.cols() {
        return Err(mismatch("vector dimension"));
    }
    let mut dot = 0.0;
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            dot += x * g.get(i, j).to_f64() * y;
        }
    }
    Ok(dot)
}

fn fmt_val(value: &Value) -> String {
    match value {
        Value::Int(n) => n.to_string(),
        Value::Float(x) => format!("{x:?}"),
        Value::Bool(b) => b.to_string(),
        Value::Complex(c) => format!("{}{:+}i", c.re, c.im),
        Value::VecR { coords, .. } => format!("{coords:?}"),
        _ => format!("{value:?}"),
    }
}

impl super::Evaluator<'_> {
    fn near_operand(&self, value: Value) -> EvalResult<Value> {
        Ok(match value {
            Value::Index {
                lattice,
                ambient_coords,
                ..
            } => Value::VecR {
                space: self.program.lattice(lattice).space,
                coords: ambient_coords,
            },
            Value::Coset { .. } => self.coset_vector(value)?,
            Value::Int(n) => Value::Float(n as f64),
            _ => value,
        })
    }

    fn distance(&self, a: &Value, b: &Value) -> EvalResult<f64> {
        match (a, b) {
            (Value::Float(x), Value::Float(y)) => Ok((x - y).abs()),
            (
                Value::VecR { space, coords: x },
                Value::VecR {
                    space: other,
                    coords: y,
                },
            ) => {
                if space != other || x.len() != y.len() {
                    return Err(mismatch("vector space"));
                }
                let delta: Vec<_> = x.iter().zip(y).map(|(x, y)| x - y).collect();
                let squared = dot(self.program, *space, &delta, &delta)?;
                // f64::max would silently turn NaN into zero.
                Ok(if squared.is_finite() {
                    squared.max(0.0).sqrt()
                } else {
                    squared
                })
            }
            _ => Ok((a.promoted_complex()? - b.promoted_complex()?).norm()),
        }
    }

    pub(super) fn assertion(
        &mut self,
        kind: &toric_ir::AssertKind,
        span: toric_ir::Span,
        params: &super::Params,
        env: &super::Env,
    ) -> EvalResult<Value> {
        use toric_ir::AssertKind;
        let fail = |message| EvalError::AssertionFailed { span, message };
        match kind {
            AssertKind::Bool(cond) => {
                let Value::Bool(ok) = self.eval(cond, params, env)? else {
                    return Err(mismatch("Bool"));
                };
                if !ok {
                    return Err(fail("condition evaluated to false".into()));
                }
            }
            AssertKind::Eq(lhs, rhs) => {
                let a = self.eval(lhs, params, env)?;
                let b = self.eval(rhs, params, env)?;
                let equal = match (&a, &b) {
                    (Value::Coset { .. }, Value::Coset { .. }) => {
                        binary(self.program, BinaryOp::Eq, a.clone(), b.clone())?
                            == Value::Bool(true)
                    }
                    (Value::Int(_), Value::Int(_)) => a == b,
                    (
                        Value::Int(_) | Value::Float(_) | Value::Complex(_),
                        Value::Int(_) | Value::Float(_) | Value::Complex(_),
                    ) => a.promoted_complex()? == b.promoted_complex()?,
                    _ => a == b,
                };
                if !equal {
                    return Err(fail(format!(
                        "left != right\n  left:  {}\n  right: {}",
                        fmt_val(&a),
                        fmt_val(&b)
                    )));
                }
            }
            AssertKind::Near { lhs, rhs, tol } => {
                let a = self.eval(lhs, params, env)?;
                let b = self.eval(rhs, params, env)?;
                let t = match self.eval(tol, params, env)? {
                    Value::Float(x) => x,
                    Value::Int(n) => n as f64,
                    _ => return Err(mismatch("Float")),
                };
                if !t.is_finite() || t < 0.0 {
                    return Err(fail(format!(
                        "invalid negative or non-finite tolerance {t}"
                    )));
                }
                let a = self.near_operand(a)?;
                let b = self.near_operand(b)?;
                let diff = self.distance(&a, &b)?;
                if !diff.is_finite() || diff > t {
                    return Err(fail(format!(
                        "|left - right| = {diff:e} > tol = {t:e}\n  left:  {}\n  right: {}",
                        fmt_val(&a),
                        fmt_val(&b)
                    )));
                }
            }
        }
        Ok(Value::Tuple(Vec::new()))
    }
}
