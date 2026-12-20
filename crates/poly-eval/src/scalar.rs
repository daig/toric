use super::{BinaryOp, Complex, EvalError, EvalResult, Program, UnaryOp, Value, invalid, mismatch};

impl Value {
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

pub(super) fn unary(op: UnaryOp, value: Value) -> EvalResult<Value> {
    use UnaryOp::*;
    use Value::*;
    Ok(match (op, value) {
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
        (Norm, Complex(v)) => Float(v.norm()),
        (Exp, Complex(v)) => Complex(v.exp()),
        (Exp, Float(v)) => Float(v.exp()),
        (ExpI, Float(v)) => Complex(poly_geom::Complex::exp_i(v)),
        (Sin, Float(v)) => Float(v.sin()),
        (Cos, Float(v)) => Float(v.cos()),
        (Sqrt, Float(v)) => Float(v.sqrt()),
        (IntToFloat, Int(v)) => Float(v as f64),
        (FloatToComplex, Float(v)) => Complex(poly_geom::Complex::from_real(v)),
        _ => return Err(mismatch("unary operand")),
    })
}

#[allow(clippy::too_many_lines)]
pub(super) fn binary(program: &Program, op: BinaryOp, lhs: Value, rhs: Value) -> EvalResult<Value> {
    use BinaryOp::*;
    use Value::*;
    Ok(match (op, lhs, rhs) {
        (Eq, a, b) => Bool(a == b),
        (Ne, a, b) => Bool(a != b),
        (op, Int(a), Int(b)) => {
            let result = match op {
                Add => a.checked_add(b),
                Sub => a.checked_sub(b),
                Mul => a.checked_mul(b),
                Div | Mod if b == 0 => return Err(EvalError::DivisionByZero),
                Div => a.checked_div(b),
                Mod => a.checked_rem(b),
                Lt => return Ok(Bool(a < b)),
                Le => return Ok(Bool(a <= b)),
                Gt => return Ok(Bool(a > b)),
                Ge => return Ok(Bool(a >= b)),
                _ => return Err(mismatch("integer operator")),
            };
            Int(result.ok_or_else(|| invalid("integer overflow"))?)
        }
        (op, Float(a), Float(b)) => match op {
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
        },
        (op, Complex(a), Complex(b)) => match op {
            Add => Complex(a + b),
            Sub => Complex(a - b),
            Mul => Complex(a * b),
            Div if b == poly_geom::Complex::ZERO => return Err(EvalError::DivisionByZero),
            Div => Complex(a / b),
            _ => return Err(mismatch("complex operator")),
        },
        (And, Bool(a), Bool(b)) => Bool(a && b),
        (Or, Bool(a), Bool(b)) => Bool(a || b),
        (VecScale, Float(a), VecR { space, coords }) => VecR {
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
            VecAdd => VecR {
                space,
                coords: a.iter().zip(b).map(|(x, y)| x + y).collect(),
            },
            VecSub => VecR {
                space,
                coords: a.iter().zip(b).map(|(x, y)| x - y).collect(),
            },
            Dot => {
                let g = program.space(space).space.gram();
                if a.len() != g.rows() {
                    return Err(mismatch("vector dimension"));
                }
                let mut dot = 0.0;
                for (i, x) in a.iter().enumerate() {
                    for (j, y) in b.iter().enumerate() {
                        dot += x * g.get(i, j).to_f64() * y;
                    }
                }
                Float(dot)
            }
            _ => return Err(mismatch("vector operator")),
        },
        _ => return Err(mismatch("binary operands")),
    })
}
