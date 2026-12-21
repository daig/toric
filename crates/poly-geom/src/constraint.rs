use crate::error::{GeomError, GeomResult};
use crate::rat::{Rat, RatVec};

/// Comparison operator for a continuous rational linear constraint.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConstraintRel {
    /// `a · x <= rhs`
    Le,
    /// `a · x < rhs`
    Lt,
    /// `a · x >= rhs`
    Ge,
    /// `a · x > rhs`
    Gt,
    /// `a · x == rhs`
    Eq,
}

/// Non-parametric continuous linear constraint `coeffs · x <rel> rhs` over `R^d`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct HalfSpace {
    pub coeffs: RatVec,
    pub rel: ConstraintRel,
    pub rhs: Rat,
}

impl HalfSpace {
    pub fn new(coeffs: RatVec, rel: ConstraintRel, rhs: Rat) -> Self {
        Self { coeffs, rel, rhs }
    }

    pub fn le(coeffs: RatVec, rhs: Rat) -> Self {
        Self::new(coeffs, ConstraintRel::Le, rhs)
    }

    pub fn lt(coeffs: RatVec, rhs: Rat) -> Self {
        Self::new(coeffs, ConstraintRel::Lt, rhs)
    }

    pub fn ge(coeffs: RatVec, rhs: Rat) -> Self {
        Self::new(coeffs, ConstraintRel::Ge, rhs)
    }

    pub fn gt(coeffs: RatVec, rhs: Rat) -> Self {
        Self::new(coeffs, ConstraintRel::Gt, rhs)
    }

    pub fn eq(coeffs: RatVec, rhs: Rat) -> Self {
        Self::new(coeffs, ConstraintRel::Eq, rhs)
    }

    pub fn dim(&self) -> usize {
        self.coeffs.len()
    }

    /// Evaluates whether a concrete point `x` satisfies this constraint.
    pub fn satisfied_by(&self, x: &RatVec) -> GeomResult<bool> {
        let lhs = self.coeffs.dot(x)?;
        Ok(match self.rel {
            ConstraintRel::Le => lhs <= self.rhs,
            ConstraintRel::Lt => lhs < self.rhs,
            ConstraintRel::Ge => lhs >= self.rhs,
            ConstraintRel::Gt => lhs > self.rhs,
            ConstraintRel::Eq => lhs == self.rhs,
        })
    }

    /// Converts to normalized `expr >= 0` (if `!strict`), `expr > 0` (if `strict`),
    /// or `expr == 0` (if `is_eq`), returning `(a, c, is_eq, strict)` for `a · x + c`.
    pub fn normalized_ge_zero(&self) -> (RatVec, Rat, bool, bool) {
        match self.rel {
            ConstraintRel::Ge => (self.coeffs.clone(), -&self.rhs, false, false),
            ConstraintRel::Gt => (self.coeffs.clone(), -&self.rhs, false, true),
            ConstraintRel::Le => (self.coeffs.neg(), self.rhs.clone(), false, false),
            ConstraintRel::Lt => (self.coeffs.neg(), self.rhs.clone(), false, true),
            ConstraintRel::Eq => (self.coeffs.clone(), -&self.rhs, true, false),
        }
    }
}

/// Parametric continuous linear constraint
/// `var_coeffs · x <rel> param_coeffs · p + rhs` over `R^d` with symbolic integer parameters `p`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ParamHalfSpace {
    pub var_coeffs: RatVec,
    pub param_coeffs: RatVec,
    pub rel: ConstraintRel,
    pub rhs: Rat,
}

impl ParamHalfSpace {
    pub fn new(var_coeffs: RatVec, param_coeffs: RatVec, rel: ConstraintRel, rhs: Rat) -> Self {
        Self {
            var_coeffs,
            param_coeffs,
            rel,
            rhs,
        }
    }

    pub fn validate_dims(&self, dim: usize, n_params: usize) -> GeomResult<()> {
        if self.var_coeffs.len() != dim {
            return Err(GeomError::DimensionMismatch {
                expected: dim,
                actual: self.var_coeffs.len(),
            });
        }
        if self.param_coeffs.len() != n_params {
            return Err(GeomError::DimensionMismatch {
                expected: n_params,
                actual: self.param_coeffs.len(),
            });
        }
        Ok(())
    }
}

/// Quasi-affine expression over coordinates and integer parameters.
/// Domains use ambient coordinates. Morphisms select a [`crate::AffCoordMode`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PresburgerExpr {
    Const(Rat),
    Coord(usize),
    Param(String),
    Neg(Box<Self>),
    Add(Box<Self>, Box<Self>),
    Sub(Box<Self>, Box<Self>),
    Scale(Rat, Box<Self>),
    /// Euclidean integer division `div_euclid(lhs, divisor)` (`divisor != 0`).
    Div(Box<Self>, i64),
    /// Euclidean integer remainder `rem_euclid(lhs, modulus)` (`modulus != 0`).
    Mod(Box<Self>, i64),
}

/// Presburger predicate over ambient lattice coordinates and integer parameters.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PresburgerPred {
    True,
    False,
    Compare {
        lhs: PresburgerExpr,
        rel: ConstraintRel,
        rhs: PresburgerExpr,
    },
    NotEqual(PresburgerExpr, PresburgerExpr),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Not(Box<Self>),
}
