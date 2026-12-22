use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::error::{GeomError, GeomResult};

/// Exact normalized rational number `num / den` (`den > 0`, `gcd(|num|, den) == 1`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Rat {
    num: BigInt,
    den: BigInt,
}

impl Rat {
    /// Creates a normalized rational `num / den`.
    ///
    /// # Panics
    ///
    /// Panics if `den == 0`.
    pub fn new(num: impl Into<BigInt>, den: impl Into<BigInt>) -> Self {
        Self::try_new(num, den).expect("rational denominator must be nonzero")
    }

    /// Creates a normalized rational `num / den`, returning an error if `den == 0`.
    pub fn try_new(num: impl Into<BigInt>, den: impl Into<BigInt>) -> GeomResult<Self> {
        let mut num = num.into();
        let mut den = den.into();
        if den.is_zero() {
            return Err(GeomError::InvalidInput(
                "division by zero in Rat::try_new".to_owned(),
            ));
        }
        if num.is_zero() {
            return Ok(Self {
                num: BigInt::zero(),
                den: BigInt::one(),
            });
        }
        if den.is_negative() {
            num = -num;
            den = -den;
        }
        let g = num.abs().gcd(&den);
        Ok(Self {
            num: num / &g,
            den: den / g,
        })
    }

    pub fn from_int(value: impl Into<BigInt>) -> Self {
        Self {
            num: value.into(),
            den: BigInt::one(),
        }
    }

    pub fn zero() -> Self {
        Self::from_int(0)
    }

    pub fn one() -> Self {
        Self::from_int(1)
    }

    pub fn num(&self) -> &BigInt {
        &self.num
    }

    pub fn den(&self) -> &BigInt {
        &self.den
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_one(&self) -> bool {
        self.num.is_one() && self.den.is_one()
    }

    pub fn is_positive(&self) -> bool {
        self.num.is_positive()
    }

    pub fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    pub fn is_integer(&self) -> bool {
        self.den.is_one()
    }

    pub fn abs(&self) -> Self {
        Self {
            num: self.num.abs(),
            den: self.den.clone(),
        }
    }

    pub fn inv(&self) -> GeomResult<Self> {
        Self::try_new(self.den.clone(), self.num.clone())
    }

    pub fn floor(&self) -> BigInt {
        self.num.div_floor(&self.den)
    }

    pub fn ceil(&self) -> BigInt {
        let neg = -&self.num;
        -neg.div_floor(&self.den)
    }

    pub fn to_f64(&self) -> f64 {
        if let (Some(n), Some(d)) = (self.num.to_f64(), self.den.to_f64())
            && n.is_finite()
            && d.is_finite()
            && d != 0.0
        {
            return n / d;
        }
        // Fallback for very large numerator/denominator: scale by bit length difference.
        let n_bits = self.num.bits();
        let d_bits = self.den.bits();
        let shift = n_bits.max(d_bits).saturating_sub(53);
        let n_scaled = (&self.num >> shift).to_f64().unwrap_or(0.0);
        let d_scaled = (&self.den >> shift).to_f64().unwrap_or(1.0);
        n_scaled / d_scaled
    }

    /// Converts a finite `isl::Val` into an exact `Rat`. Returns `None` for NaN or infinities.
    pub fn from_isl_val(val: &isl::Val) -> Option<Self> {
        if !val.is_finite() {
            return None;
        }
        let s = val.to_str().ok()?;
        let s = s.trim();
        if let Some((n_str, d_str)) = s.split_once('/') {
            let num = n_str.trim().parse::<BigInt>().ok()?;
            let den = d_str.trim().parse::<BigInt>().ok()?;
            Self::try_new(num, den).ok()
        } else {
            let num = s.parse::<BigInt>().ok()?;
            Some(Self::from_int(num))
        }
    }

    /// Converts this `Rat` into an `isl::Val` in `ctx`.
    pub fn to_isl_val(&self, ctx: &isl::Context) -> GeomResult<isl::Val> {
        if self.is_integer() {
            if let Some(v) = self.num.to_i64() {
                return Ok(ctx.val(v));
            }
            let s = self.num.to_string();
            return isl::Val::read_from_str(ctx, &s).map_err(|e| GeomError::Isl(e.into()));
        }
        if let (Some(n), Some(d)) = (self.num.to_i64(), self.den.to_i64()) {
            return Ok(ctx.val_fraction(n, d));
        }
        let s = format!("{}/{}", self.num, self.den);
        isl::Val::read_from_str(ctx, &s).map_err(|e| GeomError::Isl(e.into()))
    }
}

impl From<i64> for Rat {
    fn from(value: i64) -> Self {
        Self::from_int(value)
    }
}

impl From<i32> for Rat {
    fn from(value: i32) -> Self {
        Self::from_int(value)
    }
}

impl From<BigInt> for Rat {
    fn from(value: BigInt) -> Self {
        Self::from_int(value)
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl Neg for &Rat {
    type Output = Rat;
    fn neg(self) -> Rat {
        Rat {
            num: -&self.num,
            den: self.den.clone(),
        }
    }
}

impl Neg for Rat {
    type Output = Rat;
    fn neg(self) -> Rat {
        -&self
    }
}

impl Add for &Rat {
    type Output = Rat;
    fn add(self, rhs: &Rat) -> Rat {
        Rat::new(
            &self.num * &rhs.den + &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
    }
}

impl Add for Rat {
    type Output = Rat;
    fn add(self, rhs: Rat) -> Rat {
        &self + &rhs
    }
}

impl Sub for &Rat {
    type Output = Rat;
    fn sub(self, rhs: &Rat) -> Rat {
        Rat::new(
            &self.num * &rhs.den - &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
    }
}

impl Sub for Rat {
    type Output = Rat;
    fn sub(self, rhs: Rat) -> Rat {
        &self - &rhs
    }
}

impl Mul for &Rat {
    type Output = Rat;
    fn mul(self, rhs: &Rat) -> Rat {
        Rat::new(&self.num * &rhs.num, &self.den * &rhs.den)
    }
}

impl Mul for Rat {
    type Output = Rat;
    fn mul(self, rhs: Rat) -> Rat {
        &self * &rhs
    }
}

impl Div for &Rat {
    type Output = Rat;
    fn div(self, rhs: &Rat) -> Rat {
        assert!(!rhs.is_zero(), "division by zero in Rat");
        Rat::new(&self.num * &rhs.den, &self.den * &rhs.num)
    }
}

impl Div for Rat {
    type Output = Rat;
    fn div(self, rhs: Rat) -> Rat {
        &self / &rhs
    }
}

/// Exact rational vector in `Q^d`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RatVec(Vec<Rat>);

impl fmt::Display for RatVec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[")?;
        for (i, coordinate) in self.0.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{coordinate}")?;
        }
        write!(f, "]")
    }
}

impl RatVec {
    pub fn new(entries: Vec<Rat>) -> Self {
        Self(entries)
    }

    pub fn zeros(dim: usize) -> Self {
        Self(vec![Rat::zero(); dim])
    }

    pub fn from_ints(entries: &[i64]) -> Self {
        Self(entries.iter().copied().map(Rat::from_int).collect())
    }

    pub fn from_bigints(entries: &[BigInt]) -> Self {
        Self(entries.iter().cloned().map(Rat::from_int).collect())
    }

    pub fn unit(dim: usize, axis: usize) -> Self {
        assert!(axis < dim, "unit axis out of range");
        let mut entries = vec![Rat::zero(); dim];
        entries[axis] = Rat::one();
        Self(entries)
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn as_slice(&self) -> &[Rat] {
        &self.0
    }

    pub fn into_vec(self) -> Vec<Rat> {
        self.0
    }

    pub fn is_zero(&self) -> bool {
        self.0.iter().all(Rat::is_zero)
    }

    pub fn is_integer(&self) -> bool {
        self.0.iter().all(Rat::is_integer)
    }

    pub fn to_bigints(&self) -> Option<Vec<BigInt>> {
        if !self.is_integer() {
            return None;
        }
        Some(self.0.iter().map(|r| r.num().clone()).collect())
    }

    pub fn add(&self, other: &Self) -> GeomResult<Self> {
        if self.len() != other.len() {
            return Err(GeomError::DimensionMismatch {
                expected: self.len(),
                actual: other.len(),
            });
        }
        Ok(Self(
            self.0.iter().zip(&other.0).map(|(a, b)| a + b).collect(),
        ))
    }

    pub fn sub(&self, other: &Self) -> GeomResult<Self> {
        if self.len() != other.len() {
            return Err(GeomError::DimensionMismatch {
                expected: self.len(),
                actual: other.len(),
            });
        }
        Ok(Self(
            self.0.iter().zip(&other.0).map(|(a, b)| a - b).collect(),
        ))
    }

    pub fn neg(&self) -> Self {
        Self(self.0.iter().map(|a| -a).collect())
    }

    pub fn scale(&self, factor: &Rat) -> Self {
        Self(self.0.iter().map(|a| a * factor).collect())
    }

    pub fn dot(&self, other: &Self) -> GeomResult<Rat> {
        if self.len() != other.len() {
            return Err(GeomError::DimensionMismatch {
                expected: self.len(),
                actual: other.len(),
            });
        }
        Ok(self
            .0
            .iter()
            .zip(&other.0)
            .fold(Rat::zero(), |acc, (a, b)| &acc + &(a * b)))
    }

    /// Returns the least common positive denominator `D` and integer entries `D * self`.
    pub fn clear_denominators(&self) -> (Vec<BigInt>, BigInt) {
        let mut lcm = BigInt::one();
        for entry in &self.0 {
            lcm = lcm.lcm(entry.den());
        }
        let ints = self
            .0
            .iter()
            .map(|entry| entry.num() * (&lcm / entry.den()))
            .collect();
        (ints, lcm)
    }

    pub fn to_f64_vec(&self) -> Vec<f64> {
        self.0.iter().map(Rat::to_f64).collect()
    }
}

impl std::ops::Index<usize> for RatVec {
    type Output = Rat;
    fn index(&self, index: usize) -> &Self::Output {
        &self.0[index]
    }
}

/// Exact rational matrix in `Q^{rows x cols}` stored in row-major order.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RatMat {
    rows: usize,
    cols: usize,
    data: Vec<Rat>,
}

impl RatMat {
    pub fn zeros(rows: usize, cols: usize) -> Self {
        Self {
            rows,
            cols,
            data: vec![Rat::zero(); rows * cols],
        }
    }

    pub fn identity(dim: usize) -> Self {
        let mut mat = Self::zeros(dim, dim);
        for i in 0..dim {
            mat.set(i, i, Rat::one());
        }
        mat
    }

    pub fn from_rows(rows: Vec<Vec<Rat>>) -> GeomResult<Self> {
        let r = rows.len();
        let c = rows.first().map_or(0, Vec::len);
        let mut data = Vec::with_capacity(r * c);
        for row in rows {
            if row.len() != c {
                return Err(GeomError::DimensionMismatch {
                    expected: c,
                    actual: row.len(),
                });
            }
            data.extend(row);
        }
        Ok(Self {
            rows: r,
            cols: c,
            data,
        })
    }

    pub fn from_int_rows(rows: &[&[i64]]) -> GeomResult<Self> {
        let converted = rows
            .iter()
            .map(|row| row.iter().copied().map(Rat::from_int).collect())
            .collect();
        Self::from_rows(converted)
    }

    pub fn from_cols(cols: Vec<Vec<Rat>>) -> GeomResult<Self> {
        let c = cols.len();
        let r = cols.first().map_or(0, Vec::len);
        for col in &cols {
            if col.len() != r {
                return Err(GeomError::DimensionMismatch {
                    expected: r,
                    actual: col.len(),
                });
            }
        }
        let mut mat = Self::zeros(r, c);
        for (j, col) in cols.into_iter().enumerate() {
            for (i, val) in col.into_iter().enumerate() {
                mat.set(i, j, val);
            }
        }
        Ok(mat)
    }

    pub fn from_int_cols(cols: &[&[i64]]) -> GeomResult<Self> {
        let converted = cols
            .iter()
            .map(|col| col.iter().copied().map(Rat::from_int).collect())
            .collect();
        Self::from_cols(converted)
    }

    pub fn rows(&self) -> usize {
        self.rows
    }

    pub fn cols(&self) -> usize {
        self.cols
    }

    pub fn get(&self, r: usize, c: usize) -> &Rat {
        &self.data[r * self.cols + c]
    }

    pub fn set(&mut self, r: usize, c: usize, val: Rat) {
        self.data[r * self.cols + c] = val;
    }

    pub fn row(&self, r: usize) -> RatVec {
        let start = r * self.cols;
        RatVec::new(self.data[start..start + self.cols].to_vec())
    }

    pub fn col(&self, c: usize) -> RatVec {
        let mut entries = Vec::with_capacity(self.rows);
        for r in 0..self.rows {
            entries.push(self.get(r, c).clone());
        }
        RatVec::new(entries)
    }

    pub fn is_integer(&self) -> bool {
        self.data.iter().all(Rat::is_integer)
    }

    pub fn scale(&self, factor: &Rat) -> Self {
        Self {
            rows: self.rows,
            cols: self.cols,
            data: self.data.iter().map(|v| v * factor).collect(),
        }
    }

    pub fn transpose(&self) -> Self {
        let mut out = Self::zeros(self.cols, self.rows);
        for r in 0..self.rows {
            for c in 0..self.cols {
                out.set(c, r, self.get(r, c).clone());
            }
        }
        out
    }

    pub fn mul_mat(&self, other: &Self) -> GeomResult<Self> {
        if self.cols != other.rows {
            return Err(GeomError::DimensionMismatch {
                expected: self.cols,
                actual: other.rows,
            });
        }
        let mut out = Self::zeros(self.rows, other.cols);
        for r in 0..self.rows {
            for c in 0..other.cols {
                let mut acc = Rat::zero();
                for k in 0..self.cols {
                    acc = &acc + &(self.get(r, k) * other.get(k, c));
                }
                out.set(r, c, acc);
            }
        }
        Ok(out)
    }

    pub fn mul_vec(&self, v: &RatVec) -> GeomResult<RatVec> {
        if self.cols != v.len() {
            return Err(GeomError::DimensionMismatch {
                expected: self.cols,
                actual: v.len(),
            });
        }
        let mut out = Vec::with_capacity(self.rows);
        for r in 0..self.rows {
            let mut acc = Rat::zero();
            for c in 0..self.cols {
                acc = &acc + &(self.get(r, c) * &v[c]);
            }
            out.push(acc);
        }
        Ok(RatVec::new(out))
    }

    pub fn is_symmetric(&self) -> bool {
        if self.rows != self.cols {
            return false;
        }
        for r in 0..self.rows {
            for c in (r + 1)..self.cols {
                if self.get(r, c) != self.get(c, r) {
                    return false;
                }
            }
        }
        true
    }

    /// Leading `k x k` submatrix.
    pub fn leading_submatrix(&self, k: usize) -> GeomResult<Self> {
        if k > self.rows || k > self.cols {
            return Err(GeomError::DimensionMismatch {
                expected: k,
                actual: self.rows.min(self.cols),
            });
        }
        let mut out = Self::zeros(k, k);
        for r in 0..k {
            for c in 0..k {
                out.set(r, c, self.get(r, c).clone());
            }
        }
        Ok(out)
    }

    /// Exact determinant via fraction-free / rational Gaussian elimination.
    pub fn det(&self) -> GeomResult<Rat> {
        if self.rows != self.cols {
            return Err(GeomError::DimensionMismatch {
                expected: self.rows,
                actual: self.cols,
            });
        }
        let n = self.rows;
        if n == 0 {
            return Ok(Rat::one());
        }
        let mut a = self.clone();
        let mut det = Rat::one();
        for col in 0..n {
            let Some(pivot_row) = (col..n).find(|&r| !a.get(r, col).is_zero()) else {
                return Ok(Rat::zero());
            };
            if pivot_row != col {
                for j in col..n {
                    let tmp = a.get(col, j).clone();
                    a.set(col, j, a.get(pivot_row, j).clone());
                    a.set(pivot_row, j, tmp);
                }
                det = -det;
            }
            let pivot = a.get(col, col).clone();
            det = &det * &pivot;
            for r in (col + 1)..n {
                let factor = a.get(r, col) / &pivot;
                if factor.is_zero() {
                    continue;
                }
                for j in (col + 1)..n {
                    let updated = a.get(r, j) - &(&factor * a.get(col, j));
                    a.set(r, j, updated);
                }
                a.set(r, col, Rat::zero());
            }
        }
        Ok(det)
    }

    /// Exact matrix inverse via Gauss-Jordan elimination.
    pub fn inv(&self) -> GeomResult<Self> {
        if self.rows != self.cols {
            return Err(GeomError::SingularLattice);
        }
        let n = self.rows;
        let mut a = self.clone();
        let mut inv = Self::identity(n);
        for col in 0..n {
            let Some(pivot_row) = (col..n).find(|&r| !a.get(r, col).is_zero()) else {
                return Err(GeomError::SingularLattice);
            };
            if pivot_row != col {
                for j in 0..n {
                    let tmp = a.get(col, j).clone();
                    a.set(col, j, a.get(pivot_row, j).clone());
                    a.set(pivot_row, j, tmp);

                    let tmp_i = inv.get(col, j).clone();
                    inv.set(col, j, inv.get(pivot_row, j).clone());
                    inv.set(pivot_row, j, tmp_i);
                }
            }
            let pivot = a.get(col, col).clone();
            for j in 0..n {
                let v = a.get(col, j) / &pivot;
                a.set(col, j, v);
                let vi = inv.get(col, j) / &pivot;
                inv.set(col, j, vi);
            }
            for r in 0..n {
                if r == col {
                    continue;
                }
                let factor = a.get(r, col).clone();
                if factor.is_zero() {
                    continue;
                }
                for j in 0..n {
                    let v = a.get(r, j) - &(&factor * a.get(col, j));
                    a.set(r, j, v);
                    let vi = inv.get(r, j) - &(&factor * inv.get(col, j));
                    inv.set(r, j, vi);
                }
            }
        }
        Ok(inv)
    }

    /// Exact Sylvester criterion for symmetric positive-definite matrices.
    pub fn is_positive_definite(&self) -> bool {
        if !self.is_symmetric() {
            return false;
        }
        for k in 1..=self.rows {
            match self.leading_submatrix(k).and_then(|sub| sub.det()) {
                Ok(d) if d.is_positive() => {}
                _ => return false,
            }
        }
        true
    }

    /// Clears denominators across all entries, returning `(integer_matrix_rows, common_den)`.
    pub fn clear_denominators(&self) -> (Vec<Vec<BigInt>>, BigInt) {
        let mut lcm = BigInt::one();
        for entry in &self.data {
            lcm = lcm.lcm(entry.den());
        }
        let mut rows = Vec::with_capacity(self.rows);
        for r in 0..self.rows {
            let mut row = Vec::with_capacity(self.cols);
            for c in 0..self.cols {
                let entry = self.get(r, c);
                row.push(entry.num() * (&lcm / entry.den()));
            }
            rows.push(row);
        }
        (rows, lcm)
    }

    /// Computes the canonical **column Hermite Normal Form** `(H, U)` for a full-rank
    /// rational matrix `M` (after clearing its common positive denominator `D`):
    ///
    /// - `M * U = H` where `U ∈ GL_d(Z)` is unimodular (`|det(U)| == 1`).
    /// - `D * H` is lower-triangular with strictly positive diagonal entries `(D*H)_{i,i} > 0`
    ///   and off-diagonal entries `0 <= (D*H)_{i,j} < (D*H)_{i,i}` for `j < i`.
    ///
    /// Because `H * Z^d = M * U * Z^d = M * Z^d`, `H` is the unique canonical column basis
    /// for the lattice generated by the columns of `M`.
    pub fn column_hnf(&self) -> GeomResult<(Self, Self)> {
        if self.rows != self.cols {
            return Err(GeomError::SingularLattice);
        }
        let n = self.rows;
        if n == 0 {
            return Ok((Self::identity(0), Self::identity(0)));
        }
        let (mut a, denom) = self.clear_denominators();
        let mut u: Vec<Vec<BigInt>> = (0..n)
            .map(|r| {
                (0..n)
                    .map(|c| {
                        if r == c {
                            BigInt::one()
                        } else {
                            BigInt::zero()
                        }
                    })
                    .collect()
            })
            .collect();

        // Column operations so `a` becomes lower-triangular with positive diagonal
        // and `0 <= a[i][j] < a[i][i]` for `j < i`.
        for i in 0..n {
            // Ensure at least one nonzero entry in row `i` among columns `i..n`.
            if (i..n).all(|c| a[i][c].is_zero()) {
                return Err(GeomError::SingularLattice);
            }
            // Eliminate entries in row `i` to the right of column `i` via Euclidean column ops.
            loop {
                // Find column in `i..n` with smallest positive |a[i][c]|.
                let pivot = (i..n)
                    .filter(|&c| !a[i][c].is_zero())
                    .min_by(|&c1, &c2| a[i][c1].abs().cmp(&a[i][c2].abs()))
                    .ok_or(GeomError::SingularLattice)?;
                if pivot != i {
                    swap_cols(&mut a, i, pivot);
                    swap_cols(&mut u, i, pivot);
                }
                if a[i][i].is_negative() {
                    negate_col(&mut a, i);
                    negate_col(&mut u, i);
                }
                let mut any_nonzero_right = false;
                for c in (i + 1)..n {
                    if !a[i][c].is_zero() {
                        let q = a[i][c].div_floor(&a[i][i]);
                        add_scaled_col(&mut a, c, i, &-&q);
                        add_scaled_col(&mut u, c, i, &-&q);
                        if !a[i][c].is_zero() {
                            any_nonzero_right = true;
                        }
                    }
                }
                if !any_nonzero_right {
                    break;
                }
            }
            // Reduce columns to the left (`0..i`) modulo `a[i][i]` so `0 <= a[i][j] < a[i][i]`.
            let diag = a[i][i].clone();
            for j in 0..i {
                let q = a[i][j].div_floor(&diag);
                if !q.is_zero() {
                    add_scaled_col(&mut a, j, i, &-&q);
                    add_scaled_col(&mut u, j, i, &-&q);
                }
            }
        }

        let h_rows = a
            .into_iter()
            .map(|row| {
                row.into_iter()
                    .map(|val| Rat::new(val, denom.clone()))
                    .collect()
            })
            .collect();
        let u_rows = u
            .into_iter()
            .map(|row| row.into_iter().map(Rat::from_int).collect())
            .collect();
        Ok((Self::from_rows(h_rows)?, Self::from_rows(u_rows)?))
    }

    /// Converts `(D * self)` into an `isl::IntMat` along with the positive common denominator `D`.
    pub fn to_isl_int_mat(&self, ctx: &isl::Context) -> GeomResult<(isl::IntMat, BigInt)> {
        let (rows, denom) = self.clear_denominators();
        let mut mat = isl::IntMat::zero(ctx, self.rows, self.cols);
        for (r, row) in rows.into_iter().enumerate() {
            for (c, val) in row.into_iter().enumerate() {
                let isl_val = Rat::from_int(val).to_isl_val(ctx)?;
                mat = mat.set_element(r, c, isl_val);
            }
        }
        Ok((mat, denom))
    }

    /// Converts an `isl::IntMat` divided by `denom` into a `RatMat`.
    pub fn from_isl_int_mat(mat: &isl::IntMat, denom: &BigInt) -> GeomResult<Self> {
        let r = mat.rows();
        let c = mat.cols();
        let mut rows = Vec::with_capacity(r);
        for i in 0..r {
            let mut row = Vec::with_capacity(c);
            for j in 0..c {
                let v = Rat::from_isl_val(&mat.element(i, j)).ok_or_else(|| {
                    GeomError::InvalidInput("non-finite element in isl::IntMat".to_owned())
                })?;
                row.push(&v / &Rat::from_int(denom.clone()));
            }
            rows.push(row);
        }
        Self::from_rows(rows)
    }
}

fn swap_cols(mat: &mut [Vec<BigInt>], c1: usize, c2: usize) {
    for row in mat.iter_mut() {
        row.swap(c1, c2);
    }
}

fn negate_col(mat: &mut [Vec<BigInt>], c: usize) {
    for row in mat.iter_mut() {
        row[c] = -&row[c];
    }
}

fn add_scaled_col(mat: &mut [Vec<BigInt>], dst: usize, src: usize, factor: &BigInt) {
    for row in mat.iter_mut() {
        let delta = &row[src] * factor;
        row[dst] += delta;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rat_normalization_and_floor_ceil() {
        let r = Rat::new(-6, 4);
        assert_eq!(r, Rat::new(3, -2));
        assert_eq!(r.floor(), BigInt::from(-2));
        assert_eq!(r.ceil(), BigInt::from(-1));
        assert!(!r.is_integer());
    }

    #[test]
    fn mat_inv_det_and_spd() {
        // Hexagonal A2 Gram matrix [[1, 1/2], [1/2, 1]]
        let g = RatMat::from_rows(vec![
            vec![Rat::one(), Rat::new(1, 2)],
            vec![Rat::new(1, 2), Rat::one()],
        ])
        .unwrap();
        assert!(g.is_positive_definite());
        assert_eq!(g.det().unwrap(), Rat::new(3, 4));
        let g_inv = g.inv().unwrap();
        assert_eq!(g.mul_mat(&g_inv).unwrap(), RatMat::identity(2));
    }

    #[test]
    fn column_hnf_is_canonical() {
        // Robins Ex. 6.12: columns [1, 1] and [1, 4], det = 3.
        let m = RatMat::from_int_cols(&[&[1, 1], &[1, 4]]).unwrap();
        let (h, u) = m.column_hnf().unwrap();
        assert_eq!(m.mul_mat(&u).unwrap(), h);
        assert_eq!(u.det().unwrap().abs(), Rat::one());
        assert_eq!(h.det().unwrap(), Rat::from_int(3));
        // Unimodular post-multiplication produces identical HNF.
        let unimod = RatMat::from_int_cols(&[&[1, 2], &[0, 1]]).unwrap();
        let m2 = m.mul_mat(&unimod).unwrap();
        let (h2, _) = m2.column_hnf().unwrap();
        assert_eq!(h, h2);
    }
}
