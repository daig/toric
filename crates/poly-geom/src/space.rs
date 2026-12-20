use crate::error::{GeomError, GeomResult};
use crate::rat::{Rat, RatMat, RatVec};

/// Ambient `D`-dimensional Euclidean space equipped with an exact rational Gram matrix `G`.
///
/// For standard Cartesian coordinates, `G = I_D` (`AmbientSpace::euclidean(d)`).
/// For lattices whose Euclidean basis contains irrationals (such as the 2D hexagonal
/// lattice `A_2`, where `M = [[1, 1/2], [0, sqrt(3)/2]]`), storing the exact rational
/// Gram matrix `G = M^T M = [[1, 1/2], [1/2, 1]]` keeps inner products, dual lattices
/// (`G^{-1} B^{-T}`), and Voronoi half-spaces 100% exact over `Q`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AmbientSpace {
    dim: usize,
    gram: RatMat,
    gram_inv: RatMat,
    gram_det: Rat,
}

impl AmbientSpace {
    /// Standard `dim`-dimensional Euclidean space (`G = I_dim`).
    pub fn euclidean(dim: usize) -> Self {
        Self {
            dim,
            gram: RatMat::identity(dim),
            gram_inv: RatMat::identity(dim),
            gram_det: Rat::one(),
        }
    }

    /// Ambient space with custom symmetric positive-definite rational Gram matrix `G`.
    pub fn with_gram(gram: RatMat) -> GeomResult<Self> {
        if !gram.is_symmetric() {
            return Err(GeomError::NonSymmetricGram);
        }
        if !gram.is_positive_definite() {
            return Err(GeomError::NonPositiveDefiniteGram);
        }
        let dim = gram.rows();
        let gram_det = gram.det()?;
        let gram_inv = gram.inv()?;
        Ok(Self {
            dim,
            gram,
            gram_inv,
            gram_det,
        })
    }

    /// 2D ambient metric space for the hexagonal lattice `A_2`: `G = [[1, 1/2], [1/2, 1]]`.
    pub fn hexagonal_a2() -> Self {
        let gram = RatMat::from_rows(vec![
            vec![Rat::one(), Rat::new(1, 2)],
            vec![Rat::new(1, 2), Rat::one()],
        ])
        .expect("A2 Gram matrix is well-formed");
        Self::with_gram(gram).expect("A2 Gram matrix is SPD")
    }

    pub fn dim(&self) -> usize {
        self.dim
    }

    pub fn gram(&self) -> &RatMat {
        &self.gram
    }

    pub fn gram_inv(&self) -> &RatMat {
        &self.gram_inv
    }

    /// Exact determinant `det(G) > 0` (`sqrt(det(G))` is the coordinate-to-Euclidean volume factor).
    pub fn gram_det(&self) -> &Rat {
        &self.gram_det
    }

    pub fn is_euclidean(&self) -> bool {
        self.gram == RatMat::identity(self.dim)
    }

    /// Exact inner product `<u, v>_G = u^T G v`.
    pub fn inner_product(&self, u: &RatVec, v: &RatVec) -> GeomResult<Rat> {
        if u.len() != self.dim {
            return Err(GeomError::DimensionMismatch {
                expected: self.dim,
                actual: u.len(),
            });
        }
        if v.len() != self.dim {
            return Err(GeomError::DimensionMismatch {
                expected: self.dim,
                actual: v.len(),
            });
        }
        let gv = self.gram.mul_vec(v)?;
        u.dot(&gv)
    }

    /// Exact squared Euclidean norm `||u||_G^2 = u^T G u`.
    pub fn norm_squared(&self, u: &RatVec) -> GeomResult<Rat> {
        self.inner_product(u, u)
    }

    /// Dual inner product `u^T G^{-1} v`.
    pub fn dual_inner_product(&self, u: &RatVec, v: &RatVec) -> GeomResult<Rat> {
        if u.len() != self.dim {
            return Err(GeomError::DimensionMismatch {
                expected: self.dim,
                actual: u.len(),
            });
        }
        if v.len() != self.dim {
            return Err(GeomError::DimensionMismatch {
                expected: self.dim,
                actual: v.len(),
            });
        }
        let ginv_v = self.gram_inv.mul_vec(v)?;
        u.dot(&ginv_v)
    }
}
