use std::fmt;

use crate::{BijectivityFailure, MorphismFailure};

/// Errors returned by geometric and lattice operations in `toric-geom`.
#[derive(Debug)]
pub enum GeomError {
    /// Error propagated from the underlying `isl` Presburger / polyhedral solver.
    Isl(isl::IslError),
    /// Operation quota exceeded or cancelled inside `isl`.
    Limit(isl::LimitError),
    /// Vector, matrix, or polyhedron dimensions did not match.
    DimensionMismatch { expected: usize, actual: usize },
    /// Two geometric objects live in different ambient metric spaces.
    SpaceMismatch,
    /// Two geometric objects belong to different `isl::Context` instances.
    ContextMismatch,
    /// Gram matrix was not symmetric.
    NonSymmetricGram,
    /// Gram matrix was not strictly positive definite.
    NonPositiveDefiniteGram,
    /// Lattice basis matrix was singular (determinant zero) or not square.
    SingularLattice,
    /// Quotient `L_super / L_sub` requested when `L_sub` is not a sublattice of `L_super`.
    IncommensurateLattices,
    /// Congruence set does not represent a full-rank affine integer sublattice.
    NonLinearLatticeSet(String),
    /// Operation requires a bounded polytope (e.g., volume, tiling, or finite scanning).
    UnboundedPolytope,
    /// Operation requires a non-parametric polyhedron or domain.
    ParametricNotSupported(&'static str),
    /// A proposed graph or partition failed validation.
    Morphism(Box<MorphismFailure>),
    /// The morphism has no inverse on its declared target.
    NotBijective(Box<BijectivityFailure>),
    /// Invalid rational or geometric input (e.g., division by zero or zero scale factor).
    InvalidInput(String),
}

impl fmt::Display for GeomError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Isl(err) => write!(f, "isl error: {err}"),
            Self::Limit(err) => write!(f, "isl limit error: {err}"),
            Self::DimensionMismatch { expected, actual } => {
                write!(f, "dimension mismatch: expected {expected}, got {actual}")
            }
            Self::SpaceMismatch => write!(f, "ambient metric space mismatch"),
            Self::ContextMismatch => write!(f, "isl context mismatch"),
            Self::NonSymmetricGram => write!(f, "Gram matrix must be symmetric"),
            Self::NonPositiveDefiniteGram => {
                write!(f, "Gram matrix must be strictly positive definite")
            }
            Self::SingularLattice => {
                write!(f, "lattice basis matrix must be square and invertible")
            }
            Self::IncommensurateLattices => {
                write!(
                    f,
                    "lattices are not commensurate (sublattice relation does not hold)"
                )
            }
            Self::NonLinearLatticeSet(msg) => write!(f, "non-lattice congruence set: {msg}"),
            Self::UnboundedPolytope => write!(f, "operation requires a bounded polytope"),
            Self::ParametricNotSupported(op) => {
                write!(f, "parametric polyhedra are not supported by `{op}`")
            }
            Self::Morphism(failure) => failure.fmt(f),
            Self::NotBijective(failure) => failure.fmt(f),
            Self::InvalidInput(msg) => write!(f, "invalid geometric input: {msg}"),
        }
    }
}

impl std::error::Error for GeomError {}

impl From<MorphismFailure> for GeomError {
    fn from(failure: MorphismFailure) -> Self {
        Self::Morphism(Box::new(failure))
    }
}

impl From<BijectivityFailure> for GeomError {
    fn from(failure: BijectivityFailure) -> Self {
        Self::NotBijective(Box::new(failure))
    }
}

impl From<isl::IslError> for GeomError {
    fn from(err: isl::IslError) -> Self {
        Self::Isl(err)
    }
}

impl From<isl::LimitError> for GeomError {
    fn from(err: isl::LimitError) -> Self {
        Self::Limit(err)
    }
}

impl From<isl::ScanError> for GeomError {
    fn from(err: isl::ScanError) -> Self {
        Self::Isl(err.into())
    }
}

impl From<isl::LexOptError> for GeomError {
    fn from(err: isl::LexOptError) -> Self {
        Self::Isl(err.into())
    }
}

impl From<isl::MatrixError> for GeomError {
    fn from(err: isl::MatrixError) -> Self {
        Self::Isl(err.into())
    }
}

/// Convenience result alias for `toric-geom`.
pub type GeomResult<T> = Result<T, GeomError>;
