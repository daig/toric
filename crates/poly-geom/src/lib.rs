//! `poly-geom` — Continuous NNC polyhedra, rational-Gram Euclidean lattices,
//! discrete lattice domains, and geometric verification primitives on top of `isl`.

pub mod barvinok;
pub mod complex;
pub mod constraint;
pub mod dom;
pub mod error;
pub mod fourier;
pub mod lattice;
pub mod nnc;
pub mod rat;
pub mod space;
pub mod verify;

pub use complex::Complex;
pub use constraint::{ConstraintRel, HalfSpace, ParamHalfSpace};
pub use error::{GeomError, GeomResult};
pub use rat::{Rat, RatMat, RatVec};
pub use space::AmbientSpace;

pub use dom::{CoverageError, Dom};
pub use lattice::{CosetGroup, Lattice};
pub use nnc::NncPoly;
pub use verify::{OverlapWitness, TilingFailure, packs, tiles};
