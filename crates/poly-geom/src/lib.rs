//! `poly-geom` — Continuous NNC polyhedra, rational-Gram Euclidean lattices,
//! discrete lattice domains, and geometric verification primitives on top of `isl`.

#![forbid(unsafe_code)]

pub mod barvinok;
pub mod complex;
pub mod constraint;
pub mod dom;
pub mod error;
pub mod fourier;
pub mod lattice;
pub mod morphism;
pub mod nnc;
pub mod rat;
pub mod space;
pub mod verify;

pub use barvinok::{
    ChamberGenFn, DiscreteBrion, MAX_OSCILLATORY_DEGREE, UnimodularCone, ehrhart_card,
    ehrhart_lex_rank,
};
pub use complex::Complex;
pub use constraint::{ConstraintRel, HalfSpace, ParamHalfSpace, PresburgerExpr, PresburgerPred};
pub use dom::{AffCoordMode, CoverageError, Dom};
pub use error::{GeomError, GeomResult};
pub use fourier::{BrionVertexCone, FaceNode, FacePoset, FourierSimplex, PolyFourier};
pub use lattice::{CosetGroup, Lattice};
pub use morphism::{
    BijectivityFailure, InjectivityCollision, Morphism, MorphismFailure, MorphismPointWitness,
};
pub use nnc::NncPoly;
pub use rat::{Rat, RatMat, RatVec};
pub use space::AmbientSpace;
pub use verify::{OverlapWitness, TilingFailure, packs, tiles};
