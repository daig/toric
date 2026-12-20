//! Continuous Not-Necessarily-Closed (NNC) rational polyhedra (`NncPoly`).
//!
//! Backed by a rational `isl::Set` in `Q^{D+1}` where the last set dimension is an
//! `epsilon` slack variable (`0 <= epsilon <= 1`), downward-closed on `(0, 1]`.
//! A point `x ∈ Q^D` belongs to `P` iff there exists `epsilon > 0` such that
//! `(x, epsilon)` belongs to the backing `isl::Set`.
