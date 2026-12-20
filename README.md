# `poly` — Geometric & Spectral Index-Set Programming Language

Built on top of the pure-Rust `isl` polyhedral engine.

See [`docs/LANGUAGE_DESIGN.md`](docs/LANGUAGE_DESIGN.md) for the language motivation,
semantic ontology, worked examples (including Robins `arXiv:2104.06407v7`), locked-in
architectural decisions, and staged implementation roadmap.

## Workspace Crates

- `crates/poly-geom` — Milestone 1 & 2: Continuous NNC rational polyhedra (`NncPoly`),
  Euclidean lattices with rational Gram metrics (`Lattice`, duals, coset quotients, Voronoi cells),
  discrete lattice domains (`Dom`), packing/tiling verification with counterexample witnesses,
  and spectral/symbolic engines (`fourier(P)`, Barvinok / Discrete Brion).
