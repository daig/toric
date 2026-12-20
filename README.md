# `poly` — Geometric & Spectral Index-Set Programming Language

A statically verified, first-class index-set programming language built on the pure-Rust `isl` polyhedral engine (`#![forbid(unsafe_code)]`, Rust 2024 edition).

See [`docs/LANGUAGE_DESIGN.md`](docs/LANGUAGE_DESIGN.md) for the language motivation, mathematical foundations (inspired by Dex and Sinai Robins' *Fourier Analysis on Polytopes and the Geometry of Numbers*, `arXiv:2104.06407v7`), and locked-in architectural choices. See [`docs/DEV_LOG.md`](docs/DEV_LOG.md) for v1 implementation decisions and follow-up opportunities.

## Workspace Crates

| Crate | Role |
|---|---|
| [`crates/poly-geom`](crates/poly-geom) | Exact rational/Gram `AmbientSpace`, $\varepsilon$-slack NNC continuous polyhedra (`NncPoly`), canonical HNF `Lattice` & `CosetGroup` & exact Voronoi half-spaces, discrete `Dom` (`P @ L`), `packs`/`tiles` verifiers with witnesses, singularity-free `PolyFourier` ($\hat{1}_{\mathcal{P}}$), and polar-space Barvinok / Discrete Brion (`ehrhart_card`, `ehrhart_lex_rank`, `polynomial_sum`, `eval_exp_sum`). |
| [`crates/poly-ir`](crates/poly-ir) | 3-stage typed Core IR (Stage 0 spaces/lattices/normals, Stage 1 symbolic Presburger parameters, Stage 2 tables, recurrences, spectral kernels, and `Bandlimited` fields). |
| [`crates/poly-typeck`](crates/poly-typeck) | Presburger bounds checking with `sample_point()` counterexamples, piecewise partition verification, `packs`/`tiles`/Nyquist proofs, causal recurrence scheduling via `isl`, custom layout injectivity, and `closed_sum` analytic integrand validation under deterministic `with_max_operations` quotas. |
| [`crates/poly-eval`](crates/poly-eval) | Exact layout-independent reference interpreter and differential testing oracle (demand-driven topological recurrence evaluation, Discrete Brion vs. brute-force reduction modes, continuous Shannon reconstruction). |
| [`crates/poly-codegen`](crates/poly-codegen) | 3-tier physical storage layout lowering (`Affine` skewed `FixedBox`, `Packed` Ehrhart lex-ranking, `Custom`), `isl::Schedule` + `AstBuild` loop emission, $O(1)$ Brion/Ehrhart and `PolyFourier` codegen, and standalone `#![forbid(unsafe_code)]` `RustBackend` behind a `Backend` trait. |
| [`crates/poly-syntax`](crates/poly-syntax) | Zero-dependency `.poly` lexer, Pratt parser, AST-to-Core-IR lowering, and span-annotated error/counterexample diagnostics renderer. |
| [`crates/poly-cli`](crates/poly-cli) | `poly` CLI driver (`check`, `run`, `build`) verified across four flagship showcase programs. |

## Quickstart

```sh
# Run the full test suite (unit, property, differential rustc, and CLI example tests)
cargo test --offline

# Check a .poly program and print its geometric verification report
cargo run --offline -p poly-cli -- check examples/01_bcc_shannon_dealiasing.poly

# Evaluate a function in a .poly program (O(1) Discrete Brion at t = 1,000,000!)
cargo run --offline -p poly-cli -- run examples/03_robins_ehrhart_brion.poly --fn count --params 1000000

# Compile a .poly program to standalone, zero-dependency, safe Rust
cargo run --offline -p poly-cli -- build examples/04_wavefront_and_packed_tri.poly -o /tmp/wavefront.rs
rustc --edition 2024 --crate-type lib -O /tmp/wavefront.rs -o /tmp/libwavefront.rlib
```

## Flagship Examples (`examples/`)

- [`01_bcc_shannon_dealiasing.poly`](examples/01_bcc_shannon_dealiasing.poly) — 3D BCC truncated-octahedron Voronoi packing/1-tiling assertions, Kolountzakis zeros, continuous Shannon reconstruction, and 2× Minkowski-sum dealiasing.
- [`02_hexagonal_a2_sampling.poly`](examples/02_hexagonal_a2_sampling.poly) — 2D hexagonal $A_2$ rational Gram metric (`[[1, 1/2], [1/2, 1]]`), exact Voronoi hexagon, 4-multi-tiling assertion, and hexagonal `Bandlimited` reconstruction/dealiasing.
- [`03_robins_ehrhart_brion.poly`](examples/03_robins_ehrhart_brion.poly) — Robins Ex. 11.12 period-2 rational triangle `card(Tri[t])`, Ehrhart reciprocity `OpenTri[t]`, and $O(1)$ Discrete Brion exponential & polynomial `closed_sum`s.
- [`04_wavefront_and_packed_tri.poly`](examples/04_wavefront_and_packed_tri.poly) — Tiled 2D causal wavefront recurrence (`#[tile(4, 4)] rec dp`), zero-padding `#[layout(packed)]` lower-triangular table, and skewed banded `Affine` table.
