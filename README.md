# `toric` — Geometric & Spectral Index-Set Programming Language

A statically verified, first-class index-set programming language built on the pure-Rust [`isl`](isl) polyhedral engine submodule (`#![forbid(unsafe_code)]`, Rust 2024 edition), compiling verified geometric and spectral programs to standalone, zero-dependency safe Rust.

See [`docs/TUTORIAL.md`](docs/TUTORIAL.md) for a hands-on introduction, [`docs/LANGUAGE_DESIGN.md`](docs/LANGUAGE_DESIGN.md) for the mathematical foundations (inspired by Dex and Sinai Robins' *Fourier Analysis on Polytopes and the Geometry of Numbers*, `arXiv:2104.06407v7`) and architectural choices, and [`docs/DEV_LOG.md`](docs/DEV_LOG.md) for v1–v3.0 engineering notes.

## Defining Features — And Why `toric` Stands Alone

While simpler index-set and tensor abstractions can be modeled as libraries inside an existing host language, `toric` supports first-class geometric and compiler capabilities that do not fit cleanly into a library or DSL embedding:

1. **Silent Geometric Type Equivalence, Subtyping, & Counterexample Witnesses** — Types are indexed directly by rational-Gram ambient spaces (`Space<D>`), canonical HNF lattices (`Lattice`), $\varepsilon$-slack Not-Necessarily-Closed continuous polyhedra (`Poly`), Presburger domains (`Dom`), and piecewise quasi-affine morphisms (`Aff`). Semantically equal geometry—such as `Grid[N] \ Interior[N]` and `Boundary[N]`, or `Bandlimited<P | P, L, W>` and `Bandlimited<P, L, W>`—is **silently the same type** across all valid parameter fibers, with zero manual casts or proof transport. Subdomain indices coerce implicitly to supersets, piecewise `match` verifies exact set partitions ($\bigsqcup_i D_i = D$), `let q = f(p)` preserves the entangled joint graph relation $(p, q) \in \mathrm{graph}(f)$ across multi-index arithmetic, and failed obligations (`packs`, `tiles`, Nyquist, bounds, partitions, bijectivity, bank-swizzle collisions) report **concrete counterexample points** under deterministic solver budgets. *In an embedding, dependent hosts treat distinct set expressions as definitionally unequal without manual transport proofs, while general SMT-refinement hosts lack exact $\varepsilon$-slack NNC topology (open interiors, Minkowski sums/differences, Voronoi cells, HNF duals) and geometric witness synthesis.*
2. **Three-Stage Stratification with Runtime-to-Type Fiber Promotion** — `toric` enforces a three-level phase discipline separating compile-time concrete geometry (**Stage 0**: dimensions, rational Gram metrics, lattice bases, facet normals, finite coset quotients), symbolic runtime integer bounds and similarities (**Stage 1**: `[N, t]`, plus dynamic `#[param] let n = expr;` existential unpacking with two-sided Euclidean `if`/`else` refinement), and runtime computation (**Stage 2**). Crucially, runtime loop indices promote directly into Stage-1 parameters inside correlated fibers: `for y in ConvDom[N] => card(pair_sum[N].fiber(y))` and `closed_sum [i, j] in f.fiber(y) => ...` compile ahead of time into loop-free $O(1)$ chamber-wise formulas parameterized by `y`, with scope non-escape checked statically. *Const-generic and template embeddings (Rust, C++ CuTe) collapse Stage 1 into Stage 0—ruling out dynamic unpacking and runtime fiber domains—while full dependent type systems collapse Stage 0 and Stage 1 together, losing the linearity boundary that keeps ahead-of-time chamber compilation decidable.*
3. **White-Box Symbolic Reduction Collapse with Static $O(1)$ Guarantees (`closed_sum`)** — `closed_sum n in D => body` inspects the integrand structure directly, automatically hoists arbitrary loop-invariant expressions (such as outer `fourier(P)(xi)` calls), verifies that dependence on `n` stays within the polynomial–exponential/trigonometric Discrete Brion ring, and compiles $O(N^d)$ lattice sums into **$O(1)$ Ehrhart quasi-polynomials or singularity-free unimodular vertex-cone series**—rejecting non-analytic integrands (such as runtime table reads or quadratic phases) at compile time with span-pinpointed diagnostics. *In a host language, higher-order combinators receive black-box closures (`Index<D> -> Complex`) whose extensional type cannot distinguish an analytically collapsible integrand from an arbitrary runtime function without forcing users into a separate AST sub-DSL.*
4. **Whole-Nest Declarative Recurrences & Verified Wavefront Scheduling (`rec`)** — `rec dp: D => T = match p in D { ... }` expresses self-referential spatial equations (including zero-copy contravariant `.at(f)` stencil views) while statically preventing the in-flight recurrence handle from escaping as an opaque table value. Because every self-read is visible to the compiler, `toric` extracts the exact Presburger producer$\to$consumer dependence relation, proves strict lexicographic causality (with concrete cycle and timestamp counterexamples on failure), validates or synthesizes tiled wavefront schedules (`#[schedule(s)] #[tile(...)]`), and discovers parallel `coincident` loop bands automatically. *Embedded fixed-point combinators either permit unverified divergence/memoization or require manual well-founded termination measures, giving up both zero-annotation causality proofs and polyhedral loop-nest synthesis.*
5. **Type-Driven Ahead-of-Time Kernel Synthesis & Layout-Erased Storage (`#[layout(...)]`)** — Geometric types in `toric` actively drive compile-time code generation before erasing at runtime: `fourier(P)` and `hausdorff_fourier(P)` compile exact face posets and vertex cones into singularity-free Hybrid Brion + Opitz matrix-exponential kernels; `facet_sum` and `coset_sum` unroll over oriented exterior $(k-1)$-facets and quotient cosets while specializing each arm's Stage-0 geometry; and `#[layout(affine | packed | coset(...) | custom(m))]` lowers tables into skewed `FixedBox` buffers, zero-padding Ehrhart lexicographic rankers, multi-buffer coset splits, or injectivity-verified CuTe bank-swizzled layouts—all while keeping physical storage layout completely erased from logical type equality (`D => T`). *Erased refinement systems discard index geometry too early to synthesize kernels, layouts, or polyhedral loop ASTs, whereas runtime domain libraries pay dynamic polyhedral and dispatch overhead.*

## Workspace Crates

| Crate | Role |
|---|---|
| [`crates/toric-geom`](crates/toric-geom) | Exact rational/Gram `AmbientSpace`, $\varepsilon$-slack NNC continuous polyhedra (`NncPoly`, intrinsic Hausdorff measure, oriented facets, polar duals), canonical HNF `Lattice` & Fincke–Pohst invariants, Pontryagin-dual `CosetGroup`, discrete `Dom` & piecewise quasi-affine `Morphism`, `packs`/`tiles` verifiers with witnesses, singularity-free `PolyFourier` ($\hat{1}_{\mathcal{P}}$), and the polar-space `brion` engine (`DiscreteBrion`, `ehrhart_card`, `ehrhart_lex_rank`). |
| [`crates/toric-ir`](crates/toric-ir) | 3-stage typed Core IR (Stage 0 spaces/lattices/cosets/normals, Stage 1 symbolic Presburger parameters & morphisms, Stage 2 tables, pullback/adjoint views, recurrences, oscillatory `closed_sum` plans, spectral kernels, and `Bandlimited` fields). |
| [`crates/toric-typeck`](crates/toric-typeck) | Presburger bounds checking with `sample_point()` counterexamples, piecewise partition verification, `packs`/`tiles`/Nyquist proofs, `#[param] let` & `f.fiber(y)` parameter promotion, causal recurrence scheduling via `isl`, custom morphism layout injectivity, and `closed_sum` analytic integrand validation under deterministic `with_max_operations` quotas. |
| [`crates/toric-eval`](crates/toric-eval) | Exact layout-independent reference interpreter and differential testing oracle (demand-driven topological recurrence evaluation, Discrete Brion vs. brute-force reduction modes, continuous Shannon reconstruction). |
| [`crates/toric-codegen`](crates/toric-codegen) | Decoupled physical storage layout lowering (`AffineBox`, `PackedEhrhart`, `CosetSplit`, `CustomAffine`), `isl::Schedule` + `AstBuild` loop emission, glass-box `toric inspect` math rendering, $O(1)$ Brion/Ehrhart and `PolyFourier` codegen, and standalone `#![forbid(unsafe_code)]` `RustBackend` behind a `Backend` trait. |
| [`crates/toric-syntax`](crates/toric-syntax) | Zero-dependency `.toric` lexer, error-recovering Pratt parser, multi-file `import` & `SourceMap`, comment-preserving `toric fmt`, AST-to-Core-IR lowering, and multi-span counterexample diagnostics renderer. |
| [`crates/toric-cli`](crates/toric-cli) | `toric` CLI driver (`check`, `inspect`, `test`, `run`, `repl`, `fmt`, `build`) verified across eight flagship showcase programs. |

## Quickstart

```sh
# Ensure the `isl` git submodule is initialized (or clone with `--recurse-submodules`)
git submodule update --init

# Run the full test suite (unit, property, differential rustc, and CLI example tests)
cargo test --offline

# Check a .toric program or execute self-contained `test` blocks across all examples
cargo run --offline -p toric-cli -- check examples/01_bcc_shannon_dealiasing.toric
cargo run --offline -p toric-cli -- test examples

# Inspect synthesized Ehrhart polynomials, Brion cone plans, layouts, and schedules
cargo run --offline -p toric-cli -- inspect examples/08_affine_morphisms_adjoints_cute.toric

# Evaluate a function in a .toric program (O(1) Discrete Brion at t = 1,000,000!)
cargo run --offline -p toric-cli -- run examples/03_robins_ehrhart_brion.toric --fn count --params 1000000

# Compile a .toric program to standalone, zero-dependency, safe Rust
cargo run --offline -p toric-cli -- build examples/04_wavefront_and_packed_tri.toric -o /tmp/wavefront.rs
rustc --edition 2024 --crate-type lib -O /tmp/wavefront.rs -o /tmp/libwavefront.rlib
```

## Flagship Examples (`examples/`)

- [`01_bcc_shannon_dealiasing.toric`](examples/01_bcc_shannon_dealiasing.toric) — 3D BCC truncated-octahedron Voronoi packing/1-tiling assertions, Kolountzakis zeros, continuous Shannon reconstruction, and 2× Minkowski-sum dealiasing.
- [`02_hexagonal_a2_sampling.toric`](examples/02_hexagonal_a2_sampling.toric) — 2D hexagonal $A_2$ rational Gram metric (`[[1, 1/2], [1/2, 1]]`), exact Voronoi hexagon, 4-multi-tiling assertion, and hexagonal `Bandlimited` reconstruction/dealiasing.
- [`03_robins_ehrhart_brion.toric`](examples/03_robins_ehrhart_brion.toric) — Robins Ex. 11.12 period-2 rational triangle `card(Tri[t])`, Ehrhart reciprocity `OpenTri[t]`, and $O(1)$ Discrete Brion exponential & polynomial `closed_sum`s.
- [`04_wavefront_and_packed_tri.toric`](examples/04_wavefront_and_packed_tri.toric) — Tiled 2D causal wavefront recurrence (`#[tile(4, 4)] rec dp`), zero-padding `#[layout(packed)]` lower-triangular table, and skewed banded `Affine` table.
- [`05_permutohedron_stokes_polar.toric`](examples/05_permutohedron_stokes_polar.toric) — Lower-dimensional intrinsic Hausdorff volume/Fourier transforms on the 2D permutohedron $P_3 \subset \mathbb{R}^3$, polar duality, and Stokes' theorem via static `facet_sum`.
- [`06_cosets_congruences_dft.toric`](examples/06_cosets_congruences_dft.toric) — Finite lattice quotients (`L_fine / L_coarse`), Pontryagin dual characters & cyclic convolution, periodic-weight $O(1)$ Brion collapse via `coset_sum`, and multi-buffer `#[layout(coset(...))]`.
- [`07_poisson_hilbert_e8.toric`](examples/07_poisson_hilbert_e8.toric) — Parametric Fourier similarities, runtime `#[param] let` unpacking with flow-sensitive `if` refinement, `Bandlimited` Hilbert-space algebra & Parseval inner products, and exact 8D $E_8$ Fincke–Pohst invariants.
- [`08_affine_morphisms_adjoints_cute.toric`](examples/08_affine_morphisms_adjoints_cute.toric) — Piecewise quasi-affine morphisms (`aff`), zero-copy `.at(f)` views & scatter-free `.push_add(f)` linear adjoints, $O(1)$ fiber partition/Brion sums over `f.fiber(y)`, halo synthesis, CuTe bank-swizzled `#[layout(custom(m))]`, and parallel tiled `#[schedule(s)]` wavefronts.
