# v1 Implementation Decisions & Lessons Learned

This log captures notable engineering choices, subtle mathematical discoveries, and concrete v2 follow-up opportunities encountered while implementing Milestones 1–5 of `toric`.

---

## 1. Key Mathematical & Systems Decisions Made During Development

### 1.1 Exact NNC Disjointification & Parametric Fiberwise Closure (`toric-geom::nnc`)
- **Finding:** Upstream `isl`'s `Set::make_disjoint()` and `Aff::try_relation(..., strict = true, rational = true)` encode strict inequalities via integer `row[0] -= 1`, which is exact over $\mathbb{Z}$ but unsound over $\mathbb{Q}$.
- **Resolution:** `NncPoly` uses the $\varepsilon$-slack rational `isl::Set` in $\mathbb{Q}^{d+1}$ ($0 \le \varepsilon \le 1$) for all set/topological ops, performs its own NNC disjointification inside `coord_volume` and `PolyFourier::compile`, and retains per-fiber slack feasibility in `closure()` and `rel_int()` so special parameter fibers (such as $t = 0$ on a dilated triangle) do not spuriously vanish or produce bogus closure points.

### 1.2 Packing Verification for Non-Convex & Lower-Dimensional Polyhedra (`toric-geom::verify`)
- **Finding:** While $\mathrm{int}(P - P) = \mathrm{int}(P) - \mathrm{int}(P)$ for convex $P$, non-convex unions or lower-dimensional spikes can make $\mathrm{int}(P - P)$ strictly larger than $\mathrm{int}(P) - \mathrm{int}(P)$, producing false overlap alarms.
- **Resolution:** `packs(poly, lattice)` computes `interior.minkowski_diff(&interior)` directly, which is exact for arbitrary NNC unions as well as convex polytopes. Multi-tiling (`tiles` with `level > 1`) splits open cells across the fundamental parallelepiped using open exteriors (`shifted_open.closure()?.complement()?`), cleanly ignoring measure-zero boundary hyperplanes.

### 1.3 Singularity-Free $\hat{1}_{\mathcal{P}}(\xi)$ via Hybrid Brion + Opitz Matrix Exponential (`toric-geom::fourier`)
- **Finding:** Robins' Ch. 8 Brion formula and Ch. 12 Combinatorial Divergence both suffer floating-point catastrophic cancellation in a narrow tube ($0 < |\langle w, \eta \rangle| \lesssim 10^{-8}$) approaching edge-orthogonal hyperplanes, even when exact singularities are handled piecewise.
- **Resolution:** `PolyFourier` extracts *both* the exact rational face poset (for Robins Thm. 12.4 `eval_combinatorial_divergence`) and Brion vertex cones (for Thm. 8.3 `eval_brion_generic`), while `PolyFourier::eval` evaluates simplices via direct divided differences away from singularities ($|\alpha_j - \alpha_k| > 0.25$) and **Opitz's upper-bidiagonal matrix exponential** with mean shift, scaling-and-squaring, and analytic diagonal refresh inside the tube. This achieves $< 10^{-12}$ accuracy uniformly across $\xi = 0$, exact edge hyperplanes, and $10^{-14}$ perturbations—verified against 32-point Duffy Gauss-Legendre quadrature and Kolountzakis zeros on 3D BCC and 2D hexagonal $A_2$ Voronoi cells.

### 1.4 Polar-Space Barvinok & Degenerate Fiber Perturbation (`toric-geom::brion`)
- **Finding:** Triangulating non-simple vertices and splitting high-determinant cones in **polar space** eliminates all inclusion-exclusion overhead (lower-dimensional intersections dualize to cones containing lines, whose generating functions vanish identically). For rational/parametric vertices, unimodular primal cones yield exact floor-div apices $u_j(p) = W \lceil W^{-1} v(p) \rceil$ as native `isl::MultiAff`s.
- **Resolution:** `DiscreteBrion` combines exact Hermite equality compression, LLL + centered-inverse-column cone splitting (strictly decreasing index in every dimension), multivariate Bernoulli/Todd Laurent expansion for `ehrhart_card`/`polynomial_sum`/`ehrhart_lex_rank`, and high-precision Laurent resonance evaluation in `eval_exp_sum`.

### 1.5 Strict Lexicographic Causality for `RecTable` (`toric-typeck`)
- **Finding:** `isl::ScheduleConstraints::set_validity(V)` enforces weak lexicographic validity (`S(src) <=_lex S(dst)`), which is insufficient alone to reject self-cycles or zero-distance dependence cycles.
- **Resolution:** `toric-typeck` explicitly verifies strict causality (`R ∩ { [src -> dst] : S(src) >=_lex S(dst) } == ∅`) on the synthesized schedule (and on any user `ScheduleHint::Affine`), rejecting cyclic recurrences with `TypeErrorKind::RecurrenceCycle`.

### 1.6 Standalone Zero-Dependency Rust Codegen (`toric-codegen`)
- **Finding:** Emitted code is verified end-to-end by invoking `rustc --edition 2024 -O` and differentially comparing against `toric-eval`. Exact `i128` polynomial evaluation avoids `i64` intermediate overflow on million-scale Ehrhart counts (`card(1_000_000)` averages ~0.62 ns/call; `closed_sum(100_000)` averages ~3.08 ns/call).

---

## 2. v1.1 Stabilization & Architecture Cleanup (Completed)

Stress-testing `toric` across all 15 chapters of Sinai Robins' *Fourier Analysis on Polytopes and the Geometry of Numbers* (`arXiv:2104.06407v7`) uncovered 11 concrete bugs and 4 geometric/codegen scaling bottlenecks, all resolved in the `v1.1` stabilization pass:

1. **Uniform Declaration Preconditions & Parametric Static Assertions (`toric-ir`, `toric-typeck`, `toric-syntax`):**
   - `PolyDef`, `DomDef`, and `ParamStaticAssert` now carry first-class `param_constraints: Vec<ParamConstraint>` (allowing native `dom Tri[t: Int | t >= 1] = (t * P) @ Z^2;` in `examples/03_robins_ehrhart_brion.toric` and eliminating synthetic `__toric_static_assert_` leaked `pub fn`s).
   - Shared `toric_typeck::build_param_context` across `toric-typeck` and `toric-codegen` (`"{ [] : ... }"` 0D set-tuple convention), fixing `t * P` (`DilateParam`) lowering in `toric build`.
   - Top-level `toric check` now validates all parametric `poly`/`dom` templates even when unreferenced, checks declaration/parameter/argument name uniqueness, and scopes `--max-ops` across `toric-typeck`, `toric-eval`, and `toric-codegen`.

2. **Post-Typecheck Typed-IR Elaboration, Hygienic Codegen, & Euclidean `Int` (`toric-typeck`, `toric-eval`, `toric-codegen`):**
   - Moved numeric/vector promotions (`Int -> Float -> Complex`, `Int * VecR` / `VecR * Float`, `-VecR`, `exp(Complex)`, and ambient-Gram `norm(VecR)`) out of syntax heuristics into `CheckedProgram.elaborated`.
   - Standardized Stage-2 `Int` `/` and `%` on checked Euclidean `div_euclid`/`rem_euclid` matching Stage-0/1 Presburger semantics, isolated emitted runtime helpers inside `#[doc(hidden)] pub mod __toric_rt`, and escaped Rust 2024 reserved keywords (`r#gen`, etc.).
   - Unified recursive exponential `closed_sum` decomposition (`Add`/`Sub`/`Neg`/scalar-`Mul` over `ExpI`) in `toric-eval` with `DiscreteBrion` and cached compiled `PolyFourier` kernels in `CheckedProgram`.

3. **Non-$\mathbb{Z}^d$ Indexing, Rational-Base Sublattices, & $d \ge 5$ Geometric Fast Paths (`toric-geom`, `toric-syntax`, `toric-codegen`):**
   - Fixed component-mode `IndexExpr` basis left-multiplication $B_{\text{target}}$ on non-$\mathbb{Z}^d$ lattices (`for [i, j] in D => tbl[i, j]`) and added `Lattice::sublattice_from_congruence_set` composing arbitrary rational base lattices (`{ [x] in TwoZ | x % 3 == 0 }`).
   - Computed `NncPoly::from_vertices` convex hulls in $\mathbb{Q}^d$ before lifting to $\mathbb{Q}^{d+1}$ (with `Resolver` memoization), added a single-`BasicSet` `NncPoly::interior()` + centrally symmetric `verify::packs` fast path (verifying 5D $D_5$ Voronoi packing in milliseconds), made `PolyFourier::face_posets` lazy (`OnceLock`) with metric-consistent ambient-Gram face volumes/normals, added a lazy `count_upto(257)` fast path for small-cardinality high-dimensional `card(...)` (8D `voronoi(E8) @ E8`), and simplified coalesced in-domain `ehrhart_lex_rank` polynomials (collapsing `#[layout(packed)]` on `LowerTri[N]` from 15 `if/else` branches to a single branchless polynomial).

---

## 3. v2 Pass 1 — Unified Polynomial-Exponential & Trigonometric `closed_sum` (Completed)

1. **Canonical `OscillatoryPlan` Normalization (`toric-ir::analytic`, `toric-typeck`):**
   - Preserves exact symbolic `isl::PwQPolynomial` evaluation for `Int` (and non-oscillatory rational `Float`) polynomials while normalizing general `Float`/`Complex` integrands in the polynomial-trigonometric ring (`dot(n, dir)`, `dot(n, n)`, `exp(i * θ)`, `cos(θ)`, `sin(θ)`, `re`/`im`/`conj`, and division by loop-invariant scalars, up to degree 12) into canonical `coeff * k^powers * exp(i * phase)` terms.
   - Hoists maximal loop-invariant subexpressions in left-to-right source order before distribution so inner `FourierEval` kernels and nested `ClosedSum`s evaluate once and maintain exact backend index alignment.

2. **Direction-Independent Ray Series & Arbitrary-Precision Polarization (`toric-geom::brion`, `toric-eval`, `toric-codegen`):**
   - Extended `DiscreteBrion` (`eval_monomial_exp_sum` / `eval_monomial_exp_sum_eta`) and standalone `__toric_rt::eval_unimodular_cone_poly_exp` to expand 1D ray Taylor/Laurent series to order `poles + degree` once per ray outside the polarization loop, accumulating mixed finite differences inside arbitrary-precision fixed-point `FixedComplex`/`WideComplex` (with round-to-nearest-even conversion) before converting to `f64`.

---

## 4. v2 Pass 2 — Intrinsic Lower-Dimensional Hausdorff Geometry, Oriented Facets, & Polar Duality (Completed)

1. **Ambient vs. Intrinsic Hausdorff Measures (`toric-geom`, `toric-ir`, `toric-typeck`, `toric-eval`, `toric-codegen`, `toric-syntax`):**
   - Preserved `vol(P)` and `fourier(P)` as ambient $d$-dimensional Lebesgue measure while adding `dim(P)` (`-1` on empty, `0..=d` via LP equality rank without vertex enumeration), `hausdorff_vol(P)` (including Stage-1 positive dilations/translations $t^k \mathrm{vol}_k(P)$), and `hausdorff_fourier(P)` / `inv_hausdorff_fourier(P)` over the top-dimensional stratum $k = \dim(P)$.
   - Unified `FourierSimplex` across all intrinsic dimensions $0 \le k \le d$ via exact rational Gram-restricted Jacobians $J_\Delta = \sqrt{\det(E^T G E)}$ and affine-flat grouping in $\mathbb{Q}^k$.

2. **Relative `boundary(P)`, `hull(P)`, `polar(P)`, & Static `facet_sum` (`toric-geom`, `toric-typeck`, `toric-syntax`):**
   - Added affine-flat-grouped `rel_int` and single-piece fast `boundary(P)` ($E_8$ 7D boundary dimension verified in ~0.8 s without vertex enumeration), $\mathbb{Q}^d$ `hull(P)` (`convex_hull`), and ambient-Gram `polar(P)` ($0 \in \mathrm{int}(\mathrm{hull}(P))$).
   - Added compile-time unrolled `facet_sum (F, n) in P => body` over exterior oriented $(k-1)$-facets and $G$-unit outward normals (cancelling internal shared seams on non-convex NNC unions), showcased in `examples/05_permutohedron_stokes_polar.toric`.

---

## 5. v2 Pass 3 — First-Class Finite Coset Quotients, Congruence `Dom`s, & Multi-Buffer Coset Layouts (Completed)

1. **First-Class Finite Quotient Groups & Pontryagin Duality (`toric-geom`, `toric-ir`, `toric-typeck`, `toric-eval`, `toric-codegen`, `toric-syntax`):**
   - Added Stage-0 quotient declarations `coset C = L_fine / L_coarse;` / `type C = L_fine / L_coarse;` and Pontryagin duals `C.dual()` ($\mathcal{L}_{\text{coarse}}^* / \mathcal{L}_{\text{fine}}^*$) backed by exact sequential HNF Euclidean floor-division arithmetic (handling non-diagonal cyclic carries without $M \times M$ lookup tables) and exact mod-1 rational character pairings `character(g, gamma)` / `inv_character(g, gamma)`.
   - Added `Ty::Coset` and `Ty::CosetTable` (`for g in C => ...`, `sum g in C => ...`, cyclic convolution `b[g - h]`, total periodic projections `taps[C(n)]`, and `a[x + g]` verified via `isl` over `C`'s canonical representative box), plus compile-time unrolled `coset_sum g in C => ...` with `(D - g) @ L_coarse` enabling $O(1)$ Discrete Brion collapse of periodic-weight exponential sums.

2. **Presburger Congruence `Dom` Comprehensions & Multi-Buffer Coset-Split Layouts (`toric-geom`, `toric-codegen`, `toric-syntax`):**
   - Added ambient-coordinate Presburger quasi-affine `Dom` comprehensions `dom D[...] = { [x, y] in L | ... }` (`<, <=, >, >=, ==, !=`, Euclidean `/` and `%`, `and`, `or`, `not`) and discrete sublattice restrictions `D @ L_coarse`, alongside full lifted-division dimension support in `__toric_rt::precise_cones_poly`.
   - Upgraded `Table<T>` to multi-buffer `buffers: Vec<Vec<T>>` with explicit `#[layout(coset(L_coarse | C))]` (achieving 100% exact allocation density $\lceil N^2/2 \rceil$ on `Red[N]` over `2 * Z^2`) and automatic coset-splitting in default `Layout::Affine` for fractional non-diagonal superlattices over $\mathcal{L} \cap \mathbb{Z}^d$ (`[0, N)^3 @ BCC` cut $4\times$ from $8N^3 \to 2N^3$ across two dense Cartesian $\mathbb{Z}^3$ buffers), showcased in `examples/06_cosets_congruences_dft.toric`.

---

## 6. v2 Pass 4 — Parametric Fourier Similarities, `#[param] let` Unpacking, `Bandlimited` Hilbert Space, & Exact Lattice Invariants (Completed)

1. **Parametric Continuous Fourier Transforms (`toric-typeck`, `toric-eval`, `toric-codegen`, `toric-syntax`):**
   - Supported all Stage-1 similarities $Q = s(p) P_0 + v(p)$ ($s \ne 0$, composing Stage-1 positive dilations `t * P`, rational scaling `c * P` including central reflection `-1 * P`, translations `+ v`, parametric `poly` template instantiations, topological `interior`/`rel_int`/`closure`/`boundary`/`hull`, and matching-scale set/Minkowski algebra) in `fourier`, `inv_fourier`, `hausdorff_fourier`, and `inv_hausdorff_fourier`.
   - Elaborated in `toric-typeck` via Robins Lemmas 3.3–3.4 into $|s|^m \cdot e^{\mp 2\pi i \langle v, \xi \rangle_G} \cdot \mathrm{fourier}(P_0)(s \xi)$ ($m = d$ for ambient, $m = \dim(P_0)$ for Hausdorff, and $0$ when $P_0 = \emptyset$), binding the frequency argument once via a hygienic `let` onto a single compiled Stage-0 `PolyFourier` kernel.

2. **Stage-2 $\to$ Stage-1 Existential Parameter Unpacking & Flow-Sensitive `if` Refinement (`toric-ir`, `toric-typeck`, `toric-eval`, `toric-codegen`, `toric-syntax`):**
   - Added `#[param] let n = expr;` (`ExprKind::LetParam`) unpacking arbitrary runtime `Int` expressions into scoped Stage-1 Presburger parameters (rejecting active Stage-1 parameter shadowing and enforcing existential return-type non-escape via `Ty::mentions_param`).
   - Added shared flow-sensitive Presburger `if`/`else` parameter-context refinement (`toric_typeck::refine_param_condition`) across both `toric-typeck` and `toric-codegen`, refining `then` and `else` branches on exact affine/Euclidean-div/mod parameter guards so runtime dynamic checks unlock Stage-1 `dom`/`fn` preconditions and `static_assert!`-style packing obligations.

3. **Full Paley–Wiener `Bandlimited<P, L, W>` Hilbert-Space Algebra (`toric-ir`, `toric-typeck`, `toric-eval`, `toric-codegen`, `toric-syntax`):**
   - Extended `Bandlimited` with similarity-scaled/modulated spectral supports `Bandlimited<s * P + v, L, W>`, scalar algebra (`-f`, `c * f`, `f * c`, `f / c`), pointwise field addition/subtraction `f + g` / `f - g` over NNC spectral unions `P | Q` (collapsing `P | P -> P` and `W & W -> W`), Robins Thm. 15.2 Parseval inner products `f.inner(g)` / `inner(f, g) -> Complex` and Hilbert norms `norm(f) -> Float`, lattice resampling `f.resample(L_out)`, and rational frequency modulation `f.modulate(xi_0)` (`P -> P + xi_0`).
   - Enforced the cross-band Nyquist packing obligation `packs(P | Q, L.dual())` statically on both `f + g` and `f.inner(g)`, preventing inter-zone aliasing while verifying orthogonal sub-bands and resampled cross-band combinations.

4. **Exact Stage-0 Fincke–Pohst Lattice Invariants (`toric-geom`, `toric-ir`, `toric-typeck`, `toric-eval`, `toric-codegen`, `toric-syntax`):**
   - Implemented exact rational Gram-metric LLL reduction + Cholesky/Fincke–Pohst shortest-vector enumeration in `toric_geom::Lattice` (`shortest_vectors`, `shortest_norm_sq`, `lambda1`, `packing_radius`, `kissing_number`, `packing_density`), exposed as Stage-0 builtins and lattice methods (`min_norm_sq`, `lambda1`, `packing_radius`, `kissing_number`, `packing_density`) verified from 1D $\mathbb{Z}^1$ and 2D $A_2$ through 3D FCC/BCC, 4D $D_4$, 5D $D_5$, and all 240 minimal vectors + $\Delta(E_8) = \pi^4 / 384$ of 8D $E_8$, showcased in `examples/07_poisson_hilbert_e8.toric`.

---

## 7. v2.1 Pass A — "Glass-Box" Introspection (`toric inspect` & `#[explain]`), Source-Named Pretty-Printing, & Multi-Span Diagnostics (Completed)

1. **`toric inspect` & `#[explain]` Glass-Box Introspection (`toric-ir`, `toric-codegen`, `toric-syntax`, `toric-cli`):**
   - Added human-readable symbolic math rendering (`IntegerExpr::display_math` and `Predicate::display_math`, expanding small-period floor expressions into explicit modular chambers `t % m == r`) and `toric inspect <file.toric> [--item <name>]` + top-level `#[explain]` declaration attributes.
   - Surfaces synthesized chamber-wise Ehrhart quasi-polynomials (`card`), closed-form symbolic `closed_sum` polynomials and unimodular oscillatory Brion cone plans, physical table layouts (`AffineBox`, `PackedEhrhart`, `CosetSplit`, `CustomAffine`) with symbolic buffer sizes, storage density %, and index formulas, causal recurrence schedules & tiling hints, compiled Fourier kernel summaries, and polytope/lattice/coset invariants (also scaling fractional-offset lower-dimensional equality flats before `BasicSet::compute_vertices` so `vertices()`, `oriented_facets()`, and `facet_sum` work on arbitrary rational-offset hyperplanes like $2x + 2y = 1$).

2. **Source-Named Types, Multi-Span Context-Aware Diagnostics, & Multi-Error Parser Recovery (`toric-ir`, `toric-typeck`, `toric-syntax`, `toric-cli`):**
   - Added `Program::format_{space,lattice,coset,poly,dom,ty,param_aff,param_constraint}` resolving internal arena IDs back to declared source names (`Hex2`, `Bandlimited<Band | (Band + [1]), Fine, Win>`, `Dual`).
   - Upgraded `TypeError` and `toric-syntax` to a multi-span `Diagnostic` renderer (`^` primary span, `-` secondary spans, `= note:`, `= help:`): `PreconditionFailed` samples concrete failing parameter counterexamples from `active_context \ required`, displays the active Presburger proof context, points a secondary span at the declaration precondition, and suggests `if` guards; `PackingFailed` adds context-specific Nyquist and cross-band resampling guidance; `NotAnalyticIntegrand` pinpoints the offending inner subexpression span inside `closed_sum`.
   - Added lexer, declaration, and block-statement synchronization in `toric-syntax` so `parse_program` recovers and reports multiple syntax errors per pass.

---

## 8. v2.1 Pass B — Surface Readability & Authoring Ergonomics (Completed)

1. **Uniform Chained Comparisons, Bidirectional Numeric Unification, & Math Operators (`toric-ir`, `toric-typeck`, `toric-eval`, `toric-codegen`, `toric-syntax`):**
   - Supported Stage-2 comparison chains (`0 <= n <= 1`, `if 2 <= n < 5 { ... }`) keeping atomic `ParamRef` chains directly visible to Presburger `if` refinement while binding non-atomic interior operands once.
   - Unified numeric types (`Int < Float < Complex`) across `if` branches, `match` arms, `let` annotations, function arguments/returns, `TableFor`/`TableMatch` bodies, and `bandlimited(...)` sample tables, plus `VecR / scalar` division.
   - Added constant integer powers `x^k` (`0..=64`, analytic-friendly up to degree 12 inside `closed_sum` and $O(\log k)$ binary squaring on compound expressions, with `-x^2 == -(x^2)`), exact `norm_sq(x)` / `x.norm_sq()` (`UnaryOp::NormSq` across `Complex`, Gram-metric `VecR`/`Index`/`Coset`, and `Bandlimited`), and phase shorthands `tau`, `e2pi(x)`, and `inv_e2pi(x)`.

2. **Interval/Box Polytopes, Layout & Window Inference, Destructuring, & Parameter Elision (`toric-ir`, `toric-typeck`, `toric-eval`, `toric-codegen`, `toric-syntax`):**
   - Added closed `[a..=b]`, half-open `[a..b]`, power `[-1..=1]^3` / `[0..N]^2`, and custom-space `[-2..=2]^2 in Hex2` box literals supporting rational and Stage-1 affine endpoints.
   - Added `#[layout(...)] dom` (`DomDef.default_layout`) and expected-layout propagation from return/`let` types, 2-arg `bandlimited(P, samples)` inferring `(L, W)` through `DomDef` aliases, tuple & vector/index `let` destructuring (`let (a, b) = ...;`, `let [x, y] = ...;`, `_` wildcards) plus `v[0]` and `.x/.y/.z/.w` coordinate access (`ExprKind::VecCoord`), name-matched Stage-1 `[N]` elision on function calls, and tail-iterative `Let`/`If` evaluation in `toric-eval`.

---

## 9. v2.1 Pass C — Self-Contained `test` Blocks & `assert_near!`, Multi-File `import` + `SourceMap`, Expression `toric run` + `toric repl`, & Comment-Preserving `toric fmt` (Completed)

1. **First-Class `test "name" { ... }` Blocks & Metric Assertions (`toric-ir`, `toric-typeck`, `toric-eval`, `toric-codegen`, `toric-syntax`, `toric-cli`):**
   - Added unit type `()`, multi-statement `{ stmt; stmt; }` blocks, top-level `test "..." { ... }` declarations (`TestDef`), and builtin assertions `assert!(cond)`, `assert_eq!(lhs, rhs)`, and `assert_near!(lhs, rhs[, tol = 1e-10])` (`AssertKind::{Bool, Eq, Near}`), polymorphic across real scalars, `Complex` ($|a - b|$), and custom-Gram `VecR`/`Index`/`Coset` ($\|a - b\|_G$), with custom-space `[...]` vector literal inference through declared function parameters and assertion pairs.
   - Added `toric test <file-or-dir>...` verifying all `static_assert!` proofs and executing all `test` blocks across files/directories with source-span `AssertionFailed` diagnostics, plus `toric build --tests` emitting standalone Rust `#[test]` functions (with `#[allow(dead_code)]` helper hygiene so normal `toric build` remains warning-free under `rustc -D warnings`), showcased across all seven `examples/01..07.toric` files.

2. **Multi-File `import "path.toric";` & Global-Offset `SourceMap` (`toric-syntax`, `toric-cli`):**
   - Added relative-path `import "rel/path.toric";` (`toric_syntax::parse_file` and transactional `append_declarations`), deduplicating diamond imports via canonical paths and detecting import cycles with the full import chain.
   - Added global byte-offset `SourceMap` so cross-file multi-span diagnostics render both primary error spans (`--> main.toric:line:col`) and secondary cross-file declaration spans (`::: lib.toric:line:col`) uniformly across all CLI commands.

3. **Expression-Style `toric run`, Interactive `toric repl`, & Canonical `toric fmt` (`toric-typeck`, `toric-syntax`, `toric-cli`):**
   - Added return-type inference for synthetic `__toric_eval_entry*` functions in `toric-typeck` (`toric_syntax::append_eval_snippet`), powering `toric run <file.toric> '<expr>'` alongside `--fn <name>`.
   - Added `toric repl [<file.toric>]` (`run_repl_session`) supporting multi-line input, persistent declarations & local `let` bindings, arbitrary expression evaluation (`<value> : <type>`), `:help`, `:load`, `:type`, `:inspect`, `:clear`, and `:quit`.
   - Added comment-preserving, idempotent `toric fmt [--check] <file-or-dir>...` (`toric_syntax::format_source`) preserving inline set comprehensions `{ [x, y]: R^2 | ... }`, standalone/trailing comments, and semantic IR equivalence across all workspace examples.

---

## 10. v3.0 — First-Class Piecewise Quasi-Affine Morphisms (`aff`), Pullback Views, Correlated Fibers, Scatter-Free Adjoints, & CuTe Custom Layouts/Schedules (Completed)

1. **Piecewise Quasi-Affine Morphism Kernel, Static Proofs, & Witness Diagnostics (`toric-geom`, `toric-ir`, `toric-typeck`, `toric-syntax`):**
   - Added `toric_geom::Morphism` (`source: Dom`, `target: Dom`, `graph: isl::Map` over integer lattice basis components) supporting default lattice-component coordinates (`AffCoordMode::Component`) and opt-in physical ambient coordinates (`ambient [x, y] -> [...]`, `AffCoordMode::Ambient`) across distinct sublattices, proving totality, single-valuedness, and codomain containment at construction with concrete parameter + point counterexamples (`MorphismFailure`).
   - Added closed morphism combinators (`Aff::id(D)`, `f.then(g)` / `g.compose(f)`, `f.inv()`, `f.restrict(S)`, `f.onto_image()`, `f.with_target(T)`, and partition-verified piecewise `match p in D { | Piece => ... }`), domain image/preimage algebra (`f.image([S])`, `f.preimage(T)`), static predicates `injective(f)`, `surjective(f)`, and `bijective(f)` with collision-pair (`x1 != x2` with `f(x1) == f(x2)`) and missed-target witnesses, first-class runtime `Index<D>` parameters/returns, fused pointwise `f(p)` / `tbl[f(p)]` indexing, top-level & local `aff` declarations, and `toric inspect` / `#[explain]` / `toric fmt` support.

2. **Zero-Copy Contravariant Pullback Views, Correlated Fibers, & Scatter-Free Linear Adjoints (`toric-ir`, `toric-typeck`, `toric-eval`, `toric-codegen`, `toric-syntax`):**
   - Added zero-copy contravariant table views `tbl.at(f)` / `pullback(tbl, f)` fusing chained views (`(u.at(f)).at(g) -> u.at(g.then(f))`), preserving recurrence direct-read dependence relations (`dp.at(step)[p]`), materializing views automatically at escape boundaries, and hygienically tracking aliased table roots across local shadowing.
   - Added correlated runtime fiber domains `f.fiber(y)` (`DomExpr::Fiber`) and `ExprKind::WithIndexParams`, promoting outer runtime `Index` coordinates into scoped Stage-1 Presburger parameters (`y.0`, `y.1`, ...) equated to the runtime index relation while statically rejecting fiber-dependent return-type escape; unlocks loop-free $O(1)$ chamber-wise Ehrhart `card(f.fiber(y))` vector partition functions and symbolic Discrete Brion `closed_sum` polynomial/oscillatory reductions over dynamic slices, backed by parameter-filtered `CachedMorphism` `OnceCell` caching in `toric-eval`.
   - Added scatter-free linear adjoints `tbl.push_add(f)` / `push_add(tbl, f)` elaborating into race-free fiber accumulations `for y in B => sum x in f.fiber(y) => tbl[x]`, satisfying $\langle u.\text{at}(f), v \rangle_A = \langle u, v.\text{push\_add}(f) \rangle_B$ across many-to-one clamped boundaries and non-surjective strided prolongations.

3. **Verified CuTe-Style Custom Layouts, Unified Morphism Schedules, & Context-Scoped Memoization (`toric-ir`, `toric-typeck`, `toric-codegen`, `toric-syntax`, `toric-cli`):**
   - Added `#[layout(custom(m))]` (`LayoutHint::CustomAff`) across `dom` defaults, table types, comprehensions, and `push_add`, statically proving source coverage, bounded storage footprint, and injectivity (with concrete bank/address collision witnesses) and synthesizing closed-form flat storage offsets via `PwMultiAff` coordinate substitution in `plan_morphism_layout`.
   - Added `#[schedule(s)]` (`ScheduleHint::Morph`, composable with `#[tile(...)]` and inline `[i, j] -> [...]` morphism literals) on `rec` recurrence tables, proving strict lexicographic causality $S^{-1}; D; S \subseteq \mathrm{LexLT}$ (with arbitrary-precision `producer -> consumer` timestamp witnesses) and band permutability prior to `band_tile` (with negative-step schedule dimension witnesses), while stamping exact `coincident` parallel band metadata surfaced in `toric inspect` (`coincident`, `permutable`, `tile_coincident`, `point_coincident`).
   - Added context-scoped geometry & custom-layout proof memoization (`GeometryCache`) and `AstBuild`/storage-plan caching across `toric-typeck` and `toric-codegen`, showcased end-to-end in `examples/08_affine_morphisms_adjoints_cute.toric`.

