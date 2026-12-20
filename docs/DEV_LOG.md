# v1 Implementation Decisions & Lessons Learned

This log captures notable engineering choices, subtle mathematical discoveries, and concrete v2 follow-up opportunities encountered while implementing Milestones 1–5 of `poly`.

---

## 1. Key Mathematical & Systems Decisions Made During Development

### 1.1 Exact NNC Disjointification & Parametric Fiberwise Closure (`poly-geom::nnc`)
- **Finding:** Upstream `isl`'s `Set::make_disjoint()` and `Aff::try_relation(..., strict = true, rational = true)` encode strict inequalities via integer `row[0] -= 1`, which is exact over $\mathbb{Z}$ but unsound over $\mathbb{Q}$.
- **Resolution:** `NncPoly` uses the $\varepsilon$-slack rational `isl::Set` in $\mathbb{Q}^{d+1}$ ($0 \le \varepsilon \le 1$) for all set/topological ops, performs its own NNC disjointification inside `coord_volume` and `PolyFourier::compile`, and retains per-fiber slack feasibility in `closure()` and `rel_int()` so special parameter fibers (such as $t = 0$ on a dilated triangle) do not spuriously vanish or produce bogus closure points.

### 1.2 Packing Verification for Non-Convex & Lower-Dimensional Polyhedra (`poly-geom::verify`)
- **Finding:** While $\mathrm{int}(P - P) = \mathrm{int}(P) - \mathrm{int}(P)$ for convex $P$, non-convex unions or lower-dimensional spikes can make $\mathrm{int}(P - P)$ strictly larger than $\mathrm{int}(P) - \mathrm{int}(P)$, producing false overlap alarms.
- **Resolution:** `packs(poly, lattice)` computes `interior.minkowski_diff(&interior)` directly, which is exact for arbitrary NNC unions as well as convex polytopes. Multi-tiling (`tiles` with `level > 1`) splits open cells across the fundamental parallelepiped using open exteriors (`shifted_open.closure()?.complement()?`), cleanly ignoring measure-zero boundary hyperplanes.

### 1.3 Singularity-Free $\hat{1}_{\mathcal{P}}(\xi)$ via Hybrid Brion + Opitz Matrix Exponential (`poly-geom::fourier`)
- **Finding:** Robins' Ch. 8 Brion formula and Ch. 12 Combinatorial Divergence both suffer floating-point catastrophic cancellation in a narrow tube ($0 < |\langle w, \eta \rangle| \lesssim 10^{-8}$) approaching edge-orthogonal hyperplanes, even when exact singularities are handled piecewise.
- **Resolution:** `PolyFourier` extracts *both* the exact rational face poset (for Robins Thm. 12.4 `eval_combinatorial_divergence`) and Brion vertex cones (for Thm. 8.3 `eval_brion_generic`), while `PolyFourier::eval` evaluates simplices via direct divided differences away from singularities ($|\alpha_j - \alpha_k| > 0.25$) and **Opitz's upper-bidiagonal matrix exponential** with mean shift, scaling-and-squaring, and analytic diagonal refresh inside the tube. This achieves $< 10^{-12}$ accuracy uniformly across $\xi = 0$, exact edge hyperplanes, and $10^{-14}$ perturbations—verified against 32-point Duffy Gauss-Legendre quadrature and Kolountzakis zeros on 3D BCC and 2D hexagonal $A_2$ Voronoi cells.

### 1.4 Polar-Space Barvinok & Degenerate Fiber Perturbation (`poly-geom::barvinok`)
- **Finding:** Triangulating non-simple vertices and splitting high-determinant cones in **polar space** eliminates all inclusion-exclusion overhead (lower-dimensional intersections dualize to cones containing lines, whose generating functions vanish identically). For rational/parametric vertices, unimodular primal cones yield exact floor-div apices $u_j(p) = W \lceil W^{-1} v(p) \rceil$ as native `isl::MultiAff`s.
- **Resolution:** `DiscreteBrion` combines exact Hermite equality compression, LLL + centered-inverse-column cone splitting (strictly decreasing index in every dimension), multivariate Bernoulli/Todd Laurent expansion for `ehrhart_card`/`polynomial_sum`/`ehrhart_lex_rank`, and high-precision Laurent resonance evaluation in `eval_exp_sum`.

### 1.5 Strict Lexicographic Causality for `RecTable` (`poly-typeck`)
- **Finding:** `isl::ScheduleConstraints::set_validity(V)` enforces weak lexicographic validity (`S(src) <=_lex S(dst)`), which is insufficient alone to reject self-cycles or zero-distance dependence cycles.
- **Resolution:** `poly-typeck` explicitly verifies strict causality (`R ∩ { [src -> dst] : S(src) >=_lex S(dst) } == ∅`) on the synthesized schedule (and on any user `ScheduleHint::Affine`), rejecting cyclic recurrences with `TypeErrorKind::RecurrenceCycle`.

### 1.6 Standalone Zero-Dependency Rust Codegen (`poly-codegen`)
- **Finding:** Emitted code is verified end-to-end by invoking `rustc --edition 2024 -O` and differentially comparing against `poly-eval`. Exact `i128` polynomial evaluation avoids `i64` intermediate overflow on million-scale Ehrhart counts (`card(1_000_000)` averages ~0.62 ns/call; `closed_sum(100_000)` averages ~3.08 ns/call).

---

## 2. Known v1 Limitations & High-Leverage v2 Candidates

1. **Declaration-Level Parameter Preconditions in `poly-ir`:**
   Currently `FuncDef` carries `param_constraints`, while `PolyDef`, `DomDef`, and `GeoPredicate` (`static_assert!`) do not yet carry their own parameter binders/preconditions. As a result:
   - `dom Tri[t: Int | t >= 1] = (t * P) @ Z^2;` currently needs explicit halfspaces (`2*x + 2*y <= t`) if declared top-level outside a function guard (seen in `examples/03_robins_ehrhart_brion.poly`), because top-level `DilateParam` checks `t >= 1` against an empty context.
   - Parameterized `static_assert!`s lower through synthetic function proof obligations in `poly-syntax`.
   - **v2 fix:** Add `params: Vec<ParamDecl>` and `param_constraints: Vec<ParamConstraint>` uniformly to `PolyDef`, `DomDef`, and `GeoPredicate`.

2. **Target-Independent Imperative LIR (`poly-codegen`):**
   `LoweredModule` currently keeps layouts, schedule ASTs, and Fourier geometry target-independent, while lowered imperative expression bodies are formatted as Rust fragments. Extracting a small target-neutral expression/statement LIR will make adding a direct native backend (Cranelift or LLVM/MLIR) straightforward without touching layout or schedule lowering.

3. **Coset-Split Multi-Buffer Layout Optimization:**
   `LayoutHint::Affine` currently uses skewed dimension-wise `FixedBox` (already shrinking an $N \times N$ tridiagonal band to $3N$ slots) plus parametric `dim_min`/`dim_max`. Adding automatic coset splitting (e.g., splitting a `BCC` table into two dense Cartesian $\mathbb{Z}^3$ buffers) will further improve SIMD vectorization on non-Cartesian lattices.

4. **Higher-Order Staging, Polymorphism, & Reverse-Mode AD:**
   v1 supports first-order parametric functions and first-class affine index expressions. Natural v2 additions from `LANGUAGE_DESIGN.md` are compile-time staging/monomorphization of generic functions over domains/lattices, first-class affine morphisms `Morph<D1, D2>`, and collision-free reverse-mode AD using `Map::is_injective()` + `Map::reverse()`.
