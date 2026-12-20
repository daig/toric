# Geometric & Spectral Index-Set Language — Design Reference

> **Status:** Foundational design reference (pre-implementation).
> **Foundation:** Pure-Rust `isl` (`#![forbid(unsafe_code)]`, exact arbitrary-precision Presburger & rational polyhedral engine).
> **Note on Concrete Syntax:** The surface syntax used throughout this document (working name **`poly`**) is an illustrative, coherent baseline intended to evolve as we build and test real programs. The **semantic ontology, type invariants, and five architectural decisions** documented here are the core reference for implementation.

---

## 1. Motivation & Positioning

### 1.1 The Gap in the Programming Language Landscape

Historically, polyhedral math and programming language design have lived on opposite sides of a wall:

1. **Compiler-Internal Polyhedral IRs (Pluto, Polly, Graphite, MLIR `affine`):**
   Treat nested imperative loops as the frontend entry point, attempt to reverse-engineer polyhedra (`SCoPs`) from fragile loop/index syntax, and hide scheduling behind an opaque optimizer. When extraction or auto-scheduling fails, the programmer has no source-level vocabulary to express or verify geometric intent.
2. **Typed Functional Array Languages with Algebraic Index Sets (Dex, ATL, Data Fields, Futhark):**
   **Dex** (*Paszke et al., ICFP 2021*) showed the power of treating arrays as pointful memoized functions `n => a` over first-class index-set types (`Ix`). However, Dex's `Ix` models only **finite cardinality and algebraic composition** (`Fin n`, products `A & B`, sums `A | B`) via bijections to `0..N-1`. Indices have **no integer or affine geometry**: `i : Fin N` does not know what `i - 1`, `j <= i`, `i mod 2`, or a dual frequency lattice means.
3. **Equational Polyhedral Source Languages (Alpha / AlphaZ, PEI):**
   Exposed polyhedral domains and affine recurrence equations (SAREs) directly, proving that `isl` semantics can live at the source level—but lacked modern functional ergonomics (higher-order composition, polymorphism, algebraic data types, type-safe continuous/spectral abstractions, and predictable solver budgets).
4. **Runtime Domain & User-Schedulable Languages (Chapel, X10, Legion, Halide, Tiramisu, Exo, NVIDIA CuTe):**
   Validated first-class domains (Chapel/X10/Legion), algorithm/schedule separation (Halide/Tiramisu/Exo), and algebraic coordinate-to-offset morphisms (CuTe), while leaving exact compile-time Presburger verification either partial (interval bounds in Halide, unverified C++ templates in CuTe) or runtime-driven.
5. **Presburger Dependent Type Systems (Dependent ML, ATS):**
   Demonstrated how to keep typechecking decidable by strictly stratifying a Presburger index constraint layer apart from runtime computation.

### 1.2 When Source-Level `isl` Semantics Earn Their Keep

For purely hyperrectangular tensor workloads (standard dense matmuls and elementwise maps), Dex-style algebraic `Ix` is simpler and gives trivial `O(1)` flat storage. Source-level Presburger and polyhedral semantics become genuinely dominant when a program combines **two or more** of:

1. **Relative / shifted indexing & non-Cartesian lattices:** Stencils (`A[i - 1, j + 1]`), halos, staggered PDE grids (Yee/MAC sublattices), polyphase strides, and non-Cartesian sampling lattices ($A_2$ hexagonal, $D_n$ checkerboard, $D_3^*$ BCC, $E_8$).
2. **Non-rectangular or piecewise domains:** Triangular/banded/symmetric linear algebra, interior vs. boundary conditions, causal/sliding windows, and non-divisible remainder tiles (`N % T != 0`).
3. **Structured causal recurrences:** Dynamic programming, triangular solves, Gauss-Seidel stencils, and time-skewed wavefronts where execution order matters yet rich parallelism exists.
4. **Explicit layout, space-time, or spectral duality mappings:** Skewed/packed buffer layouts, multi-tilings, systolic space-time schedules, collision-free reverse-mode AD transposes, and primal/dual Fourier lattice transforms.

### 1.3 The Geometric–Spectral Lens (Robins, `arXiv:2104.06407v7`)

Beyond loop optimization, Sinai Robins' *Fourier Analysis on Polytopes and the Geometry of Numbers* (`arXiv:2104.06407v7`) reveals a deeper unifying lens:

> **Polytopes and lattices are dual geometric–spectral objects that bridge discrete lattice computation ($\mathcal{P} \cap \mathcal{L}$) and continuous harmonic analysis ($PW_{\mathcal{P}}$).**

Elevating polytopes, lattices, and piecewise quasi-affine maps to first-class citizens unlocks native support for:
* **Multidimensional non-separable sampling & reconstruction** (medical MRI/CT on BCC/hexagonal lattices, radio astronomy, crystallography/diffraction, anti-aliased rendering, and bandlimited neural/physical fields) with **compile-time Nyquist alias checking** and **compiler-synthesized higher-dimensional `sinc` kernels ($\hat{1}_{\mathcal{P}}$)**.
* **Symbolic $O(N^d) \to O(1)$ reduction collapsing** via **Discrete Brion & Ehrhart/Barvinok theory** (exact lattice-point counts, polynomial moments, and rational-exponential generating functions over parametric polytopes).
* **Verified scientific & spatial kernels** (staggered-grid PDEs, differentiable physics adjoints, structured linear algebra/DP, and race-free tiled CPU/GPU/spatial schedules).

---

## 2. Core Semantic Ontology & Working Syntax

### 2.1 The Foundational Distinction: Continuous `Poly`, `Lattice`, and Discrete `Dom`

A central invariant of the language is **never conflating continuous polyhedra in $\mathbb{R}^d$ with discrete lattice point sets**:

```text
  Poly<D, S>     (continuous NNC rational polyhedron P ⊂ R^D in ambient space S)
       \
        @        (discretization / intersection: P @ L := { x ∈ L | x ∈ P })
       /
  Lattice<D, S>  (discrete Euclidean lattice L = B·Z^D ⊂ R^D, with dual L*)
       |
       v
    Dom<L>       (discrete Presburger index set, backed by integer isl::Set)
       |
       v
   D => T        (pointful memoized table over D, or Bandlimited<P, L, W> in PW_P)
```

* **Continuous geometry** (`vol(P)`, `interior(P)`, `rel_int(P)`, `closure(P)`, Minkowski sum `P + Q` and difference `P - Q`, continuous Fourier transform `fourier(P)` $= \hat{1}_{\mathcal{P}}$) operates on **`Poly<D>`**.
* **Lattice algebra** (`L.dual()`, `det(L)`, Hermite Normal Form basis, Voronoi cell `voronoi(L)`, finite quotient coset groups `L1 / L2`) operates on **`Lattice<D>`**.
* **Discrete tables, loops, and symbolic sums** (`for n in D => ...`, `A[n]`, `card(D)`, `closed_sum n in D => ...`, schedules, storage layouts) operate on **`Dom<L>`** (`P @ L`).

### 2.2 Core Construct Summary (Working Syntax)

| Concept | Working Syntax | Semantic / `isl` Backing |
|---|---|---|
| **Ambient metric space** | `space Hex2 = Space<2>::with_gram([[1, 1/2], [1/2, 1]]);` | Rational SPD Gram matrix $G \in \mathbb{Q}^{D \times D}$ (default Euclidean $G = I_D$) |
| **Continuous polyhedron** | `poly { [x, y] : R^2 \| x >= 0 and x + y < 1 }` | NNC rational polyhedron ($\varepsilon$-slack rational `isl::Set` in $\mathbb{Q}^{D+1}$) |
| **Lattice & dual** | `lattice L = Lattice::from_cols([[1, 1], [1, 4]]);` `L.dual()` | Rational basis $B \in \mathbb{Q}^{D \times D}$ (HNF-canonicalized) + dual $G^{-1}B^{-T}$ |
| **Congruence sublattice** | `lattice D3 = { [x, y, z] in Z^3 \| (x + y + z) % 2 == 0 };` | Presburger stride/congruence extraction $\to$ HNF `Lattice<3>` |
| **Coset quotient type** | `type Coset = Z^2 / L;` | Finite abelian group of size $\|\det(L)\|$, implementing algebraic `Ix` |
| **Discrete index domain** | `dom Tri[t: Int \| t >= 1] = (t * P) @ Z^2;` | Exact integer `isl::Set` in lattice coordinates ($k \in B^{-1}\mathcal{P} \cap \mathbb{Z}^D$) |
| **Affine morphism** | `aff shift = [i, j] in D_int -> [i - 1, j] in D_all;` | `isl::PwMultiAff` / `Map` (checked range containment, `inv`, `is_injective`) |
| **Pointful table** | `for n in D => expr(n)` (type `D => T`) | Parallel memoized table over `D`; indexing `A[n]` proves `n ∈ D` via `isl` |
| **Piecewise table** | `match n in D { \| D_int => ..., \| D_bnd => ... }` | `isl` proves exhaustiveness (`⋃ D_k == D`) & disjointness (`D_a ∩ D_b == ∅`) |
| **Symbolic closed sum** | `closed_sum n in D => expr(n)` / `card(D)` | Guaranteed $O(1)$ Discrete Brion / Barvinok collapse (`PwQPolynomial` + cone sums) |
| **Polytope `sinc` kernel** | `let hat_p: fn(R^D) -> Complex = fourier(P);` | Compiled singularity-free $\hat{1}_{\mathcal{P}}(\xi)$ (Ch. 8 Brion + Ch. 12 face-poset strata) |
| **Bandlimited field** | `Bandlimited<P, L, W>` (`where packs(P, L.dual())`) | Continuous $f \in PW_{\mathcal{P}}$ stored as table `(W @ L) => Complex` (Thm. 15.5) |

---

## 3. Canonical Worked Examples

The first five examples directly formalize core constructions from Robins (`arXiv:2104.06407v7`); the sixth connects back to classic stencil/wavefront kernel programming.

### Example 1: Lattices, Duals, & Coset Polyphase Decomposition *(Robins Ch. 6.7–6.11)*

Lattices can be defined by basis columns or modular congruences. Primal and dual lattices are distinct types, and commensurate lattice quotients `L_fine / L_coarse` bridge `isl` geometry with Dex-style finite algebraic index sets (`Ix`):

```poly
// Basis lattice (Robins Ex. 6.12) — canonicalized via HNF (`IntMat::left_hermite`)
lattice L2 = Lattice::from_cols([[1, 1], [1, 4]]); // det(L2) == 3
lattice L2_dual = L2.dual();                       // (1/3)*[[4, -1], [-1, 1]], det == 1/3

// Congruence lattice (Checkerboard D_3 and its dual BCC = D_3*, Robins Ex. 6.17)
lattice D3  = { [x, y, z] in Z^3 | (x + y + z) % 2 == 0 }; // det == 2
lattice BCC = D3.dual(); // Z^3 ∪ (Z^3 + [1/2, 1/2, 1/2]), det == 1/2

// Finite quotient group G = Z^2 / L2 has |det(L2)| == 3 cosets (implements algebraic `Ix`):
type Coset = Z^2 / L2;

// Exact polyphase split of a Cartesian table into 3 sublattice tables (Robins Thm. 6.6):
fn polyphase_split[N: Int | N >= 1](
    a: (Box([0..N, 0..N]) @ Z^2) => Complex,
) -> (g: Coset) => ((Box([0..N, 0..N]) - g. offset()) @ L2) => Complex {
    for g in Coset =>
        for x in (Box([0..N, 0..N]) - g.offset()) @ L2 =>
            a[x + g.offset()] // statically verified: `x + g.offset() in Box @ Z^2`
}
```

### Example 2: Parametric Rational Polytopes, Ehrhart Quasi-Polynomials, & Discrete Brion *(Robins Ch. 10 & Ch. 11)*

For the rational triangle $\mathcal{P} = \mathrm{conv}\big((0,0), (\frac{1}{2}, 0), (0, \frac{1}{2})\big)$ (Robins Ex. 11.12), integer point counts in $t\mathcal{P} \cap \mathbb{Z}^2$ form a period-2 quasi-polynomial in $t$, and exponential/polynomial sums collapse via Discrete Brion (Thm. 10.1–10.2) from $O(t^2)$ loops to $O(1)$ vertex-cone expressions:

```poly
const P: Poly<2> = poly { [x, y] : R^2 | x >= 0 and y >= 0 and 2*x + 2*y <= 1 };

dom Tri[t: Int | t >= 1]     = (t * P) @ Z^2;
dom OpenTri[t: Int | t >= 1] = interior(t * P) @ Z^2; // Ehrhart reciprocity (Thm. 11.6)

// 1. O(1) Ehrhart quasi-polynomial (`PwQPolynomial`) — no runtime loop:
fn num_points[t: Int | t >= 1]() -> Int {
    card(Tri[t])
    // Lowered to:
    //   if t % 2 == 0 { t*t / 8 + 3*t / 4 + 1 }
    //   else          { t*t / 8 + t / 2 + 3 / 8 }
}

// 2. Guaranteed O(1) Discrete Brion reduction for the integer-point transform σ_{tP}(ξ):
fn integer_point_transform[t: Int | t >= 1](xi: R^2) -> Complex {
    closed_sum n in Tri[t] => exp(2.0 * pi * i * dot(n, xi))
    // Lowered to a 3-vertex rational-exponential sum over tangent cones K_{t*v_j},
    // with automatic Bernoulli/Laurent limit fallback on cone-edge hyperplanes!
}
```

### Example 3: Singularity-Free $\hat{1}_{\mathcal{P}}(\xi)$ Synthesis via Brion + Combinatorial Divergence *(Robins Ch. 8 & Ch. 12)*

Continuous Brion (Thm. 8.2–8.3) evaluates $\hat{1}_{\mathcal{P}}(\xi)$ in $O(|V|)$ via vertex tangent cones, but has removable `0 / 0` singularities on hyperplanes orthogonal to edges ($\langle w_k, \xi \rangle = 0$). Robins' Combinatorial Divergence Theorem (Ch. 12.3, Thm. 12.4) stratifies $\mathbb{R}^d$ over rooted chains of the face poset $S(\mathbf{T}) = F_k^\perp \setminus F_{k-1}^\perp$, eliminating every singularity:

```poly
const Delta: Poly<2> = poly { [x, y] : R^2 | x >= 0 and y >= 0 and 3*x + 2*y <= 6 };

// First-class compiler intrinsic `fourier : Poly<D> -> (R^D -> Complex)`:
let hat_delta = fourier(Delta);

// Safe everywhere in R^2 — never NaNs on special frequencies:
let dc   = hat_delta([0.0, 0.0]); // ξ ∈ Delta^⊥           -> vol(Delta) == 3.0
let edge = hat_delta([0.0, 1.5]); // ξ ∈ E_bottom^⊥ \ {0}  -> Ch. 12 edge-chain formula
let gen  = hat_delta([0.7, 1.3]); // generic ξ             -> Ch. 8 Brion 3-vertex sum
```

### Example 4: Verified Packing, Tiling, & Multi-Tiling with Witness Counterexamples *(Robins Ch. 5.3–5.6)*

By Siegel's formula (Thm. 5.4) and Theorem 15.5, translates of $\mathcal{P}$ under $\mathcal{L}$ form a valid **packing** iff $\mathrm{int}(\mathcal{P} - \mathcal{P}) \cap \mathcal{L} = \{0\}$, and a **$k$-multi-tiling** (Kolountzakis Thm. 5.5 / Extremal Bodies Thm. 5.7) when $\mathcal{P}$ tiles at multiplicity $k = \mathrm{vol}(\mathcal{P}) / \det \mathcal{L}$:

```poly
// Truncated octahedron (Robins Ex. 5.4 / Fig. 5.6), vol == 32:
const TruncOct: Poly<3> = poly {
    [x, y, z] : R^3 |
        -2 <= x <= 2 and -2 <= y <= 2 and -2 <= z <= 2 and
        -3 <=  x + y + z <= 3 and -3 <=  x + y - z <= 3 and
        -3 <=  x - y + z <= 3 and -3 <= -x + y + z <= 3
};

lattice L_rec = Lattice::from_cols([[2, 2, -2], [2, -2, 2], [-2, 2, 2]]); // det == 32

// Compile-time geometric assertions solved exactingly by `isl`:
static_assert!(packs(TruncOct, L_rec));
// Solved via: (interior(TruncOct - TruncOct) @ L_rec) == { [0, 0, 0] }

static_assert!(tiles(TruncOct, L_rec, level = 1));
```

When a geometric obligation fails (e.g., testing `packs(TruncOct, L_too_tight)`), `isl`'s `sample_point()` extracts a **concrete counterexample witness**:
```text
error[geo]: `TruncOct` does not pack under `L_too_tight`
  --> sampling.poly:14:16
   | nonzero lattice vector m = [2, 2, 0] ∈ L_too_tight lies in interior(TruncOct - TruncOct)
   | witness overlap point: [1, 1, 0] ∈ interior(TruncOct) ∩ interior(TruncOct + [2, 2, 0])
```

### Example 5: Multidimensional Shannon Sampling & Automatic Minkowski-Sum Dealiasing *(Robins Ch. 15.5–15.6)*

Combining Examples 1–4 expresses Robins' Higher-Dimensional Sampling Formula (Thm. 15.5) and bandwidth growth under multiplication (Lemma 15.2) directly in the type system:

```poly
struct Bandlimited<const P: Poly<D>, const L: Lattice<D>, const W: Poly<D>>
where
    packs(P, L.dual()) // Static multidimensional Nyquist criterion!
{
    samples: (W @ L) => Complex,
}

impl<P, L, W> Bandlimited<P, L, W> where packs(P, L.dual()) {
    // Continuous reconstruction at arbitrary x ∈ R^D (Robins Thm. 15.5):
    fn eval(&self, x: R^D) -> Complex {
        let sinc_p = fourier(P);
        det(L) * (sum n in (W @ L) => self.samples[n] * sinc_p(x - n))
    }

    // Parseval / discrete L^2 inner product (Robins Thm. 15.2):
    fn inner(&self, other: &Self) -> Complex {
        det(L) * (sum n in (W @ L) => self.samples[n] * conj(other.samples[n]))
    }

    // Pointwise product has frequency support in Minkowski sum P + Q (Lemma 15.2).
    // Compiler statically enforces that `L_out*` packs `P + Q` (exact dealiasing!):
    fn mul_onto<Q, L_out>(
        &self,
        other: &Bandlimited<Q, L, W>,
    ) -> Bandlimited<P + Q, L_out, W>
    where
        packs(P + Q, L_out.dual())
    {
        for n in (W @ L_out) => self.eval(n) * other.eval(n)
    }
}
```

### Example 6: Piecewise Stencils, Halos, & Declarative Wavefront Recurrences

For spatial PDEs, DP, and structured linear algebra, piecewise domain splits and self-referential recurrences are statically verified by `isl`:

```poly
dom Grid[N: Int | N >= 3]     = poly { [i, j] : R^2 | 0 <= i < N and 0 <= j < N } @ Z^2;
dom Interior[N: Int | N >= 3] = poly { [i, j] : R^2 | 1 <= i < N and 1 <= j < N } @ Z^2;
dom Boundary[N: Int | N >= 3] = Grid[N] \ Interior[N];

// Declarative wavefront recurrence:
// 1. `match` checks Interior[N] ∪ Boundary[N] == Grid[N] and Interior[N] ∩ Boundary[N] == ∅.
// 2. Indexing `dp[i - 1, j]` on `Interior[N]` is proved in-bounds (`⊆ Grid[N]`).
// 3. `UnionAccessInfo` + `ScheduleConstraints` proves acyclic dependences and
//    automatically synthesizes (or validates) a tiled wavefront schedule!
fn wavefront_dp[N: Int | N >= 3](init: Boundary[N] => f64) -> (Grid[N] => f64) {
    rec dp: Grid[N] => f64 = match [i, j] in Grid[N] {
        | Boundary[N] => init[i, j],
        | Interior[N] => 0.5 * (dp[i - 1, j] + dp[i, j - 1]),
    };
    dp
}
```

---

## 4. Locked-In Architectural & Semantic Decisions

### Decision 1: Ambient Rational Gram Metrics (`Space<D, G = I>`) for General Euclidean Lattices
* **Context:** `isl` requires exact rational/integer coefficients, yet key optimal lattices like 2D hexagonal $A_2$ have irrational Euclidean basis matrices ($M = \begin{psmallmatrix}1 & 1/2 \\ 0 & \sqrt{3}/2\end{psmallmatrix}$).
* **Choice:** Equip each ambient space `Space<D, G>` with a symmetric positive-definite **rational Gram matrix** $G \in \mathbb{Q}^{D \times D}$ (defaulting to the Euclidean identity $G = I_D$). Within an ambient space, every lattice $\mathcal{L} = B\mathbb{Z}^D$ has a rational basis $B \in \mathbb{Q}^{D \times D}$, its dual is $\mathcal{L}^* = G^{-1}B^{-T}\mathbb{Z}^D$ (also exact rational), and every Voronoi half-space $\alpha^T (G k) \le \frac{1}{2} k^T G k$ stays **100% exact rational** inside `isl`. For $A_2$, $G = \begin{psmallmatrix}1 & 1/2 \\ 1/2 & 1\end{psmallmatrix} \in \mathbb{Q}^{2 \times 2}$ requires zero irrational numbers during compile-time geometry; $\sqrt{\det G}$ and an optional physical float frame $M_{\text{f64}}$ appear only at runtime float evaluation boundaries.

### Decision 2: Not-Necessarily-Closed (NNC) Continuous `Poly<D>` via the $\varepsilon$-Slack Dimension
* **Context:** Robins' theorems rely critically on open and half-open polytopes *before* lattice discretization: packing/Nyquist tests require open interiors $\mathrm{int}(\mathcal{P} - \mathcal{P}) \cap \mathcal{L}^* = \{0\}$ (so touching tile facets aren't rejected as overlaps!), fundamental parallelepipeds $\Pi$ are half-open ($0 \le \lambda_j < 1$), and Ehrhart reciprocity pairs closed $t\mathcal{P}$ with $\mathrm{int}(t\mathcal{P})$. Meanwhile, `isl`'s built-in rational mode (`set_rational(true)`) only stores `= 0` and `>= 0` rows and implements strict `<` via integer `row[0] -= 1` (`src/aff/algebra.rs`), which corrupts strict rational inequalities!
* **Choice:** Represent `Poly<D>` as an NNC rational polyhedron backed by a standard rational `isl::Set` in **$\mathbb{Q}^{D+1}$ with one extra slack variable $\varepsilon \ge 0$**:
  * Closed $a \cdot x + c \ge 0 \mapsto a \cdot x + c \ge 0$.
  * Strict $a \cdot x + c > 0 \mapsto a \cdot x + c - \varepsilon \ge 0$ (points in $\mathcal{P}$ are those admitting some rational $\varepsilon > 0$).
  * Intersection, union, affine images, and Minkowski sum/difference (`P + Q`, `P - P`) work out-of-the-box in $\mathbb{Q}^{D+1}$; `closure(P)` sets $\varepsilon = 0$ and projects $\varepsilon$ out; `rel_int(P)` / `interior(P)` subtracts $\varepsilon$ from minimal facet inequalities.
  * At discretization time (`P @ L`), mapping to lattice coordinates $k \in \mathbb{Z}^D$ makes all integer linear forms integer-valued, so Fourier-Motzkin elimination of $\varepsilon > 0$ converts strict rational bounds into exact integer $\ge 1$ constraints in a standard integer `isl::Set`.

### Decision 3: Explicit `closed_sum` ($O(1)$ Guarantee) + Opportunistic `sum` Folding
* **Context:** Collapsing a reduction over $(t\mathcal{P}) \cap \mathcal{L}$ via Discrete Brion / Barvinok changes runtime complexity from $O(t^d)$ to $O(1)$, which is only possible when the integrand belongs to the **Analytic Integrand Grammar** (linear combinations of `PwQPolynomial`s in coordinates/floor-divs multiplied by affine exponentials $e^{2\pi i \langle \alpha, n \rangle}$).
* **Choice:**
  * Provide explicit **`closed_sum n in D => expr`** (alongside `card(D)` and `discrete_fourier(D)`) that **statically guarantees** symbolic $O(1)$ compilation and emits a clear compile-time error if `expr` accesses runtime table data, leaves the analytic grammar, or exceeds the `isl` operation quota.
  * Allow general **`sum n in D => expr`** to lower to tiled/vectorized loops while running symbolic collapse opportunistically on pure analytic sub-expressions (surfacing compiler/LSP optimization remarks when loop dimensions fold away).
  * Both continuous `fourier(P)` and discrete Brion sums emit stratified piecewise guards (or Taylor/Bernoulli series expansions) on singular hyperplanes ($\langle w_k, \xi \rangle = 0$ or $\in \mathbb{Z}$) so removable singularities never produce `0 / 0 = NaN`.

### Decision 4: Decoupled 3-Tier Physical Memory Layout (`Affine`, `Packed`, `Custom(Map)`)
* **Context:** Non-rectangular and non-Cartesian tables `(P @ L) => T` face a trade-off between `O(1)` vectorizable affine address math and memory density.
* **Choice:** Keep logical semantics `D => T` completely independent of storage layout, parameterized by a 3-tier physical layout strategy:
  1. **`Layout::Affine` (Default):** Splits commensurate lattice cosets into dense Cartesian sub-arrays (e.g., `BCC` $\to$ two Cartesian $\mathbb{Z}^3$ grids) and applies dimension-wise skewed `FixedBox` (`Map::range_simple_fixed_box_hull`, automatically packing narrow $N \times N$ bands of width $B$ into $N \times (2B+1)$ storage with `O(1)` affine indexing), falling back to axis-aligned bounding boxes.
  2. **`Layout::Packed` (Opt-in):** Zero-padding dense allocation of exact size `card(D)` indexed via Ehrhart lexicographic ranking (`card({ m in D | m <_lex k })`, which automatically synthesizes `i*(i+1)/2 + j` on triangles).
  3. **`Layout::Custom(Map)` (Advanced):** User-supplied `PwMultiAff` storage map verified by `isl` for injectivity (or schedule-aware liveness non-aliasing).

### Decision 5: Strict 3-Stage Stratification + Parametric Chamber Compilation
* **Context:** Presburger decidability requires constant integer coefficients on set variables while allowing affine symbolic integer parameters on constraint bounds.
* **Choice:** Enforce a Dependent-ML-style 3-stage hierarchy:
  * **Stage 0 (Compile-Time Geometry):** Dimension `D`, `Space<D, G>` Gram metrics, `Lattice<D>` bases, and polytope facet normals $A$.
  * **Stage 1 (Symbolic Presburger Parameters):** Runtime integer sizes, dilations, and shifts (`[N, t : Int | N >= 1]`) appearing affinely in constraint offsets ($A x \le B p + c$). Compiled **ahead-of-time** using `BasicSet::compute_vertices()` chamber decomposition (within each parameter chamber, face posets and vertex tangent cone rays are static while vertices are `MultiAff` functions of $p$). Dynamic runtime integers enter Stage 1 via existential unpacking (`let @[param] n = len; if n >= 2 { ... }`). All compile-time solver calls run under `Context::with_max_operations` budgets with `CancelToken` support.
  * **Stage 2 (Runtime Computation):** Lattice indices `n in D`, continuous coordinates `x, xi : R^D`, scalar/complex values, and table buffers.

---

## 5. Mapping to the Rust `isl` Crate & Implementation Roadmap

### 5.1 Direct Mapping to Existing `isl` Subsystems

| Language Capability | Rust `isl` Building Blocks |
|---|---|
| NNC `Poly<D>` & Minkowski `+` / `-` | `Set` / `BasicSet` (`set_rational(true)` in $D+1$ dims with $\varepsilon \ge 0$), `project_out`, `affine_hull`, `detect_equalities`, `coalesce`, `gist` |
| `Lattice<D>`, Duals, Cosets, Voronoi | `IntMat::left_hermite`, `MultiAff`, `StrideInfo`, `lattice_tile`, rational half-space intersection |
| Parametric Vertices & Cones | `BasicSet::compute_vertices` (`Vertices`, `Vertex`, `Cell`), `Vertices::foreach_simplex`, `recession_cone`, `coefficients` / `solutions` (Farkas dual) |
| Ehrhart Counts & Analytic Bounds | `QPolynomial`, `PwQPolynomial`, `PwQPolynomialFold`, `bound` (Bernstein / range) |
| Counterexample Type Diagnostics | `Set::is_subset`, `Set::is_disjoint_from`, `Set::subtract`, `Set::sample_point` |
| Recurrences, Tiling & Halo Sizing | `UnionAccessInfo` / `UnionFlow` (`compute_flow`), `ScheduleConstraints` / `Schedule` (`band_tile`), `FixedBox` (`range_simple_fixed_box_hull`) |
| Loop Lowering & Metadata | `AstBuild`, `AstNode`, `IdToken` + `IdMap<V>`, `Context::with_max_operations`, `CancelToken` |

### 5.2 Staged Implementation Plan

1. **Phase 1 — Geometric & Spectral Kernel Library (Pure Rust on top of `isl`):**
   Build and unit-test the mathematical runtime/compile-time primitives directly in Rust before committing to a parser:
   * `NncPoly` ($\varepsilon$-slack rational polyhedra, `interior`, `closure`, Minkowski `+`/`-`, exact `@ Lattice` discretization).
   * `Lattice` (ambient rational Gram matrix $G$, HNF canonicalization, `.dual()`, coset enumeration `L1 / L2`, `voronoi()`, `packs()`, `tiles()`).
   * **Continuous Spectral Engine:** Face-poset & vertex-cone extraction compiling `NncPoly` into singularity-free `fourier(P)` ($\hat{1}_{\mathcal{P}}(\xi)$ via Robins Ch. 8 + Ch. 12).
   * **Discrete Brion / Barvinok Engine:** Unimodular cone decomposition (via `compute_vertices` + HNF/LLL short-vector cone splitting) producing exact `PwQPolynomial` `card(D)` and $O(1)$ rational-exponential `closed_sum` evaluators (Robins Ch. 10 + Ch. 11).
2. **Phase 2 — Core Typed IR & Presburger Typechecker:**
   Implement the 3-stage core calculus, refinement & piecewise exhaustiveness/disjointness checker with `sample_point()` counterexample error reporting, `Bandlimited<P, L, W>` Nyquist checking, and `with_max_operations` quota guards.
3. **Phase 3 — Lowering, Layout, Scheduling & Codegen:**
   Lower tables, affine morphisms, and declarative recurrences through 3-tier layouts (`Affine`, `Packed`, `Custom`), `UnionAccessInfo` dependence verification, `ScheduleConstraints`, and `AstBuild` code generation.
4. **Phase 4 — Surface Syntax, Parser, & Interactive Tooling:**
   Build the ergonomic front-end parser, pretty-printer, REPL, and LSP diagnostics (showing inferred polyhedral domains, collapsed loops, and concrete counterexample points inline).
