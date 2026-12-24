# A Beginner's Tutorial to `toric` (and Fourier Analysis on Polytopes)

This tutorial assumes **no prior knowledge** of the `toric` programming language **or** of Sinai Robins's book *Fourier Analysis on Polytopes and the Geometry of Numbers* (`arXiv:2104.06407v7`). By the end, you will understand two of the book's central mathematical surprises—plus how `toric` maps and slices index domains using first-class **index morphisms**—and how to write them down, inspect their closed-form formulas, and verify them at compile time.

All commands below are run from the `toric/` directory. If you prefer a shorter alias, you can run `cargo build -p toric-cli` once and substitute `./target/debug/toric` for `cargo run -p toric-cli --`.

---

## Why Does This Language Exist?

In most programming languages, arrays are indexed by flat integer ranges like `0..n`. If you are doing signal processing, crystallography, PDE stencils, or discrete geometry, all the actual math—the shape of a frequency band, a non-square hexagonal pixel grid, whether your sampling rate causes aliasing, or whether a sum over a triangle simplifies to a formula—lives only in comments or hand-derived algebra.

`toric` makes **spaces, lattices, polytopes, domains, and Fourier transforms** first-class parts of the language. The compiler uses an exact rational geometry engine and the `isl` polyhedral library to:

- **Prove geometric claims at compile time** (such as `static_assert!(tiles(Hex, A2, level = 1))`, proving hexagons tile the plane 1 layer deep) and print concrete counterexample points when a claim is false.
- **Prevent aliasing in the type system** (`Bandlimited<Hex, Dual, W>`).
- **Replace huge loops with exact O(1) math** (Ehrhart quasi-polynomials and Discrete Brion sums).
- **Compile verified programs to standalone, safe Rust** (`#![forbid(unsafe_code)]`).

---

## The Big Idea (in 60 Seconds)

You only need three geometric building blocks to follow everything in this tutorial:

1. A **polytope** (`poly P`) is a continuous flat-sided region in ℝ<sup>d</sup>—an interval in 1D, a triangle or hexagon in 2D, a cube or octahedron in 3D.
2. A **lattice** (`lattice L`) is an infinite evenly spaced grid of points formed by integer combinations of basis vectors—for example, the square grid ℤ² or a triangular/hexagonal grid A₂.
3. A **domain** (`dom D = P @ L`) stamps a lattice inside a polytope, producing a finite discrete index set that tables, loops, and reductions are typed over.

![The three geometric building blocks of toric: continuous polytope P, infinite discrete lattice L, and finite discrete domain D = P @ L](images/00-poly-lattice-dom.png)
*`toric` keeps continuous regions (`poly P`) distinct from discrete grids (`lattice L`), intersecting them via `@` to form finite index domains (`dom D = P @ L`).*

From those building blocks come the three core ideas we will explore:

- **Part 1 — Continuous (Hexagonal Sampling):** Suppose a 2D image's frequencies all lie inside a **hexagon** instead of a square. Because translated copies of a hexagon **tile** the plane with no gaps or overlaps, its continuous Fourier transform automatically drops to **exact zero** at every nonzero point of the paired **dual lattice**. That guarantees perfect reconstruction from hexagonal samples—using **13.4% fewer samples** than a square grid for the same circular bandwidth.
- **Part 2 — Discrete (Counting & Summing Over Lattice Points):** Suppose you take a triangle with rational corners, scale it by an integer `t`, and count the integer grid points inside it. The answer is not one polynomial—it switches formulas depending on whether `t` is even or odd (**Ehrhart quasi-polynomials**). Even better, summing polynomials or complex waves over all `t²` points collapses to an **O(1) formula** computed purely from the triangle's corners (**Discrete Brion's theorem**).
- **Part 3 — Morphisms (Mapping, Pulling Back, & Slicing Domains):** Once index domains are first-class types, mappings *between* domains (`aff f: A -> B`) become first-class verified objects too—unlocking zero-copy stencil views (`u.at(f)`), race-free linear adjoints/transposes (`v.push_add(f)`), and O(1) closed-form sums over dynamic fiber slices (`f.fiber(y)`).

---

## Part 1: Hexagonal (A₂) Sampling & Dealiasing

We will walk through [`examples/02_hexagonal_a2_sampling.toric`](../examples/02_hexagonal_a2_sampling.toric), which is only 41 lines long:

```toric
// Exact rational metric for the hexagonal lattice.
space Hex2 = Space<2>::with_gram([[1, 1 / 2], [1 / 2, 1]]);
lattice A2 = Lattice::standard(Hex2);
lattice Dual = A2.dual();
lattice Fine = Dual.scale(1 / 2);
poly Hex = voronoi(A2);
static_assert!(tiles(Hex, A2, level = 1));
// Doubling the cell in two dimensions quadruples the tiling multiplicity.
static_assert!(tiles(2 * Hex, A2, level = 4));

fn volume() -> Float {
    vol(Hex)
}
fn transform(xi: Hex2) -> Complex {
    fourier(Hex)(xi)
}

poly W = [-2..=2]^2 in Hex2;
dom Samples = W @ Dual;
fn make() -> Bandlimited<Hex, Dual, W> {
    let s = for n in Samples => inv_fourier(Hex)(n);
    bandlimited(Hex, s)
}
fn reconstruct(x: Hex2) -> Complex {
    make().eval(x)
}
fn product() -> Bandlimited<Hex + Hex, Fine, W> {
    let f = make();
    f.mul_onto(f, Fine)
}
fn dealiased(x: Hex2) -> Complex {
    product().eval(x)
}

test "hexagonal a2 nyquist sampling" {
    let hex_area = sqrt(3.0) / 2.0;
    assert_near!(volume(), hex_area);
    assert_near!(transform([0, 0]), hex_area);
    assert_near!(reconstruct([0, 0]), hex_area);
    assert_near!(dealiased([0, 0]), 0.75);
}
```

Let's read it from top to bottom.

### 1.1 Custom Coordinates: `space` and Gram Matrices

```toric
space Hex2 = Space<2>::with_gram([[1, 1 / 2], [1 / 2, 1]]);
```

A standard 2D coordinate system (`R^2`) uses perpendicular unit axes (e₁ ⊥ e₂), so dot products are x₁y₁ + x₂y₂. On a triangular/hexagonal grid, it is much cleaner to use two unit-length basis vectors separated by **60°**:

![Comparison of standard orthogonal space R^2 against oblique 60-degree hexagonal space Hex2 and their Gram matrices](images/01a-space-r2-vs-hex2.png)
*Left: Standard Euclidean `R^2` with orthogonal unit axes (e₁ · e₂ = 0). Right: `Hex2` uses 60° unit axes whose inner product is cos 60° = 1/2, encoded exactly in the rational Gram matrix `[[1, 1/2], [1/2, 1]]`.*

Their dot products are:

- e₁ · e₁ = 1
- e₂ · e₂ = 1
- e₁ · e₂ = cos 60° = 1/2

Putting those dot products into a matrix gives the **Gram matrix** `G = [[1, 1/2], [1/2, 1]]`. Notice `1 / 2` in a `space` declaration is **exact rational arithmetic**, not `0.5` floating point—there is zero rounding error in any geometric proof.

From this point on, `Hex2` is a first-class coordinate space type. If you accidentally mix a vector in `R^2` with one in `Hex2`, the compiler rejects it.

### 1.2 Lattices, Dual Lattices, and Voronoi Cells

```toric
lattice A2 = Lattice::standard(Hex2);
lattice Dual = A2.dual();
lattice Fine = Dual.scale(1 / 2);
poly Hex = voronoi(A2);
```

- `Lattice::standard(Hex2)` is the grid of integer coordinates in `Hex2`—every vertex of an infinite triangular/hexagonal mesh.
- `A2.dual()` computes the **dual lattice**—the set of points whose `Hex2` dot product with every point of `A2` is an integer:

  ```math
  \mathrm{Dual} = \{ y \in \mathrm{Hex2} \mid \langle y, a \rangle_{\mathrm{Hex2}} \in \mathbb{Z} \text{ for all } a \in A_2 \}
  ```

  In `Hex2`'s oblique coordinates (with Gram matrix `G = [[1, 1/2], [1/2, 1]]`), the two dual basis vectors are `[2/3, 2/3]` and `[0, 2]`:
  - `[2/3, 2/3] · [1, 0] = 2/3 + (1/2)(2/3) = 1`, and `[2/3, 2/3] · [0, 1] = (1/2)(2/3) + 2/3 = 1` (the 30° bisector vector of length 2/√3 ≈ 1.155).
  - `[0, 2] · [1, 0] = (1/2)(2) = 1`, and `[0, 2] · [0, 1] = 2` (pointing straight up at 90°, also of length 2/√3).

  So geometrically, `Dual` is rotated **30°** relative to `A2` with slightly wider spacing 2/√3 ≈ 1.155. In Fourier analysis, whenever one lattice lives in **space**, its dual lattice lives in **frequency** (and vice versa—we will see both directions in Sections 1.4 and 1.5).
- `Dual.scale(1 / 2)` keeps that 30°-rotated orientation while halving the spacing between sample points to 1/√3 ≈ 0.577 (4× denser points)—we will need that in Section 1.6 to prevent aliasing when multiplying signals.

![Side-by-side comparison of lattice A2, its 30-degree rotated dual lattice Dual, and the half-spacing lattice Fine](images/01b-lattices-a2-dual-fine.png)
*The three lattices of Part 1 at the same physical scale: `A2` (spacing 1), `Dual = A2.dual()` (rotated 30° with spacing 2/√3 ≈ 1.15), and `Fine = Dual.scale(1/2)` (half spacing 1/√3 ≈ 0.58, containing `Dual` as every second row and column).*

- `voronoi(A2)` constructs the **Voronoi cell** of `A2`: the set of all points in `Hex2` that are closer to the origin than to any other point of `A2`. For a square grid that cell is a square; for `A2`, it is a **regular hexagon** (`Hex`) of area √3 / 2 ≈ 0.8660.

![A2 lattice generated by 60-degree basis vectors e1 and e2 with its shaded hexagonal Voronoi cell Hex](images/01b2-a2-voronoi-cell.png)
*The A₂ lattice generated by 60° unit vectors e₁, e₂ and its regular hexagonal Voronoi cell `Hex`, surrounded by neighboring cells.*

### 1.3 Compile-Time Proofs: `packs`, `tiles`, `level = k`, and Counterexamples

```toric
static_assert!(tiles(Hex, A2, level = 1));
// Doubling the cell in two dimensions quadruples the tiling multiplicity.
static_assert!(tiles(2 * Hex, A2, level = 4));
```

`toric` has two distinct lattice-covering predicates:

- **`packs(P, L)`** holds when placing a copy of `P` at every point of `L` produces **no overlapping interiors** (shared boundary edges are fine, and empty gaps between copies are allowed).
- **`tiles(P, L, level = k)`** is stronger: the shifted copies of `P` cover almost every point of space **uniformly `k` layers deep** (ignoring zero-area edges).
  - **`level = 1`** (`tiles(Hex, A2, level = 1)`) is an ordinary edge-to-edge tiling: zero overlap and zero gaps—every generic point lies inside **1** copy of `Hex`.
  - **`level = 4`** (`tiles(2 * Hex, A2, level = 4)`) is a **4-multi-tiling**: scaling a 2D shape by 2 quadruples its area, and the enlarged hexagons overlap so cleanly that almost every point in the plane falls inside **exactly 4** copies of `2 * Hex`.

![Comparison of packs(P, L), 1-tiling tiles(Hex, A2, level = 1), and 4-multi-tiling tiles(2 * Hex, A2, level = 4)](images/01c-packs-vs-multitiling.png)
*Left: `packs(P, L)` forbids overlapping interiors (gaps are fine). Middle: `tiles(Hex, A2, level = 1)` covers the plane once everywhere with no gaps. Right: `tiles(2 * Hex, A2, level = 4)` scales each hexagon 2× so its edges pass through the 6 neighbor dots, uniformly covering every generic point 4 layers deep.*

These assertions compile to zero runtime code—they are verified by `toric check`. Because `2 * Hex` overlaps its neighbors, it passes `tiles(..., level = 4)` yet **fails** `packs(2 * Hex, A2)`. Better yet, when a packing claim fails, the compiler doesn't just say "false"—it hands you a **concrete counterexample**:

```text
error: packing failed
  witness lattice shift: [1, -2]
  witness overlap point: [1/2, -1]
  --> /tmp/tut_bad_pack.toric:4:16
   |
 4 | static_assert!(packs(2 * Hex, A2));
   |                ^^^^^^^^^^^^^^^^^^ type error
```

That says: the copy of `2 * Hex` shifted by `[1, -2]` in `A2` collides with the origin copy at the point `[1/2, -1]`.

![Counterexample overlap witness for packs(2 * Hex, A2) showing the origin hexagon, the shifted copy, and their coral-red overlap diamond](images/01d-packs-overlap-witness.png)
*Why `packs(2 * Hex, A2)` fails: shifting `2 * Hex` by `m = [1, -2]` (straight down in physical space) overlaps the `[0, 0]` copy across a diamond centered at `[1/2, -1]`.*

### 1.4 Continuous Fourier Transforms: What `fourier(Hex)(xi)` Measures

```toric
fn volume() -> Float {
    vol(Hex)
}
fn transform(xi: Hex2) -> Complex {
    fourier(Hex)(xi)
}
```

In `toric`, `fourier(P)(ξ)` computes the continuous Fourier transform of the indicator function <b>1</b><sub>P</sub> (which equals 1 inside `P` and 0 outside):

```math
\widehat{\mathbf{1}_{\mathrm{Hex}}}(\xi) = \int_{\mathrm{Hex}} e^{-2\pi i \langle x, \xi \rangle_{\mathrm{Hex2}}} \, dx
```

Intuitively, `fourier(Hex)(ξ)` tests how a **plane wave** of frequency `ξ` averages across the hexagon `Hex`:

- **At zero frequency (`ξ = [0, 0]`, often called "DC"):** There is no oscillation at all (`e⁰ = 1` everywhere inside `Hex`). Integrating `1` over `Hex` simply measures its area: `vol(Hex) = √3 / 2 ≈ 0.866`.
- **At a generic frequency (such as `ξ = [1, 0]`):** The wave oscillates across `Hex` in alternating positive (`+`) and negative (`−`) stripes that do not align evenly with the hexagon's shape, leaving a nonzero leftover (`≈ 0.117`).
- **At any nonzero `Dual` point (such as `[2/3, 2/3]` or `[0, 2]`):** The wave completes an integer number of full cycles across every `A2` period, so its positive and negative regions inside `Hex` cancel to **exact zero**!

![Animated sweep of fourier(Hex)(xi) showing the real plane wave inside Hex, positive vs negative lobe balance bars, and exact zero valleys on the Dual lattice](images/02a-fourier-sweep.gif)
*Live frequency sweep of `fourier(Hex)(ξ)`: at `ξ = [0, 0]` the flat wave integrates to `vol(Hex) ≈ 0.866`; at generic `ξ = [1, 0]` (not in `Dual`) uneven stripes leave `+0.117`; and at every nonzero `Dual` point (`[2/3, 2/3]`, `[0, 2]`, `[-2/3, 4/3]`) the wave repeats identically across every `A2` neighbor cell so `+` and `−` areas cancel to exact `0.000`.*

Unlike numerical integration, `toric` evaluates `fourier(Hex)(ξ)` via an exact closed-form formula (**Robins's simplex decomposition**, triangulating `Hex` into corners/simplices and automatically resolving the `0 / 0` removable singularities that occur when `ξ` is perpendicular to an edge—so it never divides by zero or produces `NaN`).

Here is why 1-tiling forces those exact dual zeros (**the first big Fourier-polytope surprise**): because `Hex` **1-tiles** `A2`, adding all `A2`-shifted copies of `Hex` produces the flat constant function `1` everywhere in space. Testing an oscillating wave `ξ ≠ 0` against the constant `1` gives `0`—and for any `ξ` in `Dual`, every `A2`-shifted copy of `Hex` sees the exact same wave phase (since `⟨a, ξ⟩ ∈ ℤ` for all `a ∈ A2`), so the integral over a *single* `Hex` must already be `0` (just as the animated right panel above shows every `Dual` dot sitting inside a white zero-contour valley).

You can test that directly from the CLI with `toric run` (using the `Dual` basis `[2/3, 2/3]` and `[0, 2]` we derived in Section 1.2):

```sh
cargo run -p toric-cli -- run examples/02_hexagonal_a2_sampling.toric 'volume()'
# 0.8660254037844386        (= sqrt(3) / 2)

cargo run -p toric-cli -- run examples/02_hexagonal_a2_sampling.toric 'transform([0, 0])'
# 0.8660254037844386+0i     (DC = area of Hex)

# Dual has basis vectors [2/3, 2/3] and [0, 2]; also [4/3, -2/3] = 2*[2/3, 2/3] - [0, 2]:
cargo run -p toric-cli -- run examples/02_hexagonal_a2_sampling.toric 'transform([2/3, 2/3])'
# 0.00000000000000008326672684688674+0.00000000000000005551115123125783i

cargo run -p toric-cli -- run examples/02_hexagonal_a2_sampling.toric 'transform([0, 2])'
# -0.000000000000000004006172263299091-0.000000000000000006938893903907228i

cargo run -p toric-cli -- run examples/02_hexagonal_a2_sampling.toric 'transform([4/3, -2/3])'
# 0.00000000000000005379569532707301-0.000000000000000013877787807814457i

# By contrast, [1, 0] is NOT in Dual — so the transform does not vanish there:
cargo run -p toric-cli -- run examples/02_hexagonal_a2_sampling.toric 'transform([1, 0])'
# 0.11699562530103041-0.000000000000000027755575615628914i
```

Every nonzero dual lattice point is zero to machine precision (~10⁻¹⁶). Now notice what happens if we **flip the roles of space and frequency** via `inv_fourier(Hex)(x)` (the inverse Fourier transform, integrating over frequencies inside `Hex` instead of space): `inv_fourier(Hex)(x)` is a continuous function in space whose frequency spectrum is `1_Hex`, and—for the exact same reason—it equals `vol(Hex)` at `x = [0, 0]` and vanishes at every nonzero point of `Dual`! That sets up the sampling theorem we use next.

### 1.5 Sampling Domains, Tables, and `Bandlimited<P, L, W>`

```toric
poly W = [-2..=2]^2 in Hex2;
dom Samples = W @ Dual;
fn make() -> Bandlimited<Hex, Dual, W> {
    let s = for n in Samples => inv_fourier(Hex)(n);
    bandlimited(Hex, s)
}
fn reconstruct(x: Hex2) -> Complex {
    make().eval(x)
}
```

Four key pieces of syntax appear right here:

1. **Box polytopes:** `[-2..=2]^2 in Hex2` means the closed coordinate box [−2, 2] × [−2, 2] along `Hex2`'s 60° axes—so in physical space `W` is a **60° rhombus** (`..=` is inclusive; `..` is half-open, which we'll see in Part 2).
2. **Discrete domains (`P @ L`):** `dom Samples = W @ Dual;` intersects the continuous window `W` with the discrete lattice `Dual`. Think of `@` as "stamp a grid inside this shape." The result is a finite index set of **17 points**.

![Window rhombus W in Hex2 capturing 17 Dual lattice points and their automatic split into 3 dense rectangular coset buffers of sizes 9, 4, and 4](images/02b-window-samples-cosets.png)
*Left: In physical space, `poly W = [-2..=2]^2 in Hex2` is a 60° rhombus capturing 17 points of `Dual`. Right: Those 17 points decompose cleanly into three interleaved parallelogram subgrids of sizes 3 × 3 = 9, 2 × 2 = 4, and 2 × 2 = 4—which is how the compiler stores `Samples` with zero wasted padding (Section 1.7).*

3. **Table comprehensions (`for ... in ... => ...`):** In `make()`, we need a concrete bandlimited test function to sample on `Dual`. Choosing `inv_fourier(Hex)(n)` gives the textbook "2D hexagonal sinc" whose spectrum is the indicator `1_Hex`. Evaluating `for n in Samples => inv_fourier(Hex)(n)` builds a table indexed directly by `Samples`—no flattening to 1D arrays, no manual index arithmetic. Its type is `Samples => Complex`.
4. **Type-safe bandlimited fields (`Bandlimited<P, L, W>`):** A `Bandlimited<P, L, W>` value **stores** only the finite discrete table `(W @ L) => Complex` in memory, yet **behaves** like a smooth continuous field `f(x)` across space. Now `Hex` plays the role of the **frequency band**, while `Dual` is the **spatial sampling lattice**:
   - `P = Hex`: the continuous spectral support (where the signal's frequencies live).
   - `L = Dual`: the discrete spatial sampling lattice.
   - `W`: a finite spatial sampling window (a true bandlimited function has infinitely many `Dual` samples across all of ℝ², so `W` selects the 17 samples we store).

   Calling `bandlimited(Hex, s)` infers `Dual` and `W` from the sample table `s` and **checks the Nyquist packing condition** `packs(Hex, Dual.dual())`. Why `Dual.dual()`? Sampling a continuous signal in space on lattice `L` repeats its frequency spectrum periodically on the **dual lattice `L.dual()`**. Here `Dual.dual()` is `A2`, and `Hex` packs `A2` with zero overlap—so no frequencies collide!

![Space-domain sampling on Dual with zero cross-talk vs frequency-domain periodic tiling on Dual.dual() = A2](images/02c-nyquist-primal-dual-sampling.png)
*Why `packs(Hex, Dual.dual())` is the Nyquist criterion: sampling on `Dual` in space (left, where each kernel vanishes at all other `Dual` points) repeats the frequency band `Hex` on `Dual.dual() = A2` (right, where `packs(Hex, A2)` guarantees non-overlapping copies).*

   Calling `.eval(x)` reconstructs that continuous field at any real point `x: Hex2`—even between lattice points—by dressing each stored sample pin `s[n]` in a shifted sinc kernel and summing them up:

   ```math
   f(x) \approx \det(\mathrm{Dual}) \sum_{n \in \mathrm{Samples}} s[n] \cdot \widehat{\mathbf{1}_{\mathrm{Hex}}}^{\vee}(x - n)
   ```

   Because each kernel `inv_fourier(Hex)(x - n)` peaks at `x = n` and crosses **exact zero** at every other sample point `n' ∈ Dual`, adding a sample's wave fills in the smooth curve *between* pins without disturbing any other pin's height. (In `make()`, our test signal `inv_fourier(Hex)` happens to be the special single-pin case where `s[n]` is `vol(Hex)` at `[0, 0]` and `0` at the other 16 points—so `reconstruct([0, 0])` recovers `vol(Hex)` exactly, while off-grid points like `reconstruct([0.5, 0.25])` ≈ `0.4412` evaluate the smooth kernel between grid points.)

![Animated reconstruction of a Bandlimited field from 17 discrete sample pins in W @ Dual into a smooth continuous 2D field via shifted hexagonal sinc kernels](images/02b2-bandlimited-field.gif)
*Anatomy of a general `Bandlimited<Hex, Dual, W>` field: memory stores only 17 discrete sample pins on `W @ Dual` (Stage 1); `.eval(x)` adds each pin's shifted `Hex` sinc kernel without disturbing neighboring pins (Stage 2) so any continuous off-grid coordinate `x` can be queried directly (Stage 3).*

> **Why sample on a hexagon instead of a square (the 13.4% savings)?** Now we can see why `A2` / `Dual` matters in practice. Many real-world 2D signals (such as isotropic images, optics, or MRI scans) are **circularly bandlimited**—they have no frequencies faster than some radius R in any direction, so their frequencies live inside a disk of radius R. To avoid aliasing when sampling in space, the periodic frequency-tile shape `P` must enclose that disk without overlapping its copies. Since a 1-tiling tile's area `vol(P)` equals the required density of spatial samples per unit area (`det(L.dual()) = 1 / det(L)`):
> - On a **square grid**, the smallest enclosing square has area **4R²**.
> - On a **hexagonal grid**, the smallest enclosing regular hexagon (`Hex`) has area **2√3 R²**.
>
> The ratio is √3 / 2 ≈ 0.866, meaning hexagonal sampling captures the exact same circular frequency limit with **13.4% fewer sample points** than a square pixel grid.

![Comparison of a circular frequency disk enclosed by a square of area 4R^2 versus a regular hexagon of area 2*sqrt(3)*R^2](images/02d-hex-vs-square-bandwidth.png)
*Enclosing the same circular frequency disk of radius R takes 13.4% less area with a regular hexagon than with a square—directly reducing the spatial sampling density.*

### 1.6 Multiplying Signals & Compiler-Enforced Dealiasing

```toric
fn product() -> Bandlimited<Hex + Hex, Fine, W> {
    let f = make();
    f.mul_onto(f, Fine)
}
fn dealiased(x: Hex2) -> Complex {
    product().eval(x)
}
```

Why does multiplying two signals widen the frequency band to `Hex + Hex`? Multiplying two waves `e^(2πi⟨x, a⟩)` and `e^(2πi⟨x, b⟩)` yields `e^(2πi⟨x, a + b⟩)`—their frequencies **add**. If `f` has frequencies inside `Hex`, then `f * f` can contain any pairwise sum `a + b` with `a, b ∈ Hex`, which is the **Minkowski sum** `Hex + Hex` (a hexagon **twice as wide**).

What happens if you try to store `f * f` back on the original `Dual` lattice (`f.mul_onto(f, Dual)`)? In a normal language, you silently get corrupted **aliased** numbers. In `toric`, the compiler stops you with a proof failure and a concrete overlap witness:

```text
error: packing failed
  witness lattice shift: [1, -2]
  witness overlap point: [1/2, -1]
  --> /tmp/tut_bad_alias.toric:7:1
   |
 7 | fn bad_product() -> Bandlimited<Hex + Hex, Dual, W> {
   | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ type error
   = note: Nyquist packing failed for spectral support `Hex + Hex` against dual sampling lattice `Dual.dual()`
   = help: sample on a finer lattice (smaller spacing / larger dual lattice) or shrink the spectral support
```

Following the compiler's hint, `f.mul_onto(f, Fine)` resamples onto `Fine = Dual.scale(1 / 2)`: it evaluates `f(n) * f(n)` at every point `n` of the finer grid `W @ Fine` and wraps the result as `Bandlimited<Hex + Hex, Fine, W>`. Because **halving** the spatial sample spacing **doubles** the dual frequency lattice (`Fine.dual() = 2 * A2`), the wider `Hex + Hex = 2 * Hex` hexagons pack cleanly again—and `dealiased([0, 0])` evaluates to `reconstruct([0, 0])² = (√3 / 2)² = 3/4 = 0.75`!

![Minkowski sum spectral doubling and dealiasing by resampling onto Fine](images/03-minkowski-dealiasing.png)
*Multiplying `f * f` doubles the frequency support to `Hex + Hex`. Keeping the `Dual` lattice causes adjacent copies to overlap (aliasing), which `toric` rejects; resampling onto `Fine` doubles the dual frequency spacing to `2 * A2` so the doubled spectra pack cleanly again.*

### 1.7 Testing & Inspecting What the Compiler Built

The bottom of the file defines a self-contained test block:

```toric
test "hexagonal a2 nyquist sampling" {
    let hex_area = sqrt(3.0) / 2.0;
    assert_near!(volume(), hex_area);
    assert_near!(transform([0, 0]), hex_area);
    assert_near!(reconstruct([0, 0]), hex_area);
    assert_near!(dealiased([0, 0]), 0.75);
}
```

`assert_near!` works on `Float`, `Complex`, and vectors (with an optional third tolerance argument; the default is `1e-10`). Run `check`, `test`, and `inspect`:

```sh
cargo run -p toric-cli -- check examples/02_hexagonal_a2_sampling.toric
```

```text
Verified 1 spaces, 3 lattices, 2 polytopes, 1 domains, 0 morphisms, 2 static_assert!s, 6 functions, 0 causal recurrence schedules, 0 closed_sums, 2 Fourier kernels.
```

```sh
cargo run -p toric-cli -- test examples/02_hexagonal_a2_sampling.toric
```

```text
PASS examples/02_hexagonal_a2_sampling.toric :: hexagonal a2 nyquist sampling
Summary: 1 test(s) passed, 2 static_assert!s verified across 1 file(s).
```

And `toric inspect` lets you look inside the compiler's exact geometric objects, storage layouts, and Fourier kernels (here is an excerpt from `cargo run -p toric-cli -- inspect examples/02_hexagonal_a2_sampling.toric`):

```text
lattice A2 (in Hex2)
  basis columns: [[1, 0], [0, 1]]
  det: 1 (1)
  dual basis columns: [[2/3, 2/3], [0, 2]]
  metric determinant: sqrt(3/4) (0.8660254037844386)

poly Hex (in Hex2)
  intrinsic dim: 2
  bounded: true
  vol: 0.8660254037844386
  vertices: 6, facets: 6

dom Samples (on Dual)
  bounded: true
  card: 17

fn make() -> Bandlimited<Hex, Dual, W>
  - table Samples: CosetSplit, 3 buffers
    card: 17
    density: 100% dense
    indices use sublattice coordinates
    buffer 0 alloc: 9
      index(i, j): 3*(i - -1) + (j - -1)
    buffer 1 alloc: 4
      index(i, j): 2*(i - -1) + (j - -1)
    buffer 2 alloc: 4
      index(i, j): 2*(i - -1) + (j - -1)
  - fourier kernel (inverse: true, hausdorff: false)
    poly: Hex
    simplices: 4
    base_volume: 0.8660254037844386
```

Look at that `make()` table plan—matching the three color-coded subgrids we saw in Section 1.5:

- **Why `CosetSplit` (`3 buffers`)?** Because `Dual` has oblique fractional coordinates (`[2/3, 2/3]` and `[0, 2]`), storing `Samples` directly in one rectangular array would leave empty holes. Grouping points by their remainder (**coset**) mod 3 (`i % 3 == 0, 1, 2`) partitions the 17 points into **3 rectangular sublattice buffers of sizes 9, 4, and 4 (100% dense, zero wasted padding!)** indexed in each subgrid's own integer coordinates (`index(i, j): 3*(i - -1) + (j - -1)` maps `(i, j) ∈ [-1..=1]²` linearly into `0..9`).
- **Why `simplices: 4`?** To evaluate `inv_fourier(Hex)` exactly without numerical quadrature, `toric` decomposed the 6-vertex hexagon `Hex` into 4 triangles (simplices).

---

## Part 2: The Discrete Twin — Counting a Trillion Points in O(1)

Part 1 showed the continuous side of Robins's book. Now look at its discrete counterpart in [`examples/03_robins_ehrhart_brion.toric`](../examples/03_robins_ehrhart_brion.toric) (also 41 lines):

```toric
// Robins Example 11.12: a rational triangle with period-two Ehrhart counts.
poly P = { [x, y]: R^2 | x >= 0 and y >= 0 and 2 * x + 2 * y <= 1 };
dom Tri[t: Int | t >= 1] = (t * P) @ Z^2;
dom OpenTri[t: Int | t >= 1] = interior(t * P) @ Z^2;
static_assert!(subset(OpenTri[t], Tri[t]));

// Closed and interior counts illustrate Ehrhart reciprocity.
fn count[t: Int | t >= 1]() -> Int {
    card(Tri)
}
fn open_count[t: Int | t >= 1]() -> Int {
    card(OpenTri)
}

// Discrete Brion evaluation, including removable singularities at DC.
fn transform[t: Int | t >= 1](xi: R^2) -> Complex {
    closed_sum n in Tri => e2pi(dot(n, xi))
}

// Polynomial moment, collapsed symbolically without enumerating the line.
dom Line[N: Int] = [0..N] @ Z^1;
fn moment[N: Int | N >= 1]() -> Int {
    closed_sum [i] in Line => i^2
}

// Spectral derivative & real trigonometric moment in O(1) via polarized Brion cones.
fn spectral_derivative[t: Int | t >= 1](dir: R^2, xi: R^2) -> Complex {
    closed_sum n in Tri => dot(n, dir) * e2pi(dot(n, xi))
}
fn trig_moment[N: Int | N >= 1](alpha: Float) -> Float {
    closed_sum [k] in Line => k * cos(tau * alpha * k)
}

test "ehrhart quasi-polynomials and discrete brion" {
    assert_eq!(count[1000000](), 125000750001);
    assert_eq!(open_count[10](), 6);
    assert_eq!(open_count[11](), 10);
    assert_near!(transform[1000000]([0, 0]), 125000750001.0);
    assert_eq!(moment[10](), 285);
    assert_near!(trig_moment[1000000](0.5), -500000.0, 1e-6);
}
```

### 2.1 Set-Builder Polytopes, Parametric `dom`s, and the Three-Stage Model

```toric
poly P = { [x, y]: R^2 | x >= 0 and y >= 0 and 2 * x + 2 * y <= 1 };
dom Tri[t: Int | t >= 1] = (t * P) @ Z^2;
dom OpenTri[t: Int | t >= 1] = interior(t * P) @ Z^2;
static_assert!(subset(OpenTri[t], Tri[t]));
```

Three pieces of new syntax appear right here:

1. **Set-builder polytopes (`{ [x, y]: R^2 | ... }`):** Instead of `voronoi(A2)` or a box literal `[-2..=2]^2`, this defines `P` directly by linear inequalities in `R^2`—the right triangle with corners (0, 0), (1/2, 0), and (0, 1/2).
2. **Parametric `dom` declarations (`dom Name[param: Int | guard] = expr;`):** In Part 1, `dom Samples = W @ Dual;` was a single fixed domain. Adding `[t: Int | t >= 1]` defines a **family** of discrete domains parameterized by any integer `t >= 1` (the `|` guard is an optional precondition—`dom Line[N: Int] = [0..N] @ Z^1;` omits it and puts `N >= 1` on `moment` instead):
   - `(t * P) @ Z^2` scales `P` up by `t` first, then stamps the square integer grid `Z^2` onto it.
   - `interior(t * P) @ Z^2` strips away `t * P`'s boundary edges (turning `>=` and `<=` into strict `>` and `<`) *before* intersecting with `Z^2`, keeping only strictly interior grid points.
   - `static_assert!(subset(OpenTri[t], Tri[t]))` proves at compile time that `OpenTri[t]` is contained in `Tri[t]` for **all** `t >= 1` at once.
3. **Half-open vs. closed intervals:** In `Line[N]`, `[0..N] @ Z^1` uses half-open `..` (includes `0, 1, ..., N - 1`), whereas Part 1's `[-2..=2]^2` used closed `..=` (includes both endpoints).

![The three objects of Part 2: rational base triangle poly P with half-integer corners, closed Tri vs open interior OpenTri, and half-open 1D domain Line](images/03b-rational-triangle-and-line.png)
*Left: `poly P` sits inside the unit square with half-integer corners (1/2, 0) and (0, 1/2) (area 1/8). Middle: Closed `Tri[t]` includes boundary lattice points, whereas `OpenTri[t]` keeps only strictly interior points (at t = 5, just (1, 1)). Right: Half-open `Line[N] = [0..N] @ Z^1` captures the N integers 0 … N − 1.*

Notice how those `[t: Int | t >= 1]` brackets reflect `toric`'s **three-stage model**:

| Stage | Syntax | What lives here |
|---|---|---|
| **Stage 0** (fixed geometry) | top-level `space`, `lattice`, `poly` | Exact rational spaces, grids, and polytopes |
| **Stage 1** (symbolic integers) | square brackets `[t: Int \| t >= 1]` | Presburger integer parameters with proved preconditions |
| **Stage 2** (runtime values) | parentheses `(xi: R^2)` | Floating-point/complex values, tables, and loops |

Why are `[t: Int | t >= 1]` and `(xi: R^2)` written with different brackets?

- **Stage 1 (`[...]`) holds Presburger parameters**: integer sizes and scale factors that may appear in **linear** bounds (`t >= 1`, `x <= t`, `i % 2 == 0`), using addition, subtraction, constant multiplication, and division/modulo by integer constants (no variable × variable products like `t * i` in domain bounds). Restricting Stage 1 to linear Presburger arithmetic makes compile-time checking **decidable**, so `toric` can prove `static_assert!(subset(OpenTri[t], Tri[t]))` and synthesize closed-form formulas once for **all** `t ≥ 1` simultaneously.
- **Stage 2 (`(...)`) holds ordinary runtime arguments** (floats, complex numbers, vectors, tables) that cannot change domain shapes at compile time.

One convenient shorthand in the example: inside a definition that already binds `[t: Int | ...]`, referring to `Tri` without brackets automatically passes `[t]` (`card(Tri)` is shorthand for `card(Tri[t])`), whereas `static_assert!` writes `OpenTri[t]` and `Tri[t]` explicitly.

### 2.2 Period-2 Ehrhart Quasi-Polynomials & Reciprocity

```toric
fn count[t: Int | t >= 1]() -> Int {
    card(Tri)
}
fn open_count[t: Int | t >= 1]() -> Int {
    card(OpenTri)
}
```

Ask `toric inspect` what it synthesized for `Tri` and `OpenTri`:

```sh
cargo run -p toric-cli -- inspect examples/03_robins_ehrhart_brion.toric
```

```text
poly P (in R^2)
  intrinsic dim: 2
  bounded: true
  vol: 0.125
  vertices: 3, facets: 3

dom Tri[t | t >= 1] (on Z^2)
  bounded: true
  card:
    when t >= 1 and t % 2 == 0 => (8 + 6*t + t^2) / 8
    when t >= 1 and t % 2 == 1 => (3 + 4*t + t^2) / 8

dom OpenTri[t | t >= 1] (on Z^2)
  bounded: true
  card:
    when t == 5 => 1
    when t >= 6 and t % 2 == 0 => (8 - 6*t + t^2) / 8
    when t >= 6 and t % 2 == 1 => (3 - 4*t + t^2) / 8
```

Look closely at those two formulas—this is **Robins Example 11.12**, and three details stand out:

- **Period-2 chambers:** Because `P` has **half-integer** corners (1/2), scaling it by `t` puts the corners on ℤ² only when `t` is even. So `card(Tri[t])` splits into two **chambers** (parameter regimes where a single polynomial formula applies): one for `t % 2 == 0`, one for `t % 2 == 1`!
- **Why `OpenTri` omits `t = 1..4`:** Look at `OpenTri`'s `inspect` output—it starts at `t == 5` (`1` point) and `t >= 6`. For `t = 1, 2, 3, 4`, the open triangle has **0** strictly interior integer points (empty chambers are omitted by `inspect`, and the boundary value `t == 5` is split out from the general `t >= 6` odd chamber even though `(3 - 4*5 + 5^2) / 8 = 1`).
- **Ehrhart–Macdonald reciprocity (`t ↦ −t`):** Now plug **t ↦ −t** into `Tri`'s two formulas—both turn directly into `OpenTri`'s formulas:

  ```math
  \text{Even } t:\quad \frac{8 + 6(-t) + (-t)^2}{8} = \frac{8 - 6t + t^2}{8}, \qquad
  \text{Odd } t:\quad \frac{3 + 4(-t) + (-t)^2}{8} = \frac{3 - 4t + t^2}{8}
  ```

  In general, `L_{P°}(t) = (-1)^d L_P(-t)`: opening a `d`-dimensional polytope strips away its boundary facets, and mathematically negating the dilation factor `t` reverses the boundary orientation—turning `+` boundary terms into `−` boundary terms so the exact same quasi-polynomial counts the strict interior!

![Scaled rational triangle t*P on Z^2 for t = 2, 3, 4, 5 showing period-2 parity and the first interior point at t = 5](images/04-ehrhart-period2-reciprocity.png)
*Because `P` has half-integer corners, `t * P` aligns with ℤ² when `t` is even (t = 2, 4) and cuts halfway between grid lines when `t` is odd (t = 3, 5). At t = 5, the first strict interior point (1, 1) appears (`OpenTri[5]` has cardinality 1).*

You can verify both instantly:

```sh
cargo run -p toric-cli -- run examples/03_robins_ehrhart_brion.toric 'count[10]()'
# 21
cargo run -p toric-cli -- run examples/03_robins_ehrhart_brion.toric 'open_count[10]()'
# 6
cargo run -p toric-cli -- run examples/03_robins_ehrhart_brion.toric 'count[11]()'
# 21
cargo run -p toric-cli -- run examples/03_robins_ehrhart_brion.toric 'open_count[11]()'
# 10
cargo run -p toric-cli -- run examples/03_robins_ehrhart_brion.toric 'count[1000000]()'
# 125000750001
```

### 2.3 `closed_sum`: Summing Over 10¹² Lattice Points in O(1)

`toric` has two reduction keywords:

- `sum n in D => body` loops over every point of `D`.
- `closed_sum n in D => body` **refuses to compile** unless the compiler can collapse the sum symbolically using Barvinok/Ehrhart polynomials or **Discrete Brion's theorem**.

#### Pure exponential sums (`transform`)

```toric
fn transform[t: Int | t >= 1](xi: R^2) -> Complex {
    closed_sum n in Tri => e2pi(dot(n, xi))
}
```

Here `e2pi(x)` is shorthand for e<sup>2πix</sup>. Calling `transform[1000000]([0, 0])` sums e<sup>2πi⟨n, ξ⟩</sup> over all **125 billion** integer points of `Tri[1000000]` in a fraction of a millisecond by summing just **3 vertex tangent cones**:

![Discrete Brion's theorem decomposing a sum over O(t^2) lattice points in t*P into 3 vertex tangent cones](images/05-discrete-brion-cones.png)
*Discrete Brion's theorem expresses a polynomial or exponential lattice sum over `Tri[t]` (O(t²) points) as an exact O(1) combination of three local vertex tangent-cone sums.*

Wait: how can adding **three infinite cones** equal a **finite** triangle—and why doesn't `transform[1000000]([0, 0])` blow up to infinity?

- Discrete Brion does **not** loop over infinitely many points; it writes each cone's exponential sum as a **1-line rational generating function** (the closed-form geometric series `1 / (1 - z^r)` along each edge ray).
- Outside `t · P`, the infinite tails combine into half-planes containing full lines, whose rational generating functions evaluate to **exact 0**, leaving only the finite triangle `t · P`!
- At `ξ = [0, 0]` (`z = 1`), denominators like `1 - 1 = 0` look singular ("removable singularities at DC"), just like `sin(x)/x` at `x = 0`. `toric` automatically switches to exact **Bernoulli/Laurent limits** along singular directions so DC evaluates cleanly to the exact integer count `125000750001`.

![How the three infinite vertex cones cancel outside t*P and stay finite at zero frequency](images/05b-brion-cancellation-intuition.png)
*Each vertex cone is stored as a rational generating function rather than an infinite loop: inside `t · P` they net to 1, outside tails form lines whose rational sums vanish, and limits stay finite even at `ξ = [0, 0]`.*

```sh
cargo run -p toric-cli -- run examples/03_robins_ehrhart_brion.toric 'transform[1000000]([0, 0])'
# 125000750001+0i
```

#### Pure polynomial sums (`moment`)

```toric
dom Line[N: Int] = [0..N] @ Z^1;
fn moment[N: Int | N >= 1]() -> Int {
    closed_sum [i] in Line => i^2
}
```

When there is no wave factor, `closed_sum` synthesizes an exact symbolic integer polynomial (here ∑<sub>0 ≤ i &lt; N</sub> i²), which `toric inspect` prints directly:

```text
fn moment[N | N >= 1]() -> Int
  - closed_sum Line[N]
    mode: polynomial
    sum:
      when N >= 2 => (N - 3*N^2 + 2*N^3) / 6
```

![Animated step-by-step comparison of discrete i^2 staircase sum on Line with the synthesized O(1) cubic polynomial](images/05b2-polynomial-moment-sum.gif)
*Because `Line[N] = [0..N) @ Z^1` is half-open (`0 ≤ i < N`), its left-endpoint `i²` staircase sits just below `∫ x² dx = N³ / 3` by `(−3N² + N) / 6` (and at `N = 1`, `0² = 0`, so `inspect` omits the zero chamber and starts at `N >= 2`). Evaluating `moment[N]()` plugs `N` into `(N - 3*N^2 + 2*N^3) / 6` in O(1) with zero loop iterations.*

```sh
cargo run -p toric-cli -- run examples/03_robins_ehrhart_brion.toric 'moment[10]()'
# 285
```

#### Mixed polynomial × wave sums (`spectral_derivative` & `trig_moment`)

What if you multiply a polynomial weight by a wave? That goes beyond both `transform` (pure wave) and `moment` (pure polynomial):

```toric
fn spectral_derivative[t: Int | t >= 1](dir: R^2, xi: R^2) -> Complex {
    closed_sum n in Tri => dot(n, dir) * e2pi(dot(n, xi))
}
fn trig_moment[N: Int | N >= 1](alpha: Float) -> Float {
    closed_sum [k] in Line => k * cos(tau * alpha * k)
}
```

- **`spectral_derivative`** weights each lattice point by `dot(n, dir)`—which is proportional to the directional derivative of `transform` with respect to `ξ` along `dir` (differentiating e<sup>2πi⟨n, ξ⟩</sup> pulls down `2πi · dot(n, dir)`).
- **`trig_moment`** computes the real oscillatory sum ∑<sub>0 ≤ k &lt; N</sub> k cos(2π α k) (where `tau` is 2π).

Instead of falling back to an O(t²) or O(N) loop, `toric` differentiates (**polarizes**) each vertex cone's rational generating function symbolically, keeping both sums exact and O(1):

![Animated sweep of mixed polynomial-wave sum k cos(2*pi*alpha*k) alongside the live tangent slope of the pure-wave closed form](images/05c-mixed-poly-wave-sum.gif)
*Polarizing Brion cones turns a mixed polynomial × wave sum into the exact frequency derivative (tangent slope) of the O(1) pure-wave cone formula—whether along `dir` on 2D `Tri` (`spectral_derivative`) or `d/dα` on 1D `Line` (`trig_moment`). At `α = 0.50`, alternating pairs `(2j − (2j + 1))` contribute `−1` each, giving `−N / 2` (`−5` for `N = 10`, and `−500,000` for `N = 1,000,000`) in O(1).*

```sh
cargo run -p toric-cli -- run examples/03_robins_ehrhart_brion.toric 'trig_moment[1000000](0.5)'
# -500000
```

#### What `closed_sum` accepts vs. rejects

In general, `closed_sum` accepts polynomials in the loop index (`dot`, `^k` up to degree 12), linear exponential/trig phases (`e2pi`, `exp`, `cos`, `sin`), products of the two, and any loop-invariant outer expressions (which `toric` hoists out automatically). If you write a non-analytic integrand (such as reading a runtime table `tbl[n]` or a quadratic phase `cos(n[0]^2)`), `closed_sum` rejects it at compile time and highlights the exact subexpression that prevented O(1) collapse.

---

## Part 3: Moving Indices Around — Morphisms (`aff`), Views, Adjoints, and Fibers

Parts 1 and 2 showed how `toric` represents continuous regions (`poly`), grids (`lattice`), and discrete index sets (`dom`). Once index sets are first-class types, **mappings between index sets** become first-class verified objects too—declared with `aff`.

Let's look at the core patterns from [`examples/08_affine_morphisms_adjoints_cute.toric`](../examples/08_affine_morphisms_adjoints_cute.toric).

### 3.1 First-Class Index Morphisms (`aff`)

Suppose we have an N × N square grid `Grid[N]` split along its edges using **set difference (`\`)**—for example, `Grid[N] \ EastEdge[N]` is every point of `Grid[N]` except the rightmost column `i == N - 1`:

```toric
dom Grid[N: Int | N >= 3] = [0..N]^2 @ Z^2;
dom EastEdge[N: Int | N >= 3] = [N - 1..N, 0..N] @ Z^2;
dom WestBulk[N: Int | N >= 3] = Grid[N] \ EastEdge[N];
dom WestEdge[N: Int | N >= 3] = [0..1, 0..N] @ Z^2;
dom EastBulk[N: Int | N >= 3] = Grid[N] \ WestEdge[N];
dom SouthEdge[N: Int | N >= 3] = [0..N, 0..1] @ Z^2;
dom NorthBulk[N: Int | N >= 3] = Grid[N] \ SouthEdge[N];
```

![Three complementary edge-and-bulk partitions of a 4x4 grid: EastEdge vs WestBulk, WestEdge vs EastBulk, and SouthEdge vs NorthBulk](images/05d-grid-edges-bulks.png)
*Each edge/bulk pair carves `Grid[N]` into two disjoint complementary subdomains: peeling off the rightmost column `EastEdge[N]` leaves `WestBulk[N]` (every point with room to step east), peeling off `WestEdge[N]` leaves `EastBulk[N]`, and peeling off `SouthEdge[N]` leaves `NorthBulk[N]`.*

Using those subdomains, we can declare piecewise index morphisms with `match`:

```toric
// 1. Bijective toroidal shift (wraps EastEdge around to i = 0) and its exact inverse:
aff wrap_east[N: Int | N >= 3]: Grid[N] -> Grid[N] = match [i, j] in Grid[N] {
    | EastEdge[N] => [0, j],
    | WestBulk[N] => [i + 1, j],
};
aff wrap_west[N: Int | N >= 3] = wrap_east[N].inv();

// 2. Many-to-one boundary clamping (west/south edges stay clamped at 0 instead of going out of bounds):
aff clamp_west[N: Int | N >= 3]: Grid[N] -> Grid[N] = match [i, j] in Grid[N] {
    | WestEdge[N] => [0, j],
    | EastBulk[N] => [i - 1, j],
};
aff clamp_south[N: Int | N >= 3]: Grid[N] -> Grid[N] = match [i, j] in Grid[N] {
    | SouthEdge[N] => [i, 0],
    | NorthBulk[N] => [i, j - 1],
};

// 3. Stride-2 coarse-to-fine embedding (only even target coordinates are reached):
aff inject2[N: Int | N >= 3]: Grid[N] -> Grid[2 * N] = [i, j] -> [2 * i, 2 * j];

static_assert!(bijective(wrap_east[N]));
static_assert!(injective(inject2[N]));
```

Two details to notice in that syntax:

- **`match [i, j] in Grid[N] { ... }`** defines a piecewise map by splitting `Grid[N]` into named sub-domains; the compiler proves that the arms are disjoint and cover every point of `Grid[N]`.
- Every `aff` declaration is proved **total**, **single-valued**, and **in-bounds** of its target domain across all valid `N >= 3`.

![Three fundamental index morphisms in toric: bijective toroidal wrap_east, many-to-one boundary clamp_west, and stride-2 multigrid injection inject2](images/06-index-morphisms-aff.png)
*Three canonical `aff` morphisms: `wrap_east` is 1-to-1 and onto (`bijective`, so `.inv()` exists); `clamp_west` folds two columns onto `i = 0` (many-to-one); `inject2` embeds `Grid[N]` into the even points of `Grid[2*N]` (`injective`, leaving odd points unreached—empty preimages/fibers as we'll see in Section 3.3).*

You can compose morphisms (`f.then(g)`), invert bijections (`wrap_east[N].inv()`), and inspect their synthesized formulas directly:

```sh
cargo run -p toric-cli -- inspect examples/08_affine_morphisms_adjoints_cute.toric --item wrap_east
```

```text
aff wrap_east[N | N >= 3]: Grid[N] -> Grid[N]
  injective: true, surjective: true, bijective: true
  lattice coordinates [i, j]:
    when -N + i == -1 and N >= 3 and j >= 0 and N - j >= 1 => [0, j]
    when N >= 3 and i >= 0 and N - i >= 2 and j >= 0 and N - j >= 1 => [1 + i, j]
```

*(Note: `inspect` normalizes linear constraints into `expr >= 0` or `expr == 0` form, so `-N + i == -1` is `i == N - 1`, `N - j >= 1` is `j <= N - 1`, and `N - i >= 2` is `i <= N - 2`.)*

### 3.2 Zero-Copy Views (`.at`) & Scatter-Free Linear Adjoints (`.push_add`)

Suppose you write a stencil function `L` over a grid `u` (say, a finite-difference PDE step or a neural-network layer), and later—for reverse-mode automatic differentiation or an iterative solver—you need its **linear transpose / adjoint** `L*`.

Given a table `u: B => Float` and a morphism `f: A -> B`, `toric` gives you both the forward and reverse directions without manual index arithmetic or parallel write races:

- **Read view (`u.at(f) : A => Float`):** A zero-copy view where `u.at(f)[p]` simply reads `u[f(p)]`. Chaining views—like `let w = u.at(clamp_west[N]); let sw = w.at(clamp_south[N]);`—fuses into `u.at(clamp_south[N].then(clamp_west[N]))`, meaning `clamp_south` runs first and `clamp_west` runs second (`u[clamp_west(clamp_south(p))]`).
- **Linear adjoint (`v.push_add(f) : B => Float`):** The exact linear transpose of `.at(f)`. Writing an adjoint naively as a scatter loop (`out[f(p)] += v[p]`) would cause **parallel write races** whenever `f` is many-to-one (e.g., `clamp_west` sends both `i = 0` and `i = 1` to `i = 0`). Instead, `toric` inverts `f` symbolically and gathers over each target point `q`'s preimage—summing colliding terms race-free and filling `0.0` at unreached points (like odd coordinates of `inject2`)!

```toric
fn apply_mixed_stencil[N: Int | N >= 3](u: Grid[N] => Float) -> Grid[N] => Float {
    let e = u.at(wrap_east[N]);
    let w = u.at(clamp_west[N]);
    let sw = w.at(clamp_south[N]);
    for p in Grid[N] => 4.0 * u[p] - e[p] - 2.0 * w[p] - sw[p]
}

fn adjoint_mixed_stencil[N: Int | N >= 3](v: Grid[N] => Float) -> Grid[N] => Float {
    let adj_e = v.push_add(wrap_east[N]);
    let adj_w = v.push_add(clamp_west[N]);
    let adj_sw = v.push_add(clamp_south[N].then(clamp_west[N]));
    for q in Grid[N] => 4.0 * v[q] - adj_e[q] - 2.0 * adj_w[q] - adj_sw[q]
}
```

![Animated 4-stage comparison of forward zero-copy .at stencil views and scatter-free .push_add adjoint gathers across interior, wrapped east-edge, clamped west-edge, and south-west corner cells](images/06b-views-and-adjoints.gif)
*Forward `.at` views pull neighbor values into `p` with zero temporary buffers (fusing `w.at(clamp_south)` into a single south-then-west read), while `.push_add` reverses every data-flow arrow into a race-free gather over `q`'s preimage—flipping directions in the interior, filling `0.0` at empty east-edge fibers, and summing 2-cell and 4-cell clamped boundary fibers automatically.*

By construction, the inner-product adjoint identity ⟨L u, v⟩ = ⟨u, L* v⟩ holds to machine precision across mixed toroidal, clamped, and multigrid operators:

```sh
cargo run -p toric-cli -- run examples/08_affine_morphisms_adjoints_cute.toric 'stencil_and_multigrid_adjoint_residual[5]()'
# 0.000000000000007105427357601002
```

### 3.3 Correlated Fibers (`f.fiber(y)`): Dynamic Slices in O(1)

For any morphism `f: A -> B` and runtime target index `y: Index<B>`, the **fiber** **`f.fiber(y)`** is the preimage domain `{ x ∈ A | f(x) = y }`—all source indices `x` that `f` maps to `y`.

Notice two bits of syntax in `single_fiber_moment` below:

- **`y: Index<ConvDom[N]>`** is a bounds-checked index value guaranteed to lie in `ConvDom[N]` (rather than an unchecked `Int`), and **`y.0`** extracts its 0th integer coordinate (`ConvDom[N]` is 1D).
- You can also **call a morphism like a function** (`pair_sum[10000](5000, 4999)`) to produce a checked `Index<ConvDom[10000]>`.

Under the hood, `toric` promotes `y`'s runtime coordinate `y.0` into a scoped **Stage-1 Presburger parameter** inside `pair_sum[N].fiber(y)` (while statically forbidding the fiber domain from escaping the scope of `y`). Because `y.0` behaves like a Stage-1 parameter, `card(f.fiber(y))` and `closed_sum x in f.fiber(y) => ...` compile to **loop-free O(1) formulas** parameterized by `y.0` and `N`!

```toric
dom ConvDom[N: Int | N >= 3] = [0..2 * N - 1] @ Z^1;
aff pair_sum[N: Int | N >= 3]: Grid[N] -> ConvDom[N] = [i, j] -> [i + j];

// Number of pairs (i, j) in Grid[N] with i + j == y (compiled to O(1) per y):
fn partition_tent[N: Int | N >= 3]() -> ConvDom[N] => Int {
    for y in ConvDom[N] => card(pair_sum[N].fiber(y))
}

// Polynomial moment over a single diagonal slice — runs in O(1) even at N = 10,000!
fn single_fiber_moment[N: Int | N >= 3](y: Index<ConvDom[N]>) -> Int {
    closed_sum [i, j] in pair_sum[N].fiber(y) => i * j + y.0
}
```

![Left: pullback view u.at(f) vs scatter-free adjoint v.push_add(f) on clamp_west. Right: diagonal correlated fibers of pair_sum.fiber(y) producing the 1, 2, 3, 4, 3, 2, 1 tent distribution in O(1)](images/07-pullback-pushadd-fibers.png)
*Left: `u.at(f)` pulls values backward along `f`, whereas `v.push_add(f)` sums each target's fiber race-free (`v₀ + v₁` at clamped index `0`, `0` at empty-fiber index `3`). Right: `pair_sum[4].fiber(y)` slices `Grid[4]` along the anti-diagonals `i + j = y`, whose cardinalities `1, 2, 3, 4, 3, 2, 1` and polynomial/exponential moments compile to loop-free O(1) chamber formulas.*

Inspecting `single_fiber_moment` reveals the exact O(1) chamber polynomials `toric` synthesized in `y.0` and `N`:

```sh
cargo run -p toric-cli -- inspect examples/08_affine_morphisms_adjoints_cute.toric --item single_fiber_moment
```

```text
fn single_fiber_moment[N | N >= 3](y: Index<ConvDom[N]>) -> Int
  - closed_sum pair_sum[N].fiber(y)
    mode: polynomial
    sum:
      when y.0 == 0 and N >= 3 => y.0
      when -2*N + y.0 == -2 and N >= 3 => -1 + N^2
      when y.0 >= 1 and N - y.0 >= 2 => (5*y.0 + 6*y.0^2 + y.0^3) / 6
      when -N + y.0 == -1 and N >= 3 => (-4*N + 3*N^2 + N^3) / 6
      when -N + y.0 >= 0 and 2*N - y.0 >= 3 => (-2*N + 6*N^2 - 4*N^3 - 5*y.0 + 6*N*y.0 + 6*N^2*y.0 - 6*y.0^2 - y.0^3) / 6
```

Run both directly from the CLI:

```sh
cargo run -p toric-cli -- run examples/08_affine_morphisms_adjoints_cute.toric 'partition_tent[4]()'
# Table (7 entries) { [0]: 1, [1]: 2, [2]: 3, [3]: 4, [4]: 3, [5]: 2, [6]: 1 }

cargo run -p toric-cli -- run examples/08_affine_morphisms_adjoints_cute.toric 'single_fiber_moment[10000](pair_sum[10000](5000, 4999))'
# 166716660000
```

---

## Everyday `toric` CLI Workflow

| Command | What it does |
|---|---|
| `toric check file.toric` | Verifies spaces, lattices, polytopes, domains, morphisms, `static_assert!`s, preconditions, and `closed_sum`s |
| `toric inspect file.toric [--item name]` | Prints Ehrhart quasi-polynomials, closed-form sums, table buffer plans, Fourier kernels, and recurrence schedules |
| `toric run file.toric '<expr>'` | Evaluates an arbitrary expression against `file.toric` |
| `toric run file.toric --fn name [--params 10] [--arg '[0,0]']` | Calls a specific function with Stage-1 params and Stage-2 args |
| `toric test file-or-dir` | Runs all `static_assert!`s and `test "..." { ... }` blocks |
| `toric fmt [--check] file-or-dir` | Formats `.toric` files canonically while preserving comments |
| `toric build file.toric [--tests] -o out.rs` | Emits standalone, zero-dependency, `#![forbid(unsafe_code)]` Rust |
| `toric repl [file.toric]` | Starts an interactive session with `:type`, `:inspect`, `:load`, and multi-line definitions |

Try compiling Part 2 to native optimized Rust and running its tests:

```sh
cargo run -p toric-cli -- build examples/03_robins_ehrhart_brion.toric --tests -o /tmp/robins.rs
rustc --edition 2024 --test -O -D warnings /tmp/robins.rs -o /tmp/robins_test
/tmp/robins_test
```

---

## Compact Syntax Cheat Sheet

| Category | Syntax | Meaning |
|---|---|---|
| **Spaces** | `R^2`, `Space<2>::with_gram([[1, 1/2], [1/2, 1]])` | Ambient space with exact rational inner product |
| **Lattices** | `Z^2`, `Lattice::standard(S)`, `L.dual()`, `L.scale(1/2)` | Discrete grids and dual/scaled lattices |
| **Polytopes** | `{ [x, y]: R^2 \| ... }`, `conv(...)`, `[-2..=2]^2 in Hex2`, `voronoi(L)` | Continuous flat-sided regions |
| **Polytope ops** | `P + Q` (Minkowski sum), `t * P`, `interior(P)`, `boundary(P)`, `polar(P)` | Exact geometric algebra |
| **Domains** | `P @ L`, `[0..N] @ Z^1`, `A \| B`, `A & B`, `A \ B`, `f.fiber(y)` | Discrete lattice index sets and dynamic preimage slices |
| **Morphisms** | `aff f: A -> B = ...`, `f.inv()`, `f.then(g)`, `u.at(f)`, `v.push_add(f)` | Verified index maps, zero-copy views, and scatter-free adjoints |
| **Proofs** | `static_assert!(packs/tiles/subset/partition/bijective/injective/...)` | Zero-cost compile-time checks with witnesses |
| **Tables** | `dom => Elem`, `for p in D => e`, `match p in D { \| Piece => e }` | First-class domain-indexed tables |
| **Reductions** | `card(D)`, `sum p in D => e`, `closed_sum p in D => e` | Exact counting, loops, and O(1) Brion/Ehrhart sums |
| **Spectral** | `fourier(P)(xi)`, `inv_fourier(P)(x)`, `Bandlimited<P, L, W>`, `f.mul_onto(g, L)` | Exact continuous transforms and alias-free sampling |
| **Shorthands** | `tau` (2π), `e2pi(x)` (e<sup>2πix</sup>), `x^k`, `norm_sq(x)` | Concise math operators |
| **Tests** | `test "name" { assert!(...); assert_eq!(a, b); assert_near!(a, b[, tol]); }` | Self-contained numeric & geometric tests |

---

## Where to Go Next

All eight flagship examples in [`examples/`](../examples/) are verified by `toric test examples/` and compile cleanly to standalone Rust:

| Example | What it introduces next |
|---|---|
| [`01_bcc_shannon_dealiasing.toric`](../examples/01_bcc_shannon_dealiasing.toric) | 3D body-centered cubic (BCC) truncated-octahedron Voronoi packing/tiling and Shannon dealiasing |
| [`02_hexagonal_a2_sampling.toric`](../examples/02_hexagonal_a2_sampling.toric) | *(Part 1 of this tutorial)* 2D hexagonal A₂ metric, Voronoi cell, 4-multi-tiling, and `Bandlimited` |
| [`03_robins_ehrhart_brion.toric`](../examples/03_robins_ehrhart_brion.toric) | *(Part 2 of this tutorial)* Period-2 Ehrhart quasi-polynomials, reciprocity, and O(1) `closed_sum` |
| [`04_wavefront_and_packed_tri.toric`](../examples/04_wavefront_and_packed_tri.toric) | Causal tiled recurrences (`#[tile(4, 4)] rec dp`) and zero-padding `#[layout(packed)]` triangular tables |
| [`05_permutohedron_stokes_polar.toric`](../examples/05_permutohedron_stokes_polar.toric) | Lower-dimensional Hausdorff measures/Fourier (`permutohedron`), `polar`, Pick's theorem, and `facet_sum` Stokes' theorem |
| [`06_cosets_congruences_dft.toric`](../examples/06_cosets_congruences_dft.toric) | Finite quotient groups (`coset C = Z^2 / L2`), Pontryagin DFT, congruence domains, and periodic `coset_sum` Brion collapse |
| [`07_poisson_hilbert_e8.toric`](../examples/07_poisson_hilbert_e8.toric) | Parametric Fourier scaling, runtime-to-Stage-1 `#[param] let`, `Bandlimited` Hilbert-space algebra, and 8D E₈ invariants |
| [`08_affine_morphisms_adjoints_cute.toric`](../examples/08_affine_morphisms_adjoints_cute.toric) | *(Part 3 of this tutorial, plus more)* 5-point stencil halo synthesis, cross-lattice `ambient` maps, and CuTe `#[layout(custom(m))]` / `#[schedule(s)]` |
