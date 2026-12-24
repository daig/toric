# A Beginner's Tutorial to `toric` (and Fourier Analysis on Polytopes)

This tutorial assumes **no prior knowledge** of the `toric` programming language **or** of Sinai Robins's book *Fourier Analysis on Polytopes and the Geometry of Numbers* (`arXiv:2104.06407v7`). By the end, you will understand two of the book's central mathematical surprises—plus how `toric` maps and slices index domains using first-class **index morphisms**—and how to write them down, inspect their closed-form formulas, and verify them at compile time.

All commands below are run from the `toric/` directory. If you prefer a shorter alias, you can run `cargo build -p toric-cli` once and substitute `./target/debug/toric` for `cargo run -p toric-cli --`.

---

## Why Does This Language Exist?

In most programming languages, arrays are indexed by flat integer ranges like `0..n`. If you are doing signal processing, crystallography, PDE stencils, or discrete geometry, all the actual math—the shape of a frequency band, a non-square hexagonal pixel grid, whether your sampling rate causes aliasing, or whether a sum over a triangle simplifies to a formula—lives only in comments or hand-derived algebra.

`toric` makes **spaces, lattices, polytopes, domains, and Fourier transforms** first-class parts of the language. The compiler uses an exact rational geometry engine and the `isl` polyhedral library to:

- **Prove geometric claims at compile time** (`static_assert!(tiles(Hex, A2, level = 1))`) and print concrete counterexample points when a claim is false.
- **Prevent aliasing in the type system** (`Bandlimited<Hex, Dual, W>`).
- **Replace huge loops with exact $O(1)$ math** (Ehrhart quasi-polynomials and Discrete Brion sums).
- **Compile verified programs to standalone, safe Rust** (`#![forbid(unsafe_code)]`).

---

## The Big Idea (in 60 Seconds)

You only need three geometric building blocks to follow everything in this tutorial:

1. A **polytope** (`poly P`) is a continuous flat-sided region in $\mathbb{R}^d$—an interval in 1D, a triangle or hexagon in 2D, a cube or octahedron in 3D.
2. A **lattice** (`lattice L`) is an infinite evenly spaced grid of points formed by integer combinations of basis vectors—for example, the square grid $\mathbb{Z}^2$ or a triangular/hexagonal grid $A_2$.
3. A **domain** (`dom D = P @ L`) stamps a lattice inside a polytope, producing a finite discrete index set that tables, loops, and reductions are typed over.

![The three geometric building blocks of toric: continuous polytope P, infinite discrete lattice L, and finite discrete domain D = P @ L](images/00-poly-lattice-dom.png)
*`toric` keeps continuous regions (`poly P`) distinct from discrete grids (`lattice L`), intersecting them via `@` to form finite index domains (`dom D = P @ L`).*

From those building blocks come the three core ideas we will explore:

- **Part 1 — Continuous (Hexagonal Sampling):** Suppose a 2D image's frequencies all lie inside a **hexagon** instead of a square. Because translated copies of a hexagon **tile** the plane with no gaps or overlaps, its continuous Fourier transform automatically drops to **exact zero** at every nonzero point of the paired **dual lattice**. That guarantees perfect reconstruction from hexagonal samples—using **13.4% fewer samples** than a square grid for the same circular bandwidth.
- **Part 2 — Discrete (Counting & Summing Over Lattice Points):** Suppose you take a triangle with rational corners, scale it by an integer $t$, and count the integer grid points inside it. The answer is not one polynomial—it switches formulas depending on whether $t$ is even or odd (**Ehrhart quasi-polynomials**). Even better, summing polynomials or complex waves over all $t^2$ points collapses to an **$O(1)$ formula** computed purely from the triangle's corners (**Discrete Brion's theorem**).
- **Part 3 — Morphisms (Mapping, Pulling Back, & Slicing Domains):** Once index domains are first-class types, mappings *between* domains (`aff f: A -> B`) become first-class verified objects too—unlocking zero-copy stencil views (`u.at(f)`), race-free linear adjoints/transposes (`v.push_add(f)`), and $O(1)$ closed-form sums over dynamic fiber slices (`f.fiber(y)`).

---

## Part 1: Hexagonal ($A_2$) Sampling & Dealiasing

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

A standard 2D coordinate system (`R^2`) uses perpendicular unit axes ($e_1 \perp e_2$), so dot products are $x_1 y_1 + x_2 y_2$. On a triangular/hexagonal grid, it is much cleaner to use two unit-length basis vectors separated by **$60^\circ$**:

![Comparison of standard orthogonal space R^2 against oblique 60-degree hexagonal space Hex2 and their Gram matrices](images/01a-space-r2-vs-hex2.png)
*Left: Standard Euclidean `R^2` with orthogonal unit axes ($e_1 \cdot e_2 = 0$). Right: `Hex2` uses $60^\circ$ unit axes whose inner product is $\cos 60^\circ = 1/2$, encoded exactly in the rational Gram matrix `[[1, 1/2], [1/2, 1]]`.*

Their dot products are:

- $e_1 \cdot e_1 = 1$
- $e_2 \cdot e_2 = 1$
- $e_1 \cdot e_2 = \cos 60^\circ = \frac{1}{2}$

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
- `A2.dual()` computes the **dual lattice** $\text{Dual} = \{ y \in \text{Hex2} \mid \langle y, a \rangle_{\text{Hex2}} \in \mathbb{Z} \text{ for all } a \in A_2 \}$. Geometrically, requiring integer dot products with $e_1$ ($0^\circ$) and $e_2$ ($60^\circ$) rotates the grid by **$30^\circ$** (perpendicular to `A2`'s axes) and stretches its spacing slightly to $2/\sqrt{3} \approx 1.155$. In Fourier analysis, whenever one lattice represents *frequency* locations, its dual is the matching *sampling* grid in space (and vice versa).
- `Dual.scale(1 / 2)` keeps that $30^\circ$-rotated orientation while halving the spacing between sample points to $1/\sqrt{3} \approx 0.577$ ($4\times$ denser points)—we will need that in Section 1.6 to prevent aliasing when multiplying signals.

![Side-by-side comparison of lattice A2, its 30-degree rotated dual lattice Dual, and the half-spacing lattice Fine](images/01b-lattices-a2-dual-fine.png)
*The three lattices of Part 1 at the same physical scale: `A2` (spacing $1$), `Dual = A2.dual()` (rotated $30^\circ$ with spacing $2/\sqrt{3} \approx 1.15$), and `Fine = Dual.scale(1/2)` (half spacing $1/\sqrt{3} \approx 0.58$, containing `Dual` as every second row and column).*

- `voronoi(A2)` constructs the **Voronoi cell** of `A2`: the set of all points in `Hex2` that are closer to the origin than to any other point of `A2`. For a square grid that cell is a square; for `A2`, it is a **regular hexagon** of area $\sqrt{3}/2 \approx 0.8660$.

> **Why hexagons beat squares:** Consider a circular frequency disk of radius $R$. A square bounding it has area $4R^2$, while a regular hexagon circumscribing it has area $2\sqrt{3} R^2$. The ratio is $\sqrt{3}/2 \approx 0.866$, so optimal hexagonal sampling needs **13.4% fewer samples** than square sampling for the same circular bandwidth.

![A2 lattice with 60-degree basis vectors, its Voronoi hexagon Hex, and area comparison against a square](images/01-hexagonal-a2-voronoi.png)
*Left: The $A_2$ lattice generated by $60^\circ$ unit vectors $e_1, e_2$ and its regular hexagonal Voronoi cell `Hex`. Right: Circumscribing the same circular frequency band with a hexagon uses 13.4% less area than a square.*

### 1.3 Compile-Time Proofs: `static_assert!` and Counterexample Witnesses

```toric
static_assert!(tiles(Hex, A2, level = 1));
// Doubling the cell in two dimensions quadruples the tiling multiplicity.
static_assert!(tiles(2 * Hex, A2, level = 4));
```

- `tiles(Hex, A2, level = 1)` asks the compiler to **prove** that placing a copy of `Hex` at every point of `A2` covers every point of the plane **exactly once** (ignoring shared zero-area edges).
- `tiles(2 * Hex, A2, level = 4)` verifies a classic fact from the book: scaling a 2D tile by 2 quadruples its area, so its translates cover the plane **exactly 4 layers deep** almost everywhere (a *4-multi-tiling*).

These assertions compile to zero runtime code—they are verified by `toric check`. Better yet, if you write a *false* claim, such as asking whether `2 * Hex` packs without overlap (`packs(2 * Hex, A2)`), the compiler doesn't just say "false"—it hands you a **concrete counterexample**:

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

### 1.4 Continuous Fourier Transforms: `fourier(Hex)(xi)`

```toric
fn volume() -> Float {
    vol(Hex)
}
fn transform(xi: Hex2) -> Complex {
    fourier(Hex)(xi)
}
```

In `toric`, `fourier(P)` computes the exact continuous Fourier transform of the indicator function $\mathbf{1}_P$ (which is $1$ inside $P$ and $0$ outside), using Robins's simplex-decomposition formula (with removable singularities handled automatically):

$$\widehat{\mathbf{1}_{\text{Hex}}}(\xi) = \int_{\text{Hex}} e^{-2\pi i \langle x, \xi \rangle_{\text{Hex2}}} \, dx.$$

Here is the **first big Fourier-polytope surprise**: because `Hex` **1-tiles** space along `A2`, summing its shifted copies gives the constant function $1$ everywhere. Taking the Fourier transform proves that $\widehat{\mathbf{1}_{\text{Hex}}}(\xi)$ equals $\operatorname{vol}(\text{Hex}) = \sqrt{3}/2$ at $\xi = 0$, and **must vanish identically** at every nonzero point of `Dual`.

![1-tiling vs overlapping 2x scale and dual-lattice zeros of the Fourier transform](images/02-tiling-and-nyquist-zeros.png)
*Left: `Hex` 1-tiles along `A2` with zero overlap, whereas `2 * Hex` overlaps along `A2` (producing a concrete overlap witness when checked with `packs`). Right: Because `Hex` 1-tiles `A2`, its continuous Fourier transform peaks at $\xi = 0$ and lands on exact zeros at every nonzero point of `Dual`.*

You can test that directly from the CLI with `toric run` (which even evaluates arbitrary expressions against the file):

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

Every nonzero dual lattice point is zero to machine precision ($\sim 10^{-16}$). Because `inv_fourier(Hex)(n)` is orthogonal to shifted copies of itself on `Dual`, the samples carry zero cross-talk—that is the multidimensional Nyquist–Shannon sampling theorem in action.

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

1. **Box polytopes:** `[-2..=2]^2 in Hex2` means the closed coordinate box $[-2, 2] \times [-2, 2]$ along `Hex2`'s $60^\circ$ axes—so in physical space `W` is a **$60^\circ$ rhombus** (`..=` is inclusive; `..` is half-open, which we'll see in Part 2).
2. **Discrete domains (`P @ L`):** `dom Samples = W @ Dual;` intersects the continuous window `W` with the discrete lattice `Dual`. Think of `@` as "stamp a grid inside this shape." The result is a finite index set of **17 points**.

![Window rhombus W in Hex2 capturing 17 Dual lattice points and their automatic split into 3 dense rectangular coset buffers of sizes 9, 4, and 4](images/02b-window-samples-cosets.png)
*Left: In physical space, `poly W = [-2..=2]^2 in Hex2` is a $60^\circ$ rhombus capturing 17 points of `Dual`. Right: Those 17 points decompose cleanly into three interleaved parallelogram subgrids of sizes $3 \times 3 = 9$, $2 \times 2 = 4$, and $2 \times 2 = 4$—which is how the compiler stores `Samples` with zero wasted padding (Section 1.7).*

3. **Table comprehensions (`for ... in ... => ...`):** `for n in Samples => inv_fourier(Hex)(n)` builds a table indexed directly by `Samples`—no flattening to 1D arrays, no manual index arithmetic. Its type is `Samples => Complex`.
4. **Type-safe bandlimited fields (`Bandlimited<P, L, W>`):** The type tracks three geometric invariants at once:
   - `P = Hex`: the continuous spectral support (where the function's frequencies live).
   - `L = Dual`: the discrete sampling lattice.
   - `W`: the finite sampling window.

   Calling `bandlimited(Hex, s)` infers `Dual` and `W` from the sample table `s` and **checks the Nyquist packing condition** `packs(Hex, Dual.dual())`. Notice that `Dual.dual()` is `A2`, and `Hex` packs `A2`—so the type checks! Calling `.eval(x)` reconstructs the continuous signal at any point `x: Hex2` via the Shannon–sinc kernel `inv_fourier(Hex)`.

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

In Fourier analysis, multiplying two signals pointwise in space **convolves** their spectra in frequency space. If `f` has frequencies inside `Hex`, then `f * f` has frequencies inside the **Minkowski sum** `Hex + Hex` (all pairwise sums $a + b$ with $a, b \in \text{Hex}$), which is a hexagon **twice as wide**.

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

Following the compiler's hint, `f.mul_onto(f, Fine)` resamples onto `Fine = Dual.scale(1 / 2)`, whose dual is `2 * A2`. Since `Hex + Hex = 2 * Hex` packs `2 * A2`, the return type `Bandlimited<Hex + Hex, Fine, W>` verifies cleanly—and `dealiased([0, 0])` evaluates to $(\sqrt{3}/2)^2 = 3/4 = 0.75$!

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

Look at that `make()` table plan: matching the three color-coded subgrids we saw in Section 1.5, even though the 17 points of `Samples` live on a non-square fractional dual lattice, `toric` automatically split them into **3 rectangular buffers of sizes 9, 4, and 4 (100% dense, zero wasted padding!)** and compiled `Hex` into a 4-simplex exact Fourier kernel.

---

## Part 2: The Discrete Twin — Counting a Trillion Points in $O(1)$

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

### 2.1 Set-Builder Polytopes and the Three-Stage Model

```toric
poly P = { [x, y]: R^2 | x >= 0 and y >= 0 and 2 * x + 2 * y <= 1 };
dom Tri[t: Int | t >= 1] = (t * P) @ Z^2;
dom OpenTri[t: Int | t >= 1] = interior(t * P) @ Z^2;
```

`P` is the right triangle with corners $(0, 0)$, $(\tfrac{1}{2}, 0)$, and $(0, \tfrac{1}{2})$. Notice how `toric` separates your program into **three stages**, visible right in the brackets vs. parentheses:

| Stage | Syntax | What lives here |
|---|---|---|
| **Stage 0** (fixed geometry) | top-level `space`, `lattice`, `poly` | Exact rational spaces, grids, and polytopes |
| **Stage 1** (symbolic integers) | square brackets `[t: Int \| t >= 1]` | Presburger integer parameters with proved preconditions |
| **Stage 2** (runtime values) | parentheses `(xi: R^2)` | Floating-point/complex values, tables, and loops |

Because `t` lives in Stage 1 (`[t: Int | t >= 1]`), the compiler can reason about `Tri[t]` and `OpenTri[t]` for **all** $t \ge 1$ at once—including proving `static_assert!(subset(OpenTri[t], Tri[t]))` without picking a concrete value of `t`.

When calling a function like `count[t]()` from inside another definition over the same parameter name `t`, `toric` lets you elide redundant `[t]` arguments (`card(Tri)` means `card(Tri[t])`).

Also notice `[0..N] @ Z^1` in `Line[N]`: half-open `..` includes `0, 1, ..., N - 1`, whereas closed `..=` (used in Part 1's `[-2..=2]^2`) includes both endpoints.

![The three objects of Part 2: rational base triangle poly P with half-integer corners, closed Tri vs open interior OpenTri, and half-open 1D domain Line](images/03b-rational-triangle-and-line.png)
*Left: `poly P` sits inside the unit square with half-integer corners $(1/2, 0)$ and $(0, 1/2)$ (area $1/8$). Middle: Closed `Tri[t]` includes boundary lattice points, whereas `OpenTri[t]` keeps only strictly interior points (at $t = 5$, just $(1, 1)$). Right: Half-open `Line[N] = [0..N] @ Z^1` captures the $N$ integers $0 \dots N - 1$.*

### 2.2 Period-2 Ehrhart Quasi-Polynomials & Reciprocity

Ask `toric inspect` what it synthesized for `examples/03_robins_ehrhart_brion.toric`:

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

Look closely at those two formulas—this is **Robins Example 11.12**, and it is astonishing:

- Because `P` has **half-integer** corners ($\tfrac{1}{2}$), scaling it by `t` puts the corners on $\mathbb{Z}^2$ only when `t` is even. So `card(Tri[t])` splits into **two chambers**: one for `t % 2 == 0`, one for `t % 2 == 1`!
- Now plug **$t \mapsto -t$** into `Tri`'s formulas:
  - Even: $\frac{8 + 6(-t) + (-t)^2}{8} = \frac{8 - 6t + t^2}{8}$ — **literally `OpenTri`'s formula!**
  - Odd: $\frac{3 + 4(-t) + (-t)^2}{8} = \frac{3 - 4t + t^2}{8}$ — **literally `OpenTri`'s formula!**
  That is **Ehrhart–Macdonald reciprocity**: $L_{P^\circ}(t) = (-1)^d L_P(-t)$.

![Scaled rational triangle t*P on Z^2 for t = 2, 3, 4, 5 showing period-2 parity and the first interior point at t = 5](images/04-ehrhart-period2-reciprocity.png)
*Because `P` has half-integer corners, `t * P` aligns with $\mathbb{Z}^2$ when `t` is even ($t = 2, 4$) and cuts halfway between grid lines when `t` is odd ($t = 3, 5$). At $t = 5$, the first strict interior point $(1, 1)$ appears (`OpenTri[5]` has cardinality 1).*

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

### 2.3 `closed_sum`: Summing Over $10^{12}$ Lattice Points in $O(1)$

`toric` has two reduction keywords:

- `sum n in D => body` loops over every point of `D`.
- `closed_sum n in D => body` **refuses to compile** unless the compiler can collapse the sum symbolically using Barvinok/Ehrhart polynomials or **Discrete Brion's theorem**.

In `03_robins_ehrhart_brion.toric`:

- `e2pi(x)` is shorthand for $e^{2\pi i x}$ (and `tau` is $2\pi$).
- `transform[1000000]([0, 0])` sums $e^{2\pi i \langle n, \xi \rangle}$ over all **125 billion** integer points of `Tri[1000000]` in a fraction of a millisecond by summing just **3 vertex tangent cones**:

![Discrete Brion's theorem decomposing a sum over O(t^2) lattice points in t*P into 3 vertex tangent cones](images/05-discrete-brion-cones.png)
*Discrete Brion's theorem expresses a polynomial or exponential lattice sum over `Tri[t]` ($O(t^2)$ points) as an exact $O(1)$ combination of three local vertex tangent-cone sums.*

  ```sh
  cargo run -p toric-cli -- run examples/03_robins_ehrhart_brion.toric 'transform[1000000]([0, 0])'
  # 125000750001+0i
  ```

- `moment[N]` collapses $\sum_{i=0}^{N-1} i^2$ into the exact formula `toric inspect` prints:
  ```text
  fn moment[N | N >= 1]() -> Int
    - closed_sum Line[N]
      mode: polynomial
      sum:
        when N >= 2 => (N - 3*N^2 + 2*N^3) / 6
  ```
- `trig_moment[1000000](0.5)` evaluates $\sum_{k=0}^{999999} k \cos(\pi k) = -500000$ in $O(1)$ without looping a million times!

---

## Part 3: Moving Indices Around — Morphisms (`aff`), Views, Adjoints, and Fibers

Parts 1 and 2 showed how `toric` represents continuous regions (`poly`), grids (`lattice`), and discrete index sets (`dom`). Once index sets are first-class types, **mappings between index sets** become first-class verified objects too—declared with `aff`.

Let's look at the core patterns from [`examples/08_affine_morphisms_adjoints_cute.toric`](../examples/08_affine_morphisms_adjoints_cute.toric).

### 3.1 First-Class Index Morphisms (`aff`)

Suppose we have an $N \times N$ square grid `Grid[N]` partitioned along its edges:

```toric
dom Grid[N: Int | N >= 3] = [0..N]^2 @ Z^2;
dom EastEdge[N: Int | N >= 3] = [N - 1..N, 0..N] @ Z^2;
dom WestBulk[N: Int | N >= 3] = Grid[N] \ EastEdge[N];
dom WestEdge[N: Int | N >= 3] = [0..1, 0..N] @ Z^2;
dom EastBulk[N: Int | N >= 3] = Grid[N] \ WestEdge[N];

// 1. Bijective toroidal shift (wraps EastEdge around to i = 0) and its exact inverse:
aff wrap_east[N: Int | N >= 3]: Grid[N] -> Grid[N] = match [i, j] in Grid[N] {
    | EastEdge[N] => [0, j],
    | WestBulk[N] => [i + 1, j],
};
aff wrap_west[N: Int | N >= 3] = wrap_east[N].inv();

// 2. Many-to-one Neumann boundary clamping (collides at i = 0):
aff clamp_west[N: Int | N >= 3]: Grid[N] -> Grid[N] = match [i, j] in Grid[N] {
    | WestEdge[N] => [0, j],
    | EastBulk[N] => [i - 1, j],
};

// 3. Stride-2 multigrid injection (odd target coordinates have empty fibers):
aff inject2[N: Int | N >= 3]: Grid[N] -> Grid[2 * N] = [i, j] -> [2 * i, 2 * j];

static_assert!(bijective(wrap_east[N]));
static_assert!(injective(inject2[N]));
```

Every `aff` declaration is proved **total**, **single-valued**, and **in-bounds** of its target domain across all valid `N >= 3`—and `match` morphisms additionally verify that their arms form an exact disjoint partition of the source domain.

![Three fundamental index morphisms in toric: bijective toroidal wrap_east, many-to-one boundary clamp_west, and stride-2 multigrid injection inject2](images/06-index-morphisms-aff.png)
*Three canonical `aff` morphisms: `wrap_east` is 1-to-1 and onto (`bijective`, so `.inv()` exists); `clamp_west` folds two columns onto `i = 0` (many-to-one); `inject2` embeds `Grid[N]` into the even points of `Grid[2*N]` (`injective`, leaving odd points with empty fibers).*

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

### 3.2 Zero-Copy Views (`.at`) & Scatter-Free Linear Adjoints (`.push_add`)

Given a table `u: B => Float` and a morphism `f: A -> B`, `toric` gives you two dual operations without manual index math or atomic write races:

- **Contravariant pullback view (`u.at(f) : A => Float`):** A zero-copy read view where `u.at(f)[p]` reads `u[f(p)]` (chained `.at` calls fuse automatically into a single composed morphism!).
- **Covariant linear adjoint (`v.push_add(f) : B => Float`):** The exact linear transpose of `.at(f)`. Instead of scattering writes (which races when `f` is many-to-one like `clamp_west`), `toric` inverts `f` symbolically and sums over each target point's preimage fiber `f.fiber(q)`—automatically adding colliding boundary terms and zero-filling empty fibers (like odd points of `inject2`)!

```toric
fn apply_mixed_stencil[N: Int | N >= 3](u: Grid[N] => Float) -> Grid[N] => Float {
    let e = u.at(wrap_east[N]);
    let w = u.at(clamp_west[N]);
    let sw = w.at(clamp_south[N]); // fuses into u.at(clamp_south.then(clamp_west))
    for p in Grid[N] => 4.0 * u[p] - e[p] - 2.0 * w[p] - sw[p]
}

fn adjoint_mixed_stencil[N: Int | N >= 3](v: Grid[N] => Float) -> Grid[N] => Float {
    let adj_e = v.push_add(wrap_east[N]);
    let adj_w = v.push_add(clamp_west[N]);
    let adj_sw = v.push_add(clamp_south[N].then(clamp_west[N]));
    for q in Grid[N] => 4.0 * v[q] - adj_e[q] - 2.0 * adj_w[q] - adj_sw[q]
}
```

By construction, $\langle L u, v \rangle = \langle u, L^* v \rangle$ holds to machine precision across mixed toroidal, clamped, and multigrid operators:

```sh
cargo run -p toric-cli -- run examples/08_affine_morphisms_adjoints_cute.toric 'stencil_and_multigrid_adjoint_residual[5]()'
# 0.000000000000007105427357601002
```

### 3.3 Correlated Fibers (`f.fiber(y)`): Dynamic Slices in $O(1)$

For any morphism `f: A -> B` and runtime target index `y: Index<B>`, **`f.fiber(y)`** is the exact preimage domain $\{ x \in A \mid f(x) = y \}$. Under the hood, `toric` promotes the runtime coordinates of `y` into scoped **Stage-1 Presburger parameters**, so `card(f.fiber(y))` and `closed_sum x in f.fiber(y) => ...` still collapse to **loop-free $O(1)$ formulas**!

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
*Left: `u.at(f)` pulls values backward along `f`, whereas `v.push_add(f)` sums each target's fiber race-free (`v₀ + v₁` at clamped index `0`, `0` at empty-fiber index `3`). Right: `pair_sum[4].fiber(y)` slices `Grid[4]` along the anti-diagonals $i + j = y$, whose cardinalities `1, 2, 3, 4, 3, 2, 1` and polynomial/exponential moments compile to loop-free $O(1)$ chamber formulas.*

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
| **Reductions** | `card(D)`, `sum p in D => e`, `closed_sum p in D => e` | Exact counting, loops, and $O(1)$ Brion/Ehrhart sums |
| **Spectral** | `fourier(P)(xi)`, `inv_fourier(P)(x)`, `Bandlimited<P, L, W>`, `f.mul_onto(g, L)` | Exact continuous transforms and alias-free sampling |
| **Shorthands** | `tau` ($2\pi$), `e2pi(x)` ($e^{2\pi i x}$), `x^k`, `norm_sq(x)` | Concise math operators |
| **Tests** | `test "name" { assert!(...); assert_eq!(a, b); assert_near!(a, b[, tol]); }` | Self-contained numeric & geometric tests |

---

## Where to Go Next

All eight flagship examples in [`examples/`](../examples/) are verified by `toric test examples/` and compile cleanly to standalone Rust:

| Example | What it introduces next |
|---|---|
| [`01_bcc_shannon_dealiasing.toric`](../examples/01_bcc_shannon_dealiasing.toric) | 3D body-centered cubic (BCC) truncated-octahedron Voronoi packing/tiling and Shannon dealiasing |
| [`02_hexagonal_a2_sampling.toric`](../examples/02_hexagonal_a2_sampling.toric) | *(Part 1 of this tutorial)* 2D hexagonal $A_2$ metric, Voronoi cell, 4-multi-tiling, and `Bandlimited` |
| [`03_robins_ehrhart_brion.toric`](../examples/03_robins_ehrhart_brion.toric) | *(Part 2 of this tutorial)* Period-2 Ehrhart quasi-polynomials, reciprocity, and $O(1)$ `closed_sum` |
| [`04_wavefront_and_packed_tri.toric`](../examples/04_wavefront_and_packed_tri.toric) | Causal tiled recurrences (`#[tile(4, 4)] rec dp`) and zero-padding `#[layout(packed)]` triangular tables |
| [`05_permutohedron_stokes_polar.toric`](../examples/05_permutohedron_stokes_polar.toric) | Lower-dimensional Hausdorff measures/Fourier (`permutohedron`), `polar`, Pick's theorem, and `facet_sum` Stokes' theorem |
| [`06_cosets_congruences_dft.toric`](../examples/06_cosets_congruences_dft.toric) | Finite quotient groups (`coset C = Z^2 / L2`), Pontryagin DFT, congruence domains, and periodic `coset_sum` Brion collapse |
| [`07_poisson_hilbert_e8.toric`](../examples/07_poisson_hilbert_e8.toric) | Parametric Fourier scaling, runtime-to-Stage-1 `#[param] let`, `Bandlimited` Hilbert-space algebra, and 8D $E_8$ invariants |
| [`08_affine_morphisms_adjoints_cute.toric`](../examples/08_affine_morphisms_adjoints_cute.toric) | *(Part 3 of this tutorial, plus more)* 5-point stencil halo synthesis, cross-lattice `ambient` maps, and CuTe `#[layout(custom(m))]` / `#[schedule(s)]` |
