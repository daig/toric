//! Continuous polytope Fourier transform `hat(1_P)(xi)` via Brion's vertex theorem,
//! Opitz divided-difference smoothing, and Robins' face-poset Combinatorial Divergence.

use std::collections::{BTreeMap, BTreeSet};
use std::f64::consts::TAU;
use std::sync::OnceLock;

use isl::BasicSet;

use crate::{
    AmbientSpace, Complex, GeomError, GeomResult, HalfSpace, NncPoly, Rat, RatMat, RatVec,
};

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn factorial(d: usize) -> f64 {
    (1..=d).fold(1.0, |a, b| a * b as f64)
}

fn edges(vertices: &[RatVec]) -> GeomResult<RatMat> {
    RatMat::from_cols(
        vertices[1..]
            .iter()
            .map(|v| v.sub(&vertices[0]).map(RatVec::into_vec))
            .collect::<GeomResult<Vec<_>>>()?,
    )
}

/// An embedded simplex with exact coordinate geometry.
#[derive(Clone, Debug)]
pub struct FourierSimplex {
    pub vertices: Vec<Vec<f64>>,
    pub exact_vertices: Vec<RatVec>,
    pub det_abs: f64,
    pub exact_det_abs: Rat,
    pub jacobian: f64,
    pub exact_jacobian_sq: Rat,
}

impl FourierSimplex {
    fn new(space: &AmbientSpace, exact_vertices: Vec<RatVec>) -> GeomResult<Self> {
        let k = exact_vertices.len() - 1;
        let e = edges(&exact_vertices)?;
        let exact_det_abs = if k == space.dim() {
            e.det()?.abs()
        } else {
            Rat::zero()
        };
        let exact_jacobian_sq = if k == 0 {
            Rat::one()
        } else {
            e.transpose()
                .mul_mat(space.gram())?
                .mul_mat(&e)?
                .det()?
                .abs()
        };
        Ok(Self {
            vertices: exact_vertices.iter().map(RatVec::to_f64_vec).collect(),
            det_abs: exact_det_abs.to_f64(),
            exact_vertices,
            exact_det_abs,
            jacobian: exact_jacobian_sq.to_f64().sqrt(),
            exact_jacobian_sq,
        })
    }

    /// Evaluate using coordinate frequency (the metric is applied by `PolyFourier`).
    pub fn eval(&self, eta: &[f64]) -> Complex {
        self.kernel(eta).scale(self.det_abs)
    }

    /// Evaluate Hausdorff measure at the coordinate covector eta = G xi.
    pub fn eval_metric(&self, eta: &[f64]) -> Complex {
        self.kernel(eta).scale(self.jacobian)
    }

    fn kernel(&self, eta: &[f64]) -> Complex {
        let phases: Vec<_> = self.vertices.iter().map(|v| -TAU * dot(eta, v)).collect();
        divided_difference(&phases)
    }
}

fn divided_difference(phases: &[f64]) -> Complex {
    if phases.iter().all(|&p| (p - phases[0]).abs() == 0.0) {
        return Complex::exp_i(phases[0]) / factorial(phases.len() - 1);
    }
    if phases
        .iter()
        .enumerate()
        .all(|(j, a)| phases[j + 1..].iter().all(|b| (a - b).abs() > 0.25))
    {
        return phases
            .iter()
            .enumerate()
            .fold(Complex::ZERO, |sum, (j, a)| {
                let term = phases
                    .iter()
                    .enumerate()
                    .filter(|(k, _)| *k != j)
                    .fold(Complex::exp_i(*a), |term, (_, b)| {
                        term / Complex::new(0.0, a - b)
                    });
                sum + term
            });
    }
    opitz(phases)
}

fn triangular_product(a: &[Vec<Complex>], b: &[Vec<Complex>]) -> Vec<Vec<Complex>> {
    let n = a.len();
    let mut out = vec![vec![Complex::ZERO; n]; n];
    for (i, row) in out.iter_mut().enumerate() {
        for (j, entry) in row.iter_mut().enumerate().skip(i) {
            *entry = (i..=j).fold(Complex::ZERO, |sum, k| sum + a[i][k] * b[k][j]);
        }
    }
    out
}

/// Opitz's matrix exponential with mean shift and scaling and squaring.
fn opitz(phases: &[f64]) -> Complex {
    let n = phases.len();
    let mean = phases.iter().map(|p| p / n as f64).sum::<f64>();
    let norm = phases
        .iter()
        .enumerate()
        .map(|(j, p)| (p - mean).abs() + f64::from(j + 1 < n))
        .fold(0.0, f64::max);
    if !norm.is_finite() {
        return Complex::new(f64::NAN, f64::NAN);
    }
    let squarings = (norm.log2() + 2.0).ceil().max(0.0) as i32;
    let mut scale = 2.0_f64.powi(-squarings);
    let mut matrix = vec![vec![Complex::ZERO; n]; n];
    let mut result = matrix.clone();
    for (j, row) in matrix.iter_mut().enumerate() {
        row[j] = Complex::new(0.0, (phases[j] - mean) * scale);
        if j + 1 < n {
            row[j + 1] = Complex::from_real(scale);
        }
        result[j][j] = Complex::ONE;
    }
    let mut term = result.clone();
    // Higher superdiagonals first appear at degree n-1.
    let degree = if n <= 4 { 16 } else { n + 15 };
    for k in 1..=degree {
        term = triangular_product(&term, &matrix);
        for (i, row) in term.iter_mut().enumerate() {
            for (j, entry) in row.iter_mut().enumerate().skip(i) {
                *entry = *entry / k as f64;
                result[i][j] = result[i][j] + *entry;
            }
        }
    }
    for _ in 0..squarings {
        // Evaluate the diagonal analytically to avoid amplifying its roundoff.
        for (j, row) in result.iter_mut().enumerate() {
            row[j] = Complex::exp_i((phases[j] - mean) * scale);
        }
        result = triangular_product(&result, &result);
        scale *= 2.0;
    }
    result[0][n - 1] * Complex::exp_i(mean)
}

/// A face of a convex piece, with ambient Hausdorff measure.
#[derive(Clone, Debug)]
pub struct FaceNode {
    pub dim: usize,
    pub vertices: Vec<RatVec>,
    pub hausdorff_volume: f64,
    pub linear_basis: Vec<Vec<f64>>,
    pub sample_point: Vec<f64>,
    pub facets: Vec<(usize, Vec<f64>)>,
}

/// All nonempty faces, in ascending dimension order (the root is last).
#[derive(Clone, Debug)]
pub struct FacePoset {
    pub faces: Vec<FaceNode>,
}

impl FacePoset {
    /// Evaluate Robins' combinatorial divergence recurrence in coordinate space.
    pub fn eval_combinatorial_divergence(&self, eta: &[f64], tol: f64) -> Complex {
        let mut values = Vec::with_capacity(self.faces.len());
        for face in &self.faces {
            // eta is the covector G xi. Its pairings with a G-orthonormal
            // basis are the components of the tangential projection.
            let norm_squared = face
                .linear_basis
                .iter()
                .map(|u| dot(eta, u).powi(2))
                .sum::<f64>();
            let value = if face.dim == 0 || norm_squared.sqrt() <= tol {
                Complex::exp_i(-TAU * dot(eta, &face.sample_point)).scale(face.hausdorff_volume)
            } else {
                let sum = face
                    .facets
                    .iter()
                    .fold(Complex::ZERO, |sum, (index, normal)| {
                        sum + values[*index] * dot(eta, normal)
                    });
                sum / Complex::new(0.0, -TAU * norm_squared)
            };
            values.push(value);
        }
        values.last().copied().unwrap_or(Complex::ZERO)
    }
}

/// A simplicial tangent cone from the triangulation of a convex piece.
#[derive(Clone, Debug)]
pub struct BrionVertexCone {
    pub vertex: Vec<f64>,
    pub edges: Vec<Vec<f64>>,
    pub det_abs: f64,
}

impl BrionVertexCone {
    /// Evaluate the cone contribution away from its singular hyperplanes.
    pub fn eval_brion_generic(&self, eta: &[f64], tol: f64) -> Option<Complex> {
        let mut value = Complex::exp_i(-TAU * dot(eta, &self.vertex)).scale(self.det_abs);
        for edge in &self.edges {
            let frequency = dot(eta, edge);
            if frequency.abs() <= tol {
                return None;
            }
            value = value / Complex::new(0.0, TAU * frequency);
        }
        Some(value)
    }
}

fn rational(value: &isl::Val) -> Rat {
    Rat::from_isl_val(value).expect("finite rational coefficient")
}

fn halfspaces(basic: &BasicSet) -> Vec<HalfSpace> {
    basic
        .constraints()
        .iter()
        .map(|constraint| {
            let row = constraint.coefficients();
            let coeffs = RatVec::new((1..row.len()).map(|i| rational(&row.element(i))).collect());
            let rhs = -rational(&row.element(0));
            if constraint.is_equality() {
                HalfSpace::eq(coeffs, rhs)
            } else {
                HalfSpace::ge(coeffs, rhs)
            }
        })
        .collect()
}

/// Partition using the first violated inequality of each preceding convex piece.
/// Boundaries can be closed after subtraction since they have zero ambient measure.
fn disjoint_pieces(poly: &NncPoly) -> GeomResult<Vec<BasicSet>> {
    let mut previous: Vec<Vec<HalfSpace>> = Vec::new();
    let mut pieces = Vec::new();
    for basic in poly.closure_rational_set()?.basic_sets() {
        let basic = basic.detect_equalities()?;
        if basic.is_empty()? || basic.constraints().iter().any(isl::Constraint::is_equality) {
            continue;
        }
        let constraints = halfspaces(&basic);
        let mut pending = vec![NncPoly::from_halfspaces(
            poly.ctx(),
            poly.space().clone(),
            &constraints,
        )?];
        for earlier in &previous {
            let mut next = Vec::new();
            for mut rest in pending {
                for h in earlier {
                    let single = NncPoly::from_halfspaces(
                        poly.ctx(),
                        poly.space().clone(),
                        std::slice::from_ref(h),
                    )?;
                    let outside = rest.subtract(&single)?;
                    if !outside.is_empty()? {
                        next.push(outside);
                    }
                    rest = rest.intersect(&single)?;
                }
            }
            pending = next;
        }
        previous.push(constraints);
        for part in pending {
            for basic in part.closure_rational_set()?.basic_sets() {
                let basic = basic.detect_equalities()?;
                if !basic.is_empty()?
                    && !basic.constraints().iter().any(isl::Constraint::is_equality)
                {
                    pieces.push(basic);
                }
            }
        }
    }
    Ok(pieces)
}

fn equality_scale(basic: &BasicSet, d: usize) -> Option<Rat> {
    let mut rows = Vec::new();
    for c in basic.constraints() {
        if !c.is_equality() {
            continue;
        }
        let coeffs = c.coefficients();
        let mut row = (0..d)
            .map(|i| rational(&coeffs.element(i + 1)))
            .collect::<Vec<_>>();
        row.push(-rational(&coeffs.element(0)));
        rows.push(row);
    }
    if rows.is_empty() {
        return Some(Rat::one());
    }
    let mut row_idx = 0;
    let mut pivots = Vec::new();
    for col in 0..d {
        let Some(p) = (row_idx..rows.len()).find(|&r| !rows[r][col].is_zero()) else {
            continue;
        };
        rows.swap(row_idx, p);
        let inv = Rat::one() / rows[row_idx][col].clone();
        for v in &mut rows[row_idx][col..=d] {
            *v = &*v * &inv;
        }
        for r in 0..rows.len() {
            if r != row_idx && !rows[r][col].is_zero() {
                let factor = rows[r][col].clone();
                for c in col..=d {
                    let sub = &factor * &rows[row_idx][c];
                    rows[r][c] = &rows[r][c] - &sub;
                }
            }
        }
        pivots.push((row_idx, col));
        row_idx += 1;
    }
    if rows[row_idx..].iter().any(|r| !r[d].is_zero()) {
        return None;
    }
    let mut x0 = vec![Rat::zero(); d];
    for (r, c) in pivots {
        x0[c] = rows[r][d].clone();
    }
    let (_, lcm) = RatVec::new(x0).clear_denominators();
    Some(Rat::from(lcm))
}

fn scale_basic(basic: &BasicSet, d: usize, scale: &Rat) -> GeomResult<BasicSet> {
    let space = basic.set_space();
    let ctx = basic.ctx();
    let mut out = BasicSet::universe(space.clone()).set_rational(true);
    for c in basic.constraints() {
        let coeffs = c.coefficients();
        let c0 = (&rational(&coeffs.element(0)) * scale).to_isl_val(ctx)?;
        let mut built = if c.is_equality() {
            isl::Constraint::equality_zero(space.clone())
        } else {
            isl::Constraint::inequality_zero(space.clone())
        }
        .set_constant(c0);
        for i in 0..d {
            built = built.set_coefficient(isl::LocalSpaceDim::Set, i, coeffs.element(i + 1));
        }
        out = out.add_constraint(built);
    }
    Ok(out)
}

pub(crate) fn vertices(basic: &BasicSet, d: usize) -> GeomResult<Vec<RatVec>> {
    let Some(scale) = equality_scale(basic, d) else {
        return Ok(Vec::new());
    };
    let target = if scale.is_one() {
        basic.clone()
    } else {
        scale_basic(basic, d, &scale)?
    };
    let mut points = Vec::new();
    target.compute_vertices()?.foreach_vertex(|vertex| {
        let expr = vertex.expr()?;
        let point = RatVec::new(
            (0..d)
                .map(|i| {
                    let aff = expr.at(i);
                    rational(&aff.coefficients().unwrap().element(0))
                        / (&rational(&aff.denominator().unwrap()) * &scale)
                })
                .collect(),
        );
        if !points.contains(&point) {
            points.push(point);
        }
        Ok(())
    })?;
    Ok(points)
}

/// Exact Gram-Schmidt determines affine rank and prevents spurious basis vectors
/// from floating-point residuals on lower-dimensional faces.
fn orthogonal_basis(space: &AmbientSpace, points: &[RatVec]) -> GeomResult<Vec<RatVec>> {
    let mut basis: Vec<RatVec> = Vec::new();
    for point in &points[1..] {
        let mut v = point.sub(&points[0])?;
        for u in &basis {
            v = v.sub(&u.scale(&(space.inner_product(&v, u)? / space.inner_product(u, u)?)))?;
        }
        if !v.is_zero() {
            basis.push(v);
        }
    }
    Ok(basis)
}

fn unit(space: &AmbientSpace, v: &RatVec) -> GeomResult<Vec<f64>> {
    // Scale exactly before conversion to avoid underflow in the squared norm.
    let max = v
        .as_slice()
        .iter()
        .map(Rat::abs)
        .max()
        .unwrap_or_else(Rat::zero);
    let v = v.scale(&max.inv()?);
    let norm = space.inner_product(&v, &v)?.to_f64().sqrt();
    let v = v.to_f64_vec();
    Ok(v.iter().map(|x| x / norm).collect())
}

fn subset(a: &[usize], b: &[usize]) -> bool {
    a.iter().all(|i| b.binary_search(i).is_ok())
}

#[derive(Clone, Debug)]
struct Incidence {
    points: Vec<RatVec>,
    tight: Vec<Vec<usize>>,
}

#[derive(Default)]
struct Triangulation {
    simplices: Vec<Vec<usize>>,
    facets: Vec<Vec<usize>>,
}

impl Incidence {
    fn new(piece: &BasicSet, d: usize) -> GeomResult<Self> {
        let points = vertices(piece, d)?;
        let mut tight = Vec::new();
        for h in halfspaces(piece) {
            let mut indices = Vec::new();
            for (i, v) in points.iter().enumerate() {
                if h.coeffs.dot(v)? == h.rhs {
                    indices.push(i);
                }
            }
            tight.push(indices);
        }
        Ok(Self { points, tight })
    }

    // Facets are the maximal proper intersections with supporting hyperplanes.
    // Pulling only needs facets opposite the first vertex unless building the poset.
    fn triangulate(
        &self,
        face: &[usize],
        all: bool,
        cache: &mut BTreeMap<Vec<usize>, Triangulation>,
    ) {
        if cache.contains_key(face) {
            return;
        }
        let mut result = Triangulation::default();
        if face.len() == 1 {
            result.simplices.push(face.to_vec());
        } else {
            let candidates: BTreeSet<Vec<usize>> = self
                .tight
                .iter()
                .filter(|h| all || h.binary_search(&face[0]).is_err())
                .map(|h| {
                    face.iter()
                        .copied()
                        .filter(|i| h.binary_search(i).is_ok())
                        .collect()
                })
                .filter(|f: &Vec<usize>| !f.is_empty() && f.len() < face.len())
                .collect();
            for facet in &candidates {
                if candidates
                    .iter()
                    .any(|g| g.len() > facet.len() && subset(facet, g))
                {
                    continue;
                }
                self.triangulate(facet, all, cache);
                if facet[0] != face[0] {
                    for base in &cache[facet].simplices {
                        let mut simplex = base.clone();
                        simplex.push(face[0]);
                        result.simplices.push(simplex);
                    }
                }
                if all {
                    result.facets.push(facet.clone());
                }
            }
        }
        cache.insert(face.to_vec(), result);
    }

    fn vertices(&self, indices: &[usize]) -> Vec<RatVec> {
        indices.iter().map(|&i| self.points[i].clone()).collect()
    }

    fn compile_faces(&self, space: &AmbientSpace) -> GeomResult<FacePoset> {
        let root: Vec<_> = (0..self.points.len()).collect();
        let mut cache = BTreeMap::new();
        self.triangulate(&root, true, &mut cache);
        let mut data: Vec<_> = cache.into_iter().collect();
        data.sort_by_key(|(_, t)| t.simplices[0].len());
        let mut faces = Vec::new();
        let mut face_index = BTreeMap::new();
        for (indices, triangulation) in data {
            let vs = self.vertices(&indices);
            let basis = orthogonal_basis(space, &vs)?;
            let dim = basis.len();
            let mut boundary = Vec::new();
            for sub in triangulation.facets {
                let apex = indices
                    .iter()
                    .find(|k| sub.binary_search(k).is_err())
                    .unwrap();
                let mut outward = self.points[sub[0]].sub(&self.points[*apex])?;
                let (j, sub_basis): &(usize, Vec<RatVec>) = &face_index[&sub];
                for u in sub_basis {
                    outward = outward.sub(&u.scale(
                        &(space.inner_product(&outward, u)? / space.inner_product(u, u)?),
                    ))?;
                }
                boundary.push((*j, unit(space, &outward)?));
            }
            let mut volume = 0.0;
            for simplex in triangulation.simplices {
                volume += if dim == 0 {
                    1.0
                } else {
                    let e = edges(&self.vertices(&simplex))?;
                    e.transpose()
                        .mul_mat(space.gram())?
                        .mul_mat(&e)?
                        .det()?
                        .to_f64()
                        .sqrt()
                        / factorial(dim)
                };
            }
            let linear_basis = basis
                .iter()
                .map(|v| unit(space, v))
                .collect::<GeomResult<_>>()?;
            face_index.insert(indices, (faces.len(), basis));
            faces.push(FaceNode {
                dim,
                sample_point: vs[0].to_f64_vec(),
                vertices: vs,
                hausdorff_volume: volume,
                linear_basis,
                facets: boundary,
            });
        }
        Ok(FacePoset { faces })
    }
}

// Disjointify only within a common affine hull. Distinct k-flats meet
// in dimension at most k-1, so their measures add without slicing.
struct Flat {
    origin: RatVec,
    basis: RatMat,
    projection: RatMat,
    union: NncPoly,
}

impl Flat {
    fn new(poly: &NncPoly, points: &[RatVec]) -> GeomResult<Self> {
        let vectors = orthogonal_basis(poly.space(), points)?;
        let basis = RatMat::from_cols(vectors.into_iter().map(RatVec::into_vec).collect())?;
        let dual = basis.transpose().mul_mat(poly.space().gram())?;
        let projection = dual.mul_mat(&basis)?.inv()?.mul_mat(&dual)?;
        Ok(Self {
            origin: points[0].clone(),
            union: NncPoly::empty(poly.ctx(), AmbientSpace::euclidean(basis.cols())),
            basis,
            projection,
        })
    }

    fn lift(&self, y: &RatVec) -> GeomResult<RatVec> {
        self.origin.add(&self.basis.mul_vec(y)?)
    }

    fn insert(&mut self, points: &[RatVec]) -> GeomResult<bool> {
        let mut projected = Vec::new();
        for x in points {
            let y = self.projection.mul_vec(&x.sub(&self.origin)?)?;
            if self.lift(&y)? != *x {
                return Ok(false);
            }
            projected.push(y);
        }
        self.union = self.union.union(&NncPoly::from_vertices(
            self.union.ctx(),
            self.union.space().clone(),
            &projected,
        )?)?;
        Ok(true)
    }
}

fn intrinsic_pieces(poly: &NncPoly, k: isize) -> GeomResult<Vec<Incidence>> {
    if k == poly.dim() as isize {
        return disjoint_pieces(poly)?
            .iter()
            .map(|b| Incidence::new(b, poly.dim()))
            .collect();
    }
    let mut pieces = Vec::new();
    let mut flats = Vec::<Flat>::new();
    let mut seen = std::collections::HashSet::new();
    'piece: for basic in poly.closure_rational_set()?.basic_sets() {
        if k < 0 || crate::nnc::piece_dim(&basic)? != k {
            continue;
        }
        let points = vertices(&basic, poly.dim())?;
        if k == 0 {
            if seen.insert(points[0].clone()) {
                pieces.push(Incidence {
                    points,
                    tight: Vec::new(),
                });
            }
            continue;
        }
        for flat in &mut flats {
            if flat.insert(&points)? {
                continue 'piece;
            }
        }
        let mut flat = Flat::new(poly, &points)?;
        flat.insert(&points)?;
        flats.push(flat);
    }
    for flat in flats {
        for basic in disjoint_pieces(&flat.union)? {
            let mut piece = Incidence::new(&basic, k as usize)?;
            // Incidence and pulling triangulations are invariant under the lift.
            for point in &mut piece.points {
                *point = flat.lift(point)?;
            }
            pieces.push(piece);
        }
    }
    Ok(pieces)
}

impl NncPoly {
    /// Distinct rational vertices of the closure of a non-parametric bounded polyhedron.
    pub fn vertices(&self) -> GeomResult<Vec<RatVec>> {
        if self.n_params() != 0 {
            return Err(GeomError::ParametricNotSupported("vertices"));
        }
        if !self.is_bounded()? {
            return Err(GeomError::UnboundedPolytope);
        }
        let mut all = Vec::new();
        for basic in self.closure_rational_set()?.basic_sets() {
            for v in vertices(&basic, self.dim())? {
                if !all.contains(&v) {
                    all.push(v);
                }
            }
        }
        Ok(all)
    }

    /// Exterior facets with outward metric unit normals tangent to each piece.
    pub fn oriented_facets(&self) -> GeomResult<Vec<(Self, Vec<f64>)>> {
        if self.n_params() != 0 {
            return Err(GeomError::ParametricNotSupported("oriented_facets"));
        }
        if !self.is_bounded()? {
            return Err(GeomError::UnboundedPolytope);
        }
        let k = self.intrinsic_dim()?;
        if k < 1 {
            return Err(GeomError::InvalidInput(
                "oriented_facets requires intrinsic dimension >= 1".into(),
            ));
        }
        let pieces = intrinsic_pieces(self, k)?;
        let boundary = (pieces.len() > 1).then(|| self.boundary()).transpose()?;
        let mut result = Vec::new();
        for piece in pieces {
            let nodes = piece.compile_faces(self.space())?.faces;
            for (j, normal) in &nodes.last().unwrap().facets {
                let mut facet =
                    Self::from_vertices(self.ctx(), self.space().clone(), &nodes[*j].vertices)?;
                if let Some(boundary) = &boundary {
                    facet = facet.intersect(boundary)?;
                    if facet.intrinsic_dim()? != k - 1 {
                        continue;
                    }
                }
                result.push((facet, normal.clone()));
            }
        }
        Ok(result)
    }
}

/// Compiled continuous Fourier transform of a bounded rational NNC polytope.
#[derive(Clone, Debug)]
pub struct PolyFourier {
    space: AmbientSpace,
    simplices: Vec<FourierSimplex>,
    pieces: Vec<Incidence>,
    face_posets: OnceLock<Vec<FacePoset>>,
    vertex_cones: Vec<BrionVertexCone>,
    gram: Vec<Vec<f64>>,
    intrinsic_dim: isize,
    volume: f64,
}

impl PolyFourier {
    pub fn compile(poly: &NncPoly) -> GeomResult<Self> {
        Self::compile_measure(poly, false)
    }

    /// Transform of Hausdorff measure on the highest-dimensional pieces.
    pub fn compile_hausdorff(poly: &NncPoly) -> GeomResult<Self> {
        Self::compile_measure(poly, true)
    }

    fn compile_measure(poly: &NncPoly, intrinsic: bool) -> GeomResult<Self> {
        if poly.n_params() != 0 {
            return Err(GeomError::ParametricNotSupported("fourier"));
        }
        if !poly.is_bounded()? {
            return Err(GeomError::UnboundedPolytope);
        }
        let space = poly.space().clone();
        let d = space.dim();
        let gram = (0..d).map(|i| space.gram().row(i).to_f64_vec()).collect();
        let sqrt_gram_det = space.gram_det().to_f64().sqrt();
        let k = if intrinsic {
            poly.intrinsic_dim()?
        } else if poly.is_empty()? {
            -1
        } else {
            d as isize
        };
        let mut result = Self {
            space,
            simplices: Vec::new(),
            pieces: Vec::new(),
            face_posets: OnceLock::new(),
            vertex_cones: Vec::new(),
            gram,
            intrinsic_dim: k,
            volume: 0.0,
        };
        if k < 0 {
            return Ok(result);
        }
        for piece in intrinsic_pieces(poly, k)? {
            let root: Vec<_> = (0..piece.points.len()).collect();
            let mut cache = BTreeMap::new();
            piece.triangulate(&root, false, &mut cache);
            for indices in &cache[&root].simplices {
                let simplex = FourierSimplex::new(&result.space, piece.vertices(indices))?;
                for (j, vertex) in simplex.vertices.iter().enumerate() {
                    let edges = simplex
                        .exact_vertices
                        .iter()
                        .enumerate()
                        .filter(|(k, _)| *k != j)
                        .map(|(_, v)| v.sub(&simplex.exact_vertices[j]).map(|e| e.to_f64_vec()))
                        .collect::<GeomResult<_>>()?;
                    result.vertex_cones.push(BrionVertexCone {
                        vertex: vertex.clone(),
                        edges,
                        det_abs: if k == d as isize {
                            simplex.det_abs
                        } else {
                            simplex.jacobian
                        },
                    });
                }
                result.simplices.push(simplex);
            }
            result.pieces.push(piece);
        }
        if k != d as isize {
            result.volume =
                result.simplices.iter().map(|s| s.jacobian).sum::<f64>() / factorial(k as usize);
            return Ok(result);
        }
        let det_sum = result
            .simplices
            .iter()
            .fold(Rat::zero(), |sum, s| sum + s.exact_det_abs.clone());
        let factorial = (1..=d).fold(Rat::one(), |a, k| a * Rat::from_int(k));
        result.volume = (det_sum / factorial).to_f64() * sqrt_gram_det;
        Ok(result)
    }

    pub fn intrinsic_dim(&self) -> isize {
        self.intrinsic_dim
    }

    pub fn dim(&self) -> usize {
        self.space.dim()
    }
    pub fn space(&self) -> &AmbientSpace {
        &self.space
    }
    pub fn volume(&self) -> f64 {
        self.volume
    }
    pub fn simplices(&self) -> &[FourierSimplex] {
        &self.simplices
    }
    pub fn face_posets(&self) -> &[FacePoset] {
        self.face_posets.get_or_init(|| {
            self.pieces
                .iter()
                .map(|piece| {
                    piece
                        .compile_faces(&self.space)
                        .expect("validated incidence and positive definite metric")
                })
                .collect()
        })
    }
    pub fn vertex_cones(&self) -> &[BrionVertexCone] {
        &self.vertex_cones
    }

    fn coordinate_frequency(&self, xi: &[f64]) -> GeomResult<Vec<f64>> {
        if xi.len() != self.dim() {
            return Err(GeomError::DimensionMismatch {
                expected: self.dim(),
                actual: xi.len(),
            });
        }
        let eta: Vec<_> = self.gram.iter().map(|row| dot(row, xi)).collect();
        if eta.iter().any(|x| !x.is_finite()) {
            return Err(GeomError::InvalidInput(
                "non-finite Fourier frequency".into(),
            ));
        }
        Ok(eta)
    }

    pub fn eval(&self, xi: &[f64]) -> GeomResult<Complex> {
        let eta = self.coordinate_frequency(xi)?;
        if eta.iter().all(|&x| x == 0.0) {
            return Ok(Complex::from_real(self.volume));
        }
        let value = self
            .simplices
            .iter()
            .fold(Complex::ZERO, |sum, s| sum + s.eval_metric(&eta));
        if !value.is_finite() {
            return Err(GeomError::InvalidInput(
                "Fourier evaluation exceeds floating-point range".into(),
            ));
        }
        Ok(value)
    }

    pub fn eval_inverse(&self, x: &[f64]) -> GeomResult<Complex> {
        Ok(self.eval(x)?.conj())
    }

    pub fn eval_combinatorial_divergence(&self, xi: &[f64], tol: f64) -> GeomResult<Complex> {
        let eta = self.coordinate_frequency(xi)?;
        check_tolerance(tol)?;
        Ok(self.face_posets().iter().fold(Complex::ZERO, |sum, f| {
            sum + f.eval_combinatorial_divergence(&eta, tol)
        }))
    }

    pub fn eval_brion_generic(&self, xi: &[f64], tol: f64) -> GeomResult<Option<Complex>> {
        let eta = self.coordinate_frequency(xi)?;
        check_tolerance(tol)?;
        Ok(self
            .vertex_cones
            .iter()
            .try_fold(Complex::ZERO, |sum, cone| {
                Some(sum + cone.eval_brion_generic(&eta, tol)?)
            })
            .map(|v| {
                if self.intrinsic_dim == self.dim() as isize {
                    v.scale(self.space.gram_det().to_f64().sqrt())
                } else {
                    v
                }
            }))
    }

    pub fn is_real_valued_at(&self, xi: &[f64], tol: f64) -> GeomResult<bool> {
        check_tolerance(tol)?;
        Ok(self.eval(xi)?.im.abs() <= tol)
    }
}

fn check_tolerance(tol: f64) -> GeomResult<()> {
    if !tol.is_finite() || tol < 0.0 {
        return Err(GeomError::InvalidInput("invalid Fourier tolerance".into()));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Lattice;
    use isl::Context;

    fn close(actual: Complex, expected: Complex, tol: f64) {
        assert!(
            (actual - expected).norm() < tol,
            "{actual} != {expected} (tol {tol})"
        );
    }

    fn hull(ctx: &Context, points: &[&[i64]]) -> NncPoly {
        NncPoly::from_vertices(
            ctx,
            AmbientSpace::euclidean(points[0].len()),
            &points
                .iter()
                .map(|p| RatVec::from_ints(p))
                .collect::<Vec<_>>(),
        )
        .unwrap()
    }

    fn sinc(x: f64) -> f64 {
        let t = std::f64::consts::PI * x;
        if t == 0.0 { 1.0 } else { t.sin() / t }
    }

    #[test]
    fn interval() {
        let ctx = Context::new();
        let p = NncPoly::box_closed(
            &ctx,
            AmbientSpace::euclidean(1),
            &[(Rat::new(-1, 2), Rat::new(1, 2))],
        )
        .unwrap();
        let f = PolyFourier::compile(&p).unwrap();
        for x in [0.0, 1e-15, 1e-10, 1e-6, 0.5, 1.0, 2.37] {
            close(f.eval(&[x]).unwrap(), sinc(x).into(), 1e-13);
        }
    }

    fn check_generic(f: &PolyFourier, xi: &[f64], expected: Complex) {
        close(f.eval(xi).unwrap(), expected, 1e-12);
        close(
            f.eval_brion_generic(xi, 1e-12).unwrap().unwrap(),
            expected,
            1e-12,
        );
        close(
            f.eval_combinatorial_divergence(xi, 1e-12).unwrap(),
            expected,
            1e-12,
        );
        close(f.eval_inverse(xi).unwrap(), expected.conj(), 1e-12);
    }

    // Integral of exp(-i*t*u) over 0 <= u <= 1.
    fn exponential_interval(t: f64) -> Complex {
        Complex::exp_i(-t / 2.0).scale(sinc(t / TAU))
    }

    #[test]
    fn square_and_triangle() {
        let ctx = Context::new();
        let square = hull(&ctx, &[&[0, 0], &[1, 0], &[1, 1], &[0, 1]]);
        let f = PolyFourier::compile(&square).unwrap();
        for xi in [[0.7, 1.3], [-0.2, 0.87], [1.2, 0.3]] {
            check_generic(
                &f,
                &xi,
                exponential_interval(TAU * xi[0]) * exponential_interval(TAU * xi[1]),
            );
        }
        for xi in [[0.0, 0.0], [0.0, 1.5], [1.5, 0.0], [3.0, 2.0]] {
            let expected = exponential_interval(TAU * xi[0]) * exponential_interval(TAU * xi[1]);
            close(f.eval(&xi).unwrap(), expected, 1e-12);
            close(
                f.eval_combinatorial_divergence(&xi, 1e-12).unwrap(),
                expected,
                1e-12,
            );
        }

        let triangle = hull(&ctx, &[&[0, 0], &[2, 0], &[0, 3]]);
        let f = PolyFourier::compile(&triangle).unwrap();
        for xi in [[0.7, 1.3], [-0.2, 0.87], [1.2, 0.3]] {
            let a = TAU * 2.0 * xi[0];
            let b = TAU * 3.0 * xi[1];
            let expected = (exponential_interval(a)
                - Complex::exp_i(-b) * exponential_interval(a - b))
            .scale(6.0)
                / Complex::new(0.0, b);
            check_generic(&f, &xi, expected);
        }
        let special = [
            ([0.0, 0.0], Complex::from_real(3.0)),
            (
                [0.0, 1.5],
                (Complex::ONE - exponential_interval(4.5 * TAU)).scale(6.0)
                    / Complex::new(0.0, 4.5 * TAU),
            ),
            (
                [1.5, 0.0],
                (Complex::ONE - exponential_interval(3.0 * TAU)).scale(6.0)
                    / Complex::new(0.0, 3.0 * TAU),
            ),
            ([3.0, 2.0], Complex::new(0.0, 6.0 / (6.0 * TAU))),
        ];
        for (xi, expected) in special {
            close(f.eval(&xi).unwrap(), expected, 1e-12);
            close(
                f.eval_combinatorial_divergence(&xi, 1e-12).unwrap(),
                expected,
                1e-12,
            );
            assert!(f.eval_brion_generic(&xi, 1e-12).unwrap().is_none());
        }
        let limit = f.eval(&[3.0, 2.0]).unwrap();
        for delta in [0.0, 1e-14, 1e-10, 1e-7, 1e-4, 1e-2] {
            let xi = [3.0, 2.0 + delta];
            let actual = f.eval(&xi).unwrap();
            assert!(actual.is_finite());
            close(actual, quadrature(&f.simplices()[0], &xi), 1e-11);
            assert!((actual - limit).norm() <= 3.0 * TAU * delta + 1e-12);
        }
    }

    #[test]
    fn lazy_hexagonal_faces() -> GeomResult<()> {
        let ctx = Context::new();
        let poly = NncPoly::box_closed(
            &ctx,
            AmbientSpace::hexagonal_a2(),
            &[(Rat::zero(), Rat::one()), (Rat::zero(), Rat::one())],
        )?;
        let f = PolyFourier::compile(&poly)?;
        let xi = [0.21, -0.13];
        let expected = f.eval(&xi)?;
        assert!(f.face_posets.get().is_none());
        close(
            f.eval_combinatorial_divergence(&xi, 1e-12)?,
            expected,
            1e-12,
        );
        let faces = &f.face_posets()[0].faces;
        let root = faces.last().unwrap();
        assert!((root.hausdorff_volume - 3.0_f64.sqrt() / 2.0).abs() < 1e-12);
        assert_eq!(root.facets.len(), 4);
        for (j, n) in &root.facets {
            let edge = &faces[*j];
            let gn = [n[0] + 0.5 * n[1], n[1] + 0.5 * n[0]];
            assert!((dot(&gn, n) - 1.0).abs() < 1e-12);
            assert!(dot(&gn, &edge.linear_basis[0]).abs() < 1e-12);
            assert!((edge.hausdorff_volume - 1.0).abs() < 1e-12);
        }
        Ok(())
    }

    #[test]
    fn voronoi_fourier_zeros() {
        let ctx = Context::new();
        let bcc = Lattice::bcc_3d();
        let f = PolyFourier::compile(&bcc.voronoi_cell(&ctx).unwrap()).unwrap();
        close(f.eval(&[0.0; 3]).unwrap(), 0.5.into(), 1e-13);
        assert_eq!(
            f.face_posets()[0]
                .faces
                .iter()
                .filter(|face| face.dim == 2)
                .count(),
            14
        );
        let dual = bcc.dual().unwrap();
        for i in -3..=3 {
            for j in -3..=3 {
                for k in -3..=3 {
                    let m = RatVec::from_ints(&[i, j, k]);
                    if !m.is_zero() && dual.contains_point(&m).unwrap() {
                        close(f.eval(&m.to_f64_vec()).unwrap(), Complex::ZERO, 1e-12);
                    }
                    assert!(
                        f.is_real_valued_at(
                            &[i as f64 * 0.31, j as f64 * 0.47, k as f64 * 0.73],
                            1e-13
                        )
                        .unwrap()
                    );
                }
            }
        }
        let hex = Lattice::hexagonal_a2();
        let f = PolyFourier::compile(&hex.voronoi_cell(&ctx).unwrap()).unwrap();
        close(
            f.eval(&[0.0; 2]).unwrap(),
            (3.0_f64.sqrt() / 2.0).into(),
            1e-13,
        );
        let dual = hex.dual().unwrap();
        for i in -3..=3 {
            for j in -3..=3 {
                if i != 0 || j != 0 {
                    let m = dual.to_ambient_coords(&RatVec::from_ints(&[i, j])).unwrap();
                    close(f.eval(&m.to_f64_vec()).unwrap(), Complex::ZERO, 1e-12);
                }
            }
        }
    }

    // Independent tensor Gauss-Legendre quadrature on a Duffy-mapped simplex.
    fn gauss_legendre() -> Vec<(f64, f64)> {
        let n = 32_usize;
        (0..n)
            .map(|k| {
                let mut x = (std::f64::consts::PI * (k as f64 + 0.75) / (n as f64 + 0.5)).cos();
                let derivative = loop {
                    let (mut prev, mut p) = (1.0, x);
                    for i in 2..=n {
                        let next = ((2 * i - 1) as f64 * x * p - (i - 1) as f64 * prev) / i as f64;
                        prev = p;
                        p = next;
                    }
                    let derivative = n as f64 * (prev - x * p) / (1.0 - x * x);
                    let correction = p / derivative;
                    x -= correction;
                    if correction.abs() < 2e-16 {
                        break derivative;
                    }
                };
                (
                    x.midpoint(1.0),
                    1.0 / ((1.0 - x * x) * derivative * derivative),
                )
            })
            .collect()
    }

    fn quadrature(simplex: &FourierSimplex, eta: &[f64]) -> Complex {
        let phases: Vec<_> = simplex
            .vertices
            .iter()
            .map(|v| -TAU * dot(v, eta))
            .collect();
        let rule = gauss_legendre();
        let d = eta.len();
        let mut sum = Complex::ZERO;
        for &(u, wu) in &rule {
            for &(v, wv) in &rule {
                let p = phases[0] * u + (1.0 - u) * v * phases[1];
                let rest = (1.0 - u) * (1.0 - v);
                if d == 2 {
                    sum = sum + Complex::exp_i(p + rest * phases[2]).scale(wu * wv * (1.0 - u));
                } else {
                    for &(w, ww) in &rule {
                        sum = sum
                            + Complex::exp_i(p + rest * (w * phases[2] + (1.0 - w) * phases[3]))
                                .scale(wu * wv * ww * (1.0 - u) * rest);
                    }
                }
            }
        }
        sum.scale(simplex.det_abs)
    }

    #[test]
    fn differential_quadrature() {
        let ctx = Context::new();
        let mut seed = 331_u64;
        let mut random = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 32) as f64 / f64::from(u32::MAX)
        };
        for _ in 0..5 {
            let a = 1 + (random() * 4.0) as i64;
            let b = 1 + (random() * 4.0) as i64;
            let c = 1 + (random() * 4.0) as i64;
            let polys = [
                hull(&ctx, &[&[0, 0], &[a, 0], &[1, b]]),
                hull(&ctx, &[&[0, 0], &[a, 0], &[a + 1, b], &[0, b]]),
                hull(&ctx, &[&[0, 0, 0], &[a, 0, 0], &[1, b, 0], &[1, 0, c]]),
                NncPoly::box_closed(
                    &ctx,
                    AmbientSpace::euclidean(3),
                    &[
                        (0.into(), 2.into()),
                        (0.into(), 1.into()),
                        (0.into(), 1.into()),
                    ],
                )
                .unwrap()
                .union(
                    &NncPoly::box_closed(
                        &ctx,
                        AmbientSpace::euclidean(3),
                        &[
                            (0.into(), 1.into()),
                            (0.into(), 2.into()),
                            (0.into(), 1.into()),
                        ],
                    )
                    .unwrap(),
                )
                .unwrap(),
            ];
            for (index, poly) in polys.into_iter().enumerate() {
                let f = PolyFourier::compile(&poly).unwrap();
                let xi: Vec<_> = (0..poly.dim()).map(|_| random() * 2.0 - 1.0).collect();
                let expected = f
                    .simplices()
                    .iter()
                    .fold(Complex::ZERO, |sum, s| sum + quadrature(s, &xi));
                close(f.eval(&xi).unwrap(), expected, 1e-10);
                if index == 3 {
                    let along_x = exponential_interval(TAU * xi[0]);
                    let along_y = exponential_interval(TAU * xi[1]);
                    let along_z = exponential_interval(TAU * xi[2]);
                    let analytic = (exponential_interval(2.0 * TAU * xi[0]).scale(2.0) * along_y
                        + along_x * exponential_interval(2.0 * TAU * xi[1]).scale(2.0)
                        - along_x * along_y)
                        * along_z;
                    close(f.eval(&xi).unwrap(), analytic, 1e-12);
                }
                close(
                    f.eval(&vec![0.0; poly.dim()]).unwrap(),
                    poly.coord_volume().unwrap().to_f64().into(),
                    1e-12,
                );
            }
        }
    }

    #[test]
    fn shannon_reconstruction() {
        let ctx = Context::new();
        let hex = Lattice::hexagonal_a2();
        let f = PolyFourier::compile(&hex.voronoi_cell(&ctx).unwrap()).unwrap();
        let dual = hex.dual().unwrap();
        let x = [0.37, -0.19];
        let shift = [0.21, 0.13];
        let expected = f.eval(&[x[0] - shift[0], x[1] - shift[1]]).unwrap();
        let mut sum = Complex::ZERO;
        let mut inner_sum = Complex::ZERO;
        for i in -128..=128 {
            for j in -128..=128 {
                let n = dual
                    .to_ambient_coords(&RatVec::from_ints(&[i, j]))
                    .unwrap()
                    .to_f64_vec();
                let term = f.eval(&[n[0] - shift[0], n[1] - shift[1]]).unwrap()
                    * f.eval(&[x[0] - n[0], x[1] - n[1]]).unwrap();
                sum = sum + term;
                if i.abs() <= 24 && j.abs() <= 24 {
                    inner_sum = inner_sum + term;
                }
            }
        }
        let det = dual.det_f64().unwrap();
        close(sum.scale(det), expected, 1e-3);
        assert!((sum.scale(det) - expected).norm() < (inner_sum.scale(det) - expected).norm());
    }

    #[test]
    fn empty_and_lower_dimensional() {
        let ctx = Context::new();
        let space = AmbientSpace::euclidean(2);
        for p in [
            NncPoly::empty(&ctx, space.clone()),
            hull(&ctx, &[&[0, 0], &[1, 1]]),
        ] {
            let f = PolyFourier::compile(&p).unwrap();
            close(f.eval(&[1.0, 2.0]).unwrap(), Complex::ZERO, 1e-15);
            assert!(f.simplices().is_empty());
            assert!(f.eval(&[1.0]).is_err());
        }
        assert!(matches!(
            PolyFourier::compile(&NncPoly::universe(&ctx, space)),
            Err(GeomError::UnboundedPolytope)
        ));
        let parametric =
            NncPoly::from_param_halfspaces(&ctx, AmbientSpace::euclidean(1), vec!["n".into()], &[])
                .unwrap();
        assert!(matches!(
            PolyFourier::compile(&parametric),
            Err(GeomError::ParametricNotSupported(_))
        ));
        let f = PolyFourier::compile(&NncPoly::universe(&ctx, AmbientSpace::euclidean(0))).unwrap();
        close(f.eval(&[]).unwrap(), Complex::ONE, 1e-15);
    }
}
