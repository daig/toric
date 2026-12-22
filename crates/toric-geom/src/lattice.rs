//! Euclidean & rational lattices (`Lattice`), dual lattices, finite coset quotients
//! (`CosetGroup`), and exact rational Voronoi half-spaces.

use isl::{LocalSpaceDim, SetDim};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, ToPrimitive};

use crate::{AmbientSpace, GeomError, GeomResult, HalfSpace, Rat, RatMat, RatVec};

/// A finite quotient of two full-rank lattices in the same ambient space.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CosetGroup {
    superlattice: Lattice,
    sublattice: Lattice,
    order: BigInt,
    hnf: RatMat,
}

fn coordinate(n: &BigInt) -> GeomResult<i64> {
    n.to_i64()
        .ok_or_else(|| GeomError::InvalidInput("coordinate outside i64 range".into()))
}

fn integer_coords(v: &RatVec) -> GeomResult<Vec<i64>> {
    v.as_slice().iter().map(|x| coordinate(x.num())).collect()
}

impl CosetGroup {
    #[allow(clippy::needless_pass_by_value)] // Owned public constructor.
    pub fn new(superlattice: Lattice, sublattice: Lattice) -> GeomResult<Self> {
        sublattice.cosets_in(&superlattice)
    }

    pub fn hnf(&self) -> &RatMat {
        &self.hnf
    }

    pub fn radices(&self) -> GeomResult<Vec<i64>> {
        (0..self.hnf.rows())
            .map(|i| coordinate(self.hnf.get(i, i).num()))
            .collect()
    }

    pub fn dual(&self) -> GeomResult<Self> {
        self.superlattice
            .dual()?
            .cosets_in(&self.sublattice.dual()?)
    }

    pub fn inclusion_matrix(&self) -> GeomResult<RatMat> {
        self.superlattice.basis_inv.mul_mat(&self.sublattice.basis)
    }

    /// Convert the quotient in k = H q + c to coarse basis coordinates.
    pub fn quotient_to_sublattice_matrix(&self) -> GeomResult<RatMat> {
        self.sublattice
            .basis_inv
            .mul_mat(&self.superlattice.basis)?
            .mul_mat(&self.hnf)
    }

    pub fn rep_dom(&self, ctx: &isl::Context) -> GeomResult<crate::Dom> {
        let space = ctx.set_space(0, self.hnf.rows());
        let local = isl::LocalSpace::from(space.clone().into_space());
        let mut set = isl::Set::universe(space);
        for i in 0..self.hnf.rows() {
            let x = isl::Aff::var_on_domain(local.clone(), SetDim::Set, i);
            let upper = x
                .clone()
                .neg()
                .add_constant((self.hnf.get(i, i) - &Rat::one()).to_isl_val(ctx)?);
            for bound in [x, upper] {
                set = set.intersect(isl::Set::from_basic_set(bound.nonneg_basic_set()?))?;
            }
        }
        crate::Dom::from_lattice_coords(self.superlattice.clone(), vec![], set)
    }

    pub fn zero_coords(&self) -> Vec<i64> {
        vec![0; self.superlattice.dim()]
    }

    fn check_dim(&self, actual: usize) -> GeomResult<()> {
        let expected = self.superlattice.dim();
        if actual != expected {
            return Err(GeomError::DimensionMismatch { expected, actual });
        }
        Ok(())
    }

    fn remainder(&self, k: RatVec) -> GeomResult<Vec<i64>> {
        integer_coords(&self.divide(k)?.0)
    }

    pub fn reduce_coords(&self, k: &[i64]) -> GeomResult<Vec<i64>> {
        self.remainder(RatVec::from_ints(k))
    }

    /// The first coordinate varies fastest.
    pub fn rank_of_coords(&self, c: &[i64]) -> GeomResult<usize> {
        self.check_dim(c.len())?;
        let mut rank = BigInt::from(0);
        for (&digit, base) in c.iter().zip(self.radices()?).rev() {
            if !(0..base).contains(&digit) {
                return Err(GeomError::InvalidInput(
                    "noncanonical coset coordinates".into(),
                ));
            }
            rank = rank * base + digit;
        }
        rank.to_usize()
            .ok_or_else(|| GeomError::InvalidInput("rank exceeds usize".into()))
    }

    pub fn coords_of_rank(&self, rank: usize) -> GeomResult<Vec<i64>> {
        let mut index = BigInt::from(rank);
        if index >= self.order {
            return Err(GeomError::InvalidInput("rank out of bounds".into()));
        }
        self.radices()?
            .into_iter()
            .map(|base| {
                let (q, r) = index.div_rem(&BigInt::from(base));
                index = q;
                coordinate(&r)
            })
            .collect()
    }

    /// Return rank, canonical remainder and coordinates in the coarse basis.
    pub fn decompose_coords(&self, k: &[i64]) -> GeomResult<(usize, Vec<i64>, Vec<i64>)> {
        let (r, q) = self.divide(RatVec::from_ints(k))?;
        let c = integer_coords(&r)?;
        let coarse = self.quotient_to_sublattice_matrix()?.mul_vec(&q)?;
        Ok((self.rank_of_coords(&c)?, c, integer_coords(&coarse)?))
    }

    pub fn add_coords(&self, a: &[i64], b: &[i64]) -> GeomResult<Vec<i64>> {
        self.remainder(RatVec::from_ints(a).add(&RatVec::from_ints(b))?)
    }

    pub fn sub_coords(&self, a: &[i64], b: &[i64]) -> GeomResult<Vec<i64>> {
        self.remainder(RatVec::from_ints(a).sub(&RatVec::from_ints(b))?)
    }

    pub fn neg_coords(&self, a: &[i64]) -> GeomResult<Vec<i64>> {
        self.remainder(RatVec::from_ints(a).scale(&Rat::from(-1)))
    }

    pub fn project_from_lattice(&self, src: &Lattice, k_src: &[i64]) -> GeomResult<Vec<i64>> {
        if !src.is_sublattice_of(&self.superlattice)? {
            return Err(GeomError::IncommensurateLattices);
        }
        self.check_dim(k_src.len())?;
        let inclusion = self.superlattice.basis_inv.mul_mat(&src.basis)?;
        self.remainder(inclusion.mul_vec(&RatVec::from_ints(k_src))?)
    }

    /// Evaluate the negative-phase character, conjugating it when inverse is set.
    pub fn character(
        &self,
        c: &[i64],
        dual_group: &Self,
        dual_c: &[i64],
        inverse: bool,
    ) -> GeomResult<crate::Complex> {
        use crate::Complex;
        if dual_group != &self.dual()? {
            return Err(GeomError::InvalidInput(
                "mismatched primal and dual coset groups".into(),
            ));
        }
        let g = self
            .superlattice
            .to_ambient_coords(&RatVec::from_ints(&self.reduce_coords(c)?))?;
        let gamma = dual_group
            .superlattice
            .to_ambient_coords(&RatVec::from_ints(&dual_group.reduce_coords(dual_c)?))?;
        let theta = g.dot(&self.superlattice.space.gram().mul_vec(&gamma)?)?;
        let frac = &theta - &Rat::from_int(theta.floor());
        let sign = if inverse { 1.0 } else { -1.0 };
        Ok(if frac.is_zero() {
            Complex::ONE
        } else if frac == Rat::new(1, 2) {
            Complex::from_real(-1.0)
        } else if frac == Rat::new(1, 4) {
            Complex::new(0.0, sign)
        } else if frac == Rat::new(3, 4) {
            Complex::new(0.0, -sign)
        } else {
            Complex::exp_i(sign * std::f64::consts::TAU * frac.to_f64())
        })
    }

    pub fn superlattice(&self) -> &Lattice {
        &self.superlattice
    }

    pub fn sublattice(&self) -> &Lattice {
        &self.sublattice
    }

    pub fn order(&self) -> &BigInt {
        &self.order
    }

    pub fn len_usize(&self) -> Option<usize> {
        self.order.to_usize()
    }

    pub fn representatives(&self) -> GeomResult<Vec<RatVec>> {
        let count = self
            .len_usize()
            .ok_or_else(|| GeomError::InvalidInput("coset order exceeds usize".into()))?;
        let mut result = Vec::new();
        result.try_reserve_exact(count).map_err(|err| {
            GeomError::InvalidInput(format!("cannot allocate coset representatives: {err}"))
        })?;
        for mut index in 0..count {
            let mut coords = Vec::with_capacity(self.superlattice.dim());
            for i in 0..self.superlattice.dim() {
                let radix = self
                    .hnf
                    .get(i, i)
                    .num()
                    .to_usize()
                    .expect("diagonal divides order");
                coords.push(Rat::from_int(index % radix));
                index /= radix;
            }
            result.push(self.superlattice.to_ambient_coords(&RatVec::new(coords))?);
        }
        Ok(result)
    }

    pub fn canonical_rep(&self, point: &RatVec) -> GeomResult<RatVec> {
        let coords = self.superlattice.to_lattice_coords(point)?;
        if !coords.is_integer() {
            return Err(GeomError::InvalidInput(
                "point is outside superlattice".into(),
            ));
        }
        self.superlattice.to_ambient_coords(&self.divide(coords)?.0)
    }

    fn divide(&self, mut coords: RatVec) -> GeomResult<(RatVec, RatVec)> {
        self.check_dim(coords.len())?;
        let mut quotient = Vec::with_capacity(coords.len());
        // Column HNF is lower triangular, so earlier coordinates stay reduced.
        for i in 0..coords.len() {
            let q = Rat::from_int((&coords[i] / self.hnf.get(i, i)).floor());
            coords = coords.sub(&self.hnf.col(i).scale(&q))?;
            quotient.push(q);
        }
        Ok((coords, RatVec::new(quotient)))
    }
}

/// A full-rank rational lattice with a canonical column HNF basis.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Lattice {
    space: AmbientSpace,
    basis: RatMat,
    basis_inv: RatMat,
}

impl Lattice {
    pub fn has_off_diagonal_basis(&self) -> bool {
        (0..self.dim()).any(|i| (0..self.dim()).any(|j| i != j && !self.basis.get(i, j).is_zero()))
    }

    /// Intersect with the ambient integer lattice independently of the metric.
    pub fn maximal_integer_sublattice(&self) -> GeomResult<Self> {
        let d = self.dim();
        if d == 0 {
            return Ok(self.clone());
        }
        // The coordinate dual of the intersection is the sum of the coordinate duals.
        let mut generators = RatMat::zeros(d, 2 * d);
        for i in 0..d {
            for j in 0..d {
                generators.set(i, j, self.basis_inv.get(j, i).clone());
            }
            generators.set(i, d + i, Rat::one());
        }
        let (matrix, denom) = generators.to_isl_int_mat(&isl::Context::new())?;
        let (hermite, _, _) = matrix.left_hermite(false);
        let w = RatMat::from_isl_int_mat(&hermite.drop_cols(d..), &denom)?;
        Self::from_cols(self.space.clone(), w.inv()?.transpose())
    }

    /// The closed Voronoi cell of this lattice.
    pub fn voronoi_cell(&self, ctx: &isl::Context) -> GeomResult<crate::NncPoly> {
        crate::NncPoly::from_halfspaces(ctx, self.space().clone(), &self.voronoi_halfspaces()?)
    }

    pub fn standard(space: AmbientSpace) -> Self {
        let basis = RatMat::identity(space.dim());
        Self {
            space,
            basis_inv: basis.clone(),
            basis,
        }
    }

    #[allow(clippy::needless_pass_by_value)] // Public constructor takes ownership of the basis.
    pub fn from_cols(space: AmbientSpace, cols: RatMat) -> GeomResult<Self> {
        if cols.rows() != cols.cols() {
            return Err(GeomError::SingularLattice);
        }
        if cols.rows() != space.dim() {
            return Err(GeomError::DimensionMismatch {
                expected: space.dim(),
                actual: cols.rows(),
            });
        }
        let (basis, _) = cols.column_hnf()?;
        let basis_inv = basis.inv()?;
        Ok(Self {
            space,
            basis,
            basis_inv,
        })
    }

    pub fn from_int_cols(space: AmbientSpace, cols: &[&[i64]]) -> GeomResult<Self> {
        Self::from_cols(space, RatMat::from_int_cols(cols)?)
    }

    pub fn from_congruence_set(space: AmbientSpace, set: &isl::BasicSet) -> GeomResult<Self> {
        Self::standard(space).sublattice_from_congruence_set(set)
    }

    /// Restrict this lattice to ambient integer points satisfying the given constraints.
    pub fn sublattice_from_congruence_set(&self, set: &isl::BasicSet) -> GeomResult<Self> {
        let invalid = |message: &str| GeomError::NonLinearLatticeSet(message.into());
        let dim = self.dim();
        if set.space().n_param() != 0 || set.is_rational() {
            return Err(invalid("expected a non-parametric integer set"));
        }
        if set.set_space().n_set() != dim {
            return Err(GeomError::DimensionMismatch {
                expected: dim,
                actual: set.set_space().n_set(),
            });
        }
        let (matrix, denominator) = self.basis.clear_denominators();
        let denominator = Rat::from(denominator).to_isl_val(set.ctx())?;
        let mut joint = set.clone().insert_set_dims(0, dim);
        for (i, row) in matrix.into_iter().enumerate() {
            let mut eq = isl::Constraint::equality_zero(joint.local_space().clone())
                .set_coefficient(LocalSpaceDim::Set, dim + i, denominator.clone());
            for (j, entry) in row.into_iter().enumerate() {
                eq = eq.set_coefficient(
                    LocalSpaceDim::Set,
                    j,
                    Rat::from(-entry).to_isl_val(set.ctx())?,
                );
            }
            joint = joint.add_constraint(eq);
        }
        let set = joint.project_out(SetDim::Set, dim, dim)?;
        let mut origin = set.clone();
        for i in 0..dim {
            origin = origin.fix_si(SetDim::Set, i, 0)?;
        }
        if origin.is_empty()? {
            return Err(invalid("origin is absent"));
        }
        let simplified = set.clone().detect_equalities()?;
        let locals = simplified.local_space().dim(LocalSpaceDim::Div);
        let equations: Vec<_> = simplified
            .constraints()
            .into_iter()
            .filter(isl::Constraint::is_equality)
            .collect();
        let mut matrix = isl::IntMat::zero(set.ctx(), equations.len(), dim + locals);
        for (row, eq) in equations.iter().enumerate() {
            for i in 0..dim {
                matrix = matrix.set_element(row, i, eq.coefficient(LocalSpaceDim::Set, i));
            }
            for i in 0..locals {
                matrix = matrix.set_element(row, dim + i, eq.coefficient(LocalSpaceDim::Div, i));
            }
        }
        // The origin has an integer witness for the affine equations. Subtracting
        // that witness makes their projected solution set a homogeneous lattice.
        let projected = matrix.right_kernel().drop_rows(dim..);
        if projected.rank() != dim {
            return Err(invalid("integer kernel does not have full projected rank"));
        }
        let (hnf, _, _) = projected.left_hermite(false);
        let square = hnf.drop_cols(dim..);
        let k_basis = RatMat::from_isl_int_mat(&square, &BigInt::one())?;
        // The equalities imply membership in the projected kernel. Conversely,
        // every integer coordinate vector must map into the original set.
        // This also checks inequalities and implicit floor-division definitions.
        let transform = isl::IntMat::identity(set.ctx(), 1).block_diagonal(square);
        let preimage = set.preimage_mat(transform)?;
        if !preimage.is_universe()? {
            return Err(invalid(
                "inequalities or local divisions restrict the lattice",
            ));
        }
        Self::from_cols(self.space.clone(), self.basis.mul_mat(&k_basis)?)
    }

    pub fn checkerboard_d(dim: usize) -> GeomResult<Self> {
        if dim < 2 {
            return Err(GeomError::InvalidInput(
                "checkerboard dimension must be at least two".into(),
            ));
        }
        let mut basis = RatMat::identity(dim);
        for i in 0..dim - 1 {
            basis.set(dim - 1, i, Rat::from_int(-1));
        }
        basis.set(dim - 1, dim - 1, Rat::from_int(2));
        Self::from_cols(AmbientSpace::euclidean(dim), basis)
    }

    pub fn fcc_3d() -> Self {
        Self::checkerboard_d(3).expect("D3 is full rank")
    }

    pub fn bcc_3d() -> Self {
        Self::fcc_3d().dual().expect("D3 has a dual")
    }

    pub fn hexagonal_a2() -> Self {
        Self::standard(AmbientSpace::hexagonal_a2())
    }

    pub fn e8() -> Self {
        let mut basis = Self::checkerboard_d(8).expect("D8 is full rank").basis;
        // The half-ones vector has coefficient 1/2 in the first
        // checkerboard basis direction. Replacing it halves the index.
        for i in 0..8 {
            basis.set(i, 0, Rat::new(1, 2));
        }
        Self::from_cols(AmbientSpace::euclidean(8), basis).expect("E8 is full rank")
    }

    pub fn dim(&self) -> usize {
        self.space.dim()
    }

    pub fn space(&self) -> &AmbientSpace {
        &self.space
    }

    pub fn basis(&self) -> &RatMat {
        &self.basis
    }

    pub fn basis_inv(&self) -> &RatMat {
        &self.basis_inv
    }

    pub fn gram(&self) -> GeomResult<RatMat> {
        self.basis
            .transpose()
            .mul_mat(self.space.gram())?
            .mul_mat(&self.basis)
    }

    pub fn det_squared(&self) -> GeomResult<Rat> {
        let det = self.coord_det()?;
        Ok(&(&det * &det) * self.space.gram_det())
    }

    pub fn det_f64(&self) -> GeomResult<f64> {
        Ok(self.det_squared()?.to_f64().sqrt())
    }

    /// Exact minimum squared length and all shortest nonzero vectors in ambient coordinates.
    pub fn shortest_vectors(&self) -> GeomResult<(Rat, Vec<RatVec>)> {
        let d = self.dim();
        if d == 0 {
            return Err(GeomError::InvalidInput(
                "lattice invariants require positive dimension".into(),
            ));
        }
        let basis = reduced_basis(&self.basis, self.space.gram())?;
        let gram = basis
            .transpose()
            .mul_mat(self.space.gram())?
            .mul_mat(&basis)?;
        let (lower, diagonal) = ldl(&gram);
        let best = (0..d)
            .map(|i| gram.get(i, i))
            .min()
            .expect("positive dimension")
            .clone();
        let mut search = VectorSearch {
            lower: &lower,
            diagonal: &diagonal,
            parity: None,
            coords: vec![Rat::zero(); d],
            best,
            minimizers: Vec::new(),
        };
        search.enumerate(d, &Rat::zero());
        let mut vectors = Vec::with_capacity(2 * search.minimizers.len());
        for k in search.minimizers {
            let v = basis.mul_vec(&k)?;
            vectors.push(v.clone());
            vectors.push(v.neg());
        }
        Ok((search.best, vectors))
    }

    pub fn shortest_norm_sq(&self) -> GeomResult<Rat> {
        Ok(self.shortest_vectors()?.0)
    }

    /// First successive minimum in the ambient metric.
    pub fn lambda1(&self) -> GeomResult<f64> {
        Ok(self.shortest_norm_sq()?.to_f64().sqrt())
    }

    pub fn packing_radius(&self) -> GeomResult<f64> {
        Ok(0.5 * self.lambda1()?)
    }

    pub fn kissing_number(&self) -> GeomResult<usize> {
        Ok(self.shortest_vectors()?.1.len())
    }

    /// Volume of one packing ball divided by the lattice covolume.
    pub fn packing_density(&self) -> GeomResult<f64> {
        let rho = self.packing_radius()?;
        let d = i32::try_from(self.dim()).map_err(|_| {
            GeomError::InvalidInput("dimension exceeds the supported exponent range".into())
        })?;
        let m = d / 2;
        let pi_power = std::f64::consts::PI.powi(m);
        let unit_volume = if d % 2 == 0 {
            let factorial = (1..=m).map(f64::from).product::<f64>();
            pi_power / factorial
        } else {
            let double_factorial = (1..=d).step_by(2).map(f64::from).product::<f64>();
            2.0_f64.powi(m + 1) * pi_power / double_factorial
        };
        Ok(unit_volume * rho.powi(d) / self.det_f64()?)
    }

    pub fn coord_det(&self) -> GeomResult<Rat> {
        Ok(self.basis.det()?.abs())
    }

    pub fn dual(&self) -> GeomResult<Self> {
        Self::from_cols(
            self.space.clone(),
            self.space.gram_inv().mul_mat(&self.basis_inv.transpose())?,
        )
    }

    pub fn scale(&self, factor: &Rat) -> GeomResult<Self> {
        Self::from_cols(self.space.clone(), self.basis.scale(factor))
    }

    pub fn is_integral(&self) -> GeomResult<bool> {
        Ok(self.gram()?.is_integer())
    }

    pub fn is_self_dual(&self) -> GeomResult<bool> {
        Ok(self.dual()? == *self)
    }

    pub fn contains_point(&self, x: &RatVec) -> GeomResult<bool> {
        Ok(self.to_lattice_coords(x)?.is_integer())
    }

    pub fn to_lattice_coords(&self, x: &RatVec) -> GeomResult<RatVec> {
        self.basis_inv.mul_vec(x)
    }

    pub fn to_ambient_coords(&self, k: &RatVec) -> GeomResult<RatVec> {
        self.basis.mul_vec(k)
    }

    pub fn is_sublattice_of(&self, superlattice: &Self) -> GeomResult<bool> {
        Ok(self.space == superlattice.space
            && superlattice.basis_inv.mul_mat(&self.basis)?.is_integer())
    }

    pub fn index_in(&self, superlattice: &Self) -> GeomResult<BigInt> {
        if !self.is_sublattice_of(superlattice)? {
            return Err(GeomError::IncommensurateLattices);
        }
        Ok(superlattice
            .basis_inv
            .mul_mat(&self.basis)?
            .det()?
            .abs()
            .num()
            .clone())
    }

    pub fn cosets_in(&self, superlattice: &Self) -> GeomResult<CosetGroup> {
        let order = self.index_in(superlattice)?;
        let (hnf, _) = superlattice.basis_inv.mul_mat(&self.basis)?.column_hnf()?;
        Ok(CosetGroup {
            superlattice: superlattice.clone(),
            sublattice: self.clone(),
            order,
            hnf,
        })
    }

    /// Exact Voronoi facets from the unique shortest antipodal pairs in
    /// nonzero parity classes. Each class has its own finite search radius,
    /// given by the norm of a known representative.
    pub fn voronoi_halfspaces(&self) -> GeomResult<Vec<HalfSpace>> {
        let basis = reduced_basis(&self.basis, self.space.gram())?;
        let gram = basis
            .transpose()
            .mul_mat(self.space.gram())?
            .mul_mat(&basis)?;
        let (lower, diagonal) = ldl(&gram);
        let mut result = Vec::new();
        let mut parity = vec![false; self.dim()];
        while advance_parity(&mut parity) {
            let point = RatVec::new(
                parity
                    .iter()
                    .map(|&bit| Rat::from_int(i32::from(bit)))
                    .collect(),
            );
            let mut search = VectorSearch {
                lower: &lower,
                diagonal: &diagonal,
                parity: Some(&parity),
                coords: point.as_slice().to_vec(),
                best: point.dot(&gram.mul_vec(&point)?)?,
                minimizers: Vec::new(),
            };
            search.enumerate(self.dim(), &Rat::zero());
            if search.minimizers.len() == 2 {
                for k in search.minimizers {
                    let v = basis.mul_vec(&k)?;
                    let normal = self.space.gram().mul_vec(&v)?;
                    result.push(HalfSpace::le(normal, &search.best * &Rat::new(1, 2)));
                }
            }
        }
        Ok(result)
    }
}

fn advance_parity(bits: &mut [bool]) -> bool {
    for bit in bits {
        *bit = !*bit;
        if *bit {
            return true;
        }
    }
    false
}

// Q = L D L^T, where L is unit lower triangular. D and L also give
// the squared Gram-Schmidt lengths and coefficients for exact LLL.
fn ldl(gram: &RatMat) -> (RatMat, Vec<Rat>) {
    let n = gram.rows();
    let mut lower = RatMat::identity(n);
    let mut diagonal: Vec<Rat> = Vec::with_capacity(n);
    for i in 0..n {
        for j in 0..=i {
            let mut value = gram.get(i, j).clone();
            for (k, d) in diagonal.iter().take(j).enumerate() {
                value = value - (lower.get(i, k) * lower.get(j, k)) * d.clone();
            }
            if i == j {
                diagonal.push(value);
            } else {
                lower.set(i, j, &value / &diagonal[j]);
            }
        }
    }
    (lower, diagonal)
}

fn reduced_basis(basis: &RatMat, metric: &RatMat) -> GeomResult<RatMat> {
    let mut basis = basis.clone();
    let mut k = 1;
    while k < basis.cols() {
        for j in (0..k).rev() {
            let (lower, _) = ldl(&basis.transpose().mul_mat(metric)?.mul_mat(&basis)?);
            let q = Rat::from_int((lower.get(k, j) + &Rat::new(1, 2)).floor());
            if !q.is_zero() {
                let column = basis.col(k).sub(&basis.col(j).scale(&q))?;
                for (i, value) in column.into_vec().into_iter().enumerate() {
                    basis.set(i, k, value);
                }
            }
        }
        let (lower, diagonal) = ldl(&basis.transpose().mul_mat(metric)?.mul_mat(&basis)?);
        let mu = lower.get(k, k - 1);
        if diagonal[k] >= (Rat::new(3, 4) - mu * mu) * diagonal[k - 1].clone() {
            k += 1;
        } else {
            for i in 0..basis.rows() {
                let previous = basis.get(i, k - 1).clone();
                basis.set(i, k - 1, basis.get(i, k).clone());
                basis.set(i, k, previous);
            }
            k = (k - 1).max(1);
        }
    }
    Ok(basis)
}

struct VectorSearch<'a> {
    lower: &'a RatMat,
    diagonal: &'a [Rat],
    // None selects one representative per nonzero antipodal pair.
    parity: Option<&'a [bool]>,
    coords: Vec<Rat>,
    best: Rat,
    minimizers: Vec<RatVec>,
}

impl VectorSearch<'_> {
    // Fincke-Pohst enumeration, from the last coordinate
    // backwards. All partial squared norms and pruning comparisons are exact.
    fn enumerate(&mut self, remaining: usize, norm: &Rat) {
        if remaining == 0 {
            if norm < &self.best {
                self.best = norm.clone();
                self.minimizers.clear();
            }
            // Three witnesses suffice to rule out a unique antipodal pair.
            if self.parity.is_none() || self.minimizers.len() < 3 {
                self.minimizers.push(RatVec::new(self.coords.clone()));
            }
            return;
        }
        let i = remaining - 1;
        // Positive pivots imply a zero partial norm exactly when the suffix
        // is zero. Require the last nonzero coordinate to be positive.
        if self.parity.is_none() && norm.is_zero() {
            self.walk(i, norm, &Rat::zero(), BigInt::from(i == 0), 1);
            return;
        }
        let shift = ((i + 1)..self.coords.len()).fold(Rat::zero(), |sum, j| {
            sum + self.lower.get(j, i) * &self.coords[j]
        });
        // Start at the closest admissible integer on either side of -shift.
        // Moving outwards increases this term monotonically, so the current
        // best norm gives an exact stopping bound even after a better witness.
        let mut left = (-&shift).floor();
        let stride = if let Some(parity) = self.parity {
            if left.is_odd() != parity[i] {
                left -= 1;
            }
            2
        } else {
            1
        };
        let right = &left + stride;
        let mut directions = [(left, -stride), (right, stride)];
        if (&Rat::from_int(directions[1].0.clone()) + &shift).abs()
            < (&Rat::from_int(directions[0].0.clone()) + &shift).abs()
        {
            directions.swap(0, 1);
        }
        for (k, step) in directions {
            self.walk(i, norm, &shift, k, step);
        }
    }

    fn walk(&mut self, i: usize, norm: &Rat, shift: &Rat, mut k: BigInt, step: i32) {
        loop {
            let coordinate = Rat::from_int(k.clone());
            let offset = &coordinate + shift;
            let next_norm = norm + &(&(&offset * &offset) * &self.diagonal[i]);
            if next_norm > self.best {
                break;
            }
            self.coords[i] = coordinate;
            self.enumerate(i, &next_norm);
            k += step;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn l2() -> Lattice {
        Lattice::from_int_cols(AmbientSpace::euclidean(2), &[&[1, 1], &[1, 4]]).unwrap()
    }

    fn check_dual(lattice: &Lattice) {
        let dual = lattice.dual().unwrap();
        assert_eq!(dual.dual().unwrap(), *lattice);
        assert_eq!(
            lattice.det_squared().unwrap() * dual.det_squared().unwrap(),
            Rat::one()
        );
    }

    fn check_cosets(group: &CosetGroup) {
        let reps = group.representatives().unwrap();
        assert_eq!(BigInt::from(reps.len()), *group.order());
        for (i, rep) in reps.iter().enumerate() {
            assert!(group.superlattice().contains_point(rep).unwrap());
            assert_eq!(group.canonical_rep(rep).unwrap(), *rep);
            for other in &reps[..i] {
                assert!(
                    !group
                        .sublattice()
                        .contains_point(&rep.sub(other).unwrap())
                        .unwrap()
                );
            }
            for j in 0..group.sublattice().dim() {
                let shifted = rep.sub(&group.sublattice().basis().col(j)).unwrap();
                assert_eq!(group.canonical_rep(&shifted).unwrap(), *rep);
            }
        }
    }

    #[test]
    fn robins_l2() {
        let lattice = l2();
        let dual = lattice.dual().unwrap();
        assert_eq!(lattice.det_squared().unwrap(), Rat::from_int(9));
        assert_eq!(dual.det_squared().unwrap(), Rat::new(1, 9));
        assert!(lattice.is_sublattice_of(&dual).unwrap());
        assert_eq!(lattice.index_in(&dual).unwrap(), BigInt::from(9));
        let standard = Lattice::standard(AmbientSpace::euclidean(2));
        for (superlattice, order) in [(&standard, 3), (&dual, 9)] {
            let group = lattice.cosets_in(superlattice).unwrap();
            assert_eq!(group.order(), &BigInt::from(order));
            check_cosets(&group);
            assert!(
                group
                    .canonical_rep(&RatVec::new(vec![Rat::new(1, 7), Rat::zero()]))
                    .is_err()
            );
        }
    }

    #[test]
    fn classic_lattices() {
        let fcc = Lattice::fcc_3d();
        let bcc = Lattice::bcc_3d();
        let e8 = Lattice::e8();
        assert_eq!(fcc.det_squared().unwrap(), Rat::from_int(4));
        assert_eq!(bcc.det_squared().unwrap(), Rat::new(1, 4));
        assert_eq!(fcc.dual().unwrap(), bcc);
        assert!(e8.is_integral().unwrap());
        let d8 = Lattice::checkerboard_d(8).unwrap();
        assert_eq!(d8.index_in(&e8).unwrap(), BigInt::from(2));
        assert!(
            e8.contains_point(&RatVec::new(vec![Rat::new(1, 2); 8]))
                .unwrap()
        );
        assert_eq!(e8.det_squared().unwrap(), Rat::one());
        assert!(e8.is_self_dual().unwrap());
        assert_eq!(
            Lattice::hexagonal_a2().det_squared().unwrap(),
            Rat::new(3, 4)
        );
        for lattice in [fcc, bcc, e8, l2(), Lattice::hexagonal_a2()] {
            check_dual(&lattice);
        }
        for dim in 0..=6 {
            check_dual(&Lattice::standard(AmbientSpace::euclidean(dim)));
        }
    }

    #[test]
    fn ambient_congruences_on_rational_basis() -> GeomResult<()> {
        let ctx = isl::Context::new();
        let base = Lattice::from_cols(
            AmbientSpace::hexagonal_a2(),
            RatMat::from_rows(vec![
                vec![Rat::new(1, 2), Rat::new(1, 3)],
                vec![Rat::zero(), Rat::from(2)],
            ])?,
        )?;
        let set = ctx
            .read_basic_set("{ [x,y] : exists a : x+y=5*a }")
            .unwrap();
        let sub = base.sublattice_from_congruence_set(&set)?;
        assert_eq!(sub.space(), base.space());
        for i in -10..=10 {
            for j in -10..=10 {
                let x = RatVec::new(vec![Rat::new(i, 2), Rat::from(j)]);
                assert_eq!(
                    sub.contains_point(&x)?,
                    i % 2 == 0 && (i / 2 + j) % 5 == 0 && base.contains_point(&x)?
                );
            }
        }
        Ok(())
    }

    #[test]
    fn congruences() {
        let ctx = isl::Context::new();
        let space = AmbientSpace::euclidean(3);
        let set = ctx
            .read_basic_set("{ [x,y,z] : exists k : x+y+z=2*k }")
            .unwrap();
        assert_eq!(
            Lattice::from_congruence_set(space, &set).unwrap(),
            Lattice::fcc_3d()
        );
        let space = AmbientSpace::euclidean(2);
        let set = ctx
            .read_basic_set("{ [x,y] : exists a,b : x=3*a and y=2*b }")
            .unwrap();
        assert_eq!(
            Lattice::from_congruence_set(space.clone(), &set).unwrap(),
            Lattice::from_int_cols(space.clone(), &[&[3, 0], &[0, 2]]).unwrap()
        );
        for input in [
            "{ [x,y] : x >= 0 }",
            "{ [x,y] : x = y }",
            "{ [x,y] : exists k : x = 2*k+1 }",
            "{ [x,y] : exists k : x=2*k and y>=0 }",
            "[n] -> { [x,y] : x=n }",
        ] {
            let set = ctx.read_basic_set(input).unwrap();
            assert!(
                Lattice::from_congruence_set(space.clone(), &set).is_err(),
                "{input}"
            );
        }
        let universe = ctx.read_basic_set("{ [x,y] }").unwrap();
        assert_eq!(
            Lattice::from_congruence_set(space.clone(), &universe).unwrap(),
            Lattice::standard(space)
        );
    }

    #[test]
    fn voronoi_facets() {
        for (lattice, count) in [
            (Lattice::standard(AmbientSpace::euclidean(2)), 4),
            (Lattice::standard(AmbientSpace::euclidean(3)), 6),
            (Lattice::hexagonal_a2(), 6),
            (Lattice::fcc_3d(), 12),
            (Lattice::bcc_3d(), 14),
            (Lattice::checkerboard_d(4).unwrap(), 24),
        ] {
            let facets = lattice.voronoi_halfspaces().unwrap();
            assert_eq!(facets.len(), count, "{lattice:?}");
            for facet in &facets {
                assert_eq!(facet.rel, crate::ConstraintRel::Le);
                assert!(facet.rhs.is_positive());
                let v = lattice.space().gram_inv().mul_vec(&facet.coeffs).unwrap();
                assert!(lattice.contains_point(&v).unwrap());
                let midpoint = v.scale(&Rat::new(1, 2));
                assert_eq!(facet.coeffs.dot(&midpoint).unwrap(), facet.rhs);
                assert!(facets.iter().all(|h| h.satisfied_by(&midpoint).unwrap()));
            }
        }
    }

    #[test]
    fn edge_cases() {
        let space = AmbientSpace::euclidean(2);
        let standard = Lattice::standard(space.clone());
        let huge = BigInt::one() << 100usize;
        let scaled = standard.scale(&Rat::from_int(huge)).unwrap();
        let group = scaled.cosets_in(&standard).unwrap();
        assert!(group.len_usize().is_none());
        assert!(group.representatives().is_err());
        assert!(group.canonical_rep(&RatVec::from_ints(&[-1, -1])).is_ok());
        assert!(standard.scale(&Rat::zero()).is_err());
        assert!(Lattice::from_int_cols(space.clone(), &[&[1, 1], &[2, 2]]).is_err());
        assert!(standard.index_in(&scaled).is_err());
        let skew = Lattice::from_int_cols(space, &[&[1, 0], &[1_000_000, 1_000_000]]).unwrap();
        assert_eq!(skew.voronoi_halfspaces().unwrap().len(), 4);
        let zero = Lattice::standard(AmbientSpace::euclidean(0));
        assert_eq!(zero.voronoi_halfspaces().unwrap(), Vec::<HalfSpace>::new());
        check_cosets(&zero.cosets_in(&zero).unwrap());
        let ctx = isl::Context::new();
        let set = ctx.read_basic_set("{ [] }").unwrap();
        assert_eq!(
            Lattice::from_congruence_set(zero.space().clone(), &set).unwrap(),
            zero
        );
    }

    proptest! {
        #[test]
        fn unimodular_invariance(a in -10i64..=10, b in -10i64..=10, c in 1i64..=5, d in 1i64..=5) {
            let space = AmbientSpace::hexagonal_a2();
            let basis = RatMat::from_int_cols(&[&[c,a], &[0,d]]).unwrap().scale(&Rat::new(1,3));
            let lattice = Lattice::from_cols(space.clone(), basis.clone()).unwrap();
            let u = RatMat::from_int_cols(&[&[1,a], &[b,1+a*b]]).unwrap();
            let transformed = Lattice::from_cols(space, basis.mul_mat(&u).unwrap()).unwrap();
            prop_assert_eq!(&lattice, &transformed);
            check_dual(&transformed);
            let superlattice = Lattice::standard(lattice.space().clone()).scale(&Rat::new(1,3)).unwrap();
            check_cosets(&lattice.cosets_in(&superlattice).unwrap());
        }
    }
}
