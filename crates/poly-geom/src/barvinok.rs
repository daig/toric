//! Discrete Brion generating functions and symbolic lattice-point reductions.

use isl::{
    Aff, BasicSet, Constraint, LocalSpace, LocalSpaceDim, Map, MapSpace, MultiAff, Point,
    PwQPolynomial, QPolynomial, Set, SetDim, SetSpace,
};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::{
    AmbientSpace, Complex, Dom, GeomError, GeomResult, Lattice, NncPoly, Rat, RatMat, RatVec,
};

/// A signed unimodular cone in integer lattice coordinates. Extra coordinates,
/// when present, are uniquely determined lifted local divisions.
#[derive(Clone, Debug)]
pub struct UnimodularCone {
    pub sign: i8,
    pub apex: MultiAff,
    pub rays: Vec<Vec<BigInt>>,
}

/// Integer parameter chamber and its signed generating function.
#[derive(Clone, Debug)]
pub struct ChamberGenFn {
    pub chamber: BasicSet,
    pub cones: Vec<UnimodularCone>,
}

#[derive(Clone, Debug)]
pub struct DiscreteBrion {
    dom: Dom,
    chambers: Vec<ChamberGenFn>,
}

fn rational(value: &isl::Val) -> Rat {
    Rat::from_isl_val(value).expect("finite rational coefficient")
}

fn linear_combination(local: &LocalSpace, coefficients: &[Rat], affs: &[Aff]) -> GeomResult<Aff> {
    let mut sum = Aff::zero_on_domain(local.clone());
    for (coefficient, aff) in coefficients.iter().zip(affs) {
        sum = sum.add(aff.clone().scale_val(coefficient.to_isl_val(local.ctx())?));
    }
    Ok(sum)
}

fn primitive(vector: &RatVec) -> RatVec {
    use num_integer::Integer;
    let (ints, _) = vector.clear_denominators();
    let gcd = ints.iter().fold(BigInt::zero(), |g, x| g.gcd(x));
    if gcd.is_zero() {
        return vector.clone();
    }
    RatVec::from_bigints(&ints.into_iter().map(|x| x / &gcd).collect::<Vec<_>>())
}

/// Exact Gram-Schmidt coefficients and squared norms for LLL.
fn gram_schmidt(basis: &[RatVec]) -> GeomResult<(Vec<Vec<Rat>>, Vec<Rat>)> {
    let mut orthogonal = Vec::<RatVec>::new();
    let mut norms = Vec::<Rat>::new();
    let mut mu = vec![vec![Rat::zero(); basis.len()]; basis.len()];
    for (i, vector) in basis.iter().enumerate() {
        let mut residual = vector.clone();
        for j in 0..i {
            mu[i][j] = vector.dot(&orthogonal[j])? / norms[j].clone();
            residual = residual.sub(&orthogonal[j].scale(&mu[i][j]))?;
        }
        norms.push(residual.dot(&residual)?);
        orthogonal.push(residual);
    }
    Ok((mu, norms))
}

fn lll(matrix: &RatMat) -> GeomResult<Vec<RatVec>> {
    let mut basis: Vec<_> = (0..matrix.cols()).map(|i| matrix.col(i)).collect();
    let mut k = 1;
    while k < basis.len() {
        for j in (0..k).rev() {
            let (mu, _) = gram_schmidt(&basis)?;
            let nearest = Rat::from_int((&mu[k][j] + &Rat::new(1, 2)).floor());
            basis[k] = basis[k].sub(&basis[j].scale(&nearest))?;
        }
        let (mu, norms) = gram_schmidt(&basis)?;
        let threshold = (Rat::new(3, 4) - &mu[k][k - 1] * &mu[k][k - 1]) * norms[k - 1].clone();
        if norms[k] >= threshold {
            k += 1;
        } else {
            basis.swap(k, k - 1);
            k = k.saturating_sub(1).max(1);
        }
    }
    Ok(basis)
}

/// Find a short vector in the inverse lattice. Centering inverse columns
/// provides a strictly decreasing determinant fallback in every dimension.
fn split_vector(matrix: &RatMat) -> GeomResult<RatVec> {
    let inverse = matrix.inv()?;
    let mut candidates = lll(&inverse)?;
    candidates.extend((0..matrix.cols()).map(|i| {
        RatVec::new(
            inverse
                .col(i)
                .as_slice()
                .iter()
                .map(|x| x - &Rat::from_int((x + &Rat::new(1, 2)).floor()))
                .collect(),
        )
    }));
    candidates
        .retain(|alpha| !alpha.is_zero() && alpha.as_slice().iter().all(|a| a.abs() < Rat::one()));
    let alpha = candidates
        .iter()
        .min_by_key(|alpha| alpha.as_slice().iter().map(Rat::abs).max())
        .ok_or_else(|| GeomError::InvalidInput("no nonintegral inverse column".into()))?;
    let mut w = primitive(&matrix.mul_vec(alpha)?);
    if !inverse.mul_vec(&w)?.as_slice().iter().any(Rat::is_positive) {
        w = w.neg();
    }
    Ok(w)
}

fn decompose(
    matrix: &RatMat,
    sign: i8,
    vertex: &MultiAff,
    cones: &mut Vec<UnimodularCone>,
) -> GeomResult<()> {
    vertex.ctx().check()?;
    let d = matrix.cols();
    if matrix.det()?.abs().is_one() {
        let primal = matrix.inv()?.transpose();
        let affs: Vec<_> = vertex.iter().cloned().collect();
        let local = affs.first().map_or_else(
            || LocalSpace::from(vertex.space().clone().params()),
            |a| a.local_space().clone(),
        );
        let rounded = (0..d)
            .map(|i| Ok(linear_combination(&local, matrix.col(i).as_slice(), &affs)?.ceil()))
            .collect::<GeomResult<Vec<_>>>()?;
        let apex = (0..d)
            .map(|i| linear_combination(&local, primal.row(i).as_slice(), &rounded))
            .collect::<GeomResult<Vec<_>>>()?;
        cones.push(UnimodularCone {
            sign,
            apex: MultiAff::new_in_space(vertex.space().clone(), apex),
            rays: (0..d)
                .map(|i| primal.col(i).to_bigints().expect("unimodular inverse"))
                .collect(),
        });
    } else {
        let w = split_vector(matrix)?;
        let alpha = matrix.inv()?.mul_vec(&w)?;
        for i in 0..d {
            if alpha[i].is_zero() {
                continue;
            }
            let mut child = matrix.clone();
            for j in 0..d {
                child.set(j, i, w[j].clone());
            }
            decompose(
                &child,
                if alpha[i].is_positive() { sign } else { -sign },
                vertex,
                cones,
            )?;
        }
    }
    Ok(())
}

fn combinations(
    n: usize,
    k: usize,
    start: usize,
    selected: &mut Vec<usize>,
    f: &mut impl FnMut(&[usize]) -> GeomResult<()>,
) -> GeomResult<()> {
    if k == 0 {
        return f(selected);
    }
    for i in start..=n.saturating_sub(k) {
        if n - i < k {
            break;
        }
        selected.push(i);
        combinations(n, k - 1, i + 1, selected, f)?;
        selected.pop();
    }
    Ok(())
}

/// A constraint row in the currently free integer lattice coordinates.
struct Row {
    normal: RatVec,
    offset: Aff,
    equality: bool,
}

/// Compress explicit equalities using unimodular Hermite transformations.
/// The original integer parameter projection guarantees divisibility of the
/// fixed coordinate on every parameter chamber.
fn compress(
    rows: &mut Vec<Row>,
    basic: &BasicSet,
    local: &LocalSpace,
) -> GeomResult<(RatMat, Vec<Aff>)> {
    let ambient = basic.set_space().n_set();
    let mut embedding = RatMat::identity(ambient);
    let mut translation = vec![Aff::zero_on_domain(local.clone()); ambient];
    while let Some(i) = rows
        .iter()
        .position(|row| row.equality && !row.normal.is_zero())
    {
        let row = rows.remove(i);
        let matrix = RatMat::from_rows(vec![row.normal.into_vec()])?;
        let (integer, denominator) = matrix.to_isl_int_mat(basic.ctx())?;
        let (hermite, transform, _) = integer.left_hermite(false);
        basic.ctx().check()?;
        let pivot = RatMat::from_isl_int_mat(&hermite, &denominator)?
            .get(0, 0)
            .clone();
        let transform = RatMat::from_isl_int_mat(&transform, &BigInt::one())?;
        let fixed = row
            .offset
            .neg()
            .scale_down_val(pivot.to_isl_val(basic.ctx())?);
        let moved = embedding.mul_mat(&transform)?;
        for (j, entry) in translation.iter_mut().enumerate() {
            *entry = entry.clone().add(
                fixed
                    .clone()
                    .scale_val(moved.get(j, 0).to_isl_val(basic.ctx())?),
            );
        }
        let free = transform.cols() - 1;
        embedding = RatMat::zeros(ambient, free);
        for j in 0..ambient {
            for k in 0..free {
                embedding.set(j, k, moved.get(j, k + 1).clone());
            }
        }
        for row in rows.iter_mut() {
            let coefficients = transform.transpose().mul_vec(&row.normal)?;
            row.offset = row.offset.clone().add(
                fixed
                    .clone()
                    .scale_val(coefficients[0].to_isl_val(basic.ctx())?),
            );
            row.normal = RatVec::new(coefficients.as_slice()[1..].to_vec());
        }
    }
    rows.retain(|row| !row.normal.is_zero());
    Ok((embedding, translation))
}

/// Triangulate a pointed polar cone by slicing it with a positive linear
/// functional. Shared simplicial faces dualize to cones containing lines.
fn triangulate_polar(
    normals: &[RatVec],
    ctx: &isl::Context,
    d: usize,
) -> GeomResult<Option<Vec<RatMat>>> {
    if normals.len() == d {
        let matrix = RatMat::from_cols(normals.iter().cloned().map(RatVec::into_vec).collect())?;
        return Ok((!matrix.det()?.is_zero()).then_some(vec![matrix]));
    }
    let space = ctx.set_space(0, d);
    let local = LocalSpace::from(space.clone().into_space());
    let variables: Vec<_> = (0..d)
        .map(|i| Aff::var_on_domain(local.clone(), SetDim::Set, i))
        .collect();
    let mut positive = BasicSet::universe(space);
    for normal in normals {
        positive = positive.add_constraint(Constraint::inequality_from_aff(
            linear_combination(&local, normal.as_slice(), &variables)?.add_constant_val(-1),
        ));
    }
    let Some(interior) = positive.sample_point()? else {
        return Ok(None);
    };
    let h = RatVec::new(
        (0..d)
            .map(|i| rational(&interior.coordinate(SetDim::Set, i)))
            .collect(),
    );
    let points = normals
        .iter()
        .map(|normal| Ok(normal.scale(&normal.dot(&h)?.inv()?)))
        .collect::<GeomResult<Vec<_>>>()?;
    let slice = NncPoly::from_vertices(ctx, AmbientSpace::euclidean(d), &points)?
        .closure_rational_set()?
        .convex_hull()?;
    let vertices = slice.compute_vertices()?;
    let point = Point::new(
        ctx.params_space(0).try_into_set().expect("parameters"),
        1,
        ctx.int_vec(Vec::<i64>::new()),
    );
    let mut simplices = Vec::new();
    for cell in vertices.cells() {
        let mut pieces = Vec::new();
        cell.foreach_simplex(|piece| {
            pieces.push(piece);
            Ok(())
        })?;
        for piece in pieces {
            let mut rays = Vec::new();
            for position in 0..piece.vertex_ids().len() {
                let expression = piece.vertex(position).expr()?;
                let projected = RatVec::new(
                    expression
                        .iter()
                        .map(|aff| rational(&aff.eval(&point)))
                        .collect(),
                );
                rays.push(primitive(&projected).into_vec());
            }
            let matrix = RatMat::from_cols(rays)?;
            if matrix.cols() != d || matrix.det()?.is_zero() {
                return Ok(None);
            }
            simplices.push(matrix);
        }
    }
    Ok((!simplices.is_empty()).then_some(simplices))
}

/// Collect the active facets on integer subchambers. At a chamber boundary
/// additional facets may become tight and formerly distinct vertices coincide.
fn active_facets(
    vertex: &MultiAff,
    rows: &[Row],
    guard: Set,
    local: &LocalSpace,
) -> GeomResult<Vec<(Set, Vec<usize>)>> {
    let coords: Vec<_> = vertex.iter().cloned().collect();
    let mut pieces = vec![(guard, Vec::new())];
    for (index, row) in rows.iter().enumerate() {
        let slack = linear_combination(local, row.normal.as_slice(), &coords)?.add(&row.offset);
        let feasible = Set::from_basic_set(slack.clone().nonneg_basic_set()?);
        let tight = Set::from_basic_set(slack.zero_basic_set()?);
        let mut next = Vec::new();
        for (domain, active) in pieces {
            let domain = domain.intersect(&feasible)?;
            let boundary = domain.clone().intersect(&tight)?;
            let interior = domain.subtract(&tight)?;
            if !interior.is_empty()? {
                next.push((interior, active.clone()));
            }
            if !boundary.is_empty()? {
                let mut active = active;
                active.push(index);
                next.push((boundary, active));
            }
        }
        pieces = next;
    }
    Ok(pieces)
}

/// Compile the ordinary full-dimensional fibers via polar triangulation.
/// Return the exceptional integer parameter fibers for which the real fiber
/// collapses. Those are handled by integer-equivalent relaxation below.
fn compile_vertices(
    rows: &[Row],
    reduced: &SetSpace,
    params: &BasicSet,
    output: &mut Vec<ChamberGenFn>,
) -> GeomResult<Set> {
    let ctx = reduced.ctx();
    let d = reduced.n_set();
    let local = LocalSpace::from(params.space().clone());
    let full_local = LocalSpace::from(reduced.clone().into_space());
    let variables: Vec<_> = (0..d)
        .map(|i| Aff::var_on_domain(full_local.clone(), SetDim::Set, i))
        .collect();
    let mut poly = BasicSet::universe(reduced.clone()).set_rational(true);
    for row in rows {
        let aff = linear_combination(&full_local, row.normal.as_slice(), &variables)?
            .add(row.offset.clone().add_domain_dims(d));
        poly = poly.add_constraint(Constraint::inequality_from_aff(aff));
    }
    let vertices = poly.compute_vertices()?;
    let mut cells = Vec::new();
    vertices.foreach_disjoint_cell(|cell| {
        cells.push(cell);
        Ok(())
    })?;
    let mut remaining = Set::from_basic_set(params.clone());
    let mut exceptional = Set::empty(params.set_space());
    for cell in cells {
        let guard = remaining.clone().intersect(Set::from_basic_set(
            cell.domain().clone().set_rational(false),
        ))?;
        if guard.is_empty()? {
            continue;
        }
        remaining = remaining.subtract(&guard)?;
        let mut seen = std::collections::BTreeMap::<Vec<usize>, Set>::new();
        let mut contributions = Vec::new();
        let mut bad = Set::empty(params.set_space());
        for v in 0..cell.vertex_ids().len() {
            let vertex = cell.vertex(v).expr()?;
            if vertex.iter().len() != d {
                bad = bad.union(&guard)?;
                break;
            }
            let vertex = MultiAff::new_in_space(
                reduced.clone().into_space(),
                vertex.iter().cloned().collect(),
            );
            for (domain, mask) in active_facets(&vertex, rows, guard.clone(), &local)? {
                let domain = if let Some(previous) = seen.get_mut(&mask) {
                    let unique = domain.clone().subtract(&*previous)?;
                    *previous = previous.clone().union(domain)?;
                    unique
                } else {
                    seen.insert(mask.clone(), domain.clone());
                    domain
                };
                if domain.is_empty()? {
                    continue;
                }
                let mut normals = Vec::new();
                for index in mask {
                    let ray = primitive(&rows[index].normal);
                    if !normals.contains(&ray) {
                        normals.push(ray);
                    }
                }
                let Some(simplices) = triangulate_polar(&normals, ctx, d)? else {
                    bad = bad.union(domain)?;
                    continue;
                };
                let mut cones = Vec::new();
                for matrix in simplices {
                    decompose(&matrix, 1, &vertex, &mut cones)?;
                }
                contributions.push((domain, cones));
            }
        }
        let mut covered = Set::empty(params.set_space());
        for (domain, _) in &contributions {
            covered = covered.union(domain)?;
        }
        bad = bad.union(guard.subtract(covered)?)?;
        for (domain, cones) in contributions {
            for chamber in domain.subtract(&bad)?.make_disjoint()?.basic_sets() {
                output.push(ChamberGenFn {
                    chamber,
                    cones: cones.clone(),
                });
            }
        }
        exceptional = exceptional.union(bad)?;
    }
    Ok(exceptional.union(remaining)?)
}

/// Compile a disjoint integer basic set, lifting local divisions and
/// compressing explicit and implicit affine equalities before vertex analysis.
fn compile_basic(basic: BasicSet, chambers: &mut Vec<ChamberGenFn>) -> GeomResult<()> {
    let basic = if basic.local_space().n_div() == 0 {
        basic
    } else {
        basic.lift()?
    };
    let basic = basic.remove_redundancies()?.detect_equalities()?;
    let ambient = basic.set_space().n_set();
    let parameter_space = basic.space().clone().params();
    let local = LocalSpace::from(parameter_space.clone());
    let mut rows = Vec::new();
    for constraint in basic.constraints() {
        let normal = RatVec::new(
            (0..ambient)
                .map(|i| rational(&constraint.coefficient(LocalSpaceDim::Set, i)))
                .collect(),
        );
        let mut offset = Aff::val_on_domain(local.clone(), constraint.constant());
        for i in 0..parameter_space.n_param() {
            offset = offset.add(
                Aff::var_on_domain(local.clone(), SetDim::Param, i)
                    .scale_val(constraint.coefficient(LocalSpaceDim::Param, i)),
            );
        }
        rows.push(Row {
            normal,
            offset,
            equality: constraint.is_equality(),
        });
    }
    let (embedding, translation) = compress(&mut rows, &basic, &local)?;
    let d = embedding.cols();
    let params = basic.clone().params()?.set_rational(false);
    if params.is_empty()? {
        return Ok(());
    }
    if d == 0 {
        chambers.push(ChamberGenFn {
            chamber: params,
            cones: vec![UnimodularCone {
                sign: 1,
                apex: MultiAff::new_in_space(basic.space().clone(), translation),
                rays: Vec::new(),
            }],
        });
        return Ok(());
    }
    let reduced = SetSpace::set_from_params(parameter_space).add_set_dims(d);
    let mut compiled = Vec::new();
    let exceptional = compile_vertices(&rows, &reduced, &params, &mut compiled)?;
    for guard in exceptional.make_disjoint()?.basic_sets() {
        let restricted = Set::from_basic_set(basic.clone())
            .intersect_params(Set::from_basic_set(guard.clone()))?;
        for part in restricted.basic_sets() {
            let part = part.detect_equalities()?;
            // A new independent set equality reduces the fiber dimension.
            // Parameter-only equalities do not warrant another compilation.
            let set_equalities = |set: &BasicSet| {
                set.constraints()
                    .iter()
                    .filter(|c| {
                        c.is_equality()
                            && (0..ambient).any(|i| !c.coefficient(LocalSpaceDim::Set, i).is_zero())
                    })
                    .count()
            };
            if part.local_space().n_div() == 0 && set_equalities(&part) > set_equalities(&basic) {
                compile_basic(part, chambers)?;
            } else {
                compile_perturbed(&rows, &reduced, &part.params()?, &mut compiled)?;
            }
        }
    }
    for mut chamber in compiled {
        for cone in &mut chamber.cones {
            let coords: Vec<_> = cone.apex.iter().cloned().collect();
            let apex = (0..ambient)
                .map(|i| {
                    Ok(
                        linear_combination(&local, embedding.row(i).as_slice(), &coords)?
                            .add(&translation[i]),
                    )
                })
                .collect::<GeomResult<Vec<_>>>()?;
            cone.apex = MultiAff::new_in_space(basic.space().clone(), apex);
            for ray in &mut cone.rays {
                *ray = embedding
                    .mul_vec(&RatVec::from_bigints(ray))?
                    .to_bigints()
                    .expect("integer embedding");
            }
        }
        chambers.push(chamber);
    }
    Ok(())
}

/// Integer-equivalent perturbation for fibers which collapse on a chamber
/// boundary. The offsets preserve every integer point, while distinct powers
/// of a sufficiently large base make all vertices simple on integer fibers.
fn compile_perturbed(
    rows: &[Row],
    reduced: &SetSpace,
    params: &BasicSet,
    chambers: &mut Vec<ChamberGenFn>,
) -> GeomResult<()> {
    let ctx = reduced.ctx();
    let local = LocalSpace::from(params.space().clone());
    let d = reduced.n_set();
    let mut inequalities = Vec::new();
    let mut max = BigInt::one();
    for Row { normal, offset, .. } in rows {
        for value in normal.as_slice() {
            max = max.max(value.abs().num().clone());
        }
        inequalities.push((normal.clone(), offset.clone()));
    }
    // Bound all minors of the normal matrix by d! * max^d.
    let mut base = BigInt::one();
    for i in 1..=d {
        base *= BigInt::from(i) * &max;
    }
    base = base * 4 + 2;
    let mut denominator = base.clone();
    for (_, offset) in &mut inequalities {
        *offset = offset
            .clone()
            .add_constant_val(Rat::new(1, denominator.clone()).to_isl_val(ctx)?);
        denominator *= &base;
    }
    combinations(inequalities.len(), d, 0, &mut Vec::new(), &mut |indices| {
        ctx.check()?;
        let matrix = RatMat::from_cols(
            indices
                .iter()
                .map(|&i| primitive(&inequalities[i].0).into_vec())
                .collect(),
        )?;
        // Zero normals are parameter-only constraints.
        if matrix.det()?.is_zero() {
            return Ok(());
        }
        let original = RatMat::from_rows(
            indices
                .iter()
                .map(|&i| inequalities[i].0.clone().into_vec())
                .collect(),
        )?;
        let inverse = original.inv()?;
        let offsets: Vec<_> = indices
            .iter()
            .map(|&i| inequalities[i].1.clone().neg())
            .collect();
        let coordinates = (0..d)
            .map(|i| linear_combination(&local, inverse.row(i).as_slice(), &offsets))
            .collect::<GeomResult<Vec<_>>>()?;
        let mut guard = params.clone();
        for (normal, offset) in &inequalities {
            let slack = linear_combination(&local, normal.as_slice(), &coordinates)?.add(offset);
            guard = guard.intersect(slack.nonneg_basic_set()?)?;
        }
        if guard.is_empty()? {
            return Ok(());
        }
        let vertex = MultiAff::new_in_space(reduced.clone().into_space(), coordinates);
        let mut cones = Vec::new();
        decompose(&matrix, 1, &vertex, &mut cones)?;

        chambers.push(ChamberGenFn {
            chamber: guard,
            cones,
        });
        Ok(())
    })
}

fn dot(ray: &[BigInt], direction: &[Rat]) -> Rat {
    ray.iter().zip(direction).fold(Rat::zero(), |sum, (r, v)| {
        sum + Rat::from_int(r.clone()) * v.clone()
    })
}

fn generic(cones: &[UnimodularCone], d: usize) -> Vec<Rat> {
    for base in 1i64.. {
        let mut power = Rat::one();
        let direction: Vec<_> = (0..d)
            .map(|_| {
                let result = power.clone();
                power = power.clone() * Rat::from(base);
                result
            })
            .collect();
        if cones
            .iter()
            .all(|c| c.rays.iter().all(|r| !dot(r, &direction).is_zero()))
        {
            return direction;
        }
    }
    unreachable!()
}

fn factorial(n: usize) -> Rat {
    Rat::from_int((1..=n).fold(BigInt::one(), |a, b| a * b))
}

/// Coefficients of t/(exp(t)-1).
fn todd(n: usize) -> Vec<Rat> {
    let mut coefficients = vec![Rat::one()];
    for i in 1..=n {
        let sum = (0..i).fold(Rat::zero(), |s, j| {
            s + coefficients[j].clone() / factorial(i - j + 1)
        });
        coefficients.push(-sum);
    }
    coefficients
}

fn directional_moment(
    cone: &UnimodularCone,
    direction: &[Rat],
    degree: usize,
    space: &SetSpace,
) -> GeomResult<QPolynomial> {
    let n = cone.rays.len() + degree;
    let ctx = space.ctx();
    let mut series = vec![Rat::zero(); n + 1];
    series[0] = Rat::from(i32::from(cone.sign));
    let todd = todd(n);
    for ray in &cone.rays {
        let c = dot(ray, direction);
        let mut power = -c.inv()?;
        let factor: Vec<_> = todd
            .iter()
            .map(|b| {
                let term = b * &power;
                power = &power * &c;
                term
            })
            .collect();
        series = (0..=n)
            .map(|i| (0..=i).fold(Rat::zero(), |s, j| s + &series[j] * &factor[i - j]))
            .collect();
    }
    let local = LocalSpace::from(space.clone().into_space());
    let affine = linear_combination(
        &local,
        direction,
        &cone.apex.iter().cloned().collect::<Vec<_>>(),
    )?;
    let q = QPolynomial::from_aff(affine);
    let mut result = QPolynomial::zero_on_domain(space.clone());
    for (i, coefficient) in series.into_iter().enumerate() {
        let scale = coefficient * factorial(degree) / factorial(n - i);
        result = result.add(
            q.clone()
                .pow((n - i) as u32)?
                .scale_val(scale.to_isl_val(ctx)?)?,
        )?;
    }
    Ok(result)
}

impl DiscreteBrion {
    pub fn compile(dom: &Dom) -> GeomResult<Self> {
        if !dom.is_bounded()? {
            return Err(GeomError::UnboundedPolytope);
        }
        let mut chambers = Vec::new();
        for basic in dom
            .raw_coords()
            .clone()
            .compute_divs()?
            .make_disjoint()?
            .basic_sets()
        {
            compile_basic(basic, &mut chambers)?;
        }
        let mut partition: Vec<ChamberGenFn> = Vec::new();
        for chamber in chambers {
            let mut remaining = Set::from_basic_set(chamber.chamber.clone());
            let mut next = Vec::new();
            for old in partition {
                let old_domain = Set::from_basic_set(old.chamber);
                let overlap = old_domain.clone().intersect(&remaining)?;
                for basic in overlap.basic_sets() {
                    let mut cones = old.cones.clone();
                    cones.extend(chamber.cones.iter().cloned());
                    next.push(ChamberGenFn {
                        chamber: basic,
                        cones,
                    });
                }
                for basic in old_domain
                    .clone()
                    .subtract(&remaining)?
                    .make_disjoint()?
                    .basic_sets()
                {
                    next.push(ChamberGenFn {
                        chamber: basic,
                        cones: old.cones.clone(),
                    });
                }
                remaining = remaining.subtract(old_domain)?;
            }
            for basic in remaining.make_disjoint()?.basic_sets() {
                next.push(ChamberGenFn {
                    chamber: basic,
                    cones: chamber.cones.clone(),
                });
            }
            partition = next;
        }
        let mut chambers = Vec::new();
        for piece in partition {
            for chamber in piece.chamber.compute_divs()?.make_disjoint()?.basic_sets() {
                chambers.push(ChamberGenFn {
                    chamber,
                    cones: piece.cones.clone(),
                });
            }
        }
        Ok(Self {
            dom: dom.clone(),
            chambers,
        })
    }

    pub fn dom(&self) -> &Dom {
        &self.dom
    }
    pub fn chambers(&self) -> &[ChamberGenFn] {
        &self.chambers
    }

    pub fn ehrhart_card(&self) -> GeomResult<PwQPolynomial> {
        self.polynomial_sum(&QPolynomial::one_on_domain(
            self.dom.raw_coords().set_space(),
        ))
    }

    pub fn polynomial_sum(&self, poly_weight: &QPolynomial) -> GeomResult<PwQPolynomial> {
        let space = self
            .dom
            .raw_coords()
            .space()
            .clone()
            .params()
            .try_into_set()
            .expect("parameter space");
        let mut result = PwQPolynomial::zero(QPolynomial::zero_on_domain(space.clone()).space());
        if !self.dom.ctx().same_context(poly_weight.ctx()) {
            return Err(GeomError::ContextMismatch);
        }
        if poly_weight.domain_space() != self.dom.raw_coords().space() {
            return Err(GeomError::SpaceMismatch);
        }
        let all_cones: Vec<_> = self
            .chambers
            .iter()
            .flat_map(|c| c.cones.iter().cloned())
            .collect();
        let dimension = all_cones
            .iter()
            .map(|c| c.apex.iter().len())
            .max()
            .unwrap_or(self.dom.dim());
        let generic_direction = generic(&all_cones, dimension);
        let bound = all_cones
            .iter()
            .flat_map(|c| &c.rays)
            .flatten()
            .fold(Rat::one(), |a, b| a + Rat::from_int(b.clone()).abs());
        for term in poly_weight.terms()? {
            if term.dim(LocalSpaceDim::Div) != 0 {
                result = result.add(self.sum_floor_term(&term)?)?;
                continue;
            }
            let mut parameter_weight =
                QPolynomial::val_on_domain(space.clone(), term.coefficient());
            for i in 0..self.dom.n_params() {
                parameter_weight = parameter_weight.mul(
                    QPolynomial::var_on_domain(space.clone(), SetDim::Param, i)
                        .pow(term.exponent(LocalSpaceDim::Param, i))?,
                )?;
            }
            let powers: Vec<_> = (0..self.dom.dim())
                .map(|i| term.exponent(LocalSpaceDim::Set, i) as usize)
                .collect();
            let degree = powers.iter().sum::<usize>();
            for chamber in &self.chambers {
                let mut sum = QPolynomial::zero_on_domain(space.clone());
                for cone in &chamber.cones {
                    let d = cone.apex.iter().len();
                    let mut direction = generic_direction[..d].to_vec();
                    // Scale the generic direction so adding up to degree coordinate
                    // vectors cannot cause a denominator to vanish.
                    let scale = &bound * &Rat::from_int(degree + 1);
                    for x in &mut direction {
                        *x = &*x * &scale;
                    }
                    sum = sum.add(polarized(cone, &mut direction, &powers, degree, 0, &space)?)?;
                }
                result = result.add(PwQPolynomial::from_piece(
                    Set::from_basic_set(chamber.chamber.clone()),
                    sum.mul(&parameter_weight)?,
                ))?;
            }
        }
        Ok(result)
    }
    /// Adjoin the local floor divisions as graph coordinates, preserving one
    /// lattice point for each original point. The weight then has no divisions.
    fn sum_floor_term(&self, term: &isl::Term) -> GeomResult<PwQPolynomial> {
        let source = self.dom.raw_coords().set_space();
        let local = LocalSpace::from(source.clone().into_space());
        let d = self.dom.dim();
        let n_div = term.dim(LocalSpaceDim::Div);
        let target = source.clone().add_set_dims(n_div);
        let mut coordinates: Vec<_> = (0..d)
            .map(|i| Aff::var_on_domain(local.clone(), SetDim::Set, i))
            .collect();
        coordinates.extend((0..n_div).map(|i| term.div(i).floor()));
        let graph = Map::from_multi_aff(MultiAff::new(
            MapSpace::from_domain_and_range(source, target.clone()),
            coordinates,
        ))?;
        let coords = self.dom.raw_coords().clone().apply(graph)?;
        let expanded = Dom::from_lattice_coords(
            Lattice::standard(AmbientSpace::euclidean(d + n_div)),
            self.dom.param_names().to_vec(),
            coords,
        )?;
        let mut weight = QPolynomial::val_on_domain(target.clone(), term.coefficient());
        for (category, dimension, count, offset) in [
            (LocalSpaceDim::Param, SetDim::Param, self.dom.n_params(), 0),
            (LocalSpaceDim::Set, SetDim::Set, d, 0),
            (LocalSpaceDim::Div, SetDim::Set, n_div, d),
        ] {
            for i in 0..count {
                weight = weight.mul(
                    QPolynomial::var_on_domain(target.clone(), dimension, offset + i)
                        .pow(term.exponent(category, i))?,
                )?;
            }
        }
        DiscreteBrion::compile(&expanded)?.polynomial_sum(&weight)
    }
}

/// Polarization by mixed finite differences of the homogeneous directional
/// moment. Group equal coordinate directions with binomial coefficients.
fn polarized(
    cone: &UnimodularCone,
    direction: &mut [Rat],
    powers: &[usize],
    degree: usize,
    coordinate: usize,
    space: &SetSpace,
) -> GeomResult<QPolynomial> {
    if coordinate == powers.len() {
        return Ok(directional_moment(cone, direction, degree, space)?
            .scale_down_val(factorial(degree).to_isl_val(space.ctx())?)?);
    }
    let exponent = powers[coordinate];
    let original = direction[coordinate].clone();
    let mut result = QPolynomial::zero_on_domain(space.clone());
    let mut binomial = Rat::one();
    for j in 0..=exponent {
        direction[coordinate] = &original + &Rat::from_int(j);
        let coefficient = if (exponent - j).is_multiple_of(2) {
            binomial.clone()
        } else {
            -&binomial
        };
        let value = polarized(cone, direction, powers, degree, coordinate + 1, space)?;
        result = result.add(value.scale_val(coefficient.to_isl_val(space.ctx())?)?)?;
        binomial = binomial * Rat::from_int(exponent - j) / Rat::from_int(j + 1);
    }
    direction[coordinate] = original;
    Ok(result)
}

pub fn ehrhart_card(dom: &Dom) -> GeomResult<PwQPolynomial> {
    DiscreteBrion::compile(dom)?.ehrhart_card()
}

fn exponential_cone(cone: &UnimodularCone, point: &Point, eta: &[Rat]) -> Complex {
    let phase = cone.apex.iter().zip(eta).fold(Rat::zero(), |sum, (a, b)| {
        sum + rational(&a.eval(point)) * b.clone()
    });
    let tau = std::f64::consts::TAU;
    let mut result = Complex::exp_i(tau * centered(&phase).to_f64()) * f64::from(cone.sign);
    for ray in &cone.rays {
        let theta = tau * centered(&dot(ray, eta)).to_f64();
        // 1-cos(theta) = 2 sin(theta/2)^2, avoiding cancellation.
        let denominator = Complex::new(2.0 * (theta / 2.0).sin().powi(2), -theta.sin());
        result = result / denominator;
    }
    result
}

/// Convert the binary floating-point input exactly, before forming phases.
fn binary_rational(value: f64) -> Rat {
    let bits = value.to_bits();
    let exponent = ((bits >> 52) & 0x7ff) as i32;
    let mantissa = (bits & ((1u64 << 52) - 1)) | if exponent == 0 { 0 } else { 1u64 << 52 };
    let shift = exponent.max(1) - 1075;
    let mut numerator = BigInt::from(mantissa);
    if bits >> 63 != 0 {
        numerator = -numerator;
    }
    if shift >= 0 {
        Rat::from_int(numerator << shift as usize)
    } else {
        Rat::new(numerator, BigInt::one() << (-shift) as usize)
    }
}

fn centered(value: &Rat) -> Rat {
    value - &Rat::from_int((value + &Rat::new(1, 2)).floor())
}

/// Fixed-point complex arithmetic for cancellation close to poles. All
/// components share the same binary denominator.
#[derive(Clone, Default)]
struct FixedComplex {
    re: BigInt,
    im: BigInt,
}

struct Precision {
    scale: BigInt,
    tau: BigInt,
}

impl Precision {
    fn new(bits: usize) -> Self {
        let scale = BigInt::one() << bits;
        // Machin's formula, pi = 16 atan(1/5) - 4 atan(1/239).
        let atan = |base: usize| {
            let mut power = &scale / base;
            let mut sum = BigInt::from(0);
            let mut k = 1usize;
            while power != BigInt::from(0) {
                sum += &power / k;
                power = -power / (base * base);
                k += 2;
            }
            sum
        };
        let tau = atan(5) * 32 - atan(239) * 8;
        Self { scale, tau }
    }

    fn real(&self, value: &Rat) -> FixedComplex {
        FixedComplex {
            re: value.num() * &self.scale / value.den(),
            im: BigInt::from(0),
        }
    }

    fn mul(&self, a: &FixedComplex, b: &FixedComplex) -> FixedComplex {
        FixedComplex {
            re: (&a.re * &b.re - &a.im * &b.im) / &self.scale,
            im: (&a.re * &b.im + &a.im * &b.re) / &self.scale,
        }
    }

    fn div(&self, a: &FixedComplex, b: &FixedComplex) -> FixedComplex {
        let norm = &b.re * &b.re + &b.im * &b.im;
        FixedComplex {
            re: (&a.re * &b.re + &a.im * &b.im) * &self.scale / &norm,
            im: (&a.im * &b.re - &a.re * &b.im) * &self.scale / &norm,
        }
    }

    fn exp_phase(&self, phase: &Rat) -> FixedComplex {
        let phase = centered(phase);
        let theta = FixedComplex {
            re: BigInt::from(0),
            im: phase.num() * &self.tau / phase.den(),
        };
        let mut term = self.real(&Rat::one());
        let mut sum = term.clone();
        for k in 1usize.. {
            term = self.mul(&term, &theta);
            term.re /= k;
            term.im /= k;
            if term.re == BigInt::from(0) && term.im == BigInt::from(0) {
                break;
            }
            sum.add(&term);
        }
        sum
    }

    fn complex(&self, value: FixedComplex) -> Complex {
        let convert = |integer: BigInt| {
            if integer.is_zero() {
                return 0.0;
            }
            let shift = integer.bits().saturating_sub(64) as usize;
            let magnitude = (integer.abs() >> shift).to_f64().expect("64-bit mantissa");
            let exponent = shift as i64 - self.scale.bits() as i64 + 1;
            // Scaling a normalized mantissa separately also handles subnormals
            // and finite values much larger than the exact fixed-point scale.
            let leading = integer.bits().min(64) as i32 - 1;
            let normalized = magnitude / 2.0_f64.powi(leading);
            let value = normalized
                * 2.0_f64.powi(
                    (exponent + i64::from(leading)).clamp(i64::from(i32::MIN), i64::from(i32::MAX))
                        as i32,
                );
            if integer.is_negative() { -value } else { value }
        };
        Complex::new(convert(value.re), convert(value.im))
    }
}

impl FixedComplex {
    fn add(&mut self, other: &Self) {
        self.re += &other.re;
        self.im += &other.im;
    }
}

fn precise_cone(
    cone: &UnimodularCone,
    point: &Point,
    eta: &[Rat],
    direction: &[Rat],
    precision: &Precision,
) -> FixedComplex {
    let apex = RatVec::new(cone.apex.iter().map(|a| rational(&a.eval(point))).collect());
    let phases: Vec<_> = cone.rays.iter().map(|r| centered(&dot(r, eta))).collect();
    let n = phases.iter().filter(|p| p.is_zero()).count();
    let mut series = vec![FixedComplex::default(); n + 1];
    series[0] = precision.real(&Rat::from(i32::from(cone.sign)));
    for (ray, phase) in cone.rays.iter().zip(phases) {
        let c = dot(ray, direction);
        let mut factor = vec![FixedComplex::default(); n + 1];
        if phase.is_zero() {
            let mut power = -c.inv().expect("generic direction");
            for (entry, b) in factor.iter_mut().zip(todd(n)) {
                *entry = precision.real(&(&power * &b));
                power = &power * &c;
            }
        } else {
            let q = precision.exp_phase(&phase);
            let mut divisor = precision.real(&Rat::one());
            divisor.re -= &q.re;
            divisor.im -= &q.im;
            factor[0] = precision.div(&precision.real(&Rat::one()), &divisor);
            let mut power = Rat::one();
            let mut coefficients = Vec::new();
            for j in 1..=n {
                power = &power * &c;
                coefficients.push(precision.mul(&q, &precision.real(&(&power / &factorial(j)))));
            }
            for i in 1..=n {
                let mut sum = FixedComplex::default();
                for j in 1..=i {
                    sum.add(&precision.mul(&factor[i - j], &coefficients[j - 1]));
                }
                factor[i] = precision.div(&sum, &divisor);
            }
        }
        series = (0..=n)
            .map(|i| {
                let mut sum = FixedComplex::default();
                for j in 0..=i {
                    sum.add(&precision.mul(&series[j], &factor[i - j]));
                }
                sum
            })
            .collect();
    }
    let l = apex
        .as_slice()
        .iter()
        .zip(direction)
        .fold(Rat::zero(), |s, (a, b)| s + a * b);
    let phase = apex
        .as_slice()
        .iter()
        .zip(eta)
        .fold(Rat::zero(), |s, (a, b)| s + a * b);
    let mut power = Rat::one();
    let mut sum = FixedComplex::default();
    for i in 0..=n {
        sum.add(&precision.mul(&series[n - i], &precision.real(&(&power / &factorial(i)))));
        power = &power * &l;
    }
    precision.mul(&sum, &precision.exp_phase(&phase))
}

/// Overestimate lost bits from small nonzero factors and large Laurent
/// coefficients. The precision grows with cone dimension and phase proximity.
fn precision_bits(
    cones: &[UnimodularCone],
    eta: &[Rat],
    point: &Point,
    direction: &[Rat],
) -> usize {
    let magnitude_bits =
        |value: &Rat| value.num().bits().saturating_sub(value.den().bits()) as usize + 1;
    let mut bits = 128usize;
    for cone in cones {
        let mut loss = 0;
        let mut size = 1;
        let mut poles = 0;
        for ray in &cone.rays {
            let phase = centered(&dot(ray, eta));
            if phase.is_zero() {
                poles += 1;
            } else {
                loss += phase.den().bits().saturating_sub(phase.num().bits()) as usize;
            }
            size = size.max(magnitude_bits(&dot(ray, direction)));
        }
        let l = cone
            .apex
            .iter()
            .zip(direction)
            .fold(Rat::zero(), |sum, (a, b)| {
                sum + rational(&a.eval(point)) * b.clone()
            });
        size = size.max(magnitude_bits(&l));
        // Laurent differentiation can raise a nonzero denominator to the
        // (poles+1)th power and introduce large powers of the apex and rays.
        bits =
            bits.max(128 + 2 * (poles + 3) * loss + 2 * (poles + 1) * size + 16 * cone.rays.len());
    }
    bits
}

impl DiscreteBrion {
    pub fn eval_exp_sum(&self, params: &[i64], xi_ambient: &[f64]) -> GeomResult<Complex> {
        for (expected, actual) in [
            (self.dom.n_params(), params.len()),
            (self.dom.dim(), xi_ambient.len()),
        ] {
            if expected != actual {
                return Err(GeomError::DimensionMismatch { expected, actual });
            }
        }
        if xi_ambient.iter().any(|x| !x.is_finite()) {
            return Err(GeomError::InvalidInput("nonfinite frequency".into()));
        }
        let metric = self
            .dom
            .lattice()
            .basis()
            .transpose()
            .mul_mat(self.dom.space().gram())?;
        let eta = metric
            .mul_vec(&RatVec::new(
                xi_ambient.iter().copied().map(binary_rational).collect(),
            ))?
            .into_vec();
        let point = Point::new(
            self.dom
                .raw_coords()
                .space()
                .clone()
                .params()
                .try_into_set()
                .expect("parameter space"),
            1,
            self.dom.ctx().int_vec(params.iter().copied()),
        );
        for chamber in &self.chambers {
            if !chamber.chamber.contains_point(&point)? {
                continue;
            }
            let cones = &chamber.cones;
            let d = cones
                .iter()
                .map(|c| c.apex.iter().len())
                .max()
                .unwrap_or(self.dom.dim());
            let direction = generic(cones, d);
            // Estimate the accumulated magnitudes to detect significant
            // cancellation even when no individual denominator is tiny.
            let mut magnitude = 0.0;
            let mut near = false;
            for cone in cones {
                let mut size = 1.0;
                for ray in &cone.rays {
                    let phase = centered(&dot(ray, &eta)).to_f64();
                    let denominator = 2.0 * (std::f64::consts::PI * phase).sin().abs();
                    near |= denominator < 1e-4;
                    size /= denominator;
                }
                magnitude += size;
            }
            if near || magnitude > 100.0 {
                let precision = Precision::new(precision_bits(cones, &eta, &point, &direction));
                let mut sum = FixedComplex::default();
                for cone in cones {
                    sum.add(&precise_cone(cone, &point, &eta, &direction, &precision));
                }
                return Ok(precision.complex(sum));
            }
            let result = cones.iter().fold(Complex::ZERO, |sum, cone| {
                sum + exponential_cone(cone, &point, &eta)
            });
            return Ok(result);
        }
        Ok(Complex::ZERO)
    }

    pub fn eval_dft(&self, params: &[i64], xi_ambient: &[f64]) -> GeomResult<Complex> {
        Ok(self.eval_exp_sum(params, xi_ambient)?.conj())
    }
}

/// Count lexicographic predecessors with the queried coordinates as parameters,
/// then move those parameters back into the result's set tuple.
pub fn ehrhart_lex_rank(dom: &Dom) -> GeomResult<PwQPolynomial> {
    let d = dom.dim();
    let m = dom.n_params();
    let extended = dom.raw_coords().clone().add_set_dims(d);
    let local = LocalSpace::from(extended.space().clone());
    let differences: Vec<_> = (0..d)
        .map(|i| {
            Aff::var_on_domain(local.clone(), SetDim::Set, d + i).sub(Aff::var_on_domain(
                local.clone(),
                SetDim::Set,
                i,
            ))
        })
        .collect();
    let mut predecessor = Set::empty(extended.set_space());
    let mut prefix = extended;
    for difference in differences {
        predecessor = predecessor.union(prefix.clone().intersect(Set::from_basic_set(
            difference.clone().add_constant_val(-1).nonneg_basic_set()?,
        ))?)?;
        prefix = prefix.intersect(Set::from_basic_set(difference.zero_basic_set()?))?;
    }
    let predecessor = predecessor.move_dims((SetDim::Param, m), (SetDim::Set, d), d);
    let mut names = dom.param_names().to_vec();
    names.extend((0..d).map(|i| format!("rank_{i}")));
    let rank_dom = Dom::from_lattice_coords(dom.lattice().clone(), names, predecessor)?;
    Ok(ehrhart_card(&rank_dom)?
        .move_dims(SetDim::Set, 0, SetDim::Param, m..m + d)
        .reset_domain_space(dom.raw_coords().space())?
        .intersect_domain(dom.raw_coords().clone())?
        .coalesce()?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn domain(input: &str, names: &[&str], d: usize) -> Dom {
        let ctx = isl::Context::new();
        Dom::from_lattice_coords(
            Lattice::standard(AmbientSpace::euclidean(d)),
            names.iter().map(|s| (*s).to_owned()).collect(),
            ctx.read_set(input).unwrap(),
        )
        .unwrap()
    }

    fn evaluate(poly: &PwQPolynomial, values: &[i64]) -> Rat {
        let space = poly.domain_space().clone().try_into_set().unwrap();
        let mut set = Set::universe(space);
        for (i, &v) in values.iter().enumerate() {
            set = set.fix_val(SetDim::Param, i, v).unwrap();
        }
        rational(&poly.eval(&set.sample_point().unwrap().unwrap()).unwrap())
    }

    #[test]
    fn segment() {
        let dom = domain("[t] -> { [x] : t >= 1 and t <= 3*x and x <= t }", &["t"], 1);
        let card = ehrhart_card(&dom).unwrap();
        for t in 1..=30 {
            assert_eq!(evaluate(&card, &[t]), Rat::from_int(t - (t + 2) / 3 + 1));
        }
    }

    #[test]
    fn triangles() {
        for input in [
            "{ [x,y] : x>=0 and x<=3 and x<=3*y and 3*y<=6*x }",
            "{ [x,y] : 5*x<=17*y and 19*x>=3*y and 14*x+14*y<=308 }",
        ] {
            let dom = domain(input, &[], 2);
            let brion = DiscreteBrion::compile(&dom).unwrap();
            assert_eq!(
                evaluate(&brion.ehrhart_card().unwrap(), &[]),
                rational(&dom.count_val().unwrap())
            );
            for xi in [[0.0, 0.0], [0.21, 0.37], [0.125, 0.625], [0.2, 0.4]] {
                let brute = dom.points().unwrap().iter().fold(Complex::ZERO, |s, p| {
                    s + Complex::exp_i(
                        std::f64::consts::TAU
                            * p.to_f64_vec()
                                .iter()
                                .zip(xi)
                                .map(|(a, b)| a * b)
                                .sum::<f64>(),
                    )
                });
                let actual = brion.eval_exp_sum(&[], &xi).unwrap();
                assert!((actual - brute).norm() < 1e-11, "{actual} != {brute}");
            }
        }
    }

    #[test]
    fn pyramid_and_moment() {
        let pyramid = domain(
            "[N] -> { [x,y,z] : x>=0 and y>=0 and z>=0 and x+z<=N and y+z<=N }",
            &["N"],
            3,
        );
        let card = ehrhart_card(&pyramid).unwrap();
        for n in 0..=10 {
            assert_eq!(
                evaluate(&card, &[n]),
                Rat::from_int((n + 1) * (n + 2) * (2 * n + 3) / 6)
            );
        }
        let dom = domain("[N] -> { [x] : 0<=x<=N }", &["N"], 1);
        let weight = QPolynomial::var_on_domain(dom.raw_coords().set_space(), SetDim::Set, 0)
            .pow(2)
            .unwrap();
        let sum = DiscreteBrion::compile(&dom)
            .unwrap()
            .polynomial_sum(&weight)
            .unwrap();
        for n in 0..=10 {
            assert_eq!(
                evaluate(&sum, &[n]),
                Rat::from_int(n * (n + 1) * (2 * n + 1) / 6)
            );
        }
    }
    #[test]
    fn triangular_rank_chambers_stay_in_domain() -> GeomResult<()> {
        let dom = domain("[N] -> { [i,j] : 0<=j<=i<N }", &["N"], 2);
        let rank = ehrhart_lex_rank(&dom)?;
        assert!(rank.pieces().len() > 0);
        for (chamber, _) in rank.pieces() {
            assert!(chamber.subtract(dom.raw_coords().clone())?.is_empty()?);
        }
        Ok(())
    }

    #[test]
    fn lex_rank() {
        let dom = domain("[N] -> { [i,j] : 0<=j<=i<N }", &["N"], 2);
        let rank = ehrhart_lex_rank(&dom).unwrap();
        for n in 1..=8 {
            for i in 0..n {
                for j in 0..=i {
                    let space = rank.domain_space().clone().try_into_set().unwrap();
                    let point = Set::universe(space)
                        .fix_val(SetDim::Param, 0, n)
                        .unwrap()
                        .fix_val(SetDim::Set, 0, i)
                        .unwrap()
                        .fix_val(SetDim::Set, 1, j)
                        .unwrap()
                        .sample_point()
                        .unwrap()
                        .unwrap();
                    assert_eq!(
                        rational(&rank.eval(&point).unwrap()),
                        Rat::from_int(i * (i + 1) / 2 + j)
                    );
                }
            }
        }
    }

    #[test]
    fn congruence_and_rational_triangle() {
        let dom = domain("[N] -> { [x] : 0<=x<=N and x mod 3 = 0 }", &["N"], 1);
        let card = ehrhart_card(&dom).unwrap();
        for n in 0..=20 {
            assert_eq!(evaluate(&card, &[n]), Rat::from_int(n / 3 + 1));
        }
        for (input, open) in [
            ("[t] -> { [x,y] : x>=0 and y>=0 and 2*x+2*y<=t }", false),
            ("[t] -> { [x,y] : x>0 and y>0 and 2*x+2*y<t }", true),
        ] {
            let dom = domain(input, &["t"], 2);
            let card = ehrhart_card(&dom).unwrap();
            for t in 1..=20 {
                let n = if open {
                    ((t - 1) / 2 - 2).max(-1)
                } else {
                    t / 2
                };
                assert_eq!(evaluate(&card, &[t]), Rat::from_int((n + 1) * (n + 2) / 2));
            }
        }
    }
    fn brute_exp(dom: &Dom, xi: &[f64]) -> Complex {
        dom.points()
            .unwrap()
            .iter()
            .fold(Complex::ZERO, |sum, point| {
                let metric_point = dom.space().gram().mul_vec(point).unwrap();
                let phase = metric_point
                    .to_f64_vec()
                    .iter()
                    .zip(xi)
                    .map(|(a, b)| a * b)
                    .sum::<f64>();
                sum + Complex::exp_i(std::f64::consts::TAU * phase)
            })
    }

    #[test]
    fn lattice_frequency_and_near_resonance() {
        let ctx = isl::Context::new();
        for lattice in [Lattice::bcc_3d(), Lattice::hexagonal_a2()] {
            let poly = lattice
                .voronoi_cell(&ctx)
                .unwrap()
                .scale(&Rat::from(4))
                .unwrap();
            let dom = poly.at(&lattice).unwrap();
            let brion = DiscreteBrion::compile(&dom).unwrap();
            for xi in [
                vec![0.125, 0.25, 0.5],
                vec![0.21, 0.37, 0.12],
                vec![1e-9, 2e-9, 3e-9],
                vec![0.0; 3],
            ] {
                let xi = &xi[..dom.dim()];
                let expected = brute_exp(&dom, xi);
                let actual = brion.eval_exp_sum(&[], xi).unwrap();
                assert!((actual - expected).norm() < 1e-11, "{actual} != {expected}");
                assert!((brion.eval_dft(&[], xi).unwrap() - expected.conj()).norm() < 1e-11);
            }
        }
    }

    #[test]
    fn mixed_and_floor_moments() {
        let dom = domain("[N] -> { [i,j] : 0<=j<=i<N }", &["N"], 2);
        let space = dom.raw_coords().set_space();
        let i = QPolynomial::var_on_domain(space.clone(), SetDim::Set, 0);
        let j = QPolynomial::var_on_domain(space.clone(), SetDim::Set, 1);
        let weight = i
            .mul(j)
            .unwrap()
            .add(QPolynomial::one_on_domain(space))
            .unwrap();
        let sum = DiscreteBrion::compile(&dom)
            .unwrap()
            .polynomial_sum(&weight)
            .unwrap();
        for n in 1..=10 {
            let expected: i64 = (0..n).flat_map(|i| (0..=i).map(move |j| i * j + 1)).sum();
            assert_eq!(evaluate(&sum, &[n]), Rat::from_int(expected));
        }
        let dom = domain("[N] -> { [i] : 0<=i<=N }", &["N"], 1);
        let local = LocalSpace::from(dom.raw_coords().space().clone());
        let weight = QPolynomial::from_aff(
            Aff::var_on_domain(local, SetDim::Set, 0)
                .scale_down_val(2)
                .floor(),
        );
        let sum = DiscreteBrion::compile(&dom)
            .unwrap()
            .polynomial_sum(&weight)
            .unwrap();
        for n in 0..=10 {
            assert_eq!(
                evaluate(&sum, &[n]),
                Rat::from_int((0..=n).map(|i| i / 2).sum::<i64>())
            );
        }
    }

    #[test]
    fn tetrahedral_rank() {
        let dom = domain("[N] -> { [i,j,k] : 0<=k<=j<=i<N }", &["N"], 3);
        let rank = ehrhart_lex_rank(&dom).unwrap();
        for n in 1..=8 {
            let mut expected = 0;
            for i in 0..n {
                for j in 0..=i {
                    for k in 0..=j {
                        let point = Point::new(
                            rank.domain_space().clone().try_into_set().unwrap(),
                            1,
                            dom.ctx().int_vec([n, i, j, k]),
                        );
                        assert_eq!(
                            rational(&rank.eval(&point).unwrap()),
                            Rat::from_int(expected)
                        );
                        expected += 1;
                    }
                }
            }
            assert_eq!(expected, n * (n + 1) * (n + 2) / 6);
        }
    }

    #[test]
    fn degenerate_and_empty() {
        for (input, d, count) in [
            ("{ [] }", 0, 1),
            ("{ [x,y] : x=2*y and 0<=y<=8 }", 2, 9),
            ("{ [x] : 0<=x and x<0 }", 1, 0),
            ("{ [x] : x=4 }", 1, 1),
        ] {
            let dom = domain(input, &[], d);
            assert_eq!(
                evaluate(&ehrhart_card(&dom).unwrap(), &[]),
                Rat::from(count)
            );
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(32))]
        #[test]
        fn rational_polytopes(a in 1i64..12, b in 1i64..12, c in 1i64..8, d in 1i64..8, quad in any::<bool>()) {
            let input = if quad {
                format!("{{ [x,y] : x>=0 and y>=0 and {c}*x+y<={a} and x+{d}*y<={b} }}")
            } else {
                format!("{{ [x,y] : x>=0 and y>=0 and {a}*x+{b}*y<={c}*{d} }}")
            };
            let dom = domain(&input, &[], 2);
            let brion = DiscreteBrion::compile(&dom).unwrap();
            prop_assert_eq!(evaluate(&brion.ehrhart_card().unwrap(), &[]), rational(&dom.count_val().unwrap()));
            for xi in [[0.21,0.37],[0.0,0.5],[1e-8,-1e-8]] {
                let actual = brion.eval_exp_sum(&[], &xi).unwrap();
                let expected = brute_exp(&dom, &xi);
                prop_assert!((actual-expected).norm()<1e-11, "{actual} != {expected} for {input}");
            }
        }
    }
    #[test]
    fn polar_triangulation_and_compression() {
        let ctx = isl::Context::new();
        let normals = [
            RatVec::from_ints(&[1, 0, 1]),
            RatVec::from_ints(&[-1, 0, 1]),
            RatVec::from_ints(&[0, 1, 1]),
            RatVec::from_ints(&[0, -1, 1]),
        ];
        let simplices = triangulate_polar(&normals, &ctx, 3).unwrap().unwrap();
        assert_eq!(simplices.len(), 2);
        let dom = domain("[t] -> { [x,y] : 2*x=3*y and 0<=y<=t }", &["t"], 2);
        let brion = DiscreteBrion::compile(&dom).unwrap();
        for chamber in brion.chambers() {
            for cone in &chamber.cones {
                assert!(cone.rays.len() <= 1);
                for ray in &cone.rays {
                    assert_eq!(ray[0].clone() * 2, ray[1].clone() * 3);
                }
            }
        }
        let card = brion.ehrhart_card().unwrap();
        for t in 0..=20 {
            assert_eq!(evaluate(&card, &[t]), Rat::from_int(t / 2 + 1));
        }
    }

    #[test]
    fn multiple_parameter_chambers() {
        let dom = domain(
            "[a,b] -> { [x,y] : 0<=x<=a and 0<=y<=b and x+y<=a+b-3 }",
            &["a", "b"],
            2,
        );
        let brion = DiscreteBrion::compile(&dom).unwrap();
        let card = brion.ehrhart_card().unwrap();
        for a in 0..=8 {
            for b in 0..=8 {
                let fixed = dom.fix_param(0, a).unwrap().fix_param(0, b).unwrap();
                assert_eq!(
                    evaluate(&card, &[a, b]),
                    rational(&fixed.count_val().unwrap()),
                    "{a}, {b}"
                );
                let xi = [0.23, 0.0];
                let actual = brion.eval_exp_sum(&[a, b], &xi).unwrap();
                assert!(
                    (actual - brute_exp(&fixed, &xi)).norm() < 1e-11,
                    "{a}, {b}: {actual}"
                );
            }
        }
    }
    #[test]
    fn large_symbolic_cardinality_and_disjoint_union() {
        let dom = domain("[N] -> { [x,y] : 0<=x<=N and 0<=y<=N }", &["N"], 2);
        let brion = DiscreteBrion::compile(&dom).unwrap();
        let n = 1_000_000_000_000i64;
        let expected = Rat::from_int(BigInt::from(n + 1).pow(2));
        assert_eq!(evaluate(&brion.ehrhart_card().unwrap(), &[n]), expected);
        assert_eq!(
            brion.eval_exp_sum(&[n], &[0.0, 0.0]).unwrap(),
            Complex::from_real(expected.to_f64())
        );

        let dom = domain(
            "[N] -> { [x] : 0<=x<=N and (x mod 2=0 or x mod 3=0) }",
            &["N"],
            1,
        );
        let brion = DiscreteBrion::compile(&dom).unwrap();
        let card = brion.ehrhart_card().unwrap();
        for n in 0..=20 {
            let fixed = dom.fix_param(0, n).unwrap();
            assert_eq!(evaluate(&card, &[n]), rational(&fixed.count_val().unwrap()));
            let xi = [0.25];
            assert!(
                (brion.eval_exp_sum(&[n], &xi).unwrap() - brute_exp(&fixed, &xi)).norm() < 1e-11
            );
        }
    }
}
