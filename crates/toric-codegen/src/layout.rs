//! Physical table layout planning in lattice coordinates.
use crate::{CodegenError, CodegenResult, IntegerExpr as I, math};
use toric_geom::{CosetGroup, Dom, Lattice, RatMat, ehrhart_card, ehrhart_lex_rank};
use toric_ir::LayoutHint;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayoutStrategy {
    AffineBox,
    PackedEhrhart,
    CustomAffine,
    CosetSplit,
}

#[derive(Clone, Debug)]
pub struct StorageLayout {
    pub strategy: LayoutStrategy,
    pub(crate) buffers: Vec<(I, I)>,
    pub(crate) split: Option<Box<CosetSplitPlan>>,
}

#[derive(Clone, Debug)]
pub(crate) struct CosetSplitPlan {
    pub hnf: Vec<Vec<i64>>,
    pub u_inv: Vec<Vec<i64>>,
    group: CosetGroup,
}

impl StorageLayout {
    fn single(strategy: LayoutStrategy, size: I, index: I) -> Self {
        Self {
            strategy,
            buffers: vec![(size, index)],
            split: None,
        }
    }
    pub fn num_buffers(&self) -> usize {
        self.buffers.len()
    }
    pub fn buffer_sizes(&self, params: &[i64]) -> CodegenResult<Vec<usize>> {
        self.buffers
            .iter()
            .map(|(size, _)| {
                usize::try_from(size.evaluate(params, &[])?)
                    .map_err(|_| CodegenError::Unsupported("allocation size exceeds usize".into()))
            })
            .collect()
    }
    pub fn alloc_size(&self, params: &[i64]) -> CodegenResult<usize> {
        self.buffer_sizes(params)?
            .into_iter()
            .try_fold(0usize, |n, m| {
                n.checked_add(m).ok_or_else(|| {
                    CodegenError::Unsupported("allocation size exceeds usize".into())
                })
            })
    }
    pub fn locate(&self, params: &[i64], coords: &[i64]) -> CodegenResult<(usize, usize)> {
        let coarse;
        let (b, key) = if let Some(plan) = &self.split {
            let (rank, _, k) = plan.group.decompose_coords(coords)?;
            coarse = k;
            (rank, coarse.as_slice())
        } else {
            (0, coords)
        };
        let i = usize::try_from(self.buffers[b].1.evaluate(params, key)?)
            .map_err(|_| CodegenError::Unsupported("flat index exceeds usize".into()))?;
        Ok((b, i))
    }
    /// Offset within the selected buffer.
    pub fn flat_index(&self, params: &[i64], coords: &[i64]) -> CodegenResult<usize> {
        Ok(self.locate(params, coords)?.1)
    }
}

pub(crate) fn integer_rows(matrix: &RatMat) -> CodegenResult<Vec<Vec<i64>>> {
    (0..matrix.rows())
        .map(|i| {
            (0..matrix.cols())
                .map(|j| {
                    i64::try_from(matrix.get(i, j).num())
                        .map_err(|_| CodegenError::Unsupported("coset matrix exceeds i64".into()))
                })
                .collect()
        })
        .collect()
}

fn split_layout(dom: &Dom, group: CosetGroup, count: usize) -> CodegenResult<StorageLayout> {
    let buffers = (0..count)
        .map(|rank| {
            let slice = dom.coset_slice(&group, rank)?;
            affine_box(slice.raw_coords(), slice.param_names())
        })
        .collect::<CodegenResult<_>>()?;
    Ok(StorageLayout {
        strategy: LayoutStrategy::CosetSplit,
        buffers,
        split: Some(Box::new(CosetSplitPlan {
            hnf: integer_rows(group.hnf())?,
            u_inv: integer_rows(&group.quotient_to_sublattice_matrix()?)?,
            group,
        })),
    })
}

pub fn plan_layout(dom: &Dom, hint: &LayoutHint) -> CodegenResult<StorageLayout> {
    plan_layout_with_sublattice(dom, hint, None)
}

/// Plan storage for a morphism checked to be injective on the table domain.
pub fn plan_morphism_layout(
    dom: &Dom,
    morphism: &toric_geom::Morphism,
) -> CodegenResult<StorageLayout> {
    let restricted = morphism.restrict(dom)?;
    let strategy = LayoutStrategy::CustomAffine;
    if dom.is_empty()? {
        return Ok(StorageLayout::single(
            strategy,
            I::Constant(0),
            I::Constant(0),
        ));
    }
    let active_params = dom
        .raw_coords()
        .clone()
        .project_out(isl::SetDim::Set, 0, dom.dim())?;
    let target_dim = restricted.target().dim();
    if target_dim == 0 {
        let size = I::Select(
            Box::new(math::predicate(&active_params, dom.n_params(), 0)?),
            Box::new(I::Constant(1)),
            Box::new(I::Constant(0)),
        );
        return Ok(StorageLayout::single(
            strategy,
            size.simplify(),
            I::Constant(0),
        ));
    }

    // A bounded target declares the capacity, including any unused padding.
    // For an unbounded target, only the image of this table needs storage.
    let base = if morphism.target().is_bounded()? {
        morphism.target().raw_coords().clone()
    } else {
        restricted.image()?.raw_coords().clone()
    };
    let footprint = base
        .align_params(dom.raw_coords().space())
        .intersect_params(active_params)?;
    let pma = restricted.as_pw_multi_aff()?;
    let transformed = (0..target_dim)
        .map(|j| math::integer_pw_aff(&pma.pw_aff_at(j)?, dom.n_params(), dom.dim()))
        .collect::<CodegenResult<Vec<_>>>()?;
    let (size, box_index) = affine_box(&footprint, dom.param_names())?;
    Ok(StorageLayout::single(
        strategy,
        size.simplify(),
        box_index.substitute_coordinates(&transformed).simplify(),
    ))
}

pub fn plan_layout_with_sublattice(
    dom: &Dom,
    hint: &LayoutHint,
    sub: Option<&Lattice>,
) -> CodegenResult<StorageLayout> {
    match hint {
        LayoutHint::Coset { .. } => {
            let group = sub
                .ok_or_else(|| CodegenError::Unsupported("missing layout sublattice".into()))?
                .cosets_in(dom.lattice())?;
            let count = group
                .len_usize()
                .filter(|m| (1..=256).contains(m))
                .ok_or_else(|| {
                    CodegenError::Unsupported("coset layout requires 1..=256 buffers".into())
                })?;
            split_layout(dom, group, count)
        }
        LayoutHint::Packed => Ok(StorageLayout::single(
            LayoutStrategy::PackedEhrhart,
            math::integer_polynomial(&ehrhart_card(dom)?, dom.n_params(), 0, None)?,
            math::integer_polynomial(
                &ehrhart_lex_rank(dom)?,
                dom.n_params(),
                dom.dim(),
                Some(dom.raw_coords()),
            )?,
        )),
        LayoutHint::Affine => {
            let lattice = dom.lattice();
            if !lattice.basis().is_integer() && lattice.has_off_diagonal_basis() {
                let group = lattice.maximal_integer_sublattice()?.cosets_in(lattice)?;
                if let Some(count) = group.len_usize().filter(|m| (2..=16).contains(m)) {
                    return split_layout(dom, group, count);
                }
            }
            let (size, index) = affine_box(dom.raw_coords(), dom.param_names())?;
            Ok(StorageLayout::single(
                LayoutStrategy::AffineBox,
                size,
                index,
            ))
        }
        LayoutHint::Custom { matrix, offset } => {
            if matrix.cols() != dom.dim() || matrix.rows() != offset.len() {
                return Err(CodegenError::Unsupported(
                    "custom layout dimension mismatch".into(),
                ));
            }
            let names = fresh_names("x", dom.dim(), dom.param_names());
            let outputs = fresh_names("y", matrix.rows(), dom.param_names());
            let mut equations = Vec::new();
            let mut transformed = Vec::new();
            for i in 0..matrix.rows() {
                let mut coefficients = vec![offset[i].clone()];
                coefficients.extend(matrix.row(i).into_vec());
                let (ints, denominator) =
                    toric_geom::RatVec::new(coefficients).clear_denominators();
                let mut expr = vec![ints[0].to_string()];
                let mut terms = vec![I::Constant(parse_int(&ints[0].to_string())?)];
                for (j, (name, coefficient)) in names.iter().zip(&ints[1..]).enumerate() {
                    expr.push(format!("{coefficient} * {name}"));
                    terms.push(I::Mul(vec![
                        I::Constant(parse_int(&coefficient.to_string())?),
                        I::Coordinate(j),
                    ]));
                }
                equations.push(format!(
                    "{denominator} * {} = {}",
                    outputs[i],
                    expr.join(" + ")
                ));
                transformed.push(I::ExactDiv(
                    Box::new(I::Add(terms)),
                    parse_int(&denominator.to_string())?,
                ));
            }
            let guard = if equations.is_empty() {
                String::new()
            } else {
                format!(": {}", equations.join(" and "))
            };
            let map = dom.ctx().read_map(&format!(
                "{}{{ [{}] -> [{}] {guard} }}",
                prefix(dom.param_names()),
                names.join(", "),
                outputs.join(", ")
            ))?;
            let image = dom.raw_coords().clone().apply(map)?;
            let (size, index) = affine_box(&image, dom.param_names())?;
            Ok(StorageLayout::single(
                LayoutStrategy::CustomAffine,
                size,
                index.substitute_coordinates(&transformed),
            ))
        }
        LayoutHint::CustomAff(_) => Err(CodegenError::Unsupported(
            "resolve the layout morphism and use plan_morphism_layout".into(),
        )),
    }
}
fn prefix(names: &[String]) -> String {
    if names.is_empty() {
        String::new()
    } else {
        format!("[{}] -> ", names.join(", "))
    }
}
fn affine_box(set: &isl::Set, names: &[String]) -> CodegenResult<(I, I)> {
    if set.is_empty()? {
        return Ok((I::Constant(0), I::Constant(0)));
    }
    let mut size = I::Constant(1);
    let mut index = I::Constant(0);
    let dim = set.set_space().n_set();
    for j in 0..dim {
        let projected = set
            .clone()
            .project_out(isl::SetDim::Set, j + 1, dim - (j + 1))?;
        let map = isl::Map::from_range(projected).move_dims(
            (isl::MapDim::In, 0),
            (isl::MapDim::Out, 0),
            j,
        );
        let fixed = map.range_simple_fixed_box_hull()?;
        // A fixed extent can cover the worst case across all parameter values.
        // Keep it for skewed fibers, but use per-instance bounds on independent axes.
        let (extent, lo) = if fixed.is_valid()
            && (names.is_empty() || fixed.offset().at(0).involves_dims(isl::SetDim::Set, 0, j))
        {
            (
                I::Constant(math::integer(&fixed.size().at(0))?),
                math::integer_affine(fixed.offset().at(0), names.len(), j)?,
            )
        } else {
            let lo = math::integer_pw_aff(&set.clone().dim_min(j)?, names.len(), 0)?;
            let hi = math::integer_pw_aff(&set.clone().dim_max(j)?, names.len(), 0)?;
            let span = I::Add(vec![
                I::Sub(Box::new(hi), Box::new(lo.clone())),
                I::Constant(1),
            ]);
            (I::Max(Box::new(span), Box::new(I::Constant(0))), lo)
        };
        size = I::Mul(vec![size, extent.clone()]);
        let local = I::Sub(Box::new(I::Coordinate(j)), Box::new(lo));
        index = I::Add(vec![I::Mul(vec![index, extent]), local]);
    }
    let nonempty = set.clone().project_out(isl::SetDim::Set, 0, dim)?;
    size = I::Select(
        Box::new(math::predicate(&nonempty, names.len(), 0)?),
        Box::new(size),
        Box::new(I::Constant(0)),
    );
    Ok((size, index))
}
pub(crate) fn fresh_names(prefix: &str, count: usize, reserved: &[String]) -> Vec<String> {
    (0..count)
        .map(|i| {
            let mut name = format!("{prefix}{i}");
            while reserved.contains(&name) {
                name.push('_');
            }
            name
        })
        .collect()
}

fn parse_int(s: &str) -> CodegenResult<i128> {
    s.parse()
        .map_err(|_| CodegenError::Unsupported("custom layout coefficient exceeds i128".into()))
}
