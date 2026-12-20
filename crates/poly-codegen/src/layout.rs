//! Physical table layout planning in lattice coordinates.
use crate::{CodegenError, CodegenResult, IntegerExpr as I, math};
use poly_geom::{Dom, ehrhart_card, ehrhart_lex_rank};
use poly_ir::LayoutHint;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayoutStrategy {
    AffineBox,
    PackedEhrhart,
    CustomAffine,
}

#[derive(Clone, Debug)]
pub struct StorageLayout {
    pub strategy: LayoutStrategy,
    /// Exact allocation expression over the domain's ordered parameters.
    pub alloc_size: I,
    /// Exact flat-address expression over ordered parameters and lattice coordinates.
    pub flat_index: I,
}
impl StorageLayout {
    pub fn alloc_size(&self, params: &[i64]) -> CodegenResult<usize> {
        usize::try_from(self.alloc_size.evaluate(params, &[])?)
            .map_err(|_| CodegenError::Unsupported("allocation size exceeds usize".into()))
    }
    pub fn flat_index(&self, params: &[i64], coords: &[i64]) -> CodegenResult<usize> {
        usize::try_from(self.flat_index.evaluate(params, coords)?)
            .map_err(|_| CodegenError::Unsupported("flat index exceeds usize".into()))
    }
}

pub fn plan_layout(dom: &Dom, hint: &LayoutHint) -> CodegenResult<StorageLayout> {
    match hint {
        LayoutHint::Packed => Ok(StorageLayout {
            strategy: LayoutStrategy::PackedEhrhart,
            alloc_size: math::integer_polynomial(&ehrhart_card(dom)?, dom.n_params(), 0, None)?,
            flat_index: math::integer_polynomial(
                &ehrhart_lex_rank(dom)?,
                dom.n_params(),
                dom.dim(),
                Some(dom.raw_coords()),
            )?,
        }),
        LayoutHint::Affine => affine_box(dom.raw_coords(), dom.param_names()),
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
                let (ints, denominator) = poly_geom::RatVec::new(coefficients).clear_denominators();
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
            let mut layout = affine_box(&image, dom.param_names())?;
            layout.flat_index = layout.flat_index.substitute_coordinates(&transformed);
            layout.strategy = LayoutStrategy::CustomAffine;
            Ok(layout)
        }
    }
}
pub(crate) fn prefix(names: &[String]) -> String {
    if names.is_empty() {
        String::new()
    } else {
        format!("[{}] -> ", names.join(", "))
    }
}
fn affine_box(set: &isl::Set, names: &[String]) -> CodegenResult<StorageLayout> {
    if set.is_empty()? {
        return Ok(StorageLayout {
            strategy: LayoutStrategy::AffineBox,
            alloc_size: I::Constant(0),
            flat_index: I::Constant(0),
        });
    }
    let mut size = I::Constant(1);
    let mut index = I::Constant(0);
    let dim = set.set_space().n_set();
    let coords = fresh_names("x", dim, names);
    for j in 0..dim {
        let projection = set.ctx().read_map(&format!(
            "{}{{ [{}] -> [{}] }}",
            prefix(names),
            coords.join(", "),
            coords[..=j].join(", ")
        ))?;
        let projected = set.clone().apply(projection)?;
        let map = isl::Map::from_range(projected).move_dims(
            (isl::MapDim::In, 0),
            (isl::MapDim::Out, 0),
            j,
        );
        let fixed = map.range_simple_fixed_box_hull()?;
        let (extent, lo) = if fixed.is_valid() {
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
    Ok(StorageLayout {
        strategy: LayoutStrategy::AffineBox,
        alloc_size: size,
        flat_index: index,
    })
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
