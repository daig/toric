use super::{Aff, Kind, Lower, Node, Result, affine, constant, integer, param_aff};
use toric_geom::{AmbientSpace, ConstraintRel, ParamHalfSpace, Rat, RatVec};
use toric_ir::{PolyExpr, SpaceId};

struct Interval<'a> {
    lo: &'a Node,
    hi: &'a Node,
    open: bool,
}

fn interval(n: &Node) -> Result<Interval<'_>> {
    if let Kind::Binary(op, lo, hi) = &n.kind
        && matches!(op.as_str(), ".." | "..=")
    {
        Ok(Interval {
            lo,
            hi,
            open: op == "..",
        })
    } else {
        Err(n.error("expected interval"))
    }
}

fn intervals(n: &Node) -> Result<Vec<Interval<'_>>> {
    match &n.kind {
        Kind::List(items) if !items.is_empty() => items.iter().map(interval).collect(),
        Kind::Binary(op, base, d) if op == "^" => {
            let item = match &base.kind {
                Kind::List(items) if items.len() == 1 => &items[0],
                _ => base,
            };
            let dim = usize::try_from(integer(&constant(d)?, d)?)
                .ok()
                .filter(|&v| v > 0)
                .ok_or_else(|| d.error("expected positive dimension"))?;
            let mut result = Vec::new();
            result
                .try_reserve_exact(dim)
                .map_err(|_| d.error("dimension too large"))?;
            for _ in 0..dim {
                result.push(interval(item)?);
            }
            Ok(result)
        }
        _ => Err(n.error("expected interval box")),
    }
}

impl Lower {
    fn endpoint(&self, n: &Node) -> Result<Aff> {
        let a = affine(n)?;
        if a.0
            .keys()
            .any(|k| !self.params.iter().any(|p| p.name == *k))
        {
            return Err(n.error("unknown constraint variable"));
        }
        Ok(a)
    }
    pub(super) fn box_literal(&mut self, n: &Node) -> Result<(SpaceId, PolyExpr)> {
        let (items, space) = if let Kind::Binary(op, base, target) = &n.kind
            && op == "in"
        {
            (intervals(base)?, self.space(target)?)
        } else {
            let items = intervals(n)?;
            let space = self.space_id(AmbientSpace::euclidean(items.len()));
            (items, space)
        };
        let dim = items.len();
        if dim != self.program.space(space).space.dim() {
            return Err(n.error("coordinate dimension mismatch"));
        }
        let bounds = items
            .iter()
            .map(|i| Ok((self.endpoint(i.lo)?, self.endpoint(i.hi)?)))
            .collect::<Result<Vec<_>>>()?;
        let half_open = items[0].open;
        if items.iter().all(|i| i.open == half_open) {
            if bounds
                .iter()
                .all(|(lo, hi)| lo.0.is_empty() && hi.0.is_empty())
            {
                let bounds = bounds.into_iter().map(|(lo, hi)| (lo.1, hi.1)).collect();
                return Ok((
                    space,
                    if half_open {
                        PolyExpr::BoxHalfOpen { space, bounds }
                    } else {
                        PolyExpr::BoxClosed { space, bounds }
                    },
                ));
            }
            if let Ok(bounds) = items
                .iter()
                .map(|i| Ok((param_aff(i.lo)?, param_aff(i.hi)?)))
                .collect::<Result<_>>()
            {
                return Ok((
                    space,
                    PolyExpr::ParamBox {
                        space,
                        bounds,
                        half_open,
                    },
                ));
            }
        }
        let mut halfspaces = Vec::new();
        for (axis, (lo, hi)) in bounds.into_iter().enumerate() {
            let upper = if items[axis].open {
                ConstraintRel::Lt
            } else {
                ConstraintRel::Le
            };
            for ((mut terms, c), rel) in [(lo, ConstraintRel::Ge), (hi, upper)] {
                let mut vars = vec![Rat::zero(); dim];
                vars[axis] = Rat::one();
                let pars = self
                    .params
                    .iter()
                    .map(|p| terms.remove(&p.name).unwrap_or_else(Rat::zero))
                    .collect();
                halfspaces.push(ParamHalfSpace::new(
                    RatVec::new(vars),
                    RatVec::new(pars),
                    rel,
                    c,
                ));
            }
        }
        Ok((
            space,
            PolyExpr::HalfSpaces {
                space,
                param_names: self.params.iter().map(|p| p.name.clone()).collect(),
                halfspaces,
            },
        ))
    }
}
