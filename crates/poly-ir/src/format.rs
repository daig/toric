use crate::{
    ConstraintRel, CosetId, DomExpr as D, LatticeId, LayoutHint, ParamAff, ParamConstraint,
    PolyExpr as P, Program, RatMat, RatVec, SpaceId, Ty, parse_fiber_param,
};

fn display_param_name(name: &str) -> String {
    if let Some((var, _, axis)) = parse_fiber_param(name) {
        format!("{var}.{axis}")
    } else {
        name.to_owned()
    }
}

fn fiber_point_var(point: &[ParamAff]) -> Option<&str> {
    let first = point.first()?;
    if first.constant != 0 || first.terms.len() != 1 || first.terms[0].1 != 1 {
        return None;
    }
    let (var, uid, first_axis) = parse_fiber_param(&first.terms[0].0)?;
    if first_axis != 0 {
        return None;
    }
    for (axis, item) in point.iter().enumerate().skip(1) {
        if item.constant != 0
            || item.terms.len() != 1
            || item.terms[0].1 != 1
            || parse_fiber_param(&item.terms[0].0) != Some((var, uid, axis))
        {
            return None;
        }
    }
    Some(var)
}

fn join(items: impl Iterator<Item = String>) -> String {
    items.collect::<Vec<_>>().join(", ")
}
fn vector(v: &RatVec) -> String {
    format!("[{}]", join(v.as_slice().iter().map(ToString::to_string)))
}
fn affine(a: &ParamAff, sign: i128, constant: i128) -> String {
    let mut result = String::new();
    for (name, k) in a
        .terms
        .iter()
        .map(|(n, k)| (display_param_name(n), sign * i128::from(*k)))
        .chain([(String::new(), constant)])
    {
        if k == 0 {
            continue;
        }
        if !result.is_empty() {
            result.push_str(if k < 0 { " - " } else { " + " });
        } else if k < 0 {
            result.push('-');
        }
        if k.abs() != 1 || name.is_empty() {
            result.push_str(&k.abs().to_string());
            if !name.is_empty() {
                result.push('*');
            }
        }
        result.push_str(&name);
    }
    if result.is_empty() {
        "0".into()
    } else {
        result
    }
}
impl Program {
    pub fn format_param_aff(&self, a: &ParamAff) -> String {
        affine(a, 1, a.constant.into())
    }
    pub fn format_param_constraint(&self, c: &ParamConstraint) -> String {
        use ConstraintRel::{Eq, Ge, Gt, Le, Lt};
        let Some((_, first)) = c.lhs.terms.iter().find(|(_, k)| *k != 0) else {
            let op = match c.rel {
                Le => "<=",
                Lt => "<",
                Ge => ">=",
                Gt => ">",
                Eq => "==",
            };
            return format!("{} {op} 0", c.lhs.constant);
        };
        let flip = *first < 0;
        let op = match (c.rel, flip) {
            (Ge, false) | (Le, true) => ">=",
            (Le, false) | (Ge, true) => "<=",
            (Lt, false) | (Gt, true) => "<",
            (Gt, false) | (Lt, true) => ">",
            (Eq, _) => "==",
        };
        let sign = if flip { -1 } else { 1 };
        format!(
            "{} {op} {}",
            affine(&c.lhs, sign, 0),
            -sign * i128::from(c.lhs.constant)
        )
    }
    pub fn format_space(&self, id: SpaceId) -> String {
        if let Some(d) = self.spaces.get(id.0) {
            if !d.name.is_empty() && !d.name.starts_with("__space_") {
                return d.name.clone();
            }
            if d.space.is_euclidean() {
                return format!("R^{}", d.space.dim());
            }
        }
        format!("space#{}", id.0)
    }
    pub fn format_lattice(&self, id: LatticeId) -> String {
        let Some(def) = self.lattices.get(id.0) else {
            return format!("lattice#{}", id.0);
        };
        if !def.name.is_empty() && !def.name.starts_with("__lattice_") {
            return def.name.clone();
        }
        let b = def.lattice.basis();
        let d = def.lattice.dim();
        if d > 0 && def.lattice.space().is_euclidean() {
            let c = b.get(0, 0);
            if !c.is_zero() && &RatMat::identity(d).scale(c) == b {
                return if c.is_one() {
                    format!("Z^{d}")
                } else {
                    format!("{c} * Z^{d}")
                };
            }
        }
        if let Some(other) = self.lattices.iter().find(|l| {
            !l.name.is_empty()
                && !l.name.starts_with("__")
                && l.lattice.dual().ok().as_ref() == Some(&def.lattice)
        }) {
            return format!("{}.dual()", other.name);
        }
        format!(
            "Lattice::from_cols([{}])",
            join((0..b.cols()).map(|i| vector(&b.col(i))))
        )
    }
    pub fn format_coset(&self, id: CosetId) -> String {
        let Some(d) = self.cosets.get(id.0) else {
            return format!("coset#{}", id.0);
        };
        if !d.name.is_empty() && !d.name.starts_with("__coset_") {
            return d.name.clone();
        }
        format!(
            "{} / {}",
            self.format_lattice(d.superlattice),
            self.format_lattice(d.sublattice)
        )
    }
    fn reference(&self, name: String, args: &[ParamAff]) -> String {
        if args.is_empty() {
            name
        } else {
            format!(
                "{name}[{}]",
                join(args.iter().map(|a| self.format_param_aff(a)))
            )
        }
    }
    fn format_poly_atom(&self, p: &P) -> String {
        let s = self.format_poly(p);
        match p {
            P::Union(..)
            | P::Intersect(..)
            | P::Subtract(..)
            | P::MinkowskiSum(..)
            | P::MinkowskiDiff(..)
            | P::Translate { .. }
            | P::ShiftCoset { .. }
            | P::Scale { .. }
            | P::DilateParam { .. } => format!("({s})"),
            _ => s,
        }
    }
    pub fn format_poly(&self, p: &P) -> String {
        let binary = |a, b, op: &str| {
            format!(
                "{} {op} {}",
                self.format_poly_atom(a),
                self.format_poly_atom(b)
            )
        };
        match p {
            P::Ref { id, param_args } => {
                let name = self.polys.get(id.0).map_or_else(
                    || format!("poly#{}", id.0),
                    |d| {
                        let Some(base) = d.name.strip_prefix("__facet_") else {
                            return d.name.clone();
                        };
                        base.rsplit_once('_')
                            .filter(|(_, n)| !n.is_empty() && n.bytes().all(|c| c.is_ascii_digit()))
                            .map_or(base, |(n, _)| n)
                            .to_owned()
                    },
                );
                self.reference(name, param_args)
            }
            P::Empty(s) => format!("empty({})", self.format_space(*s)),
            P::Universe(s) => self.format_space(*s),
            P::HalfSpaces {
                space, halfspaces, ..
            } => format!(
                "{{{} halfspaces in {}}}",
                halfspaces.len(),
                self.format_space(*space)
            ),
            P::Voronoi(l) => format!("voronoi({})", self.format_lattice(*l)),
            P::BoxClosed { bounds, .. } | P::BoxHalfOpen { bounds, .. } => {
                let op = if matches!(p, P::BoxClosed { .. }) {
                    "..="
                } else {
                    ".."
                };
                format!(
                    "[{}]",
                    join(bounds.iter().map(|(a, b)| format!("{a}{op}{b}")))
                )
            }
            P::ParamBox {
                bounds, half_open, ..
            } => {
                let op = if *half_open { ".." } else { "..=" };
                format!(
                    "[{}]",
                    join(bounds.iter().map(|(a, b)| format!(
                        "{}{op}{}",
                        self.format_param_aff(a),
                        self.format_param_aff(b)
                    )))
                )
            }
            P::Vertices { vertices, .. } => format!("conv({})", join(vertices.iter().map(vector))),
            P::DilateParam { poly, param } => format!("{param} * {}", self.format_poly_atom(poly)),
            P::Scale { poly, factor } => format!("{factor} * {}", self.format_poly_atom(poly)),
            P::Translate { poly, shift } => {
                format!("{} + {}", self.format_poly_atom(poly), vector(shift))
            }
            P::ShiftCoset { poly, var, sign } => format!(
                "{} {} {var}",
                self.format_poly_atom(poly),
                if *sign < 0 { "-" } else { "+" }
            ),
            P::Interior(x) => format!("interior({})", self.format_poly(x)),
            P::RelInt(x) => format!("rel_int({})", self.format_poly(x)),
            P::Closure(x) => format!("closure({})", self.format_poly(x)),
            P::Boundary(x) => format!("boundary({})", self.format_poly(x)),
            P::ConvexHull(x) => format!("hull({})", self.format_poly(x)),
            P::Polar(x) => format!("polar({})", self.format_poly(x)),
            P::Complement(x) => format!("complement({})", self.format_poly(x)),
            P::Union(a, b) => binary(a, b, "|"),
            P::Intersect(a, b) => binary(a, b, "&"),
            P::Subtract(a, b) => binary(a, b, "\\"),
            P::MinkowskiSum(a, b) => binary(a, b, "+"),
            P::MinkowskiDiff(a, b) => binary(a, b, "-"),
        }
    }
    fn format_dom_atom(&self, d: &D) -> String {
        let s = self.format_dom(d);
        match d {
            D::Union(..)
            | D::Intersect(..)
            | D::Subtract(..)
            | D::Translate { .. }
            | D::ShiftCoset { .. } => format!("({s})"),
            _ => s,
        }
    }
    pub fn format_dom(&self, d: &D) -> String {
        let binary = |a, b, op: &str| {
            format!(
                "{} {op} {}",
                self.format_dom_atom(a),
                self.format_dom_atom(b)
            )
        };
        match d {
            D::Ref { id, param_args } => self.reference(
                self.doms
                    .get(id.0)
                    .map_or_else(|| format!("dom#{}", id.0), |d| d.name.clone()),
                param_args,
            ),
            D::PolyAtLattice { poly, lattice } => format!(
                "{} @ {}",
                self.format_poly_atom(poly),
                self.format_lattice(*lattice)
            ),
            D::Sublattice { dom, sublattice } => format!(
                "{} @ {}",
                self.format_dom_atom(dom),
                self.format_lattice(*sublattice)
            ),
            D::Union(a, b) => binary(a, b, "|"),
            D::Intersect(a, b) => binary(a, b, "&"),
            D::Subtract(a, b) => binary(a, b, "\\"),
            D::Translate { dom, shift } => {
                format!("{} + {}", self.format_dom_atom(dom), vector(shift))
            }
            D::ShiftCoset { dom, var, sign } => format!(
                "{} {} {var}",
                self.format_dom_atom(dom),
                if *sign < 0 { "-" } else { "+" }
            ),
            D::Empty(l) => format!("empty({})", self.format_lattice(*l)),
            D::Universe(l) => self.format_lattice(*l),
            D::Presburger { lattice, .. } => {
                format!("{{ ... in {} }}", self.format_lattice(*lattice))
            }
            D::Image { aff, dom } => {
                format!(
                    "{}.image({})",
                    self.format_aff_atom(aff),
                    self.format_dom(dom)
                )
            }
            D::Preimage { aff, dom } => format!(
                "{}.preimage({})",
                self.format_aff_atom(aff),
                self.format_dom(dom)
            ),
            D::Fiber { aff, point } => {
                if let Some(var) = fiber_point_var(point) {
                    format!("{}.fiber({var})", self.format_aff_atom(aff))
                } else {
                    format!(
                        "{}.fiber([{}])",
                        self.format_aff_atom(aff),
                        join(point.iter().map(|a| self.format_param_aff(a)))
                    )
                }
            }
        }
    }
    fn format_aff_atom(&self, a: &crate::AffExpr) -> String {
        self.format_aff(a)
    }
    pub fn format_aff(&self, a: &crate::AffExpr) -> String {
        use crate::AffExpr as A;
        match a {
            A::Ref { id, param_args } => self.reference(
                self.affs
                    .get(id.0)
                    .map_or_else(|| format!("aff#{}", id.0), |d| d.name.clone()),
                param_args,
            ),
            A::Identity(dom) => format!("Aff::id({})", self.format_dom(dom)),
            A::QuasiAffine {
                source,
                target,
                mode,
                ..
            } => {
                let tag = if *mode == crate::AffCoordMode::Ambient {
                    "ambient "
                } else {
                    ""
                };
                format!(
                    "({tag}{} -> {})",
                    self.format_dom(source),
                    self.format_dom(target)
                )
            }
            A::Piecewise { source, target, .. } => {
                format!(
                    "(match {} -> {})",
                    self.format_dom(source),
                    self.format_dom(target)
                )
            }
            A::Then(first, second) => {
                format!(
                    "{}.then({})",
                    self.format_aff_atom(first),
                    self.format_aff(second)
                )
            }
            A::Inverse(inner) => format!("{}.inv()", self.format_aff_atom(inner)),
            A::Restrict { aff, subdomain } => format!(
                "{}.restrict({})",
                self.format_aff_atom(aff),
                self.format_dom(subdomain)
            ),
            A::OntoImage(inner) => format!("{}.onto_image()", self.format_aff_atom(inner)),
            A::WithTarget { aff, target } => format!(
                "{}.with_target({})",
                self.format_aff_atom(aff),
                self.format_dom(target)
            ),
        }
    }
    pub fn format_ty(&self, t: &Ty) -> String {
        match t {
            Ty::Int | Ty::Float | Ty::Complex | Ty::Bool => t.to_string(),
            Ty::VecR { space, .. } => self.format_space(*space),
            Ty::Coset(c) => self.format_coset(*c),
            Ty::CosetTable { coset, elem } => {
                format!("{} => {}", self.format_coset(*coset), self.format_ty(elem))
            }
            Ty::Index(d) => format!("Index<{}>", self.format_dom(d)),
            Ty::Table { dom, elem, layout } => {
                let prefix = match layout {
                    LayoutHint::Affine => String::new(),
                    LayoutHint::Packed => "#[layout(packed)] ".into(),
                    LayoutHint::Coset { sublattice } => {
                        format!("#[layout(coset({}))] ", self.format_lattice(*sublattice))
                    }
                    LayoutHint::Custom { matrix, offset } => format!(
                        "#[layout(custom([{}], {}))] ",
                        join((0..matrix.rows()).map(|i| vector(&matrix.row(i)))),
                        vector(offset)
                    ),
                    LayoutHint::CustomAff(aff) => {
                        format!("#[layout(custom({}))] ", self.format_aff(aff))
                    }
                };
                format!(
                    "{prefix}{} => {}",
                    self.format_dom(dom),
                    self.format_ty(elem)
                )
            }
            Ty::Bandlimited {
                poly,
                lattice,
                window,
            } => format!(
                "Bandlimited<{}, {}, {}>",
                self.format_poly(poly),
                self.format_lattice(*lattice),
                self.format_poly(window)
            ),
            Ty::Tuple(ts) => format!("({})", join(ts.iter().map(|x| self.format_ty(x)))),
        }
    }
}
