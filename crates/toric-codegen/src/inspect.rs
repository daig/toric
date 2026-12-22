//! Human-readable geometry and checked computation plans.
use crate::{CodegenError, CodegenResult, layout, math};
use std::{collections::HashMap, fmt::Write};
use toric_geom::{CosetGroup, DiscreteBrion, Dom, RatMat, RatVec, ehrhart_card};
use toric_ir::{
    AffExpr, AffId, DomExpr, ExplainTarget as Target, Expr, ExprKind, LayoutHint, ParamAff,
    ParamConstraint, ParamDecl, Program, ScheduleHint,
};
use toric_typeck::{
    AnalyticKind, CheckedProgram, TypeckOptions, build_param_context, resolve_aff_expr,
    resolve_dom_expr, resolve_poly_expr,
};

/// Inspect user declarations, optionally selecting a name across all namespaces.
pub fn inspect_program(
    ctx: &isl::Context,
    program: &Program,
    checked: &CheckedProgram,
    item_filter: Option<&str>,
    options: TypeckOptions,
) -> CodegenResult<String> {
    ctx.with_max_operations(options.max_operations, |ctx| {
        let mut targets = Vec::new();
        macro_rules! collect {
            ($field:ident, $variant:ident, $id:ident $(, $prefix:literal)*) => {
                for (i, d) in program.$field.iter().enumerate() {
                    let synthetic = false $(|| d.name.starts_with($prefix))*;
                    if item_filter.map_or(!synthetic, |name| name == d.name) {
                        targets.push(Target::$variant(toric_ir::$id(i)));
                    }
                }
            }
        }
        collect!(spaces, Space, SpaceId, "R^", "__space_");
        collect!(lattices, Lattice, LatticeId, "Z^", "__lattice_");
        collect!(cosets, Coset, CosetId, "__coset_");
        collect!(polys, Poly, PolyId, "__facet_");
        collect!(doms, Dom, DomId);
        collect!(affs, Aff, AffId);
        for f in &program.functions {
            if item_filter.is_none_or(|n| n == f.name) {
                targets.push(Target::Func(f.name.clone()));
            }
        }
        let tests: Vec<_> = checked
            .elaborated
            .tests
            .iter()
            .enumerate()
            .filter_map(|(i, t)| item_filter.is_none_or(|n| n == t.name).then_some(i))
            .collect();
        if let Some(name) = item_filter
            && targets.is_empty()
            && tests.is_empty()
        {
            return Err(unknown(name));
        }
        report(ctx, program, checked, &targets, &tests)
    })
}

/// Inspect explicit explain targets in source order.
pub fn inspect_targets(
    ctx: &isl::Context,
    program: &Program,
    checked: &CheckedProgram,
    targets: &[Target],
    options: TypeckOptions,
) -> CodegenResult<String> {
    ctx.with_max_operations(options.max_operations, |ctx| {
        report(ctx, program, checked, targets, &[])
    })
}
fn unknown(name: &str) -> CodegenError {
    CodegenError::Unsupported(format!("unknown item `{name}`"))
}
fn report(
    ctx: &isl::Context,
    p: &Program,
    checked: &CheckedProgram,
    targets: &[Target],
    tests: &[usize],
) -> CodegenResult<String> {
    let checked = with_test_kernels(ctx, checked)?;
    let checked = checked.as_ref();
    let mut plans = String::new();
    let functions = function_reports(ctx, p, checked, targets, tests, &mut plans)?;
    let mut out = String::new();
    for t in targets {
        if !out.is_empty() {
            out.push('\n');
        }
        macro_rules! def {
            ($field:ident,$id:expr) => {
                p.$field
                    .get($id.0)
                    .ok_or_else(|| unknown(&format!("{t:?}")))?
            };
        }
        match t {
            Target::Space(id) => {
                let d = def!(spaces, id);
                let metric = if d.space.is_euclidean() {
                    "Euclidean".into()
                } else {
                    matrix(&d.space.gram().transpose())
                };
                writeln!(
                    out,
                    "space {}\n  dim: {}\n  metric: {metric}",
                    d.name,
                    d.space.dim()
                )
                .unwrap();
            }
            Target::Lattice(id) => {
                let d = def!(lattices, id);
                let l = &d.lattice;
                let det = l.coord_det()?;
                writeln!(out, "lattice {} (in {})", d.name, p.format_space(d.space)).unwrap();
                writeln!(out, "  basis columns: {}", matrix(l.basis())).unwrap();
                writeln!(out, "  det: {det} ({})", det.to_f64()).unwrap();
                writeln!(out, "  dual basis columns: {}", matrix(l.dual()?.basis())).unwrap();
                if !l.space().is_euclidean() {
                    writeln!(
                        out,
                        "  metric determinant: sqrt({}) ({})",
                        l.det_squared()?,
                        l.det_f64()?
                    )
                    .unwrap();
                }
            }
            Target::Coset(id) => coset(&mut out, p, def!(cosets, id))?,
            Target::Poly(id) => poly(&mut out, ctx, p, def!(polys, id))?,
            Target::Dom(id) => {
                let d = def!(doms, id);
                writeln!(
                    out,
                    "dom {}{} (on {})",
                    d.name,
                    params(p, &d.params, &d.param_constraints),
                    p.format_lattice(d.lattice)
                )
                .unwrap();
                if let Some(layout) = default_layout(p, &d.default_layout) {
                    writeln!(out, "  default_layout: {layout}").unwrap();
                }
                let scope = Scope::new(ctx, &d.params, &d.param_constraints)?;
                let dom = scope.resolve(ctx, p, &d.expr)?;
                let bounded = dom.is_bounded()?;
                writeln!(out, "  bounded: {bounded}").unwrap();
                if bounded {
                    let mut card = ehrhart_card(&dom)?;
                    if dom_mentions_fiber(&d.expr) {
                        card = simplify_fiber_card(card, &scope.context)?;
                    }
                    pieces(&mut out, "  card", &card, &scope.display)?;
                }
            }
            Target::Aff(id) => aff(&mut out, ctx, p, *id)?,
            Target::Func(n) => out.push_str(functions.get(n.as_str()).ok_or_else(|| unknown(n))?),
        }
    }
    if !out.is_empty() && !plans.is_empty() {
        out.push('\n');
    }
    out.push_str(&plans);
    Ok(out)
}
fn default_layout(p: &Program, hint: &LayoutHint) -> Option<String> {
    match hint {
        LayoutHint::Affine => None,
        LayoutHint::Packed => Some("packed".into()),
        LayoutHint::Coset { sublattice } => {
            Some(format!("coset({})", p.format_lattice(*sublattice)))
        }
        LayoutHint::Custom { matrix: m, offset } => Some(format!(
            "custom({}, {})",
            matrix(&m.transpose()),
            vector(offset)
        )),
        LayoutHint::CustomAff(aff) => Some(format!("custom({})", p.format_aff(aff))),
    }
}
fn join(xs: impl Iterator<Item = String>) -> String {
    xs.collect::<Vec<_>>().join(", ")
}
fn vector(v: &RatVec) -> String {
    format!("[{}]", join(v.as_slice().iter().map(ToString::to_string)))
}
fn matrix(m: &RatMat) -> String {
    format!("[{}]", join((0..m.cols()).map(|i| vector(&m.col(i)))))
}
fn params(p: &Program, ps: &[ParamDecl], cs: &[ParamConstraint]) -> String {
    if ps.is_empty() {
        return String::new();
    }
    let mut s = join(ps.iter().map(|x| x.name.clone()));
    if !cs.is_empty() {
        s.push_str(" | ");
        s.push_str(&join(cs.iter().map(|c| p.format_param_constraint(c))));
    }
    format!("[{s}]")
}
fn coset(out: &mut String, p: &Program, d: &toric_ir::CosetDef) -> CodegenResult<()> {
    let g = CosetGroup::new(
        p.lattice(d.superlattice).lattice.clone(),
        p.lattice(d.sublattice).lattice.clone(),
    )?;
    writeln!(
        out,
        "coset {} = {} / {}\n  order: {}\n  HNF diagonal: {:?}",
        d.name,
        p.format_lattice(d.superlattice),
        p.format_lattice(d.sublattice),
        g.order(),
        g.radices()?
    )
    .unwrap();
    let mut reps = Vec::new();
    for i in 0..g.len_usize().unwrap_or(8).min(8) {
        let k = RatVec::from_ints(&g.coords_of_rank(i)?);
        reps.push(vector(&g.superlattice().to_ambient_coords(&k)?));
    }
    if g.len_usize().is_none_or(|n| n > 8) {
        reps.push(format!("… +{} more", g.order() - 8));
    }
    writeln!(out, "  canonical representatives: [{}]", reps.join(", ")).unwrap();
    Ok(())
}
fn poly(
    out: &mut String,
    ctx: &isl::Context,
    p: &Program,
    d: &toric_ir::PolyDef,
) -> CodegenResult<()> {
    writeln!(
        out,
        "poly {}{} (in {})",
        d.name,
        params(p, &d.params, &d.param_constraints),
        p.format_space(d.space)
    )
    .unwrap();
    if !d.params.is_empty() {
        writeln!(out, "  parametric template: {}", p.format_poly(&d.expr)).unwrap();
        return Ok(());
    }
    let nnc = resolve_poly_expr(ctx, p, &d.expr, &[], &build_param_context(ctx, &[], &[])?)?;
    let k = nnc.intrinsic_dim()?;
    let bounded = nnc.is_bounded()?;
    writeln!(out, "  intrinsic dim: {k}\n  bounded: {bounded}").unwrap();
    if bounded {
        writeln!(out, "  vol: {}", nnc.volume_squared()?.to_f64().sqrt()).unwrap();
        if usize::try_from(k).is_ok_and(|n| n < nnc.dim()) {
            writeln!(out, "  hausdorff_vol: {}", nnc.hausdorff_volume()?).unwrap();
        }
        if nnc.dim() <= 6 {
            let (vertices, facets) = face_counts(&nnc, k)?;
            writeln!(out, "  vertices: {vertices}, facets: {facets}").unwrap();
        }
    }
    Ok(())
}
fn coord_names(dim: usize, params: &[String]) -> Vec<String> {
    if dim <= 3 && !params.iter().any(|x| matches!(x.as_str(), "i" | "j" | "k")) {
        ["i", "j", "k"][..dim].iter().map(|x| (*x).into()).collect()
    } else {
        layout::fresh_names("k", dim, params)
    }
}

fn aff(out: &mut String, ctx: &isl::Context, p: &Program, id: AffId) -> CodegenResult<()> {
    let d = p
        .affs
        .get(id.0)
        .ok_or_else(|| unknown(&format!("Aff({id:?})")))?;
    let scope = Scope::new(ctx, &d.params, &d.param_constraints)?;
    let reference = AffExpr::Ref {
        id,
        param_args: scope.names.iter().map(ParamAff::var).collect(),
    };
    let m = resolve_aff_expr(ctx, p, &reference, &scope.names, &scope.context)?;
    writeln!(
        out,
        "aff {}{}: {} -> {}",
        d.name,
        params(p, &d.params, &d.param_constraints),
        p.format_dom(&d.source),
        p.format_dom(&d.target)
    )
    .unwrap();
    let inj = m.is_injective()?;
    let surj = m.is_surjective()?;
    writeln!(
        out,
        "  injective: {inj}, surjective: {surj}, bijective: {}",
        inj && surj
    )
    .unwrap();
    let names = &scope.names;
    let coords = coord_names(m.source().dim(), names);
    let map = m.as_pw_multi_aff()?;
    writeln!(out, "  lattice coordinates [{}]:", coords.join(", ")).unwrap();
    if map.plain_is_empty() {
        writeln!(out, "    empty source").unwrap();
    }
    for (set, tuple) in map.pieces() {
        let guard = math::predicate(&set, names.len(), coords.len())?
            .simplify()
            .display_math(names, &coords);
        let mut outputs = Vec::with_capacity(m.target().dim());
        for j in 0..m.target().dim() {
            let expr = math::integer_affine(tuple.at(j), names.len(), coords.len())?;
            outputs.push(expr.simplify().display_math(names, &coords));
        }
        writeln!(out, "    when {guard} => [{}]", outputs.join(", ")).unwrap();
    }
    Ok(())
}

fn pieces(
    out: &mut String,
    label: &str,
    q: &isl::PwQPolynomial,
    names: &[String],
) -> CodegenResult<()> {
    let rows = math::qpolynomial_pieces_math(q, names, &[])?;
    match rows.as_slice() {
        [] => writeln!(out, "{label}: 0").unwrap(),
        [(None, v)] => writeln!(out, "{label}: {v}").unwrap(),
        _ => {
            writeln!(out, "{label}:").unwrap();
            let indent = label.len() - label.trim_start().len() + 2;
            for (guard, v) in rows {
                writeln!(
                    out,
                    "{:indent$}when {} => {v}",
                    "",
                    guard.as_deref().unwrap_or("true")
                )
                .unwrap();
            }
        }
    }
    Ok(())
}

// A boundary chamber may specialize the interior formula (e.g. N = 1).
// Drop guards only after proving equality over the whole declared context,
// including parameters where an empty fiber has no explicit piece.
fn simplify_fiber_card(
    card: isl::PwQPolynomial,
    context: &isl::Set,
) -> CodegenResult<isl::PwQPolynomial> {
    if let Some((_, q)) = card.pieces().max_by_key(|(_, q)| !q.is_cst()) {
        let candidate = isl::PwQPolynomial::from_qpolynomial(q);
        if candidate
            .clone()
            .sub(&card)?
            .intersect_params(context)?
            .is_zero()
        {
            return Ok(candidate);
        }
    }
    Ok(card)
}

fn dom_mentions_fiber(dom: &DomExpr) -> bool {
    use DomExpr as D;
    match dom {
        D::Fiber { .. } => true,
        D::Intersect(a, b) | D::Union(a, b) | D::Subtract(a, b) => {
            dom_mentions_fiber(a) || dom_mentions_fiber(b)
        }
        D::Sublattice { dom, .. } | D::ShiftCoset { dom, .. } | D::Translate { dom, .. } => {
            dom_mentions_fiber(dom)
        }
        D::Image { aff, dom } | D::Preimage { aff, dom } => {
            dom_mentions_fiber(dom) || aff_mentions_fiber(aff)
        }
        D::Ref { .. }
        | D::Presburger { .. }
        | D::PolyAtLattice { .. }
        | D::Empty(_)
        | D::Universe(_) => false,
    }
}

fn aff_mentions_fiber(aff: &AffExpr) -> bool {
    use AffExpr as A;
    match aff {
        A::Ref { .. } => false,
        A::Identity(dom) => dom_mentions_fiber(dom),
        A::QuasiAffine { source, target, .. } => {
            dom_mentions_fiber(source) || dom_mentions_fiber(target)
        }
        A::Piecewise {
            source,
            target,
            arms,
        } => {
            dom_mentions_fiber(source)
                || dom_mentions_fiber(target)
                || arms
                    .iter()
                    .any(|(d, a)| dom_mentions_fiber(d) || aff_mentions_fiber(a))
        }
        A::Then(a, b) => aff_mentions_fiber(a) || aff_mentions_fiber(b),
        A::Inverse(a) | A::OntoImage(a) => aff_mentions_fiber(a),
        A::Restrict {
            aff,
            subdomain: dom,
        }
        | A::WithTarget { aff, target: dom } => aff_mentions_fiber(aff) || dom_mentions_fiber(dom),
    }
}

fn clean_index_name(index: &str) -> &str {
    index.strip_prefix("__toric_").unwrap_or(index)
}

struct Scope {
    names: Vec<String>,
    display: Vec<String>,
    context: isl::Set,
}
impl Scope {
    fn new(ctx: &isl::Context, ps: &[ParamDecl], cs: &[ParamConstraint]) -> CodegenResult<Self> {
        let names = ps.iter().map(|p| p.name.clone()).collect::<Vec<_>>();
        let context = build_param_context(ctx, &names, cs)?;
        Ok(Self {
            display: names.clone(),
            names,
            context,
        })
    }
    fn with_context(&self, context: isl::Set) -> Self {
        Self {
            names: self.names.clone(),
            display: self.display.clone(),
            context,
        }
    }
    fn with_index(&self, index: &str, dom: &Dom, params: &[String]) -> CodegenResult<Self> {
        let context =
            toric_typeck::extend_index_param_context(&self.context, &self.names, dom, params)?;
        let mut inner = self.with_context(context);
        inner.names.extend_from_slice(params);
        let index = clean_index_name(index);
        inner
            .display
            .extend((0..params.len()).map(|axis| format!("{index}.{axis}")));
        Ok(inner)
    }
    fn resolve(&self, ctx: &isl::Context, p: &Program, d: &DomExpr) -> CodegenResult<Dom> {
        Ok(resolve_dom_expr(ctx, p, d, &self.names, &self.context)?)
    }
}

// Analyses are global to the elaborated program. A missing scope consumes
// analysis slots without resolving geometry for an unselected function.
struct Walker<'a> {
    ctx: &'a isl::Context,
    checked: &'a CheckedProgram,
    out: String,
    fourier: usize,
    analytic: usize,
    rec: usize,
    extra_kernels: Option<Vec<toric_geom::PolyFourier>>,
}
fn missing() -> CodegenError {
    CodegenError::Internal("checked analyses do not match elaborated program".into())
}
// Some checkers leave test bodies untouched. Complete only the missing
// constant Fourier kernels in test order, keeping the caller's analyses intact.
pub(crate) fn with_test_kernels<'a>(
    ctx: &isl::Context,
    checked: &'a CheckedProgram,
) -> CodegenResult<std::borrow::Cow<'a, CheckedProgram>> {
    use std::borrow::Cow;
    if checked.elaborated.tests.is_empty() {
        return Ok(Cow::Borrowed(checked));
    }
    let mut walker = Walker::new(ctx, checked);
    for f in &checked.elaborated.functions {
        walker.walk(&f.body, None)?;
    }
    if walker.fourier != checked.compiled_fourier.len() {
        return Ok(Cow::Borrowed(checked));
    }
    walker.extra_kernels = Some(Vec::new());
    for test in &checked.elaborated.tests {
        walker.walk(&test.body, None)?;
    }
    let mut result = Cow::Borrowed(checked);
    if let Some(extra) = walker.extra_kernels
        && !extra.is_empty()
    {
        let updated = result.to_mut();
        updated.fourier_kernels += extra.len();
        updated.compiled_fourier.extend(extra);
    }
    Ok(result)
}

impl<'a> Walker<'a> {
    fn new(ctx: &'a isl::Context, checked: &'a CheckedProgram) -> Self {
        Self {
            ctx,
            checked,
            out: String::new(),
            fourier: 0,
            analytic: 0,
            rec: 0,
            extra_kernels: None,
        }
    }

    fn walk(&mut self, e: &Expr, s: Option<&Scope>) -> CodegenResult<()> {
        use ExprKind as E;
        match &e.kind {
            E::LetParam { name, value, body } => {
                self.walk(value, s)?;
                if let Some(s) = s {
                    let context = toric_typeck::extend_param_context(&s.context, name)?;
                    let mut inner = s.with_context(context);
                    inner.names.push(name.clone());
                    inner.display.push(name.clone());
                    self.walk(body, Some(&inner))?;
                } else {
                    self.walk(body, None)?;
                }
            }
            E::WithIndexParams {
                index,
                dom,
                param_names,
                body,
            } => {
                let Some(s) = s else {
                    return self.walk(body, None);
                };
                let resolved = s.resolve(self.ctx, &self.checked.elaborated, dom)?;
                let inner = s.with_index(index, &resolved, param_names)?;
                self.walk(body, Some(&inner))?;
            }
            E::If {
                cond,
                then_br,
                else_br,
            } => {
                self.walk(cond, s)?;
                if let Some(s) = s {
                    let (yes, no) =
                        toric_typeck::refine_param_condition(self.ctx, &s.names, &s.context, cond)?;
                    self.walk(then_br, Some(&s.with_context(yes)))?;
                    self.walk(else_br, Some(&s.with_context(no)))?;
                } else {
                    self.walk(then_br, None)?;
                    self.walk(else_br, None)?;
                }
            }
            E::TableFor {
                dom, layout, body, ..
            } => {
                self.table(s, dom, layout)?;
                self.walk(body, s)?;
            }
            E::TableMatch {
                dom, layout, arms, ..
            } => {
                self.table(s, dom, layout)?;
                for (_, arm) in arms {
                    self.walk(arm, s)?;
                }
            }
            E::RecTable {
                dom,
                layout,
                arms,
                name,
                schedule_hint,
                ..
            } => {
                self.table(s, dom, layout)?;
                for (_, arm) in arms {
                    self.walk(arm, s)?;
                }
                if s.is_some() {
                    self.schedule(name, schedule_hint.as_ref())?;
                }
                self.rec += 1;
            }
            E::Card(dom) if dom_mentions_fiber(dom) => self.fiber_card(s, dom)?,
            E::ClosedSum { dom, .. } => self.closed(s, dom)?,
            E::FourierEval { arg, inverse, poly }
            | E::HausdorffFourierEval { arg, inverse, poly } => {
                self.walk(arg, s)?;
                let hausdorff = matches!(e.kind, E::HausdorffFourierEval { .. });
                self.kernel(poly, *inverse, hausdorff, s.is_some())?;
                self.fourier += 1;
            }
            _ => self.children(e, s)?,
        }
        Ok(())
    }
    fn fiber_card(&mut self, s: Option<&Scope>, dom: &DomExpr) -> CodegenResult<()> {
        let Some(s) = s else { return Ok(()) };
        let p = &self.checked.elaborated;
        let resolved = s.resolve(self.ctx, p, dom)?;
        writeln!(self.out, "  - card {}", p.format_dom(dom)).unwrap();
        pieces(
            &mut self.out,
            "    card",
            &ehrhart_card(&resolved)?,
            &s.display,
        )
    }
    fn kernel(
        &mut self,
        poly: &toric_ir::PolyExpr,
        inverse: bool,
        hausdorff: bool,
        active: bool,
    ) -> CodegenResult<()> {
        if let Some(extra) = &mut self.extra_kernels {
            let context = build_param_context(self.ctx, &[], &[])?;
            let resolved =
                resolve_poly_expr(self.ctx, &self.checked.elaborated, poly, &[], &context)?;
            extra.push(if hausdorff {
                toric_geom::PolyFourier::compile_hausdorff(&resolved)?
            } else {
                toric_geom::PolyFourier::compile(&resolved)?
            });
        }
        if active {
            let k = self
                .checked
                .compiled_fourier
                .get(self.fourier)
                .ok_or_else(missing)?;
            let poly = self.checked.elaborated.format_poly(poly);
            writeln!(
                self.out,
                "  - fourier kernel (inverse: {inverse}, hausdorff: {hausdorff})"
            )
            .unwrap();
            writeln!(self.out, "    poly: {poly}").unwrap();
            writeln!(self.out, "    simplices: {}", k.simplices().len()).unwrap();
            writeln!(self.out, "    base_volume: {}", k.volume()).unwrap();
        }
        Ok(())
    }

    fn children(&mut self, e: &Expr, s: Option<&Scope>) -> CodegenResult<()> {
        use ExprKind as E;
        match &e.kind {
            E::VecLit { elements: xs, .. } | E::Tuple(xs) | E::Call { args: xs, .. } => {
                for x in xs {
                    self.walk(x, s)?;
                }
            }
            E::Binary(_, a, b)
            | E::Assert(toric_ir::AssertKind::Eq(a, b))
            | E::Let {
                value: a, body: b, ..
            }
            | E::CosetCharacter {
                primal: a, dual: b, ..
            }
            | E::CosetIndex { table: a, index: b }
            | E::BandlimitedEval { field: a, point: b }
            | E::BandlimitedScale {
                scalar: a,
                field: b,
            }
            | E::BandlimitedAdd { lhs: a, rhs: b, .. }
            | E::BandlimitedInner { lhs: a, rhs: b }
            | E::BandlimitedMulResample { lhs: a, rhs: b, .. } => {
                self.walk(a, s)?;
                self.walk(b, s)?;
            }
            E::Unary(_, a)
            | E::TupleField(a, _)
            | E::VecCoord { vec: a, .. }
            | E::Assert(toric_ir::AssertKind::Bool(a))
            | E::CosetToVecR(a)
            | E::Index { table: a, .. }
            | E::AffIndex { table: a, .. }
            | E::Pullback { table: a, .. }
            | E::PushAdd { table: a, .. }
            | E::CosetFor { body: a, .. }
            | E::CosetRuntimeSum { body: a, .. }
            | E::Sum { body: a, .. }
            | E::BandlimitedSamples(a)
            | E::BandlimitedMake { samples: a, .. }
            | E::BandlimitedResample { field: a, .. }
            | E::BandlimitedModulate { field: a, .. } => self.walk(a, s)?,
            E::Assert(toric_ir::AssertKind::Near { lhs, rhs, tol }) => {
                self.walk(lhs, s)?;
                self.walk(rhs, s)?;
                self.walk(tol, s)?;
            }
            _ => (),
        }
        Ok(())
    }
    fn schedule(&mut self, name: &str, hint: Option<&ScheduleHint>) -> CodegenResult<()> {
        let (expected, schedule) = self
            .checked
            .rec_schedules
            .get(self.rec)
            .ok_or_else(missing)?;
        if expected != name {
            return Err(missing());
        }
        writeln!(
            self.out,
            "  - recurrence {name}\n    schedule: {}",
            schedule.map()?.to_str()?
        )
        .unwrap();
        let mut bands = Vec::new();
        let mut band = schedule.at([0]);
        while band.kind() == isl::ScheduleNodeKind::Band {
            let coincident = (0..band.band_n_member())
                .map(|i| band.band_member_is_coincident(i))
                .collect::<Vec<_>>();
            bands.push((coincident, band.band_is_permutable()));
            band = band.first_child();
        }
        match bands.as_slice() {
            [] => (),
            [(coincident, permutable)] => {
                writeln!(
                    self.out,
                    "    coincident: {coincident:?}, permutable: {permutable}"
                )
                .unwrap();
            }
            [(tile, _), (point, _)] => {
                writeln!(
                    self.out,
                    "    tile_coincident: {tile:?}, point_coincident: {point:?}"
                )
                .unwrap();
            }
            _ => {
                let flags = bands.iter().map(|(c, _)| c).collect::<Vec<_>>();
                writeln!(self.out, "    bands_coincident: {flags:?}").unwrap();
            }
        }
        if let Some(h) = hint {
            let format_tile =
                |sizes: &[usize]| format!("tile({})", join(sizes.iter().map(ToString::to_string)));
            let text = match h {
                ScheduleHint::Tile(sizes) => format_tile(sizes),
                ScheduleHint::Affine(m) => format!("affine({})", matrix(&m.transpose())),
                ScheduleHint::Morph { aff, tile } => {
                    let mut text = format!("schedule({})", self.checked.elaborated.format_aff(aff));
                    if let Some(sizes) = tile {
                        write!(text, ", {}", format_tile(sizes)).unwrap();
                    }
                    text
                }
            };
            writeln!(self.out, "    schedule_hint: {text}").unwrap();
        }
        Ok(())
    }
    fn table(&mut self, s: Option<&Scope>, expr: &DomExpr, hint: &LayoutHint) -> CodegenResult<()> {
        let Some(s) = s else { return Ok(()) };
        let p = &self.checked.elaborated;
        let dom = s.resolve(self.ctx, p, expr)?;
        let storage = match hint {
            LayoutHint::CustomAff(aff) => {
                let m = resolve_aff_expr(self.ctx, p, aff, &s.names, &s.context)?;
                layout::plan_morphism_layout(&dom, &m)?
            }
            LayoutHint::Coset { sublattice } => layout::plan_layout_with_sublattice(
                &dom,
                hint,
                Some(&p.lattice(*sublattice).lattice),
            )?,
            _ => layout::plan_layout(&dom, hint)?,
        };
        let n = storage.num_buffers();
        let suffix = if n == 1 { "" } else { "s" };
        let out = &mut self.out;
        writeln!(
            out,
            "  - table {}: {:?}, {n} buffer{suffix}",
            p.format_dom(expr),
            storage.strategy
        )
        .unwrap();
        if let LayoutHint::CustomAff(aff) = hint {
            writeln!(out, "    layout_morphism: {}", p.format_aff(aff)).unwrap();
        }
        let card = ehrhart_card(&dom)?;
        pieces(out, "    card", &card, &s.display)?;
        let count = math::integer_polynomial(&card, s.names.len(), 0, None)?;
        let alloc = crate::IntegerExpr::Add(
            storage
                .buffers
                .iter()
                .map(|(size, _)| size.clone())
                .collect(),
        )
        .simplify();
        if count == alloc || storage.strategy == layout::LayoutStrategy::PackedEhrhart {
            writeln!(out, "    density: 100% dense").unwrap();
        } else if s.names.is_empty()
            && let size = storage.alloc_size(&[])?
            && size > 0
        {
            let percent = 100.0 * count.evaluate(&[], &[])? as f64 / size as f64;
            writeln!(out, "    density: {percent:.2}% dense").unwrap();
        } else {
            writeln!(out, "    density: card / total allocation").unwrap();
        }
        let coords = coord_names(dom.dim(), &s.display);
        if storage.split.is_some() {
            writeln!(out, "    indices use sublattice coordinates").unwrap();
        }
        for (b, (size, index)) in storage.buffers.into_iter().enumerate() {
            writeln!(
                out,
                "    buffer {b} alloc: {}\n      index({}): {}",
                size.simplify().display_math(&s.display, &[]),
                coords.join(", "),
                index.simplify().display_math(&s.display, &coords)
            )
            .unwrap();
        }
        Ok(())
    }
    fn closed(&mut self, s: Option<&Scope>, expr: &DomExpr) -> CodegenResult<()> {
        let info = self
            .checked
            .closed_sums
            .get(self.analytic)
            .ok_or_else(missing)?;
        self.analytic += 1;
        let p = &self.checked.elaborated;
        if s.is_some() {
            writeln!(self.out, "  - closed_sum {}", p.format_dom(expr)).unwrap();
        }
        match &info.kind {
            AnalyticKind::Polynomial(weight) => {
                let Some(s) = s else { return Ok(()) };
                let dom = s.resolve(self.ctx, p, expr)?;
                let mut names = s.names.clone();
                let mut display = s.display.clone();
                for (runtime, formal) in &info.scalar_parameters {
                    names.push(formal.clone());
                    display.push(runtime.clone());
                }
                writeln!(self.out, "    mode: polynomial").unwrap();
                let mut sums = Vec::new();
                for (set, q) in weight.pieces() {
                    let symbolic =
                        Dom::from_lattice_coords(dom.lattice().clone(), names.clone(), set)?;
                    sums.push(DiscreteBrion::compile(&symbolic)?.polynomial_sum(&q)?);
                }
                if sums.is_empty() {
                    writeln!(self.out, "    sum: 0").unwrap();
                }
                for (i, sum) in sums.iter().enumerate() {
                    pieces(
                        &mut self.out,
                        if i == 0 { "    sum" } else { "    plus" },
                        sum,
                        &display,
                    )?;
                }
            }
            AnalyticKind::Oscillatory(plan) => {
                if let Some(s) = s {
                    let dom = s.resolve(self.ctx, p, expr)?;
                    let brion = DiscreteBrion::compile(&dom)?;
                    let cones: usize = brion.chambers().iter().map(|c| c.cones.len()).sum();
                    let degree = plan
                        .terms
                        .iter()
                        .map(|t| t.powers.iter().sum::<usize>())
                        .max()
                        .unwrap_or(0);
                    writeln!(self.out, "    mode: oscillatory Brion").unwrap();
                    writeln!(self.out, "    terms: {}", plan.terms.len()).unwrap();
                    writeln!(self.out, "    max_degree: {degree}").unwrap();
                    writeln!(self.out, "    hoisted_invariants: {}", plan.hoisted.len()).unwrap();
                    writeln!(self.out, "    chambers: {}", brion.chambers().len()).unwrap();
                    writeln!(self.out, "    cones: {cones}").unwrap();
                }
                for (_, value, _) in &plan.hoisted {
                    self.walk(value, s)?;
                }
                for term in &plan.terms {
                    self.walk(&term.coeff, s)?;
                    if let Some(phase) = &term.phase {
                        self.walk(phase, s)?;
                    }
                }
            }
        }
        Ok(())
    }
}

fn function_reports<'a>(
    ctx: &isl::Context,
    p: &Program,
    checked: &'a CheckedProgram,
    targets: &[Target],
    tests: &[usize],
    plans: &mut String,
) -> CodegenResult<HashMap<&'a str, String>> {
    let mut functions = HashMap::new();
    if !tests.is_empty() || targets.iter().any(|t| matches!(t, Target::Func(_))) {
        let mut walker = Walker::new(ctx, checked);
        for f in &checked.elaborated.functions {
            let active = targets
                .iter()
                .any(|t| matches!(t, Target::Func(n) if *n == f.name));
            let scope = if active {
                let def = p.function(&f.name).ok_or_else(|| unknown(&f.name))?;
                let args = join(
                    def.args
                        .iter()
                        .map(|a| format!("{}: {}", a.name, p.format_ty(&a.ty))),
                );
                writeln!(
                    walker.out,
                    "fn {}{}({args}) -> {}",
                    f.name,
                    params(p, &def.params, &def.param_constraints),
                    p.format_ty(&def.ret_ty)
                )
                .unwrap();
                Some(Scope::new(ctx, &f.params, &f.param_constraints)?)
            } else {
                None
            };
            walker.walk(&f.body, scope.as_ref())?;
            if active {
                functions.insert(f.name.as_str(), std::mem::take(&mut walker.out));
            }
        }
        for (index, test) in checked.elaborated.tests.iter().enumerate() {
            let scope = tests
                .binary_search(&index)
                .is_ok()
                .then(|| Scope::new(ctx, &[], &[]))
                .transpose()?;
            walker.walk(&test.body, scope.as_ref())?;
            if !walker.out.is_empty() {
                if !plans.is_empty() {
                    plans.push('\n');
                }
                writeln!(plans, "test {:?}", test.name).unwrap();
                plans.push_str(&walker.out);
                walker.out.clear();
            }
        }
    }
    Ok(functions)
}

fn face_counts(poly: &toric_geom::NncPoly, k: isize) -> CodegenResult<(usize, usize)> {
    let n = poly.vertices()?.len();
    if k < 1 {
        return Ok((n, 0));
    }
    Ok((n, poly.oriented_facets()?.len()))
}
