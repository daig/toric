use crate::geometry::{Resolver, build_param_context, invalid, prefix, sample_parameters, unknown};
use crate::{AnalyticKind, AnalyticSumInfo, CheckedProgram, Result, TypeError, TypeErrorKind as K};
use isl::{
    Context, Map, MapDim, Schedule, ScheduleConstraints, ScheduleNodeKind, Set, SetDim, UnionMap,
    UnionSet,
};
use std::collections::HashMap;
use std::fmt::Write;
use toric_geom::{BijectivityFailure, CoverageError, Dom, Morphism, Rat, RatMat, RatVec};
use toric_ir::analytic::{OscillatoryPlan, domain_lattice, normalize_oscillatory};
use toric_ir::{
    AffExpr, AffId, AssertKind, BinaryOp, CosetId, DomExpr, Expr, ExprKind, GeoPredicate,
    IndexExpr, LayoutHint, ParamAff, PolyExpr, Program, ScheduleHint, SpaceId, Span, Ty, UnaryOp,
    format_fiber_param,
};

fn math_names(prefix: &str, n: usize, reserved: &[String]) -> Vec<String> {
    (0..n)
        .map(|i| {
            let mut name = format!("{prefix}{i}");
            while reserved.contains(&name) {
                name.push('_');
            }
            name
        })
        .collect()
}
fn duplicates<'a>(
    errors: &mut Vec<TypeError>,
    kind: &str,
    items: impl Iterator<Item = (&'a String, Span)>,
) {
    let mut seen = std::collections::HashSet::new();
    for (name, span) in items {
        if !seen.insert(name) {
            errors.push(TypeError::new(
                span,
                K::InvalidOperation(format!("duplicate {kind} name `{name}`")),
            ));
        }
    }
}

fn validate_names(p: &Program) -> Vec<TypeError> {
    let mut errors = Vec::new();
    duplicates(
        &mut errors,
        "coset",
        p.cosets.iter().map(|d| (&d.name, d.span)),
    );
    duplicates(
        &mut errors,
        "space",
        p.spaces.iter().map(|d| (&d.name, d.span)),
    );
    duplicates(
        &mut errors,
        "lattice",
        p.lattices.iter().map(|d| (&d.name, d.span)),
    );
    duplicates(
        &mut errors,
        "poly",
        p.polys.iter().map(|d| (&d.name, d.span)),
    );
    duplicates(&mut errors, "dom", p.doms.iter().map(|d| (&d.name, d.span)));
    duplicates(&mut errors, "aff", p.affs.iter().map(|d| (&d.name, d.span)));
    duplicates(
        &mut errors,
        "function",
        p.functions.iter().map(|d| (&d.name, d.span)),
    );
    let mut tests = std::collections::HashSet::new();
    for test in &p.tests {
        if !tests.insert(&test.name) {
            errors.push(TypeError::new(
                test.span,
                K::InvalidOperation(format!("duplicate test `{}`", test.name)),
            ));
        }
    }
    for params in p
        .polys
        .iter()
        .map(|d| &d.params)
        .chain(p.doms.iter().map(|d| &d.params))
        .chain(p.affs.iter().map(|d| &d.params))
        .chain(p.param_static_asserts.iter().map(|a| &a.params))
        .chain(p.functions.iter().map(|f| &f.params))
    {
        duplicates(
            &mut errors,
            "parameter",
            params.iter().map(|d| (&d.name, d.span)),
        );
    }
    for f in &p.functions {
        duplicates(
            &mut errors,
            "argument",
            f.args.iter().map(|d| (&d.name, d.span)),
        );
    }
    errors
}

fn param_names(params: &[toric_ir::ParamDecl]) -> Vec<String> {
    params.iter().map(|p| p.name.clone()).collect()
}

fn check_definitions(
    ctx: &Context,
    p: &Program,
    primitives: &std::cell::RefCell<crate::geometry::Primitives>,
    errors: &mut Vec<TypeError>,
) {
    for definition in &p.polys {
        let result: Result<()> = (|| {
            let names = param_names(&definition.params);
            let context = build_param_context(ctx, &names, &definition.param_constraints)?;
            let mut r = Resolver::new(ctx, p, &names, &context, primitives);
            r.enforce_unconstrained_dilation =
                names.is_empty() || !definition.param_constraints.is_empty();
            if r.poly(&definition.expr)?.space() != &r.space(definition.space)? {
                return Err(invalid("polytope definition ambient space mismatch"));
            }
            Ok(())
        })();
        if let Err(mut error) = result {
            error.span = definition.span;
            errors.push(error);
        }
    }
    for definition in &p.doms {
        let result: Result<()> = (|| {
            let names = param_names(&definition.params);
            let context = build_param_context(ctx, &names, &definition.param_constraints)?;
            let mut r = Resolver::new(ctx, p, &names, &context, primitives);
            r.enforce_unconstrained_dilation =
                names.is_empty() || !definition.param_constraints.is_empty();
            let dom = r.dom(&definition.expr)?;
            if dom.lattice() != r.lattice(definition.lattice)? {
                return Err(invalid("domain definition lattice mismatch"));
            }
            Checker::new(r, &mut CheckedProgram::default()).layout(&dom, &definition.default_layout)
        })();
        if let Err(mut error) = result {
            error.span = definition.span;
            errors.push(error);
        }
    }
    for (i, def) in p.affs.iter().enumerate() {
        let names = param_names(&def.params);
        let result = build_param_context(ctx, &names, &def.param_constraints).and_then(|context| {
            Resolver::new(ctx, p, &names, &context, primitives).morphism(&AffExpr::Ref {
                id: AffId(i),
                param_args: names.iter().map(toric_ir::ParamAff::var).collect(),
            })
        });
        if let Err(error) = result {
            errors.push(error.with_default_span(def.span));
        }
    }
}

pub(crate) fn check(
    ctx: &Context,
    p: &Program,
) -> std::result::Result<CheckedProgram, Vec<TypeError>> {
    let mut errors = validate_names(p);
    if !errors.is_empty() {
        return Err(errors);
    }
    let mut out = CheckedProgram::default();
    let mut elaborated = p.clone();
    let primitives = std::cell::RefCell::default();
    let empty = build_param_context(ctx, &[], &[]).map_err(|e| vec![e])?;
    let checker = Checker::new(Resolver::new(ctx, p, &[], &empty, &primitives), &mut out);
    for lattice in &p.lattices {
        match checker.r.space(lattice.space) {
            Ok(space) if &space == lattice.lattice.space() => {}
            Ok(_) => errors.push(TypeError::new(
                lattice.span,
                K::GeoError("lattice ambient space mismatch".into()),
            )),
            Err(mut error) => {
                error.span = lattice.span;
                errors.push(error);
            }
        }
    }
    for (i, coset) in p.cosets.iter().enumerate() {
        if let Err(mut error) = checker.r.coset(CosetId(i)).and_then(|g| Ok(g.radices()?)) {
            error.span = coset.span;
            errors.push(error);
        }
    }
    check_definitions(ctx, p, &primitives, &mut errors);
    for pred in &p.static_asserts {
        if let Err(e) = checker.predicate(pred) {
            errors.push(e);
        }
    }
    for assertion in &p.param_static_asserts {
        let result: Result<()> = (|| {
            let names = param_names(&assertion.params);
            let mut context = build_param_context(ctx, &names, &assertion.param_constraints)?;
            if assertion.param_constraints.is_empty() {
                context = Resolver::new(ctx, p, &names, &context, &primitives)
                    .inferred_context(&assertion.predicate)?;
            }
            Checker::new(
                Resolver::new(ctx, p, &names, &context, &primitives),
                &mut out,
            )
            .predicate(&assertion.predicate)
        })();
        if let Err(mut error) = result {
            if error.span == Span::default() {
                error.span = assertion.span;
            }
            errors.push(error);
        }
    }
    for f in &mut elaborated.functions {
        let names = param_names(&f.params);
        let result: Result<()> = (|| {
            let params = build_param_context(ctx, &names, &f.param_constraints)?;
            let mut c = Checker::new(
                Resolver::new(ctx, p, &names, &params, &primitives),
                &mut out,
            );
            c.check_function(f)
        })();
        if let Err(mut e) = result {
            if e.span == Span::default() {
                e.span = f.span;
            }
            errors.push(e);
        }
    }
    for test in &mut elaborated.tests {
        let result: Result<()> = (|| {
            let params = build_param_context(ctx, &[], &[])?;
            let mut c = Checker::new(Resolver::new(ctx, p, &[], &params, &primitives), &mut out);
            let body = c.expr(&mut test.body)?;
            c.coerce(&mut test.body, &body, &Ty::Tuple(Vec::new()))
        })();
        if let Err(mut error) = result {
            if error.span == Span::default() {
                error.span = test.span;
            }
            errors.push(error);
        }
    }
    if errors.is_empty() {
        out.elaborated = elaborated;
        Ok(out)
    } else {
        Err(errors)
    }
}
type IndexBlocks = Vec<std::ops::Range<usize>>;
struct Rec {
    name: String,
    consumer: usize,
    n_params: usize,
    deps: Vec<Map>,
}

fn sample_coords(point: &isl::Point, start: usize, dim: usize) -> String {
    let coords = (start..start + dim)
        .map(|i| point.coordinate(SetDim::Set, i).to_string())
        .collect::<Vec<_>>();
    format!("[{}]", coords.join(", "))
}

fn logical_pairs(schedule: &Map, times: &Map) -> Result<Map> {
    Ok(schedule
        .clone()
        .apply_range(times)?
        .apply_range(schedule.clone().reverse())?)
}

fn scheduled_pairs(schedule: &Map, dep: &Map) -> Result<Map> {
    Ok(schedule
        .clone()
        .reverse()
        .apply_range(dep)?
        .apply_range(schedule)?)
}

fn strictly_causal(delta: &Map) -> Result<bool> {
    Ok(delta.is_subset(Map::lex_lt(delta.map_space().range())?)?)
}

impl Rec {
    fn fail(&self, message: impl Into<String>) -> TypeError {
        K::RecurrenceCycle {
            table: self.name.clone(),
            message: message.into(),
        }
        .into()
    }

    fn schedule_error(&self, error: &isl::ScheduleError) -> TypeError {
        match error {
            isl::ScheduleError::Limit(limit) => (*limit).into(),
            _ => self.fail(error.to_string()),
        }
    }

    fn dependencies(&self, d: &Dom) -> Result<Map> {
        let identity = d.raw_coords().clone().flatten_map()?;
        let mut dep = Map::empty(identity.map_space());
        for edge in &self.deps {
            dep = dep.union(edge)?;
        }
        if !dep.clone().intersect(&identity)?.is_empty()? {
            return Err(self.fail("self dependence"));
        }
        let (closure, exact) = dep.clone().transitive_closure()?;
        if exact && !closure.intersect(&identity)?.is_empty()? {
            return Err(self.fail("cyclic dependence"));
        }
        Ok(dep)
    }

    fn schedule_map(&self, schedule: &Schedule) -> Result<Map> {
        schedule
            .map()
            .map_err(|e| self.schedule_error(&e))?
            .entries()
            .next()
            .ok_or_else(|| self.fail("empty schedule"))
    }

    fn auto_schedule(&self, d: &Dom, domain: UnionSet, dep: &Map) -> Result<Schedule> {
        let schedule = ScheduleConstraints::on_domain(domain)
            .set_validity(UnionMap::from_map(dep.clone()))
            .compute_schedule()
            .map_err(|e| self.schedule_error(&e))?;
        if !dep.is_empty()? {
            let map = self.schedule_map(&schedule)?;
            if !d.raw_coords().is_subset(map.clone().domain()?)?
                || !strictly_causal(&scheduled_pairs(&map, dep)?)?
            {
                return Err(self.fail("schedule does not strictly carry every dependence"));
            }
        }
        Ok(schedule)
    }

    fn explicit_schedule(&self, domain: UnionSet, map: Map, permutable: bool) -> Result<Schedule> {
        if map.map_space().n_range() == 0 {
            return Ok(Schedule::from_domain(domain));
        }
        let partial = isl::MultiUnionPwAff::from_union_map(UnionMap::from_map(map))?
            .ok_or_else(|| self.fail("schedule morphism is not functional"))?;
        let band = isl::ScheduleSpec::band(partial, isl::ScheduleSpec::leaf());
        let schedule = Schedule::from_spec(domain, band).map_err(|e| self.schedule_error(&e))?;
        Ok(schedule
            .at([0])
            .band_set_permutable(permutable)
            .schedule()
            .clone())
    }

    fn mark_coincident(&self, schedule: Schedule, dep: &Map) -> Result<Schedule> {
        let mut band = schedule.at([0]);
        if band.kind() != ScheduleNodeKind::Band {
            return Ok(schedule);
        }
        let mut pending = scheduled_pairs(&self.schedule_map(&schedule)?, dep)?;
        let mut k = 0;
        while band.kind() == ScheduleNodeKind::Band {
            for pos in 0..band.band_n_member() {
                // Only edges tied in all earlier dimensions can be carried here.
                // Keep this prefix across band boundaries, including tile -> point.
                let tied = pending.clone().equate(MapDim::In, k, MapDim::Out, k)?;
                let coincident = pending.is_subset(&tied)?;
                band = band.band_member_set_coincident(pos, coincident);
                pending = tied;
                k += 1;
            }
            band = band.first_child();
        }
        Ok(band.schedule().clone())
    }
}

struct Checker<'a, 'b> {
    r: Resolver<'a>,
    next_xi: usize,
    vars: HashMap<String, Ty>,
    indices: Vec<(String, Dom)>,
    // Joint coordinates through the most recent let-bound morphism result.
    index_relation: Option<Set>,
    rec: Vec<Rec>,
    rec_bindings: HashMap<String, usize>,
    index_bindings: HashMap<String, usize>,
    // Index aliases share a position and therefore the same promoted coordinates.
    promoted_indices: HashMap<usize, Vec<String>>,
    out: &'b mut CheckedProgram,
}
impl<'a, 'b> Checker<'a, 'b> {
    fn mismatch(&self, expected: &Ty, actual: &Ty) -> TypeError {
        K::TypeMismatch {
            expected: self.r.program.format_ty(expected),
            actual: self.r.program.format_ty(actual),
        }
        .into()
    }

    fn new(r: Resolver<'a>, out: &'b mut CheckedProgram) -> Self {
        Self {
            r,
            next_xi: 0,
            vars: HashMap::new(),
            indices: Vec::new(),
            index_relation: None,
            rec: Vec::new(),
            rec_bindings: HashMap::new(),
            index_bindings: HashMap::new(),
            promoted_indices: HashMap::new(),
            out,
        }
    }
}

fn can_widen_numeric(actual: &Ty, expected: &Ty) -> bool {
    matches!(
        (actual, expected),
        (Ty::Int, Ty::Float | Ty::Complex) | (Ty::Float, Ty::Complex)
    )
}

fn promote(expr: &mut Expr, from: &Ty, target: &Ty) {
    let span = expr.span;
    let mut wrap = |op| {
        let inner = std::mem::replace(expr, Expr::int(0));
        *expr = Expr::with_span(ExprKind::Unary(op, Box::new(inner)), span);
    };
    if *from == Ty::Int && *target != Ty::Int {
        wrap(UnaryOp::IntToFloat);
    }
    if *target == Ty::Complex && *from != Ty::Complex {
        wrap(UnaryOp::FloatToComplex);
    }
}

fn restore_binding(bindings: &mut HashMap<String, usize>, name: &str, old: Option<usize>) {
    if let Some(index) = old {
        bindings.insert(name.into(), index);
    } else {
        bindings.remove(name);
    }
}
fn analytic_error(span: Span, inner: Span, reason: String) -> TypeError {
    let mut err = TypeError::new(span, K::NotAnalyticIntegrand { reason });
    if inner != Span::default() && inner != span {
        err.span = inner;
        err = err.with_secondary(span, "in this `closed_sum`");
    }
    err.with_help(
        "`closed_sum` requires polynomial weights with affine oscillatory phases in the \
 summation variable; use runtime `sum` for general integrands",
    )
}
fn numeric_target(x: &Ty, y: &Ty) -> Ty {
    if *x == Ty::Complex || *y == Ty::Complex {
        Ty::Complex
    } else if *x == Ty::Float || *y == Ty::Float {
        Ty::Float
    } else {
        Ty::Int
    }
}
fn numeric(t: &Ty) -> bool {
    matches!(t, Ty::Int | Ty::Float | Ty::Complex)
}
fn table(dom: &DomExpr, elem: Ty, layout: &LayoutHint) -> Ty {
    Ty::Table {
        dom: dom.clone(),
        elem: Box::new(elem),
        layout: layout.clone(),
    }
}
fn index_failure(s: &Set, names: &[String], message: &str) -> Result<TypeError> {
    let point = s.sample_point()?;
    let witness_coords = point.as_ref().and_then(|p| {
        (0..s.set_space().n_set())
            .map(|i| p.coordinate(SetDim::Set, i).to_i64())
            .collect()
    });
    let parameters = point
        .as_ref()
        .map_or_else(String::new, |p| sample_parameters(p, names));
    Ok(K::IndexOutOfBounds {
        witness_coords,
        message: format!("{message}{parameters}"),
    }
    .into())
}
fn ambient_sample(d: &Dom) -> Result<Option<(RatVec, String)>> {
    let Some(point) = d.raw_coords().sample_point()? else {
        return Ok(None);
    };
    let coordinates = RatVec::new(
        (0..d.dim())
            .map(|i| Rat::from_isl_val(&point.coordinate(SetDim::Set, i)).expect("finite sample"))
            .collect(),
    );
    Ok(Some((
        d.lattice().to_ambient_coords(&coordinates)?,
        sample_parameters(&point, d.param_names()),
    )))
}
fn packed(p: &toric_geom::NncPoly, l: &toric_geom::Lattice) -> Result<()> {
    toric_geom::packs(p, l)?.map_err(|witness| K::PackingFailed { witness }.into())
}
impl Checker<'_, '_> {
    fn coerce(&self, expr: &mut Expr, actual: &Ty, expected: &Ty) -> Result<()> {
        if can_widen_numeric(actual, expected) {
            promote(expr, actual, expected);
            return Ok(());
        }
        let mut target = expr;
        while let ExprKind::Let { ref mut body, .. } = target.kind {
            target = body;
        }
        match (expected, actual) {
            (Ty::Index(dst), Ty::Index(src)) => {
                let source = self.r.dom(src)?;
                let target = self.r.dom(dst)?;
                if source.lattice() != target.lattice() {
                    return Err(self.mismatch(expected, actual));
                }
                if !source.is_subset(&target)? {
                    return Err(index_failure(
                        source.subtract(&target)?.raw_coords(),
                        &self.r.names,
                        "index outside expected domain",
                    )?);
                }
                return Ok(());
            }
            (
                Ty::Table { dom, elem, layout },
                Ty::Table {
                    dom: source,
                    elem: from,
                    ..
                },
            ) if self.r.dom(dom)?.is_equal(&self.r.dom(source)?)? => {
                let (ExprKind::TableFor {
                    layout: current, ..
                }
                | ExprKind::TableMatch {
                    layout: current, ..
                }) = &mut target.kind
                else {
                    return self.equal(expected, actual);
                };
                if *current == LayoutHint::Affine && *layout != LayoutHint::Affine {
                    self.layout(&self.r.dom(dom)?, layout)?;
                    current.clone_from(layout);
                }
                if current == layout && (from == elem || can_widen_numeric(from, elem)) {
                    if from != elem {
                        match &mut target.kind {
                            ExprKind::TableFor { body, .. } => promote(body, from, elem),
                            ExprKind::TableMatch { arms, .. } => {
                                for (_, arm) in arms {
                                    promote(arm, from, elem);
                                }
                            }
                            _ => unreachable!(),
                        }
                    }
                    return Ok(());
                }
            }
            (
                Ty::CosetTable { coset, elem },
                Ty::CosetTable {
                    coset: source,
                    elem: from,
                },
            ) if self.r.coset(*coset)? == self.r.coset(*source)?
                && can_widen_numeric(from, elem) =>
            {
                if let ExprKind::CosetFor { body, .. } = &mut target.kind {
                    promote(body, from, elem);
                    return Ok(());
                }
            }
            _ => {}
        }
        self.equal(expected, actual)
    }

    #[allow(clippy::many_single_char_names)]
    fn equal(&self, a: &Ty, b: &Ty) -> Result<()> {
        let same = match (a, b) {
            (
                Ty::Table {
                    dom: a, elem: x, ..
                },
                Ty::Table {
                    dom: b, elem: y, ..
                },
            ) => {
                self.equal(x, y)?;
                self.r.dom(a)?.is_equal(&self.r.dom(b)?)?
            }
            (Ty::Coset(a), Ty::Coset(b)) => self.r.coset(*a)? == self.r.coset(*b)?,
            (Ty::CosetTable { coset: a, elem: x }, Ty::CosetTable { coset: b, elem: y }) => {
                self.equal(x, y)?;
                self.r.coset(*a)? == self.r.coset(*b)?
            }
            (Ty::Index(a), Ty::Index(b)) => {
                let lhs = self.r.dom(a)?;
                let rhs = self.r.dom(b)?;
                lhs.lattice() == rhs.lattice() && lhs.is_equal(&rhs)?
            }
            (
                Ty::Bandlimited {
                    poly: a,
                    lattice: l,
                    window: w,
                },
                Ty::Bandlimited {
                    poly: b,
                    lattice: m,
                    window: v,
                },
            ) => {
                self.r.lattice(*l)? == self.r.lattice(*m)?
                    && self.poly_equal(a, b)?
                    && self.poly_equal(w, v)?
            }
            (Ty::Tuple(a), Ty::Tuple(b)) => {
                if a.len() == b.len() {
                    for (x, y) in a.iter().zip(b) {
                        self.equal(x, y)?;
                    }
                    true
                } else {
                    false
                }
            }
            _ => a == b,
        };
        if same {
            Ok(())
        } else {
            Err(self.mismatch(a, b))
        }
    }
    fn poly_equal(&self, lhs: &PolyExpr, rhs: &PolyExpr) -> Result<bool> {
        let lhs = self.r.poly(lhs)?;
        let rhs = self.r.poly(rhs)?;
        if lhs.space() != rhs.space() {
            return Ok(false);
        }
        if self.r.names.is_empty() {
            return Ok(lhs.is_equal(&rhs)?);
        }
        // Project rational ambient coordinates away before discretizing the
        // remaining parameter-only set. This tests all rational points in
        // each fiber, including differences between lattice points.
        for difference in [lhs.subtract(&rhs)?, rhs.subtract(&lhs)?] {
            let parameters = difference
                .apply_linear(&RatMat::zeros(0, lhs.dim()))?
                .intersect_integer_lattice()?
                .intersect_params(&self.r.context)?;
            if !parameters.is_empty()? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn static_poly(&self, p: &PolyExpr) -> Result<toric_geom::NncPoly> {
        let result = self.r.constant_poly(p);
        // Some stage-1 expressions become stage-0 constants under a
        // singleton parameter context. In that case use the exact fiber.
        if matches!(&result, Err(error) if matches!(error.kind, K::UnknownIdentifier(_)))
            && let Some(point) = self.r.context.sample_point()?
        {
            let mut fixed = self.r.context.clone();
            let mut parameters = Vec::new();
            for i in 0..self.r.names.len() {
                let value = point.coordinate(SetDim::Param, i);
                parameters.push(Rat::from_isl_val(&value).expect("finite parameter"));
                fixed = fixed.fix_val(SetDim::Param, i, value)?;
            }
            if self.r.context.is_subset(&fixed)? {
                return self.r.specialize(&self.r.poly(p)?, &parameters);
            }
        }
        result
    }
    fn static_poly_for(&self, op: &str, expr: &PolyExpr) -> Result<toric_geom::NncPoly> {
        self.r.constant_poly(expr).map_err(|err| {
            if let K::UnknownIdentifier(name) = &err.kind && self.r.names.contains(name) {
                return invalid(format!("{op} requires a non-parametric (Stage-0) polytope, found Stage-1 parameter `{name}`"));
            }
            err
        })
    }

    fn facet_sum(
        &mut self,
        poly: &PolyExpr,
        facet_poly: toric_ir::PolyId,
        normal_var: &str,
        body: &Expr,
        span: Span,
    ) -> Result<(Expr, Ty)> {
        let p = self.static_poly_for("facet_sum", poly)?;
        let facets = p.oriented_facets()?;
        let space = SpaceId(
            self.r
                .program
                .spaces
                .iter()
                .position(|s| &s.space == p.space())
                .ok_or_else(|| invalid("unknown ambient space"))?,
        );
        let vec_ty = Ty::VecR {
            space,
            dim: p.dim(),
        };
        let mut sum = None;
        for (facet, normal) in facets {
            let replacement = crate::geometry::facet_expr(&facet, space)?;
            let elements = normal
                .into_iter()
                .map(|v| Expr::with_span(ExprKind::FloatLit(v), span))
                .collect();
            let mut arm = Expr::with_span(
                ExprKind::Let {
                    name: normal_var.to_owned(),
                    ty: Some(vec_ty.clone()),
                    value: Box::new(Expr::with_span(ExprKind::VecLit { space, elements }, span)),
                    body: Box::new(body.substitute_poly_ref(facet_poly, &replacement)),
                },
                span,
            );
            let ty = self.expr(&mut arm)?;
            let add = if matches!(ty, Ty::VecR { .. }) {
                BinaryOp::VecAdd
            } else if numeric(&ty) {
                BinaryOp::Add
            } else {
                return Err(invalid("facet_sum requires a numeric or vector body"));
            };
            if let Some((lhs, expected)) = sum {
                self.equal(&expected, &ty)?;
                arm = Expr::with_span(ExprKind::Binary(add, Box::new(lhs), Box::new(arm)), span);
            }
            sum = Some((arm, ty));
        }
        sum.ok_or_else(|| invalid("facet_sum requires at least one facet"))
    }

    fn coset_sum(
        &mut self,
        var: &str,
        coset: CosetId,
        body: &Expr,
        span: Span,
    ) -> Result<(Expr, Ty)> {
        let group = self.r.coset(coset)?;
        let Some(count) = group.len_usize().filter(|&m| m <= 64) else {
            return Err(invalid(format!(
                "coset_sum order {} exceeds static unrolling limit 64; use runtime `sum` instead",
                group.order()
            )));
        };
        let mut sum = None;
        for rank in 0..count {
            let coords = group.coords_of_rank(rank)?;
            let shift = group
                .superlattice()
                .to_ambient_coords(&RatVec::from_ints(&coords))?;
            let mut arm = body.substitute_coset_var(var, coset, &coords, &shift);
            let mut ty = self.expr(&mut arm)?;
            Self::check_coset_summand(&ty)?;
            if let Some((mut lhs, prev)) = sum {
                let op = if numeric(&ty) && numeric(&prev) {
                    let target = numeric_target(&prev, &ty);
                    promote(&mut lhs, &prev, &target);
                    promote(&mut arm, &ty, &target);
                    ty = target;
                    BinaryOp::Add
                } else {
                    self.equal(&prev, &ty)?;
                    BinaryOp::VecAdd
                };
                arm = Expr::with_span(ExprKind::Binary(op, Box::new(lhs), Box::new(arm)), span);
            }
            sum = Some((arm, ty));
        }
        sum.ok_or_else(|| invalid("empty coset group"))
    }
    fn check_coset_summand(ty: &Ty) -> Result<()> {
        if numeric(ty) || matches!(ty, Ty::VecR { .. }) {
            Ok(())
        } else {
            Err(invalid("coset sum body must be numeric or vector"))
        }
    }
    fn check_spectral_support(&self, poly: &PolyExpr, lattice: toric_ir::LatticeId) -> Result<()> {
        self.check_nyquist(
 poly,
 lattice,
 "Nyquist packing failed for spectral support",
 "dual sampling lattice",
 "sample on a finer lattice (smaller spacing / larger dual lattice) or shrink the spectral support",
 )
    }
    fn check_nyquist(
        &self,
        poly: &PolyExpr,
        lattice: toric_ir::LatticeId,
        subject: &str,
        dual: &str,
        help: &str,
    ) -> Result<()> {
        self.prove_packing(poly, &self.r.lattice(lattice)?.dual()?)
            .map_err(|err| {
                if matches!(err.kind, K::PackingFailed { .. }) {
                    err.with_note(format!(
                        "{subject} `{}` against {dual} `{}.dual()`",
                        self.r.program.format_poly(poly),
                        self.r.program.format_lattice(lattice)
                    ))
                    .with_help(help)
                } else {
                    err
                }
            })
    }
    fn prove_packing(&self, expression: &PolyExpr, lattice: &toric_geom::Lattice) -> Result<()> {
        match self.static_poly(expression) {
            Ok(poly) => return packed(&poly, lattice),
            Err(error) if matches!(error.kind, K::UnknownIdentifier(_)) => {}
            Err(error) => return Err(error),
        }
        let poly = self.r.poly(expression)?;
        if poly.space() != lattice.space() || !poly.is_bounded()? {
            return Err(invalid(
                "packing requires bounded geometry in the lattice ambient space",
            ));
        }
        let interior = poly.interior()?;
        let differences = interior.minkowski_diff(&interior)?.at(lattice)?;
        let zero = vec!["0"; poly.dim()].join(",");
        let origin = self
            .r
            .ctx
            .read_set(&format!("{}{{ [{zero}] }}", prefix(&self.r.names)))?;
        let overlapping = differences
            .raw_coords()
            .clone()
            .intersect_params(&self.r.context)?
            .subtract(origin)?;
        let Some(point) = overlapping.sample_point()? else {
            return Ok(());
        };
        let parameters = (0..self.r.names.len())
            .map(|i| {
                Rat::from_isl_val(&point.coordinate(SetDim::Param, i))
                    .expect("finite sample parameter")
            })
            .collect::<Vec<_>>();
        let concrete = self.r.specialize(&poly, &parameters)?;
        packed(&concrete, lattice)?;
        Err(K::GeoError("symbolic packing counterexample could not be reproduced".into()).into())
    }
    fn validate_type(&self, t: &Ty) -> Result<()> {
        match t {
            Ty::Table { dom, elem, layout } => {
                self.layout(&self.r.dom(dom)?, layout)?;
                self.validate_type(elem)?;
            }
            Ty::Coset(id) => {
                self.r.coset(*id)?;
            }
            Ty::CosetTable { coset, elem } => {
                self.r.coset(*coset)?;
                self.validate_type(elem)?;
            }
            Ty::Index(d) => {
                self.r.dom(d)?;
            }
            Ty::Bandlimited {
                poly,
                lattice,
                window,
            } => {
                self.r.similarity_with_shift("Bandlimited", poly)?;
                self.check_spectral_support(poly, *lattice)?;
                self.r.poly(window)?;
            }
            Ty::Tuple(ts) => {
                for t in ts {
                    self.validate_type(t)?;
                }
            }
            Ty::VecR { space, dim } if self.r.space(*space)?.dim() != *dim => {
                return Err(invalid("vector dimension mismatch"));
            }
            _ => {}
        }
        Ok(())
    }
    fn predicate(&self, p: &GeoPredicate) -> Result<()> {
        let span = p.span();
        self.prove_predicate(p).map_err(|mut error| {
            error.span = span;
            error
        })
    }
    fn prove_predicate(&self, p: &GeoPredicate) -> Result<()> {
        let failed = |failure| TypeError::from(K::MorphismNotBijective { failure });
        match p {
            GeoPredicate::Packs { poly, lattice, .. } => {
                self.prove_packing(poly, self.r.lattice(*lattice)?)
            }
            GeoPredicate::Tiles {
                poly,
                lattice,
                level,
                ..
            } => toric_geom::tiles(&self.static_poly(poly)?, self.r.lattice(*lattice)?, *level)?
                .map_err(|failure| K::TilingFailed { failure }.into()),
            GeoPredicate::DomSubset { sub, sup, .. } => {
                Self::predicate_empty(&self.r.dom(sub)?.subtract(&self.r.dom(sup)?)?)
            }
            GeoPredicate::DomDisjoint { lhs, rhs, .. } => {
                Self::predicate_empty(&self.r.dom(lhs)?.intersect(&self.r.dom(rhs)?)?)
            }
            GeoPredicate::DomPartition { target, pieces, .. } => self
                .partition(&self.r.dom(target)?, pieces)
                .map(|_| ())
                .map_err(|e| {
                    if matches!(e.kind, K::PartitionInvalid { .. }) {
                        K::PredicateFailed {
                            message: e.to_string(),
                        }
                        .into()
                    } else {
                        e
                    }
                }),
            GeoPredicate::AffInjective { aff, .. } => self
                .r
                .morphism(aff)?
                .check_injective()?
                .map_err(|collision| failed(BijectivityFailure::NotInjective(collision))),
            GeoPredicate::AffSurjective { aff, .. } => self
                .r
                .morphism(aff)?
                .check_surjective()?
                .map_err(|uncovered_target| {
                    failed(BijectivityFailure::NotSurjective { uncovered_target })
                }),
            GeoPredicate::AffBijective { aff, .. } => {
                self.r.morphism(aff)?.check_bijective()?.map_err(failed)
            }
        }
    }
    fn predicate_empty(d: &Dom) -> Result<()> {
        if let Some((point, parameters)) = ambient_sample(d)? {
            Err(K::PredicateFailed {
                message: format!("counterexample {point:?}{parameters}"),
            }
            .into())
        } else {
            Ok(())
        }
    }
    fn partition(&self, d: &Dom, pieces: &[DomExpr]) -> Result<Vec<Dom>> {
        let pieces = pieces
            .iter()
            .map(|p| self.r.dom(p))
            .collect::<Result<Vec<_>>>()?;
        let fail = |coverage, parameters: String| {
            Err(K::PartitionInvalid {
                coverage: Some(coverage),
                message: format!("invalid domain partition{parameters}"),
            }
            .into())
        };
        let mut covered = d.subtract(d)?;
        for (i, p) in pieces.iter().enumerate() {
            if p.lattice() != d.lattice() {
                return Err(K::PartitionInvalid {
                    coverage: None,
                    message: format!("piece {i} uses an incompatible lattice"),
                }
                .into());
            }
            if let Some((point, parameters)) = ambient_sample(&p.subtract(d)?)? {
                return fail(
                    CoverageError::OutOfDomain {
                        piece_index: i,
                        point,
                    },
                    parameters,
                );
            }
            for (j, q) in pieces[..i].iter().enumerate() {
                if let Some((point, parameters)) = ambient_sample(&p.intersect(q)?)? {
                    return fail(
                        CoverageError::Overlap {
                            first_piece: j,
                            second_piece: i,
                            point,
                        },
                        parameters,
                    );
                }
            }
            covered = covered.union(p)?;
        }
        if let Some((point, parameters)) = ambient_sample(&d.subtract(&covered)?)? {
            return fail(CoverageError::Uncovered { point }, parameters);
        }
        Ok(pieces)
    }
    // Build an integer graph using cleared denominators. A domain difference
    // exposes any input for which the rational affine image is nonintegral.
    fn affine_map(
        &self,
        domain: &Set,
        m: &RatMat,
        offset: &RatVec,
        params: &RatMat,
    ) -> Result<Map> {
        let n = domain.set_space().n_set();
        if m.cols() != n
            || m.rows() != offset.len()
            || params.rows() != m.rows()
            || params.cols() != self.r.names.len()
        {
            return Err(invalid("affine map dimension mismatch"));
        }
        let xs = math_names("tcx", n, &self.r.names);
        let ys = math_names("tcy", m.rows(), &self.r.names);
        let mut equations = Vec::new();
        for i in 0..m.rows() {
            let mut coefficients = vec![offset[i].clone()];
            coefficients.extend(m.row(i).into_vec());
            coefficients.extend(params.row(i).into_vec());
            let (ints, den) = RatVec::new(coefficients).clear_denominators();
            let mut rhs = ints[0].to_string();
            for (v, c) in xs.iter().chain(&self.r.names).zip(&ints[1..]) {
                write!(rhs, " + {c} * {v}").unwrap();
            }
            equations.push(format!("{den} * {} = {rhs}", ys[i]));
        }
        let guard = if equations.is_empty() {
            String::new()
        } else {
            format!(": {}", equations.join(" and "))
        };
        Ok(self
            .r
            .ctx
            .read_map(&format!(
                "{}{{ [{}] -> [{}] {guard} }}",
                prefix(&self.r.names),
                xs.join(","),
                ys.join(",")
            ))?
            .intersect_domain(domain)?)
    }
    fn restricted_morphism(
        &self,
        d: &Dom,
        aff: &AffExpr,
        lattice_mismatch: &str,
        outside_source: &str,
    ) -> Result<Morphism> {
        let m = self.r.morphism(aff)?;
        if m.source().lattice() != d.lattice() {
            return Err(invalid(lattice_mismatch));
        }
        let missing = d.subtract(m.source())?;
        if !missing.is_empty()? {
            return Err(index_failure(
                missing.raw_coords(),
                &self.r.names,
                outside_source,
            )?);
        }
        Ok(m.restrict(d)?)
    }

    fn layout(&self, d: &Dom, layout: &LayoutHint) -> Result<()> {
        if let LayoutHint::Coset { sublattice } = layout {
            let sub = self.r.lattice(*sublattice)?;
            if !sub.is_sublattice_of(d.lattice())? {
                return Err(invalid(
                    "coset layout sublattice must be a sublattice of the table domain lattice",
                ));
            }
            let group = sub.cosets_in(d.lattice())?;
            if !matches!(group.len_usize(), Some(1..=256)) {
                return Err(invalid(format!(
                    "coset layout index {} exceeds maximum multi-buffer count 256",
                    group.order()
                )));
            }
        }
        if let LayoutHint::Custom { matrix, offset } = layout {
            let map = self.affine_map(
                d.raw_coords(),
                matrix,
                offset,
                &RatMat::zeros(matrix.rows(), self.r.names.len()),
            )?;
            if !map.clone().domain()?.is_equal(d.raw_coords())? || !map.is_injective()? {
                return Err(K::NonInjectiveLayout {
                    message: "layout is not a total injective integer map".into(),
                }
                .into());
            }
        }
        if let LayoutHint::CustomAff(aff) = layout {
            let dom_key = d.raw_coords().to_string();
            if self.r.is_custom_layout_verified(&dom_key, aff) {
                return Ok(());
            }
            let restricted = self.restricted_morphism(
                d,
                aff,
                "custom layout morphism source lattice does not match table domain lattice",
                "table domain exceeds custom layout morphism source",
            )?;
            if let Err(collision) = restricted.check_injective()? {
                return Err(K::NonInjectiveLayout {
                    message: format!(
                        "custom layout morphism `{}` is not injective on table domain: {collision}",
                        self.r.program.format_aff(aff)
                    ),
                }
                .into());
            }
            if !restricted.target().is_bounded()? && !restricted.image()?.is_bounded()? {
                return Err(invalid(
                    "custom layout morphism produces an unbounded physical storage footprint",
                ));
            }
            self.r.mark_custom_layout_verified(dom_key, (**aff).clone());
        }
        Ok(())
    }
    fn index_map(&self, target: &Dom, index: &IndexExpr) -> Result<(Map, IndexBlocks)> {
        self.build_index_map(target, index).map_err(|mut error| {
            if index.span != Span::default() {
                error.span = index.span;
            }
            error
        })
    }
    fn build_index_map(&self, target: &Dom, index: &IndexExpr) -> Result<(Map, IndexBlocks)> {
        let total = self.indices.iter().map(|(_, d)| d.dim()).sum();
        let mut combined = self.r.context.clone().insert_set_dims(0, total);
        if let Some(relation) = &self.index_relation {
            let prefix = relation.set_space().n_set();
            combined = combined.intersect(
                relation
                    .clone()
                    .align_params(self.r.context.space())
                    .insert_set_dims(prefix, total - prefix),
            )?;
        }
        let mut blocks = Vec::new();
        let mut start = 0;
        for (_, d) in &self.indices {
            combined = combined.intersect(
                d.raw_coords()
                    .clone()
                    .insert_set_dims(0, start)
                    .insert_set_dims(start + d.dim(), total - start - d.dim()),
            )?;
            blocks.push(start..start + d.dim());
            start += d.dim();
        }
        let mut matrix = RatMat::zeros(target.dim(), total);
        let mut params = RatMat::zeros(target.dim(), self.r.names.len());
        let inv = target.lattice().basis_inv();
        for (name, m) in &index.var_terms {
            if !matches!(self.vars.get(name), Some(Ty::Index(_) | Ty::Coset(_))) {
                return Err(invalid(format!("{name} is not an index variable")));
            }
            let pos = *self.index_bindings.get(name).ok_or_else(|| unknown(name))?;
            let d = &self.indices[pos].1;
            if d.space() != target.space() {
                return Err(invalid("index ambient space mismatch"));
            }
            let mat = inv.mul_mat(m)?.mul_mat(d.lattice().basis())?;
            for i in 0..mat.rows() {
                for j in 0..mat.cols() {
                    let k = blocks[pos].start + j;
                    matrix.set(i, k, matrix.get(i, k) + mat.get(i, j));
                }
            }
        }
        for (name, v) in &index.param_terms {
            let j = self
                .r
                .names
                .iter()
                .position(|n| n == name)
                .ok_or_else(|| unknown(name))?;
            let v = inv.mul_vec(v)?;
            for i in 0..v.len() {
                params.set(i, j, params.get(i, j) + &v[i]);
            }
        }
        let map = self.affine_map(&combined, &matrix, &inv.mul_vec(&index.offset)?, &params)?;
        let missing = combined.subtract(&map.clone().domain()?)?;
        if !missing.is_empty()? {
            return Err(index_failure(
                &missing,
                &self.r.names,
                "index does not lie on target lattice",
            )?);
        }
        let outside = map.clone().range()?.subtract(target.raw_coords())?;
        if !outside.is_empty()? {
            return Err(index_failure(
                &outside,
                &self.r.names,
                "index outside table domain",
            )?);
        }
        Ok((map, blocks))
    }
    fn bind(&mut self, var: &str, dom: &DomExpr, d: Dom, body: &mut Expr) -> Result<Ty> {
        self.bind_index(var, Ty::Index(dom.clone()), d, body)
    }
    fn index_domain(&self, ty: &Ty) -> Result<Option<Dom>> {
        Ok(match ty {
            Ty::Index(dom) => Some(self.r.dom(dom)?),
            Ty::Coset(id) => Some(self.r.coset_rep_dom(*id)?),
            _ => None,
        })
    }
    fn bind_coset(&mut self, var: &str, coset: CosetId, body: &mut Expr) -> Result<Ty> {
        self.bind_index(var, Ty::Coset(coset), self.r.coset_rep_dom(coset)?, body)
    }
    fn bind_index(&mut self, var: &str, ty: Ty, d: Dom, body: &mut Expr) -> Result<Ty> {
        let old = self.vars.insert(var.into(), ty);
        let old_rec = self.rec_bindings.remove(var);
        let old_index = self.index_bindings.insert(var.into(), self.indices.len());
        self.indices.push((var.into(), d));
        let result = self.expr(body);
        self.indices.pop();
        restore_binding(&mut self.rec_bindings, var, old_rec);
        restore_binding(&mut self.index_bindings, var, old_index);
        if let Some(t) = old {
            self.vars.insert(var.into(), t);
        } else {
            self.vars.remove(var);
        }
        result
    }
    fn expr(&mut self, e: &mut Expr) -> Result<Ty> {
        self.infer(e).map_err(|err| err.with_default_span(e.span))
    }
    // Keep recursive arithmetic trees off the larger geometry inference frame.
    fn infer(&mut self, expression: &mut Expr) -> Result<Ty> {
        Ok(match &mut expression.kind {
            ExprKind::Unary(_, _) => return self.unary(expression),
            ExprKind::Binary(op, a, b) => {
                let kernels = self.out.compiled_fourier.len();
                let sums = self.out.closed_sums.len();
                let recs = self.out.rec_schedules.len();
                let x = self.expr(a)?;
                let left_kernels = self.out.compiled_fourier.len() - kernels;
                let left_sums = self.out.closed_sums.len() - sums;
                let left_recs = self.out.rec_schedules.len() - recs;
                let y = self.expr(b)?;
                let mut rotate = || {
                    self.out.compiled_fourier[kernels..].rotate_left(left_kernels);
                    self.out.closed_sums[sums..].rotate_left(left_sums);
                    self.out.rec_schedules[recs..].rotate_left(left_recs);
                };
                if matches!(x, Ty::Bandlimited { .. }) || matches!(y, Ty::Bandlimited { .. }) {
                    if matches!(op, BinaryOp::Mul | BinaryOp::Div) && numeric(&y) {
                        rotate();
                    }
                    return self.field_operator(expression, x, y);
                }
                match op {
                    BinaryOp::Add | BinaryOp::Sub if matches!(x, Ty::Coset(_)) => {
                        self.equal(&x, &y)?;
                        x
                    }
                    BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div
                        if numeric(&x) && numeric(&y) =>
                    {
                        let target = numeric_target(&x, &y);
                        promote(a, &x, &target);
                        promote(b, &y, &target);
                        target
                    }
                    BinaryOp::Mod if x == Ty::Int && y == Ty::Int => Ty::Int,
                    BinaryOp::Eq | BinaryOp::Ne => {
                        self.equal(&x, &y)?;
                        Ty::Bool
                    }
                    BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge
                        if matches!(x, Ty::Int | Ty::Float) && x == y =>
                    {
                        Ty::Bool
                    }
                    BinaryOp::And | BinaryOp::Or if x == Ty::Bool && y == Ty::Bool => Ty::Bool,
                    BinaryOp::Dot | BinaryOp::VecAdd | BinaryOp::VecSub
                        if matches!(x, Ty::VecR { .. }) && x == y =>
                    {
                        if *op == BinaryOp::Dot {
                            Ty::Float
                        } else {
                            x
                        }
                    }
                    BinaryOp::VecScale | BinaryOp::Mul
                        if matches!(x, Ty::Int | Ty::Float) && matches!(y, Ty::VecR { .. }) =>
                    {
                        promote(a, &x, &Ty::Float);
                        *op = BinaryOp::VecScale;
                        y
                    }
                    BinaryOp::VecScale | BinaryOp::Mul | BinaryOp::Div
                        if matches!(y, Ty::Int | Ty::Float) && matches!(x, Ty::VecR { .. }) =>
                    {
                        promote(b, &y, &Ty::Float);
                        if *op == BinaryOp::Div {
                            **b = Expr::with_span(
                                ExprKind::Binary(
                                    BinaryOp::Div,
                                    Box::new(Expr::float(1.0)),
                                    take_expr(b),
                                ),
                                expression.span,
                            );
                        }
                        std::mem::swap(a, b);
                        // The backend visits the elaborated scalar first.
                        rotate();
                        *op = BinaryOp::VecScale;
                        x
                    }
                    _ => {
                        return Err(invalid(format!(
                            "invalid {op:?} operands {}, {}",
                            self.r.program.format_ty(&x),
                            self.r.program.format_ty(&y)
                        )));
                    }
                }
            }
            _ => return self.infer_non_operator(expression),
        })
    }
    fn infer_non_operator(&mut self, e: &mut Expr) -> Result<Ty> {
        use ExprKind as E;
        match e.kind {
            E::IntLit { .. }
            | E::FloatLit { .. }
            | E::ComplexLit { .. }
            | E::BoolLit { .. }
            | E::ParamRef { .. }
            | E::Var { .. }
            | E::VecLit { .. }
            | E::LatticeCoord { .. } => self.infer_literal(e),
            E::CosetLit { .. }
            | E::CosetOrder { .. }
            | E::CosetZero { .. }
            | E::CosetProject { .. }
            | E::CosetToVecR { .. }
            | E::CosetCharacter { .. }
            | E::CosetFor { .. }
            | E::CosetIndex { .. }
            | E::CosetRuntimeSum { .. }
            | E::CosetStaticSum { .. } => self.infer_coset(e),
            E::Unary(..) | E::Binary(..) => unreachable!("operators handled by infer"),
            E::IndexToVecR(..) | E::Let { .. } => self.infer_binding(e),
            E::LetParam { .. }
            | E::WithIndexParams { .. }
            | E::If { .. }
            | E::Tuple { .. }
            | E::TupleField { .. }
            | E::VecCoord { .. }
            | E::Assert(_) => self.infer_control(e),
            E::Call { .. } => self.infer_call(e),
            E::TableFor { .. }
            | E::TableMatch { .. }
            | E::RecTable { .. }
            | E::Index { .. }
            | E::AffIndex { .. }
            | E::AffApply { .. }
            | E::Pullback { .. }
            | E::PushAdd { .. } => self.infer_table(e),
            E::Sum { .. }
            | E::ClosedSum { .. }
            | E::Card { .. }
            | E::Vol { .. }
            | E::LatticeDet { .. } => self.infer_sum(e),
            E::PolyDim { .. }
            | E::HausdorffVol { .. }
            | E::FacetSum { .. }
            | E::FourierEval { .. }
            | E::HausdorffFourierEval { .. }
            | E::LatticeInvariant { .. } => self.infer_geometry(e),
            E::BandlimitedScale { .. }
            | E::BandlimitedAdd { .. }
            | E::BandlimitedInner { .. }
            | E::BandlimitedResample { .. }
            | E::BandlimitedModulate { .. } => self.infer_field(e),
            E::BandlimitedMake { .. }
            | E::BandlimitedEval { .. }
            | E::BandlimitedSamples { .. }
            | E::BandlimitedMulResample { .. } => self.infer_sampling(e),
        }
    }
    fn infer_literal(&mut self, e: &mut Expr) -> Result<Ty> {
        Ok(match &mut e.kind {
            ExprKind::IntLit(_) => Ty::Int,
            ExprKind::FloatLit(_) => Ty::Float,
            ExprKind::ComplexLit(_) => Ty::Complex,
            ExprKind::BoolLit(_) => Ty::Bool,
            ExprKind::ParamRef(n) => {
                if !self.r.names.contains(n) {
                    return Err(unknown(n.as_str()));
                }
                Ty::Int
            }
            ExprKind::Var(n) => {
                if self.rec_bindings.contains_key(n) {
                    return Err(invalid(
                        "a recurrence table may only be read by direct indexing inside its definition",
                    ));
                }
                self.vars
                    .get(n)
                    .cloned()
                    .ok_or_else(|| unknown(n.as_str()))?
            }
            ExprKind::VecLit { space, elements } => {
                let dim = self.r.space(*space)?.dim();
                if dim != elements.len() {
                    return Err(invalid("vector dimension mismatch"));
                }
                for e in elements {
                    let t = self.expr(e)?;
                    self.coerce(e, &t, &Ty::Float)?;
                }
                Ty::VecR { space: *space, dim }
            }
            ExprKind::LatticeCoord { var, axis } => {
                let pos = *self
                    .index_bindings
                    .get(var)
                    .ok_or_else(|| unknown(var.as_str()))?;
                if *axis >= self.indices[pos].1.dim() {
                    return Err(invalid("coordinate axis out of range"));
                }
                if let Some(params) = self.promoted_indices.get(&pos) {
                    e.kind = ExprKind::ParamRef(params[*axis].clone());
                }
                Ty::Int
            }
            _ => unreachable!(),
        })
    }
    fn infer_coset(&mut self, e: &mut Expr) -> Result<Ty> {
        let span = e.span;
        Ok(match &mut e.kind {
            ExprKind::CosetLit { coset, coords } => {
                let group = self.r.coset(*coset)?;
                if coords.len() != group.superlattice().dim()
                    || &group.reduce_coords(coords)? != coords
                {
                    return Err(invalid("non-canonical coset literal coordinates"));
                }
                Ty::Coset(*coset)
            }
            ExprKind::CosetOrder(id) => {
                i64::try_from(self.r.coset(*id)?.order())
                    .map_err(|_| invalid("coset order exceeds Int range"))?;
                Ty::Int
            }
            ExprKind::CosetZero(id) => {
                self.r.coset(*id)?;
                Ty::Coset(*id)
            }
            ExprKind::CosetProject { coset, index } => {
                self.r.coset(*coset)?;
                let sup = self.r.program.coset(*coset).superlattice;
                self.index_map(&self.r.universe_dom(sup)?, index)?;
                Ty::Coset(*coset)
            }
            ExprKind::CosetToVecR(inner) => {
                let Ty::Coset(id) = self.expr(inner)? else {
                    return Err(invalid("expected coset value"));
                };
                self.coset_vector_type(id)?
            }
            ExprKind::CosetCharacter { primal, dual, .. } => {
                let (Ty::Coset(cp), Ty::Coset(cd)) = (self.expr(primal)?, self.expr(dual)?) else {
                    return Err(invalid("character expects two coset values"));
                };
                if self.r.coset(cp)?.dual()? != self.r.coset(cd)? {
                    return Err(invalid(
                        "character second argument must belong to the Pontryagin dual coset group",
                    ));
                }
                Ty::Complex
            }
            ExprKind::CosetFor { var, coset, body } => Ty::CosetTable {
                coset: *coset,
                elem: Box::new(self.bind_coset(var, *coset, body)?),
            },
            ExprKind::CosetIndex { table, index } => {
                let tt = self.expr(table)?;
                let ti = self.expr(index)?;
                let Ty::CosetTable { coset, elem } = tt else {
                    return Err(invalid("coset indexing requires a coset table"));
                };
                self.equal(&Ty::Coset(coset), &ti)?;
                *elem
            }
            ExprKind::CosetRuntimeSum { var, coset, body } => {
                let ty = self.bind_coset(var, *coset, body)?;
                Self::check_coset_summand(&ty)?;
                ty
            }
            ExprKind::CosetStaticSum { var, coset, body } => {
                let (sum, ty) = self.coset_sum(var, *coset, body, span)?;
                *e = sum;
                ty
            }
            _ => unreachable!(),
        })
    }
    fn infer_binding(&mut self, e: &mut Expr) -> Result<Ty> {
        Ok(match &mut e.kind {
            ExprKind::IndexToVecR(var) if matches!(self.vars.get(var), Some(Ty::Coset(_))) => {
                e.kind = ExprKind::CosetToVecR(Box::new(Expr::with_span(
                    ExprKind::Var(var.clone()),
                    e.span,
                )));
                return self.expr(e);
            }
            ExprKind::IndexToVecR(var) => {
                let d = &self.indices[*self
                    .index_bindings
                    .get(var)
                    .ok_or_else(|| unknown(var.as_str()))?]
                .1;
                self.index_vector_type(d)?
            }
            ExprKind::Let {
                name,
                ty,
                value,
                body,
            } => {
                let (mut v, relation) = if let ExprKind::AffApply { aff, arg } = &value.kind {
                    let (ty, access) = self
                        .aff_apply(aff, arg)
                        .map_err(|err| err.with_default_span(value.span))?;
                    (ty, Some(access.wrap().flatten()?))
                } else {
                    (self.expr(value)?, None)
                };
                if let Some(t) = ty {
                    self.coerce(value, &v, t)?;
                    v = t.clone();
                }
                let alias = match (&value.kind, self.index_domain(&v)?) {
                    (ExprKind::Var(source), Some(_)) => Some(
                        *self
                            .index_bindings
                            .get(source)
                            .ok_or_else(|| unknown(source))?,
                    ),
                    (_, Some(dom)) => {
                        let Some(relation) = relation else {
                            return self.bind_index(name, v, dom, body);
                        };
                        // The new graph already includes constraints on earlier bindings.
                        let old = self.index_relation.replace(relation);
                        let result = self.bind_index(name, v, dom, body);
                        self.index_relation = old;
                        return result;
                    }
                    (_, None) => None,
                };
                let old_index = self.index_bindings.remove(name);
                if let Some(index) = alias {
                    self.index_bindings.insert(name.clone(), index);
                }
                let old_rec = self.rec_bindings.remove(name);
                let old = self.vars.insert(name.clone(), v);
                let result = self.expr(body);
                restore_binding(&mut self.index_bindings, name, old_index);
                restore_binding(&mut self.rec_bindings, name, old_rec);
                if let Some(t) = old {
                    self.vars.insert(name.clone(), t);
                } else {
                    self.vars.remove(name);
                }
                result?
            }
            _ => unreachable!(),
        })
    }
    fn check_function(&mut self, f: &mut toric_ir::FuncDef) -> Result<()> {
        for arg in &f.args {
            self.validate_type(&arg.ty)?;
            self.vars.insert(arg.name.clone(), arg.ty.clone());
            if let Some(dom) = self.index_domain(&arg.ty)? {
                self.index_bindings
                    .insert(arg.name.clone(), self.indices.len());
                self.indices.push((arg.name.clone(), dom));
            }
        }
        for pred in &f.geo_obligations {
            self.predicate(pred)?;
        }
        if f.name.starts_with("__toric_eval_entry") {
            f.ret_ty = self.expr(&mut f.body)?;
            self.validate_type(&f.ret_ty)?;
        } else {
            self.validate_type(&f.ret_ty)?;
            let body = self.expr(&mut f.body)?;
            self.coerce(&mut f.body, &body, &f.ret_ty)?;
        }
        self.out.func_types.push((f.name.clone(), f.ret_ty.clone()));
        Ok(())
    }

    fn assertion(&mut self, assertion: &mut AssertKind) -> Result<Ty> {
        match assertion {
            AssertKind::Bool(cond) => {
                let ty = self.expr(cond)?;
                self.equal(&Ty::Bool, &ty)?;
            }
            AssertKind::Eq(lhs, rhs) => {
                let left = self.expr(lhs)?;
                let right = self.expr(rhs)?;
                if numeric(&left) && numeric(&right) {
                    let target = numeric_target(&left, &right);
                    promote(lhs, &left, &target);
                    promote(rhs, &right, &target);
                } else {
                    self.equal(&left, &right)?;
                }
            }
            AssertKind::Near { lhs, rhs, tol } => {
                let left = self.vector_operand(lhs)?;
                let right = self.vector_operand(rhs)?;
                if numeric(&left) && numeric(&right) {
                    let target = numeric_target(&numeric_target(&left, &right), &Ty::Float);
                    promote(lhs, &left, &target);
                    promote(rhs, &right, &target);
                } else if matches!(left, Ty::VecR { .. }) {
                    self.equal(&left, &right)?;
                } else {
                    return Err(invalid(format!(
                        "assert_near! expects numeric, Complex, or vector operands, got {} and {}",
                        self.r.program.format_ty(&left),
                        self.r.program.format_ty(&right)
                    )));
                }
                let tolerance = self.expr(tol)?;
                self.coerce(tol, &tolerance, &Ty::Float)?;
            }
        }
        Ok(Ty::Tuple(Vec::new()))
    }

    fn infer_control(&mut self, e: &mut Expr) -> Result<Ty> {
        Ok(match &mut e.kind {
            ExprKind::LetParam { name, value, body } => {
                let vt = self.expr(value)?;
                self.equal(&Ty::Int, &vt)?;
                if self.r.names.contains(name) {
                    return Err(invalid(format!(
                        "cannot shadow active Stage-1 parameter `{name}`"
                    )));
                }
                let context = crate::extend_param_context(&self.r.context, name)?;
                let mut names = self.r.names.clone();
                names.push(name.clone());
                let old = self.vars.remove(name);
                let index = self.index_bindings.remove(name);
                let rec = self.rec_bindings.remove(name);
                let result = self.scoped(names, context, None, body);
                restore_binding(&mut self.index_bindings, name, index);
                restore_binding(&mut self.rec_bindings, name, rec);
                if let Some(t) = old {
                    self.vars.insert(name.clone(), t);
                }
                let ty = result?;
                if ty.mentions_param(name) {
                    return Err(invalid(format!(
                        "unpacked Stage-1 parameter `{name}` cannot escape in result type `{ty}`"
                    )));
                }
                ty
            }
            ExprKind::If {
                cond,
                then_br,
                else_br,
            } => {
                let c = self.expr(cond)?;
                self.equal(&Ty::Bool, &c)?;
                let (yes, no) = crate::refine_param_condition(
                    self.r.ctx,
                    &self.r.names,
                    &self.r.context,
                    cond,
                )?;
                let t = self.scoped(self.r.names.clone(), yes, None, then_br)?;
                let f = self.scoped(self.r.names.clone(), no, None, else_br)?;
                if numeric(&t) && numeric(&f) {
                    let target = numeric_target(&t, &f);
                    promote(then_br, &t, &target);
                    promote(else_br, &f, &target);
                    return Ok(target);
                }
                self.equal(&t, &f)?;
                t
            }
            ExprKind::Tuple(es) => {
                Ty::Tuple(es.iter_mut().map(|e| self.expr(e)).collect::<Result<_>>()?)
            }
            ExprKind::TupleField(e, i) => {
                let Ty::Tuple(ts) = self.expr(e)? else {
                    return Err(invalid("expected tuple"));
                };
                ts.get(*i)
                    .cloned()
                    .ok_or_else(|| invalid("tuple field out of range"))?
            }
            ExprKind::VecCoord { vec, axis } => {
                let Ty::VecR { dim, .. } = self.vector_operand(vec)? else {
                    return Err(invalid("expected vector"));
                };
                if *axis >= dim {
                    return Err(invalid(format!(
                        "vector coordinate index {axis} out of range for dimension {dim}"
                    )));
                }
                Ty::Float
            }
            ExprKind::Assert(assertion) => self.assertion(assertion)?,
            ExprKind::WithIndexParams {
                index,
                dom,
                param_names,
                body,
            } => self.with_index_params(index, dom, param_names, body)?,
            _ => unreachable!(),
        })
    }

    fn with_index_params(
        &mut self,
        index: &str,
        dom: &mut DomExpr,
        params: &[String],
        body: &mut Expr,
    ) -> Result<Ty> {
        let Ty::Index(active) = self.vars.get(index).ok_or_else(|| unknown(index))? else {
            return Err(invalid(format!("`{index}` is not an index variable")));
        };
        let pos = *self
            .index_bindings
            .get(index)
            .ok_or_else(|| unknown(index))?;
        // Match arms refine the domain known when the promotion was constructed.
        dom.clone_from(active);
        if let Some(name) = params.iter().find(|p| self.vars.contains_key(*p)) {
            return Err(invalid(format!(
                "index parameter `{name}` shadows a variable"
            )));
        }
        let context = crate::extend_index_param_context(
            &self.r.context,
            &self.r.names,
            &self.indices[pos].1,
            params,
        )?;
        let mut names = self.r.names.clone();
        names.extend_from_slice(params);
        let previous = self.promoted_indices.insert(pos, params.to_vec());
        let result = self.scoped(names, context, Some(pos), body);
        if let Some(old) = previous {
            self.promoted_indices.insert(pos, old);
        } else {
            self.promoted_indices.remove(&pos);
        }
        let ty = result?;
        if params.iter().any(|p| ty.mentions_param(p)) {
            return Err(invalid(format!(
                "fiber-dependent type `{}` cannot escape promoted index `{index}`",
                self.r.program.format_ty(&ty)
            )));
        }
        Ok(ty)
    }
    fn infer_call(&mut self, e: &mut Expr) -> Result<Ty> {
        let ExprKind::Call {
            func,
            param_args,
            args,
        } = &mut e.kind
        else {
            unreachable!()
        };
        let f = self
            .r
            .program
            .function(func)
            .ok_or_else(|| unknown(func.as_str()))?;
        if param_args.is_empty()
            && !f.params.is_empty()
            && f.params.iter().all(|p| self.r.names.contains(&p.name))
        {
            *param_args = f
                .params
                .iter()
                .map(|p| toric_ir::ParamAff::var(&p.name))
                .collect();
        }
        if f.params.len() != param_args.len() || f.args.len() != args.len() {
            return Err(invalid("incorrect call arity"));
        }
        self.r.prove_call_context(f, param_args)?;
        for predicate in &f.geo_obligations {
            self.predicate(
                &self
                    .r
                    .instantiate_predicate(predicate, &f.params, param_args)?,
            )?;
        }
        for (arg, decl) in args.iter_mut().zip(&f.args) {
            let actual = self.expr(arg)?;
            let expected = self.r.instantiate_type(&decl.ty, &f.params, param_args)?;
            self.coerce(arg, &actual, &expected)?;
        }
        self.r.instantiate_type(&f.ret_ty, &f.params, param_args)
    }
    fn infer_table(&mut self, e: &mut Expr) -> Result<Ty> {
        fuse_pullbacks(&mut e.kind);
        Ok(match &mut e.kind {
            ExprKind::TableFor {
                var,
                dom,
                body,
                layout,
            } => {
                let d = self.r.dom(dom)?;
                self.layout(&d, layout)?;
                let t = self.bind(var, dom, d, body)?;
                table(dom, t, layout)
            }
            ExprKind::TableMatch {
                var,
                dom,
                arms,
                layout,
            } => {
                let d = self.r.dom(dom)?;
                self.layout(&d, layout)?;
                let t = self.arms(var, &d, arms, None)?;
                table(dom, t, layout)
            }
            ExprKind::RecTable {
                name,
                elem_ty,
                var,
                dom,
                arms,
                layout,
                schedule_hint,
            } => {
                let d = self.r.dom(dom)?;
                self.layout(&d, layout)?;
                let t = table(dom, *elem_ty.clone(), layout);
                let old = self.vars.insert(name.clone(), t.clone());
                let old_index = self.index_bindings.remove(name);
                let old_rec = self.rec_bindings.insert(name.clone(), self.rec.len());
                self.rec.push(Rec {
                    name: name.clone(),
                    consumer: self.indices.len(),
                    n_params: self.r.names.len(),
                    deps: Vec::new(),
                });
                let result = self.arms(var, &d, arms, Some(elem_ty));
                let rec = self.rec.pop().unwrap();
                restore_binding(&mut self.index_bindings, name, old_index);
                restore_binding(&mut self.rec_bindings, name, old_rec);
                if let Some(t) = old {
                    self.vars.insert(name.clone(), t);
                } else {
                    self.vars.remove(name);
                }
                result?;
                self.schedule(&d, rec, schedule_hint.as_ref())?;
                t
            }
            ExprKind::AffApply { aff, arg } => self.aff_apply(aff, arg)?.0,
            ExprKind::Index { table, index } => self.table_access(table, index, None)?,
            ExprKind::AffIndex { table, aff, index } => {
                self.table_access(table, index, Some(aff))?
            }
            ExprKind::Pullback { .. } | ExprKind::PushAdd { .. } => self.materialize(e)?,
            _ => unreachable!(),
        })
    }

    fn default_layout(&self, dom: &DomExpr) -> Result<LayoutHint> {
        if let DomExpr::Ref { id, param_args } = dom {
            let def = self.r.program.dom(*id);
            self.r
                .instantiate_layout(&def.default_layout, &def.params, param_args)
        } else {
            Ok(LayoutHint::Affine)
        }
    }

    fn materialize(&mut self, e: &mut Expr) -> Result<Ty> {
        let (mut source, aff, push_layout) =
            match std::mem::replace(&mut e.kind, ExprKind::IntLit(0)) {
                ExprKind::Pullback { table, aff } => (table, aff, None),
                ExprKind::PushAdd { table, aff, layout } => (table, aff, Some(layout)),
                _ => unreachable!(),
            };
        // Keep the checked operand intact, including any analysis slots it reserved.
        let ty = self.expr(&mut source)?;
        let bind = !matches!(source.kind, ExprKind::Var(_));
        let name = if let ExprKind::Var(name) = &source.kind {
            name.clone()
        } else {
            self.fresh_name("src")
        };
        let (result, body) = if let Some(layout) = push_layout {
            let kind = self.push_add(&name, &ty, aff, layout)?;
            let mut body = Expr::with_span(kind, e.span);
            if bind {
                self.vars.insert(name.clone(), ty.clone());
            }
            let result = self.expr(&mut body);
            if bind {
                self.vars.remove(&name);
            }
            (result?, body.kind)
        } else {
            self.pullback(&name, &ty, aff)?
        };
        e.kind = if bind {
            ExprKind::Let {
                name,
                ty: Some(ty),
                value: source,
                body: Box::new(Expr::with_span(body, e.span)),
            }
        } else {
            body
        };
        Ok(result)
    }

    fn pullback(&mut self, src: &str, ty: &Ty, aff: Box<AffExpr>) -> Result<(Ty, ExprKind)> {
        let Ty::Table { dom, elem, .. } = ty else {
            return Err(invalid("pullback requires a table"));
        };
        let table_dom = self.r.dom(dom)?;
        let m = self.r.morphism(&aff)?;
        if m.target().lattice() != table_dom.lattice() {
            return Err(invalid(
                "morphism target lattice does not match table domain lattice",
            ));
        }
        let outside = m
            .image()?
            .raw_coords()
            .clone()
            .subtract(table_dom.raw_coords())?;
        if !outside.is_empty()? {
            return Err(index_failure(
                &outside,
                &self.r.names,
                "mapped index outside table domain",
            )?);
        }
        if !m.source().is_bounded()? {
            return Err(invalid(
                "materialized pullback table requires bounded source domain",
            ));
        }
        let dom = self.r.morphism_source(&aff)?;
        let layout = self.default_layout(&dom)?;
        self.layout(m.source(), &layout)?;
        let var = self.fresh_name("k");
        let body = Expr::new(ExprKind::AffIndex {
            table: Box::new(Expr::var(src)),
            aff,
            index: IndexExpr::var(&var, m.source().dim()),
        });
        Ok((
            table(&dom, *elem.clone(), &layout),
            ExprKind::TableFor {
                var,
                dom,
                layout,
                body: Box::new(body),
            },
        ))
    }

    fn push_add(
        &mut self,
        src: &str,
        ty: &Ty,
        aff: Box<AffExpr>,
        mut layout: LayoutHint,
    ) -> Result<ExprKind> {
        let Ty::Table { dom, elem, .. } = ty else {
            return Err(invalid("push_add requires a numeric table"));
        };
        if !numeric(elem) {
            return Err(invalid("push_add requires a numeric table"));
        }
        let table_dom = self.r.dom(dom)?;
        let m = self.r.morphism(&aff)?;
        if m.source().lattice() != table_dom.lattice() {
            return Err(invalid(
                "push_add morphism source lattice does not match table domain lattice",
            ));
        }
        let outside = m.source().subtract(&table_dom)?;
        if !outside.is_empty()? {
            return Err(index_failure(
                outside.raw_coords(),
                &self.r.names,
                "push_add morphism source exceeds table domain",
            )?);
        }
        if !m.target().is_bounded()? {
            return Err(invalid("push_add target domain must be bounded"));
        }
        let dom = self.r.morphism_target(&aff)?;
        if layout == LayoutHint::Affine {
            layout = self.default_layout(&dom)?;
        }
        self.layout(m.target(), &layout)?;
        let (y, param_names) = loop {
            let y = self.fresh_name("y");
            let params: Vec<_> = (0..m.target().dim())
                .map(|axis| format_fiber_param(&y, self.next_xi, axis))
                .collect();
            if params
                .iter()
                .all(|p| !self.r.names.contains(p) && !self.vars.contains_key(p))
            {
                break (y, params);
            }
        };
        let x = self.fresh_name("x");
        let point = param_names.iter().map(ParamAff::var).collect();
        let read = Expr::new(ExprKind::Index {
            table: Box::new(Expr::var(src)),
            index: IndexExpr::var(&x, m.source().dim()),
        });
        let sum = Expr::new(ExprKind::Sum {
            var: x,
            dom: DomExpr::Fiber { aff, point },
            body: Box::new(read),
        });
        let body = Expr::new(ExprKind::WithIndexParams {
            index: y.clone(),
            dom: Box::new(dom.clone()),
            param_names,
            body: Box::new(sum),
        });
        Ok(ExprKind::TableFor {
            var: y,
            dom,
            layout,
            body: Box::new(body),
        })
    }
    fn aff_apply(&self, aff: &AffExpr, arg: &IndexExpr) -> Result<(Ty, Map)> {
        let m = self.r.morphism(aff)?;
        let (arg, _) = self.index_map(m.source(), arg)?;
        Ok((
            Ty::Index(self.r.morphism_target(aff)?),
            arg.apply_range(m.graph())?,
        ))
    }

    fn table_access(
        &mut self,
        table: &mut Expr,
        index: &IndexExpr,
        aff: Option<&AffExpr>,
    ) -> Result<Ty> {
        // A recursive table is only a valid value as the direct operand of a read.
        let (ty, rec_idx) = if let ExprKind::Var(name) = &table.kind {
            let ty = self.vars.get(name).cloned().ok_or_else(|| unknown(name))?;
            (ty, self.rec_bindings.get(name).copied())
        } else {
            (self.expr(table)?, None)
        };
        let Ty::Table { dom, elem, .. } = ty else {
            return Err(invalid("indexing requires table"));
        };
        let table_dom = self.r.dom(&dom)?;
        let (access, blocks) = if let Some(aff) = aff {
            let m = self.r.morphism(aff)?;
            if m.target().lattice() != table_dom.lattice() {
                return Err(invalid(
                    "morphism target lattice does not match table domain lattice",
                ));
            }
            let (arg, blocks) = self.index_map(m.source(), index)?;
            let access = arg.apply_range(m.graph())?;
            let outside = access.clone().range()?.subtract(table_dom.raw_coords())?;
            if !outside.is_empty()? {
                return Err(index_failure(
                    &outside,
                    &self.r.names,
                    "mapped index outside table domain",
                )?);
            }
            (access, blocks)
        } else {
            self.index_map(&table_dom, index)?
        };
        if let Some(rec_idx) = rec_idx {
            self.record_rec_dep(rec_idx, access, &blocks)?;
        }
        Ok(*elem)
    }

    fn record_rec_dep(
        &mut self,
        rec_idx: usize,
        access: Map,
        blocks: &[std::ops::Range<usize>],
    ) -> Result<()> {
        let rec = &mut self.rec[rec_idx];
        let consumer = blocks
            .get(rec.consumer)
            .ok_or_else(|| invalid("missing recurrence consumer"))?;
        let total = access.map_space().n_domain();
        // Forget enclosing and nested indices, then orient producer -> consumer.
        let mut dep = access
            .project_out(isl::MapDim::In, consumer.end, total - consumer.end)?
            .project_out(isl::MapDim::In, 0, consumer.start)?
            .reverse();
        // Parameters introduced inside the recurrence are local to this read.
        let n_params = dep.map_space().n_param();
        if n_params > rec.n_params {
            dep = dep.project_out(isl::MapDim::Param, rec.n_params, n_params - rec.n_params)?;
        }
        rec.deps.push(dep);
        Ok(())
    }
    fn infer_sum(&mut self, e: &mut Expr) -> Result<Ty> {
        let closed = matches!(e.kind, ExprKind::ClosedSum { .. });
        Ok(match &mut e.kind {
            ExprKind::Sum { var, dom, body } | ExprKind::ClosedSum { var, dom, body } => {
                let d = self.r.dom(dom)?;
                if !d.is_bounded()? {
                    return Err(invalid("sum domain must be bounded"));
                }
                // Reserve before descending. Operand rotations move whole subtrees.
                let sum_slot = self.out.closed_sums.len();
                if closed {
                    self.out.closed_sums.push(AnalyticSumInfo {
                        span: e.span,
                        ret_ty: Ty::Float,
                        kind: AnalyticKind::Oscillatory(Box::new(OscillatoryPlan {
                            ret_ty: Ty::Float,
                            hoisted: vec![],
                            terms: vec![],
                        })),
                        scalar_parameters: vec![],
                    });
                }
                let t = self.bind(var, dom, d.clone(), body)?;
                if closed && numeric(&t) {
                    let info = self.analytic(var, dom, &d, body, &t, e.span)?;
                    self.out.closed_sums[sum_slot] = info;
                }
                if !numeric(&t) {
                    return Err(invalid("sum requires numeric body"));
                }
                t
            }
            ExprKind::Card(d) => {
                if !self.r.dom(d)?.is_bounded()? {
                    return Err(invalid("cardinality requires bounded domain"));
                }
                Ty::Int
            }
            ExprKind::Vol(p) => {
                if !self.r.poly(p)?.is_bounded()? {
                    return Err(invalid("volume requires bounded polytope"));
                }
                Ty::Float
            }
            ExprKind::LatticeDet(l) => {
                self.r.lattice(*l)?;
                Ty::Float
            }
            _ => unreachable!(),
        })
    }
    fn infer_geometry(&mut self, e: &mut Expr) -> Result<Ty> {
        let span = e.span;
        Ok(match &mut e.kind {
            ExprKind::PolyDim(poly) => {
                let (base, _) = self.r.similarity("dim", poly)?;
                *e = Expr::with_span(ExprKind::IntLit(base.intrinsic_dim()? as i64), span);
                Ty::Int
            }
            ExprKind::HausdorffVol(poly) => {
                let (base, factors) = self.r.similarity("hausdorff_vol", poly)?;
                if !base.is_bounded()? {
                    return Err(toric_geom::GeomError::UnboundedPolytope.into());
                }
                let k = base.intrinsic_dim()?;
                let volume = base.hausdorff_volume()?;
                let mut out = Expr::with_span(ExprKind::FloatLit(volume), span);
                if k >= 0 && volume != 0.0 {
                    for factor in factors {
                        for _ in 0..k {
                            out = Expr::with_span(
                                ExprKind::Binary(
                                    BinaryOp::Mul,
                                    Box::new(out),
                                    Box::new(factor.clone()),
                                ),
                                span,
                            );
                        }
                    }
                }
                *e = out;
                Ty::Float
            }
            ExprKind::FacetSum {
                poly,
                facet_poly,
                normal_var,
                body,
            } => {
                let (sum, ty) = self.facet_sum(poly, *facet_poly, normal_var, body, span)?;
                *e = sum;
                ty
            }
            ExprKind::FourierEval { .. } | ExprKind::HausdorffFourierEval { .. } => {
                return self.fourier(e);
            }
            ExprKind::LatticeInvariant { op, lattice } => {
                if self.r.lattice(*lattice)?.dim() == 0 {
                    return Err(invalid("lattice invariants require positive dimension"));
                }
                if *op == toric_ir::LatticeInvariantOp::KissingNumber {
                    Ty::Int
                } else {
                    Ty::Float
                }
            }
            _ => unreachable!(),
        })
    }
    fn infer_field(&mut self, e: &mut Expr) -> Result<Ty> {
        let inner = matches!(e.kind, ExprKind::BandlimitedInner { .. });
        Ok(match &mut e.kind {
            ExprKind::BandlimitedScale { scalar, field } => {
                let s = self.expr(scalar)?;
                if !numeric(&s) {
                    return Err(invalid("expected numeric scalar"));
                }
                promote(scalar, &s, &Ty::Complex);
                let f = self.expr(field)?;
                if !matches!(f, Ty::Bandlimited { .. }) {
                    return Err(invalid("expected bandlimited field"));
                }
                f
            }
            ExprKind::BandlimitedAdd { lhs, rhs, .. } | ExprKind::BandlimitedInner { lhs, rhs } => {
                let x = self.expr(lhs)?;
                let y = self.expr(rhs)?;
                self.check_bandlimited_pair(&x, &y, inner)?
            }
            ExprKind::BandlimitedResample { field, out_lattice } => {
                let Ty::Bandlimited { poly, window, .. } = self.expr(field)? else {
                    return Err(invalid("expected bandlimited field"));
                };
                self.check_nyquist(
                    &poly,
                    *out_lattice,
                    "Nyquist packing failed for spectral support",
                    "dual target lattice",
                    "choose a finer target lattice whose dual packs the spectral support",
                )?;
                Ty::Bandlimited {
                    poly,
                    lattice: *out_lattice,
                    window,
                }
            }
            ExprKind::BandlimitedModulate { field, shift } => {
                let Ty::Bandlimited {
                    poly,
                    lattice,
                    window,
                } = self.expr(field)?
                else {
                    return Err(invalid("expected bandlimited field"));
                };
                if shift.len() != self.r.lattice(lattice)?.dim() {
                    return Err(invalid("modulation frequency vector dimension mismatch"));
                }
                Ty::Bandlimited {
                    poly: PolyExpr::Translate {
                        poly: Box::new(poly),
                        shift: shift.clone(),
                    },
                    lattice,
                    window,
                }
            }
            _ => unreachable!(),
        })
    }
    fn infer_sampling(&mut self, expression: &mut Expr) -> Result<Ty> {
        Ok(match &mut expression.kind {
            ExprKind::BandlimitedMake {
                poly,
                lattice,
                window,
                samples,
            } => {
                self.r.similarity_with_shift("Bandlimited", poly)?;
                self.check_spectral_support(poly, *lattice)?;
                self.check_samples(
                    samples,
                    DomExpr::PolyAtLattice {
                        poly: window.clone(),
                        lattice: *lattice,
                    },
                )?;
                Ty::Bandlimited {
                    poly: poly.clone(),
                    lattice: *lattice,
                    window: window.clone(),
                }
            }
            ExprKind::BandlimitedEval { field, point } => {
                let Ty::Bandlimited { lattice, .. } = self.expr(field)? else {
                    return Err(invalid("expected bandlimited field"));
                };
                let t = self.expr(point)?;
                self.vector(&t, self.r.lattice(lattice)?.space())?;
                Ty::Complex
            }
            ExprKind::BandlimitedSamples(field) => {
                let Ty::Bandlimited {
                    lattice, window, ..
                } = self.expr(field)?
                else {
                    return Err(invalid("expected bandlimited field"));
                };
                table(
                    &DomExpr::PolyAtLattice {
                        poly: window,
                        lattice,
                    },
                    Ty::Complex,
                    &LayoutHint::Affine,
                )
            }
            ExprKind::BandlimitedMulResample {
                lhs,
                rhs,
                out_lattice,
            } => {
                let Ty::Bandlimited {
                    poly: p, window: w, ..
                } = self.expr(lhs)?
                else {
                    return Err(invalid("expected bandlimited field"));
                };
                let Ty::Bandlimited {
                    poly: q, window: v, ..
                } = self.expr(rhs)?
                else {
                    return Err(invalid("expected bandlimited field"));
                };
                let poly = PolyExpr::MinkowskiSum(Box::new(p), Box::new(q));
                self.r.similarity_with_shift("Bandlimited", &poly)?;
                self.check_nyquist(
 &poly,
 *out_lattice,
 "Nyquist packing failed for spectral Minkowski sum",
 "dual output lattice",
 "product doubles/expands spectral support to the Minkowski sum; choose a finer output lattice",
 )?;
                Ty::Bandlimited {
                    poly,
                    lattice: *out_lattice,
                    window: PolyExpr::Intersect(Box::new(w), Box::new(v)),
                }
            }
            _ => unreachable!(),
        })
    }
    fn check_samples(&mut self, samples: &mut Expr, dom: DomExpr) -> Result<()> {
        let actual = self.expr(samples)?;
        let expected = table(&dom, Ty::Complex, &LayoutHint::Affine);
        let result = self.coerce(samples, &actual, &expected);
        let Ty::Table {
            dom: source,
            elem,
            layout,
        } = &actual
        else {
            return result;
        };
        // Equality ignores storage layout, but sampling requires affine storage.
        if (result.is_ok() && *layout == LayoutHint::Affine)
            || (**elem != Ty::Complex && !can_widen_numeric(elem, &Ty::Complex))
            || !self.r.dom(&dom)?.is_equal(&self.r.dom(source)?)?
        {
            return result;
        }
        let src = self.fresh_name("bl_src");
        let var = self.fresh_name("bl_k");
        let mut read = Expr::new(ExprKind::Index {
            table: Box::new(Expr::var(&src)),
            index: IndexExpr::var(&var, self.r.dom(&dom)?.dim()),
        });
        promote(&mut read, elem, &Ty::Complex);
        // Preserve the source's analysis slots by evaluating it once, before the loop.
        let span = samples.span;
        let value = take_expr(samples);
        *samples = Expr::with_span(
            ExprKind::Let {
                name: src,
                ty: None,
                value,
                body: Box::new(Expr::new(ExprKind::TableFor {
                    var,
                    dom,
                    layout: LayoutHint::Affine,
                    body: Box::new(read),
                })),
            },
            span,
        );
        Ok(())
    }
    fn vector(&self, t: &Ty, space: &toric_geom::AmbientSpace) -> Result<()> {
        if let Ty::VecR { space: id, dim } = t
            && self.r.space(*id)? == *space
            && *dim == space.dim()
        {
            return Ok(());
        }
        Err(invalid("vector ambient space mismatch"))
    }
    fn arms(
        &mut self,
        var: &str,
        d: &Dom,
        arms: &mut [(DomExpr, Expr)],
        expected: Option<&Ty>,
    ) -> Result<Ty> {
        let pieces = self.partition(d, &arms.iter().map(|(d, _)| d.clone()).collect::<Vec<_>>())?;
        let types = arms
            .iter_mut()
            .zip(pieces)
            .map(|((dom, e), piece)| self.bind(var, dom, piece, e))
            .collect::<Result<Vec<_>>>()?;
        if let Some(exp) = expected {
            for ((_, arm), ty) in arms.iter_mut().zip(&types) {
                self.coerce(arm, ty, exp)?;
            }
            return Ok(exp.clone());
        }
        let (first, rest) = types
            .split_first()
            .ok_or_else(|| invalid("cannot infer type of empty match"))?;
        if types.iter().all(numeric) {
            let target = rest
                .iter()
                .fold(first.clone(), |acc, t| numeric_target(&acc, t));
            for ((_, arm), ty) in arms.iter_mut().zip(&types) {
                promote(arm, ty, &target);
            }
            return Ok(target);
        }
        for ty in rest {
            self.equal(first, ty)?;
        }
        Ok(first.clone())
    }
    fn schedule(&mut self, d: &Dom, rec: Rec, hint: Option<&ScheduleHint>) -> Result<()> {
        // Resolve explicit maps before the empty-domain shortcut. Even an unused
        // schedule must have compatible spaces and well-formed tile sizes.
        let (explicit, tile) = match hint {
            Some(ScheduleHint::Morph { aff, tile }) => {
                let m = self.restricted_morphism(
                    d,
                    aff,
                    "schedule morphism source lattice does not match recurrence domain lattice",
                    "recurrence domain exceeds schedule morphism source",
                )?;
                (Some(m.graph().clone()), tile.as_deref())
            }
            Some(ScheduleHint::Affine(matrix)) => {
                let (_, denominator) = matrix.clear_denominators();
                let map = self.affine_map(
                    d.raw_coords(),
                    &matrix.scale(&Rat::from(denominator)),
                    &RatVec::zeros(matrix.rows()),
                    &RatMat::zeros(matrix.rows(), self.r.names.len()),
                )?;
                (Some(map), None)
            }
            Some(ScheduleHint::Tile(sizes)) => (None, Some(sizes.as_slice())),
            None => (None, None),
        };
        if let Some(sizes) = tile {
            if sizes.is_empty() || sizes.iter().any(|&n| n == 0 || i64::try_from(n).is_err()) {
                return Err(invalid("tile sizes must be positive integers"));
            }
            if let Some(map) = &explicit {
                let dim = map.map_space().n_range();
                if sizes.len() != dim {
                    return Err(invalid(format!(
                        "tile arity {} does not match schedule dimension {dim}",
                        sizes.len()
                    )));
                }
            }
        }

        let dep = rec.dependencies(d)?;
        let domain = UnionSet::from_set(d.raw_coords().clone());
        if d.is_empty()? {
            self.out
                .rec_schedules
                .push((rec.name, Schedule::from_domain(domain)));
            return Ok(());
        }
        let mut schedule = if let Some(map) = explicit {
            let permutable = self.check_explicit_schedule(&rec, d, &dep, &map, hint)?;
            rec.explicit_schedule(domain, map, permutable)?
        } else {
            rec.auto_schedule(d, domain, &dep)?
        };
        if let Some(sizes) = tile {
            let band = schedule.at([0]);
            if band.kind() == ScheduleNodeKind::Band
                && band.band_n_member() == sizes.len()
                && band.band_is_permutable()
            {
                let values = isl::MultiVal::from_iter(
                    band.band_partial_schedule().set_space(),
                    sizes.iter().map(|&n| self.r.ctx.val(n as i64)),
                );
                schedule = band
                    .band_tile(&values)
                    .map_err(|e| rec.schedule_error(&e))?
                    .schedule()
                    .clone();
            }
        }
        let schedule = rec.mark_coincident(schedule, &dep)?;
        self.out.rec_schedules.push((rec.name, schedule));
        Ok(())
    }

    // Return whether the band can be permuted, a stronger condition than
    // lexicographic causality. Only an explicit request to tile requires both.
    fn check_explicit_schedule(
        &self,
        rec: &Rec,
        d: &Dom,
        dep: &Map,
        map: &Map,
        hint: Option<&ScheduleHint>,
    ) -> Result<bool> {
        let delta = scheduled_pairs(map, dep)?;
        if let Some(ScheduleHint::Morph { aff, .. }) = hint {
            let earlier = Map::lex_lt(map.map_space().range())?;
            let valid = logical_pairs(map, &earlier)?;
            let violated = dep.clone().subtract(valid)?;
            if !violated.is_empty()? {
                return Err(rec.fail(self.schedule_violation(aff, map, violated, None)?));
            }
        } else if !map.clone().domain()?.is_equal(d.raw_coords())? || !strictly_causal(&delta)? {
            return Err(rec.fail("affine schedule hint is not strictly causal"));
        }

        for k in 0..map.map_space().n_range() {
            let negative = delta.clone().order_lt(MapDim::Out, k, MapDim::In, k)?;
            if !negative.is_empty()? {
                if let Some(ScheduleHint::Morph { aff, tile: Some(_) }) = hint {
                    // Pull back to actual dependence edges even for a many-to-one schedule.
                    let violated = dep.clone().intersect(logical_pairs(map, &negative)?)?;
                    return Err(rec.fail(self.schedule_violation(aff, map, violated, Some(k))?));
                }
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn schedule_violation(
        &self,
        aff: &AffExpr,
        map: &Map,
        violated: Map,
        negative_step: Option<usize>,
    ) -> Result<String> {
        let sample = violated
            .wrap()
            .sample_point()?
            .ok_or_else(|| invalid("missing schedule violation witness"))?;
        let dim = map.map_space().n_domain();
        let prod = sample_coords(&sample, 0, dim);
        let cons = sample_coords(&sample, dim, dim);
        let params = sample_parameters(&sample, &self.r.names);
        let name = self.r.program.format_aff(aff);
        if let Some(k) = negative_step {
            return Ok(format!(
                "schedule morphism `{name}` is not tilable: dependence {prod} -> {cons} has negative step in schedule dimension {k}{params}"
            ));
        }

        // Fix the parameters and each endpoint of this very same edge. Keep
        // isl's arbitrary-precision integers throughout the evaluation.
        let mut fixed = map.clone();
        for i in 0..self.r.names.len() {
            fixed = fixed.fix_val(MapDim::Param, i, sample.coordinate(SetDim::Param, i))?;
        }
        let timestamp = |offset: usize| -> Result<String> {
            let mut graph = fixed.clone();
            for i in 0..dim {
                graph = graph.fix_val(MapDim::In, i, sample.coordinate(SetDim::Set, offset + i))?;
            }
            let time = graph
                .range()?
                .sample_point()?
                .ok_or_else(|| invalid("missing schedule timestamp"))?;
            Ok(sample_coords(&time, 0, map.map_space().n_range()))
        };
        let t_prod = timestamp(0)?;
        let t_cons = timestamp(dim)?;
        Ok(format!(
            "schedule morphism `{name}` violates dependence {prod} -> {cons} (schedule {t_prod} is not strictly before {t_cons}){params}"
        ))
    }

    fn analytic(
        &self,
        var: &str,
        dom: &DomExpr,
        d: &Dom,
        e: &Expr,
        ret_ty: &Ty,
        span: Span,
    ) -> Result<AnalyticSumInfo> {
        if (*ret_ty == Ty::Int || (*ret_ty == Ty::Float && !contains_oscillatory_ops(e)))
            && let Some(info) = self.polynomial_info(var, d, e, ret_ty, span)?
        {
            return Ok(info);
        }
        let plan = normalize_oscillatory(
            self.r.program,
            var,
            domain_lattice(self.r.program, dom),
            e,
            ret_ty.clone(),
            &self.vars,
        )
        .map_err(|err| analytic_error(span, err.span, err.reason))?;
        Ok(AnalyticSumInfo {
            span,
            ret_ty: ret_ty.clone(),
            kind: AnalyticKind::Oscillatory(Box::new(plan)),
            scalar_parameters: vec![],
        })
    }
    fn polynomial_info(
        &self,
        var: &str,
        d: &Dom,
        e: &Expr,
        ret_ty: &Ty,
        span: Span,
    ) -> Result<Option<AnalyticSumInfo>> {
        // Runtime scalar coefficients are formal polynomial parameters. Their
        // names are distinct from the integer parameters of the geometric domain.
        let mut coefficients = Vec::new();
        self.collect_coefficients(e, &mut coefficients);
        coefficients.retain(|name| name != var);
        let mut names = self.r.names.clone();
        let mut scalar_parameters = Vec::new();
        for (i, coefficient) in coefficients.iter().enumerate() {
            let mut name = format!("poly_scalar_{i}");
            while names.contains(&name) {
                name.push('_');
            }
            scalar_parameters.push((coefficient.clone(), name.clone()));
            names.push(name);
        }
        let model = build_param_context(self.r.ctx, &names, &[])?;
        let domain = d.raw_coords().clone().align_params(model.space());
        let symbolic = Dom::from_lattice_coords(d.lattice().clone(), names, domain)?;
        let q = match self.polynomial(var, &symbolic, e, &coefficients) {
            Ok(q) => q,
            Err(TypeError {
                kind: K::NotAnalyticIntegrand { reason },
                span: inner,
                ..
            }) => {
                if *ret_ty == Ty::Float {
                    return Ok(None);
                }
                return Err(analytic_error(span, inner, reason));
            }
            Err(err) => return Err(err),
        };
        Ok(Some(AnalyticSumInfo {
            span,
            ret_ty: ret_ty.clone(),
            kind: AnalyticKind::Polynomial(isl::PwQPolynomial::from_piece(
                symbolic.raw_coords().clone(),
                q,
            )),
            scalar_parameters,
        }))
    }
    fn collect_coefficients(&self, expression: &Expr, coefficients: &mut Vec<String>) {
        match &expression.kind {
            ExprKind::Var(name)
                if matches!(self.vars.get(name), Some(Ty::Int | Ty::Float))
                    && !coefficients.contains(name) =>
            {
                coefficients.push(name.clone());
            }
            ExprKind::Unary(_, operand) => self.collect_coefficients(operand, coefficients),
            ExprKind::Binary(_, lhs, rhs) => {
                self.collect_coefficients(lhs, coefficients);
                self.collect_coefficients(rhs, coefficients);
            }
            _ => {}
        }
    }
    #[allow(clippy::many_single_char_names)]
    fn polynomial(
        &self,
        var: &str,
        d: &Dom,
        e: &Expr,
        coefficients: &[String],
    ) -> Result<isl::QPolynomial> {
        use isl::QPolynomial as Q;
        let unsupported = || {
            TypeError::new(
                e.span,
                K::NotAnalyticIntegrand {
                    reason: "integer closed_sum requires a polynomial".into(),
                },
            )
        };
        let s = d.raw_coords().set_space();
        let q = match &e.kind {
            ExprKind::IntLit(n) => Q::val_on_domain(s, *n),
            ExprKind::FloatLit(n) => {
                if !n.is_finite() {
                    return Err(unsupported());
                }
                let bits = n.to_bits();
                let exponent = ((bits >> 52) & 0x7ff) as i64;
                let significand =
                    (bits & ((1 << 52) - 1)) | if exponent == 0 { 0 } else { 1 << 52 };
                let signed = if n.is_sign_negative() {
                    -(significand as i64)
                } else {
                    significand as i64
                };
                let value = self.r.ctx.val(signed) * self.r.ctx.val(exponent.max(1) - 1075).pow2();
                Q::val_on_domain(s, value)
            }
            ExprKind::ParamRef(n) => Q::var_on_domain(
                s,
                SetDim::Param,
                self.r
                    .names
                    .iter()
                    .position(|p| p == n)
                    .ok_or_else(|| unknown(n))?,
            ),
            ExprKind::Var(name) if name != var && coefficients.contains(name) => Q::var_on_domain(
                s,
                SetDim::Param,
                self.r.names.len() + coefficients.iter().position(|n| n == name).unwrap(),
            ),
            ExprKind::LatticeCoord { var: v, axis } if v == var && *axis < d.dim() => {
                Q::var_on_domain(s, SetDim::Set, *axis)
            }
            ExprKind::Unary(UnaryOp::Neg | UnaryOp::IntToFloat, x) => {
                let q = self.polynomial(var, d, x, coefficients)?;
                if matches!(e.kind, ExprKind::Unary(UnaryOp::Neg, _)) {
                    q.neg()?
                } else {
                    q
                }
            }
            ExprKind::Binary(op @ (BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul), a, b) => {
                let (a, b) = (
                    self.polynomial(var, d, a, coefficients)?,
                    self.polynomial(var, d, b, coefficients)?,
                );
                match op {
                    BinaryOp::Add => a.add(b)?,
                    BinaryOp::Sub => a.add(b.neg()?)?,
                    _ => a.mul(b)?,
                }
            }
            _ => return Err(unsupported()),
        };
        Ok(q)
    }
}
fn contains_oscillatory_ops(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Unary(
            UnaryOp::ExpI
            | UnaryOp::Exp
            | UnaryOp::Cos
            | UnaryOp::Sin
            | UnaryOp::Re
            | UnaryOp::Im
            | UnaryOp::Conj,
            _,
        ) => true,
        ExprKind::Unary(_, x) => contains_oscillatory_ops(x),
        ExprKind::Binary(_, a, b) => contains_oscillatory_ops(a) || contains_oscillatory_ops(b),
        _ => false,
    }
}

fn take_expr(e: &mut Expr) -> Box<Expr> {
    Box::new(std::mem::replace(e, Expr::int(0)))
}

// Peel views before checking the operand as a value. A recurrence must still
// see a direct read, and t.at(f).at(g)[h(p)] applies h, then g, then f.
fn fuse_pullbacks(kind: &mut ExprKind) {
    use ExprKind as E;
    let (E::Index { table, .. } | E::AffIndex { table, .. } | E::Pullback { table, .. }) = kind
    else {
        return;
    };
    if !matches!(table.kind, E::Pullback { .. }) {
        return;
    }
    let (mut table, mut aff, index) = match std::mem::replace(kind, E::IntLit(0)) {
        E::Index { table, index } => (table, None, Some(index)),
        E::AffIndex { table, aff, index } => (table, Some(aff), Some(index)),
        E::Pullback { table, aff } => (table, Some(aff), None),
        _ => unreachable!(),
    };
    while let E::Pullback {
        table: source,
        aff: inner,
    } = table.kind
    {
        table = source;
        aff = Some(match aff {
            Some(outer) => Box::new(AffExpr::Then(outer, inner)),
            None => inner,
        });
    }
    let aff = aff.expect("at least one pullback");
    *kind = if let Some(index) = index {
        E::AffIndex { table, aff, index }
    } else {
        E::Pullback { table, aff }
    };
}

impl Checker<'_, '_> {
    fn scoped(
        &mut self,
        names: Vec<String>,
        context: Set,
        promoted: Option<usize>,
        body: &mut Expr,
    ) -> Result<Ty> {
        let mut indices = Vec::with_capacity(self.indices.len());
        for (pos, (var, d)) in self.indices.iter().enumerate() {
            let mut coords = d
                .raw_coords()
                .clone()
                .align_params(context.space())
                .intersect_params(&context)?;
            if promoted == Some(pos) {
                // Keep the index and its new parameters equal in joint access maps.
                for axis in 0..d.dim() {
                    coords = coords.equate(
                        SetDim::Set,
                        axis,
                        SetDim::Param,
                        self.r.names.len() + axis,
                    )?;
                }
            }
            indices.push((
                var.clone(),
                Dom::from_lattice_coords(d.lattice().clone(), names.clone(), coords)?,
            ));
        }
        let resolver = self.r.with_scope(names, context);
        let parent = std::mem::replace(&mut self.r, resolver);
        let old = std::mem::replace(&mut self.indices, indices);
        let result = self.expr(body);
        self.indices = old;
        self.r = parent;
        result
    }

    fn check_bandlimited_pair(&self, x: &Ty, y: &Ty, inner: bool) -> Result<Ty> {
        let (
            Ty::Bandlimited {
                poly: p,
                lattice: l1,
                window: w1,
            },
            Ty::Bandlimited {
                poly: q,
                lattice: l2,
                window: w2,
            },
        ) = (x, y)
        else {
            return Err(invalid("expected bandlimited field"));
        };
        let lattice = self.r.lattice(*l1)?;
        if lattice != self.r.lattice(*l2)? {
            let op = if inner { "inner product" } else { "addition" };
            return Err(invalid(format!(
                "Bandlimited {op} requires matching sampling lattices; use .resample(...) first"
            )));
        }
        let poly = if self.poly_equal(p, q)? {
            p.clone()
        } else {
            PolyExpr::Union(Box::new(p.clone()), Box::new(q.clone()))
        };
        self.check_nyquist(
 &poly,
 *l1,
 "cross-band Nyquist packing failed for spectral union",
 "dual lattice",
 "resample both fields onto a finer sampling lattice (`.resample(...)`) before combining",
 )?;
        if inner {
            return Ok(Ty::Complex);
        }
        self.r.similarity_with_shift("Bandlimited", &poly)?;
        let window = if self.poly_equal(w1, w2)? {
            w1.clone()
        } else {
            PolyExpr::Intersect(Box::new(w1.clone()), Box::new(w2.clone()))
        };
        Ok(Ty::Bandlimited {
            poly,
            lattice: *l1,
            window,
        })
    }

    fn compile_kernel(&mut self, p: &toric_geom::NncPoly, hausdorff: bool) -> Result<()> {
        self.out.compiled_fourier.push(if hausdorff {
            toric_geom::PolyFourier::compile_hausdorff(p)?
        } else {
            toric_geom::PolyFourier::compile(p)?
        });
        self.out.fourier_kernels += 1;
        Ok(())
    }

    fn fourier(&mut self, e: &mut Expr) -> Result<Ty> {
        use ExprKind as E;
        let span = e.span;
        let hausdorff = matches!(e.kind, E::HausdorffFourierEval { .. });
        let (E::FourierEval { poly, arg, inverse }
        | E::HausdorffFourierEval { poly, arg, inverse }) = &mut e.kind
        else {
            unreachable!()
        };
        if let Ok(p) = self.r.constant_poly(poly) {
            let t = self.expr(arg)?;
            self.vector(&t, p.space())?;
            self.compile_kernel(&p, hausdorff)?;
            return Ok(Ty::Complex);
        }
        let op = if hausdorff {
            "hausdorff_fourier"
        } else {
            "fourier"
        };
        let sim = self.r.similarity_with_shift(op, poly)?;
        let ty = self.expr(arg)?;
        self.vector(&ty, sim.base.space())?;
        let Ty::VecR { space, dim } = ty else {
            unreachable!()
        };
        let name = self.fresh_name("xi");
        let m = if hausdorff {
            usize::try_from(sim.base.intrinsic_dim()?).ok()
        } else {
            Some(dim)
        };
        let at = |kind| Expr::with_span(kind, span);
        let binary = |op, a, b| at(E::Binary(op, Box::new(a), Box::new(b)));
        let xi = || at(E::Var(name.clone()));
        let body = if let Some(power) = m {
            self.compile_kernel(&sim.base, hausdorff)?;
            let arg = Box::new(binary(BinaryOp::VecScale, sim.signed_scale, xi()));
            let poly = sim.base_expr;
            let inverse = *inverse;
            let mut current = at(if hausdorff {
                E::HausdorffFourierEval { poly, arg, inverse }
            } else {
                E::FourierEval { poly, arg, inverse }
            });
            if power > 0 {
                let mut scale = sim.abs_scale.clone();
                for _ in 1..power {
                    scale = binary(BinaryOp::Mul, scale, sim.abs_scale.clone());
                }
                current = binary(
                    BinaryOp::Mul,
                    at(E::Unary(UnaryOp::FloatToComplex, Box::new(scale))),
                    current,
                );
            }
            if let Some(elements) = sim.shift {
                let dot = binary(BinaryOp::Dot, at(E::VecLit { space, elements }), xi());
                let tau = std::f64::consts::TAU;
                let phase = binary(
                    BinaryOp::Mul,
                    at(E::FloatLit(if inverse { tau } else { -tau })),
                    dot,
                );
                current = binary(
                    BinaryOp::Mul,
                    at(E::Unary(UnaryOp::ExpI, Box::new(phase))),
                    current,
                );
            }
            current
        } else {
            at(E::ComplexLit(toric_geom::Complex::ZERO))
        };
        *e = at(E::Let {
            name,
            ty: Some(ty),
            value: take_expr(arg),
            body: Box::new(body),
        });
        Ok(Ty::Complex)
    }

    fn field_operator(&self, expression: &mut Expr, x: Ty, y: Ty) -> Result<Ty> {
        let span = expression.span;
        let ExprKind::Binary(op, a, b) = &mut expression.kind else {
            unreachable!()
        };
        Ok(match op {
            BinaryOp::Add | BinaryOp::Sub if matches!(x, Ty::Bandlimited { .. }) => {
                let result = self.check_bandlimited_pair(&x, &y, false)?;
                *expression = Expr::with_span(
                    ExprKind::BandlimitedAdd {
                        lhs: take_expr(a),
                        rhs: take_expr(b),
                        subtract: *op == BinaryOp::Sub,
                    },
                    span,
                );
                result
            }
            BinaryOp::Mul if numeric(&x) && matches!(y, Ty::Bandlimited { .. }) => {
                promote(a, &x, &Ty::Complex);
                *expression = Expr::with_span(
                    ExprKind::BandlimitedScale {
                        scalar: take_expr(a),
                        field: take_expr(b),
                    },
                    span,
                );
                y
            }
            BinaryOp::Mul | BinaryOp::Div if numeric(&y) && matches!(x, Ty::Bandlimited { .. }) => {
                promote(b, &y, &Ty::Complex);

                let mut scalar = take_expr(b);
                if *op == BinaryOp::Div {
                    scalar = Box::new(Expr::with_span(
                        ExprKind::Binary(
                            BinaryOp::Div,
                            Box::new(Expr::complex(toric_geom::Complex::ONE)),
                            scalar,
                        ),
                        span,
                    ));
                }
                *expression = Expr::with_span(
                    ExprKind::BandlimitedScale {
                        scalar,
                        field: take_expr(a),
                    },
                    span,
                );
                x
            }
            _ => {
                return Err(invalid(format!(
                    "invalid {op:?} operands {}, {}",
                    self.r.program.format_ty(&x),
                    self.r.program.format_ty(&y)
                )));
            }
        })
    }

    fn fresh_name(&mut self, prefix: &str) -> String {
        loop {
            let candidate = format!("__toric_{prefix}_{}", self.next_xi);
            self.next_xi += 1;
            if !self.vars.contains_key(&candidate) && !self.r.names.contains(&candidate) {
                break candidate;
            }
        }
    }
    fn coset_vector_type(&self, id: CosetId) -> Result<Ty> {
        let space = self
            .r
            .program
            .lattice(self.r.program.coset(id).superlattice)
            .space;
        Ok(Ty::VecR {
            space,
            dim: self.r.space(space)?.dim(),
        })
    }
    fn index_vector_type(&self, d: &Dom) -> Result<Ty> {
        let space = self
            .r
            .program
            .spaces
            .iter()
            .position(|s| &s.space == d.space())
            .ok_or_else(|| invalid("unknown ambient space"))?;
        Ok(Ty::VecR {
            space: SpaceId(space),
            dim: d.dim(),
        })
    }
    fn vector_operand(&mut self, x: &mut Expr) -> Result<Ty> {
        let span = x.span;
        match self.expr(x)? {
            Ty::Index(dom) => {
                if let ExprKind::Var(name) = &x.kind {
                    x.kind = ExprKind::IndexToVecR(name.clone());
                    return self.infer_binding(x);
                }
                let ty = self.index_vector_type(&self.r.dom(&dom)?)?;
                let name = self.fresh_name("index");
                *x = Expr::with_span(
                    ExprKind::Let {
                        name: name.clone(),
                        ty: Some(Ty::Index(dom)),
                        value: take_expr(x),
                        body: Box::new(Expr::new(ExprKind::IndexToVecR(name))),
                    },
                    span,
                );
                Ok(ty)
            }
            Ty::Coset(id) => {
                *x = Expr::with_span(ExprKind::CosetToVecR(take_expr(x)), span);
                self.coset_vector_type(id)
            }
            t => Ok(t),
        }
    }
    fn unary(&mut self, expression: &mut Expr) -> Result<Ty> {
        let span = expression.span;
        let ExprKind::Unary(op, x) = &mut expression.kind else {
            unreachable!()
        };
        let t = if matches!(op, UnaryOp::Norm | UnaryOp::NormSq) {
            self.vector_operand(x)?
        } else {
            self.expr(x)?
        };
        Ok(match op {
            UnaryOp::NormSq if matches!(t, Ty::VecR { .. }) => {
                let dot = |v: Box<Expr>| {
                    Expr::with_span(ExprKind::Binary(BinaryOp::Dot, v.clone(), v), span)
                };
                *expression = if matches!(x.kind, ExprKind::Var(_) | ExprKind::IndexToVecR(_)) {
                    dot(take_expr(x))
                } else {
                    let name = self.fresh_name("nsq");
                    let body = Box::new(dot(Box::new(Expr::var(&name))));
                    Expr::with_span(
                        ExprKind::Let {
                            name,
                            ty: Some(t),
                            value: take_expr(x),
                            body,
                        },
                        span,
                    )
                };
                Ty::Float
            }
            UnaryOp::NormSq if matches!(t, Ty::Complex | Ty::Bandlimited { .. }) => Ty::Float,
            UnaryOp::Neg if matches!(t, Ty::Bandlimited { .. }) => {
                *expression = Expr::with_span(
                    ExprKind::BandlimitedScale {
                        scalar: Box::new(Expr::complex(toric_geom::Complex::from_real(-1.0))),
                        field: take_expr(x),
                    },
                    span,
                );
                t
            }
            UnaryOp::Neg if numeric(&t) || matches!(t, Ty::Coset(_) | Ty::VecR { .. }) => t,
            UnaryOp::Not if t == Ty::Bool => Ty::Bool,
            UnaryOp::Conj if t == Ty::Complex => Ty::Complex,
            UnaryOp::Re | UnaryOp::Im if t == Ty::Complex => Ty::Float,
            UnaryOp::Norm
                if matches!(t, Ty::Complex | Ty::VecR { .. } | Ty::Bandlimited { .. }) =>
            {
                Ty::Float
            }
            UnaryOp::Exp if matches!(t, Ty::Float | Ty::Complex) => t,
            UnaryOp::Sin | UnaryOp::Cos | UnaryOp::Sqrt if t == Ty::Float => Ty::Float,
            UnaryOp::ExpI | UnaryOp::FloatToComplex if t == Ty::Float => Ty::Complex,
            UnaryOp::IntToFloat if t == Ty::Int => Ty::Float,
            _ => {
                return Err(invalid(format!(
                    "invalid {op:?} operand {}",
                    self.r.program.format_ty(&t)
                )));
            }
        })
    }
}
