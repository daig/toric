use super::{
    Kind, Lower, Node, Presburger, Result, SyntaxError, expected_layout, param_aff, reference,
};
use std::collections::BTreeSet;
use toric_geom::{AmbientSpace, Lattice};
use toric_ir::{
    AffCoordMode, AffDef, AffExpr, AffId, DomExpr, ExplainTarget, Expr, ExprKind, IndexExpr,
    LatticeId, LayoutHint, ParamAff, ParamConstraint, Span, Ty, format_fiber_param,
};

type Signature = (DomExpr, DomExpr);

pub(super) struct FiberScope {
    var: String,
    dom: DomExpr,
    dim: usize,
    param_names: Option<Vec<String>>,
}

impl FiberScope {
    fn point(&mut self, serial: &mut usize, reserved: &BTreeSet<String>) -> Vec<ParamAff> {
        let names = self.param_names.get_or_insert_with(|| {
            loop {
                let uid = *serial;
                *serial += 1;
                let names: Vec<_> = (0..self.dim)
                    .map(|axis| format_fiber_param(&self.var, uid, axis))
                    .collect();
                if names.iter().all(|name| !reserved.contains(name)) {
                    break names;
                }
            }
        });
        names.iter().map(ParamAff::var).collect()
    }

    fn wrap(self, body: Expr) -> Expr {
        let Some(param_names) = self.param_names else {
            return body;
        };
        let span = body.span;
        Expr::with_span(
            ExprKind::WithIndexParams {
                index: self.var,
                dom: Box::new(self.dom),
                param_names,
                body: Box::new(body),
            },
            span,
        )
    }
}

#[derive(Default)]
pub(super) struct FiberBindings(Vec<(FiberScope, Expr)>);

impl FiberBindings {
    // A match can use the same affine point in complementary arm domains.
    // Independent parameters would lose that equality during partition checks.
    fn affine_point(&mut self, value: &Expr) -> Option<&mut FiberScope> {
        let ExprKind::AffApply { aff, arg } = &value.kind else {
            return None;
        };
        self.0.iter_mut().find_map(|(scope, previous)| {
            let ExprKind::AffApply {
                aff: other,
                arg: input,
            } = &previous.kind
            else {
                return None;
            };
            (aff == other
                && arg.offset == input.offset
                && arg.var_terms == input.var_terms
                && arg.param_terms == input.param_terms)
                .then_some(scope)
        })
    }

    pub(super) fn wrap(self, mut kind: ExprKind, span: Span) -> ExprKind {
        for (scope, value) in self.0.into_iter().rev() {
            kind = ExprKind::Let {
                name: scope.var.clone(),
                ty: None,
                value: Box::new(value),
                body: Box::new(scope.wrap(Expr::with_span(kind, span))),
            };
        }
        kind
    }
}

fn check_dim(node: &Node, expected: usize, actual: usize) -> Result<()> {
    if actual != expected {
        return Err(node.error(format!(
            "fiber target expects {expected} coordinates, got {actual}"
        )));
    }
    Ok(())
}

fn make_pullback(table: Expr, outer_aff: AffExpr) -> ExprKind {
    // Read from the outer view first, then map into the original table.
    if let ExprKind::Pullback { table, aff } = table.kind {
        ExprKind::Pullback {
            table,
            aff: Box::new(AffExpr::Then(Box::new(outer_aff), aff)),
        }
    } else {
        ExprKind::Pullback {
            table: Box::new(table),
            aff: Box::new(outer_aff),
        }
    }
}

// Normalize method and free calls without copying their operand trees.
fn combinator(n: &Node) -> Option<(&str, &Node, &[Node])> {
    let Kind::Call(base, args) = &n.kind else {
        return None;
    };
    let (name, first, rest) = match &base.kind {
        Kind::Field(recv, method) => (method.as_str(), recv.as_ref(), args.as_slice()),
        Kind::Atom(name) => {
            let (first, rest) = args.split_first()?;
            (name.as_str(), first, rest)
        }
        _ => return None,
    };
    matches!(
        name,
        "Aff::id" | "then" | "compose" | "inv" | "restrict" | "onto_image" | "with_target"
    )
    .then_some((name, first, rest))
}

impl Lower {
    pub(super) fn named_aff(
        &mut self,
        name: String,
        param_constraints: Vec<ParamConstraint>,
        start: usize,
    ) -> Result<ExplainTarget> {
        let (signature, expr) = self.aff_body()?;
        let (source, target) = signature.unwrap_or_else(|| self.program.aff_endpoints(&expr));
        let id = AffId(self.program.affs.len());
        self.program.affs.push(AffDef {
            name,
            params: self.params.clone(),
            param_constraints,
            source,
            target,
            expr,
            span: self.parser.since(start),
        });
        Ok(ExplainTarget::Aff(id))
    }

    pub(super) fn local_aff(&mut self, expected: Option<&Ty>) -> Result<Expr> {
        let span = self.parser.span();
        let name = self.parser.name()?;
        if self.parser.peek() == "[" {
            return Err(self
                .parser
                .error("local `aff` declarations inherit enclosing Stage-1 parameters"));
        }
        let (signature, mut expr) = self.aff_body()?;
        // Local names expand directly, so no AffDef will enforce their signature.
        if let Some((source, target)) = signature {
            let (actual_source, actual_target) = self.program.aff_endpoints(&expr);
            if source != actual_source {
                return Err(SyntaxError {
                    span,
                    message: "local `aff` source differs from its signature".into(),
                });
            }
            if target != actual_target {
                expr = AffExpr::WithTarget {
                    aff: Box::new(expr),
                    target: Box::new(target),
                };
            }
        }
        self.scoped([(name.as_str(), name.as_str())], |lower| {
            lower.aff_locals.insert(name.clone(), expr);
            lower.block(expected)
        })
    }

    fn aff_body(&mut self) -> Result<(Option<Signature>, AffExpr)> {
        let signature = if self.parser.eat(":") {
            let source = self.parser.expr(0)?;
            self.parser.expect("->")?;
            let target = self.parser.expr(0)?;
            Some((self.dom(&source)?.1, self.dom(&target)?.1))
        } else {
            None
        };
        self.parser.expect("=")?;
        let expr = if matches!(self.parser.peek(), "[" | "ambient" | "match") {
            let Some((source, target)) = &signature else {
                return Err(self.parser.error(
                    "coordinate and match morphisms require an explicit `: SourceDom -> TargetDom` signature",
                ));
            };
            let mode = if self.parser.eat("ambient") {
                AffCoordMode::Ambient
            } else {
                AffCoordMode::Component
            };
            let piecewise = self.parser.eat("match");
            let names = self.aff_binders(source)?;
            if piecewise {
                self.aff_match(source, target, &names, mode)?
            } else {
                self.parser.expect("->")?;
                let outputs = self.parser.expr(0)?;
                self.aff_coordinates(source, target, &names, mode, &outputs)?
            }
        } else {
            let node = self.parser.expr(0)?;
            self.aff_expr(&node)?
        };
        self.parser.expect(";")?;
        Ok((signature, expr))
    }

    fn aff_binders(&mut self, source: &DomExpr) -> Result<Vec<String>> {
        let start = self.parser.span().start;
        let names = self.parser.names()?;
        self.check_aff_binders(source, names, self.parser.since(start))
    }

    fn check_aff_binders(
        &self,
        source: &DomExpr,
        mut names: Vec<String>,
        span: Span,
    ) -> Result<Vec<String>> {
        let error = |message| SyntaxError { span, message };
        let dim = self.program.lattice(self.dom_lattice(source)).lattice.dim();
        if names.len() != dim {
            return Err(error(format!(
                "input dimension mismatch: expected {dim} coordinates"
            )));
        }
        let mut seen = std::collections::BTreeSet::new();
        for name in &mut names {
            if name == "_" {
                // Keep the axis position without introducing a usable identifier.
                name.clear();
            } else if !seen.insert(name.as_str()) {
                return Err(error(format!("duplicate coordinate name `{name}`")));
            }
        }
        Ok(names)
    }

    fn aff_coordinates(
        &self,
        source: &DomExpr,
        target: &DomExpr,
        names: &[String],
        mode: AffCoordMode,
        node: &Node,
    ) -> Result<AffExpr> {
        let outputs = node.list()?;
        let dim = self.program.lattice(self.dom_lattice(target)).lattice.dim();
        if outputs.len() != dim {
            return Err(node.error(format!(
                "output dimension mismatch: expected {dim} coordinates"
            )));
        }
        let param_names: Vec<_> = self.params.iter().map(|p| p.name.clone()).collect();
        let lower = Presburger {
            names,
            params: &param_names,
        };
        let outputs = outputs
            .iter()
            .map(|out| lower.expr(out))
            .collect::<Result<_>>()?;
        Ok(AffExpr::QuasiAffine {
            source: Box::new(source.clone()),
            target: Box::new(target.clone()),
            param_names,
            outputs,
            mode,
        })
    }

    fn aff_match(
        &mut self,
        source: &DomExpr,
        target: &DomExpr,
        names: &[String],
        mode: AffCoordMode,
    ) -> Result<AffExpr> {
        self.parser.expect("in")?;
        let header = self.parser.expr(0)?;
        if self.dom(&header)?.1 != *source {
            return Err(header.error("match domain must equal the declared morphism source"));
        }
        self.parser.expect("{")?;
        let mut arms = Vec::new();
        while !self.parser.eat("}") {
            self.parser.expect("|")?;
            let domain = self.parser.expr(4)?;
            let (lattice, arm_dom) = self.dom(&domain)?;
            if self.program.lattice(lattice).lattice.dim() != names.len() {
                return Err(domain.error("match arm input dimension mismatch"));
            }
            self.parser.expect("=>")?;
            let body = self.parser.expr(0)?;
            let arm = if matches!(body.kind, Kind::List(_)) {
                self.aff_coordinates(&arm_dom, target, names, mode, &body)?
            } else {
                self.aff_expr(&body)?
            };
            arms.push((arm_dom, arm));
            if !self.parser.eat(",") {
                self.parser.expect("}")?;
                break;
            }
        }
        Ok(AffExpr::Piecewise {
            source: Box::new(source.clone()),
            target: Box::new(target.clone()),
            arms,
        })
    }

    // An explicit `in D` supplies the lattice and bounds. Bare vectors denote
    // standard integer coordinates, restricted to the table by the checker.
    fn inline_endpoint<'a>(&mut self, node: &'a Node) -> Result<(&'a Node, DomExpr)> {
        if let Kind::Binary(op, coords, domain) = &node.kind
            && op == "in"
        {
            return Ok((coords, self.dom(domain)?.1));
        }
        let dim = node.list()?.len();
        let lattice = Lattice::standard(AmbientSpace::euclidean(dim));
        Ok((node, DomExpr::Universe(self.intern_lattice(lattice, None))))
    }

    fn inline_aff(&mut self, input: &Node, output: &Node) -> Result<AffExpr> {
        let (binders, source) = self.inline_endpoint(input)?;
        let (outputs, target) = self.inline_endpoint(output)?;
        let names = binders
            .list()?
            .iter()
            .map(|n| {
                n.atom()
                    .filter(|s| s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_'))
                    .map(str::to_owned)
                    .ok_or_else(|| n.error("expected coordinate name"))
            })
            .collect::<Result<_>>()?;
        let names = self.check_aff_binders(&source, names, binders.span)?;
        self.aff_coordinates(&source, &target, &names, AffCoordMode::Component, outputs)
    }

    pub(super) fn aff_expr(&mut self, n: &Node) -> Result<AffExpr> {
        if let Kind::Binary(op, input, output) = &n.kind
            && op == "->"
        {
            return self.inline_aff(input, output);
        }
        if let Some((op, first, args)) = combinator(n) {
            return Ok(match (op, args) {
                ("Aff::id", []) => AffExpr::Identity(Box::new(self.dom(first)?.1)),
                ("then", [next]) => AffExpr::Then(
                    Box::new(self.aff_expr(first)?),
                    Box::new(self.aff_expr(next)?),
                ),
                ("compose", [prev]) => AffExpr::Then(
                    Box::new(self.aff_expr(prev)?),
                    Box::new(self.aff_expr(first)?),
                ),
                ("inv", []) => AffExpr::Inverse(Box::new(self.aff_expr(first)?)),
                ("restrict", [sub]) => AffExpr::Restrict {
                    aff: Box::new(self.aff_expr(first)?),
                    subdomain: Box::new(self.dom(sub)?.1),
                },
                ("onto_image", []) => AffExpr::OntoImage(Box::new(self.aff_expr(first)?)),
                ("with_target", [target]) => AffExpr::WithTarget {
                    aff: Box::new(self.aff_expr(first)?),
                    target: Box::new(self.dom(target)?.1),
                },
                _ => return Err(n.error(format!("incorrect argument count for `{op}`"))),
            });
        }
        let (name, args) = reference(n)?;
        if let Some(local) = self.aff_locals.get(name) {
            if n.atom().is_none() {
                return Err(n.error("local `aff` references do not take parameter arguments"));
            }
            return Ok(local.clone());
        }
        let Some(i) = self.program.affs.iter().position(|a| a.name == name) else {
            return Err(n.error(format!("unknown morphism `{name}`")));
        };
        Ok(AffExpr::Ref {
            id: AffId(i),
            param_args: self.reference_args(args, &self.program.affs[i].params, n)?,
        })
    }

    pub(super) fn aff_domain(
        &mut self,
        node: &Node,
        recv: &Node,
        method: &str,
        args: &[Node],
    ) -> Result<(LatticeId, DomExpr)> {
        let aff = Box::new(self.aff_expr(recv)?);
        let (source, target) = self.program.aff_lattices(&aff);
        if method == "fiber" {
            let dim = self.program.lattice(target).lattice.dim();
            let point = self.fiber_point(node, args, dim)?;
            return Ok((source, DomExpr::Fiber { aff, point }));
        }
        let dom = Box::new(match (method, args) {
            ("image", []) => self.program.aff_endpoints(&aff).0,
            (_, [sub]) => self.dom(sub)?.1,
            ("image", _) => return Err(node.error("image expects zero or one domain")),
            _ => return Err(node.error("preimage expects one domain")),
        });
        Ok(if method == "image" {
            (target, DomExpr::Image { aff, dom })
        } else {
            (source, DomExpr::Preimage { aff, dom })
        })
    }

    pub(super) fn push_fiber_scope(&mut self, var: &str, dom: &DomExpr) {
        self.fiber_scopes.push(FiberScope {
            var: self.locals.ir_name(var).into(),
            dom: dom.clone(),
            dim: self.program.lattice(self.dom_lattice(dom)).lattice.dim(),
            param_names: None,
        });
    }

    pub(super) fn finish_fiber_scopes(&mut self, depth: usize, body: Result<Expr>) -> Result<Expr> {
        self.fiber_scopes
            .drain(depth..)
            .rev()
            .fold(body, |body, scope| body.map(|expr| scope.wrap(expr)))
    }

    // Only a runtime consumer can bind a computed point. Take its pending
    // bindings out before lowering the body (which may have domains of its own).
    pub(super) fn runtime_domain(
        &mut self,
        node: &Node,
        bindings: &mut FiberBindings,
    ) -> Result<DomExpr> {
        let outer = self
            .pending_fiber_bindings
            .replace(std::mem::take(bindings));
        let dom = self.dom(node);
        *bindings = std::mem::replace(&mut self.pending_fiber_bindings, outer)
            .expect("runtime domain owns a binding list");
        Ok(dom?.1)
    }

    fn fiber_var(&self, args: &[Node], coords: &[Node]) -> Option<usize> {
        let active = |var: &str| {
            matches!(self.locals.get(var), Some(Ty::Index(_)))
                && !self.locals.views.contains_key(var)
        };
        if let [single] = args
            && let Some(var) = single.atom()
            && active(var)
        {
            let var = self.locals.ir_name(var);
            return self.fiber_scopes.iter().rposition(|scope| scope.var == var);
        }
        let (var, _) = self.coords.get(coords.first()?.atom()?)?;
        if !active(var)
            || !coords.iter().enumerate().all(|(axis, item)| {
                item.atom()
                    .and_then(|c| self.coords.get(c))
                    .is_some_and(|(v, i)| v == var && *i == axis)
            })
        {
            return None;
        }
        let var = self.locals.ir_name(var);
        self.fiber_scopes
            .iter()
            .rposition(|scope| scope.var == var && scope.dim == coords.len())
    }

    fn fiber_point(&mut self, node: &Node, args: &[Node], dim: usize) -> Result<Vec<ParamAff>> {
        let coords = match args {
            [
                Node {
                    kind: Kind::List(items),
                    ..
                },
            ] => items.as_slice(),
            _ => args,
        };
        if let Some(pos) = self.fiber_var(args, coords) {
            let scope = &mut self.fiber_scopes[pos];
            check_dim(node, dim, scope.dim)?;
            return Ok(scope.point(&mut self.serial, &self.reserved));
        }
        if let Ok(point) = coords.iter().map(param_aff).collect::<Result<Vec<_>>>()
            && point.iter().flat_map(|a| &a.terms).all(|(name, _)| {
                self.params.iter().any(|p| p.name == *name)
                    && !self.locals.contains_key(name)
                    && !self.coords.contains_key(name)
            })
        {
            check_dim(node, dim, point.len())?;
            return Ok(point);
        }
        let [single] = args else {
            return Err(
                node.error("fiber expects affine Stage-1 coordinates or a single runtime Index")
            );
        };
        let mut pending = self.pending_fiber_bindings.take().ok_or_else(|| {
            node.error("a computed fiber point requires a runtime Index inside card, a comprehension or a table match")
        })?;
        let result = self.computed_fiber_point(single, dim, &mut pending);
        self.pending_fiber_bindings = Some(pending);
        result
    }

    fn computed_fiber_point(
        &mut self,
        node: &Node,
        dim: usize,
        pending: &mut FiberBindings,
    ) -> Result<Vec<ParamAff>> {
        let value = self.runtime(node, None)?;
        let Some(Ty::Index(dom)) = self.expr_ty(&value) else {
            return Err(node.error("fiber expects affine Stage-1 coordinates or a runtime Index"));
        };
        check_dim(
            node,
            dim,
            self.program.lattice(self.dom_lattice(&dom)).lattice.dim(),
        )?;
        if let Some(scope) = pending.affine_point(&value) {
            return Ok(scope.point(&mut self.serial, &self.reserved));
        }
        let mut scope = FiberScope {
            var: self.fresh("fib_idx"),
            dom,
            dim,
            param_names: None,
        };
        let point = scope.point(&mut self.serial, &self.reserved);
        pending.0.push((scope, value));
        Ok(point)
    }

    pub(super) fn table_morphism(
        &mut self,
        name: &str,
        table: &Node,
        aff: &Node,
        expected: Option<&Ty>,
        layout: Option<LayoutHint>,
    ) -> Result<ExprKind> {
        let table = self.runtime(table, None)?;
        let aff = self.aff_expr(aff)?;
        if name != "push_add" {
            return Ok(make_pullback(table, aff));
        }
        let layout = layout
            .or_else(|| expected_layout(expected))
            .unwrap_or_else(|| self.default_dom_layout(&self.program.aff_endpoints(&aff).1));
        Ok(ExprKind::PushAdd {
            table: Box::new(table),
            aff: Box::new(aff),
            layout,
        })
    }

    pub(super) fn try_aff_call<'a>(
        &mut self,
        n: &'a Node,
    ) -> Result<Option<(AffExpr, &'a [Node])>> {
        let Kind::Call(base, args) = &n.kind else {
            return Ok(None);
        };
        if combinator(base).is_none() {
            let name = match &base.kind {
                Kind::Index(recv, _) => recv.atom(),
                _ => base.atom(),
            };
            let Some(name) = name else {
                return Ok(None);
            };
            let known_aff = self.aff_locals.contains_key(name)
                || self.program.affs.iter().any(|a| a.name == name);
            if !known_aff
                || self.locals.contains_key(name)
                || self.coords.contains_key(name)
                || self.kernels.contains_key(name)
                || self.program.function(name).is_some()
                || self.function_names.contains(name)
            {
                return Ok(None);
            }
        }
        Ok(Some((self.aff_expr(base)?, args)))
    }

    pub(super) fn apply_aff(
        &mut self,
        mut aff: AffExpr,
        mut args: &[Node],
        span: Span,
        table: Option<Expr>,
    ) -> Result<ExprKind> {
        // Keep a single relation all the way to the original argument. Recursive
        // table reads need this relation to infer their schedule dependencies.
        while let [single] = args
            && let Some((inner, inputs)) = self.try_aff_call(single)?
        {
            aff = AffExpr::Then(Box::new(inner), Box::new(aff));
            args = inputs;
        }
        let (source, _) = self.program.aff_lattices(&aff);
        let lattice = &self.program.lattice(source).lattice;
        let dim = lattice.dim();
        let direct = self.index(args, lattice, span);
        let aff = Box::new(aff);
        match (direct, args) {
            (Ok(index), _) => Ok(match table {
                Some(table) => ExprKind::AffIndex {
                    table: Box::new(table),
                    aff,
                    index,
                },
                None => ExprKind::AffApply { aff, arg: index },
            }),
            (Err(error), [single]) => {
                let value = self.runtime(single, None)?;
                if self
                    .expr_ty(&value)
                    .is_some_and(|ty| !matches!(ty, Ty::Index(_)))
                {
                    return Err(error);
                }
                if let Some(table) = table {
                    return Ok(self.bind_computed_index(
                        table,
                        value,
                        dim,
                        single.span,
                        span,
                        Some(aff),
                    ));
                }
                let name = self.fresh("aff_arg");
                let mut index = IndexExpr::var(&name, dim);
                index.span = single.span;
                Ok(ExprKind::Let {
                    name,
                    ty: None,
                    value: Box::new(value),
                    body: Box::new(Expr::with_span(
                        ExprKind::AffApply { aff, arg: index },
                        span,
                    )),
                })
            }
            (Err(error), _) => Err(error),
        }
    }

    pub(super) fn bind_computed_index(
        &mut self,
        table: Expr,
        value: Expr,
        dim: usize,
        arg_span: Span,
        span: Span,
        aff: Option<Box<AffExpr>>,
    ) -> ExprKind {
        let name = self.fresh("idx_arg");
        let mut index = IndexExpr::var(&name, dim);
        index.span = arg_span;
        let wrap_table = !matches!(table.kind, ExprKind::Var(_));
        let (tbl_binding, table_ref) = if wrap_table {
            let tbl_name = self.fresh("idx_tbl");
            let var = Expr::with_span(ExprKind::Var(tbl_name.clone()), table.span);
            (Some((tbl_name, table)), var)
        } else {
            (None, table)
        };
        let access = match aff {
            Some(aff) => ExprKind::AffIndex {
                table: Box::new(table_ref),
                aff,
                index,
            },
            None => ExprKind::Index {
                table: Box::new(table_ref),
                index,
            },
        };
        let inner = ExprKind::Let {
            name,
            ty: None,
            value: Box::new(value),
            body: Box::new(Expr::with_span(access, span)),
        };
        if let Some((tbl_name, tbl_expr)) = tbl_binding {
            ExprKind::Let {
                name: tbl_name,
                ty: None,
                value: Box::new(tbl_expr),
                body: Box::new(Expr::with_span(inner, span)),
            }
        } else {
            inner
        }
    }
}
