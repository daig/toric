use super::{Kind, Lower, Node, Presburger, Result, SyntaxError, reference};
use poly_ir::{
    AffCoordMode, AffDef, AffExpr, AffId, DomExpr, ExplainTarget, Expr, ExprKind, IndexExpr,
    LatticeId, ParamConstraint, Span, Ty,
};

type Signature = (DomExpr, DomExpr);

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
        let old = self.aff_locals.insert(name.clone(), expr);
        let body = self.block(expected);
        if let Some(previous) = old {
            self.aff_locals.insert(name, previous);
        } else {
            self.aff_locals.remove(&name);
        }
        body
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
        let mut names = self.parser.names()?;
        let error = |message| SyntaxError {
            span: self.parser.since(start),
            message,
        };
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

    pub(super) fn aff_expr(&mut self, n: &Node) -> Result<AffExpr> {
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
