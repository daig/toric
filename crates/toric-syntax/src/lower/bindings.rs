use super::{Kind, Lower, Node, Result};
use toric_ir::{Expr, ExprKind, Ty};

impl Lower {
    pub(super) fn pattern_let(&mut self, expected: Option<&Ty>, start: usize) -> Result<Expr> {
        let pattern = self.parser.expr(0)?;
        let annotation = if self.parser.eat(":") {
            Some(self.ty()?)
        } else {
            None
        };
        self.parser.expect("=")?;
        let value = self.value(annotation.as_ref())?;
        self.parser.expect(";")?;
        let saved = (
            self.locals.clone(),
            self.coords.clone(),
            self.coset_sum_vars.clone(),
            self.kernels.clone(),
        );
        let mut bindings = Vec::new();
        self.destructure(&pattern, value, annotation, &mut bindings)?;
        let body = self.block(expected);
        (self.locals, self.coords, self.coset_sum_vars, self.kernels) = saved;
        let mut body = body?;
        for (name, ty, value) in bindings.into_iter().rev() {
            body = Expr::with_span(
                ExprKind::Let {
                    name,
                    ty,
                    value: Box::new(value),
                    body: Box::new(body),
                },
                self.parser.since(start),
            );
        }
        Ok(body)
    }

    fn destructure(
        &mut self,
        pattern: &Node,
        value: Expr,
        annotation: Option<Ty>,
        bindings: &mut Vec<(String, Option<Ty>, Expr)>,
    ) -> Result<()> {
        let name = match &pattern.kind {
            Kind::Atom(s) if s == "_" => self.fresh("let"),
            Kind::Atom(s) if s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') => {
                s.clone()
            }
            Kind::Tuple(_) | Kind::List(_) => self.fresh("let"),
            _ => return Err(pattern.error("expected binding pattern")),
        };
        let ty = annotation.clone().or_else(|| self.expr_ty(&value));
        bindings.push((name.clone(), annotation, value));
        self.coords.remove(&name);
        self.coset_sum_vars.remove(&name);
        self.kernels.remove(&name);
        self.locals.remove(&name);
        if let Some(t) = &ty {
            self.locals.insert(name.clone(), t.clone());
        }
        let (items, dim) = match (&pattern.kind, ty) {
            (Kind::Atom(_), _) => return Ok(()),
            (Kind::Tuple(items), Some(Ty::Tuple(fields))) => (items, fields.len()),
            (Kind::List(items), Some(Ty::Index(dom))) => (
                items,
                self.program.lattice(self.dom_lattice(&dom)).lattice.dim(),
            ),
            (Kind::List(items), Some(Ty::VecR { dim, .. })) => (items, dim),
            (Kind::List(items), Some(Ty::Coset(id))) => (
                items,
                self.program
                    .lattice(self.program.coset(id).superlattice)
                    .lattice
                    .dim(),
            ),
            _ => return Err(pattern.error("pattern does not match value type")),
        };
        if items.len() != dim {
            return Err(pattern.error("pattern dimension mismatch"));
        }
        for (axis, item) in items.iter().enumerate() {
            if item.atom() == Some("_") {
                continue;
            }
            let field = if matches!(pattern.kind, Kind::Tuple(_)) {
                ExprKind::TupleField(Box::new(Expr::var(&name)), axis)
            } else if matches!(self.locals.get(&name), Some(Ty::Index(_))) {
                ExprKind::LatticeCoord {
                    var: name.clone(),
                    axis,
                }
            } else {
                ExprKind::VecCoord {
                    vec: Box::new(self.promote(Expr::var(&name))),
                    axis,
                }
            };
            self.destructure(item, Expr::with_span(field, item.span), None, bindings)?;
        }
        Ok(())
    }
}
