use super::{Kind, Lower, Node, Result, constant, integer};
use toric_geom::Complex;
use toric_ir::{BinaryOp as B, Expr, ExprKind as E, Ty, UnaryOp};

pub(super) fn comparison(op: &str) -> bool {
    matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=")
}

fn atomic(e: &Expr) -> bool {
    matches!(
        e.kind,
        E::IntLit(_)
            | E::FloatLit(_)
            | E::ComplexLit(_)
            | E::BoolLit(_)
            | E::ParamRef(_)
            | E::Var(_)
            | E::LatticeCoord { .. }
            | E::IndexToVecR(_)
    )
}

fn product(base: &Expr, k: i64) -> Expr {
    if k == 1 {
        base.clone()
    } else {
        Expr::binary(B::Mul, product(base, k / 2), product(base, k - k / 2))
    }
}

fn bind(name: String, value: Expr, body: Expr) -> Expr {
    let span = value.span;
    Expr::with_span(
        E::Let {
            name,
            ty: None,
            value: Box::new(value),
            body: Box::new(body),
        },
        span,
    )
}

impl Lower {
    pub(super) fn fresh(&mut self, prefix: &str) -> String {
        loop {
            let name = format!("__{prefix}_{}", self.serial);
            self.serial += 1;
            if !self.reserved.contains(&name) {
                return name;
            }
        }
    }
    pub(super) fn chain(&mut self, n: &Node) -> Result<E> {
        let mut operands = Vec::new();
        let mut ops = Vec::new();
        let mut first = n;
        while let Kind::Binary(op, left, right) = &first.kind
            && comparison(op)
        {
            operands.push(right.as_ref());
            ops.push(op.as_str());
            first = left;
        }
        operands.push(first);
        let values = operands
            .into_iter()
            .rev()
            .map(|node| self.runtime(node, None))
            .collect::<Result<Vec<_>>>()?;
        let mut values = values.into_iter();
        let mut left = values
            .next()
            .ok_or_else(|| n.error("expected comparison"))?;
        let mut bindings = Vec::new();
        let mut result = None;
        for (idx, (op, mut right)) in ops.iter().rev().zip(values).enumerate() {
            // Keep parameter references visible to branch refinement.
            if idx + 1 < ops.len() && !atomic(&right) {
                let name = self.fresh("cmp");
                if let Some(ty) = self.expr_ty(&right) {
                    self.locals.insert(name.clone(), ty);
                }
                let span = right.span;
                bindings.push((name.clone(), right));
                right = Expr::with_span(E::Var(name), span);
            }
            let pair = Expr::with_span(self.binary_pair(n, op, left, right.clone(), None)?, n.span);
            result = Some(if let Some(prev) = result {
                Expr::binary(B::And, prev, pair)
            } else {
                pair
            });
            left = right;
        }
        let mut body = result.ok_or_else(|| n.error("expected comparison"))?;
        for (name, value) in bindings.into_iter().rev() {
            self.locals.remove(&name);
            body = bind(name, value, body);
        }
        Ok(body.kind)
    }
    pub(super) fn power(&mut self, a: &Node, b: &Node, expected: Option<&Ty>) -> Result<E> {
        let k = constant(b)
            .and_then(|c| integer(&c, b))
            .ok()
            .filter(|k| (0..=64).contains(k))
            .ok_or_else(|| b.error("power exponent must be an integer constant in 0..=64"))?;
        let base = self.runtime(a, expected)?;
        let base = self.promote(base);
        if k == 0 {
            return Ok(match self.expr_ty(&base).as_ref().or(expected) {
                Some(Ty::Complex) => E::ComplexLit(Complex::ONE),
                Some(Ty::Float) => E::FloatLit(1.),
                _ => E::IntLit(1),
            });
        }
        if k == 1 {
            return Ok(base.kind);
        }
        let simple = match &base.kind {
            E::Binary(B::Dot, ..) => true,
            E::Unary(UnaryOp::Neg | UnaryOp::IntToFloat | UnaryOp::FloatToComplex, x) => atomic(x),
            _ => atomic(&base),
        };
        // Small analytic powers must remain visible to closed-sum normalization.
        if simple && k <= 12 {
            return Ok(product(&base, k).kind);
        }
        let name = self.fresh("pow_base");
        let body = self.squares(&name, k);
        Ok(bind(name, base, body).kind)
    }
    fn squares(&mut self, name: &str, k: i64) -> Expr {
        if k == 1 {
            return Expr::var(name);
        }
        let next = self.fresh("pow_sq");
        let square = Expr::binary(B::Mul, Expr::var(name), Expr::var(name));
        let body = self.squares(&next, k / 2);
        bind(
            next,
            square,
            if k % 2 == 0 {
                body
            } else {
                Expr::binary(B::Mul, Expr::var(name), body)
            },
        )
    }
}
