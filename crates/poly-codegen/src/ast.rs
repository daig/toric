use crate::{CodegenError, CodegenResult};
use isl::{AstExpr, AstExprView, AstNode, AstNodeView, AstOp};
use std::fmt::Write;

pub(crate) fn expression(expr: &AstExpr, params: &[String]) -> CodegenResult<String> {
    Ok(match expr.view() {
        AstExprView::Integer(v) => format!("{}i128", crate::math::integer(v)?),
        AstExprView::Identifier(id) => {
            let name = id.name().unwrap_or("");
            if params.iter().any(|p| p == name) {
                format!("(p_{name} as i128)")
            } else {
                name.to_owned()
            }
        }
        AstExprView::Operation { op, arguments } => {
            let args = arguments
                .iter()
                .map(|a| expression(a, params))
                .collect::<CodegenResult<Vec<_>>>()?;
            let binary = |symbol| format!("({} {symbol} {})", args[0], args[1]);
            match op {
                AstOp::Add => binary("+"),
                AstOp::Sub => binary("-"),
                AstOp::Mul => binary("*"),
                AstOp::Div | AstOp::PositiveDivQ => binary("/"),
                AstOp::PositiveDivR | AstOp::ZeroDivR => binary("%"),
                AstOp::FloorDivQ => format!("({}).div_euclid({})", args[0], args[1]),
                AstOp::Minus => format!("(-{})", args[0]),
                AstOp::Eq => binary("=="),
                AstOp::Le => binary("<="),
                AstOp::Lt => binary("<"),
                AstOp::Ge => binary(">="),
                AstOp::Gt => binary(">"),
                AstOp::And | AstOp::AndThen => binary("&&"),
                AstOp::Or | AstOp::OrElse => binary("||"),
                AstOp::Min | AstOp::Max => args[1..].iter().fold(args[0].clone(), |a, b| {
                    format!(
                        "({a}).{}({b})",
                        if op == AstOp::Min { "min" } else { "max" }
                    )
                }),
                AstOp::Select | AstOp::Conditional => {
                    format!("(if {} {{ {} }} else {{ {} }})", args[0], args[1], args[2])
                }
                AstOp::Call => format!("{}({})", args[0], args[1..].join(", ")),
                _ => return Err(CodegenError::Unsupported(format!("AST operation {op:?}"))),
            }
        }
    })
}
pub(crate) fn statements(node: &AstNode, p: &[String], body: &str) -> CodegenResult<String> {
    Ok(match node.view() {
        AstNodeView::Block { children } => children
            .iter()
            .map(|n| statements(n, p, body))
            .collect::<CodegenResult<Vec<_>>>()?
            .join("\n"),
        AstNodeView::For {
            iterator,
            init,
            condition,
            increment,
            body: child,
            ..
        } => {
            let name = iterator.name().unwrap();
            let init = expression(init, p)?;
            let child = statements(child, p, body)?;
            if let (Some(cond), Some(inc)) = (condition, increment) {
                format!(
                    "{{ let mut {name} = {init}; while {} {{ {child} {name} += {}; }} }}",
                    expression(cond, p)?,
                    expression(inc, p)?
                )
            } else {
                format!("{{ let {name} = {init}; {child} }}")
            }
        }
        AstNodeView::If {
            guard,
            then_node,
            else_node,
        } => {
            let mut out = format!(
                "if {} {{ {} }}",
                expression(guard, p)?,
                statements(then_node, p, body)?
            );
            if let Some(other) = else_node {
                write!(out, " else {{ {} }}", statements(other, p, body)?).unwrap();
            }
            out
        }
        AstNodeView::User { expr } => {
            let AstExprView::Operation {
                op: AstOp::Call,
                arguments,
            } = expr.view()
            else {
                return Err(CodegenError::Internal("expected statement call".into()));
            };
            let coords = arguments[1..]
                .iter()
                .map(|a| {
                    expression(a, p).map(|v| {
                        format!("i64::try_from({v}).expect(\"lattice coordinate overflow\")")
                    })
                })
                .collect::<CodegenResult<Vec<_>>>()?;
            format!(
                "{{ let k: [i64; {}] = [{}]; {body} }}",
                coords.len(),
                coords.join(", ")
            )
        }
        AstNodeView::Mark { node, .. } => statements(node, p, body)?,
    })
}
