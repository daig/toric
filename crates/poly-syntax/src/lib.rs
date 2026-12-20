#![forbid(unsafe_code)]
//! Surface syntax and source diagnostics for poly programs.

use poly_ir::Program;
pub use poly_ir::Span;
use std::fmt;

mod lower;
mod parser;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SyntaxError {
    pub span: Span,
    pub message: String,
}

impl fmt::Display for SyntaxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}..{}: {}",
            self.span.start, self.span.end, self.message
        )
    }
}
impl std::error::Error for SyntaxError {}

pub fn parse_program(source: &str) -> Result<Program, Vec<SyntaxError>> {
    parser::Parser::new(source)
        .and_then(lower::parse)
        .map_err(|err| vec![err])
}

pub fn render_diagnostic(
    source: &str,
    filename: &str,
    span: Span,
    label: &str,
    message: &str,
) -> String {
    let mut start = span.start.min(source.len());
    while !source.is_char_boundary(start) {
        start -= 1;
    }
    let line_start = source[..start].rfind('\n').map_or(0, |i| i + 1);
    let line_end = source[start..]
        .find('\n')
        .map_or(source.len(), |i| start + i);
    let line = source[..line_start].bytes().filter(|&b| b == b'\n').count() + 1;
    let column = source[line_start..start].chars().count() + 1;
    let mut end = span.end.max(start).min(line_end);
    while !source.is_char_boundary(end) {
        end -= 1;
    }
    let width = source[start..end].chars().count().max(1);
    let gutter = line.to_string().len();
    format!(
        "error: {message}\n {pad:>gutter$}--> {filename}:{line}:{column}\n {pad:>gutter$} |\n {line:>gutter$} | {}\n {pad:>gutter$} | {}{} {label}\n",
        &source[line_start..line_end],
        " ".repeat(column - 1),
        "^".repeat(width),
        pad = ""
    )
}

pub fn render_syntax_error(source: &str, filename: &str, err: &SyntaxError) -> String {
    render_diagnostic(source, filename, err.span, "syntax error", &err.message)
}

pub fn render_type_error(source: &str, filename: &str, err: &poly_typeck::TypeError) -> String {
    use poly_typeck::TypeErrorKind;
    let message = match &err.kind {
        TypeErrorKind::PackingFailed { witness } => {
            let format_point = |point: &poly_geom::RatVec| {
                format!(
                    "[{}]",
                    point
                        .as_slice()
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            };
            format!(
                "packing failed\n  witness lattice shift: {}\n  witness overlap point: {}",
                format_point(&witness.shift),
                format_point(&witness.overlap_point)
            )
        }
        TypeErrorKind::IndexOutOfBounds {
            witness_coords,
            message,
        } => {
            if let Some(coords) = witness_coords {
                format!("{message}\n  witness coordinates: {coords:?}")
            } else {
                message.clone()
            }
        }
        _ => {
            let text = err.to_string();
            text.split_once(": ")
                .map_or(text.clone(), |(_, message)| message.to_owned())
        }
    };
    render_diagnostic(source, filename, err.span, "type error", &message)
}
