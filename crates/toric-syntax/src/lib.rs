#![forbid(unsafe_code)]
//! Surface syntax and source diagnostics for toric programs.

use std::fmt::{self, Write};
use toric_ir::Program;
pub use toric_ir::Span;

#[path = "fmt.rs"]
mod formatter;
mod lower;
mod parser;
mod source_map;
pub use formatter::format_source;
pub use source_map::{SourceMap, append_declarations, append_eval_snippet, parse_file};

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
    parse_source(source, false)
}

fn parse_program_allowing_imports(source: &str) -> Result<Program, Vec<SyntaxError>> {
    parse_source(source, true)
}

fn parse_source(source: &str, allow_imports: bool) -> Result<Program, Vec<SyntaxError>> {
    let (parser, errors) = parser::Parser::new(source);
    let mut program = Program::new();
    let errors = lower::parse(parser, errors, &mut program, |_, _, span| {
        if allow_imports {
            Ok(())
        } else {
            Err(source_map::missing_loader(span))
        }
    });
    if errors.is_empty() {
        Ok(program)
    } else {
        Err(errors)
    }
}

pub fn render_diagnostic(
    source: &str,
    filename: &str,
    span: Span,
    label: &str,
    message: &str,
) -> String {
    render_rich_diagnostic(
        source,
        filename,
        &Diagnostic {
            message: message.into(),
            primary_span: span,
            primary_label: label.into(),
            secondary: Vec::new(),
            notes: Vec::new(),
            helps: Vec::new(),
        },
    )
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub message: String,
    pub primary_span: Span,
    pub primary_label: String,
    pub secondary: Vec<(Span, String)>,
    pub notes: Vec<String>,
    pub helps: Vec<String>,
}

struct Excerpt<'a> {
    text: &'a str,
    line: usize,
    column: usize,
    width: usize,
}

fn excerpt(source: &str, span: Span) -> Excerpt<'_> {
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
    Excerpt {
        text: &source[line_start..line_end],
        line,
        column,
        width,
    }
}

pub fn render_rich_diagnostic(source: &str, filename: &str, diag: &Diagnostic) -> String {
    render(diag, |span| (0, filename, excerpt(source, span)))
}

fn render<'a>(diag: &Diagnostic, lookup: impl Fn(Span) -> (usize, &'a str, Excerpt<'a>)) -> String {
    let (id, filename, primary) = lookup(diag.primary_span);
    let secondary = diag
        .secondary
        .iter()
        .map(|(span, label)| (lookup(*span), label))
        .collect::<Vec<_>>();
    let gutter = secondary
        .iter()
        .fold(primary.line, |max, ((_, _, part), _)| max.max(part.line))
        .to_string()
        .len();
    let pad = " ".repeat(gutter + 2);
    let mut out = format!(
        "error: {}\n  --> {filename}:{}:{}\n{pad}|\n",
        diag.message, primary.line, primary.column
    );
    let annotate = |out: &mut String, part: Excerpt<'_>, marker: &str, label: &str| {
        writeln!(out, " {:>gutter$} | {}", part.line, part.text).unwrap();
        writeln!(
            out,
            "{pad}| {}{} {label}",
            " ".repeat(part.column - 1),
            marker.repeat(part.width)
        )
        .unwrap();
    };
    annotate(&mut out, primary, "^", &diag.primary_label);
    for ((other, path, part), label) in secondary {
        if other != id {
            writeln!(out, "  ::: {path}:{}:{}", part.line, part.column).unwrap();
        }
        annotate(&mut out, part, "-", label);
    }
    for note in &diag.notes {
        writeln!(out, "{pad}= note: {note}").unwrap();
    }
    for help in &diag.helps {
        writeln!(out, "{pad}= help: {help}").unwrap();
    }
    out
}

pub fn render_syntax_error(source: &str, filename: &str, err: &SyntaxError) -> String {
    render_diagnostic(source, filename, err.span, "syntax error", &err.message)
}

pub fn render_type_error(source: &str, filename: &str, err: &toric_typeck::TypeError) -> String {
    render_rich_diagnostic(source, filename, &type_diagnostic(err))
}
fn type_diagnostic(err: &toric_typeck::TypeError) -> Diagnostic {
    use toric_typeck::TypeErrorKind;
    let (message, primary_label) = match &err.kind {
        TypeErrorKind::PreconditionFailed {
            target,
            requirement,
            active_context,
            counterexample,
        } => {
            let mut message =
                format!("parameter precondition `{requirement}` for `{target}` is not satisfied");
            if !counterexample.is_empty() {
                let witness = counterexample
                    .iter()
                    .map(|(k, v)| format!("{k} = {v}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(message, " (counterexample: {witness})").unwrap();
            }
            (
                message,
                format!("unproven under active context `{active_context}`"),
            )
        }
        _ => (type_error_message(err), "type error".into()),
    };
    Diagnostic {
        message,
        primary_label,
        primary_span: err.span,
        secondary: err
            .secondary
            .iter()
            .map(|l| (l.span, l.message.clone()))
            .collect(),
        notes: err.notes.clone(),
        helps: err.helps.clone(),
    }
}

fn morphism_witness(
    reason: &str,
    params: &[(String, i64)],
    points: &[(&str, &toric_geom::MorphismPointWitness)],
) -> String {
    let mut message = reason.to_owned();
    for (i, (name, value)) in params.iter().enumerate() {
        let separator = if i == 0 { " at " } else { ", " };
        write!(message, "{separator}{name} = {value}").unwrap();
    }
    for (label, point) in points {
        write!(
            message,
            "\n  witness {label}: lattice {:?} (ambient {})",
            point.lattice_coords, point.ambient_coords
        )
        .unwrap();
    }
    message
}

fn invalid_morphism(failure: &toric_geom::MorphismFailure) -> String {
    use toric_geom::MorphismFailure;
    match failure {
        MorphismFailure::NotTotalOrNonIntegral { missing_source } => morphism_witness(
            "invalid morphism: no integer image for a source point",
            &missing_source.params,
            &[("source", missing_source)],
        ),
        MorphismFailure::NotSingleValued {
            source,
            first_target,
            second_target,
        } => morphism_witness(
            "invalid morphism: a source point has two images",
            &source.params,
            &[
                ("source", source),
                ("first target", first_target),
                ("second target", second_target),
            ],
        ),
        MorphismFailure::OutOfTarget {
            source,
            target_point,
        } => morphism_witness(
            "invalid morphism: source maps outside the target",
            &source.params,
            &[("source", source), ("target", target_point)],
        ),
        MorphismFailure::InvalidPiecewisePartition { coverage, params } => {
            let mut message = morphism_witness(
                "invalid morphism: match arms do not partition the source",
                params,
                &[],
            );
            write!(message, "\n  witness (ambient coordinates): {coverage}").unwrap();
            message
        }
    }
}

fn bijectivity_failure(failure: &toric_geom::BijectivityFailure) -> String {
    use toric_geom::BijectivityFailure;
    match failure {
        BijectivityFailure::NotInjective(collision) => morphism_witness(
            "morphism is not injective: two source points have the same image",
            &collision.params,
            &[
                ("first source", &collision.first_source),
                ("second source", &collision.second_source),
                ("target", &collision.target_point),
            ],
        ),
        BijectivityFailure::NotSurjective { uncovered_target } => morphism_witness(
            "morphism is not surjective: no preimage for a target point",
            &uncovered_target.params,
            &[("uncovered target", uncovered_target)],
        ),
    }
}

fn type_error_message(err: &toric_typeck::TypeError) -> String {
    use toric_geom::{CoverageError, TilingFailure};
    use toric_typeck::TypeErrorKind;
    fn coordinates<T: fmt::Display>(values: &[T]) -> String {
        format!(
            "[{}]",
            values
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
    let point_text = |point: &toric_geom::RatVec| coordinates(point.as_slice());
    match &err.kind {
        TypeErrorKind::MorphismInvalid { failure } => invalid_morphism(failure),
        TypeErrorKind::MorphismNotBijective { failure } => bijectivity_failure(failure),
        TypeErrorKind::PackingFailed { witness }
        | TypeErrorKind::TilingFailed {
            failure: TilingFailure::Overlap(witness),
        } => {
            let check = if matches!(err.kind, TypeErrorKind::PackingFailed { .. }) {
                "packing"
            } else {
                "tiling"
            };
            format!(
                "{check} failed\n  witness lattice shift: {}\n  witness overlap point: {}",
                point_text(&witness.shift),
                point_text(&witness.overlap_point)
            )
        }
        TypeErrorKind::TilingFailed {
            failure: failure @ TilingFailure::VolumeMismatch { .. },
        } => format!("tiling failed: {failure}"),
        TypeErrorKind::TilingFailed {
            failure:
                TilingFailure::WrongMultiplicity {
                    point,
                    expected,
                    actual,
                },
        } => format!(
            "tiling failed: multiplicity {actual} at {}, expected {expected}",
            point_text(point)
        ),
        TypeErrorKind::PartitionInvalid { coverage, message } => {
            let detail = match coverage {
                Some(CoverageError::Uncovered { point }) => {
                    format!("uncovered point {}", point_text(point))
                }
                Some(CoverageError::OutOfDomain { piece_index, point }) => format!(
                    "piece {piece_index} contains out-of-domain point {}",
                    point_text(point)
                ),
                Some(CoverageError::Overlap {
                    first_piece,
                    second_piece,
                    point,
                }) => format!(
                    "pieces {first_piece} and {second_piece} overlap at {}",
                    point_text(point)
                ),
                None => String::new(),
            };
            if detail.is_empty() {
                message.clone()
            } else {
                format!("{message}\n  {detail}")
            }
        }
        TypeErrorKind::IndexOutOfBounds {
            witness_coords,
            message,
        } => {
            if let Some(coords) = witness_coords {
                format!("{message}\n  witness coordinates: {}", coordinates(coords))
            } else {
                message.clone()
            }
        }
        _ => {
            let text = err.to_string();
            text.split_once(": ")
                .map_or(text.clone(), |(_, message)| message.to_owned())
        }
    }
}
