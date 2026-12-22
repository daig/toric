#![forbid(unsafe_code)]
// Public diagnostics carry geometric witnesses by value.
#![allow(clippy::result_large_err)]
//! Static verification of the geometric and runtime stages of toric IR.

use std::fmt;
use toric_geom::{
    BijectivityFailure, CoverageError, MorphismFailure, OverlapWitness, TilingFailure,
};
use toric_ir::{Program, Span, Ty};

mod checker;
mod geometry;
pub use geometry::{
    GeometryCache, SimilaritySpec, build_param_context, extend_index_param_context,
    extend_param_context, refine_param_condition, resolve_aff_expr, resolve_dom_expr,
    resolve_poly_expr, resolve_similarity_expr,
};

#[derive(Clone, Copy, Debug)]
pub struct TypeckOptions {
    pub max_operations: u64,
}
impl Default for TypeckOptions {
    fn default() -> Self {
        Self {
            max_operations: 500_000,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiagnosticLabel {
    pub span: Span,
    pub message: String,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeError {
    pub secondary: Vec<DiagnosticLabel>,
    pub notes: Vec<String>,
    pub helps: Vec<String>,
    pub span: Span,
    pub kind: TypeErrorKind,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeErrorKind {
    PreconditionFailed {
        target: String,
        requirement: String,
        active_context: String,
        counterexample: Vec<(String, String)>,
    },
    UnknownIdentifier(String),
    TypeMismatch {
        expected: String,
        actual: String,
    },
    InvalidOperation(String),
    GeoError(String),
    QuotaExceeded {
        max_operations: u64,
    },
    PackingFailed {
        witness: OverlapWitness,
    },
    TilingFailed {
        failure: TilingFailure,
    },
    IndexOutOfBounds {
        witness_coords: Option<Vec<i64>>,
        message: String,
    },
    PartitionInvalid {
        coverage: Option<CoverageError>,
        message: String,
    },
    RecurrenceCycle {
        table: String,
        message: String,
    },
    NotAnalyticIntegrand {
        reason: String,
    },
    NonInjectiveLayout {
        message: String,
    },
    MorphismInvalid {
        failure: MorphismFailure,
    },
    MorphismNotBijective {
        failure: BijectivityFailure,
    },
    PredicateFailed {
        message: String,
    },
}
impl fmt::Display for TypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}..{}: ", self.span.start, self.span.end)?;
        match &self.kind {
            TypeErrorKind::PreconditionFailed {
                target,
                requirement,
                counterexample,
                ..
            } => {
                write!(f, "reference to {target} requires `{requirement}`")?;
                if target.starts_with("dilation `") {
                    f.write_str(" (dilation parameter must be positive)")?;
                }
                if !counterexample.is_empty() {
                    let values = counterexample
                        .iter()
                        .map(|(name, value)| format!("{name} = {value}"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    write!(f, " (counterexample: {values})")?;
                }
                Ok(())
            }
            TypeErrorKind::UnknownIdentifier(name) => write!(f, "unknown identifier {name}"),
            TypeErrorKind::TypeMismatch { expected, actual } => {
                write!(f, "expected {expected}, got {actual}")
            }
            TypeErrorKind::InvalidOperation(s) | TypeErrorKind::GeoError(s) => f.write_str(s),
            TypeErrorKind::QuotaExceeded { max_operations } => {
                write!(f, "operation quota of {max_operations} exceeded")
            }
            TypeErrorKind::PackingFailed { witness } => write!(f, "packing failed: {witness}"),
            TypeErrorKind::TilingFailed { failure } => write!(f, "tiling failed: {failure}"),
            TypeErrorKind::IndexOutOfBounds {
                message,
                witness_coords,
            } => write!(f, "{message}: {witness_coords:?}"),
            TypeErrorKind::PartitionInvalid { coverage, message } => {
                write!(f, "{message}: {coverage:?}")
            }
            TypeErrorKind::RecurrenceCycle { table, message } => {
                write!(f, "recurrence {table}: {message}")
            }
            TypeErrorKind::NotAnalyticIntegrand { reason } => {
                write!(f, "nonanalytic integrand: {reason}")
            }
            TypeErrorKind::NonInjectiveLayout { message }
            | TypeErrorKind::PredicateFailed { message } => f.write_str(message),
            TypeErrorKind::MorphismInvalid { failure } => write!(f, "invalid morphism: {failure}"),
            TypeErrorKind::MorphismNotBijective { failure } => {
                write!(f, "morphism is not bijective: {failure}")
            }
        }
    }
}
impl std::error::Error for TypeError {}
impl TypeError {
    fn with_default_span(mut self, span: Span) -> Self {
        if self.span == Span::default() {
            self.span = span;
        }
        self
    }

    pub fn new(span: Span, kind: TypeErrorKind) -> Self {
        Self {
            span,
            kind,
            secondary: vec![],
            notes: vec![],
            helps: vec![],
        }
    }
    #[must_use]
    pub fn with_secondary(mut self, span: Span, message: impl Into<String>) -> Self {
        if span != Span::default() {
            self.secondary.push(DiagnosticLabel {
                span,
                message: message.into(),
            });
        }
        self
    }
    #[must_use]
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }
    #[must_use]
    pub fn with_help(mut self, help: impl Into<String>) -> Self {
        self.helps.push(help.into());
        self
    }
}
impl From<TypeErrorKind> for TypeError {
    fn from(kind: TypeErrorKind) -> Self {
        Self::new(Span::default(), kind)
    }
}
impl From<isl::LimitError> for TypeError {
    fn from(error: isl::LimitError) -> Self {
        match error {
            isl::LimitError::QuotaExceeded { max_operations } => {
                TypeErrorKind::QuotaExceeded { max_operations }.into()
            }
            isl::LimitError::Aborted => TypeErrorKind::GeoError(error.to_string()).into(),
        }
    }
}
impl From<toric_geom::GeomError> for TypeError {
    fn from(error: toric_geom::GeomError) -> Self {
        match error {
            toric_geom::GeomError::Limit(e) => e.into(),
            toric_geom::GeomError::Isl(e) => e.into(),
            toric_geom::GeomError::Morphism(failure) => {
                TypeErrorKind::MorphismInvalid { failure: *failure }.into()
            }
            toric_geom::GeomError::NotBijective(failure) => {
                TypeErrorKind::MorphismNotBijective { failure: *failure }.into()
            }
            _ => TypeErrorKind::GeoError(error.to_string()).into(),
        }
    }
}
impl From<isl::IslError> for TypeError {
    fn from(error: isl::IslError) -> Self {
        match error {
            isl::IslError::Limit(limit)
            | isl::IslError::Parse(isl::ParseError::Limit(limit))
            | isl::IslError::Schedule(isl::ScheduleError::Limit(limit))
            | isl::IslError::Scan(isl::ScanError::Limit(limit))
            | isl::IslError::LexOpt(isl::LexOptError::Limit(limit)) => limit.into(),
            _ => TypeErrorKind::GeoError(error.to_string()).into(),
        }
    }
}
type Result<T> = std::result::Result<T, TypeError>;

#[derive(Clone, Debug)]
pub enum AnalyticKind {
    /// Polynomial weight on the exact Presburger summation domain.
    Polynomial(isl::PwQPolynomial),
    /// Canonical polynomial-exponential or trigonometric plan.
    Oscillatory(Box<toric_ir::analytic::OscillatoryPlan>),
}
#[derive(Clone, Debug)]
pub struct AnalyticSumInfo {
    pub span: Span,
    pub kind: AnalyticKind,
    pub ret_ty: Ty,
    /// Runtime scalar name and corresponding formal polynomial parameter name.
    pub scalar_parameters: Vec<(String, String)>,
}
#[derive(Clone, Debug, Default)]
pub struct CheckedProgram {
    pub func_types: Vec<(String, Ty)>,
    pub rec_schedules: Vec<(String, isl::Schedule)>,
    pub closed_sums: Vec<AnalyticSumInfo>,
    pub elaborated: Program,
    pub compiled_fourier: Vec<toric_geom::PolyFourier>,
    pub fourier_kernels: usize,
}
/// Verify a program under a scoped isl operation quota.
pub fn check_program(
    ctx: &isl::Context,
    program: &Program,
    options: TypeckOptions,
) -> std::result::Result<CheckedProgram, Vec<TypeError>> {
    ctx.with_max_operations(options.max_operations, |ctx| {
        checker::check(ctx, program).map_err(Errors)
    })
    .map_err(|Errors(errors)| errors)
}
struct Errors(Vec<TypeError>);
impl From<isl::LimitError> for Errors {
    fn from(error: isl::LimitError) -> Self {
        Self(vec![error.into()])
    }
}
impl From<isl::ParseError> for TypeError {
    fn from(error: isl::ParseError) -> Self {
        isl::IslError::Parse(error).into()
    }
}
