#![forbid(unsafe_code)]
//! Compile checked geometric programs to standalone Rust.
use std::fmt;
use toric_ir::Program;
use toric_typeck::{CheckedProgram, TypeError, TypeckOptions};

mod ast;
pub mod inspect;
pub use inspect::{inspect_program, inspect_targets};
mod integer;
pub use integer::{IntegerExpr, Predicate};
pub mod layout;
mod math;
pub mod rust_backend;
pub use rust_backend::RustBackend;

#[derive(Debug)]
pub enum CodegenError {
    Isl(isl::IslError),
    Geom(toric_geom::GeomError),
    Typeck(Vec<TypeError>),
    Unsupported(String),
    Internal(String),
}
impl fmt::Display for CodegenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Isl(e) => e.fmt(f),
            Self::Geom(e) => e.fmt(f),
            Self::Typeck(errors) => write!(f, "{errors:?}"),
            Self::Unsupported(s) | Self::Internal(s) => f.write_str(s),
        }
    }
}
impl std::error::Error for CodegenError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Isl(e) => Some(e),
            Self::Geom(e) => Some(e),
            _ => None,
        }
    }
}
impl From<isl::IslError> for CodegenError {
    fn from(e: isl::IslError) -> Self {
        Self::Isl(e)
    }
}
macro_rules! isl_error {
    ($($ty:ty),*) => { $(impl From<$ty> for CodegenError {
        fn from(e: $ty) -> Self { Self::Isl(e.into()) }
    })* };
}
isl_error!(
    isl::ParseError,
    isl::LimitError,
    isl::LexOptError,
    isl::ScheduleError,
    isl::CodegenError
);
impl From<toric_geom::GeomError> for CodegenError {
    fn from(e: toric_geom::GeomError) -> Self {
        Self::Geom(e)
    }
}
impl From<TypeError> for CodegenError {
    fn from(e: TypeError) -> Self {
        Self::Typeck(vec![e])
    }
}
pub type CodegenResult<T> = Result<T, CodegenError>;

#[derive(Clone, Copy, Debug)]
pub struct CodegenOptions {
    pub typeck: TypeckOptions,
    pub emit_tests: bool,
    pub emit_runtime_prelude: bool,
}
impl Default for CodegenOptions {
    fn default() -> Self {
        Self {
            typeck: TypeckOptions::default(),
            emit_tests: false,
            emit_runtime_prelude: true,
        }
    }
}
/// Module-level lowering products. Function signatures retain their IR types,
/// and Fourier helpers retain their compiled constant geometry.
#[derive(Clone, Debug)]
pub struct LoweredFunction {
    pub name: String,
    pub params: Vec<toric_ir::ParamDecl>,
    pub args: Vec<toric_ir::ArgDecl>,
    pub ret_ty: toric_ir::Ty,
    /// Lowered imperative Rust expression.
    pub body: String,
}
#[derive(Clone, Debug)]
pub struct LoweredFourier {
    pub name: String,
    pub inverse: bool,
    pub metric: toric_geom::RatMat,
    pub volume: f64,
    pub simplices: Vec<toric_geom::FourierSimplex>,
}
/// A scheduled domain, retained as an isl AST for backend-specific emission.
#[derive(Clone, Debug)]
pub struct LoweredLoop {
    pub name: String,
    pub params: Vec<String>,
    pub ast: Option<isl::AstNode>,
}
/// Physical buffer addressing, independent of the chosen iteration schedule.
#[derive(Clone, Debug)]
pub struct LoweredLayout {
    pub name: String,
    pub params: Vec<String>,
    pub dim: usize,
    pub storage: layout::StorageLayout,
    pub contains: Predicate,
    pub visitor: String,
}
#[derive(Clone, Debug)]
pub struct LoweredTest {
    pub name: String,
    pub fn_name: String,
    pub body: String,
}

#[derive(Clone, Debug)]
pub struct LoweredModule {
    pub tests: Vec<LoweredTest>,
    pub functions: Vec<LoweredFunction>,
    pub fourier: Vec<LoweredFourier>,
    pub loops: Vec<LoweredLoop>,
    pub layouts: Vec<LoweredLayout>,
    pub emit_tests: bool,
    pub emit_runtime_prelude: bool,
}
pub trait Backend {
    fn emit_module(&self, module: &LoweredModule) -> CodegenResult<String>;
}
pub fn lower_program(
    ctx: &isl::Context,
    program: &Program,
    checked: &CheckedProgram,
) -> CodegenResult<LoweredModule> {
    rust_backend::lower(ctx, program, checked)
}
pub fn lower_program_with_options(
    ctx: &isl::Context,
    program: &Program,
    checked: &CheckedProgram,
    options: TypeckOptions,
) -> CodegenResult<LoweredModule> {
    ctx.with_max_operations(options.max_operations, |ctx| {
        rust_backend::lower(ctx, program, checked)
    })
}
pub fn emit_rust(
    ctx: &isl::Context,
    program: &Program,
    options: CodegenOptions,
) -> CodegenResult<String> {
    let checked =
        toric_typeck::check_program(ctx, program, options.typeck).map_err(CodegenError::Typeck)?;
    let mut module = lower_program_with_options(ctx, program, &checked, options.typeck)?;
    module.emit_tests = options.emit_tests;
    module.emit_runtime_prelude = options.emit_runtime_prelude;
    RustBackend.emit_module(&module)
}
pub fn emit_rust_checked(
    ctx: &isl::Context,
    program: &Program,
    checked: &CheckedProgram,
    emit_prelude: bool,
) -> CodegenResult<String> {
    let mut module = lower_program(ctx, program, checked)?;
    module.emit_runtime_prelude = emit_prelude;
    RustBackend.emit_module(&module)
}
