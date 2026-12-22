use crate::{
    Diagnostic, Span, SyntaxError, excerpt, lower, parser::Parser, render, type_diagnostic,
};
use std::{
    collections::HashSet,
    fs,
    path::{Path, PathBuf},
};
use toric_ir::Program;

#[derive(Clone, Debug)]
struct SourceFile {
    display_path: String,
    canonical_path: Option<PathBuf>,
    source: String,
    base_offset: usize,
}

/// Source texts indexed by the global byte spans used by a program.
#[derive(Clone, Debug, Default)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}

impl SourceMap {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn from_single(filename: impl Into<String>, source: impl Into<String>) -> Self {
        let mut map = Self::new();
        map.add_file(filename, None, source.into());
        map
    }
    /// Returns the file's base offset. Its EOF position also belongs to this file.
    pub fn add_file(
        &mut self,
        display_path: impl Into<String>,
        canonical_path: Option<PathBuf>,
        source: String,
    ) -> usize {
        let base_offset = self
            .files
            .last()
            .map_or(0, |f| f.base_offset + f.source.len() + 1);
        self.files.push(SourceFile {
            display_path: display_path.into(),
            canonical_path,
            source,
            base_offset,
        });
        base_offset
    }
    pub fn render_rich_diagnostic(&self, diag: &Diagnostic) -> String {
        render(diag, |span| {
            let index = self.files.partition_point(|f| f.base_offset <= span.start);
            let Some(file) = self.files.get(index.wrapping_sub(1)) else {
                return (0, "<unknown>", excerpt("", span));
            };
            let base = file.base_offset;
            (
                index,
                &file.display_path,
                excerpt(
                    &file.source,
                    Span::new(span.start - base, span.end.saturating_sub(base)),
                ),
            )
        })
    }
    pub fn render_diagnostic(&self, span: Span, label: &str, message: &str) -> String {
        self.render_rich_diagnostic(&Diagnostic {
            primary_span: span,
            primary_label: label.into(),
            message: message.into(),
            secondary: vec![],
            notes: vec![],
            helps: vec![],
        })
    }
    pub fn render_syntax_error(&self, err: &SyntaxError) -> String {
        self.render_diagnostic(err.span, "syntax error", &err.message)
    }
    pub fn render_type_error(&self, err: &toric_typeck::TypeError) -> String {
        self.render_rich_diagnostic(&type_diagnostic(err))
    }
}
pub(crate) fn missing_loader(span: Span) -> SyntaxError {
    SyntaxError {
        span,
        message: "import requires a file path (`parse_file`)".into(),
    }
}

#[derive(Default)]
struct Loader {
    map: SourceMap,
    loaded: HashSet<PathBuf>,
    visiting: Vec<(PathBuf, String)>,
    errors: Vec<SyntaxError>,
}
impl Loader {
    fn file(&mut self, program: &mut Program, path: &Path) -> Result<(), String> {
        let display = path.display().to_string();
        let io_error = |e| format!("{display}: {e}");
        let canon = fs::canonicalize(path).map_err(io_error)?;
        if let Some(pos) = self.visiting.iter().position(|(p, _)| p == &canon) {
            let mut names: Vec<_> = self.visiting[pos..]
                .iter()
                .map(|(_, s)| s.as_str())
                .collect();
            names.push(&display);
            return Err(format!("import cycle detected: {}", names.join(" -> ")));
        }
        if self.loaded.contains(&canon) {
            return Ok(());
        }
        let source = fs::read_to_string(path).map_err(io_error)?;
        self.visiting.push((canon.clone(), display.clone()));
        self.source(program, display, Some(canon.clone()), source, path.parent());
        self.visiting.pop();
        self.loaded.insert(canon);
        Ok(())
    }
    fn source(
        &mut self,
        program: &mut Program,
        label: String,
        path: Option<PathBuf>,
        source: String,
        dir: Option<&Path>,
    ) {
        let base = self.map.add_file(label, path, source);
        let (parser, errors) = Parser::with_offset(&self.map.files.last().unwrap().source, base);
        let errors = lower::parse(parser, errors, program, |program, name, span| {
            let dir = dir.ok_or_else(|| missing_loader(span))?;
            self.file(program, &dir.join(name))
                .map_err(|message| SyntaxError { span, message })
        });
        self.errors.extend(errors);
    }
    fn finish(mut self) -> Result<SourceMap, String> {
        if self.errors.is_empty() {
            return Ok(self.map);
        }
        self.errors.sort_by_key(|e| e.span.start);
        Err(self
            .errors
            .iter()
            .map(|e| self.map.render_syntax_error(e))
            .collect::<Vec<_>>()
            .join("\n"))
    }
}

/// Load a root file and lower each distinct import at its first occurrence.
pub fn parse_file(path: &Path) -> Result<(Program, SourceMap), String> {
    let mut loader = Loader::default();
    let mut program = Program::new();
    loader.file(&mut program, path)?;
    Ok((program, loader.finish()?))
}

/// Extend a program, resolving imports against `base_dir` when supplied.
/// On failure the original source map remains unchanged.
pub fn append_declarations(
    program: &Program,
    source_map: &mut SourceMap,
    label: &str,
    decl_source: &str,
    base_dir: Option<&Path>,
) -> Result<Program, String> {
    let mut updated = program.clone();
    let mut loader = Loader {
        map: source_map.clone(),
        loaded: source_map
            .files
            .iter()
            .filter_map(|f| f.canonical_path.clone())
            .collect(),
        ..Loader::default()
    };
    loader.source(
        &mut updated,
        label.into(),
        None,
        decl_source.into(),
        base_dir,
    );
    *source_map = loader.finish()?;
    Ok(updated)
}
/// Add an entry function whose result type is inferred during type checking.
/// Returns the extended program and the name to pass to the evaluator.
pub fn append_eval_snippet(
    program: &Program,
    source_map: &mut SourceMap,
    label: &str,
    expr_source: &str,
) -> Result<(Program, String), String> {
    let mut i = program.functions.len();
    let entry = loop {
        let name = format!("__toric_eval_entry_{i}");
        if !program.functions.iter().any(|f| f.name == name) {
            break name;
        }
        i += 1;
    };
    let wrapped = format!("fn {entry}() -> () {{\n{expr_source}\n}}");
    Ok((
        append_declarations(program, source_map, label, &wrapped, None)?,
        entry,
    ))
}
