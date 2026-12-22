use crate::{check_summary, format_value, render_type_errors};
use std::{
    io::{BufRead, Write},
    path::{Path, PathBuf},
};
use toric_eval::EvalError;
use toric_ir::Program;
use toric_syntax::{SourceMap, append_declarations, append_eval_snippet, parse_file};
use toric_typeck::{TypeckOptions, check_program};

const REPL_HELP: &str = "REPL commands:
  :help | :h            Show this help message
  :load <file.toric>     Load a .toric file (resolving imports) and reset local let bindings
  :type <expr>          Infer and display the type of an expression
  :inspect [<item>]     Inspect synthesized polynomials, layouts, schedules, and kernels
  :clear                Reset all REPL declarations and bindings
  :quit | :q            Exit the REPL
  <declaration>         Add space, lattice, coset, type, poly, dom, aff, static_assert!, fn, test, or import
  let <pat> = <expr>;   Bind persistent local value(s) for subsequent expressions
  <expr>                Evaluate an expression and print `<value> : <type>`";

struct ReplState {
    ctx: isl::Context,
    program: Program,
    map: SourceMap,
    bindings: Vec<String>,
    base_dir: Option<PathBuf>,
    options: TypeckOptions,
}

impl ReplState {
    fn new(initial_file: Option<&Path>, options: TypeckOptions) -> Result<Self, String> {
        let ctx = isl::Context::new();
        let mut base_dir = std::env::current_dir().ok();
        let (program, map) = if let Some(file) = initial_file {
            let (prog, sm) = parse_file(file)?;
            check_program(&ctx, &prog, options).map_err(|e| render_type_errors(&sm, &e))?;
            base_dir = file.parent().map(Path::to_path_buf).or(base_dir);
            (prog, sm)
        } else {
            (Program::new(), SourceMap::new())
        };
        Ok(Self {
            ctx,
            program,
            map,
            bindings: Vec::new(),
            base_dir,
            options,
        })
    }

    fn handle_command(&mut self, cmd: &str) -> Result<Option<String>, String> {
        let (verb, rest) = cmd
            .split_once(char::is_whitespace)
            .map_or((cmd, ""), |(a, b)| (a, b.trim()));
        match verb {
            ":quit" | ":q" => Ok(None),
            ":help" | ":h" => Ok(Some(REPL_HELP.into())),
            ":clear" => {
                self.program = Program::new();
                self.map = SourceMap::new();
                self.bindings.clear();
                Ok(Some("Cleared REPL state.".into()))
            }
            ":load" => {
                if rest.is_empty() {
                    return Err("usage: :load <file.toric>".into());
                }
                let path = Path::new(rest);
                let (prog, sm) = parse_file(path)?;
                let checked = check_program(&self.ctx, &prog, self.options)
                    .map_err(|e| render_type_errors(&sm, &e))?;
                let summary = check_summary(&self.ctx, &prog, &checked, self.options)?;
                self.base_dir = path
                    .parent()
                    .map(Path::to_path_buf)
                    .or(self.base_dir.take());
                self.program = prog;
                self.map = sm;
                self.bindings.clear();
                Ok(Some(summary))
            }
            ":inspect" => {
                let checked = check_program(&self.ctx, &self.program, self.options)
                    .map_err(|e| render_type_errors(&self.map, &e))?;
                let item = (!rest.is_empty()).then_some(rest);
                toric_codegen::inspect_program(
                    &self.ctx,
                    &self.program,
                    &checked,
                    item,
                    self.options,
                )
                .map(|s| Some(s.trim_end().to_owned()))
                .map_err(|e| e.to_string())
            }
            ":type" => {
                if rest.is_empty() {
                    return Err("usage: :type <expr>".into());
                }
                let body = self.with_bindings(rest);
                let mut trial_map = self.map.clone();
                let (prog, entry) =
                    append_eval_snippet(&self.program, &mut trial_map, "<repl>", &body)?;
                let checked = check_program(&self.ctx, &prog, self.options)
                    .map_err(|e| render_type_errors(&trial_map, &e))?;
                let ty = &checked
                    .func_types
                    .iter()
                    .find(|(n, _)| n == &entry)
                    .ok_or("missing inferred entry type")?
                    .1;
                Ok(Some(format!(
                    "{rest} : {}",
                    checked.elaborated.format_ty(ty)
                )))
            }
            _ => Err(format!("unknown REPL command `{verb}` (try :help)")),
        }
    }

    fn with_bindings(&self, tail: &str) -> String {
        if self.bindings.is_empty() {
            tail.to_owned()
        } else {
            format!("{}\n{tail}", self.bindings.join("\n"))
        }
    }

    fn handle_snippet(&mut self, snippet: &str) -> Result<String, String> {
        if is_declaration(snippet) {
            return self.eval_declaration(snippet);
        }
        if let Some(let_kind) = parse_let_ident(snippet) {
            let ident = match &let_kind {
                LetKind::Named(name) => Some(name.as_str()),
                LetKind::Anonymous => None,
            };
            return self.eval_let(snippet, ident);
        }
        self.eval_expr(snippet)
    }

    fn eval_declaration(&mut self, snippet: &str) -> Result<String, String> {
        let prev_tests = self.program.tests.len();
        let prev_asserts = self.program.total_static_asserts();
        let mut trial_map = self.map.clone();
        let updated = append_declarations(
            &self.program,
            &mut trial_map,
            "<repl>",
            snippet,
            self.base_dir.as_deref(),
        )?;
        let checked = check_program(&self.ctx, &updated, self.options)
            .map_err(|e| render_type_errors(&trial_map, &e))?;
        let mut notes = Vec::new();
        if updated.total_static_asserts() > prev_asserts {
            notes.push("Verified static_assert!.".to_owned());
        }
        for idx in prev_tests..checked.elaborated.tests.len() {
            let name = &checked.elaborated.tests[idx].name;
            match toric_eval::eval_test_with_max_ops(
                &self.ctx,
                &checked.elaborated,
                idx,
                self.options.max_operations,
            ) {
                Ok(()) => notes.push(format!("PASS {name}")),
                Err(EvalError::AssertionFailed { span, message }) => {
                    return Err(trial_map
                        .render_diagnostic(span, "assertion failed", &message)
                        .trim_end()
                        .to_owned());
                }
                Err(other) => return Err(other.to_string()),
            }
        }
        self.program = updated;
        self.map = trial_map;
        Ok(notes.join("\n"))
    }

    fn eval_let(&mut self, snippet: &str, ident: Option<&str>) -> Result<String, String> {
        let stmt = if snippet.ends_with(';') {
            snippet.to_owned()
        } else {
            format!("{snippet};")
        };
        let tail = ident.unwrap_or("()");
        let body = self.with_bindings(&format!("{stmt}\n{tail}"));
        let (val_text, ty_text) = self.run_body(&body)?;
        self.bindings.push(stmt);
        Ok(match ident {
            Some(name) => format!("{name} = {val_text} : {ty_text}"),
            None => String::new(),
        })
    }

    fn eval_expr(&self, expr: &str) -> Result<String, String> {
        let body = self.with_bindings(expr);
        let (val_text, ty_text) = self.run_body(&body)?;
        Ok(format!("{val_text} : {ty_text}"))
    }

    fn run_body(&self, body: &str) -> Result<(String, String), String> {
        let mut trial_map = self.map.clone();
        let (prog, entry) = append_eval_snippet(&self.program, &mut trial_map, "<repl>", body)?;
        let checked = check_program(&self.ctx, &prog, self.options)
            .map_err(|e| render_type_errors(&trial_map, &e))?;
        let ty = &checked
            .func_types
            .iter()
            .find(|(n, _)| n == &entry)
            .ok_or("missing inferred entry type")?
            .1;
        let value = toric_eval::eval_function_with_max_ops(
            &self.ctx,
            &checked.elaborated,
            &entry,
            &[],
            &[],
            self.options.max_operations,
        )
        .map_err(|e| match e {
            EvalError::AssertionFailed { span, message } => trial_map
                .render_diagnostic(span, "assertion failed", &message)
                .trim_end()
                .to_owned(),
            other => other.to_string(),
        })?;
        Ok((
            format_value(&checked.elaborated, &value),
            checked.elaborated.format_ty(ty),
        ))
    }
}

/// Run a REPL session over arbitrary `BufRead` / `Write` streams.
pub fn run_repl_session<R: BufRead, W: Write>(
    initial_file: Option<&Path>,
    options: TypeckOptions,
    mut input: R,
    output: &mut W,
    interactive: bool,
) -> Result<(), String> {
    let mut state = ReplState::new(initial_file, options)?;
    let mut buffer = String::new();
    let mut line = String::new();
    loop {
        if interactive {
            let prompt = if buffer.is_empty() {
                "toric> "
            } else {
                "  ... "
            };
            write!(output, "{prompt}").map_err(|e| e.to_string())?;
            output.flush().map_err(|e| e.to_string())?;
        }
        line.clear();
        let read = input.read_line(&mut line).map_err(|e| e.to_string())?;
        if read == 0 {
            if !buffer.trim().is_empty() {
                emit_outcome(&mut state, buffer.trim(), output)?;
            }
            if interactive {
                writeln!(output).map_err(|e| e.to_string())?;
            }
            break;
        }
        if buffer.is_empty() && line.trim().is_empty() {
            continue;
        }
        if buffer.is_empty() && line.trim_start().starts_with(':') {
            match state.handle_command(line.trim()) {
                Ok(None) => break,
                Ok(Some(msg)) if !msg.is_empty() => {
                    writeln!(output, "{msg}").map_err(|e| e.to_string())?;
                }
                Ok(Some(_)) => {}
                Err(err) => writeln!(output, "error: {err}").map_err(|e| e.to_string())?,
            }
            output.flush().map_err(|e| e.to_string())?;
            continue;
        }
        buffer.push_str(&line);
        if unclosed_delimiters(&buffer) > 0 {
            continue;
        }
        let snippet = buffer.trim().to_owned();
        buffer.clear();
        emit_outcome(&mut state, &snippet, output)?;
        output.flush().map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn emit_outcome<W: Write>(state: &mut ReplState, snippet: &str, out: &mut W) -> Result<(), String> {
    match state.handle_snippet(snippet) {
        Ok(msg) if !msg.is_empty() => writeln!(out, "{msg}").map_err(|e| e.to_string()),
        Ok(_) => Ok(()),
        Err(err) => writeln!(out, "{err}").map_err(|e| e.to_string()),
    }
}

fn strip_leading_attr(mut s: &str) -> &str {
    loop {
        s = s.trim_start();
        let Some(rest) = s.strip_prefix("#[") else {
            return s;
        };
        let mut depth = 1_usize;
        let mut idx = 0;
        for (i, ch) in rest.char_indices() {
            match ch {
                '[' => depth += 1,
                ']' => {
                    depth -= 1;
                    if depth == 0 {
                        idx = i + 1;
                        break;
                    }
                }
                _ => {}
            }
        }
        if idx == 0 {
            return s;
        }
        s = &rest[idx..];
    }
}

fn is_declaration(snippet: &str) -> bool {
    let body = strip_leading_attr(snippet);
    let first = body
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .next()
        .unwrap_or("");
    matches!(
        first,
        "space"
            | "lattice"
            | "coset"
            | "type"
            | "poly"
            | "dom"
            | "aff"
            | "static_assert"
            | "import"
            | "fn"
            | "test"
    )
}

enum LetKind {
    Named(String),
    Anonymous,
}

fn parse_let_ident(snippet: &str) -> Option<LetKind> {
    let body = strip_leading_attr(snippet);
    let rest = body.strip_prefix("let")?;
    if !rest.starts_with(char::is_whitespace) {
        return None;
    }
    let is_param = snippet.trim_start().starts_with("#[param]");
    let rest = rest.trim_start();
    if is_param || rest.starts_with('(') || rest.starts_with('[') || rest.starts_with('_') {
        return Some(LetKind::Anonymous);
    }
    let ident: String = rest
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    if ident.is_empty() {
        Some(LetKind::Anonymous)
    } else {
        Some(LetKind::Named(ident))
    }
}

fn unclosed_delimiters(source: &str) -> usize {
    let mut depth = 0_usize;
    let mut chars = source.chars().peekable();
    let mut in_string = false;
    while let Some(c) = chars.next() {
        if in_string {
            if c == '\\' {
                let _ = chars.next();
            } else if c == '"' {
                in_string = false;
            }
            continue;
        }
        match c {
            '"' => in_string = true,
            '/' if chars.peek() == Some(&'/') => {
                for next in chars.by_ref() {
                    if next == '\n' {
                        break;
                    }
                }
            }
            '{' | '(' | '[' => depth += 1,
            '}' | ')' | ']' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    depth
}
