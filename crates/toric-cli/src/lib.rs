#![forbid(unsafe_code)]

mod repl;
pub use repl::run_repl_session;

use std::{
    fs,
    io::IsTerminal,
    path::{Path, PathBuf},
};
use toric_eval::{EvalError, TableValue, Value};
use toric_geom::Complex;
use toric_ir::{Program, Ty};
use toric_syntax::{SourceMap, append_eval_snippet, format_source, parse_file};
use toric_typeck::TypeckOptions;

const HELP: &str = "Usage:
  toric check <file.toric> [--max-ops <u64>]
  toric inspect <file.toric> [--item <name>] [--max-ops <u64>]
  toric test <file-or-dir>... [--max-ops <u64>]
  toric run <file.toric> '<expr>' [--max-ops <u64>]
  toric run <file.toric> --fn <name> [--params p0,p1,...] [--arg <val>]... [--max-ops <u64>]
  toric repl [<file.toric>] [--max-ops <u64>]
  toric fmt [--check] <file-or-dir>...
  toric build <file.toric> [-o <out.rs>] [--no-prelude] [--tests] [--max-ops <u64>]
  toric help | --help | -h
  toric --version | -V

Arguments: integers, floats, complex numbers (1+2i), booleans, or vectors ([1,2]).
Pass negative values directly after --arg.";

#[derive(Default)]
struct Options {
    file: PathBuf,
    files: Vec<PathBuf>,
    item: Option<String>,
    function: Option<String>,
    expr: Option<String>,
    params: Option<String>,
    args: Vec<String>,
    output: Option<PathBuf>,
    no_prelude: bool,
    tests: bool,
    check: bool,
    typeck: TypeckOptions,
}

fn parse_options(command: &str, mut args: impl Iterator<Item = String>) -> Result<Options, String> {
    let mut options = Options::default();
    let mut max_ops_seen = false;
    while let Some(flag) = args.next() {
        let mut next = || {
            args.next()
                .ok_or_else(|| format!("missing value for {flag}"))
        };
        match flag.as_str() {
            "--max-ops" if command != "fmt" && !max_ops_seen => {
                options.typeck.max_operations = parse(&next()?, "operation limit")?;
                max_ops_seen = true;
            }
            "--item" if command == "inspect" && options.item.is_none() => {
                options.item = Some(next()?);
            }
            "--fn" if command == "run" && options.function.is_none() => {
                options.function = Some(next()?);
            }
            "--expr" if command == "run" && options.expr.is_none() => {
                options.expr = Some(next()?);
            }
            "--params" if command == "run" && options.params.is_none() => {
                options.params = Some(next()?);
            }
            "--arg" if command == "run" => options.args.push(next()?),
            "-o" if command == "build" && options.output.is_none() => {
                options.output = Some(next()?.into());
            }
            "--no-prelude" if command == "build" && !options.no_prelude => {
                options.no_prelude = true;
            }
            "--tests" if command == "build" && !options.tests => {
                options.tests = true;
            }
            "--check" if command == "fmt" && !options.check => {
                options.check = true;
            }
            _ if !flag.starts_with('-') && matches!(command, "test" | "fmt") => {
                options.files.push(flag.into());
            }
            _ if !flag.starts_with('-') && options.file.as_os_str().is_empty() => {
                options.file = flag.into();
            }
            _ if !flag.starts_with('-') && command == "run" && options.expr.is_none() => {
                options.expr = Some(flag);
            }
            _ => return Err(format!("unexpected argument {flag}\n{HELP}")),
        }
    }
    validate_options(command, &options)?;
    Ok(options)
}

fn validate_options(command: &str, options: &Options) -> Result<(), String> {
    match command {
        "test" | "fmt" if options.files.is_empty() => {
            return Err(format!("missing input path(s)\n{HELP}"));
        }
        "check" | "inspect" | "run" | "build" if options.file.as_os_str().is_empty() => {
            return Err(format!("missing input file\n{HELP}"));
        }
        "run" => match (&options.function, &options.expr) {
            (None, None) => return Err("run requires '<expr>' or --fn <name>".into()),
            (Some(_), Some(_)) => return Err("cannot combine --fn with an expression".into()),
            (None, Some(_)) if options.params.is_some() || !options.args.is_empty() => {
                return Err("--params and --arg require --fn".into());
            }
            _ => {}
        },
        _ => {}
    }
    Ok(())
}

fn discover_toric_files(paths: &[PathBuf]) -> Result<Vec<PathBuf>, String> {
    let mut out = Vec::new();
    for path in paths {
        collect_toric_files(path, &mut out)?;
    }
    if out.is_empty() {
        return Err("no .toric files found".into());
    }
    Ok(out)
}

fn collect_toric_files(path: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if path.is_file() {
        out.push(path.to_path_buf());
        return Ok(());
    }
    if !path.is_dir() {
        return Err(format!("{}: no such file or directory", path.display()));
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(path)
        .map_err(|e| format!("{}: {e}", path.display()))?
        .map(|entry| entry.map(|e| e.path()).map_err(|e| e.to_string()))
        .collect::<Result<_, _>>()?;
    entries.sort();
    for entry in entries {
        if entry.is_dir() {
            collect_toric_files(&entry, out)?;
        } else if entry.extension().is_some_and(|ext| ext == "toric") {
            out.push(entry);
        }
    }
    Ok(())
}

fn parse<T: std::str::FromStr>(text: &str, expected: &str) -> Result<T, String> {
    text.trim()
        .parse()
        .map_err(|_| format!("invalid {expected}: {text:?}"))
}

fn list<T: std::str::FromStr>(text: &str, expected: &str) -> Result<Vec<T>, String> {
    if text.trim().is_empty() {
        return Ok(Vec::new());
    }
    text.split(',').map(|part| parse(part, expected)).collect()
}

fn complex(text: &str) -> Result<Complex, String> {
    let text = text.trim();
    let Some(body) = text.strip_suffix('i') else {
        return Ok(Complex::from_real(parse(text, "complex number")?));
    };
    let split = body.char_indices().skip(1).find(|&(index, ch)| {
        matches!(ch, '+' | '-') && !matches!(body.as_bytes()[index - 1], b'e' | b'E')
    });
    let (re, im) = if let Some((index, _)) = split {
        (parse(&body[..index], "real component")?, &body[index..])
    } else {
        (0.0, body)
    };
    let im = match im {
        "" | "+" => 1.0,
        "-" => -1.0,
        _ => parse(im, "imaginary component")?,
    };
    Ok(Complex::new(re, im))
}

fn argument(program: &Program, text: &str, ty: &Ty) -> Result<Value, String> {
    Ok(match ty {
        Ty::Int => Value::Int(parse(text, "integer")?),
        Ty::Float => Value::Float(parse(text, "float")?),
        Ty::Complex => Value::Complex(complex(text)?),
        Ty::Bool => Value::Bool(parse(text, "boolean")?),
        Ty::VecR { space, dim } => {
            let body = text
                .trim()
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
                .ok_or_else(|| format!("expected a bracketed vector, got {text:?}"))?;
            let coords = list(body, "vector coordinate")?;
            if coords.len() != *dim {
                return Err(format!(
                    "expected {dim} vector coordinates, got {}",
                    coords.len()
                ));
            }
            Value::VecR {
                space: *space,
                coords,
            }
        }
        _ => {
            return Err(format!(
                "CLI arguments of type {} are unsupported",
                program.format_ty(ty)
            ));
        }
    })
}

fn format_table(program: &Program, table: &TableValue) -> String {
    let mut entries: Vec<_> = table
        .entries
        .iter()
        .take(8)
        .map(|(coords, value)| format!("{coords:?}: {}", format_value(program, value)))
        .collect();
    if table.len() > 8 {
        entries.push(format!("… {} more", table.len() - 8));
    }
    format!(
        "Table ({} entries) {{ {} }}",
        table.len(),
        entries.join(", ")
    )
}

pub(crate) fn format_value(program: &Program, value: &Value) -> String {
    match value {
        Value::Int(v) => v.to_string(),
        Value::Float(v) => v.to_string(),
        Value::Complex(v) => format!("{}{:+}i", v.re, v.im),
        Value::Bool(v) => v.to_string(),
        Value::VecR { coords, .. } => format!("{coords:?}"),
        Value::Index { lattice_coords, .. } => format!("{lattice_coords:?}"),
        Value::Coset { coset, coords } => {
            format!("{}({coords:?})", program.format_coset(*coset))
        }
        Value::CosetTable { entries, .. } => {
            let mut preview = entries
                .iter()
                .take(8)
                .map(|v| format_value(program, v))
                .collect::<Vec<_>>();
            if entries.len() > 8 {
                preview.push(format!("… {} more", entries.len() - 8));
            }
            format!(
                "CosetTable ({} entries) [{}]",
                entries.len(),
                preview.join(", ")
            )
        }
        Value::Table(table) => format_table(program, table),
        Value::Bandlimited(field) => format!(
            "Bandlimited ({}) {}",
            program.format_lattice(field.lattice),
            format_table(program, &field.samples)
        ),
        Value::Tuple(values) => format!(
            "({})",
            values
                .iter()
                .map(|v| format_value(program, v))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

pub(crate) fn render_type_errors(map: &SourceMap, errors: &[toric_typeck::TypeError]) -> String {
    errors
        .iter()
        .map(|e| map.render_type_error(e))
        .collect::<Vec<_>>()
        .join("\n")
}

/// Execute a command using arguments following the executable name.
pub fn run_cli<I, S>(args: I) -> Result<String, String>
where
    I: IntoIterator<Item = S>,
    S: Into<String>,
{
    let mut args = args.into_iter().map(Into::into);
    let command = args.next().unwrap_or_else(|| "--help".into());
    if matches!(command.as_str(), "--help" | "-h" | "help") {
        return Ok(HELP.into());
    }
    if matches!(command.as_str(), "--version" | "-V") {
        return Ok(format!("toric {}", env!("CARGO_PKG_VERSION")));
    }
    if !matches!(
        command.as_str(),
        "check" | "inspect" | "test" | "run" | "repl" | "fmt" | "build"
    ) {
        return Err(format!("unknown command {command}\n{HELP}"));
    }
    let options = parse_options(&command, args)?;
    match command.as_str() {
        "fmt" => run_fmt(&options),
        "test" => run_test(&options),
        "repl" => run_repl(&options),
        "build" => run_build(&options),
        "check" | "inspect" | "run" => run_single_file(&command, &options),
        _ => unreachable!(),
    }
}

fn run_repl(options: &Options) -> Result<String, String> {
    let initial = (!options.file.as_os_str().is_empty()).then_some(options.file.as_path());
    let stdin = std::io::stdin();
    if stdin.is_terminal() {
        let mut stdout = std::io::stdout();
        run_repl_session(initial, options.typeck, stdin.lock(), &mut stdout, true)?;
        Ok(String::new())
    } else {
        let mut out = Vec::new();
        run_repl_session(initial, options.typeck, stdin.lock(), &mut out, false)?;
        Ok(String::from_utf8(out)
            .map_err(|e| e.to_string())?
            .trim_end()
            .to_owned())
    }
}

fn run_fmt(options: &Options) -> Result<String, String> {
    let files = discover_toric_files(&options.files)?;
    let mut unformatted = Vec::new();
    let mut changed = 0_usize;
    for file in &files {
        let display = file.display().to_string();
        let source = fs::read_to_string(file).map_err(|e| format!("{display}: {e}"))?;
        let formatted = format_source(&source).map_err(|errors| {
            errors
                .iter()
                .map(|e| toric_syntax::render_syntax_error(&source, &display, e))
                .collect::<Vec<_>>()
                .join("\n")
        })?;
        if formatted != source {
            if options.check {
                unformatted.push(display);
            } else {
                fs::write(file, formatted).map_err(|e| format!("{display}: {e}"))?;
                changed += 1;
            }
        }
    }
    if options.check {
        if unformatted.is_empty() {
            Ok(format!("All {} file(s) formatted.", files.len()))
        } else {
            Err(format!("would reformat:\n  {}", unformatted.join("\n  ")))
        }
    } else {
        Ok(format!("Formatted {changed} of {} file(s).", files.len()))
    }
}

fn run_test(options: &Options) -> Result<String, String> {
    let files = discover_toric_files(&options.files)?;
    let ctx = isl::Context::new();
    let mut lines = Vec::new();
    let mut passed = 0_usize;
    let mut failed = 0_usize;
    let mut static_asserts = 0_usize;
    for file in &files {
        let display = file.display().to_string();
        let (program, map) = parse_file(file)?;
        let checked = toric_typeck::check_program(&ctx, &program, options.typeck)
            .map_err(|e| render_type_errors(&map, &e))?;
        static_asserts += program.total_static_asserts();
        let results = toric_eval::eval_all_tests_with_max_ops(
            &ctx,
            &checked.elaborated,
            options.typeck.max_operations,
        );
        for (idx, (name, result)) in results.into_iter().enumerate() {
            match result {
                Ok(()) => {
                    passed += 1;
                    lines.push(format!("PASS {display} :: {name}"));
                }
                Err(EvalError::AssertionFailed { span, message }) => {
                    failed += 1;
                    let diag = map.render_diagnostic(span, "assertion failed", &message);
                    lines.push(format!("FAIL {display} :: {name}\n{}", diag.trim_end()));
                }
                Err(other) => {
                    failed += 1;
                    let span = checked.elaborated.tests[idx].span;
                    let diag = map.render_diagnostic(span, "runtime error", &other.to_string());
                    lines.push(format!("FAIL {display} :: {name}\n{}", diag.trim_end()));
                }
            }
        }
    }
    let summary = if failed == 0 {
        format!(
            "Summary: {passed} test(s) passed, {static_asserts} static_assert!s verified across {} file(s).",
            files.len()
        )
    } else {
        format!("Summary: {passed} passed; {failed} failed.")
    };
    lines.push(summary);
    let output = lines.join("\n");
    if failed == 0 { Ok(output) } else { Err(output) }
}

fn run_build(options: &Options) -> Result<String, String> {
    let (program, map) = parse_file(&options.file)?;
    let ctx = isl::Context::new();
    let rust = toric_codegen::emit_rust(
        &ctx,
        &program,
        toric_codegen::CodegenOptions {
            typeck: options.typeck,
            emit_tests: options.tests,
            emit_runtime_prelude: !options.no_prelude,
        },
    )
    .map_err(|e| match e {
        toric_codegen::CodegenError::Typeck(errors) => render_type_errors(&map, &errors),
        other => other.to_string(),
    })?;
    if let Some(out) = &options.output {
        fs::write(out, rust).map_err(|e| format!("{}: {e}", out.display()))?;
        return Ok(format!("Wrote {}", out.display()));
    }
    Ok(rust)
}

fn run_single_file(command: &str, options: &Options) -> Result<String, String> {
    let (program, mut map) = parse_file(&options.file)?;
    let ctx = isl::Context::new();
    if command == "run"
        && let Some(expr) = &options.expr
    {
        let (extended, entry) = append_eval_snippet(&program, &mut map, "<cli>", expr)?;
        let checked = toric_typeck::check_program(&ctx, &extended, options.typeck)
            .map_err(|e| render_type_errors(&map, &e))?;
        return toric_eval::eval_function_with_max_ops(
            &ctx,
            &checked.elaborated,
            &entry,
            &[],
            &[],
            options.typeck.max_operations,
        )
        .map(|v| format_value(&checked.elaborated, &v))
        .map_err(|e| match e {
            EvalError::AssertionFailed { span, message } => map
                .render_diagnostic(span, "assertion failed", &message)
                .trim_end()
                .to_owned(),
            other => other.to_string(),
        });
    }
    let checked = toric_typeck::check_program(&ctx, &program, options.typeck)
        .map_err(|e| render_type_errors(&map, &e))?;
    match command {
        "inspect" => toric_codegen::inspect_program(
            &ctx,
            &program,
            &checked,
            options.item.as_deref(),
            options.typeck,
        )
        .map(|s| s.trim_end().to_owned())
        .map_err(|e| e.to_string()),
        "check" => check_summary(&ctx, &program, &checked, options.typeck),
        _ => run_entry(&ctx, &checked, options),
    }
}

pub(crate) fn check_summary(
    ctx: &isl::Context,
    program: &Program,
    checked: &toric_typeck::CheckedProgram,
    options: TypeckOptions,
) -> Result<String, String> {
    let mut summary = format!(
        "Verified {} spaces, {} lattices, {} polytopes, {} domains, {} morphisms, {} static_assert!s, {} functions, {} causal recurrence schedules, {} closed_sums, {} Fourier kernels.",
        program.spaces.len(),
        program.lattices.len(),
        program.polys.len(),
        program.doms.len(),
        program.affs.len(),
        program.total_static_asserts(),
        checked.func_types.len(),
        checked.rec_schedules.len(),
        checked.closed_sums.len(),
        checked.fourier_kernels,
    );
    if !program.explain_targets.is_empty() {
        let explained = toric_codegen::inspect_targets(
            ctx,
            program,
            checked,
            &program.explain_targets,
            options,
        )
        .map_err(|e| e.to_string())?;
        if !explained.trim().is_empty() {
            summary.push_str("\n\n");
            summary.push_str(explained.trim_end());
        }
    }
    Ok(summary)
}

fn run_entry(
    ctx: &isl::Context,
    checked: &toric_typeck::CheckedProgram,
    options: &Options,
) -> Result<String, String> {
    let name = options.function.as_deref().ok_or("missing function name")?;
    let function = checked
        .elaborated
        .function(name)
        .ok_or_else(|| format!("unknown function {name}"))?;
    let params = list(options.params.as_deref().unwrap_or(""), "integer parameter")?;
    if options.args.len() != function.args.len() {
        return Err(format!(
            "function {name} expects {} arguments, got {}",
            function.args.len(),
            options.args.len()
        ));
    }
    let values = options
        .args
        .iter()
        .zip(&function.args)
        .map(|(text, decl)| {
            argument(&checked.elaborated, text, &decl.ty)
                .map_err(|e| format!("argument {}: {e}", decl.name))
        })
        .collect::<Result<Vec<_>, _>>()?;
    toric_eval::eval_function_with_max_ops(
        ctx,
        &checked.elaborated,
        name,
        &params,
        &values,
        options.typeck.max_operations,
    )
    .map(|value| format_value(&checked.elaborated, &value))
    .map_err(|e| e.to_string())
}
