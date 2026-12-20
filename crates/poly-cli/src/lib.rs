#![forbid(unsafe_code)]

use poly_eval::{TableValue, Value};
use poly_geom::Complex;
use poly_ir::Ty;
use poly_typeck::TypeckOptions;
use std::{fs, path::PathBuf};

const HELP: &str = "Usage:
  poly check <file.poly> [--max-ops <u64>]
  poly run <file.poly> --fn <name> [--params p0,p1,...] [--arg <val>]... [--max-ops <u64>]
  poly build <file.poly> [-o <out.rs>] [--no-prelude] [--max-ops <u64>]
  poly help | --help

Arguments: integers, floats, complex numbers (1+2i), booleans, or vectors ([1,2]).
Pass negative values directly after --arg.";

#[derive(Default)]
struct Options {
    file: PathBuf,
    function: Option<String>,
    params: Option<String>,
    args: Vec<String>,
    output: Option<PathBuf>,
    no_prelude: bool,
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
            "--max-ops" if !max_ops_seen => {
                options.typeck.max_operations = parse(&next()?, "operation limit")?;
                max_ops_seen = true;
            }
            "--fn" if command == "run" && options.function.is_none() => {
                options.function = Some(next()?);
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
            _ if !flag.starts_with('-') && options.file.as_os_str().is_empty() => {
                options.file = flag.into();
            }
            _ => return Err(format!("unexpected argument {flag}\n{HELP}")),
        }
    }
    if options.file.as_os_str().is_empty() {
        return Err(format!("missing input file\n{HELP}"));
    }
    if command == "run" && options.function.is_none() {
        return Err("run requires --fn <name>".into());
    }
    Ok(options)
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

fn argument(text: &str, ty: &Ty) -> Result<Value, String> {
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
        _ => return Err(format!("CLI arguments of type {ty} are unsupported")),
    })
}

fn format_table(table: &TableValue) -> String {
    let mut entries: Vec<_> = table
        .entries
        .iter()
        .take(8)
        .map(|(coords, value)| format!("{coords:?}: {}", format_value(value)))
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

fn format_value(value: &Value) -> String {
    match value {
        Value::Int(v) => v.to_string(),
        Value::Float(v) => v.to_string(),
        Value::Complex(v) => format!("{}{:+}i", v.re, v.im),
        Value::Bool(v) => v.to_string(),
        Value::VecR { coords, .. } => format!("{coords:?}"),
        Value::Index { lattice_coords, .. } => format!("{lattice_coords:?}"),
        Value::Coset { coords, .. } => format!("Coset({coords:?})"),
        Value::CosetTable { entries, .. } => {
            let mut preview = entries.iter().take(8).map(format_value).collect::<Vec<_>>();
            if entries.len() > 8 {
                preview.push(format!("… {} more", entries.len() - 8));
            }
            format!(
                "CosetTable ({} entries) [{}]",
                entries.len(),
                preview.join(", ")
            )
        }
        Value::Table(table) => format_table(table),
        Value::Bandlimited(field) => format!(
            "Bandlimited (lattice {}) {}",
            field.lattice.0,
            format_table(&field.samples)
        ),
        Value::Tuple(values) => format!(
            "({})",
            values
                .iter()
                .map(format_value)
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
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
    if !matches!(command.as_str(), "check" | "run" | "build") {
        return Err(format!("unknown command {command}\n{HELP}"));
    }
    let options = parse_options(&command, args)?;
    let path = options.file.display().to_string();
    let source = fs::read_to_string(&options.file).map_err(|e| format!("{path}: {e}"))?;
    let program = poly_syntax::parse_program(&source).map_err(|errors| {
        errors
            .iter()
            .map(|e| poly_syntax::render_syntax_error(&source, &path, e))
            .collect::<Vec<_>>()
            .join("\n")
    })?;
    let ctx = isl::Context::new();
    let render = |errors: Vec<poly_typeck::TypeError>| {
        errors
            .iter()
            .map(|e| poly_syntax::render_type_error(&source, &path, e))
            .collect::<Vec<_>>()
            .join("\n")
    };
    if command == "build" {
        let rust = poly_codegen::emit_rust(
            &ctx,
            &program,
            poly_codegen::CodegenOptions {
                typeck: options.typeck,
                emit_runtime_prelude: !options.no_prelude,
            },
        )
        .map_err(|e| match e {
            poly_codegen::CodegenError::Typeck(errors) => render(errors),
            other => other.to_string(),
        })?;
        if let Some(out) = options.output {
            fs::write(&out, rust).map_err(|e| format!("{}: {e}", out.display()))?;
            return Ok(format!("Wrote {}", out.display()));
        }
        return Ok(rust);
    }
    let checked = poly_typeck::check_program(&ctx, &program, options.typeck).map_err(render)?;
    if command == "check" {
        return Ok(format!(
            "Verified {} spaces, {} lattices, {} polytopes, {} domains, {} static_assert!s, {} functions, {} causal recurrence schedules, {} closed_sums, {} Fourier kernels.",
            program.spaces.len(),
            program.lattices.len(),
            program.polys.len(),
            program.doms.len(),
            program.total_static_asserts(),
            checked.func_types.len(),
            checked.rec_schedules.len(),
            checked.closed_sums.len(),
            checked.fourier_kernels,
        ));
    }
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
            argument(text, &decl.ty).map_err(|e| format!("argument {}: {e}", decl.name))
        })
        .collect::<Result<Vec<_>, _>>()?;
    poly_eval::eval_function_with_max_ops(
        &ctx,
        &checked.elaborated,
        name,
        &params,
        &values,
        options.typeck.max_operations,
    )
    .map(|value| format_value(&value))
    .map_err(|e| e.to_string())
}
