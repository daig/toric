#![forbid(unsafe_code)]

use poly_cli::run_cli;
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

const EXAMPLES: [&str; 4] = [
    "01_bcc_shannon_dealiasing.poly",
    "02_hexagonal_a2_sampling.poly",
    "03_robins_ehrhart_brion.poly",
    "04_wavefront_and_packed_tri.poly",
];

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let path = std::env::temp_dir().join(format!(
                "poly-cli-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(e) => panic!("{e}"),
            }
        }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn example(index: usize) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(EXAMPLES[index])
}

fn cli(command: &str, file: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_poly"))
        .arg(command)
        .arg(file)
        .args(args)
        .output()
        .unwrap()
}

fn success(output: Output) -> String {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        output.stderr,
        [],
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

fn run(index: usize, args: &[&str]) -> String {
    success(cli("run", &example(index), args))
}

fn near(actual: f64, expected: f64) {
    assert!((actual - expected).abs() < 1e-12, "{actual} != {expected}");
}

fn real_complex(actual: &str, expected: f64) {
    let body = actual.strip_suffix('i').unwrap();
    let split = body
        .char_indices()
        .skip(1)
        .find(|&(i, c)| matches!(c, '+' | '-') && !matches!(body.as_bytes()[i - 1], b'e' | b'E'))
        .unwrap()
        .0;
    near(body[..split].parse().unwrap(), expected);
    near(body[split..].parse().unwrap(), 0.0);
}

#[test]
fn check_all_examples() {
    for i in 0..EXAMPLES.len() {
        let report = success(cli("check", &example(i), &[]));
        assert!(report.contains("Verified"));
        for label in [
            "spaces",
            "lattices",
            "polytopes",
            "domains",
            "static_assert!s",
            "functions",
            "causal recurrence schedules",
            "closed_sums",
            "Fourier kernels",
        ] {
            assert!(report.contains(label), "{report}");
        }
    }
}

#[test]
fn run_spectral_examples() {
    real_complex(&run(0, &["--fn", "transform", "--arg", "[0,0,0]"]), 0.5);
    real_complex(&run(0, &["--fn", "transform", "--arg", "[1,1,0]"]), 0.0);
    real_complex(&run(0, &["--fn", "reconstruct", "--arg", "[0,0,0]"]), 0.5);
    real_complex(&run(0, &["--fn", "dealiased", "--arg", "[0,0,0]"]), 0.25);
    let hex_volume = 3.0_f64.sqrt() / 2.0;
    near(run(1, &["--fn", "volume"]).parse().unwrap(), hex_volume);
    real_complex(
        &run(1, &["--fn", "transform", "--arg", "[0,0]"]),
        hex_volume,
    );
    real_complex(
        &run(1, &["--fn", "reconstruct", "--arg", "[0,0]"]),
        hex_volume,
    );
    real_complex(&run(1, &["--fn", "dealiased", "--arg", "[0,0]"]), 0.75);
    assert!(run(1, &["--fn", "make"]).contains("Bandlimited"));
}

#[test]
fn run_discrete_examples() {
    assert_eq!(
        run(2, &["--fn", "count", "--params", "1000000"]),
        "125000750001"
    );
    assert_eq!(run(2, &["--fn", "open_count", "--params", "10"]), "6");
    assert_eq!(run(2, &["--fn", "open_count", "--params", "11"]), "10");
    real_complex(
        &run(
            2,
            &["--fn", "transform", "--params", "1000000", "--arg", "[0,0]"],
        ),
        125_000_750_001.0,
    );
    assert_eq!(run(2, &["--fn", "moment", "--params", "10"]), "285");
    assert_eq!(run(3, &["--fn", "corner", "--params", "5"]), "70");
    assert_eq!(run(3, &["--fn", "packed_sum", "--params", "5"]), "60");
    assert!(run(3, &["--fn", "packed", "--params", "5"]).contains("15 entries"));
    assert!(run(3, &["--fn", "band", "--params", "5"]).contains("13 entries"));
}

#[test]
fn build_and_compile_every_example() {
    let scratch = Scratch::new();
    for i in 0..EXAMPLES.len() {
        let source = scratch.0.join(format!("showcase_{i}.rs"));
        let report = success(cli("build", &example(i), &["-o", source.to_str().unwrap()]));
        assert!(report.contains("Wrote"));
        assert!(
            fs::read_to_string(&source)
                .unwrap()
                .starts_with("#![forbid(unsafe_code)]")
        );
        let compiler = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
        let output = Command::new(compiler)
            .args([
                "--edition",
                "2024",
                "--crate-type",
                "lib",
                "-O",
                "-D",
                "warnings",
            ])
            .arg(&source)
            .arg("-o")
            .arg(source.with_extension("rlib"))
            .output()
            .unwrap();
        success(output);
    }
}

#[test]
fn diagnostics_include_both_witnesses() {
    let scratch = Scratch::new();
    let file = scratch.0.join("buggy.poly");
    let source = format!(
        "{}\n{}",
        fs::read_to_string(example(0))
            .unwrap()
            .replace("packs(TruncOct, BCC)", "packs(2 * TruncOct, BCC)"),
        fs::read_to_string(example(3))
            .unwrap()
            .replace("dp[i-1,j]", "dp[i-2,j]")
    );
    fs::write(&file, &source).unwrap();
    let result = cli("check", &file, &[]);
    assert_eq!(result.status.code(), Some(1));
    let diagnostic = String::from_utf8(result.stderr).unwrap();
    for (needle, message) in [
        ("packs(2 * TruncOct", "witness overlap point"),
        ("dp[i-2,j]", "witness coordinates"),
    ] {
        let line = source
            .lines()
            .position(|line| line.contains(needle))
            .unwrap()
            + 1;
        assert!(
            diagnostic.contains(&format!("buggy.poly:{line}:")),
            "{diagnostic}"
        );
        assert!(diagnostic.contains(message), "{diagnostic}");
    }
    assert!(diagnostic.contains("^^"), "{diagnostic}");
    assert!(!cli("run", &file, &["--fn", "volume"]).status.success());
}

#[test]
fn argument_parsing_and_library_entry() {
    let scratch = Scratch::new();
    let file = scratch.0.join("args.poly");
    fs::write(&file, "fn identity(a: Int, b: Float, c: Complex, d: Bool, v: R^2) -> Complex { if d { c + exp(i * (float(a) + b)) } else { c } }").unwrap();
    let file = file.to_str().unwrap();
    for (input, expected) in [
        ("1.0+2.0i", "1+2i"),
        ("-1e-2-2e-3i", "-0.01-0.002i"),
        ("3.5", "3.5+0i"),
    ] {
        assert_eq!(
            run_cli([
                "run",
                file,
                "--fn",
                "identity",
                "--arg",
                "-42",
                "--arg",
                "1.5",
                "--arg",
                input,
                "--arg",
                "false",
                "--arg",
                "[0.25,0.5]"
            ])
            .unwrap(),
            expected
        );
    }
    assert!(run_cli(["--help"]).unwrap().contains("Usage"));
    assert!(run_cli(["check", file, "--max-ops", "bad"]).is_err());
    assert!(run_cli(["run", file, "--fn", "identity"]).is_err());
    assert!(
        run_cli(["build", file, "--no-prelude"])
            .unwrap()
            .contains("pub fn identity")
    );
}
