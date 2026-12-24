#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};
use toric_cli::run_cli;

const EXAMPLES: [&str; 8] = [
    "01_bcc_shannon_dealiasing.toric",
    "02_hexagonal_a2_sampling.toric",
    "03_robins_ehrhart_brion.toric",
    "04_wavefront_and_packed_tri.toric",
    "05_permutohedron_stokes_polar.toric",
    "06_cosets_congruences_dft.toric",
    "07_poisson_hilbert_e8.toric",
    "08_affine_morphisms_adjoints_cute.toric",
];

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let path = std::env::temp_dir().join(format!(
                "toric-cli-{}-{}",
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
    Command::new(env!("CARGO_BIN_EXE_toric"))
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
    assert_eq!(run(4, &["--fn", "perm_dim"]), "2");
    near(
        run(4, &["--fn", "perm_area", "--params", "2"])
            .parse()
            .unwrap(),
        12.0 * 3.0_f64.sqrt(),
    );
    near(
        run(4, &["--fn", "perm_perimeter"]).parse().unwrap(),
        6.0 * 2.0_f64.sqrt(),
    );
    near(run(4, &["--fn", "cross_vol"]).parse().unwrap(), 4.0 / 3.0);
    near(run(4, &["--fn", "pick_residual"]).parse().unwrap(), 0.0);
    near(
        run(
            4,
            &[
                "--fn",
                "stokes_residual",
                "--arg",
                "[0.7,-0.3,1.1]",
                "--arg",
                "[0.23,-0.41,0.17]",
            ],
        )
        .parse()
        .unwrap(),
        0.0,
    );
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
    real_complex(
        &run(
            2,
            &[
                "--fn",
                "spectral_derivative",
                "--params",
                "100000",
                "--arg",
                "[1, 0]",
                "--arg",
                "[0, 0]",
            ],
        ),
        20_834_583_350_000.0,
    );
    near(
        run(
            2,
            &["--fn", "trig_moment", "--params", "1000000", "--arg", "0.5"],
        )
        .parse()
        .unwrap(),
        -500_000.0,
    );
    assert_eq!(run(3, &["--fn", "corner", "--params", "5"]), "70");
    assert_eq!(run(3, &["--fn", "packed_sum", "--params", "5"]), "60");
    assert!(run(3, &["--fn", "packed", "--params", "5"]).contains("15 entries"));
    assert!(run(3, &["--fn", "band", "--params", "5"]).contains("13 entries"));
}

#[test]
fn run_coset_and_congruence_examples() {
    assert_eq!(run(5, &["--fn", "coset_order"]), "3");
    near(
        run(5, &["--fn", "dft_parseval_conv_residual"])
            .parse()
            .unwrap(),
        0.0,
    );
    assert_eq!(
        run(5, &["--fn", "red_count", "--params", "1000001"]),
        "500001000001"
    );
    assert_eq!(
        run(5, &["--fn", "checkerboard_alternating", "--params", "7"]),
        "1"
    );
    assert_eq!(
        run(5, &["--fn", "checkerboard_alternating", "--params", "8"]),
        "0"
    );
    assert_eq!(
        run(
            5,
            &[
                "--fn",
                "periodic_transform",
                "--params",
                "300000",
                "--arg",
                "[0,0]",
            ],
        ),
        "240000000000-45000000000i"
    );
    near(
        run(5, &["--fn", "periodic_residual", "--arg", "[0.19,-0.31]"])
            .parse()
            .unwrap(),
        0.0,
    );
}

#[test]
fn run_pass4_hilbert_and_e8_examples() {
    real_complex(
        &run(
            6,
            &[
                "--fn",
                "scaled_shifted_fourier",
                "--params",
                "4",
                "--arg",
                "[0,0]",
            ],
        ),
        8.0,
    );
    near(
        run(
            6,
            &[
                "--fn",
                "similarity_fourier_residual",
                "--arg",
                "[0.27,-0.41]",
            ],
        )
        .parse()
        .unwrap(),
        0.0,
    );
    assert_eq!(run(6, &["--fn", "dynamic_dispatch", "--arg", "1"]), "0");
    assert_eq!(run(6, &["--fn", "dynamic_dispatch", "--arg", "4"]), "40");
    assert_eq!(
        run(6, &["--fn", "dynamic_dispatch", "--arg", "100"]),
        "343400"
    );
    let subband = run(6, &["--fn", "orthogonal_subband_check"]);
    let (inner_str, norm_str) = subband
        .trim_start_matches('(')
        .trim_end_matches(')')
        .split_once(", ")
        .unwrap();
    real_complex(inner_str, 0.0);
    near(norm_str.parse().unwrap(), 2.0);
    near(
        run(
            6,
            &["--fn", "cross_band_hilbert_residual", "--arg", "[0.37]"],
        )
        .parse()
        .unwrap(),
        0.0,
    );
    assert_eq!(run(6, &["--fn", "e8_kissing"]), "240");
    near(
        run(6, &["--fn", "e8_lambda1"]).parse().unwrap(),
        2.0_f64.sqrt(),
    );
    near(
        run(6, &["--fn", "e8_density"]).parse().unwrap(),
        std::f64::consts::PI.powi(4) / 384.0,
    );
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
    let file = scratch.0.join("buggy.toric");
    let source = format!(
        "{}\n{}",
        fs::read_to_string(example(0))
            .unwrap()
            .replace("packs(TruncOct, BCC)", "packs(2 * TruncOct, BCC)"),
        fs::read_to_string(example(3))
            .unwrap()
            .replace("dp[i - 1, j]", "dp[i - 2, j]")
    );
    fs::write(&file, &source).unwrap();
    let result = cli("check", &file, &[]);
    assert_eq!(result.status.code(), Some(1));
    let diagnostic = String::from_utf8(result.stderr).unwrap();
    for (needle, message) in [
        ("packs(2 * TruncOct", "witness overlap point"),
        ("dp[i - 2, j]", "witness coordinates"),
    ] {
        let line = source
            .lines()
            .position(|line| line.contains(needle))
            .unwrap()
            + 1;
        assert!(
            diagnostic.contains(&format!("buggy.toric:{line}:")),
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
    let file = scratch.0.join("args.toric");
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
    assert_eq!(
        run_cli(["--version"]).unwrap(),
        format!("toric {}", env!("CARGO_PKG_VERSION"))
    );
    assert_eq!(
        run_cli(["-V"]).unwrap(),
        format!("toric {}", env!("CARGO_PKG_VERSION"))
    );
    assert!(run_cli(["check", file, "--max-ops", "bad"]).is_err());
    assert!(run_cli(["run", file, "--fn", "identity"]).is_err());
    assert!(
        run_cli(["build", file, "--no-prelude"])
            .unwrap()
            .contains("pub fn identity")
    );
}

const V1_1_SOURCE: &str = r"
space Hex2 = Space<2>::with_gram([[1, 1/2], [1/2, 1]]);
lattice L2 = Lattice::from_cols([[1, 1], [1, 4]]);
lattice TwoZ = (Z^1).scale(2);
lattice SixZ = { [x] in TwoZ | x % 3 == 0 };
lattice D5 = Lattice::checkerboard_d(5);

poly P = { [x, y]: R^2 | x >= 0 and y >= 0 and 2*x + 2*y <= 1 };
dom Tri[t: Int | t >= 1] = (t * P) @ Z^2;
dom OpenTri[t: Int | t >= 1] = interior(t * P) @ Z^2;
static_assert!(subset(OpenTri[t], Tri[t]));
static_assert!(packs(voronoi(D5), D5));

dom BoxL2 = { [x, y]: R^2 | 0 <= x <= 6 and 0 <= y <= 6 } @ L2;
dom LowerTri[N: Int | N >= 1] = { [i, j]: R^2 | 0 <= j <= i < N } @ Z^2;

fn mixed_complex_and_exp() -> Complex {
    let x = { let y = 1; y };
    let z = (x + 0.0) + 2.0i + complex(1.0, -1.0);
    exp(z)
}

fn hex_norm_and_neg(v: VecR(Hex2)) -> Float {
    norm(-v)
}

fn scaled_brion[t: Int | t >= 1](xi: R^2) -> Complex {
    closed_sum n in Tri[t] =>
        2.0 * exp(2.0 * pi * i * dot(n, xi)) - exp(2.0 * pi * i * dot(n, xi))
}

fn l2_copy() -> (Int, Int) {
    let tbl = for [i, j] in BoxL2 => i + 10 * j;
    let copy = for [i, j] in BoxL2 => tbl[i, j];
    (
        sum [i, j] in BoxL2 => copy[i, j],
        (sum [i, j] in BoxL2 => copy[i, j]) - (sum p in BoxL2 => tbl[p]),
    )
}

fn sublattice_det() -> Float {
    det(SixZ)
}

fn euclid_mod(a: Int, b: Int) -> Int {
    (a % b) + 10 * (a / b)
}

fn packed_tri[N: Int | N >= 1]() -> #[layout(packed)] LowerTri[N] => Int {
    #[layout(packed)] for [i, j] in LowerTri[N] => i + j
}

// Runtime prelude & Rust 2024 keyword hygiene checks
fn dot() -> Int { 11 }
fn factorial() -> Int { 22 }
fn determinant() -> Int { 33 }
fn gen() -> Int { 1 + (if true { 41 } else { 0 }) }
";

#[test]
fn v1_1_stabilization_regressions() {
    let scratch = Scratch::new();
    let file = scratch.0.join("v1_1_suite.toric");
    fs::write(&file, V1_1_SOURCE).unwrap();

    let report = success(cli("check", &file, &[]));
    assert!(report.contains("2 static_assert!s"), "{report}");
    assert!(report.contains("11 functions"), "{report}");

    assert_eq!(success(cli("run", &file, &["--fn", "sublattice_det"])), "6");
    assert_eq!(success(cli("run", &file, &["--fn", "l2_copy"])), "(51, 0)");
    assert_eq!(
        success(cli(
            "run",
            &file,
            &["--fn", "euclid_mod", "--arg", "-1", "--arg", "2"]
        )),
        "-9"
    );
    near(
        success(cli(
            "run",
            &file,
            &["--fn", "hex_norm_and_neg", "--arg", "[1, 1]"],
        ))
        .parse()
        .unwrap(),
        3.0_f64.sqrt(),
    );
    real_complex(
        &success(cli(
            "run",
            &file,
            &[
                "--fn",
                "scaled_brion",
                "--params",
                "100000",
                "--arg",
                "[0, 0]",
            ],
        )),
        1_250_075_001.0,
    );
    assert_eq!(success(cli("run", &file, &["--fn", "gen"])), "42");

    let emitted_path = scratch.0.join("v1_1_suite.rs");
    success(cli("build", &file, &["-o", emitted_path.to_str().unwrap()]));
    let emitted = fs::read_to_string(&emitted_path).unwrap();
    assert!(!emitted.contains("__toric_static_assert_"), "{emitted}");
    let layout_fn = emitted
        .split("fn __toric_layout_0_index")
        .nth(1)
        .and_then(|s| s.split("fn __toric_layout_0_contains").next())
        .unwrap();
    assert!(
        !layout_fn.contains("if "),
        "packed LowerTri index should be branchless:\n{layout_fn}"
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
        .arg(&emitted_path)
        .arg("-o")
        .arg(emitted_path.with_extension("rlib"))
        .output()
        .unwrap();
    success(output);
}

#[test]
fn v1_1_stabilization_rejections() {
    let scratch = Scratch::new();
    let bad_param = scratch.0.join("bad_param.toric");
    fs::write(
        &bad_param,
        "space Hex2 = Space<2>::with_gram([[1,1/2],[1/2,1]]);\npoly Broken[t: Int] = ({ [x,y]: R^2 | 0 <= x <= t and 0 <= y <= t }) + ({ [a,b]: Hex2 | 0 <= a <= 1 and 0 <= b <= 1 });",
    )
    .unwrap();
    assert!(!cli("check", &bad_param, &[]).status.success());

    let dup_fn = scratch.0.join("dup_fn.toric");
    fs::write(&dup_fn, "fn f() -> Int { 1 }\nfn f() -> Float { 2.0 }").unwrap();
    assert!(!cli("check", &dup_fn, &[]).status.success());
}

#[test]
fn inspect_and_explain_cli() {
    let ehrhart = success(cli("inspect", &example(2), &["--item", "Tri"]));
    assert!(
        ehrhart.contains("t % 2 == 0 => (8 + 6*t + t^2) / 8"),
        "{ehrhart}"
    );
    assert!(
        ehrhart.contains("t % 2 == 1 => (3 + 4*t + t^2) / 8"),
        "{ehrhart}"
    );

    let moment = success(cli("inspect", &example(6), &["--item", "triangle_moment"]));
    assert!(moment.contains("(2*t + 3*t^2 + t^3) / 3"), "{moment}");

    let layouts = success(cli("inspect", &example(3), &[]));
    assert!(layouts.contains("PackedEhrhart, 1 buffer"), "{layouts}");
    assert!(layouts.contains("100% dense"), "{layouts}");
    assert!(layouts.contains("schedule:"), "{layouts}");
    assert!(layouts.contains("tile(4, 4)"), "{layouts}");

    let named_field = run(1, &["--fn", "make"]);
    assert!(named_field.contains("Bandlimited (Dual)"), "{named_field}");

    let scratch = Scratch::new();
    let explained = scratch.0.join("explained.toric");
    fs::write(
        &explained,
        "poly BaseTri = conv([0,0],[1/2,0],[0,1/2]);\n#[explain] dom Tri[t: Int | t >= 1] = (t * BaseTri) @ Z^2;\n#[explain] fn s(xi: R^2) -> Float { facet_sum (F, n) in BaseTri => hausdorff_vol(F) }\n",
    )
    .unwrap();
    let report = success(cli("check", &explained, &[]));
    assert!(report.contains("Verified"), "{report}");
    assert!(report.contains("dom Tri[t | t >= 1]"), "{report}");
    assert!(report.contains("t % 2 == 0"), "{report}");
    near(
        success(cli("run", &explained, &["--fn", "s", "--arg", "[0,0]"]))
            .parse()
            .unwrap(),
        1.0 + 0.5_f64.sqrt(),
    );

    let diag_file = scratch.0.join("precond_multi.toric");
    fs::write(
        &diag_file,
        "fn need_two[t: Int | t >= 2]() -> Int { t }\nfn caller[n: Int | n >= 1]() -> Int { need_two[n]() }\n",
    )
    .unwrap();
    let failed = cli("check", &diag_file, &[]);
    assert!(!failed.status.success());
    let stderr = String::from_utf8(failed.stderr).unwrap();
    assert!(stderr.contains("counterexample: n = 1"), "{stderr}");
    assert!(
        stderr.contains("required by precondition on `need_two` here"),
        "{stderr}"
    );
    assert!(
        stderr.contains("= help: refine parameter context"),
        "{stderr}"
    );
}

#[test]
fn toric_test_examples_and_compiled_rust_tests() {
    let examples_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let report = success(cli("test", &examples_dir, &[]));
    assert!(
        report.contains("Summary: 8 test(s) passed, 19 static_assert!s verified across 8 file(s)."),
        "{report}"
    );

    let scratch = Scratch::new();
    let failing = scratch.0.join("failing_test.toric");
    fs::write(
        &failing,
        "test \"good\" {\n    assert_eq!(2 + 2, 4);\n}\ntest \"bad near\" {\n    assert_near!(1.0, 2.0, 1e-3);\n}\n",
    )
    .unwrap();
    let failed = cli("test", &failing, &[]);
    assert!(!failed.status.success());
    let stderr = String::from_utf8(failed.stderr).unwrap();
    assert!(stderr.contains("PASS"), "{stderr}");
    assert!(stderr.contains("FAIL"), "{stderr}");
    assert!(stderr.contains("failing_test.toric:5:5"), "{stderr}");
    assert!(
        stderr.contains("|left - right| = 1e0 > tol = 1e-3"),
        "{stderr}"
    );
    assert!(stderr.contains("Summary: 1 passed; 1 failed."), "{stderr}");

    let compiler = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    for idx in [4, 5, 6, 7] {
        let rs_path = scratch.0.join(format!("test_bin_{idx}.rs"));
        let bin_path = scratch.0.join(format!("test_bin_{idx}"));
        success(cli(
            "build",
            &example(idx),
            &["--tests", "-o", rs_path.to_str().unwrap()],
        ));
        let compile_out = Command::new(&compiler)
            .args(["--edition", "2024", "--test", "-O", "-D", "warnings"])
            .arg(&rs_path)
            .arg("-o")
            .arg(&bin_path)
            .output()
            .unwrap();
        success(compile_out);
        let test_out = Command::new(&bin_path).output().unwrap();
        assert!(
            test_out.status.success(),
            "{}",
            String::from_utf8_lossy(&test_out.stdout)
        );
        let stdout = String::from_utf8(test_out.stdout).unwrap();
        assert!(stdout.contains("1 passed; 0 failed"), "{stdout}");
    }
}

#[test]
fn multi_file_imports_and_cross_file_diagnostics() {
    let scratch = Scratch::new();
    let sub = scratch.0.join("sub");
    fs::create_dir_all(&sub).unwrap();
    fs::write(
        sub.join("common.toric"),
        "poly BaseTri = conv([0, 0], [1, 0], [0, 1]);\nfn need_two[t: Int | t >= 2]() -> Int {\n    t\n}\n",
    )
    .unwrap();
    fs::write(
        scratch.0.join("left.toric"),
        "import \"sub/common.toric\";\nfn left_area() -> Float {\n    vol(BaseTri)\n}\n",
    )
    .unwrap();
    fs::write(
        scratch.0.join("right.toric"),
        "import \"./sub/common.toric\";\nfn right_val() -> Int {\n    need_two[4]()\n}\n",
    )
    .unwrap();
    let main = scratch.0.join("main.toric");
    fs::write(
        &main,
        "import \"left.toric\";\nimport \"right.toric\";\ntest \"diamond import\" {\n    assert_near!(left_area(), 0.5);\n    assert_eq!(right_val(), 4);\n}\n",
    )
    .unwrap();
    let report = success(cli("test", &main, &[]));
    assert!(report.contains("PASS"), "{report}");

    let bad_main = scratch.0.join("bad_main.toric");
    fs::write(
        &bad_main,
        "import \"sub/common.toric\";\nfn bad_caller[n: Int | n >= 1]() -> Int {\n    need_two[n]()\n}\n",
    )
    .unwrap();
    let failed = cli("check", &bad_main, &[]);
    assert!(!failed.status.success());
    let stderr = String::from_utf8(failed.stderr).unwrap();
    assert!(stderr.contains("bad_main.toric:3:5"), "{stderr}");
    assert!(stderr.contains("::: "), "{stderr}");
    assert!(stderr.contains("common.toric:2:"), "{stderr}");

    let cyc_a = scratch.0.join("cyc_a.toric");
    let cyc_b = scratch.0.join("cyc_b.toric");
    fs::write(&cyc_a, "import \"cyc_b.toric\";\n").unwrap();
    fs::write(&cyc_b, "import \"cyc_a.toric\";\n").unwrap();
    let cyc_out = cli("check", &cyc_a, &[]);
    assert!(!cyc_out.status.success());
    assert!(
        String::from_utf8(cyc_out.stderr)
            .unwrap()
            .contains("import cycle detected")
    );
}

#[test]
fn expression_run_repl_and_fmt_cli() {
    let examples_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let fmt_check = success(cli("fmt", &examples_dir, &["--check"]));
    assert!(
        fmt_check.contains("All 8 file(s) formatted."),
        "{fmt_check}"
    );

    near(
        run(4, &["hausdorff_vol(2 * Perm3)"]).parse().unwrap(),
        12.0 * 3.0_f64.sqrt(),
    );
    assert_eq!(run(6, &["E8.kissing_number()"]), "240");
    let pair = run(
        6,
        &["let (ip, n) = orthogonal_subband_check(); (re(ip), n)"],
    );
    assert_eq!(pair, "(0, 2)");

    let script = "\
:help
:type two_tap_baseband()
:inspect SimpGrid
let u = two_tap_baseband()
norm(u + u.modulate([1 / 2]))
fn add_one(k: Int) -> Int {
    k + 1
}
add_one(41)
unknown_ident + 1
add_one(99)
test \"repl inline test\" {
    assert_eq!(add_one(5), 6);
}
:quit
";
    let mut out = Vec::new();
    toric_cli::run_repl_session(
        Some(&example(6)),
        toric_typeck::TypeckOptions::default(),
        std::io::Cursor::new(script),
        &mut out,
        false,
    )
    .unwrap();
    let transcript = String::from_utf8(out).unwrap();
    for needle in [
        "REPL commands:",
        "two_tap_baseband() : Bandlimited<Band, Z^1, Win>",
        "dom SimpGrid[t | t >= 2]",
        "u = Bandlimited (Z^1)",
        "2 : Float",
        "42 : Int",
        "error:",
        "100 : Int",
        "PASS repl inline test",
    ] {
        assert!(transcript.contains(needle), "{transcript}");
    }

    let scratch = Scratch::new();
    let messy = scratch.0.join("messy.toric");
    fs::write(
        &messy,
        "// header\npoly P={ [x,y]:R^2 | 0<=x<=1 and 0<=y<=1 };\nfn f(x:Int)->Int{x+1}\n",
    )
    .unwrap();
    assert!(!cli("fmt", &messy, &["--check"]).status.success());
    assert!(success(cli("fmt", &messy, &[])).contains("Formatted 1 of 1 file(s)."));
    assert!(success(cli("fmt", &messy, &["--check"])).contains("All 1 file(s) formatted."));
}

#[test]
fn phase2_aff_morphisms_cli_and_build() {
    let scratch = Scratch::new();
    let file = scratch.0.join("morphisms_p2.toric");
    let source = r#"
dom Grid[N: Int | N >= 3] = [0..N]^2 @ Z^2;
dom Interior[N: Int | N >= 3] = [1..N]^2 @ Z^2;
dom Boundary[N: Int | N >= 3] = Grid[N] \ Interior[N];
dom RightEdge[N: Int | N >= 3] = { [i, j] in Z^2 | i == N - 1 and 0 <= j < N };
dom Bulk[N: Int | N >= 3] = Grid[N] \ RightEdge[N];

aff west[N: Int | N >= 3]: Interior[N] -> Grid[N] = [i, j] -> [i - 1, j];
aff south[N: Int | N >= 3]: Interior[N] -> Grid[N] = [i, j] -> [i, j - 1];

#[explain]
aff wrap_east[N: Int | N >= 3]: Grid[N] -> Grid[N] = match [i, j] in Grid[N] {
    | RightEdge[N] => [0, j],
    | Bulk[N] => [i + 1, j],
};
aff wrap_west[N: Int | N >= 3] = wrap_east[N].inv();

static_assert!(injective(west[N]));
static_assert!(bijective(wrap_east[N]));
static_assert!(disjoint(west[N].image() \ Interior[N], Interior[N]));

fn step_back[N: Int | N >= 3](p: Index<Grid[N]>) -> Index<Grid[N]> {
    wrap_west(p)
}

fn wavefront_corner[N: Int | N >= 3]() -> Int {
    rec dp: Grid[N] => Int = match p in Grid[N] {
        | Boundary[N] => 1,
        | Interior[N] => dp[west(p)] + dp[south(p)],
    };
    let tbl = for [i, j] in Grid[N] => 10 * i + j;
    aff roundtrip = wrap_east[N].then(wrap_west[N]);
    let zero_err = sum p in Grid[N] => tbl[step_back(wrap_east(p))] - tbl[roundtrip(p)];
    dp[N - 1, N - 1] + zero_err
}

test "morphisms end to end" {
    assert_eq!(wavefront_corner[5](), 70);
}
"#;
    fs::write(&file, source).unwrap();
    success(cli("fmt", &file, &[]));
    success(cli("fmt", &file, &["--check"]));

    let check_out = success(cli("check", &file, &[]));
    assert!(check_out.contains("4 morphisms"), "{check_out}");
    assert!(check_out.contains("3 static_assert!s"), "{check_out}");
    assert!(
        check_out.contains("injective: true, surjective: true, bijective: true"),
        "{check_out}"
    );

    let test_out = success(cli("test", &file, &[]));
    assert!(test_out.contains("PASS"), "{test_out}");

    let rs_path = scratch.0.join("morphisms_p2.rs");
    let bin_path = scratch.0.join("morphisms_p2_bin");
    success(cli(
        "build",
        &file,
        &["--tests", "-o", rs_path.to_str().unwrap()],
    ));
    let compiler = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    success(
        Command::new(compiler)
            .args(["--edition", "2024", "--test", "-O", "-D", "warnings"])
            .arg(&rs_path)
            .arg("-o")
            .arg(&bin_path)
            .output()
            .unwrap(),
    );
    let bin_out = Command::new(&bin_path).output().unwrap();
    assert!(
        bin_out.status.success(),
        "{}",
        String::from_utf8_lossy(&bin_out.stdout)
    );
}

#[test]
fn phase3_views_fibers_and_push_add_cli_and_build() {
    let scratch = Scratch::new();
    let file = scratch.0.join("morphisms_p3.toric");
    let source = r#"
dom Grid[N: Int | N >= 3] = [0..N]^2 @ Z^2;
dom Interior[N: Int | N >= 3] = [1..N]^2 @ Z^2;
dom Boundary[N: Int | N >= 3] = Grid[N] \ Interior[N];
dom SumDom[N: Int | N >= 3] = [0..=2 * N - 2] @ Z^1;
dom LeftCol[N: Int | N >= 3] = { [i, j] in Z^2 | i == 0 and 0 <= j < N };
dom NonLeft[N: Int | N >= 3] = Grid[N] \ LeftCol[N];

aff west[N: Int | N >= 3]: Interior[N] -> Grid[N] = [i, j] -> [i - 1, j];
aff south[N: Int | N >= 3]: Interior[N] -> Grid[N] = [i, j] -> [i, j - 1];
aff add[N: Int | N >= 3]: Grid[N] -> SumDom[N] = [i, j] -> [i + j];
aff clamp_west[N: Int | N >= 3]: Grid[N] -> Grid[N] = match [i, j] in Grid[N] {
    | LeftCol[N] => [0, j],
    | NonLeft[N] => [i - 1, j],
};

#[explain]
fn partition_counts[N: Int | N >= 3]() -> SumDom[N] => Int {
    for y in SumDom[N] => card(add[N].fiber(y))
}

#[explain]
fn fiber_moments[N: Int | N >= 3]() -> Int {
    let per_sum = for y in SumDom[N] => closed_sum x in add[N].fiber(y) => x.0 + y.0;
    sum y in SumDom[N] => per_sum[y]
}

fn view_wavefront[N: Int | N >= 3]() -> Int {
    rec dp: Grid[N] => Int = match p in Grid[N] {
        | Boundary[N] => 1,
        | Interior[N] => {
            let w = dp.at(west[N]);
            w[p] + dp.at(south[N])[p]
        },
    };
    dp[N - 1, N - 1]
}

test "phase3 views fibers and adjoints" {
    assert_eq!(view_wavefront[5](), 70);
    let counts = partition_counts[4]();
    assert_eq!(counts[0], 1);
    assert_eq!(counts[3], 4);
    assert_eq!(counts[6], 1);

    let u = for [i, j] in Grid[5] => float(3 * i - 2 * j + 1) * 0.25;
    let v = for [i, j] in Grid[5] => float(i * i + j + 2) * 0.125;
    let lu = u.at(clamp_west[5]);
    let adj_v = v.push_add(clamp_west[5]);
    let lhs = sum p in Grid[5] => lu[p] * v[p];
    let rhs = sum q in Grid[5] => u[q] * adj_v[q];
    assert_near!(lhs, rhs, 1e-12);
}
"#;
    fs::write(&file, source).unwrap();
    success(cli("fmt", &file, &[]));
    success(cli("fmt", &file, &["--check"]));

    let inspect_out = success(cli("inspect", &file, &[]));
    assert!(
        inspect_out.contains("card add[N].fiber(y)")
            && inspect_out.contains("y.0")
            && inspect_out.contains("closed_sum add[N].fiber(y)")
            && !inspect_out.contains("__fib_"),
        "{inspect_out}"
    );

    let test_out = success(cli("test", &file, &[]));
    assert!(test_out.contains("PASS"), "{test_out}");

    let rs_path = scratch.0.join("morphisms_p3.rs");
    let bin_path = scratch.0.join("morphisms_p3_bin");
    success(cli(
        "build",
        &file,
        &["--tests", "-o", rs_path.to_str().unwrap()],
    ));
    let compiler = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    success(
        Command::new(compiler)
            .args(["--edition", "2024", "--test", "-O", "-D", "warnings"])
            .arg(&rs_path)
            .arg("-o")
            .arg(&bin_path)
            .output()
            .unwrap(),
    );
    let bin_out = Command::new(&bin_path).output().unwrap();
    assert!(
        bin_out.status.success(),
        "{}",
        String::from_utf8_lossy(&bin_out.stdout)
    );
}

#[test]
fn phase4_custom_layouts_and_schedules_cli_and_build() {
    let scratch = Scratch::new();
    let file = scratch.0.join("morphisms_p4.toric");
    let source = r#"
dom RawGrid[N: Int | N >= 3] = [0..N]^2 @ Z^2;
dom Interior[N: Int | N >= 3] = [1..N]^2 @ Z^2;
dom Boundary[N: Int | N >= 3] = RawGrid[N] \ Interior[N];
dom WaveSpace[N: Int | N >= 3] = [0..=2 * N - 2, 0..N] @ Z^2;

aff swizzle[N: Int | N >= 3]: RawGrid[N] -> RawGrid[N] = [r, c] -> [c, N - 1 - r];
aff wave2d[N: Int | N >= 3]: RawGrid[N] -> WaveSpace[N] = [i, j] -> [i + j, i];

#[layout(custom(swizzle[N]))]
dom SwizzledGrid[N: Int | N >= 3] = [0..N]^2 @ Z^2;

dom Grid8 = [0..8, 0..8] @ Z^2;
dom Tiled4x4 = [0..2, 0..2, 0..4, 0..4] @ Z^4;
aff cute_tile4: Grid8 -> Tiled4x4 = [i, j] -> [i / 4, j / 4, i % 4, (j + i) % 4];

#[explain]
fn cute_wavefront[N: Int | N >= 3]() -> Int {
    #[schedule(wave2d[N])]
    rec untiled: SwizzledGrid[N] => Int = match [i, j] in SwizzledGrid[N] {
        | Boundary[N] => 1,
        | Interior[N] => untiled[i - 1, j] + untiled[i, j - 1],
    };

    #[schedule(wave2d[N])]
    #[tile(2, 2)]
    rec tiled: SwizzledGrid[N] => Int = match [i, j] in SwizzledGrid[N] {
        | Boundary[N] => 1,
        | Interior[N] => tiled[i - 1, j] + tiled[i, j - 1],
    };

    let block = #[layout(custom(cute_tile4))] for [i, j] in Grid8 => 10 * i + j;
    untiled[N - 1, N - 1] + tiled[N - 1, N - 1] + block[7, 7] - 77
}

test "phase4 custom layouts and wavefront schedules" {
    assert_eq!(cute_wavefront[5](), 140);
}
"#;
    fs::write(&file, source).unwrap();
    success(cli("fmt", &file, &[]));
    success(cli("fmt", &file, &["--check"]));

    let inspect_out = success(cli("inspect", &file, &[]));
    assert!(
        inspect_out.contains("default_layout: custom(swizzle[N])")
            && inspect_out.contains("layout_morphism: swizzle[N]")
            && inspect_out.contains("layout_morphism: cute_tile4")
            && inspect_out.contains("coincident: [false, true], permutable: true")
            && inspect_out
                .contains("tile_coincident: [false, false], point_coincident: [false, true]")
            && inspect_out.contains("schedule_hint: schedule(wave2d[N]), tile(2, 2)"),
        "{inspect_out}"
    );

    let test_out = success(cli("test", &file, &[]));
    assert!(test_out.contains("PASS"), "{test_out}");

    let rs_path = scratch.0.join("morphisms_p4.rs");
    let bin_path = scratch.0.join("morphisms_p4_bin");
    success(cli(
        "build",
        &file,
        &["--tests", "-o", rs_path.to_str().unwrap()],
    ));
    let compiler = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    success(
        Command::new(compiler)
            .args(["--edition", "2024", "--test", "-O", "-D", "warnings"])
            .arg(&rs_path)
            .arg("-o")
            .arg(&bin_path)
            .output()
            .unwrap(),
    );
    let bin_out = Command::new(&bin_path).output().unwrap();
    assert!(
        bin_out.status.success(),
        "{}",
        String::from_utf8_lossy(&bin_out.stdout)
    );
}

#[test]
fn run_and_inspect_example_08_morphisms_showcase() {
    near(
        run(
            7,
            &[
                "--fn",
                "stencil_and_multigrid_adjoint_residual",
                "--params",
                "5",
            ],
        )
        .parse()
        .unwrap(),
        0.0,
    );
    near(
        run(
            7,
            &[
                "--fn",
                "fejer_fiber_residual",
                "--params",
                "12",
                "--arg",
                "0.17",
            ],
        )
        .parse()
        .unwrap(),
        0.0,
    );
    assert_eq!(
        run(
            7,
            &["single_fiber_moment[10000](pair_sum[10000](5000, 4999))"],
        ),
        "166716660000"
    );
    assert_eq!(
        run(7, &["--fn", "halo_cardinality", "--params", "1000"]),
        "3992"
    );
    assert_eq!(
        run(
            7,
            &["--fn", "ambient_sublattice_roundtrip", "--params", "6"],
        ),
        "0"
    );
    assert_eq!(run(7, &["--fn", "cute_swizzle_roundtrip_check"]), "0");
    assert_eq!(run(7, &["--fn", "delannoy_corner", "--params", "5"]), "321");

    let swizzle_info = success(cli("inspect", &example(7), &["--item", "cute_swizzle_8x8"]));
    assert!(
        swizzle_info.contains("injective: true, surjective: true, bijective: true"),
        "{swizzle_info}"
    );

    let tent_info = success(cli("inspect", &example(7), &["--item", "partition_tent"]));
    assert!(
        tent_info.contains("card pair_sum[N].fiber(y)")
            && tent_info.contains("1 + y.0")
            && tent_info.contains("-1 + 2*N - y.0"),
        "{tent_info}"
    );

    let cute_info = success(cli("inspect", &example(7), &["--item", "build_cute_tile"]));
    assert!(
        cute_info.contains("CustomAffine, 1 buffer")
            && cute_info.contains("layout_morphism: cute_swizzle_8x8")
            && cute_info.contains("100% dense")
            && cute_info.contains("buffer 0 alloc: 64"),
        "{cute_info}"
    );

    let delannoy_info = success(cli("inspect", &example(7), &["--item", "delannoy_corner"]));
    assert!(
        delannoy_info.contains("layout_morphism: mirror_transpose[N]")
            && delannoy_info
                .contains("tile_coincident: [false, false], point_coincident: [false, true]")
            && delannoy_info.contains("schedule_hint: schedule(wave2d[N]), tile(2, 2)"),
        "{delannoy_info}"
    );
}
