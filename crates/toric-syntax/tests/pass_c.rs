use std::fs;
use toric_eval::{EvalError, Value, eval_all_tests_with_max_ops, eval_function};
use toric_ir::{Program, Span, Ty};
use toric_syntax::{
    SourceMap, append_declarations, append_eval_snippet, format_source, parse_file, parse_program,
};
use toric_typeck::{TypeckOptions, check_program};

#[test]
fn assertions_and_unit() {
    let source = r#"
fn empty()->(){}
fn tail()->Float {assert(true); 3}
test "ok\"\\\t\r\nπ" {
empty();
assert!(true);
assert_eq!(2+2,4);
assert_near!(tail(),3.0);
assert_near!(3.0,3.1,0.2);
}
test "failure" {assert!(true); assert_eq!(1, 2);}
test "empty" {}
"#;
    let program = parse_program(source).unwrap();
    let ctx = isl::Context::new();
    let checked = check_program(&ctx, &program, TypeckOptions::default()).unwrap();
    let results = eval_all_tests_with_max_ops(&ctx, &checked.elaborated, 1_000_000);
    assert_eq!(results.len(), 3);
    assert_eq!(results[0].0, "ok\"\\\t\r\nπ");
    assert!(results[0].1.is_ok(), "{results:?}");
    assert!(results[2].1.is_ok());
    let Err(EvalError::AssertionFailed { span, .. }) = &results[1].1 else {
        panic!("{results:?}")
    };
    assert_eq!(&source[span.start..span.end], "assert_eq!(1, 2)");
}

#[test]
fn syntax_errors() {
    for (source, message) in [
        ("test \"broken\n", "unterminated string literal"),
        ("test \"broken", "unterminated string literal"),
        ("test \"x\" {\"bad\"}", "unexpected string literal"),
        (
            "test \"x\" {assert_near!(1);}",
            "assert_near! expects 2 or 3 arguments",
        ),
        ("test \"x\" {assert!();}", "assert! expects 1 argument"),
        (
            "test \"x\" {assert_eq!(1);}",
            "assert_eq! expects 2 arguments",
        ),
        ("#[explain] test \"x\" {}", "attributes are not valid"),
        ("import \"lib.toric\";", "import requires a file path"),
    ] {
        let errors = parse_program(source).unwrap_err();
        assert!(
            errors.iter().any(|e| e.message.contains(message)),
            "{errors:?}"
        );
    }
    assert!(format_source("import missing;").is_err());
}

#[test]
fn files() {
    let dir = std::env::temp_dir().join(format!("toric-syntax-{}", std::process::id()));
    fs::create_dir_all(dir.join("sub")).unwrap();
    let write = |file: &str, text: &str| fs::write(dir.join(file), text).unwrap();
    write("sub/common.toric", "fn common()->Int{1}");
    write("a.toric", "import \"sub/common.toric\";");
    write("b.toric", "import \"./sub/common.toric\";");
    let main = dir.join("main.toric");
    write("main.toric", "import \"a.toric\"; import \"b.toric\";");
    let (p, mut map) = parse_file(&main).unwrap();
    assert_eq!(p.functions.len(), 1);
    let updated = append_declarations(
        &p,
        &mut map,
        "input",
        "import \"a.toric\"; fn next()->Int{common()}",
        Some(&dir),
    )
    .unwrap();
    assert_eq!(updated.functions.len(), 2);
    write("a.toric", "import \"b.toric\";");
    write("b.toric", "import \"a.toric\";");
    assert!(
        parse_file(&main)
            .unwrap_err()
            .contains("import cycle detected")
    );
    write("lib.toric", "fn need_two[t: Int | t >= 2]() -> Int { t }");
    write(
        "main.toric",
        "import \"lib.toric\";\nfn caller[n: Int | n >= 1]() -> Int { need_two[n]() }",
    );
    let (p, map) = parse_file(&main).unwrap();
    let Err(errors) = check_program(&isl::Context::new(), &p, TypeckOptions::default()) else {
        panic!()
    };
    let rendered = map.render_type_error(&errors[0]);
    assert!(rendered.contains("main.toric:2:"), "{rendered}");
    assert!(
        rendered.contains(&format!("  ::: {}/lib.toric:1:22", dir.display())),
        "{rendered}"
    );
    write("lib.toric", "test \"broken");
    write(
        "main.toric",
        "import \"lib.toric\";\nimport \"missing.toric\";",
    );
    let err = parse_file(&main).unwrap_err();
    assert!(
        err.contains("lib.toric:1:6") && err.contains("main.toric:2:1"),
        "{err}"
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn incremental() {
    let mut map = SourceMap::from_single("first", "π");
    assert!(
        append_declarations(&Program::new(), &mut map, "bad", "?", None)
            .unwrap_err()
            .contains("bad:1:1")
    );
    let base = map.add_file("next", None, "abc".into());
    assert_eq!(base, 3);
    assert!(
        map.render_diagnostic(Span::new(2, 2), "label", "msg")
            .contains("first:1:2")
    );
    assert!(
        map.render_diagnostic(Span::new(3, 4), "label", "msg")
            .contains("next:1:1")
    );
}

#[test]
fn snippets() {
    let source = r"
poly P = { [x]: R^1 | -1 <= 2*x <= 1 };
poly W = { [x]: R^1 | -2 <= x <= 2 };
dom D = W @ Z^1;
fn __toric_eval_entry_1()->Int{42}
";
    let mut map = SourceMap::from_single("base", source);
    let program = parse_program(source).unwrap();
    let ctx = isl::Context::new();
    for expr in [
        "__toric_eval_entry_1()+1",
        "[1.0,2.0]",
        "for n in D => 1",
        "let s: D => Complex = for n in D => inv_fourier(P)(n); bandlimited(P,Z^1,W,s)",
    ] {
        let (p, entry) = append_eval_snippet(&program, &mut map, "expr", expr).unwrap();
        assert_eq!(entry, "__toric_eval_entry_2");
        let checked = check_program(&ctx, &p, TypeckOptions::default()).unwrap();
        let ty = &checked
            .func_types
            .iter()
            .find(|(name, _)| name == &entry)
            .unwrap()
            .1;
        let value = eval_function(&ctx, &checked.elaborated, &entry, &[], &[]).unwrap();
        assert!(matches!(
            (ty, value),
            (Ty::Int, Value::Int(43))
                | (Ty::VecR { dim: 2, .. }, Value::VecR { .. })
                | (Ty::Table { .. }, Value::Table(_))
                | (Ty::Bandlimited { .. }, Value::Bandlimited(_))
        ));
    }
}

#[test]
fn comments() {
    let source = r#"import"missing.toric";// trailing


// alone
#[explain]fn f(x:Int)->Int{let a=-x;/* keep */a- -1}
test"// text"{assert!( !false );// check
}"#;
    let expected = r#"import "missing.toric"; // trailing

// alone
#[explain]
fn f(x: Int) -> Int {
    let a = -x; /* keep */
    a - -1
}
test "// text" {
    assert!(!false); // check
}
"#;
    let formatted = format_source(source).unwrap();
    assert_eq!(formatted, expected);
    assert_eq!(format_source(&formatted).unwrap(), formatted);
}

#[test]
fn examples() {
    let mut count = 0;
    for item in fs::read_dir("../../examples").unwrap() {
        let path = item.unwrap().path();
        if path.extension().is_none_or(|ext| ext != "toric") {
            continue;
        }
        let source = fs::read_to_string(&path).unwrap();
        let formatted = format_source(&source).unwrap();
        assert_eq!(format_source(&formatted).unwrap(), formatted);
        let types = |s: &str| {
            let program = parse_program(s).unwrap();
            check_program(&isl::Context::new(), &program, TypeckOptions::default())
                .unwrap()
                .func_types
        };
        assert_eq!(types(&source), types(&formatted));
        count += 1;
    }
    assert_eq!(count, 8);
}

#[test]
fn formatting_operators_and_paths() {
    let source = r"/* header */space S=Space < 2 > :: euclidean ( );
poly P=[ - 1 ..= 1 ] ^ 2;
poly Q={ [x,y]:R ^ 2 | 0<=x<=1 and y>0 };
fn power [N:Int | N>=1] (x:Float)->Float{if(x<0.0){-x ^ 2}else{x+1.0}}
fn imag()->Complex{2.0i}
fn pair(t:(Int,Int))->Int{t . 0-t . 1}";
    let formatted = format_source(source).unwrap();
    for part in [
        "/* header */\nspace S = Space<2>::euclidean();",
        "poly P = [-1..=1]^2;",
        "poly Q = { [x, y]: R^2 | 0 <= x <= 1 and y > 0 };",
        "fn power[N: Int | N >= 1](x: Float) -> Float {",
        "    if (x < 0.0) {\n        -x^2\n    } else {\n        x + 1.0",
        "    2.0i",
        "    t.0 - t.1",
    ] {
        assert!(formatted.contains(part), "{formatted}");
    }
    assert_eq!(format_source(&formatted).unwrap(), formatted);
}
