//! Standalone Rust emission.
use crate::{
    Backend, CodegenError, CodegenResult, LoweredFourier, LoweredFunction, LoweredLayout,
    LoweredLoop, LoweredModule, LoweredTest, ast, layout, math,
};
use poly_geom::{DiscreteBrion, Dom, Morphism, PolyFourier, RatMat};
use poly_ir::{
    AffExpr, BinaryOp, CosetId, DomExpr, Expr, ExprKind, IndexExpr, LatticeId, LayoutHint,
    ParamAff, PolyExpr, Program, ScheduleHint, Ty, UnaryOp,
};
use poly_typeck::{
    AnalyticKind, CheckedProgram, resolve_aff_expr, resolve_dom_expr, resolve_poly_expr,
};
use std::collections::HashMap;
use std::fmt::Write;

pub struct RustBackend;
impl Backend for RustBackend {
    fn emit_module(&self, module: &LoweredModule) -> CodegenResult<String> {
        let mut result = "#![forbid(unsafe_code)]\n#![allow(unused_parens, unused_variables, unused_mut, non_snake_case)]\n".to_owned();
        if module.emit_runtime_prelude {
            result.push_str("#[allow(dead_code)]\n#[doc(hidden)] pub mod __poly_rt {\n");
            result.push_str(include_str!("runtime.rs.txt"));
            result.push_str(include_str!("precision.rs.txt"));
            result.push_str("\n}\npub use __poly_rt::{Complex, Table, CosetTable, Bandlimited};\n");
        }
        for f in &module.functions {
            let mut args = f
                .params
                .iter()
                .map(|p| format!("p_{}: i64", p.name))
                .collect::<Vec<_>>();
            args.extend(
                f.args
                    .iter()
                    .map(|a| format!("v_{}: {}", a.name, rust_ty(&a.ty))),
            );
            writeln!(
                result,
                "pub fn {}({}) -> {} {{\n{}\n}}",
                rust_ident(&f.name),
                args.join(", "),
                rust_ty(&f.ret_ty),
                indent_body(&f.body)
            )
            .unwrap();
        }
        if module.emit_tests {
            for test in &module.tests {
                writeln!(
                    result,
                    "#[test]\nfn {}() {{\n{};\n}}",
                    test.fn_name,
                    indent_body(&test.body)
                )
                .unwrap();
            }
        }
        for layout in &module.layouts {
            result.push_str(&emit_layout(layout));
        }
        for schedule in &module.loops {
            result.push_str(&emit_loop(schedule)?);
        }
        for kernel in &module.fourier {
            result.push_str(&emit_fourier(kernel));
        }
        Ok(result)
    }
}

fn rust_ident(name: &str) -> String {
    match name {
        "self" | "super" | "crate" | "Self" => format!("fn_{name}"),
        "as" | "break" | "const" | "continue" | "else" | "enum" | "extern" | "false" | "fn"
        | "for" | "if" | "impl" | "in" | "let" | "loop" | "match" | "mod" | "move" | "mut"
        | "pub" | "ref" | "return" | "static" | "struct" | "trait" | "true" | "type" | "unsafe"
        | "use" | "where" | "while" | "async" | "await" | "dyn" | "abstract" | "become" | "box"
        | "do" | "final" | "macro" | "override" | "priv" | "typeof" | "unsized" | "virtual"
        | "yield" | "try" | "gen" => format!("r#{name}"),
        _ => name.to_owned(),
    }
}

fn param_bindings(params: &[String]) -> String {
    let mut out = String::new();
    for (i, n) in params.iter().enumerate() {
        write!(out, "let p_{n}=params[{i}];").unwrap();
    }
    out
}
fn rows_literal<T: std::fmt::Debug>(rows: &[Vec<T>]) -> String {
    let rows = rows
        .iter()
        .map(|r| format!("&{r:?}"))
        .collect::<Vec<_>>()
        .join(",");
    format!("&[{rows}]")
}

fn emit_layout(layout: &LoweredLayout) -> String {
    let params = layout
        .params
        .iter()
        .map(|n| format!("p_{n}"))
        .collect::<Vec<_>>();
    let coords = (0..layout.dim)
        .map(|i| format!("k[{i}]"))
        .collect::<Vec<_>>();
    let name = &layout.name;
    let bindings = param_bindings(&layout.params);
    let sizes = layout
        .storage
        .buffers
        .iter()
        .map(|(size, _)| {
            let size = size.rust(&params, &[]);
            format!("usize::try_from({size}).expect(\"allocation size overflow\")")
        })
        .collect::<Vec<_>>()
        .join(",");
    let size = indent_body(&format!("{bindings} vec![{sizes}]"));
    let address = |expr: &crate::IntegerExpr| {
        format!(
            "usize::try_from({}).expect(\"index overflow\")",
            expr.rust(&params, &coords)
        )
    };
    let index = if let Some(plan) = &layout.storage.split {
        let mut arms = String::new();
        for (b, (_, expr)) in layout.storage.buffers.iter().enumerate() {
            write!(arms, "{b}=>{},", address(expr)).unwrap();
        }
        format!(
            "let (b,k)=__poly_rt::coset_decompose(k,{},{}); (b,match b {{{arms}_=>unreachable!()}})",
            rows_literal(&plan.hnf),
            rows_literal(&plan.u_inv)
        )
    } else {
        format!("(0,{})", address(&layout.storage.buffers[0].1))
    };
    let index = indent_body(&format!("{bindings} {index}"));
    let guard = layout.contains.rust(&params, &coords);
    let guard = indent_body(&format!("{bindings} k.len()=={} && {guard}", layout.dim));
    format!(
        "#[allow(dead_code)]\nfn {name}_sizes(params:&[i64])->Vec<usize> {{\n{size}\n}}\n#[allow(dead_code)]\nfn {name}_index(params:&[i64],k:&[i64])->(usize,usize) {{\n{index}\n}}\n#[allow(dead_code)]\nfn {name}_contains(params:&[i64],k:&[i64])->bool {{\n{guard}\n}}\n"
    )
}
fn emit_loop(schedule: &LoweredLoop) -> CodegenResult<String> {
    let statements = if let Some(node) = &schedule.ast {
        ast::statements(node, &schedule.params, "f(&k);")?
    } else {
        String::new()
    };
    let body = indent_body(&format!("{}{statements}", param_bindings(&schedule.params)));
    Ok(format!(
        "#[allow(dead_code)]\nfn {}<F:FnMut(&[i64])+?Sized>(params:&[i64],f:&mut F) {{\n{body}\n}}\n",
        schedule.name
    ))
}

fn emit_fourier(kernel: &LoweredFourier) -> String {
    let eta = matrix_vector(&kernel.metric, "x");
    let mut body = format!(
        "let eta = {eta}; if eta.iter().all(|&x|x==0.0) {{ return Complex::from_real({}); }} let mut total = Complex::ZERO;",
        float(kernel.volume)
    );
    for simplex in &kernel.simplices {
        let phases = simplex
            .vertices
            .iter()
            .map(|v| {
                format!(
                    "{} * __poly_rt::dot(&eta, &{v:?})",
                    if kernel.inverse {
                        "std::f64::consts::TAU"
                    } else {
                        "-std::f64::consts::TAU"
                    }
                )
            })
            .collect::<Vec<_>>();
        write!(
            body,
            "total = total + __poly_rt::opitz_divided_difference(&[{}]) * {}; ",
            phases.join(", "),
            float(simplex.jacobian)
        )
        .unwrap();
    }
    body.push_str("total");
    format!(
        "#[allow(dead_code)]\nfn {}(x: &[f64]) -> Complex {{\n{}\n}}\n",
        kernel.name,
        indent_body(&body)
    )
}

/// Indent the generated blocks while preserving literal strings.
fn indent_body(source: &str) -> String {
    let mut indent = 1usize;
    let mut line = String::new();
    let mut output = String::new();
    let mut quoted = false;
    let mut escaped = false;
    let flush = |line: &mut String, output: &mut String, indent: usize| {
        if !line.trim().is_empty() {
            writeln!(output, "{}{}", "    ".repeat(indent), line.trim()).unwrap();
        }
        line.clear();
    };
    for ch in source.chars() {
        if quoted {
            line.push(ch);
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                quoted = false;
            }
            continue;
        }
        match ch {
            '"' => {
                quoted = true;
                line.push(ch);
            }
            '{' => {
                line.push(ch);
                flush(&mut line, &mut output, indent);
                indent += 1;
            }
            '}' => {
                flush(&mut line, &mut output, indent);
                indent = indent.saturating_sub(1);
                line.push(ch);
            }
            ';' => {
                line.push(ch);
                flush(&mut line, &mut output, indent);
            }
            _ => line.push(ch),
        }
    }
    flush(&mut line, &mut output, indent);
    output
}
fn unsupported(message: impl Into<String>) -> CodegenError {
    CodegenError::Unsupported(message.into())
}
fn rust_ty(ty: &Ty) -> String {
    match ty {
        Ty::Int => "i64".into(),
        Ty::Float => "f64".into(),
        Ty::Complex => "Complex".into(),
        Ty::Bool => "bool".into(),
        Ty::VecR { dim, .. } => format!("[f64; {dim}]"),
        Ty::CosetTable { elem, .. } => format!("CosetTable<{}>", rust_ty(elem)),
        Ty::Index(_) | Ty::Coset(_) => "Vec<i64>".into(),
        Ty::Table { elem, .. } => format!("Table<{}>", rust_ty(elem)),
        Ty::Bandlimited { .. } => "Bandlimited".into(),
        Ty::Tuple(items) if items.is_empty() => "()".into(),
        Ty::Tuple(items) => format!(
            "({},)",
            items.iter().map(rust_ty).collect::<Vec<_>>().join(", ")
        ),
    }
}
fn default_value(ty: &Ty) -> String {
    match ty {
        Ty::VecR { dim, .. } => format!("[0.0f64;{dim}]"),
        Ty::Tuple(items) if items.is_empty() => "()".into(),
        Ty::Tuple(items) => format!(
            "({},)",
            items
                .iter()
                .map(default_value)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        _ => "Default::default()".into(),
    }
}
fn checked_integer_method(op: BinaryOp) -> Option<&'static str> {
    match op {
        BinaryOp::Add => Some("checked_add"),
        BinaryOp::Sub => Some("checked_sub"),
        BinaryOp::Mul => Some("checked_mul"),
        BinaryOp::Div => Some("checked_div_euclid"),
        BinaryOp::Mod => Some("checked_rem_euclid"),
        _ => None,
    }
}
fn param_aff(a: &ParamAff) -> String {
    let mut terms = vec![format!("{}i128", a.constant)];
    terms.extend(
        a.terms
            .iter()
            .map(|(n, c)| format!("{c}i128 * (p_{n} as i128)")),
    );
    format!(
        "i64::try_from({}).expect(\"parameter overflow\")",
        terms.join(" + ")
    )
}
fn float(v: f64) -> String {
    if v.is_nan() {
        "f64::NAN".into()
    } else if v == f64::INFINITY {
        "f64::INFINITY".into()
    } else if v == f64::NEG_INFINITY {
        "f64::NEG_INFINITY".into()
    } else {
        format!("{v:?}f64")
    }
}
fn matrix_vector(matrix: &RatMat, input: &str) -> String {
    let rows = (0..matrix.rows())
        .map(|i| {
            let mut terms = vec!["0.0f64".to_string()];
            terms.extend((0..matrix.cols()).map(|j| {
                format!(
                    "{} * ({input}[{j}] as f64)",
                    float(matrix.get(i, j).to_f64())
                )
            }));
            terms.join(" + ")
        })
        .collect::<Vec<_>>();
    format!("[{}]", rows.join(", "))
}
type Binding = (String, Ty);
type Env = HashMap<String, Binding>;
struct Compiler<'a> {
    ctx: &'a isl::Context,
    program: &'a Program,
    checked: &'a CheckedProgram,
    names: Vec<String>,
    context: isl::Set,
    helpers: Vec<LoweredFourier>,
    loops: Vec<LoweredLoop>,
    layouts: Vec<LoweredLayout>,
    fourier_index: usize,
    analytic_index: usize,
    rec_index: usize,
    next_buffer: usize,
}
impl Compiler<'_> {
    fn dom(&self, expr: &DomExpr) -> CodegenResult<Dom> {
        Ok(resolve_dom_expr(
            self.ctx,
            self.program,
            expr,
            &self.names,
            &self.context,
        )?)
    }
    fn morphism(&self, expr: &AffExpr) -> CodegenResult<Morphism> {
        Ok(resolve_aff_expr(
            self.ctx,
            self.program,
            expr,
            &self.names,
            &self.context,
        )?)
    }
    fn lattice_id(&self, expr: &DomExpr) -> LatticeId {
        poly_ir::analytic::domain_lattice(self.program, expr)
    }
    fn source_id(&self, ty: &Ty) -> CodegenResult<LatticeId> {
        match ty {
            Ty::Index(dom) => Ok(self.lattice_id(dom)),
            Ty::Coset(id) => Ok(self.program.coset(*id).superlattice),
            _ => Err(unsupported("index variable type")),
        }
    }
    fn group(&self, id: CosetId) -> CodegenResult<poly_geom::CosetGroup> {
        let c = self.program.coset(id);
        Ok(self
            .program
            .lattice(c.sublattice)
            .lattice
            .cosets_in(&self.program.lattice(c.superlattice).lattice)?)
    }
    fn hnf(&self, id: CosetId) -> CodegenResult<String> {
        Ok(rows_literal(&layout::integer_rows(self.group(id)?.hnf())?))
    }
    fn params(&self) -> Vec<String> {
        self.names.iter().map(|n| format!("p_{n}")).collect()
    }
    fn poly(&self, expr: &PolyExpr) -> CodegenResult<poly_geom::NncPoly> {
        Ok(resolve_poly_expr(
            self.ctx,
            self.program,
            expr,
            &self.names,
            &self.context,
        )?)
    }
    fn volume(&self, expr: &PolyExpr) -> CodegenResult<String> {
        let poly = self.poly(expr)?;
        if poly.n_params() == 0 {
            return Ok(float(poly.volume_squared()?.to_f64().sqrt()));
        }
        let closure = poly.closure_rational_set()?;
        let pieces = closure.basic_sets().collect::<Vec<_>>();
        let mut terms = Vec::new();
        self.volume_union(&pieces, None, 0, 1, &mut terms)?;
        let factor = poly.space().gram_det().to_f64().sqrt()
            / (1..=poly.dim()).fold(1.0, |a, b| a * b as f64);
        Ok(format!(
            "((0.0f64 {}) * {})",
            terms.join(" "),
            float(factor)
        ))
    }
    fn volume_union(
        &self,
        pieces: &[isl::BasicSet],
        previous: Option<&isl::BasicSet>,
        start: usize,
        sign: i32,
        terms: &mut Vec<String>,
    ) -> CodegenResult<()> {
        for i in start..pieces.len() {
            let intersection = if let Some(prior) = previous {
                prior.clone().intersect(&pieces[i])?
            } else {
                pieces[i].clone()
            };
            if intersection.is_empty()? {
                continue;
            }
            let vertices = intersection.compute_vertices()?;
            let mut out = String::new();
            for cell in vertices.cells() {
                let predicate = math::guard(
                    &isl::Set::from_basic_set(cell.domain().clone()),
                    &self.params(),
                    &[],
                )?;
                let mut simplices = Vec::new();
                cell.foreach_simplex(|simplex| {
                    simplices.push(simplex);
                    Ok(())
                })?;
                let mut determinants = vec!["0.0f64".to_string()];
                for simplex in simplices {
                    let mut points = Vec::new();
                    for j in 0..simplex.vertex_ids().len() {
                        let vertex = simplex.vertex(j).expr()?;
                        points.push(
                            vertex
                                .iter()
                                .map(|a| math::affine_float(a, &self.params(), &[]))
                                .collect::<CodegenResult<Vec<_>>>()?,
                        );
                    }
                    let dim = intersection.set_space().n_set();
                    if points.len() != dim + 1 {
                        continue;
                    }
                    let columns = points[1..]
                        .iter()
                        .map(|p| {
                            format!(
                                "vec![{}]",
                                p.iter()
                                    .zip(&points[0])
                                    .map(|(x, o)| format!("({x}-{o})"))
                                    .collect::<Vec<_>>()
                                    .join(", ")
                            )
                        })
                        .collect::<Vec<_>>();
                    determinants.push(format!(
                        "__poly_rt::determinant(vec![{}]).abs()",
                        columns.join(", ")
                    ));
                }
                write!(
                    out,
                    "if {predicate} {{ {} }} else ",
                    determinants.join(" + ")
                )
                .unwrap();
            }
            out.push_str("{ 0.0f64 }");
            terms.push(format!("{} ({out})", if sign > 0 { "+" } else { "-" }));
            self.volume_union(pieces, Some(&intersection), i + 1, -sign, terms)?;
        }
        Ok(())
    }
    fn register_kernel(&mut self, kernel: &PolyFourier, inverse: bool) -> String {
        let mut name = format!("__poly_kernel_{}", self.helpers.len());
        while self.program.function(&name).is_some() {
            name.push('_');
        }
        self.helpers.push(LoweredFourier {
            name: name.clone(),
            inverse,
            metric: kernel.space().gram().clone(),
            volume: kernel.volume(),
            simplices: kernel.simplices().to_vec(),
        });
        name
    }
    fn schedule_ast(
        &self,
        dom: &Dom,
        schedule: Option<&isl::Schedule>,
        hint: Option<&ScheduleHint>,
    ) -> CodegenResult<Option<isl::AstNode>> {
        if dom.is_empty()? {
            return Ok(None);
        }
        let domain = isl::UnionSet::from_set(dom.raw_coords().clone());
        let mut schedule =
            if let Some(s) = schedule.filter(|_| !matches!(hint, Some(ScheduleHint::Affine(_)))) {
                s.clone()
            } else {
                let coordinates = layout::fresh_names("x", dom.dim(), &self.names);
                let coords = coordinates.join(", ");
                let output = if let Some(ScheduleHint::Affine(matrix)) = hint {
                    let (rows, _) = matrix.clear_denominators();
                    rows.iter()
                        .map(|row| {
                            row.iter()
                                .zip(&coordinates)
                                .map(|(c, x)| format!("{c} * {x}"))
                                .collect::<Vec<_>>()
                                .join(" + ")
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                } else {
                    coords.clone()
                };
                let map = self
                    .ctx
                    .read_map(&format!(
                        "{}{{ [{coords}] -> [{output}] }}",
                        layout::prefix(&self.names)
                    ))?
                    .intersect_domain(dom.raw_coords())?;
                let partial = isl::MultiUnionPwAff::from_union_map(isl::UnionMap::from_map(map))?
                    .ok_or_else(|| unsupported("schedule map"))?;
                isl::Schedule::from_spec(
                    &domain,
                    isl::ScheduleSpec::band(&partial, isl::ScheduleSpec::leaf()),
                )?
            };
        if let Some(ScheduleHint::Tile(sizes)) = hint {
            if sizes
                .iter()
                .any(|&size| size == 0 || i64::try_from(size).is_err())
            {
                return Err(unsupported("invalid tile size"));
            }
            let band = schedule.at([0]);
            if band.kind() == isl::ScheduleNodeKind::Band
                && band.band_n_member() == sizes.len()
                && band.band_is_permutable()
            {
                let values = isl::MultiVal::from_iter(
                    band.band_partial_schedule().set_space(),
                    sizes.iter().map(|n| self.ctx.val(*n as i64)),
                );
                schedule = band.band_tile(&values)?.schedule().clone();
            }
        }
        let node = isl::AstBuild::new(self.ctx).node_from_schedule(&schedule)?;
        Ok(Some(node))
    }
    fn table_init(&mut self, dom: &Dom, hint: &LayoutHint, elem: &Ty) -> CodegenResult<String> {
        let sub = if let LayoutHint::Coset { sublattice } = hint {
            Some(&self.program.lattice(*sublattice).lattice)
        } else {
            None
        };
        let storage = layout::plan_layout_with_sublattice(dom, hint, sub)?;
        let contains = math::predicate(dom.raw_coords(), dom.n_params(), dom.dim())?;
        let visitor = self.add_loop(dom, None, None)?;
        let mut name = format!("__poly_layout_{}", self.layouts.len());
        while ["size", "index", "contains"]
            .iter()
            .any(|suffix| self.program.function(&format!("{name}_{suffix}")).is_some())
        {
            name.push('_');
        }
        self.layouts.push(LoweredLayout {
            name: name.clone(),
            params: self.names.clone(),
            dim: dom.dim(),
            storage,
            contains,
            visitor: visitor.clone(),
        });
        Ok(format!(
            "{{ let params=vec![{}]; Table::<{}> {{buffers:{name}_sizes(&params).into_iter().map(|n|vec![{};n]).collect(),params,index:{name}_index,contains:{name}_contains,visit:|params,f|{visitor}(params,f)}} }}",
            self.params().join(", "),
            rust_ty(elem),
            default_value(elem)
        ))
    }
    fn add_loop(
        &mut self,
        dom: &Dom,
        schedule: Option<&isl::Schedule>,
        hint: Option<&ScheduleHint>,
    ) -> CodegenResult<String> {
        let ast = self.schedule_ast(dom, schedule, hint)?;
        let mut name = format!("__poly_loop_{}", self.loops.len());
        while self.program.function(&name).is_some() {
            name.push('_');
        }
        self.loops.push(LoweredLoop {
            name: name.clone(),
            params: self.names.clone(),
            ast,
        });
        Ok(name)
    }
    fn loops(
        &mut self,
        dom: &Dom,
        schedule: Option<&isl::Schedule>,
        hint: Option<&ScheduleHint>,
        body: &str,
    ) -> CodegenResult<String> {
        let name = self.add_loop(dom, schedule, hint)?;
        Ok(format!(
            "{name}(&[{}], &mut |k| {{ {body} }});",
            self.params().join(", ")
        ))
    }
    fn index_key(
        &self,
        target: &poly_geom::Lattice,
        index: &IndexExpr,
        env: &Env,
    ) -> CodegenResult<String> {
        let inv = target.basis_inv();
        let offset = inv.mul_vec(&index.offset)?;
        let mut rows = (0..target.dim())
            .map(|i| vec![format!("{}i128", offset[i].num())])
            .collect::<Vec<_>>();
        // Clear denominators for each output coordinate before the integer division.
        let mut coeffs = Vec::new();
        for (name, mat) in &index.var_terms {
            let (value, ty) = env.get(name).ok_or_else(|| unsupported("index variable"))?;
            let src = &self.program.lattice(self.source_id(ty)?).lattice;
            let m = inv.mul_mat(mat)?.mul_mat(src.basis())?;
            for i in 0..target.dim() {
                for j in 0..src.dim() {
                    coeffs.push((i, m.get(i, j).clone(), format!("{value}[{j}]")));
                }
            }
        }
        for (name, vec) in &index.param_terms {
            let v = inv.mul_vec(vec)?;
            for i in 0..target.dim() {
                coeffs.push((i, v[i].clone(), format!("p_{name}")));
            }
        }
        for (i, row) in rows.iter_mut().enumerate() {
            let mut denominator = offset[i].den().clone();
            for (_, c, _) in coeffs.iter().filter(|(j, _, _)| *j == i) {
                denominator *= c.den();
            }
            row[0] = format!("{}i128", offset[i].num() * (&denominator / offset[i].den()));
            for (_, c, v) in coeffs.iter().filter(|(j, _, _)| *j == i) {
                row.push(format!(
                    "{}i128 * ({v} as i128)",
                    c.num() * (&denominator / c.den())
                ));
            }
            *row = vec![format!(
                "(({}) / {denominator}i128) as i64",
                row.join(" + ")
            )];
        }
        Ok(format!(
            "[{}]",
            rows.into_iter().flatten().collect::<Vec<_>>().join(", ")
        ))
    }
    fn eval_morphism_coords(
        &self,
        aff: &AffExpr,
        arg: &IndexExpr,
        env: &Env,
    ) -> CodegenResult<String> {
        let m = self.morphism(aff)?;
        let inputs = m.source().dim();
        let outputs = m.target().dim();
        // A dead branch has no pieces from which to extract coordinates.
        if m.source().is_empty()? || outputs == 0 {
            return Ok(format!("[0i64; {outputs}]"));
        }
        let src_key = self.index_key(m.source().lattice(), arg, env)?;
        let pma = m.as_pw_multi_aff()?;
        let params = self.params();
        let coords = (0..inputs)
            .map(|i| format!("__aff_in[{i}]"))
            .collect::<Vec<_>>();
        let mut values = Vec::with_capacity(outputs);
        for j in 0..outputs {
            let expr = math::integer_pw_aff(&pma.pw_aff_at(j)?, params.len(), inputs)?;
            let value = expr.simplify().rust(&params, &coords);
            values.push(format!(
                r#"i64::try_from({value}).expect("morphism coordinate overflow")"#
            ));
        }
        let result = format!("[{}]", values.join(", "));
        if inputs == 0 {
            // An unused empty array would have no element type to infer.
            return Ok(result);
        }
        Ok(format!("{{ let __aff_in = {src_key}; {result} }}"))
    }
    #[allow(clippy::too_many_arguments)]
    fn table(
        &mut self,
        var: &str,
        domain: &DomExpr,
        hint: &LayoutHint,
        body: Option<&Expr>,
        arms: &[(DomExpr, Expr)],
        rec: Option<(&str, &Ty, Option<&ScheduleHint>)>,
        env: &Env,
    ) -> CodegenResult<Binding> {
        let dom = self.dom(domain)?;
        let mut inner = env.clone();
        inner.insert(var.into(), (format!("v_{var}"), Ty::Index(domain.clone())));
        let buffer = format!("buffer_{}", self.next_buffer);
        self.next_buffer += 1;
        if let Some((name, elem, _)) = rec {
            inner.insert(
                name.into(),
                (
                    buffer.clone(),
                    Ty::Table {
                        dom: domain.clone(),
                        elem: Box::new(elem.clone()),
                        layout: hint.clone(),
                    },
                ),
            );
        }
        let (value, elem) = if let Some(expr) = body {
            self.expr(expr, &inner)?
        } else {
            let mut result = String::new();
            let mut elem = None;
            let coords = (0..dom.dim())
                .map(|i| format!("k[{i}]"))
                .collect::<Vec<_>>();
            for (arm, expr) in arms {
                let (value, ty) = self.expr(expr, &inner)?;
                elem = Some(ty);
                write!(
                    result,
                    "if {} {{ {value} }} else ",
                    math::guard(self.dom(arm)?.raw_coords(), &self.params(), &coords)?
                )
                .unwrap();
            }
            result.push_str("{ panic!(\"nonexhaustive table\") }");
            (result, elem.ok_or_else(|| unsupported("empty arms"))?)
        };
        let (schedule, schedule_hint) = if let Some((name, _, hint)) = rec {
            let (checked_name, s) = self
                .checked
                .rec_schedules
                .get(self.rec_index)
                .ok_or_else(|| unsupported("missing recurrence schedule"))?;
            if checked_name != name {
                return Err(CodegenError::Internal(
                    "recurrence schedule order mismatch".into(),
                ));
            }
            self.rec_index += 1;
            (Some(s.clone()), hint)
        } else {
            (None, None)
        };
        let init = self.table_init(&dom, hint, &elem)?;
        let statements = self.loops(
            &dom,
            schedule.as_ref(),
            schedule_hint,
            &format!("let v_{var} = k; let value = {value}; {buffer}.set(k,value);"),
        )?;
        Ok((
            format!("{{ let mut {buffer} = {init}; {statements} {buffer} }}"),
            Ty::Table {
                dom: domain.clone(),
                elem: Box::new(elem),
                layout: hint.clone(),
            },
        ))
    }
    // Index table variables in place so nested transforms clone only the selected element.
    fn table_operand(&mut self, table: &Expr, env: &Env) -> CodegenResult<Binding> {
        if let ExprKind::Var(name) = &table.kind {
            env.get(name)
                .cloned()
                .ok_or_else(|| unsupported("table variable"))
        } else {
            self.expr(table, env)
        }
    }

    fn norm(&self, value: String, ty: Ty, squared: bool) -> CodegenResult<Binding> {
        let (v, ty) = if matches!(ty, Ty::Index(_)) {
            self.physical_vector(&value, &ty)?
        } else {
            (value, ty)
        };
        let code = match ty {
            Ty::Bandlimited { .. } if squared => format!("({v}).norm_sqr_l2()"),
            Ty::Bandlimited { .. } => format!("({v}).norm_l2()"),
            Ty::VecR { space, .. } => {
                let product = matrix_vector(self.program.space(space).space.gram(), "v");
                let root = if squared { "" } else { ".sqrt()" };
                format!("{{ let v = {v}; __poly_rt::dot(&v, &{product}).max(0.0){root} }}")
            }
            Ty::Complex if squared => format!("({v}).norm_sqr()"),
            Ty::Complex => format!("({v}).norm()"),
            _ => return Err(unsupported("norm operand")),
        };
        Ok((code, Ty::Float))
    }
    fn physical_vector(&self, value: &str, ty: &Ty) -> CodegenResult<Binding> {
        let lattice = self.program.lattice(self.source_id(ty)?);
        let vector = matrix_vector(lattice.lattice.basis(), "__coords");
        Ok((
            format!("{{let __coords=&({value}); {vector}}}"),
            Ty::VecR {
                space: lattice.space,
                dim: lattice.lattice.dim(),
            },
        ))
    }

    fn assertion(&mut self, kind: &poly_ir::AssertKind, env: &Env) -> CodegenResult<String> {
        use poly_ir::AssertKind;
        Ok(match kind {
            AssertKind::Bool(cond) => {
                let (code, _) = self.expr(cond, env)?;
                format!(r#"{{ assert!({code}, "assertion failed"); }}"#)
            }
            AssertKind::Eq(lhs, rhs) => {
                let (a, _) = self.expr(lhs, env)?;
                let (b, _) = self.expr(rhs, env)?;
                format!("{{ assert_eq!({a}, {b}); }}")
            }
            AssertKind::Near { lhs, rhs, tol } => {
                let (a, ty) = self.expr(lhs, env)?;
                let (b, _) = self.expr(rhs, env)?;
                let (t, _) = self.expr(tol, env)?;
                let diff = match ty {
                    Ty::Float => "(__a - __b).abs()".into(),
                    Ty::Complex => "(__a - __b).norm()".into(),
                    Ty::VecR { space, dim } => {
                        let gram = self.program.space(space).space.gram();
                        let product = matrix_vector(gram, "__delta");
                        format!("{{ let __delta = std::array::from_fn::<f64, {dim}, _>(|i| __a[i] - __b[i]);
                            let sq = __poly_rt::dot(&__delta, &{product});
                            if sq.is_finite() {{ sq.max(0.0).sqrt() }} else {{ sq }} }}")
                    }
                    _ => return Err(unsupported("assert_near! operand")),
                };
                format!(
                    r#"{{
                    let __a = {a};
                    let __b = {b};
                    let __t = {t};
                    assert!(__t.is_finite() && __t >= 0.0, "invalid tolerance {{__t}}");
                    let __d = {diff};
                    assert!(__d.is_finite() && __d <= __t, "assert_near! failed: left = {{__a:?}}, right = {{__b:?}}, diff = {{__d:e}} > tol = {{__t:e}}");
                }}"#
                )
            }
        })
    }

    fn expr(&mut self, expr: &Expr, env: &Env) -> CodegenResult<Binding> {
        use ExprKind as E;
        match &expr.kind {
            E::IntLit(_)
            | E::FloatLit(_)
            | E::ComplexLit(_)
            | E::BoolLit(_)
            | E::ParamRef(_)
            | E::Var(_)
            | E::VecLit { .. }
            | E::LatticeCoord { .. }
            | E::IndexToVecR(_)
            | E::CosetToVecR(_)
            | E::Tuple(_)
            | E::TupleField(..)
            | E::VecCoord { .. } => self.value_expr(expr, env),
            E::CosetLit { .. }
            | E::CosetOrder(_)
            | E::CosetZero(_)
            | E::CosetProject { .. }
            | E::CosetIndex { .. }
            | E::CosetStaticSum { .. }
            | E::CosetFor { .. }
            | E::CosetRuntimeSum { .. } => self.coset_expr(expr, env),
            E::CosetCharacter {
                primal,
                dual,
                inverse,
            } => self.character(primal, dual, *inverse, env),
            E::Unary(op, e) => self.unary(*op, e, env),
            E::Binary(op, a, b) => self.binary(*op, a, b, env),
            E::Let { .. }
            | E::LetParam { .. }
            | E::WithIndexParams { .. }
            | E::If { .. }
            | E::Call { .. }
            | E::Assert(_) => self.binding_expr(expr, env),
            E::TableFor { .. } | E::TableMatch { .. } | E::RecTable { .. } => {
                self.table_expr(expr, env)
            }
            E::AffApply { aff, arg } => {
                let coords = self.eval_morphism_coords(aff, arg, env)?;
                let (_, target) = self.program.aff_endpoints(aff);
                Ok((format!("({coords}).to_vec()"), Ty::Index(target)))
            }
            E::Pullback { .. } | E::PushAdd { .. } => Err(unsupported(
                "unelaborated Pullback or PushAdd; run check_program first",
            )),
            E::Index { table, index } | E::AffIndex { table, index, .. } => {
                let (value, Ty::Table { dom, elem, .. }) = self.table_operand(table, env)? else {
                    return Err(unsupported("table index"));
                };
                let key = if let E::AffIndex { aff, .. } = &expr.kind {
                    self.eval_morphism_coords(aff, index, env)?
                } else {
                    let lattice = &self.program.lattice(self.lattice_id(&dom)).lattice;
                    self.index_key(lattice, index, env)?
                };
                Ok((format!("({value}).get(&{key}).clone()"), *elem))
            }
            E::Sum { .. }
            | E::ClosedSum { .. }
            | E::Card(_)
            | E::Vol(_)
            | E::LatticeInvariant { .. }
            | E::LatticeDet(_)
            | E::PolyDim(_)
            | E::HausdorffVol(_)
            | E::FacetSum { .. }
            | E::FourierEval { .. }
            | E::HausdorffFourierEval { .. } => self.geometry_expr(expr, env),
            E::BandlimitedMake { .. }
            | E::BandlimitedEval { .. }
            | E::BandlimitedSamples(_)
            | E::BandlimitedScale { .. } => self.field_expr(expr, env),
            E::BandlimitedAdd { .. } | E::BandlimitedInner { .. } => {
                self.field_pair_expr(expr, env)
            }
            E::BandlimitedResample { .. } | E::BandlimitedModulate { .. } => {
                self.field_transform_expr(expr, env)
            }
            E::BandlimitedMulResample {
                lhs,
                rhs,
                out_lattice,
            } => self.field_product(lhs, rhs, *out_lattice, env),
        }
    }

    fn value_expr(&mut self, expr: &Expr, env: &Env) -> CodegenResult<Binding> {
        use ExprKind::{
            BoolLit, ComplexLit, CosetToVecR, FloatLit, IndexToVecR, IntLit, LatticeCoord,
            ParamRef, Tuple, TupleField, Var, VecCoord, VecLit,
        };
        Ok(match &expr.kind {
            IntLit(n) => (format!("{n}i64"), Ty::Int),
            FloatLit(n) => (float(*n), Ty::Float),
            ComplexLit(c) => (
                format!("Complex::new({}, {})", float(c.re), float(c.im)),
                Ty::Complex,
            ),
            BoolLit(v) => (v.to_string(), Ty::Bool),
            ParamRef(n) => (format!("p_{n}"), Ty::Int),
            Var(n) => {
                let (v, t) = env
                    .get(n)
                    .ok_or_else(|| unsupported(format!("unknown variable {n}")))?;
                // Loop indices borrow the visitor's slice. Only first-class index
                // values need owned coordinates, not lookups or promotions.
                let value = if matches!(t, Ty::Index(_)) {
                    format!("{v}.to_vec()")
                } else {
                    format!("{v}.clone()")
                };
                (value, t.clone())
            }
            VecLit { space, elements } => (
                format!(
                    "[{}]",
                    elements
                        .iter()
                        .map(|e| self.expr(e, env).map(|b| b.0))
                        .collect::<CodegenResult<Vec<_>>>()?
                        .join(", ")
                ),
                Ty::VecR {
                    space: *space,
                    dim: elements.len(),
                },
            ),
            LatticeCoord { var, axis } => (
                format!(
                    "{}[{axis}]",
                    env.get(var).ok_or_else(|| unsupported("unknown index"))?.0
                ),
                Ty::Int,
            ),
            IndexToVecR(var) => {
                let (v, ty) = env.get(var).ok_or_else(|| unsupported("unknown index"))?;
                self.physical_vector(v, ty)?
            }
            CosetToVecR(e) => {
                let (v, ty) = self.expr(e, env)?;
                self.physical_vector(&v, &ty)?
            }
            Tuple(items) => {
                let values = items
                    .iter()
                    .map(|e| self.expr(e, env))
                    .collect::<CodegenResult<Vec<_>>>()?;
                let (values, types): (Vec<_>, Vec<_>) = values.into_iter().unzip();
                (
                    if values.is_empty() {
                        "()".into()
                    } else {
                        format!("({},)", values.join(", "))
                    },
                    Ty::Tuple(types),
                )
            }
            TupleField(e, i) => {
                let (v, Ty::Tuple(types)) = self.expr(e, env)? else {
                    return Err(unsupported("tuple field"));
                };
                (format!("({v}).{i}"), types[*i].clone())
            }
            VecCoord { vec, axis } => {
                let (v, ty) = self.expr(vec, env)?;
                let v = if matches!(ty, Ty::Index(_) | Ty::Coset(_)) {
                    self.physical_vector(&v, &ty)?.0
                } else {
                    v
                };
                (format!("({v})[{axis}]"), Ty::Float)
            }
            _ => unreachable!("expected a value expression"),
        })
    }

    fn coset_expr(&mut self, expr: &Expr, env: &Env) -> CodegenResult<Binding> {
        use ExprKind::{
            CosetFor, CosetIndex, CosetLit, CosetOrder, CosetProject, CosetRuntimeSum,
            CosetStaticSum, CosetZero,
        };
        Ok(match &expr.kind {
            CosetLit { coset, coords } => (format!("vec!{coords:?}"), Ty::Coset(*coset)),
            CosetOrder(id) => {
                let order = i64::try_from(self.group(*id)?.order())
                    .map_err(|_| unsupported("coset order exceeds i64"))?;
                (format!("{order}i64"), Ty::Int)
            }
            CosetZero(id) => {
                let dim = self.group(*id)?.hnf().rows();
                (format!("vec![0i64;{dim}]"), Ty::Coset(*id))
            }
            CosetProject { coset, index } => {
                let key = self.index_key(self.group(*coset)?.superlattice(), index, env)?;
                (
                    format!("__poly_rt::coset_reduce(&{key},{})", self.hnf(*coset)?),
                    Ty::Coset(*coset),
                )
            }
            CosetIndex { table, index } => {
                let (table, Ty::CosetTable { coset, elem }) = self.table_operand(table, env)?
                else {
                    return Err(unsupported("coset table"));
                };
                let (key, _) = self.expr(index, env)?;
                let bases = self.group(coset)?.radices()?;
                (
                    format!("({table}).data[__poly_rt::coset_rank(&({key}),&{bases:?})].clone()"),
                    *elem,
                )
            }
            CosetStaticSum { .. } => return Err(unsupported("unelaborated static coset sum")),
            CosetFor { var, coset, body } | CosetRuntimeSum { var, coset, body } => {
                let group = self.group(*coset)?;
                let count = group
                    .len_usize()
                    .ok_or_else(|| unsupported("coset order exceeds usize"))?;
                let bases = group.radices()?;
                let mut inner = env.clone();
                inner.insert(var.clone(), (format!("v_{var}"), Ty::Coset(*coset)));
                let (value, ty) = self.expr(body, &inner)?;
                let start = format!(
                    "for __r in 0..{count}usize {{let v_{var}=__poly_rt::coset_unrank(__r,&{bases:?});"
                );
                if matches!(expr.kind, CosetFor { .. }) {
                    (
                        format!(
                            "{{let mut __data=Vec::with_capacity({count}); {start} __data.push({value}); }} CosetTable{{data:__data}} }}"
                        ),
                        Ty::CosetTable {
                            coset: *coset,
                            elem: Box::new(ty),
                        },
                    )
                } else {
                    let update = match ty {
                        Ty::VecR { .. } => {
                            format!("for (x,y) in __sum.iter_mut().zip({value}) {{*x+=y;}}")
                        }
                        Ty::Int => format!(
                            "__sum=__sum.checked_add({value}).expect(\"integer overflow\");"
                        ),
                        _ => format!("__sum=__sum+({value});"),
                    };
                    (
                        format!(
                            "{{let mut __sum:{}={}; {start} {update} }} __sum }}",
                            rust_ty(&ty),
                            default_value(&ty)
                        ),
                        ty,
                    )
                }
            }
            _ => unreachable!("expected a coset expression"),
        })
    }

    fn character(
        &mut self,
        primal: &Expr,
        dual: &Expr,
        inverse: bool,
        env: &Env,
    ) -> CodegenResult<Binding> {
        let (a, ta) = self.expr(primal, env)?;
        let (b, tb) = self.expr(dual, env)?;
        let fine = self.program.lattice(self.source_id(&ta)?);
        let dual = self.program.lattice(self.source_id(&tb)?);
        let matrix = fine
            .lattice
            .basis()
            .transpose()
            .mul_mat(self.program.space(fine.space).space.gram())?
            .mul_mat(dual.lattice.basis())?;
        let (rows, den) = matrix.clear_denominators();
        let den =
            i128::try_from(den).map_err(|_| unsupported("character denominator exceeds i128"))?;
        let rows = rows
            .into_iter()
            .map(|row| {
                row.into_iter()
                    .map(i128::try_from)
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| unsupported("character numerator exceeds i128"))?;
        Ok((
            format!(
                "__poly_rt::coset_character({},{den}i128,&({a}),&({b}),{inverse})",
                rows_literal(&rows)
            ),
            Ty::Complex,
        ))
    }

    fn unary(&mut self, op: UnaryOp, e: &Expr, env: &Env) -> CodegenResult<Binding> {
        let (v, t) = self.expr(e, env)?;
        if let (UnaryOp::Neg, Ty::Coset(id)) = (op, &t) {
            return Ok((
                format!(
                    "__poly_rt::coset_reduce(&({v}).into_iter().map(|x:i64|-x).collect::<Vec<_>>(),{})",
                    self.hnf(*id)?
                ),
                t,
            ));
        }
        Ok(match op {
            UnaryOp::Neg if matches!(t, Ty::VecR { .. }) => (format!("({v}).map(|x| -x)"), t),
            UnaryOp::Neg if t == Ty::Int => (
                format!(r#"({v}).checked_neg().expect("integer overflow")"#),
                t,
            ),
            UnaryOp::Neg => (format!("(-({v}))"), t),
            UnaryOp::Not => (format!("(!({v}))"), Ty::Bool),
            UnaryOp::Conj => (format!("({v}).conj()"), Ty::Complex),
            UnaryOp::Re => (format!("({v}).re"), Ty::Float),
            UnaryOp::Im => (format!("({v}).im"), Ty::Float),
            UnaryOp::Norm => self.norm(v, t, false)?,
            UnaryOp::NormSq => self.norm(v, t, true)?,
            UnaryOp::Exp => (format!("({v}).exp()"), t),
            UnaryOp::ExpI => (format!("Complex::exp_i({v})"), Ty::Complex),
            UnaryOp::Sin => (format!("({v}).sin()"), Ty::Float),
            UnaryOp::Cos => (format!("({v}).cos()"), Ty::Float),
            UnaryOp::Sqrt => (format!("({v}).sqrt()"), Ty::Float),
            UnaryOp::IntToFloat => (format!("({v} as f64)"), Ty::Float),
            UnaryOp::FloatToComplex => (format!("Complex::from_real({v})"), Ty::Complex),
        })
    }

    fn binary(&mut self, op: BinaryOp, a: &Expr, b: &Expr, env: &Env) -> CodegenResult<Binding> {
        let (a, ta) = self.expr(a, env)?;
        let (b, tb) = self.expr(b, env)?;

        if ta == Ty::Int
            && tb == Ty::Int
            && let Some(method) = checked_integer_method(op)
        {
            let msg = if matches!(op, BinaryOp::Div | BinaryOp::Mod) {
                "division by zero or integer overflow"
            } else {
                "integer overflow"
            };
            return Ok((format!(r#"({a}).{method}({b}).expect("{msg}")"#), Ty::Int));
        }
        let symbol = match op {
            BinaryOp::Add => "+",
            BinaryOp::Sub => "-",
            BinaryOp::Mul => "*",
            BinaryOp::Div => "/",
            BinaryOp::Mod => "%",
            BinaryOp::Eq => "==",
            BinaryOp::Ne => "!=",
            BinaryOp::Lt => "<",
            BinaryOp::Le => "<=",
            BinaryOp::Gt => ">",
            BinaryOp::Ge => ">=",
            BinaryOp::And => "&&",
            BinaryOp::Or => "||",
            BinaryOp::Dot => {
                return if let Ty::VecR { space, .. } = ta {
                    Ok((
                        format!(
                            "{{ let rhs = {b}; __poly_rt::dot(&{a}, &{}) }}",
                            matrix_vector(self.program.space(space).space.gram(), "rhs")
                        ),
                        Ty::Float,
                    ))
                } else {
                    Err(unsupported("dot operands"))
                };
            }
            BinaryOp::VecAdd | BinaryOp::VecSub | BinaryOp::VecScale => {
                let (ty, operator) = match op {
                    BinaryOp::VecAdd => (ta, "+"),
                    BinaryOp::VecSub => (ta, "-"),
                    _ => (tb, "*"),
                };
                let left = if op == BinaryOp::VecScale {
                    "lhs"
                } else {
                    "lhs[i]"
                };
                let Ty::VecR { dim, .. } = ty else {
                    return Err(unsupported("vector operation"));
                };
                return Ok((
                    format!(
                        "{{ let lhs = {a}; let rhs = {b}; std::array::from_fn::<f64,{dim},_>(|i| {left} {operator} rhs[i]) }}"
                    ),
                    ty,
                ));
            }
        };
        if let (BinaryOp::Add | BinaryOp::Sub, Ty::Coset(id)) = (op, &ta) {
            return Ok((
                format!(
                    "__poly_rt::coset_reduce(&({a}).into_iter().zip({b}).map(|(x,y)|x {symbol} y).collect::<Vec<i64>>(),{})",
                    self.hnf(*id)?
                ),
                ta,
            ));
        }
        let ty = if matches!(
            op,
            BinaryOp::Eq
                | BinaryOp::Ne
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge
                | BinaryOp::And
                | BinaryOp::Or
        ) {
            Ty::Bool
        } else {
            ta
        };
        Ok((format!("(({a}) {symbol} ({b}))"), ty))
    }

    fn binding_expr(&mut self, expr: &Expr, env: &Env) -> CodegenResult<Binding> {
        use ExprKind::{Assert, Call, If, Let, LetParam, WithIndexParams};
        Ok(match &expr.kind {
            Let {
                name, value, body, ..
            } => {
                let (value, ty) = self.expr(value, env)?;
                let mut inner = env.clone();
                inner.insert(name.clone(), (format!("v_{name}"), ty));
                let (body, ty) = self.expr(body, &inner)?;
                (format!("{{ let v_{name} = {value}; {body} }}"), ty)
            }
            LetParam { name, value, body } => {
                let (value, _) = self.expr(value, env)?;
                let context = poly_typeck::extend_param_context(&self.context, name)?;
                self.names.push(name.clone());
                let mut inner = env.clone();
                inner.remove(name);
                let result = self.in_context(context, body, &inner);
                self.names.pop();
                let (body, ty) = result?;
                (format!("{{ let p_{name}: i64 = {value}; {body} }}"), ty)
            }
            WithIndexParams {
                index,
                dom,
                param_names,
                body,
            } => {
                let Some((v_idx, Ty::Index(_))) = env.get(index) else {
                    return Err(unsupported(format!("expected index variable `{index}`")));
                };
                let resolved_dom = self.dom(dom)?;
                let context = poly_typeck::extend_index_param_context(
                    &self.context,
                    &self.names,
                    &resolved_dom,
                    param_names,
                )?;
                let saved_len = self.names.len();
                self.names.extend_from_slice(param_names);
                let result = self.in_context(context, body, env);
                self.names.truncate(saved_len);
                let (body, ty) = result?;
                let mut code = String::from("{ ");
                for (axis, name) in param_names.iter().enumerate() {
                    write!(code, "let p_{name}: i64 = {v_idx}[{axis}]; ").unwrap();
                }
                write!(code, "{body} }}").unwrap();
                (code, ty)
            }
            If {
                cond,
                then_br,
                else_br,
            } => {
                let (c, _) = self.expr(cond, env)?;
                let (yes, no) = poly_typeck::refine_param_condition(
                    self.ctx,
                    &self.names,
                    &self.context,
                    cond,
                )?;
                let (a, t) = self.in_context(yes, then_br, env)?;
                let (b, _) = self.in_context(no, else_br, env)?;
                (format!("if {c} {{ {a} }} else {{ {b} }}"), t)
            }
            Assert(kind) => (self.assertion(kind, env)?, Ty::Tuple(Vec::new())),
            Call {
                func,
                param_args,
                args,
            } => {
                let mut values = param_args.iter().map(param_aff).collect::<Vec<_>>();
                for a in args {
                    values.push(self.expr(a, env)?.0);
                }
                (
                    format!("{}({})", rust_ident(func), values.join(", ")),
                    self.program
                        .function(func)
                        .ok_or_else(|| unsupported("function"))?
                        .ret_ty
                        .clone(),
                )
            }
            _ => unreachable!("expected a binding expression"),
        })
    }

    fn table_expr(&mut self, expr: &Expr, env: &Env) -> CodegenResult<Binding> {
        use ExprKind::{RecTable, TableFor, TableMatch};
        match &expr.kind {
            TableFor {
                var,
                dom,
                body,
                layout,
            } => self.table(var, dom, layout, Some(body), &[], None, env),
            TableMatch {
                var,
                dom,
                arms,
                layout,
            } => self.table(var, dom, layout, None, arms, None, env),
            RecTable {
                name,
                elem_ty,
                var,
                dom,
                arms,
                layout,
                schedule_hint,
            } => self.table(
                var,
                dom,
                layout,
                None,
                arms,
                Some((name, elem_ty, schedule_hint.as_ref())),
                env,
            ),
            _ => unreachable!("expected a table expression"),
        }
    }

    fn geometry_expr(&mut self, expr: &Expr, env: &Env) -> CodegenResult<Binding> {
        use ExprKind::{
            Card, ClosedSum, FacetSum, FourierEval, HausdorffFourierEval, HausdorffVol, LatticeDet,
            LatticeInvariant, PolyDim, Sum, Vol,
        };
        Ok(match &expr.kind {
            Sum { var, dom, body } => {
                let domain = self.dom(dom)?;
                let mut inner = env.clone();
                inner.insert(var.clone(), (format!("v_{var}"), Ty::Index(dom.clone())));
                let (value, ty) = self.expr(body, &inner)?;
                let loops = self.loops(
                    &domain,
                    None,
                    None,
                    &format!("let v_{var}=k; total = total + {value};"),
                )?;
                (
                    format!(
                        "{{ let mut total: {} = Default::default(); {loops} total }}",
                        rust_ty(&ty)
                    ),
                    ty,
                )
            }
            ClosedSum { var, dom, .. } => self.closed(var, dom, env)?,
            Card(dom) => (
                format!(
                    "i64::try_from({}).expect(\"cardinality overflow\")",
                    math::polynomial(
                        &poly_geom::ehrhart_card(&self.dom(dom)?)?,
                        &self.params(),
                        &[],
                        false
                    )?
                ),
                Ty::Int,
            ),
            Vol(poly) => (self.volume(poly)?, Ty::Float),
            LatticeInvariant { op, lattice } => {
                use poly_ir::LatticeInvariantOp as Op;
                let lat = &self.program.lattice(*lattice).lattice;
                match op {
                    Op::MinNormSq => (float(lat.shortest_norm_sq()?.to_f64()), Ty::Float),
                    Op::Lambda1 => (float(lat.lambda1()?), Ty::Float),
                    Op::PackingRadius => (float(lat.packing_radius()?), Ty::Float),
                    Op::KissingNumber => (format!("{}i64", lat.kissing_number()?), Ty::Int),
                    Op::PackingDensity => (float(lat.packing_density()?), Ty::Float),
                }
            }
            LatticeDet(l) => (
                float(self.program.lattice(*l).lattice.det_f64()?),
                Ty::Float,
            ),
            PolyDim(_) | HausdorffVol(_) if !self.names.is_empty() => {
                return Err(unsupported("unelaborated parametric intrinsic measure"));
            }
            PolyDim(poly) => (format!("{}i64", self.poly(poly)?.intrinsic_dim()?), Ty::Int),
            HausdorffVol(poly) => (float(self.poly(poly)?.hausdorff_volume()?), Ty::Float),
            FacetSum { .. } => {
                return Err(CodegenError::Internal("unelaborated FacetSum".into()));
            }
            FourierEval { arg, inverse, .. } | HausdorffFourierEval { arg, inverse, .. } => {
                let (v, _) = self.expr(arg, env)?;
                let compiled = self
                    .checked
                    .compiled_fourier
                    .get(self.fourier_index)
                    .ok_or_else(|| {
                        CodegenError::Internal("missing compiled Fourier kernel".into())
                    })?;
                self.fourier_index += 1;
                let kernel = self.register_kernel(compiled, *inverse);
                (format!("{kernel}(&{v})"), Ty::Complex)
            }
            _ => unreachable!("expected a geometry expression"),
        })
    }

    fn field_expr(&mut self, expr: &Expr, env: &Env) -> CodegenResult<Binding> {
        use ExprKind::{BandlimitedEval, BandlimitedMake, BandlimitedSamples, BandlimitedScale};
        Ok(match &expr.kind {
            BandlimitedMake {
                poly,
                lattice,
                window,
                samples,
            } => {
                let (v, _) = self.expr(samples, env)?;
                self.field(poly, *lattice, window, &v, env)?
            }
            BandlimitedEval { field, point } => {
                let (f, _) = self.expr(field, env)?;
                let (p, _) = self.expr(point, env)?;
                (format!("({f}).eval(&{p})"), Ty::Complex)
            }
            BandlimitedSamples(field) => {
                let (f, t) = self.expr(field, env)?;
                let Ty::Bandlimited {
                    lattice, window, ..
                } = t
                else {
                    return Err(unsupported("field type"));
                };
                (
                    format!("({f}).samples"),
                    Ty::Table {
                        dom: DomExpr::PolyAtLattice {
                            poly: window,
                            lattice,
                        },
                        elem: Box::new(Ty::Complex),
                        layout: LayoutHint::Affine,
                    },
                )
            }
            BandlimitedScale { scalar, field } => {
                let (c, _) = self.expr(scalar, env)?;
                let (f, ty) = self.expr(field, env)?;
                (
                    format!(
                        "{{ let c={c}; let mut f={f}; for buf in &mut f.samples.buffers {{ for v in buf {{ *v = c * *v; }} }} f }}"
                    ),
                    ty,
                )
            }
            _ => unreachable!("expected a field expression"),
        })
    }

    fn field_pair_expr(&mut self, expr: &Expr, env: &Env) -> CodegenResult<Binding> {
        use ExprKind::{BandlimitedAdd, BandlimitedInner};
        let (lhs, rhs, op) = match &expr.kind {
            BandlimitedAdd { lhs, rhs, subtract } => {
                (lhs, rhs, Some(if *subtract { "-" } else { "+" }))
            }
            BandlimitedInner { lhs, rhs } => (lhs, rhs, None),
            _ => unreachable!("expected field addition or inner product"),
        };
        let (a, ta) = self.expr(lhs, env)?;
        let (b, tb) = self.expr(rhs, env)?;
        let (
            Ty::Bandlimited {
                poly: left_poly,
                lattice,
                window: left_window,
            },
            Ty::Bandlimited {
                poly: right_poly,
                window: right_window,
                ..
            },
        ) = (ta, tb)
        else {
            return Err(unsupported("field pair"));
        };
        let window = if left_window == right_window {
            left_window
        } else {
            PolyExpr::Intersect(Box::new(left_window), Box::new(right_window))
        };
        let dom = self.dom(&DomExpr::PolyAtLattice {
            poly: window.clone(),
            lattice,
        })?;
        // Equivalent lattices share canonical basis coordinates.
        Ok(if let Some(op) = op {
            let poly = if left_poly == right_poly {
                left_poly
            } else {
                PolyExpr::Union(Box::new(left_poly), Box::new(right_poly))
            };
            let init = self.table_init(&dom, &LayoutHint::Affine, &Ty::Complex)?;
            let loops = self.loops(
                &dom,
                None,
                None,
                &format!("samples.set(&k, *lhs.samples.get(&k) {op} *rhs.samples.get(&k));"),
            )?;
            let (field, ty) = self.field(&poly, lattice, &window, "samples", env)?;
            (
                format!("{{ let lhs={a}; let rhs={b}; let mut samples={init}; {loops} {field} }}"),
                ty,
            )
        } else {
            let loops = self.loops(
                &dom,
                None,
                None,
                "total = total + *lhs.samples.get(&k) * (*rhs.samples.get(&k)).conj();",
            )?;
            let det = float(dom.lattice().det_f64()?);
            (
                format!(
                    "{{ let lhs={a}; let rhs={b}; let mut total=Complex::ZERO; {loops} total * {det} }}"
                ),
                Ty::Complex,
            )
        })
    }

    fn field_transform_expr(&mut self, expr: &Expr, env: &Env) -> CodegenResult<Binding> {
        use ExprKind::{BandlimitedModulate, BandlimitedResample};
        Ok(match &expr.kind {
            BandlimitedResample { field, out_lattice } => {
                let (f, ty) = self.expr(field, env)?;
                let Ty::Bandlimited { poly, window, .. } = ty else {
                    return Err(unsupported("field resampling"));
                };
                let dom = self.dom(&DomExpr::PolyAtLattice {
                    poly: window.clone(),
                    lattice: *out_lattice,
                })?;
                let init = self.table_init(&dom, &LayoutHint::Affine, &Ty::Complex)?;
                let x = matrix_vector(dom.lattice().basis(), "k");
                let loops = self.loops(
                    &dom,
                    None,
                    None,
                    &format!("let x = {x}; samples.set(&k, src.eval(&x));"),
                )?;
                let (field, ty) = self.field(&poly, *out_lattice, &window, "samples", env)?;
                (
                    format!("{{ let src={f}; let mut samples={init}; {loops} {field} }}"),
                    ty,
                )
            }
            BandlimitedModulate { field, shift } => {
                let (f, ty) = self.expr(field, env)?;
                let Ty::Bandlimited {
                    poly,
                    lattice,
                    window,
                } = ty
                else {
                    return Err(unsupported("field modulation"));
                };
                let dom = self.dom(&DomExpr::PolyAtLattice {
                    poly: window.clone(),
                    lattice,
                })?;
                let gram = self
                    .program
                    .space(self.program.lattice(lattice).space)
                    .space
                    .gram();
                let covec = gram.mul_vec(shift)?.to_f64_vec();
                let x = matrix_vector(dom.lattice().basis(), "k");
                let body = format!(
                    "let x = {x};
                     let angle = std::f64::consts::TAU * __poly_rt::dot(&x, &phase);
                     let value = *f.samples.get(&k) * Complex::exp_i(angle);
                     f.samples.set(&k, value);"
                );
                let loops = self.loops(&dom, None, None, &body)?;
                (
                    format!(
                        "{{ let mut f={f}; let phase = vec!{covec:?}; {loops}
                    if f.phase_covector.is_empty() {{ f.phase_covector = phase; }} else {{
                        for (a,b) in f.phase_covector.iter_mut().zip(phase) {{ *a += b; }}
                    }} f }}"
                    ),
                    Ty::Bandlimited {
                        poly: PolyExpr::Translate {
                            poly: Box::new(poly),
                            shift: shift.clone(),
                        },
                        lattice,
                        window,
                    },
                )
            }
            _ => unreachable!("expected field resampling or modulation"),
        })
    }

    fn field_product(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        out_lattice: LatticeId,
        env: &Env,
    ) -> CodegenResult<Binding> {
        let (a, ta) = self.expr(lhs, env)?;
        let (b, tb) = self.expr(rhs, env)?;
        let (
            Ty::Bandlimited {
                poly: left_poly,
                window: left_window,
                ..
            },
            Ty::Bandlimited {
                poly: right_poly,
                window: right_window,
                ..
            },
        ) = (ta, tb)
        else {
            return Err(unsupported("field product"));
        };
        let poly = PolyExpr::MinkowskiSum(Box::new(left_poly), Box::new(right_poly));
        let window = PolyExpr::Intersect(Box::new(left_window), Box::new(right_window));
        let domain = DomExpr::PolyAtLattice {
            poly: window.clone(),
            lattice: out_lattice,
        };
        let dom = self.dom(&domain)?;
        let init = self.table_init(&dom, &LayoutHint::Affine, &Ty::Complex)?;
        let x = matrix_vector(dom.lattice().basis(), "k");
        let loops = self.loops(
            &dom,
            None,
            None,
            &format!("let x = {x}; samples.set(&k,lhs.eval(&x)*rhs.eval(&x));"),
        )?;
        let (field, ty) = self.field(&poly, out_lattice, &window, "samples", env)?;
        Ok((
            format!("{{ let lhs={a}; let rhs={b}; let mut samples={init}; {loops} {field} }}"),
            ty,
        ))
    }

    fn in_context(&mut self, context: isl::Set, expr: &Expr, env: &Env) -> CodegenResult<Binding> {
        let saved = std::mem::replace(&mut self.context, context);
        let result = self.expr(expr, env);
        self.context = saved;
        result
    }

    fn field(
        &mut self,
        poly: &PolyExpr,
        lattice: LatticeId,
        window: &PolyExpr,
        samples: &str,
        env: &Env,
    ) -> CodegenResult<Binding> {
        let dom = self.dom(&DomExpr::PolyAtLattice {
            poly: window.clone(),
            lattice,
        })?;
        let sim = poly_typeck::resolve_similarity_expr(
            self.ctx,
            self.program,
            poly,
            &self.names,
            &self.context,
            "Bandlimited",
        )?;
        let kernel = self.register_kernel(&PolyFourier::compile(&sim.base)?, true);
        let (scale, _) = self.expr(&sim.signed_scale, env)?;
        let d = sim.base.dim();
        let jacobian = if d == 0 {
            "1.0f64".into()
        } else {
            let (abs, _) = self.expr(&sim.abs_scale, env)?;
            format!("({abs}).powi({d}i32)")
        };
        let phase = if let Some(shift) = &sim.shift {
            let coords = shift
                .iter()
                .map(|e| self.expr(e, env).map(|v| v.0))
                .collect::<CodegenResult<Vec<_>>>()?;
            let covec = matrix_vector(sim.base.space().gram(), "shift");
            format!(
                "{{ let shift = [{}]; ({covec}).to_vec() }}",
                coords.join(", ")
            )
        } else {
            "Vec::new()".into()
        };
        let x = matrix_vector(dom.lattice().basis(), "k");
        Ok((
            format!(
                "Bandlimited {{ samples: {samples}, ambient: |k| ({x}).to_vec(), lattice: {}, lattice_det: {}, kernel: {kernel}, kernel_scale: {scale}, kernel_jacobian: {jacobian}, phase_covector: {phase} }}",
                lattice.0,
                float(dom.lattice().det_f64()?)
            ),
            Ty::Bandlimited {
                poly: poly.clone(),
                lattice,
                window: window.clone(),
            },
        ))
    }
    fn closed(&mut self, var: &str, domain: &DomExpr, env: &Env) -> CodegenResult<Binding> {
        let dom = self.dom(domain)?;
        let info = self
            .checked
            .closed_sums
            .get(self.analytic_index)
            .ok_or_else(|| unsupported("missing closed sum analysis"))?
            .clone();
        self.analytic_index += 1;
        let ty = info.ret_ty;
        match info.kind {
            AnalyticKind::Polynomial(weight) => {
                let mut names = self.names.clone();
                let mut params = self.params();
                for (runtime, formal) in info.scalar_parameters {
                    names.push(formal);
                    params.push(
                        env.get(&runtime)
                            .ok_or_else(|| unsupported("scalar coefficient"))?
                            .0
                            .clone(),
                    );
                }
                let mut result = Vec::new();
                for (set, q) in weight.pieces() {
                    let symbolic =
                        Dom::from_lattice_coords(dom.lattice().clone(), names.clone(), set)?;
                    let sum = DiscreteBrion::compile(&symbolic)?.polynomial_sum(&q)?;
                    result.push(math::polynomial(&sum, &params, &[], ty == Ty::Float)?);
                }
                let value = if result.is_empty() {
                    if ty == Ty::Float {
                        "0.0".into()
                    } else {
                        "0i128".into()
                    }
                } else {
                    result.join(" + ")
                };
                Ok((
                    if ty == Ty::Int {
                        format!("i64::try_from({value}).expect(\"closed sum overflow\")")
                    } else {
                        format!("({value})")
                    },
                    ty,
                ))
            }
            AnalyticKind::Oscillatory(plan) => {
                let mut out = String::from("{ ");
                let mut local = env.clone();
                for (name, value, _) in &plan.hoisted {
                    let (code, ty) = self.expr(value, &local)?;
                    write!(out, "let v_{name} = {code}; ").unwrap();
                    local.insert(name.clone(), (format!("v_{name}"), ty));
                }
                let d = dom.dim();
                let brion = DiscreteBrion::compile(&dom)?;
                out.push_str("let __eval_cone = |__eta: &[f64], __powers: &[usize]| -> Complex { ");
                self.emit_cones(&mut out, &brion)?;
                out.push_str("{ Complex::ZERO } }; let mut __total = Complex::ZERO; ");
                for term in &plan.terms {
                    let (coeff, _) = self.expr(&term.coeff, &local)?;
                    let powers = term
                        .powers
                        .iter()
                        .map(|p| format!("{p}usize"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    if let Some(phase) = &term.phase {
                        let mut inner = local.clone();
                        inner.insert(var.into(), (format!("v_{var}"), Ty::Index(domain.clone())));
                        let (code, _) = self.expr(phase, &inner)?;
                        write!(out, "{{ let __phase = |v_{var}: Vec<i64>| -> f64 {{ {code} }};
                            let __origin = __phase(vec![0; {d}]);
                            let __eta = (0..{d}).map(|i| {{ let mut k = vec![0; {d}]; k[i] = 1; __phase(k) - __origin }}).collect::<Vec<_>>();
                            __total = __total + ({coeff}) * Complex::exp_i(__origin) * __eval_cone(&__eta, &[{powers}]); }} ").unwrap();
                    } else {
                        write!(out, "__total = __total + ({coeff}) * __eval_cone(&[0.0; {d}], &[{powers}]); ").unwrap();
                    }
                }
                out.push_str(if plan.ret_ty == Ty::Float {
                    "__total.re }"
                } else {
                    "__total }"
                });
                Ok((out, plan.ret_ty))
            }
        }
    }

    fn emit_cones(&self, out: &mut String, brion: &DiscreteBrion) -> CodegenResult<()> {
        for chamber in brion.chambers() {
            let guard = math::guard(
                &isl::Set::from_basic_set(chamber.chamber.clone()),
                &self.params(),
                &[],
            )?;
            let mut cones = Vec::new();
            for cone in &chamber.cones {
                let apex = cone
                    .apex
                    .iter()
                    .map(|a| math::affine(a, &self.params(), &[]))
                    .collect::<CodegenResult<Vec<_>>>()?
                    .join(", ");
                let rays = cone
                    .rays
                    .iter()
                    .map(|r| {
                        format!(
                            "vec![{}]",
                            r.iter()
                                .map(|v| format!("{v}i128"))
                                .collect::<Vec<_>>()
                                .join(", ")
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                cones.push(format!("({}, vec![{apex}], vec![{rays}])", cone.sign));
            }
            write!(out, "if {guard} {{ __poly_rt::eval_unimodular_cone_poly_exp(__eta, __powers, &[{}]) }} else ",cones.join(", ")).unwrap();
        }
        Ok(())
    }
}

pub(crate) fn lower(
    ctx: &isl::Context,
    _program: &Program,
    checked: &CheckedProgram,
) -> CodegenResult<LoweredModule> {
    let checked = crate::inspect::with_test_kernels(ctx, checked)?;
    let checked = checked.as_ref();
    let program = &checked.elaborated;
    let mut compiler = Compiler {
        ctx,
        program,
        checked,
        names: vec![],
        context: poly_typeck::build_param_context(ctx, &[], &[])?,
        helpers: vec![],
        loops: vec![],
        layouts: vec![],
        fourier_index: 0,
        analytic_index: 0,
        rec_index: 0,
        next_buffer: 0,
    };
    let mut functions = Vec::new();
    for f in &program.functions {
        compiler.names = f.params.iter().map(|p| p.name.clone()).collect();
        compiler.context =
            poly_typeck::build_param_context(ctx, &compiler.names, &f.param_constraints)?;
        let env = f
            .args
            .iter()
            .map(|a| (a.name.clone(), (format!("v_{}", a.name), a.ty.clone())))
            .collect();
        let (body, _) = compiler.expr(&f.body, &env)?;
        functions.push(LoweredFunction {
            name: f.name.clone(),
            params: f.params.clone(),
            args: f.args.clone(),
            ret_ty: f.ret_ty.clone(),
            body,
        });
    }
    compiler.names.clear();
    compiler.context = poly_typeck::build_param_context(ctx, &[], &[])?;
    let mut tests = Vec::new();
    for (idx, test) in program.tests.iter().enumerate() {
        let sanitized = test.name.replace(|c: char| !c.is_ascii_alphanumeric(), "_");
        let mut fn_name = format!("__poly_test_{idx}_{sanitized}");
        while program.function(&fn_name).is_some() {
            fn_name.push('_');
        }
        let (body, _) = compiler.expr(&test.body, &Env::new())?;
        tests.push(LoweredTest {
            name: test.name.clone(),
            fn_name,
            body,
        });
    }
    if compiler.fourier_index != checked.compiled_fourier.len()
        || compiler.analytic_index != checked.closed_sums.len()
        || compiler.rec_index != checked.rec_schedules.len()
    {
        return Err(CodegenError::Internal(
            "checked program analyses do not match lowering traversal".into(),
        ));
    }
    Ok(LoweredModule {
        functions,
        tests,
        emit_tests: false,
        fourier: compiler.helpers,
        loops: compiler.loops,
        layouts: compiler.layouts,
        emit_runtime_prelude: true,
    })
}
