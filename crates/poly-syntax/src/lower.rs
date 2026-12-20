use crate::SyntaxError;
use crate::parser::{Kind, Node, Parser, Result};
use poly_geom::{
    AmbientSpace, Complex, ConstraintRel, Lattice, ParamHalfSpace, Rat, RatMat, RatVec,
};
use poly_ir::{
    ArgDecl, BinaryOp, DomDef, DomExpr, DomId, Expr, ExprKind, FuncDef, GeoPredicate, IndexExpr,
    LatticeDef, LatticeId, LayoutHint, ParamAff, ParamConstraint, ParamDecl, ParamStaticAssert,
    PolyDef, PolyExpr, PolyId, Program, ScheduleHint, SpaceDef, SpaceId, Span, Ty, UnaryOp,
};
use std::collections::BTreeMap;

pub(crate) fn parse(parser: Parser) -> Result<Program> {
    let mut lower = Lower {
        parser,
        program: Program::new(),
        params: Vec::new(),
        locals: BTreeMap::new(),
        coords: BTreeMap::new(),
        poly_locals: BTreeMap::new(),
        kernels: BTreeMap::new(),
    };
    while !lower.parser.peek().is_empty() {
        lower.declaration()?;
    }
    Ok(lower.program)
}

struct Lower {
    parser: Parser,
    program: Program,
    params: Vec<ParamDecl>,
    locals: BTreeMap<String, Ty>,
    coords: BTreeMap<String, (String, usize)>,
    poly_locals: BTreeMap<String, (SpaceId, PolyId)>,
    kernels: BTreeMap<String, Kernel>,
}

// Space, polytope, inverse transform, Hausdorff measure.
type Kernel = (SpaceId, PolyExpr, bool, bool);

fn fourier_flags(name: &str) -> Option<(bool, bool)> {
    match name {
        "fourier" => Some((false, false)),
        "inv_fourier" => Some((true, false)),
        "hausdorff_fourier" => Some((false, true)),
        "inv_hausdorff_fourier" => Some((true, true)),
        _ => None,
    }
}

type Aff = (BTreeMap<String, Rat>, Rat);
fn constant(n: &Node) -> Result<Rat> {
    let (terms, value) = affine(n)?;
    if terms.is_empty() {
        Ok(value)
    } else {
        Err(n.error("expected rational constant"))
    }
}
#[allow(clippy::many_single_char_names)]
fn affine(n: &Node) -> Result<Aff> {
    match &n.kind {
        Kind::Atom(s) => {
            if let Ok(v) = s.parse::<i64>() {
                return Ok((BTreeMap::new(), Rat::from(v)));
            }
            if let Some((a, b)) = s.split_once('.')
                && let (Ok(num), Some(den)) = (
                    format!("{a}{b}").parse::<i64>(),
                    10_i64.checked_pow(b.len() as u32),
                )
            {
                return Ok((BTreeMap::new(), Rat::new(num, den)));
            }
            Ok((BTreeMap::from([(s.clone(), Rat::one())]), Rat::zero()))
        }
        Kind::Field(base, axis) => {
            let name = base.atom().ok_or_else(|| n.error("expected index name"))?;
            let axis = axis
                .parse::<usize>()
                .map_err(|_| n.error("expected coordinate axis"))?;
            Ok((
                BTreeMap::from([(format!("{name}.{axis}"), Rat::one())]),
                Rat::zero(),
            ))
        }
        Kind::Index(base, args) if args.len() == 1 => {
            let name = base.atom().ok_or_else(|| n.error("expected index name"))?;
            let axis = integer(&constant(&args[0])?, &args[0])?;
            Ok((
                BTreeMap::from([(format!("{name}.{axis}"), Rat::one())]),
                Rat::zero(),
            ))
        }
        Kind::Unary(op, a) if op == "-" => {
            let (mut t, c) = affine(a)?;
            for v in t.values_mut() {
                *v = -&*v;
            }
            Ok((t, -c))
        }
        Kind::Binary(op, a, b) => {
            let (mut x, c) = affine(a)?;
            let (mut y, d) = affine(b)?;
            match op.as_str() {
                "+" | "-" => {
                    for (k, v) in y {
                        let v = if op == "-" { -v } else { v };
                        let old = x.entry(k).or_insert_with(Rat::zero);
                        *old = &*old + &v;
                    }
                    Ok((x, if op == "-" { c - d } else { c + d }))
                }
                "*" if x.is_empty() => {
                    for v in y.values_mut() {
                        *v = &*v * &c;
                    }
                    Ok((y, c * d))
                }
                "*" if y.is_empty() => {
                    for v in x.values_mut() {
                        *v = &*v * &d;
                    }
                    Ok((x, c * d))
                }
                "/" if y.is_empty() && !d.is_zero() => {
                    for v in x.values_mut() {
                        *v = &*v / &d;
                    }
                    Ok((x, c / d))
                }
                _ => Err(n.error("expected affine expression")),
            }
        }
        _ => Err(n.error("expected affine expression")),
    }
}
fn integer(r: &Rat, n: &Node) -> Result<i64> {
    if r.is_integer() {
        r.num()
            .to_string()
            .parse()
            .map_err(|_| n.error("integer out of range"))
    } else {
        Err(n.error("expected integer"))
    }
}
fn param_aff(n: &Node) -> Result<ParamAff> {
    let (t, c) = affine(n)?;
    Ok(ParamAff::new(
        t.into_iter()
            .map(|(k, v)| Ok((k, integer(&v, n)?)))
            .collect::<Result<_>>()?,
        integer(&c, n)?,
    ))
}
fn vector(n: &Node) -> Result<RatVec> {
    Ok(RatVec::new(
        n.list()?.iter().map(constant).collect::<Result<_>>()?,
    ))
}
fn matrix(n: &Node, cols: bool) -> Result<RatMat> {
    let rows = n
        .list()?
        .iter()
        .map(|r| vector(r).map(RatVec::into_vec))
        .collect::<Result<_>>()?;
    let result = if cols {
        RatMat::from_cols(rows)
    } else {
        RatMat::from_rows(rows)
    };
    result.map_err(|e| n.error(e.to_string()))
}
fn comparisons<'a>(n: &'a Node, out: &mut Vec<(&'a Node, ConstraintRel, &'a Node)>) -> Result<()> {
    if let Kind::Binary(op, a, b) = &n.kind {
        if op == "and" {
            comparisons(a, out)?;
            return comparisons(b, out);
        }
        let rel = match op.as_str() {
            "<" => ConstraintRel::Lt,
            "<=" => ConstraintRel::Le,
            ">" => ConstraintRel::Gt,
            ">=" => ConstraintRel::Ge,
            "==" => ConstraintRel::Eq,
            _ => return Err(n.error("expected comparison")),
        };
        let mut lhs = a.as_ref();
        if matches!(&a.kind,Kind::Binary(op,_,_) if matches!(op.as_str(),"<"|"<="|">"|">="|"==")) {
            comparisons(a, out)?;
            if let Kind::Binary(_, _, last) = &a.kind {
                lhs = last;
            }
        }
        out.push((lhs, rel, b));
        Ok(())
    } else {
        Err(n.error("expected constraint"))
    }
}
fn difference(a: &Node, b: &Node) -> Node {
    Node {
        span: Span::new(a.span.start, b.span.end),
        kind: Kind::Binary("-".into(), Box::new(a.clone()), Box::new(b.clone())),
    }
}
fn reference(n: &Node) -> Result<(&str, Vec<ParamAff>)> {
    match &n.kind {
        Kind::Atom(name) => Ok((name, vec![])),
        Kind::Index(base, args) => Ok((
            base.atom().ok_or_else(|| n.error("expected name"))?,
            args.iter().map(param_aff).collect::<Result<_>>()?,
        )),
        _ => Err(n.error("expected named reference")),
    }
}
fn call(n: &Node) -> Result<(&str, &[Node])> {
    if let Kind::Call(base, args) = &n.kind {
        Ok((
            base.atom()
                .ok_or_else(|| n.error("expected builtin name"))?,
            args,
        ))
    } else {
        Err(n.error("expected call"))
    }
}
impl Lower {
    fn space_id(&mut self, space: AmbientSpace) -> SpaceId {
        if let Some(i) = self.program.spaces.iter().position(|s| s.space == space) {
            SpaceId(i)
        } else {
            let name = if space.is_euclidean() {
                format!("R^{}", space.dim())
            } else {
                format!("__space_{}", self.program.spaces.len())
            };
            self.program.add_space(name, space)
        }
    }
    fn space(&mut self, n: &Node) -> Result<SpaceId> {
        let name = n.atom().ok_or_else(|| n.error("expected space"))?;
        if let Some(i) = self.program.spaces.iter().position(|s| s.name == name) {
            return Ok(SpaceId(i));
        }
        if let Some(d) = name
            .strip_prefix("R^")
            .and_then(|d| d.parse::<usize>().ok())
            .filter(|d| *d > 0)
        {
            return Ok(self.space_id(AmbientSpace::euclidean(d)));
        }
        Err(n.error(format!("unknown space {name}")))
    }
    fn lattice_value(&mut self, n: &Node) -> Result<Lattice> {
        if let Some(name) = n.atom() {
            if let Some(l) = self.program.lattices.iter().find(|l| l.name == name) {
                return Ok(l.lattice.clone());
            }
            if let Some(d) = name
                .strip_prefix("Z^")
                .and_then(|d| d.parse::<usize>().ok())
                .filter(|d| *d > 0)
            {
                return Ok(Lattice::standard(AmbientSpace::euclidean(d)));
            }
        }
        let geom = |e: poly_geom::GeomError| n.error(e.to_string());
        if let Kind::Binary(op, a, b) = &n.kind
            && op == "*"
        {
            return self.lattice_value(b)?.scale(&constant(a)?).map_err(geom);
        }
        if let Kind::Call(base, args) = &n.kind {
            if let Kind::Field(receiver, method) = &base.kind {
                let l = self.lattice_value(receiver)?;
                return match (method.as_str(), args.as_slice()) {
                    ("dual", []) => l.dual().map_err(geom),
                    ("scale", [x]) => l.scale(&constant(x)?).map_err(geom),
                    _ => Err(n.error("unknown lattice method")),
                };
            }
            return match (base.atom().unwrap_or(""), args.as_slice()) {
                ("Lattice::standard", [s]) => {
                    let id = self.space(s)?;
                    Ok(Lattice::standard(self.program.space(id).space.clone()))
                }
                ("Lattice::from_cols", [m]) => {
                    let m = matrix(m, true)?;
                    Lattice::from_cols(AmbientSpace::euclidean(m.rows()), m).map_err(geom)
                }
                ("Lattice::from_cols", [s, m]) => {
                    let id = self.space(s)?;
                    Lattice::from_cols(self.program.space(id).space.clone(), matrix(m, true)?)
                        .map_err(geom)
                }
                ("Lattice::checkerboard_d", [d]) => Lattice::checkerboard_d(
                    usize::try_from(integer(&constant(d)?, d)?)
                        .map_err(|_| d.error("invalid dimension"))?,
                )
                .map_err(geom),
                ("Lattice::fcc_3d", []) => Ok(Lattice::fcc_3d()),
                ("Lattice::bcc_3d", []) => Ok(Lattice::bcc_3d()),
                ("Lattice::hexagonal_a2", []) => Ok(Lattice::hexagonal_a2()),
                ("Lattice::e8", []) => Ok(Lattice::e8()),
                _ => Err(n.error("unknown lattice constructor")),
            };
        }
        if let Kind::Set(names, space, pred) = &n.kind {
            let lattice = self.lattice_value(space)?;
            let ctx = isl::Context::new();
            let src = format!("{{ [{}] : {} }}", names.join(", "), constraint_text(pred)?);
            let set =
                isl::BasicSet::read_from_str(&ctx, &src).map_err(|e| n.error(e.to_string()))?;
            return lattice.sublattice_from_congruence_set(&set).map_err(geom);
        }
        Err(n.error("expected lattice"))
    }
    fn lattice(&mut self, n: &Node) -> Result<LatticeId> {
        if let Some(name) = n.atom()
            && let Some(i) = self.program.lattices.iter().position(|l| l.name == name)
        {
            return Ok(LatticeId(i));
        }
        let l = self.lattice_value(n)?;
        if let Some(i) = self.program.lattices.iter().position(|d| d.lattice == l) {
            return Ok(LatticeId(i));
        }
        let id = self.space_id(l.space().clone());
        Ok(self.program.add_lattice(
            n.atom().map_or_else(
                || format!("__lattice_{}", self.program.lattices.len()),
                str::to_owned,
            ),
            id,
            l,
        ))
    }
    fn reference_args(
        &self,
        args: Vec<ParamAff>,
        params: &[ParamDecl],
        node: &Node,
    ) -> Result<Vec<ParamAff>> {
        if node.atom().is_some()
            && params
                .iter()
                .all(|p| self.params.iter().any(|decl| decl.name == p.name))
        {
            return Ok(params.iter().map(|p| ParamAff::var(&p.name)).collect());
        }
        if args.len() != params.len() {
            return Err(node.error("incorrect parameter arity"));
        }
        Ok(args)
    }
    #[allow(clippy::many_single_char_names)]
    #[allow(clippy::too_many_lines)]
    fn poly(&mut self, n: &Node) -> Result<(SpaceId, PolyExpr)> {
        let (base, args) = match &n.kind {
            Kind::Index(base, args) => (base.as_ref(), args.as_slice()),
            _ => (n, &[][..]),
        };
        if let Some(name) = base.atom()
            && let Some(&(space, id)) = self.poly_locals.get(name)
        {
            if !args.is_empty() {
                return Err(n.error("facet variable cannot take parameters"));
            }
            return Ok((
                space,
                PolyExpr::Ref {
                    id,
                    param_args: vec![],
                },
            ));
        }
        if let Ok((name, args)) = reference(n)
            && let Some(i) = self.program.polys.iter().position(|p| p.name == name)
        {
            let args = self.reference_args(args, &self.program.polys[i].params, n)?;
            return Ok((
                self.program.polys[i].space,
                PolyExpr::Ref {
                    id: PolyId(i),
                    param_args: args,
                },
            ));
        }
        match &n.kind {
            Kind::Set(names, space, pred) => {
                let space = self.space(space)?;
                if names.len() != self.program.space(space).space.dim() {
                    return Err(n.error("coordinate dimension mismatch"));
                }
                let mut cs = Vec::new();
                comparisons(pred, &mut cs)?;
                let mut halfspaces = Vec::new();
                for (a, rel, b) in cs {
                    let (mut terms, c) = affine(&difference(a, b))?;
                    let vars = names
                        .iter()
                        .map(|name| terms.remove(name).unwrap_or_else(Rat::zero))
                        .collect();
                    let pars = self
                        .params
                        .iter()
                        .map(|p| -terms.remove(&p.name).unwrap_or_else(Rat::zero))
                        .collect();
                    if !terms.is_empty() {
                        return Err(n.error("unknown constraint variable"));
                    }
                    halfspaces.push(ParamHalfSpace::new(
                        RatVec::new(vars),
                        RatVec::new(pars),
                        rel,
                        -c,
                    ));
                }
                Ok((
                    space,
                    PolyExpr::HalfSpaces {
                        space,
                        param_names: self.params.iter().map(|p| p.name.clone()).collect(),
                        halfspaces,
                    },
                ))
            }
            Kind::Call(_, _) => {
                let (name, args) = call(n)?;
                if name == "conv" {
                    let (space, vertices) = if let Some(first) = args.first() {
                        if matches!(first.kind, Kind::List(_)) {
                            let v = vector(first)?;
                            (self.space_id(AmbientSpace::euclidean(v.len())), args)
                        } else {
                            (self.space(first)?, &args[1..])
                        }
                    } else {
                        return Err(n.error("expected vertices"));
                    };
                    return Ok((
                        space,
                        PolyExpr::Vertices {
                            space,
                            vertices: vertices.iter().map(vector).collect::<Result<_>>()?,
                        },
                    ));
                }
                let [a] = args else {
                    return Err(n.error("expected one polytope argument"));
                };
                if name == "voronoi" {
                    let l = self.lattice(a)?;
                    return Ok((self.program.lattice(l).space, PolyExpr::Voronoi(l)));
                }
                let (s, p) = self.poly(a)?;
                let p = Box::new(p);
                Ok((
                    s,
                    match name {
                        "boundary" => PolyExpr::Boundary(p),
                        "hull" | "convex_hull" => PolyExpr::ConvexHull(p),
                        "polar" => PolyExpr::Polar(p),
                        "interior" => PolyExpr::Interior(p),
                        "rel_int" => PolyExpr::RelInt(p),
                        "closure" => PolyExpr::Closure(p),
                        "complement" => PolyExpr::Complement(p),
                        _ => return Err(n.error("unknown polytope operator")),
                    },
                ))
            }
            Kind::Binary(op, a, b) => {
                if op == "*" {
                    let (s, p) = self.poly(b)?;
                    let poly = Box::new(p);
                    return Ok((
                        s,
                        if let Some(param) = a
                            .atom()
                            .filter(|name| self.params.iter().any(|p| p.name == *name))
                        {
                            PolyExpr::DilateParam {
                                poly,
                                param: param.into(),
                            }
                        } else {
                            PolyExpr::Scale {
                                poly,
                                factor: constant(a)?,
                            }
                        },
                    ));
                }
                let (s, p) = self.poly(a)?;
                let p = Box::new(p);
                if matches!(op.as_str(), "+" | "-") && matches!(b.kind, Kind::List(_)) {
                    return Ok((
                        s,
                        PolyExpr::Translate {
                            poly: p,
                            shift: if op == "-" {
                                vector(b)?.neg()
                            } else {
                                vector(b)?
                            },
                        },
                    ));
                }
                let (_, q) = self.poly(b)?;
                let q = Box::new(q);
                Ok((
                    s,
                    match op.as_str() {
                        "+" => PolyExpr::MinkowskiSum(p, q),
                        "-" => PolyExpr::MinkowskiDiff(p, q),
                        "&" => PolyExpr::Intersect(p, q),
                        "|" => PolyExpr::Union(p, q),
                        "\\" => PolyExpr::Subtract(p, q),
                        _ => return Err(n.error("invalid polytope operator")),
                    },
                ))
            }
            _ => Err(n.error("expected polytope")),
        }
    }
    fn dom(&mut self, n: &Node) -> Result<(LatticeId, DomExpr)> {
        if let Ok((name, args)) = reference(n)
            && let Some(i) = self.program.doms.iter().position(|d| d.name == name)
        {
            let args = self.reference_args(args, &self.program.doms[i].params, n)?;
            return Ok((
                self.program.doms[i].lattice,
                DomExpr::Ref {
                    id: DomId(i),
                    param_args: args,
                },
            ));
        }
        if let Kind::Binary(op, a, b) = &n.kind {
            if op == "@" {
                let (_, poly) = self.poly(a)?;
                let lattice = self.lattice(b)?;
                return Ok((lattice, DomExpr::PolyAtLattice { poly, lattice }));
            }
            let (l, d) = self.dom(a)?;
            let d = Box::new(d);
            if matches!(op.as_str(), "+" | "-") {
                return Ok((
                    l,
                    DomExpr::Translate {
                        dom: d,
                        shift: if op == "-" {
                            vector(b)?.neg()
                        } else {
                            vector(b)?
                        },
                    },
                ));
            }
            let (_, q) = self.dom(b)?;
            let q = Box::new(q);
            return Ok((
                l,
                match op.as_str() {
                    "&" => DomExpr::Intersect(d, q),
                    "|" => DomExpr::Union(d, q),
                    "\\" => DomExpr::Subtract(d, q),
                    _ => return Err(n.error("invalid domain operator")),
                },
            ));
        }
        Err(n.error("expected domain"))
    }
    fn predicate(&mut self, n: &Node) -> Result<GeoPredicate> {
        let (name, args) = call(n)?;
        let span = n.span;
        match (name, args) {
            ("packs", [p, l]) => Ok(GeoPredicate::Packs {
                poly: self.poly(p)?.1,
                lattice: self.lattice(l)?,
                span,
            }),
            ("tiles", [p, l, k]) => Ok(GeoPredicate::Tiles {
                poly: self.poly(p)?.1,
                lattice: self.lattice(l)?,
                level: usize::try_from(integer(&constant(k)?, k)?)
                    .map_err(|_| k.error("invalid level"))?,
                span,
            }),
            ("subset", [a, b]) => Ok(GeoPredicate::DomSubset {
                sub: self.dom(a)?.1,
                sup: self.dom(b)?.1,
                span,
            }),
            ("disjoint", [a, b]) => Ok(GeoPredicate::DomDisjoint {
                lhs: self.dom(a)?.1,
                rhs: self.dom(b)?.1,
                span,
            }),
            ("partition", [a, b]) => Ok(GeoPredicate::DomPartition {
                target: self.dom(a)?.1,
                pieces: b
                    .list()?
                    .iter()
                    .map(|p| self.dom(p).map(|x| x.1))
                    .collect::<Result<_>>()?,
                span,
            }),
            _ => Err(n.error("invalid geometric predicate")),
        }
    }
    fn parameters(&mut self) -> Result<Vec<ParamConstraint>> {
        self.params.clear();
        let mut constraints = Vec::new();
        if self.parser.eat("[") {
            loop {
                let start = self.parser.span().start;
                let name = self.parser.name()?;
                self.parser.expect(":")?;
                if !self.parser.eat("Int") {
                    self.parser.expect("i64")?;
                }
                self.params.push(ParamDecl {
                    name,
                    span: self.parser.since(start),
                });
                if !self.parser.eat(",") {
                    break;
                }
            }
            if self.parser.eat("|") {
                let n = self.parser.expr(0)?;
                let mut cs = Vec::new();
                comparisons(&n, &mut cs)?;
                for (a, rel, b) in cs {
                    constraints.push(ParamConstraint {
                        lhs: param_aff(&difference(a, b))?,
                        rel,
                        span: n.span,
                    });
                }
            }
            self.parser.expect("]")?;
        }
        Ok(constraints)
    }
    fn assertion_params(&self, node: &Node, names: &mut BTreeMap<String, Span>) -> Result<()> {
        match &node.kind {
            Kind::Atom(name) => {
                let declarations = self
                    .program
                    .doms
                    .iter()
                    .find(|d| d.name == *name)
                    .map(|d| &d.params)
                    .or_else(|| {
                        self.program
                            .polys
                            .iter()
                            .find(|p| p.name == *name)
                            .map(|p| &p.params)
                    });
                if let Some(declarations) = declarations {
                    for param in declarations {
                        names.insert(param.name.clone(), node.span);
                    }
                }
            }
            Kind::Index(_, args) => {
                for arg in args {
                    for (name, _) in param_aff(arg)?.terms {
                        names.insert(name, arg.span);
                    }
                }
            }
            Kind::Call(_, args) | Kind::List(args) | Kind::Tuple(args) => {
                for arg in args {
                    self.assertion_params(arg, names)?;
                }
            }
            Kind::Binary(_, lhs, rhs) => {
                self.assertion_params(lhs, names)?;
                self.assertion_params(rhs, names)?;
            }
            Kind::Unary(_, item) | Kind::Field(item, _) => self.assertion_params(item, names)?,
            _ => {}
        }
        Ok(())
    }
    fn static_assertion(&mut self, start: usize) -> Result<()> {
        let bang_first = self.parser.eat("!");
        let constraints = self.parameters()?;
        if !bang_first {
            self.parser.expect("!")?;
        }
        self.parser.expect("(")?;
        let n = self.parser.expr(0)?;
        self.parser.expect(")")?;
        self.parser.expect(";")?;
        if self.params.is_empty() {
            let mut names = BTreeMap::new();
            self.assertion_params(&n, &mut names)?;
            self.params = names
                .into_iter()
                .map(|(name, span)| ParamDecl { name, span })
                .collect();
        }
        let pred = self.predicate(&n)?;
        if self.params.is_empty() {
            self.program.add_static_assert(pred);
        } else {
            self.program.add_param_static_assert(ParamStaticAssert {
                params: self.params.clone(),
                param_constraints: constraints,
                predicate: pred,
                span: self.parser.since(start),
            });
        }
        Ok(())
    }
    fn declaration(&mut self) -> Result<()> {
        let start = self.parser.span().start;
        let kind = self.parser.take()?;
        if kind == "static_assert" {
            return self.static_assertion(start);
        }
        let name = self.parser.name()?;
        let constraints = self.parameters()?;
        if matches!(kind.as_str(), "space" | "lattice")
            && (!self.params.is_empty() || !constraints.is_empty())
        {
            return Err(SyntaxError {
                span: self.parser.since(start),
                message: "space and lattice declarations cannot take parameters".into(),
            });
        }
        if kind == "fn" {
            return self.function(name, constraints, start);
        }
        self.parser.expect("=")?;
        let n = self.parser.expr(0)?;
        self.parser.expect(";")?;
        let span = self.parser.since(start);
        match kind.as_str() {
            "space" => {
                let (ctor, args) = call(&n)?;
                let space = if ctor == "Space::hexagonal_a2" && args.is_empty() {
                    AmbientSpace::hexagonal_a2()
                } else if let Some((dim, method)) = ctor
                    .strip_prefix("Space<")
                    .and_then(|s| s.split_once(">::"))
                {
                    let dim = dim
                        .parse::<usize>()
                        .map_err(|_| n.error("invalid dimension"))?;
                    if dim == 0 {
                        return Err(n.error("space dimension must be positive"));
                    }
                    match (method, args) {
                        ("euclidean", []) => AmbientSpace::euclidean(dim),
                        ("with_gram", [m]) => {
                            let s = AmbientSpace::with_gram(matrix(m, false)?)
                                .map_err(|e| n.error(e.to_string()))?;
                            if s.dim() != dim {
                                return Err(n.error("Gram dimension mismatch"));
                            }
                            s
                        }
                        _ => return Err(n.error("invalid space constructor")),
                    }
                } else {
                    return Err(n.error("invalid space constructor"));
                };
                self.program.spaces.push(SpaceDef { name, space, span });
            }
            "lattice" => {
                let lattice = self.lattice_value(&n)?;
                let space = self.space_id(lattice.space().clone());
                self.program.lattices.push(LatticeDef {
                    name,
                    space,
                    lattice,
                    span,
                });
            }
            "poly" => {
                let (space, expr) = self.poly(&n)?;
                self.program.polys.push(PolyDef {
                    name,
                    space,
                    params: self.params.clone(),
                    param_constraints: constraints,
                    expr,
                    span,
                });
            }
            "dom" => {
                let (lattice, expr) = self.dom(&n)?;
                self.program.doms.push(DomDef {
                    name,
                    lattice,
                    params: self.params.clone(),
                    param_constraints: constraints,
                    expr,
                    span,
                });
            }
            _ => return Err(n.error("unknown declaration")),
        }
        Ok(())
    }
    fn attributes(&mut self) -> Result<(LayoutHint, Option<ScheduleHint>)> {
        let mut layout = LayoutHint::Affine;
        let mut schedule = None;
        while self.parser.eat("#") {
            self.parser.expect("[")?;
            let n = self.parser.expr(0)?;
            self.parser.expect("]")?;
            match call(&n)? {
                ("layout", [hint]) => {
                    layout = match hint.atom() {
                        Some("affine") => LayoutHint::Affine,
                        Some("packed") => LayoutHint::Packed,
                        _ => match call(hint)? {
                            ("custom", [m, v]) => LayoutHint::Custom {
                                matrix: matrix(m, false)?,
                                offset: vector(v)?,
                            },
                            _ => return Err(hint.error("invalid layout")),
                        },
                    };
                }
                ("tile", args) => {
                    schedule = Some(ScheduleHint::Tile(
                        args.iter()
                            .map(|n| {
                                usize::try_from(integer(&constant(n)?, n)?)
                                    .map_err(|_| n.error("invalid tile size"))
                            })
                            .collect::<Result<_>>()?,
                    ));
                }
                _ => return Err(n.error("unknown attribute")),
            }
        }
        Ok((layout, schedule))
    }
    fn ty(&mut self) -> Result<Ty> {
        let (layout, _) = self.attributes()?;
        match self.parser.peek() {
            "Int" | "i64" => {
                self.parser.take()?;
                return Ok(Ty::Int);
            }
            "Float" | "f64" => {
                self.parser.take()?;
                return Ok(Ty::Float);
            }
            "Complex" => {
                self.parser.take()?;
                return Ok(Ty::Complex);
            }
            "Bool" => {
                self.parser.take()?;
                return Ok(Ty::Bool);
            }
            "Bandlimited" => {
                self.parser.take()?;
                self.parser.expect("<")?;
                let p = self.parser.type_arg()?;
                self.parser.expect(",")?;
                let l = self.parser.type_arg()?;
                self.parser.expect(",")?;
                let w = self.parser.type_arg()?;
                self.parser.expect(">")?;
                return Ok(Ty::Bandlimited {
                    poly: self.poly(&p)?.1,
                    lattice: self.lattice(&l)?,
                    window: self.poly(&w)?.1,
                });
            }
            "VecR" => {
                self.parser.take()?;
                self.parser.expect("(")?;
                let n = self.parser.expr(0)?;
                self.parser.expect(")")?;
                let space = self.space(&n)?;
                return Ok(Ty::VecR {
                    space,
                    dim: self.program.space(space).space.dim(),
                });
            }
            "(" if !self.parser.parenthesized_domain() => {
                self.parser.take()?;
                let first = self.ty()?;
                let mut items = vec![first];
                while self.parser.eat(",") {
                    items.push(self.ty()?);
                }
                self.parser.expect(")")?;
                if items.len() > 1 {
                    return Ok(Ty::Tuple(items));
                }
                return Ok(items.remove(0));
            }
            _ => {}
        }
        let n = self.parser.expr(0)?;
        if self.parser.eat("=>") {
            return Ok(Ty::Table {
                dom: self.dom(&n)?.1,
                elem: Box::new(self.ty()?),
                layout,
            });
        }
        let space = self.space(&n)?;
        Ok(Ty::VecR {
            space,
            dim: self.program.space(space).space.dim(),
        })
    }
    fn function(
        &mut self,
        name: String,
        param_constraints: Vec<ParamConstraint>,
        start: usize,
    ) -> Result<()> {
        self.locals.clear();
        self.coords.clear();
        self.poly_locals.clear();
        self.kernels.clear();
        self.parser.expect("(")?;
        let mut args = Vec::new();
        while !self.parser.eat(")") {
            let pos = self.parser.span().start;
            let name = self.parser.name()?;
            self.parser.expect(":")?;
            let ty = self.ty()?;
            self.locals.insert(name.clone(), ty.clone());
            args.push(ArgDecl {
                name,
                ty,
                span: self.parser.since(pos),
            });
            if !self.parser.eat(",") {
                self.parser.expect(")")?;
                break;
            }
        }
        self.parser.expect("->")?;
        let ret_ty = self.ty()?;
        let mut geo_obligations = Vec::new();
        if self.parser.eat("where") {
            loop {
                let n = self.parser.expr(0)?;
                geo_obligations.push(self.predicate(&n)?);
                if !self.parser.eat(",") {
                    break;
                }
            }
        }
        self.parser.expect("{")?;
        let body = self.block(Some(&ret_ty))?;
        self.parser.expect("}")?;
        self.program.add_function(FuncDef {
            name,
            params: self.params.clone(),
            param_constraints,
            geo_obligations,
            args,
            ret_ty,
            body,
            span: self.parser.since(start),
        });
        Ok(())
    }
    fn block(&mut self, expected: Option<&Ty>) -> Result<Expr> {
        let start = self.parser.span().start;
        if self.parser.eat("let") {
            let name = self.parser.name()?;
            let ty = if self.parser.eat(":") {
                Some(self.ty()?)
            } else {
                None
            };
            self.parser.expect("=")?;
            if fourier_flags(self.parser.peek()).is_some() {
                let n = self.parser.expr(0)?;
                if let Ok((kind, [p])) = call(&n)
                    && let Some((inverse, hausdorff)) = fourier_flags(kind)
                {
                    let (space, poly) = self.poly(p)?;
                    let old_kernel = self
                        .kernels
                        .insert(name.clone(), (space, poly, inverse, hausdorff));
                    self.parser.expect(";")?;
                    let body = self.block(expected)?;
                    self.kernels.remove(&name);
                    if let Some(kernel) = old_kernel {
                        self.kernels.insert(name, kernel);
                    }
                    return Ok(body);
                }
                let value = self.runtime(&n, ty.as_ref())?;
                return self.let_tail(name, ty, value, expected, start);
            }
            let value = self.value(ty.as_ref())?;
            return self.let_tail(name, ty, value, expected, start);
        }
        let (layout, schedule) = self.attributes()?;
        if self.parser.eat("rec") {
            let name = self.parser.name()?;
            self.parser.expect(":")?;
            let ty = self.ty()?;
            let Ty::Table {
                elem,
                layout: type_layout,
                ..
            } = &ty
            else {
                return Err(self.parser.error("rec requires a table type"));
            };
            let outer = self.locals.insert(name.clone(), ty.clone());
            self.parser.expect("=")?;
            let (match_layout, match_schedule) = self.attributes()?;
            self.parser.expect("match")?;
            let (var, names, domain) = self.parser.pattern()?;
            let match_dom = self.pattern_dom(&names, &domain)?;
            self.parser.expect("{")?;
            let arms = self.match_arms(&var, &names, &match_dom, Some(elem))?;
            self.locals.remove(&name);
            if let Some(t) = outer {
                self.locals.insert(name.clone(), t);
            }
            let value = Expr::with_span(
                ExprKind::RecTable {
                    name: name.clone(),
                    elem_ty: elem.clone(),
                    var,
                    dom: Box::new(match_dom),
                    arms,
                    layout: if match_layout != LayoutHint::Affine {
                        match_layout
                    } else if layout != LayoutHint::Affine {
                        layout
                    } else {
                        type_layout.clone()
                    },
                    schedule_hint: match_schedule.or(schedule),
                },
                self.parser.since(start),
            );
            return self.let_tail(name, Some(ty), value, expected, start);
        }
        self.value_with_layout(expected, layout)
    }
    fn let_tail(
        &mut self,
        name: String,
        ty: Option<Ty>,
        value: Expr,
        expected: Option<&Ty>,
        start: usize,
    ) -> Result<Expr> {
        self.parser.expect(";")?;
        let inferred = ty.clone().or_else(|| self.expr_ty(&value));
        let old = self.locals.remove(&name);
        let old_coord = self.coords.remove(&name);
        let old_kernel = self.kernels.remove(&name);
        if let Some(t) = inferred {
            self.locals.insert(name.clone(), t);
        }
        let body = self.block(expected)?;
        if let Some(coord) = old_coord {
            self.coords.insert(name.clone(), coord);
        }
        if let Some(kernel) = old_kernel {
            self.kernels.insert(name.clone(), kernel);
        }
        self.locals.remove(&name);
        if let Some(t) = old {
            self.locals.insert(name.clone(), t);
        }
        Ok(Expr::with_span(
            ExprKind::Let {
                name,
                ty,
                value: Box::new(value),
                body: Box::new(body),
            },
            self.parser.since(start),
        ))
    }
    fn pattern_dom(&mut self, names: &[String], n: &Node) -> Result<DomExpr> {
        let (l, dom) = self.dom(n)?;
        if !names.is_empty() && names.len() != self.program.lattice(l).lattice.dim() {
            return Err(n.error("pattern dimension mismatch"));
        }
        Ok(dom)
    }
    fn bind(&mut self, var: &str, names: &[String], dom: &DomExpr) {
        self.locals.insert(var.into(), Ty::Index(dom.clone()));
        self.coords.remove(var);
        if !names.is_empty() {
            for (i, name) in names.iter().enumerate() {
                self.coords.insert(name.clone(), (var.into(), i));
            }
        }
    }
    fn match_arms(
        &mut self,
        var: &str,
        names: &[String],
        dom: &DomExpr,
        expected: Option<&Ty>,
    ) -> Result<Vec<(DomExpr, Expr)>> {
        let saved = (self.locals.clone(), self.coords.clone());
        self.bind(var, names, dom);
        let mut arms = Vec::new();
        while !self.parser.eat("}") {
            self.parser.expect("|")?;
            let n = self.parser.expr(4)?;
            let d = self.dom(&n)?.1;
            self.parser.expect("=>")?;
            let e = self.value(expected)?;
            arms.push((d, e));
            if !self.parser.eat(",") {
                self.parser.expect("}")?;
                break;
            }
        }
        (self.locals, self.coords) = saved;
        Ok(arms)
    }
    fn value(&mut self, expected: Option<&Ty>) -> Result<Expr> {
        let (layout, _) = self.attributes()?;
        self.value_with_layout(expected, layout)
    }
    fn value_with_layout(&mut self, expected: Option<&Ty>, layout: LayoutHint) -> Result<Expr> {
        let start = self.parser.span().start;
        let elem = match expected {
            Some(Ty::Table { elem, .. }) => Some(elem.as_ref()),
            _ => None,
        };
        let kind = match self.parser.peek() {
            "for" | "sum" | "closed_sum" => {
                let op = self.parser.take()?;
                let (var, names, domain) = self.parser.pattern()?;
                let dom = self.pattern_dom(&names, &domain)?;
                self.parser.expect("=>")?;
                let saved = (self.locals.clone(), self.coords.clone());
                self.bind(&var, &names, &dom);
                let body = Box::new(self.value(if op == "for" { elem } else { expected })?);
                (self.locals, self.coords) = saved;
                match op.as_str() {
                    "for" => ExprKind::TableFor {
                        var,
                        dom,
                        body,
                        layout,
                    },
                    "sum" => ExprKind::Sum { var, dom, body },
                    _ => ExprKind::ClosedSum { var, dom, body },
                }
            }
            _ => {
                let n = self.parser.expr(0)?;
                return self.runtime_with_layout(&n, expected, layout);
            }
        };
        Ok(Expr::with_span(kind, self.parser.since(start)))
    }
    fn nested_block(&mut self, pos: usize, expected: Option<&Ty>) -> Result<Expr> {
        let saved = self.parser.seek(pos);
        let body = self.block(expected)?;
        self.parser.expect("}")?;
        self.parser.seek(saved);
        Ok(body)
    }
    fn dom_lattice(&self, d: &DomExpr) -> LatticeId {
        match d {
            DomExpr::Ref { id, .. } => self.program.dom(*id).lattice,
            DomExpr::PolyAtLattice { lattice, .. }
            | DomExpr::Empty(lattice)
            | DomExpr::Universe(lattice) => *lattice,
            DomExpr::Intersect(a, _)
            | DomExpr::Union(a, _)
            | DomExpr::Subtract(a, _)
            | DomExpr::Translate { dom: a, .. } => self.dom_lattice(a),
        }
    }
    fn vector_ty(&self, space: SpaceId) -> Ty {
        Ty::VecR {
            space,
            dim: self.program.space(space).space.dim(),
        }
    }

    fn body_ty(&mut self, name: &str, ty: Ty, body: &Expr) -> Option<Ty> {
        let old = self.locals.insert(name.into(), ty);
        let result = self.expr_ty(body);
        if let Some(old) = old {
            self.locals.insert(name.into(), old);
        } else {
            self.locals.remove(name);
        }
        result
    }

    #[allow(clippy::too_many_lines)]
    fn expr_ty(&mut self, e: &Expr) -> Option<Ty> {
        match &e.kind {
            ExprKind::Let {
                name,
                ty,
                value,
                body,
            } => {
                let ty = ty.clone().or_else(|| self.expr_ty(value))?;
                self.body_ty(name, ty, body)
            }
            ExprKind::FacetSum {
                facet_poly,
                normal_var,
                body,
                ..
            } => {
                let space = self.program.poly(*facet_poly).space;
                self.body_ty(normal_var, self.vector_ty(space), body)
            }
            ExprKind::RecTable {
                dom,
                elem_ty,
                layout,
                ..
            } => Some(Ty::Table {
                dom: (**dom).clone(),
                elem: elem_ty.clone(),
                layout: layout.clone(),
            }),
            ExprKind::Var(n) => self.locals.get(n).cloned(),
            ExprKind::IntLit(_)
            | ExprKind::ParamRef(_)
            | ExprKind::LatticeCoord { .. }
            | ExprKind::PolyDim(_)
            | ExprKind::Card(_) => Some(Ty::Int),
            ExprKind::FloatLit(_)
            | ExprKind::HausdorffVol(_)
            | ExprKind::Vol(_)
            | ExprKind::LatticeDet(_) => Some(Ty::Float),
            ExprKind::ComplexLit(_)
            | ExprKind::HausdorffFourierEval { .. }
            | ExprKind::FourierEval { .. }
            | ExprKind::BandlimitedEval { .. } => Some(Ty::Complex),
            ExprKind::BoolLit(_) => Some(Ty::Bool),
            ExprKind::IndexToVecR(n) => {
                if let Some(Ty::Index(d)) = self.locals.get(n) {
                    let l = self.program.lattice(self.dom_lattice(d));
                    Some(Ty::VecR {
                        space: l.space,
                        dim: l.lattice.dim(),
                    })
                } else {
                    None
                }
            }
            ExprKind::VecLit { space, elements } => Some(Ty::VecR {
                space: *space,
                dim: elements.len(),
            }),
            ExprKind::Index { table, .. } => match self.expr_ty(table)? {
                Ty::Table { elem, .. } => Some(*elem),
                _ => None,
            },
            ExprKind::Unary(op, a) => match op {
                UnaryOp::IntToFloat | UnaryOp::Re | UnaryOp::Im | UnaryOp::Norm => Some(Ty::Float),
                UnaryOp::FloatToComplex | UnaryOp::ExpI => Some(Ty::Complex),
                _ => self.expr_ty(a),
            },
            ExprKind::Binary(op, a, b) => {
                if *op == BinaryOp::Dot {
                    Some(Ty::Float)
                } else if matches!(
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
                    Some(Ty::Bool)
                } else if *op == BinaryOp::VecScale {
                    self.expr_ty(b)
                } else {
                    let a = self.expr_ty(a)?;
                    let b = self.expr_ty(b)?;
                    if a == Ty::Complex || b == Ty::Complex {
                        Some(Ty::Complex)
                    } else if a == Ty::Float || b == Ty::Float {
                        Some(Ty::Float)
                    } else {
                        Some(a)
                    }
                }
            }
            ExprKind::If { then_br, .. } => self.expr_ty(then_br),
            ExprKind::Sum { body, .. } | ExprKind::ClosedSum { body, .. } => self.expr_ty(body),
            ExprKind::TableMatch {
                dom, arms, layout, ..
            } => Some(Ty::Table {
                dom: dom.clone(),
                elem: Box::new(self.expr_ty(&arms.first()?.1)?),
                layout: layout.clone(),
            }),
            ExprKind::BandlimitedMulResample {
                lhs,
                rhs,
                out_lattice,
            } => {
                let Ty::Bandlimited {
                    poly: lhs, window, ..
                } = self.expr_ty(lhs)?
                else {
                    return None;
                };
                let Ty::Bandlimited {
                    poly: rhs,
                    window: other,
                    ..
                } = self.expr_ty(rhs)?
                else {
                    return None;
                };
                Some(Ty::Bandlimited {
                    poly: PolyExpr::MinkowskiSum(Box::new(lhs), Box::new(rhs)),
                    lattice: *out_lattice,
                    window: if window == other {
                        window
                    } else {
                        PolyExpr::Intersect(Box::new(window), Box::new(other))
                    },
                })
            }
            ExprKind::TableFor {
                dom, body, layout, ..
            } => Some(Ty::Table {
                dom: dom.clone(),
                elem: Box::new(self.expr_ty(body)?),
                layout: layout.clone(),
            }),
            ExprKind::Tuple(items) => Some(Ty::Tuple(
                items
                    .iter()
                    .map(|item| self.expr_ty(item))
                    .collect::<Option<_>>()?,
            )),
            ExprKind::TupleField(tuple, axis) => match self.expr_ty(tuple)? {
                Ty::Tuple(items) => items.get(*axis).cloned(),
                _ => None,
            },
            ExprKind::Call { func, .. } => self.program.function(func).map(|f| f.ret_ty.clone()),
            ExprKind::BandlimitedSamples(field) => match self.expr_ty(field)? {
                Ty::Bandlimited {
                    lattice, window, ..
                } => Some(Ty::Table {
                    dom: DomExpr::PolyAtLattice {
                        poly: window,
                        lattice,
                    },
                    elem: Box::new(Ty::Complex),
                    layout: LayoutHint::Affine,
                }),
                _ => None,
            },
            ExprKind::BandlimitedMake {
                poly,
                lattice,
                window,
                ..
            } => Some(Ty::Bandlimited {
                poly: poly.clone(),
                lattice: *lattice,
                window: window.clone(),
            }),
        }
    }
    fn promote(&self, e: Expr) -> Expr {
        if let ExprKind::Var(n) = &e.kind
            && matches!(self.locals.get(n), Some(Ty::Index(_)))
        {
            return Expr::with_span(ExprKind::IndexToVecR(n.clone()), e.span);
        }
        e
    }
    // Expand each component of a vector-valued affine expression. Ambient
    // index coordinates use a synthetic name that cannot occur in the lexer.
    fn index_component(&self, node: &Node, row: usize, dim: usize) -> Result<Node> {
        let kind = match &node.kind {
            Kind::Atom(name) if matches!(self.locals.get(name), Some(Ty::Index(_))) => {
                let Ty::Index(dom) = &self.locals[name] else {
                    unreachable!()
                };
                if self.program.lattice(self.dom_lattice(dom)).lattice.dim() != dim {
                    return Err(node.error("index dimension mismatch"));
                }
                Kind::Atom(format!("{name}@{row}"))
            }
            Kind::List(items) => {
                if items.len() != dim {
                    return Err(node.error("index dimension mismatch"));
                }
                return Ok(items[row].clone());
            }
            Kind::Binary(op, lhs, rhs) if op == "+" || op == "-" => Kind::Binary(
                op.clone(),
                Box::new(self.index_component(lhs, row, dim)?),
                Box::new(self.index_component(rhs, row, dim)?),
            ),
            Kind::Binary(op, lhs, rhs) if op == "*" => {
                let (factor, vector) = if constant(lhs).is_ok() {
                    (lhs, rhs)
                } else {
                    (rhs, lhs)
                };
                constant(factor)?;
                Kind::Binary(
                    op.clone(),
                    factor.clone(),
                    Box::new(self.index_component(vector, row, dim)?),
                )
            }
            Kind::Unary(op, item) if op == "-" => {
                Kind::Unary(op.clone(), Box::new(self.index_component(item, row, dim)?))
            }
            _ if dim == 1 => return Ok(node.clone()),
            _ => return Err(node.error("expected affine index vector")),
        };
        Ok(Node {
            kind,
            span: node.span,
        })
    }
    fn index(&self, args: &[Node], target_lattice: &Lattice, span: Span) -> Result<IndexExpr> {
        let dim = target_lattice.dim();
        let mut component_mode = args.len() > 1;
        let mut index = IndexExpr::constant(RatVec::zeros(dim));
        index.span = span;
        let components = if let [arg] = args {
            if dim == 1
                && !matches!(arg.kind, Kind::List(_) | Kind::Binary(..) | Kind::Unary(..))
                && !arg
                    .atom()
                    .is_some_and(|name| matches!(self.locals.get(name), Some(Ty::Index(_))))
            {
                args.to_vec()
            } else {
                (0..dim)
                    .map(|row| self.index_component(arg, row, dim))
                    .collect::<Result<Vec<_>>>()?
            }
        } else {
            if args.len() != dim {
                return Err(SyntaxError {
                    span,
                    message: "index dimension mismatch".into(),
                });
            }
            args.to_vec()
        };
        let mut offset = vec![Rat::zero(); dim];
        let mut vars: BTreeMap<String, RatMat> = BTreeMap::new();
        let mut params: BTreeMap<String, Vec<Rat>> = BTreeMap::new();
        for (row, arg) in components.iter().enumerate() {
            let (terms, c) = affine(arg)?;
            offset[row] = c;
            for (name, coef) in terms {
                let coordinate = self
                    .coords
                    .get(&name)
                    .map(|(var, axis)| (var.as_str(), *axis, false))
                    .or_else(|| {
                        name.split_once('.')
                            .and_then(|(var, axis)| Some((var, axis.parse().ok()?, false)))
                    })
                    .or_else(|| {
                        name.split_once('@')
                            .and_then(|(var, axis)| Some((var, axis.parse().ok()?, true)))
                    });
                if let Some((var, axis, ambient)) = coordinate {
                    let Some(Ty::Index(d)) = self.locals.get(var) else {
                        return Err(arg.error("unknown index"));
                    };
                    let lattice = &self.program.lattice(self.dom_lattice(d)).lattice;
                    if axis >= lattice.dim() {
                        return Err(arg.error("coordinate axis out of range"));
                    }
                    let m = vars
                        .entry(var.to_owned())
                        .or_insert_with(|| RatMat::zeros(dim, lattice.dim()));
                    if ambient {
                        m.set(row, axis, m.get(row, axis) + &coef);
                    } else {
                        component_mode |= dim == 1;
                        for col in 0..lattice.dim() {
                            m.set(
                                row,
                                col,
                                m.get(row, col) + &(&coef * lattice.basis_inv().get(axis, col)),
                            );
                        }
                    }
                } else if self.params.iter().any(|p| p.name == name) {
                    params.entry(name).or_insert_with(|| vec![Rat::zero(); dim])[row] = coef;
                } else {
                    return Err(arg.error(format!("unknown affine index variable {name}")));
                }
            }
        }
        index.offset = RatVec::new(offset);
        index.var_terms = vars.into_iter().collect();
        index.param_terms = params
            .into_iter()
            .map(|(n, v)| (n, RatVec::new(v)))
            .collect();
        // Component expressions produce target lattice coordinates. The IR stores ambient points.
        if component_mode {
            let basis = target_lattice.basis();
            let error = |e: poly_geom::GeomError| SyntaxError {
                span,
                message: e.to_string(),
            };
            for (_, m) in &mut index.var_terms {
                *m = basis.mul_mat(m).map_err(error)?;
            }
            for (_, v) in &mut index.param_terms {
                *v = basis.mul_vec(v).map_err(error)?;
            }
            index.offset = basis.mul_vec(&index.offset).map_err(error)?;
        }
        Ok(index)
    }
    fn runtime(&mut self, n: &Node, expected: Option<&Ty>) -> Result<Expr> {
        self.runtime_with_layout(n, expected, LayoutHint::Affine)
    }
    #[allow(clippy::too_many_lines)]
    fn runtime_with_layout(
        &mut self,
        n: &Node,
        expected: Option<&Ty>,
        layout: LayoutHint,
    ) -> Result<Expr> {
        let kind = match &n.kind {
            Kind::Atom(s) => {
                if let Some((var, axis)) = self.coords.get(s) {
                    ExprKind::LatticeCoord {
                        var: var.clone(),
                        axis: *axis,
                    }
                } else if self.locals.contains_key(s) {
                    ExprKind::Var(s.clone())
                } else if self.poly_locals.contains_key(s) {
                    return Err(n.error("expected a runtime value, found a facet polytope"));
                } else if self.params.iter().any(|p| p.name == *s) {
                    ExprKind::ParamRef(s.clone())
                } else if s == "true" || s == "false" {
                    ExprKind::BoolLit(s == "true")
                } else if s == "pi" {
                    ExprKind::FloatLit(std::f64::consts::PI)
                } else if s == "i" {
                    ExprKind::ComplexLit(Complex::new(0., 1.))
                } else if let Some(im) = s.strip_suffix('i').and_then(|x| x.parse::<f64>().ok()) {
                    ExprKind::ComplexLit(Complex::new(0., im))
                } else if let Ok(i) = s.parse::<i64>() {
                    if expected == Some(&Ty::Float) {
                        ExprKind::FloatLit(i as f64)
                    } else {
                        ExprKind::IntLit(i)
                    }
                } else if let Ok(f) = s.parse::<f64>() {
                    ExprKind::FloatLit(f)
                } else if s.starts_with(|c: char| c.is_ascii_digit()) {
                    return Err(n.error("invalid numeric literal"));
                } else {
                    ExprKind::Var(s.clone())
                }
            }
            Kind::Unary(op, a) => ExprKind::Unary(
                if op == "-" {
                    UnaryOp::Neg
                } else {
                    UnaryOp::Not
                },
                Box::new(self.runtime(a, expected)?),
            ),
            Kind::Binary(op, a, b) => {
                let scalar_expected = expected.filter(|t| matches!(t, Ty::Float | Ty::Complex));
                let lhs = self.runtime(
                    a,
                    expected
                        .filter(|t| matches!(t, Ty::VecR { .. }))
                        .or(scalar_expected),
                )?;
                let mut a = self.promote(lhs);
                let lhs_ty = self.expr_ty(&a);
                let rhs = self.runtime(
                    b,
                    lhs_ty
                        .as_ref()
                        .filter(|t| matches!(t, Ty::VecR { .. }))
                        .or(scalar_expected),
                )?;
                let mut b = self.promote(rhs);
                let at = self.expr_ty(&a);
                let bt = self.expr_ty(&b);
                if at == Some(Ty::Int) && bt == Some(Ty::Float) {
                    a = Expr::unary(UnaryOp::IntToFloat, a);
                }
                if bt == Some(Ty::Int) && at == Some(Ty::Float) {
                    b = Expr::unary(UnaryOp::IntToFloat, b);
                }
                let op = match op.as_str() {
                    "+" if matches!(at, Some(Ty::VecR { .. })) => BinaryOp::VecAdd,
                    "-" if matches!(at, Some(Ty::VecR { .. })) => BinaryOp::VecSub,
                    "*" if matches!(bt, Some(Ty::VecR { .. })) => {
                        if at == Some(Ty::Int) {
                            a = Expr::unary(UnaryOp::IntToFloat, a);
                        }
                        BinaryOp::VecScale
                    }
                    "+" => BinaryOp::Add,
                    "-" => BinaryOp::Sub,
                    "*" => BinaryOp::Mul,
                    "/" => BinaryOp::Div,
                    "%" => BinaryOp::Mod,
                    "==" => BinaryOp::Eq,
                    "!=" => BinaryOp::Ne,
                    "<" => BinaryOp::Lt,
                    "<=" => BinaryOp::Le,
                    ">" => BinaryOp::Gt,
                    ">=" => BinaryOp::Ge,
                    "and" => BinaryOp::And,
                    "or" => BinaryOp::Or,
                    _ => return Err(n.error("invalid runtime operator")),
                };
                ExprKind::Binary(op, Box::new(a), Box::new(b))
            }
            Kind::List(items) => {
                let space = if let Some(Ty::VecR { space, .. }) = expected {
                    *space
                } else {
                    self.space_id(AmbientSpace::euclidean(items.len()))
                };
                ExprKind::VecLit {
                    space,
                    elements: items
                        .iter()
                        .map(|a| self.runtime(a, Some(&Ty::Float)))
                        .collect::<Result<_>>()?,
                }
            }
            Kind::Tuple(items) => ExprKind::Tuple(
                items
                    .iter()
                    .map(|a| self.runtime(a, None))
                    .collect::<Result<_>>()?,
            ),
            Kind::Field(base, axis) => {
                let axis = axis
                    .parse::<usize>()
                    .map_err(|_| n.error("expected tuple field"))?;
                if let Some(var) = base
                    .atom()
                    .filter(|v| matches!(self.locals.get(*v), Some(Ty::Index(_))))
                {
                    ExprKind::LatticeCoord {
                        var: var.into(),
                        axis,
                    }
                } else {
                    ExprKind::TupleField(Box::new(self.runtime(base, None)?), axis)
                }
            }
            Kind::Index(base, args) => {
                let table = self.runtime(base, None)?;
                if let Some(Ty::Index(_)) = self.expr_ty(&table) {
                    let [axis] = args.as_slice() else {
                        return Err(n.error("expected coordinate axis"));
                    };
                    ExprKind::LatticeCoord {
                        var: base
                            .atom()
                            .ok_or_else(|| n.error("expected index variable"))?
                            .into(),
                        axis: usize::try_from(integer(&constant(axis)?, axis)?)
                            .map_err(|_| axis.error("invalid axis"))?,
                    }
                } else {
                    let Some(Ty::Table { dom, .. }) = self.expr_ty(&table) else {
                        return Err(n.error("expected table"));
                    };
                    let target_lattice = &self.program.lattice(self.dom_lattice(&dom)).lattice;
                    ExprKind::Index {
                        table: Box::new(table),
                        index: self.index(args, target_lattice, n.span)?,
                    }
                }
            }
            Kind::Call(base, args) => return self.runtime_call(n, base, args),
            Kind::FacetSum(facet, normal, source, body) => {
                let (space, poly) = self.poly(source)?;
                let name = format!(
                    "__facet_{}_{}_{facet}",
                    self.program.polys.len(),
                    n.span.start
                );
                let facet_poly = self
                    .program
                    .add_poly(name, space, vec![], PolyExpr::Empty(space));
                let saved = (
                    self.locals.clone(),
                    self.coords.clone(),
                    self.poly_locals.clone(),
                );
                self.coords.remove(facet);
                self.coords.remove(normal);
                self.locals.remove(facet);
                self.poly_locals.remove(normal);
                self.poly_locals.insert(facet.clone(), (space, facet_poly));
                self.locals.insert(normal.clone(), self.vector_ty(space));
                let body = self.runtime(body, expected);
                (self.locals, self.coords, self.poly_locals) = saved;
                ExprKind::FacetSum {
                    poly,
                    facet_poly,
                    normal_var: normal.clone(),
                    body: Box::new(body?),
                }
            }
            Kind::Comprehension(op, var, names, domain, body) => {
                let dom = self.pattern_dom(names, domain)?;
                let var = var.clone();
                let saved = (self.locals.clone(), self.coords.clone());
                self.bind(&var, names, &dom);
                let body = Box::new(self.runtime(
                    body,
                    match expected {
                        Some(Ty::Table { elem, .. }) => Some(elem),
                        _ => expected,
                    },
                )?);
                (self.locals, self.coords) = saved;
                match op.as_str() {
                    "for" => ExprKind::TableFor {
                        var,
                        dom,
                        body,
                        layout,
                    },
                    "sum" => ExprKind::Sum { var, dom, body },
                    _ => ExprKind::ClosedSum { var, dom, body },
                }
            }
            Kind::Block(pos) => return self.nested_block(*pos, expected),
            Kind::If(cond, yes, no) => ExprKind::If {
                cond: Box::new(self.runtime(cond, Some(&Ty::Bool))?),
                then_br: Box::new(self.nested_block(*yes, expected)?),
                else_br: Box::new(self.nested_block(*no, expected)?),
            },
            Kind::Match(var, names, domain, pos) => {
                let dom = self.pattern_dom(names, domain)?;
                let elem = match expected {
                    Some(Ty::Table { elem, .. }) => Some(elem.as_ref()),
                    _ => None,
                };
                let saved = self.parser.seek(*pos);
                let arms = self.match_arms(var, names, &dom, elem)?;
                self.parser.seek(saved);
                ExprKind::TableMatch {
                    var: var.clone(),
                    dom,
                    arms,
                    layout,
                }
            }
            Kind::Set(..) => return Err(n.error("unexpected set in scalar expression")),
        };
        let mut e = Expr::with_span(kind, n.span);
        if expected == Some(&Ty::Float) && self.expr_ty(&e) == Some(Ty::Int) {
            e = Expr::with_span(ExprKind::Unary(UnaryOp::IntToFloat, Box::new(e)), n.span);
        }
        Ok(e)
    }
    fn fourier_eval(
        &mut self,
        (space, poly, inverse, hausdorff): Kernel,
        arg: &Node,
    ) -> Result<ExprKind> {
        let arg = self.runtime(arg, Some(&self.vector_ty(space)))?;
        let arg = Box::new(self.promote(arg));
        Ok(if hausdorff {
            ExprKind::HausdorffFourierEval { poly, arg, inverse }
        } else {
            ExprKind::FourierEval { poly, arg, inverse }
        })
    }

    #[allow(clippy::many_single_char_names)]
    #[allow(clippy::too_many_lines)]
    fn runtime_call(&mut self, n: &Node, base: &Node, args: &[Node]) -> Result<Expr> {
        if let Kind::Call(_, _) = &base.kind
            && let Ok((name, [p])) = call(base)
            && let Some((inverse, hausdorff)) = fourier_flags(name)
        {
            let [arg] = args else {
                return Err(n.error("expected Fourier argument"));
            };
            let (s, poly) = self.poly(p)?;
            let kind = self.fourier_eval((s, poly, inverse, hausdorff), arg)?;
            return Ok(Expr::with_span(kind, n.span));
        }
        if let Kind::Field(receiver, method) = &base.kind {
            let mut all = vec![receiver.as_ref().clone()];
            all.extend_from_slice(args);
            let base = Node {
                kind: Kind::Atom(method.clone()),
                span: base.span,
            };
            return self.runtime_call(n, &base, &all);
        }
        let (name, param_args) = reference(base)?;
        let kind = match (name, args) {
            ("card", [a]) => ExprKind::Card(self.dom(a)?.1),
            ("dim", [a]) => ExprKind::PolyDim(self.poly(a)?.1),
            ("hausdorff_vol", [a]) => ExprKind::HausdorffVol(self.poly(a)?.1),
            ("vol", [a]) => ExprKind::Vol(self.poly(a)?.1),
            ("det", [a]) => ExprKind::LatticeDet(self.lattice(a)?),
            ("bandlimited", [p, l, w, s]) => ExprKind::BandlimitedMake {
                poly: self.poly(p)?.1,
                lattice: self.lattice(l)?,
                window: self.poly(w)?.1,
                samples: Box::new(self.runtime(s, None)?),
            },
            ("eval", [f, p]) => {
                let field = self.runtime(f, None)?;
                let point_ty = if let Some(Ty::Bandlimited { lattice, .. }) = self.expr_ty(&field) {
                    let l = self.program.lattice(lattice);
                    Some(Ty::VecR {
                        space: l.space,
                        dim: l.lattice.dim(),
                    })
                } else {
                    None
                };
                let point = self.runtime(p, point_ty.as_ref())?;
                ExprKind::BandlimitedEval {
                    field: Box::new(field),
                    point: Box::new(self.promote(point)),
                }
            }
            ("samples", [f]) => ExprKind::BandlimitedSamples(Box::new(self.runtime(f, None)?)),
            ("mul_onto", [a, b, l]) => ExprKind::BandlimitedMulResample {
                lhs: Box::new(self.runtime(a, None)?),
                rhs: Box::new(self.runtime(b, None)?),
                out_lattice: self.lattice(l)?,
            },
            ("dot", [a, b]) => {
                let (a, b) = if matches!(a.kind, Kind::List(_)) && !matches!(b.kind, Kind::List(_))
                {
                    let rhs = self.runtime(b, None)?;
                    let rhs = self.promote(rhs);
                    let ty = self.expr_ty(&rhs);
                    (self.runtime(a, ty.as_ref())?, rhs)
                } else {
                    let lhs = self.runtime(a, None)?;
                    let lhs = self.promote(lhs);
                    let ty = self.expr_ty(&lhs);
                    (lhs, self.runtime(b, ty.as_ref())?)
                };
                ExprKind::Binary(
                    BinaryOp::Dot,
                    Box::new(self.promote(a)),
                    Box::new(self.promote(b)),
                )
            }
            ("vec", [a]) => {
                let e = self.runtime(a, None)?;
                return Ok(self.promote(e));
            }
            ("complex", [a, b]) => {
                let re = self.runtime(a, Some(&Ty::Float))?;
                let im = self.runtime(b, Some(&Ty::Float))?;
                ExprKind::Binary(
                    BinaryOp::Add,
                    Box::new(Expr::unary(UnaryOp::FloatToComplex, re)),
                    Box::new(Expr::binary(
                        BinaryOp::Mul,
                        Expr::complex(Complex::new(0., 1.)),
                        Expr::unary(UnaryOp::FloatToComplex, im),
                    )),
                )
            }
            (name, [a])
                if matches!(
                    name,
                    "exp"
                        | "exp_i"
                        | "sin"
                        | "cos"
                        | "sqrt"
                        | "conj"
                        | "re"
                        | "im"
                        | "norm"
                        | "float"
                        | "complex"
                ) =>
            {
                let mut op = match name {
                    "exp" => UnaryOp::Exp,
                    "exp_i" => UnaryOp::ExpI,
                    "sin" => UnaryOp::Sin,
                    "cos" => UnaryOp::Cos,
                    "sqrt" => UnaryOp::Sqrt,
                    "conj" => UnaryOp::Conj,
                    "re" => UnaryOp::Re,
                    "im" => UnaryOp::Im,
                    "norm" => UnaryOp::Norm,
                    "float" => UnaryOp::IntToFloat,
                    _ => UnaryOp::FloatToComplex,
                };
                let phase = if name == "exp"
                    && !self.locals.contains_key("i")
                    && !self.poly_locals.contains_key("i")
                    && !self.coords.contains_key("i")
                    && !self.params.iter().any(|p| p.name == "i")
                {
                    strip_i(a)
                } else {
                    None
                };
                let a = if let Some(phase) = phase {
                    let angle = self.runtime(&phase, Some(&Ty::Float))?;
                    if self.expr_ty(&angle) == Some(Ty::Float) {
                        op = UnaryOp::ExpI;
                        angle
                    } else {
                        self.runtime(a, None)?
                    }
                } else {
                    self.runtime(
                        a,
                        if matches!(op, UnaryOp::ExpI | UnaryOp::FloatToComplex) {
                            Some(&Ty::Float)
                        } else {
                            None
                        },
                    )?
                };
                ExprKind::Unary(op, Box::new(a))
            }
            (name, [arg]) if self.kernels.contains_key(name) => {
                self.fourier_eval(self.kernels[name].clone(), arg)?
            }
            _ => ExprKind::Call {
                func: name.into(),
                param_args,
                args: args
                    .iter()
                    .map(|a| self.runtime(a, None))
                    .collect::<Result<_>>()?,
            },
        };
        Ok(Expr::with_span(kind, n.span))
    }
}
fn strip_i(n: &Node) -> Option<Node> {
    if n.atom() == Some("i") {
        return Some(Node {
            span: n.span,
            kind: Kind::Atom("1.0".into()),
        });
    }
    if let Kind::Binary(op, a, b) = &n.kind
        && op == "*"
    {
        if a.atom() == Some("i") {
            return Some(b.as_ref().clone());
        }
        if b.atom() == Some("i") {
            return Some(a.as_ref().clone());
        }
        if let Some(a) = strip_i(a) {
            return Some(Node {
                span: n.span,
                kind: Kind::Binary(op.clone(), Box::new(a), b.clone()),
            });
        }
        if let Some(b) = strip_i(b) {
            return Some(Node {
                span: n.span,
                kind: Kind::Binary(op.clone(), a.clone(), Box::new(b)),
            });
        }
    }
    None
}
fn constraint_text(n: &Node) -> Result<String> {
    match &n.kind {
        Kind::Atom(s) => Ok(s.clone()),
        Kind::Unary(op, a) => Ok(format!("{op}{}", constraint_text(a)?)),
        Kind::Binary(op, a, b) => Ok(format!(
            "({} {} {})",
            constraint_text(a)?,
            if op == "==" { "=" } else { op },
            constraint_text(b)?
        )),
        _ => Err(n.error("invalid congruence constraint")),
    }
}
