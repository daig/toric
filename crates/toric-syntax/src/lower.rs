mod bindings;
mod boxes;
mod morphisms;
mod scalars;
use crate::SyntaxError;
use crate::parser::{Kind, Node, Parser, Result};
use morphisms::{FiberBindings, FiberScope};
use std::collections::{BTreeMap, HashMap};
use toric_geom::{
    AmbientSpace, Complex, ConstraintRel, Lattice, ParamHalfSpace, Rat, RatMat, RatVec,
};
use toric_ir::{
    AffExpr, ArgDecl, BinaryOp, CosetDef, CosetId, DomDef, DomExpr, DomId, ExplainTarget, Expr,
    ExprKind, FuncDef, GeoPredicate, IndexExpr, LatticeDef, LatticeId, LatticeInvariantOp,
    LayoutHint, ParamAff, ParamConstraint, ParamDecl, ParamStaticAssert, PolyDef, PolyExpr, PolyId,
    PresburgerExpr, PresburgerPred, Program, ScheduleHint, SpaceDef, SpaceId, Span, Ty, UnaryOp,
};

pub(crate) fn parse(
    parser: Parser,
    errors: Vec<SyntaxError>,
    program: &mut Program,
    mut import: impl FnMut(&mut Program, String, Span) -> Result<()>,
) -> Vec<SyntaxError> {
    let mut lower = Lower {
        serial: 0,
        reserved: parser.reserved_names(),
        function_names: parser.function_names(),
        parser,
        errors,
        program: std::mem::take(program),
        params: Vec::new(),
        locals: Locals::default(),
        fiber_scopes: Vec::new(),
        pending_fiber_bindings: None,
        coset_sum_vars: BTreeMap::new(),
        coords: BTreeMap::new(),
        poly_locals: BTreeMap::new(),
        aff_locals: BTreeMap::new(),
        kernels: BTreeMap::new(),
    };
    while !lower.parser.peek().is_empty() {
        let start = lower.parser.pos();
        let result = if lower.parser.peek() == "import" {
            lower
                .import_path()
                .and_then(|(path, span)| import(&mut lower.program, path, span))
        } else {
            lower.declaration()
        };
        if let Err(err) = result {
            lower.errors.push(err);
            lower.params.clear();
            lower.clear_locals();
            lower.parser.synchronize(start, true);
        }
    }
    *program = lower.program;
    lower.errors
}

struct Lower {
    serial: usize,
    reserved: std::collections::BTreeSet<String>,
    function_names: std::collections::BTreeSet<String>,
    errors: Vec<SyntaxError>,
    parser: Parser,
    program: Program,
    params: Vec<ParamDecl>,
    locals: Locals,
    fiber_scopes: Vec<FiberScope>,
    pending_fiber_bindings: Option<FiberBindings>,
    coset_sum_vars: BTreeMap<String, CosetId>,
    coords: BTreeMap<String, (String, usize)>,
    poly_locals: BTreeMap<String, (SpaceId, PolyId)>,
    aff_locals: BTreeMap<String, AffExpr>,
    kernels: BTreeMap<String, Kernel>,
}

// Keep aliases in the same snapshot as types, including for destructuring lets.
#[derive(Clone, Default)]
struct Locals {
    types: BTreeMap<String, Ty>,
    views: HashMap<String, (String, AffExpr)>,
    renames: BTreeMap<String, String>,
}

impl Locals {
    fn ir_name<'a>(&'a self, name: &'a str) -> &'a str {
        self.renames.get(name).map_or(name, String::as_str)
    }

    fn get(&self, name: &str) -> Option<&Ty> {
        self.types.get(self.ir_name(name))
    }

    fn contains_key(&self, name: &str) -> bool {
        self.get(name).is_some() || self.views.contains_key(name)
    }

    fn insert(&mut self, name: String, ty: Ty) {
        self.views.remove(&name);
        let name = self.renames.get(&name).cloned().unwrap_or(name);
        self.types.insert(name, ty);
    }

    fn remove(&mut self, name: &str) {
        self.views.remove(name);
        self.renames.remove(name);
        self.types.remove(name);
    }
}

// Space, polytope, inverse transform, Hausdorff measure.
type Kernel = (SpaceId, PolyExpr, bool, bool);

fn band_sum(lhs: Ty, rhs: Ty) -> Option<Ty> {
    let Ty::Bandlimited {
        poly,
        lattice,
        window,
    } = lhs
    else {
        return None;
    };
    let Ty::Bandlimited {
        poly: other,
        window: other_window,
        ..
    } = rhs
    else {
        return None;
    };
    Some(Ty::Bandlimited {
        poly: if poly == other {
            poly
        } else {
            PolyExpr::Union(Box::new(poly), Box::new(other))
        },
        lattice,
        window: if window == other_window {
            window
        } else {
            PolyExpr::Intersect(Box::new(window), Box::new(other_window))
        },
    })
}

fn lattice_invariant(name: &str) -> Option<LatticeInvariantOp> {
    Some(match name {
        "min_norm_sq" => LatticeInvariantOp::MinNormSq,
        "lambda1" => LatticeInvariantOp::Lambda1,
        "packing_radius" => LatticeInvariantOp::PackingRadius,
        "kissing_number" => LatticeInvariantOp::KissingNumber,
        "packing_density" => LatticeInvariantOp::PackingDensity,
        _ => return None,
    })
}

fn fourier_flags(name: &str) -> Option<(bool, bool)> {
    match name {
        "fourier" => Some((false, false)),
        "inv_fourier" => Some((true, false)),
        "hausdorff_fourier" => Some((false, true)),
        "inv_hausdorff_fourier" => Some((true, true)),
        _ => None,
    }
}

fn representative(n: &Node) -> Option<&str> {
    if let Kind::Call(base, args) = &n.kind
        && args.is_empty()
        && let Kind::Field(recv, method) = &base.kind
        && matches!(method.as_str(), "offset" | "rep")
    {
        recv.atom()
    } else {
        n.atom()
    }
}
struct Presburger<'a> {
    names: &'a [String],
    params: &'a [String],
}
impl Presburger<'_> {
    fn expr(&self, n: &Node) -> Result<PresburgerExpr> {
        use PresburgerExpr as E;
        let child = |a| self.expr(a).map(Box::new);
        Ok(match &n.kind {
            Kind::Atom(name) => {
                if let Some(i) = self.names.iter().position(|x| x == name) {
                    E::Coord(i)
                } else if self.params.contains(name) {
                    E::Param(name.clone())
                } else {
                    E::Const(constant(n)?)
                }
            }
            Kind::Unary(op, a) if op == "-" => E::Neg(child(a)?),
            Kind::Binary(op, a, b) => match op.as_str() {
                "+" => E::Add(child(a)?, child(b)?),
                "-" => E::Sub(child(a)?, child(b)?),
                "*" => match (constant(a), constant(b)) {
                    (Ok(left), Ok(right)) => E::Const(left * right),
                    (Ok(c), _) => E::Scale(c, child(b)?),
                    (_, Ok(c)) => E::Scale(c, child(a)?),
                    _ => return Err(n.error("expected a constant factor")),
                },
                "/" | "%" => {
                    let divisor = constant(b)?;
                    if divisor.is_zero() {
                        return Err(b.error("zero divisor"));
                    }
                    if op == "%" {
                        E::Mod(child(a)?, integer(&divisor, b)?)
                    } else if let Ok(c) = constant(a) {
                        E::Const(c / divisor)
                    } else {
                        E::Div(child(a)?, integer(&divisor, b)?)
                    }
                }
                _ => return Err(n.error("invalid Presburger operator")),
            },
            _ => return Err(n.error("expected Presburger expression")),
        })
    }
    fn predicate(&self, n: &Node) -> Result<PresburgerPred> {
        use PresburgerPred as P;
        let child = |a| self.predicate(a).map(Box::new);
        if let Kind::Unary(op, a) = &n.kind
            && matches!(op.as_str(), "not" | "!")
        {
            return Ok(P::Not(child(a)?));
        }
        let Kind::Binary(op, a, b) = &n.kind else {
            return Err(n.error("expected comparison"));
        };
        if op == "and" {
            return Ok(P::And(child(a)?, child(b)?));
        }
        if op == "or" {
            return Ok(P::Or(child(a)?, child(b)?));
        }
        let chain = match &a.kind {
            Kind::Binary(prev, _, last)
                if matches!(prev.as_str(), "<" | "<=" | ">" | ">=" | "==" | "!=") =>
            {
                Some(last)
            }
            _ => None,
        };
        let lhs = self.expr(chain.unwrap_or(a))?;
        let rhs = self.expr(b)?;
        let cmp = if op == "!=" {
            P::NotEqual(lhs, rhs)
        } else {
            let rel = match op.as_str() {
                "<" => ConstraintRel::Lt,
                "<=" => ConstraintRel::Le,
                ">" => ConstraintRel::Gt,
                ">=" => ConstraintRel::Ge,
                "==" => ConstraintRel::Eq,
                _ => return Err(n.error("expected comparison")),
            };
            P::Compare { lhs, rel, rhs }
        };
        if chain.is_some() {
            Ok(P::And(child(a)?, Box::new(cmp)))
        } else {
            Ok(cmp)
        }
    }
}
fn coordinate_axis(field: &str) -> Option<usize> {
    match field {
        "x" => Some(0),
        "y" => Some(1),
        "z" => Some(2),
        "w" => Some(3),
        _ => field.parse().ok(),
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
            let axis = coordinate_axis(axis).ok_or_else(|| n.error("expected coordinate axis"))?;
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

const REC_ONLY: &str =
    "#[schedule(...)] and #[tile(...)] attributes are only valid on `rec` recurrence tables";

#[derive(Clone, Copy)]
enum AttributeSite {
    BlockItem,
    AfterLet,
    RecMatch,
    TypeOrValue,
}

#[derive(Default)]
struct Attributes {
    layout: Option<LayoutHint>,
    schedule: Option<ScheduleHint>,
    param: bool,
}

fn merge_schedules(
    first: Option<ScheduleHint>,
    second: Option<ScheduleHint>,
    span: Span,
) -> Result<Option<ScheduleHint>> {
    use ScheduleHint::{Morph, Tile};
    match (first, second) {
        (None, hint) | (hint, None) => Ok(hint),
        (Some(Morph { aff, tile: None }), Some(Tile(sizes)))
        | (Some(Tile(sizes)), Some(Morph { aff, tile: None })) => Ok(Some(Morph {
            aff,
            tile: Some(sizes),
        })),
        (Some(Tile(_)), _) | (_, Some(Tile(_))) => Err(SyntaxError {
            span,
            message: "duplicate tile attribute".into(),
        }),
        _ => Err(SyntaxError {
            span,
            message: "duplicate schedule attribute".into(),
        }),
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
        let geom = |e: toric_geom::GeomError| n.error(e.to_string());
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
        Ok(self.intern_lattice(l, n.atom()))
    }
    fn intern_lattice(&mut self, l: Lattice, name: Option<&str>) -> LatticeId {
        if let Some(i) = self.program.lattices.iter().position(|d| d.lattice == l) {
            return LatticeId(i);
        }
        let id = self.space_id(l.space().clone());
        self.program.add_lattice(
            name.map_or_else(
                || format!("__lattice_{}", self.program.lattices.len()),
                str::to_owned,
            ),
            id,
            l,
        )
    }
    fn named_coset(&self, name: &str) -> Option<CosetId> {
        if self.locals.contains_key(name)
            || self.coords.contains_key(name)
            || self.params.iter().any(|p| p.name == name)
        {
            return None;
        }
        self.program
            .cosets
            .iter()
            .position(|c| c.name == name)
            .map(CosetId)
    }
    fn coset_pair(&mut self, n: &Node) -> Result<(LatticeId, LatticeId)> {
        self.try_coset_pair(n)?
            .ok_or_else(|| n.error("expected lattice quotient or dual coset"))
    }
    fn try_coset_pair(&mut self, n: &Node) -> Result<Option<(LatticeId, LatticeId)>> {
        if let Kind::Binary(op, a, b) = &n.kind
            && op == "/"
        {
            return Ok(Some((self.lattice(a)?, self.lattice(b)?)));
        }
        if let Kind::Call(base, args) = &n.kind
            && args.is_empty()
            && let Kind::Field(recv, method) = &base.kind
            && method == "dual"
        {
            let Some(cid) = self.try_coset(recv)? else {
                return Ok(None);
            };
            let def = self.program.coset(cid);
            let dual = |id| {
                self.program
                    .lattice(id)
                    .lattice
                    .dual()
                    .map_err(|e| n.error(e.to_string()))
            };
            let sup = dual(def.sublattice)?;
            let sub = dual(def.superlattice)?;
            return Ok(Some((
                self.intern_lattice(sup, None),
                self.intern_lattice(sub, None),
            )));
        }
        Ok(None)
    }
    fn try_coset(&mut self, n: &Node) -> Result<Option<CosetId>> {
        if let Some(name) = n.atom() {
            return Ok(self.named_coset(name));
        }
        let Some((superlattice, sublattice)) = self.try_coset_pair(n)? else {
            return Ok(None);
        };
        if let Some(i) = self
            .program
            .cosets
            .iter()
            .position(|c| c.superlattice == superlattice && c.sublattice == sublattice)
        {
            return Ok(Some(CosetId(i)));
        }
        let i = self.program.cosets.len();
        self.program.cosets.push(CosetDef {
            name: format!("__coset_{i}"),
            superlattice,
            sublattice,
            span: n.span,
        });
        Ok(Some(CosetId(i)))
    }
    fn coset(&mut self, n: &Node) -> Result<CosetId> {
        self.try_coset(n)?
            .ok_or_else(|| n.error("expected coset quotient group"))
    }
    fn reference_args(
        &self,
        args: Vec<ParamAff>,
        params: &[ParamDecl],
        node: &Node,
    ) -> Result<Vec<ParamAff>> {
        if (node.atom().is_some()
            || matches!(&node.kind, Kind::Call(base,_) if base.atom().is_some()))
            && args.is_empty()
            && let Some(implicit) = self.implicit_args(params)
        {
            return Ok(implicit);
        }
        if args.len() != params.len() {
            return Err(node.error("incorrect parameter arity"));
        }
        Ok(args)
    }
    #[allow(clippy::many_single_char_names)]
    fn poly(&mut self, n: &Node) -> Result<(SpaceId, PolyExpr)> {
        if matches!(&n.kind, Kind::List(_))
            || matches!(&n.kind, Kind::Binary(op, _, _) if op == "in" || op == "^")
        {
            return self.box_literal(n);
        }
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
            Kind::Call(..) => self.poly_call(n),
            Kind::Binary(op, a, b) => self.poly_binary(n, op, a, b),
            _ => Err(n.error("expected polytope")),
        }
    }

    fn poly_call(&mut self, n: &Node) -> Result<(SpaceId, PolyExpr)> {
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
    #[allow(clippy::many_single_char_names)]
    fn poly_binary(
        &mut self,
        n: &Node,
        op: &str,
        a: &Node,
        b: &Node,
    ) -> Result<(SpaceId, PolyExpr)> {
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
        if matches!(op, "+" | "-") && matches!(b.kind, Kind::List(_)) {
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
        if matches!(op, "+" | "-")
            && let Some(var) = self.shift_var(b)
        {
            return Ok((
                s,
                PolyExpr::ShiftCoset {
                    poly: p,
                    var,
                    sign: if op == "-" { -1 } else { 1 },
                },
            ));
        }
        let (_, q) = self.poly(b)?;
        let q = Box::new(q);
        Ok((
            s,
            match op {
                "+" => PolyExpr::MinkowskiSum(p, q),
                "-" => PolyExpr::MinkowskiDiff(p, q),
                "&" => PolyExpr::Intersect(p, q),
                "|" => PolyExpr::Union(p, q),
                "\\" => PolyExpr::Subtract(p, q),
                _ => return Err(n.error("invalid polytope operator")),
            },
        ))
    }
    fn shift_var(&self, n: &Node) -> Option<String> {
        let name = representative(n)?;
        (self.coset_sum_vars.contains_key(name)
            && !self.coords.contains_key(name)
            && matches!(self.locals.get(name), Some(Ty::Coset(_))))
        .then(|| self.locals.ir_name(name).to_owned())
    }
    fn dom(&mut self, n: &Node) -> Result<(LatticeId, DomExpr)> {
        if let Kind::Call(base, args) = &n.kind
            && let Kind::Field(recv, method) = &base.kind
            && matches!(method.as_str(), "image" | "preimage" | "fiber")
        {
            return self.aff_domain(n, recv, method, args);
        }
        if let Kind::Set(names, target, pred) = &n.kind {
            let lattice = self.lattice(target)?;
            if names.len() != self.program.lattice(lattice).lattice.dim() {
                return Err(n.error("coordinate dimension mismatch"));
            }
            let param_names = self
                .params
                .iter()
                .map(|p| p.name.clone())
                .collect::<Vec<_>>();
            let pred = Presburger {
                names,
                params: &param_names,
            }
            .predicate(pred)?;
            return Ok((
                lattice,
                DomExpr::Presburger {
                    lattice,
                    param_names,
                    pred,
                },
            ));
        }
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
                let lattice = self.lattice(b)?;
                if let Ok((_, poly)) = self.poly(a) {
                    return Ok((lattice, DomExpr::PolyAtLattice { poly, lattice }));
                }
                return Ok((
                    lattice,
                    DomExpr::Sublattice {
                        dom: Box::new(self.dom(a)?.1),
                        sublattice: lattice,
                    },
                ));
            }
            let (l, d) = self.dom(a)?;
            let d = Box::new(d);
            if matches!(op.as_str(), "+" | "-") {
                if let Some(var) = self.shift_var(b) {
                    return Ok((
                        l,
                        DomExpr::ShiftCoset {
                            dom: d,
                            var,
                            sign: if op == "-" { -1 } else { 1 },
                        },
                    ));
                }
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
            ("injective", [f]) => Ok(GeoPredicate::AffInjective {
                aff: self.aff_expr(f)?,
                span,
            }),
            ("surjective", [f]) => Ok(GeoPredicate::AffSurjective {
                aff: self.aff_expr(f)?,
                span,
            }),
            ("bijective", [f]) => Ok(GeoPredicate::AffBijective {
                aff: self.aff_expr(f)?,
                span,
            }),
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
                    })
                    .or_else(|| {
                        self.program
                            .affs
                            .iter()
                            .find(|a| a.name == *name)
                            .map(|a| &a.params)
                    });
                if let Some(declarations) = declarations {
                    for param in declarations {
                        names.insert(param.name.clone(), node.span);
                    }
                }
            }
            Kind::Set(coords, _, pred) => {
                fn collect(node: &Node, coords: &[String], names: &mut BTreeMap<String, Span>) {
                    match &node.kind {
                        Kind::Atom(name) if !coords.contains(name) && constant(node).is_err() => {
                            names.insert(name.clone(), node.span);
                        }
                        Kind::Binary(_, lhs, rhs) => {
                            collect(lhs, coords, names);
                            collect(rhs, coords, names);
                        }
                        Kind::Unary(_, arg) => collect(arg, coords, names),
                        _ => {}
                    }
                }
                collect(pred, coords, names);
            }
            Kind::Index(_, args) => {
                for arg in args {
                    for (name, _) in param_aff(arg)?.terms {
                        names.insert(name, arg.span);
                    }
                }
            }
            Kind::Call(_, args) | Kind::List(args) | Kind::Tuple(args) => {
                if let Kind::Call(callee, _) = &node.kind {
                    self.assertion_params(callee, names)?;
                }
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
    fn clear_locals(&mut self) {
        self.coset_sum_vars.clear();
        self.locals = Locals::default();
        self.fiber_scopes.clear();
        self.pending_fiber_bindings = None;
        self.coords.clear();
        self.poly_locals.clear();
        self.aff_locals.clear();
        self.kernels.clear();
    }

    // Keep an expanded view referring to its original table if another
    // runtime binder reuses the table's name.
    fn binder_name(&mut self, name: &str) -> String {
        if self.locals.views.values().any(|(src, _)| src == name) {
            self.fresh("shadow")
        } else {
            name.into()
        }
    }

    // Shadow just the affected names. Promotions requested for other indices
    // while lowering this scope must remain visible to the enclosing binder.
    fn scoped<'a, T>(
        &mut self,
        names: impl IntoIterator<Item = (&'a str, &'a str)>,
        lower: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let mut saved = Vec::new();
        for (name, ir_name) in names {
            let rename = self.locals.renames.remove(name);
            if name != ir_name {
                self.locals.renames.insert(name.into(), ir_name.into());
            }
            let ty = self.locals.types.remove(ir_name);
            let view = self.locals.views.remove(name);
            let coord = self.coords.remove(name);
            let coset = self.coset_sum_vars.remove(name);
            let kernel = self.kernels.remove(name);
            let aff = self.aff_locals.remove(name);
            let poly = self.poly_locals.remove(name);
            saved.push(move |lower: &mut Self| {
                restore(&mut lower.locals.renames, name, rename);
                restore(&mut lower.locals.types, ir_name, ty);
                lower.locals.views.remove(name);
                if let Some(view) = view {
                    lower.locals.views.insert(name.into(), view);
                }
                restore(&mut lower.coords, name, coord);
                restore(&mut lower.coset_sum_vars, name, coset);
                restore(&mut lower.kernels, name, kernel);
                restore(&mut lower.aff_locals, name, aff);
                restore(&mut lower.poly_locals, name, poly);
            });
        }
        let result = lower(self);
        for restore_names in saved.into_iter().rev() {
            restore_names(self);
        }
        result
    }

    fn layout_hint(&mut self, hint: &Node) -> Result<LayoutHint> {
        Ok(match hint.atom() {
            Some("affine") => LayoutHint::Affine,
            Some("packed") => LayoutHint::Packed,
            _ => match call(hint)? {
                ("coset", [target]) => LayoutHint::Coset {
                    sublattice: if let Some(cid) = self.try_coset(target)? {
                        self.program.coset(cid).sublattice
                    } else {
                        self.lattice(target)?
                    },
                },
                ("custom", [m, v]) => LayoutHint::Custom {
                    matrix: matrix(m, false)?,
                    offset: vector(v)?,
                },
                ("custom", [aff]) => LayoutHint::CustomAff(Box::new(self.aff_expr(aff)?)),
                _ => return Err(hint.error("invalid layout")),
            },
        })
    }
    fn default_dom_layout(&self, dom: &DomExpr) -> LayoutHint {
        if let DomExpr::Ref { id, param_args } = dom {
            let def = self.program.dom(*id);
            def.default_layout
                .substitute_params(&def.params, param_args)
        } else {
            LayoutHint::Affine
        }
    }
    fn import_path(&mut self) -> Result<(String, Span)> {
        let start = self.parser.span().start;
        self.parser.take()?;
        let path = self.parser.string_literal()?;
        self.parser.expect(";")?;
        Ok((path, self.parser.since(start)))
    }

    // An inline coordinate map uses `->`, which is not a general expression
    // operator. Keep both endpoints as syntax until the parameters are in scope.
    fn attribute_expr(&mut self) -> Result<Node> {
        if !matches!(self.parser.peek(), "layout" | "custom" | "schedule") {
            return self.parser.expr(0);
        }
        let span = self.parser.span();
        let name = self.parser.take()?;
        self.parser.expect("(")?;
        let mut args = Vec::new();
        while !self.parser.eat(")") {
            let mut arg = if name == "layout" && self.parser.peek() == "custom" {
                self.attribute_expr()?
            } else {
                self.parser.expr(0)?
            };
            if name != "layout" && self.parser.eat("->") {
                let target = self.parser.expr(0)?;
                arg = Node {
                    span: self.parser.since(arg.span.start),
                    kind: Kind::Binary("->".into(), Box::new(arg), Box::new(target)),
                };
            }
            args.push(arg);
            if !self.parser.eat(",") {
                self.parser.expect(")")?;
                break;
            }
        }
        let base = Node {
            span,
            kind: Kind::Atom(name),
        };
        Ok(Node {
            span: self.parser.since(span.start),
            kind: Kind::Call(Box::new(base), args),
        })
    }

    fn declaration(&mut self) -> Result<()> {
        let mut explain = false;
        let mut layout_node = None;
        while self.parser.eat("#") {
            self.parser.expect("[")?;
            let n = self.attribute_expr()?;
            self.parser.expect("]")?;
            if let Ok(("layout", [hint])) = call(&n) {
                if layout_node.is_some() {
                    return Err(n.error("duplicate layout attribute"));
                }
                // The domain's parameters are in scope in its layout.
                layout_node = Some(hint.clone());
                continue;
            }
            if matches!(call(&n), Ok(("schedule" | "tile", _))) {
                return Err(n.error(REC_ONLY));
            }
            if n.atom() != Some("explain") {
                return Err(n.error("unsupported top-level attribute"));
            }
            if explain {
                return Err(n.error("duplicate #[explain] attribute"));
            }
            explain = true;
        }
        if self.parser.peek() == "test" {
            if explain || layout_node.is_some() {
                return Err(self
                    .parser
                    .error("attributes are not valid on `test` blocks"));
            }
            let start = self.parser.span().start;
            self.parser.take()?;
            let name = self.parser.string_literal()?;
            self.params.clear();
            self.clear_locals();
            self.parser.expect("{")?;
            let body = self.block(Some(&Ty::Tuple(vec![])))?;
            self.parser.expect("}")?;
            self.program.add_test(toric_ir::TestDef {
                name,
                body,
                span: self.parser.since(start),
            });
            return Ok(());
        }
        if layout_node.is_some() && self.parser.peek() != "dom" {
            return Err(self
                .parser
                .error("layout attributes on declarations are only valid on `dom`"));
        }
        if self.parser.peek() == "static_assert" {
            if explain {
                return Err(self.parser.error("#[explain] is only valid on declarations (`space`, `lattice`, `coset`, `poly`, `dom`, `aff`, `fn`)"));
            }
            let start = self.parser.span().start;
            self.parser.take()?;
            return self.static_assertion(start);
        }
        let target = self.named_declaration(layout_node.as_ref())?;
        if explain {
            self.program.add_explain(target);
        }
        Ok(())
    }

    fn space_constructor(n: &Node) -> Result<AmbientSpace> {
        let (ctor, args) = call(n)?;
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
        Ok(space)
    }
    fn named_declaration(&mut self, layout_node: Option<&Node>) -> Result<ExplainTarget> {
        let start = self.parser.span().start;
        let kind = self.parser.take()?;
        let name = self.parser.name()?;
        let constraints = self.parameters()?;
        if matches!(kind.as_str(), "space" | "lattice" | "coset" | "type")
            && (!self.params.is_empty() || !constraints.is_empty())
        {
            return Err(SyntaxError {
                span: self.parser.since(start),
                message: "space, lattice, and coset declarations cannot take parameters".into(),
            });
        }
        if kind == "fn" {
            self.function(name.clone(), constraints, start)?;
            return Ok(ExplainTarget::Func(name));
        }
        if kind == "aff" {
            return self.named_aff(name, constraints, start);
        }
        self.parser.expect("=")?;
        let n = self.parser.expr(0)?;
        self.parser.expect(";")?;
        let span = self.parser.since(start);
        Ok(match kind.as_str() {
            "space" => {
                let space = Self::space_constructor(&n)?;
                self.program.spaces.push(SpaceDef { name, space, span });
                ExplainTarget::Space(SpaceId(self.program.spaces.len() - 1))
            }
            "type" | "coset" => {
                let (superlattice, sublattice) = self.coset_pair(&n)?;
                self.program.cosets.push(CosetDef {
                    name,
                    superlattice,
                    sublattice,
                    span,
                });
                ExplainTarget::Coset(CosetId(self.program.cosets.len() - 1))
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
                ExplainTarget::Lattice(LatticeId(self.program.lattices.len() - 1))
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
                ExplainTarget::Poly(PolyId(self.program.polys.len() - 1))
            }
            "dom" => {
                let default_layout = layout_node
                    .map(|hint| self.layout_hint(hint))
                    .transpose()?
                    .unwrap_or_default();
                let (lattice, expr) = self.dom(&n)?;
                self.program.doms.push(DomDef {
                    name,
                    lattice,
                    params: self.params.clone(),
                    param_constraints: constraints,
                    expr,
                    default_layout,
                    span,
                });
                ExplainTarget::Dom(DomId(self.program.doms.len() - 1))
            }
            _ => return Err(n.error("unknown declaration")),
        })
    }
    fn layout_attribute(&mut self) -> Result<Option<LayoutHint>> {
        Ok(self.block_attributes(AttributeSite::TypeOrValue)?.layout)
    }
    fn block_attributes(&mut self, site: AttributeSite) -> Result<Attributes> {
        // Inspect the following binding before resolving any schedule names.
        let mut nodes = Vec::new();
        while self.parser.eat("#") {
            self.parser.expect("[")?;
            nodes.push(self.attribute_expr()?);
            self.parser.expect("]")?;
        }
        let recurrence = match site {
            AttributeSite::BlockItem => self.parser.peek() == "rec",
            AttributeSite::RecMatch => true,
            AttributeSite::AfterLet | AttributeSite::TypeOrValue => false,
        };
        let mut attrs = Attributes::default();
        for n in &nodes {
            if n.atom() == Some("explain") {
                return Err(n.error("#[explain] is only valid on top-level declarations"));
            }
            if n.atom() == Some("param") {
                if nodes.len() != 1
                    || !matches!(site, AttributeSite::BlockItem | AttributeSite::AfterLet)
                {
                    return Err(n.error("#[param] is only valid on `let` bindings"));
                }
                attrs.param = true;
                continue;
            }
            let hint = match call(n)? {
                ("layout", [hint]) => {
                    if attrs.layout.is_some() {
                        return Err(n.error("duplicate layout attribute"));
                    }
                    attrs.layout = Some(self.layout_hint(hint)?);
                    continue;
                }
                ("schedule" | "tile", _) if !recurrence => return Err(n.error(REC_ONLY)),
                ("schedule", [aff]) => ScheduleHint::Morph {
                    aff: Box::new(self.aff_expr(aff)?),
                    tile: None,
                },
                ("tile", args) => ScheduleHint::Tile(
                    args.iter()
                        .map(|n| {
                            usize::try_from(integer(&constant(n)?, n)?)
                                .map_err(|_| n.error("invalid tile size"))
                        })
                        .collect::<Result<_>>()?,
                ),
                _ => return Err(n.error("unknown attribute")),
            };
            attrs.schedule = merge_schedules(attrs.schedule, Some(hint), n.span)?;
        }
        Ok(attrs)
    }
    fn ty(&mut self) -> Result<Ty> {
        let layout = self.layout_attribute()?;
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
            "Index" => {
                self.parser.take()?;
                self.parser.expect("<")?;
                let arg = self.parser.type_arg()?;
                self.parser.expect(">")?;
                return Ok(Ty::Index(self.dom(&arg)?.1));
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
                if self.parser.eat(")") {
                    return Ok(Ty::Tuple(vec![]));
                }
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
        if let Some(coset) = self.try_coset(&n)? {
            if self.parser.eat("=>") {
                if layout.is_some_and(|l| l != LayoutHint::Affine) {
                    return Err(n.error("layout attributes only apply to lattice domain tables"));
                }
                return Ok(Ty::CosetTable {
                    coset,
                    elem: Box::new(self.ty()?),
                });
            }
            return Ok(Ty::Coset(coset));
        }
        if self.parser.eat("=>") {
            let dom = self.dom(&n)?.1;
            let layout = layout.unwrap_or_else(|| self.default_dom_layout(&dom));
            return Ok(Ty::Table {
                dom,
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
        self.clear_locals();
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
        for arg in &args {
            if let Ty::Index(dom) = &arg.ty {
                self.push_fiber_scope(&arg.name, dom);
            }
        }
        let body = self.block(Some(&ret_ty));
        let body = self.finish_fiber_scopes(0, body)?;
        self.parser.expect("}")?;
        self.clear_locals();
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
    fn let_param(&mut self, expected: Option<&Ty>, start: usize) -> Result<Expr> {
        let span = self.parser.span();
        let name = self.parser.name()?;
        if self.parser.eat(":") && self.ty()? != Ty::Int {
            return Err(self.parser.error("#[param] binding must have type Int"));
        }
        if self.params.iter().any(|p| p.name == name) {
            return Err(self
                .parser
                .error(format!("cannot shadow active Stage-1 parameter `{name}`")));
        }
        self.parser.expect("=")?;
        let value = self.value(Some(&Ty::Int))?;
        self.parser.expect(";")?;
        self.params.push(ParamDecl {
            name: name.clone(),
            span,
        });
        let body = self.scoped([(name.as_str(), name.as_str())], |lower| {
            lower.block(expected)
        });
        self.params.pop();
        Ok(Expr::with_span(
            ExprKind::LetParam {
                name,
                value: Box::new(value),
                body: Box::new(body?),
            },
            self.parser.since(start),
        ))
    }
    fn block(&mut self, expected: Option<&Ty>) -> Result<Expr> {
        loop {
            let pos = self.parser.pos();
            match self.block_item(expected) {
                Ok(expr) => return Ok(expr),
                Err(err) => {
                    self.errors.push(err);
                    self.parser.synchronize(pos, false);
                    if matches!(self.parser.peek(), "}" | "") {
                        return Ok(Expr::int(0));
                    }
                }
            }
        }
    }

    fn block_item(&mut self, expected: Option<&Ty>) -> Result<Expr> {
        let start = self.parser.span().start;
        if self.parser.peek() == "}" {
            return Ok(Expr::with_span(ExprKind::Tuple(vec![]), self.parser.span()));
        }
        let leading = self.parser.peek() == "#";
        let Attributes {
            layout,
            schedule,
            param,
        } = self.block_attributes(AttributeSite::BlockItem)?;
        let has_let = self.parser.eat("let");
        if param && !has_let {
            return Err(self.parser.error("#[param] requires a `let` binding"));
        }
        if !has_let && self.parser.eat("aff") {
            if leading {
                return Err(self
                    .parser
                    .error("layout attributes cannot annotate a local `aff`"));
            }
            return self.local_aff(expected);
        }
        if has_let {
            let trailing = self.parser.peek() == "#";
            let after = self.block_attributes(AttributeSite::AfterLet)?;
            let pattern = matches!(self.parser.peek(), "(" | "[" | "_");
            if leading && trailing {
                return Err(self.parser.error(if param || after.param {
                    "#[param] is only valid on `let` bindings"
                } else {
                    "duplicate layout attribute"
                }));
            }
            if param || after.param {
                return self.let_param(expected, start);
            }
            let layout = layout.or(after.layout);
            if pattern {
                if layout.is_some() {
                    return Err(self
                        .parser
                        .error("layout attributes cannot annotate this `let` binding"));
                }
                return self.pattern_let(expected, start);
            }
            return self.named_let(expected, start, layout);
        }
        if self.parser.eat("rec") {
            return self.rec_binding(expected, start, layout, schedule);
        }
        if self.parser.is_statement() {
            let value = self.value_with_layout(None, layout)?;
            let name = self.fresh("stmt");
            return self.let_tail(&name, None, value, expected, start);
        }
        self.value_with_layout(expected, layout)
    }

    fn named_let(
        &mut self,
        expected: Option<&Ty>,
        start: usize,
        layout: Option<LayoutHint>,
    ) -> Result<Expr> {
        let name = self.parser.name()?;
        let mut ty = if self.parser.eat(":") {
            Some(self.ty()?)
        } else {
            None
        };
        self.parser.expect("=")?;
        if layout.is_none() && fourier_flags(self.parser.peek()).is_some() {
            let n = self.parser.expr(0)?;
            if let Ok((kind, [p])) = call(&n)
                && let Some((inverse, hausdorff)) = fourier_flags(kind)
            {
                let (space, poly) = self.poly(p)?;
                self.parser.expect(";")?;
                return self.scoped([(name.as_str(), name.as_str())], |lower| {
                    lower
                        .kernels
                        .insert(name.clone(), (space, poly, inverse, hausdorff));
                    lower.block(expected)
                });
            }
            let value = self.runtime(&n, ty.as_ref())?;
            return self.let_tail(&name, ty, value, expected, start);
        }
        let rhs_layout = self.layout_attribute()?;
        let annotated = layout.is_some();
        if annotated && rhs_layout.is_some() {
            return Err(self.parser.error("duplicate layout attribute"));
        }
        let hint = layout.or(rhs_layout);
        let value = self.value_with_layout(ty.as_ref(), hint.clone())?;
        if annotated
            && !matches!(
                value.kind,
                ExprKind::Pullback { .. } | ExprKind::PushAdd { .. }
            )
        {
            return Err(self
                .parser
                .error("layout attributes cannot annotate this `let` binding"));
        }
        if matches!(value.kind, ExprKind::Pullback { .. }) {
            // Pullback carries no layout field. A table annotation conveys the
            // requested layout when the checker materializes the view.
            if let Some(layout) = hint {
                ty = ty.or_else(|| self.expr_ty(&value));
                if let Some(Ty::Table {
                    layout: current, ..
                }) = &mut ty
                {
                    *current = layout;
                }
            } else if ty.is_none() {
                return self.view_tail(&name, value, expected, start);
            }
        }
        self.let_tail(&name, ty, value, expected, start)
    }

    fn rec_binding(
        &mut self,
        expected: Option<&Ty>,
        start: usize,
        layout: Option<LayoutHint>,
        schedule: Option<ScheduleHint>,
    ) -> Result<Expr> {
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
        self.parser.expect("=")?;
        let span = self.parser.span();
        let attrs = self.block_attributes(AttributeSite::RecMatch)?;
        let schedule_hint = merge_schedules(schedule, attrs.schedule, span)?;
        if layout.is_some() && attrs.layout.is_some() {
            return Err(SyntaxError {
                span,
                message: "duplicate layout attribute".into(),
            });
        }
        self.parser.expect("match")?;
        let (var, names, domain) = self.parser.pattern()?;
        let mut bindings = FiberBindings::default();
        let match_dom = self.pattern_dom(&names, &domain, &mut bindings)?;
        self.parser.expect("{")?;
        let ir_name = self.binder_name(&name);
        let (var, arms) = self.scoped([(name.as_str(), ir_name.as_str())], |lower| {
            lower.locals.insert(name.clone(), ty.clone());
            lower.parse_arms(&var, &names, Some(elem), &mut bindings)
        })?;
        let kind = ExprKind::RecTable {
            name: ir_name,
            elem_ty: elem.clone(),
            var,
            dom: Box::new(match_dom),
            arms,
            layout: attrs
                .layout
                .or(layout)
                .unwrap_or_else(|| type_layout.clone()),
            schedule_hint,
        };
        let span = self.parser.since(start);
        let value = Expr::with_span(bindings.wrap(kind, span), span);
        self.let_tail(&name, Some(ty), value, expected, start)
    }

    fn view_tail(
        &mut self,
        name: &str,
        value: Expr,
        expected: Option<&Ty>,
        start: usize,
    ) -> Result<Expr> {
        self.parser.expect(";")?;
        let view_ty = self.expr_ty(&value);
        let ExprKind::Pullback { table, aff } = value.kind else {
            unreachable!()
        };
        // A variable source needs no IR binding, even when it is a recurrence.
        // Evaluate other sources once at the original let, before any reads.
        let (src, binding) = if let ExprKind::Var(src) = table.kind {
            (src, None)
        } else {
            (self.fresh("toric_view_src"), Some(table))
        };
        let source_ty = binding.as_ref().and_then(|table| self.expr_ty(table));
        let body = self.scoped([(name, name)], |lower| {
            if let Some(ty) = source_ty {
                lower.locals.insert(src.clone(), ty);
            }
            if let Some(ty) = view_ty {
                lower.locals.insert(name.into(), ty);
            }
            lower.locals.views.insert(name.into(), (src.clone(), *aff));
            lower.block(expected)
        });
        if let Some(value) = binding {
            self.locals.remove(&src);
            return Ok(Expr::with_span(
                ExprKind::Let {
                    name: src,
                    ty: None,
                    value,
                    body: Box::new(body?),
                },
                self.parser.since(start),
            ));
        }
        body
    }

    fn let_tail(
        &mut self,
        name: &str,
        ty: Option<Ty>,
        value: Expr,
        expected: Option<&Ty>,
        start: usize,
    ) -> Result<Expr> {
        self.parser.expect(";")?;
        let inferred = ty.clone().or_else(|| self.expr_ty(&value));
        let ir_name = self.binder_name(name);
        let body = self.scoped([(name, ir_name.as_str())], |lower| {
            let depth = lower.fiber_scopes.len();
            if let Some(Ty::Index(dom)) = &inferred {
                lower.push_fiber_scope(name, dom);
            }
            if let Some(ty) = inferred {
                lower.locals.insert(name.into(), ty);
            }
            let body = lower.block(expected);
            lower.finish_fiber_scopes(depth, body)
        })?;
        Ok(Expr::with_span(
            ExprKind::Let {
                name: ir_name,
                ty,
                value: Box::new(value),
                body: Box::new(body),
            },
            self.parser.since(start),
        ))
    }
    fn pattern_dom(
        &mut self,
        names: &[String],
        n: &Node,
        bindings: &mut FiberBindings,
    ) -> Result<DomExpr> {
        let dom = self.runtime_domain(n, bindings)?;
        if !names.is_empty()
            && names.len() != self.program.lattice(self.dom_lattice(&dom)).lattice.dim()
        {
            return Err(n.error("pattern dimension mismatch"));
        }
        Ok(dom)
    }

    fn bind(
        &mut self,
        var: &str,
        ir_var: &str,
        names: &[String],
        dom: &DomExpr,
        lower_body: impl FnOnce(&mut Self) -> Result<Expr>,
    ) -> Result<Expr> {
        let bound =
            std::iter::once((var, ir_var)).chain(names.iter().map(|s| (s.as_str(), s.as_str())));
        self.scoped(bound, |lower| {
            lower.locals.insert(var.into(), Ty::Index(dom.clone()));
            for (i, name) in names.iter().enumerate() {
                lower.coords.insert(name.clone(), (var.into(), i));
            }
            let depth = lower.fiber_scopes.len();
            lower.push_fiber_scope(var, dom);
            let body = lower_body(lower);
            lower.finish_fiber_scopes(depth, body)
        })
    }

    fn parse_arms(
        &mut self,
        var: &str,
        names: &[String],
        expected: Option<&Ty>,
        bindings: &mut FiberBindings,
    ) -> Result<(String, Vec<(DomExpr, Expr)>)> {
        let ir_var = self.binder_name(var);
        let mut arms = Vec::new();
        while !self.parser.eat("}") {
            self.parser.expect("|")?;
            let n = self.parser.expr(4)?;
            let d = self.runtime_domain(&n, bindings)?;
            self.parser.expect("=>")?;
            let e = self.bind(var, &ir_var, names, &d, |lower| {
                if lower.parser.peek() == "let" {
                    lower.block(expected)
                } else {
                    lower.value(expected)
                }
            })?;
            arms.push((d, e));
            if !self.parser.eat(",") {
                self.parser.expect("}")?;
                break;
            }
        }
        Ok((ir_var, arms))
    }
    fn value(&mut self, expected: Option<&Ty>) -> Result<Expr> {
        let layout = self.layout_attribute()?;
        self.value_with_layout(expected, layout)
    }
    fn value_with_layout(
        &mut self,
        expected: Option<&Ty>,
        layout: Option<LayoutHint>,
    ) -> Result<Expr> {
        if matches!(
            self.parser.peek(),
            "for" | "sum" | "closed_sum" | "coset_sum"
        ) {
            let start = self.parser.span().start;
            let op = self.parser.take()?;
            let (var, names, domain) = self.parser.pattern()?;
            self.parser.expect("=>")?;
            let kind = self.comprehension(&op, (&var, &names, &domain), None, expected, layout)?;
            return Ok(Expr::with_span(kind, self.parser.since(start)));
        }
        let n = self.parser.expr(0)?;
        self.runtime_with_layout(&n, expected, layout)
    }
    // Top-level bodies can start with attributes, while nested expressions
    // already have a parsed body node.
    fn comprehension(
        &mut self,
        op: &str,
        (var, names, domain): (&str, &[String], &Node),
        body: Option<&Node>,
        expected: Option<&Ty>,
        layout: Option<LayoutHint>,
    ) -> Result<ExprKind> {
        let coset = self.try_coset(domain)?;
        let ir_var = self.binder_name(var);
        let layout = layout.or_else(|| expected_layout(expected));
        let expected = match (op, expected) {
            ("for", Some(Ty::Table { elem, .. } | Ty::CosetTable { elem, .. })) => {
                Some(elem.as_ref())
            }
            ("for", _) => None,
            _ => expected,
        };
        let lower_body = |lower: &mut Self| match body {
            Some(node) => lower.runtime(node, expected),
            None => lower.value(expected),
        };
        Ok(if let Some(coset) = coset {
            if !names.is_empty() {
                return Err(domain.error("coset binding cannot destructure coordinates"));
            }
            if op == "closed_sum" {
                return Err(domain.error("use `sum` or `coset_sum` over finite coset quotients"));
            }
            if op == "for" && layout.is_some_and(|l| l != LayoutHint::Affine) {
                return Err(domain.error("layout attributes only apply to lattice domain tables"));
            }
            let body = self.scoped([(var, ir_var.as_str())], |lower| {
                lower.locals.insert(var.into(), Ty::Coset(coset));
                if op == "coset_sum" {
                    lower.coset_sum_vars.insert(var.into(), coset);
                }
                lower_body(lower).map(Box::new)
            })?;
            let var = ir_var;
            match op {
                "for" => ExprKind::CosetFor { var, coset, body },
                "sum" => ExprKind::CosetRuntimeSum { var, coset, body },
                _ => ExprKind::CosetStaticSum { var, coset, body },
            }
        } else {
            if op == "coset_sum" {
                return Err(domain.error("coset_sum requires a coset quotient group"));
            }
            let mut bindings = FiberBindings::default();
            let dom = self.pattern_dom(names, domain, &mut bindings)?;
            let body = Box::new(self.bind(var, &ir_var, names, &dom, lower_body)?);
            let var = ir_var;
            let kind = match op {
                "for" => ExprKind::TableFor {
                    layout: layout.unwrap_or_else(|| self.default_dom_layout(&dom)),
                    var,
                    dom,
                    body,
                },
                "sum" => ExprKind::Sum { var, dom, body },
                _ => ExprKind::ClosedSum { var, dom, body },
            };
            bindings.wrap(kind, domain.span)
        })
    }
    fn nested_block(&mut self, pos: usize, expected: Option<&Ty>) -> Result<Expr> {
        let saved = self.parser.seek(pos);
        let body = self.block(expected)?;
        self.parser.expect("}")?;
        self.parser.seek(saved);
        Ok(body)
    }
    fn dom_lattice(&self, d: &DomExpr) -> LatticeId {
        toric_ir::analytic::domain_lattice(&self.program, d)
    }
    fn vector_ty(&self, space: SpaceId) -> Ty {
        Ty::VecR {
            space,
            dim: self.program.space(space).space.dim(),
        }
    }

    fn body_ty(&mut self, name: &str, ty: Ty, body: &Expr) -> Option<Ty> {
        let old = self.locals.types.insert(name.into(), ty);
        let result = self.expr_ty(body);
        restore(&mut self.locals.types, name, old);
        result
    }

    fn implicit_args(&self, params: &[ParamDecl]) -> Option<Vec<ParamAff>> {
        params
            .iter()
            .map(|p| {
                self.params
                    .iter()
                    .find(|d| d.name == p.name)
                    .map(|_| ParamAff::var(&p.name))
            })
            .collect()
    }
    fn call_ty(&self, func: &str, param_args: &[ParamAff]) -> Option<Ty> {
        let f = self.program.function(func)?;
        let implicit = if param_args.is_empty() && !f.params.is_empty() {
            self.implicit_args(&f.params)
        } else {
            None
        };
        Some(
            f.ret_ty
                .substitute_params(&f.params, implicit.as_deref().unwrap_or(param_args)),
        )
    }
    fn unary_ty(&mut self, op: UnaryOp, arg: &Expr) -> Option<Ty> {
        match op {
            UnaryOp::IntToFloat | UnaryOp::Re | UnaryOp::Im | UnaryOp::Norm | UnaryOp::NormSq => {
                Some(Ty::Float)
            }
            UnaryOp::FloatToComplex | UnaryOp::ExpI => Some(Ty::Complex),
            _ => self.expr_ty(arg),
        }
    }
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
            ExprKind::LatticeInvariant { op, .. } => {
                Some(if *op == LatticeInvariantOp::KissingNumber {
                    Ty::Int
                } else {
                    Ty::Float
                })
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
            ExprKind::Var(n) => self.locals.types.get(n).cloned(),
            ExprKind::CosetOrder(_)
            | ExprKind::IntLit(_)
            | ExprKind::ParamRef(_)
            | ExprKind::LatticeCoord { .. }
            | ExprKind::PolyDim(_)
            | ExprKind::Card(_) => Some(Ty::Int),
            ExprKind::FloatLit(_)
            | ExprKind::HausdorffVol(_)
            | ExprKind::Vol(_)
            | ExprKind::LatticeDet(_)
            | ExprKind::VecCoord { .. } => Some(Ty::Float),
            ExprKind::CosetCharacter { .. }
            | ExprKind::ComplexLit(_)
            | ExprKind::HausdorffFourierEval { .. }
            | ExprKind::FourierEval { .. }
            | ExprKind::BandlimitedInner { .. }
            | ExprKind::BandlimitedEval { .. } => Some(Ty::Complex),
            ExprKind::BoolLit(_) => Some(Ty::Bool),
            ExprKind::Assert(_) => Some(Ty::Tuple(Vec::new())),
            ExprKind::VecLit { space, elements } => Some(Ty::VecR {
                space: *space,
                dim: elements.len(),
            }),
            ExprKind::Unary(op, a) => self.unary_ty(*op, a),
            ExprKind::Binary(op, a, b) => self.binary_ty(*op, a, b),
            ExprKind::If {
                then_br, else_br, ..
            } => Some(numeric_join(self.expr_ty(then_br)?, self.expr_ty(else_br)?)),
            ExprKind::LetParam { body, .. }
            | ExprKind::WithIndexParams { body, .. }
            | ExprKind::Sum { body, .. }
            | ExprKind::ClosedSum { body, .. } => self.expr_ty(body),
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
            ExprKind::Call {
                func, param_args, ..
            } => self.call_ty(func, param_args),
            ExprKind::RecTable { .. }
            | ExprKind::TableMatch { .. }
            | ExprKind::TableFor { .. }
            | ExprKind::Index { .. }
            | ExprKind::AffApply { .. }
            | ExprKind::AffIndex { .. }
            | ExprKind::Pullback { .. }
            | ExprKind::PushAdd { .. }
            | ExprKind::IndexToVecR(_)
            | ExprKind::CosetIndex { .. }
            | ExprKind::CosetLit { .. }
            | ExprKind::CosetProject { .. }
            | ExprKind::CosetZero(_)
            | ExprKind::CosetToVecR(_)
            | ExprKind::CosetFor { .. }
            | ExprKind::CosetRuntimeSum { .. }
            | ExprKind::CosetStaticSum { .. } => self.domain_expr_ty(e),
            ExprKind::BandlimitedMake { .. }
            | ExprKind::BandlimitedSamples(_)
            | ExprKind::BandlimitedMulResample { .. }
            | ExprKind::BandlimitedScale { .. }
            | ExprKind::BandlimitedAdd { .. }
            | ExprKind::BandlimitedResample { .. }
            | ExprKind::BandlimitedModulate { .. } => self.bandlimited_ty(e),
        }
    }
    fn domain_expr_ty(&mut self, e: &Expr) -> Option<Ty> {
        match &e.kind {
            ExprKind::CosetLit { coset, .. }
            | ExprKind::CosetProject { coset, .. }
            | ExprKind::CosetZero(coset) => Some(Ty::Coset(*coset)),
            ExprKind::CosetToVecR(e) => {
                let Ty::Coset(id) = self.expr_ty(e)? else {
                    return None;
                };
                Some(
                    self.vector_ty(
                        self.program
                            .lattice(self.program.coset(id).superlattice)
                            .space,
                    ),
                )
            }
            ExprKind::CosetFor { var, coset, body } => Some(Ty::CosetTable {
                coset: *coset,
                elem: Box::new(self.body_ty(var, Ty::Coset(*coset), body)?),
            }),
            ExprKind::CosetRuntimeSum { var, coset, body }
            | ExprKind::CosetStaticSum { var, coset, body } => {
                self.body_ty(var, Ty::Coset(*coset), body)
            }
            ExprKind::IndexToVecR(n) => {
                if let Some(Ty::Index(d)) = self.locals.types.get(n) {
                    let l = self.program.lattice(self.dom_lattice(d));
                    Some(Ty::VecR {
                        space: l.space,
                        dim: l.lattice.dim(),
                    })
                } else {
                    None
                }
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
            ExprKind::TableMatch {
                dom,
                arms,
                layout,
                var,
            } => Some(Ty::Table {
                dom: dom.clone(),
                elem: Box::new(
                    arms.iter()
                        .map(|(_, arm)| self.body_ty(var, Ty::Index(dom.clone()), arm))
                        .reduce(|a, b| Some(numeric_join(a?, b?)))??,
                ),
                layout: layout.clone(),
            }),
            ExprKind::TableFor {
                dom,
                body,
                layout,
                var,
            } => Some(Ty::Table {
                dom: dom.clone(),
                elem: Box::new(self.body_ty(var, Ty::Index(dom.clone()), body)?),
                layout: layout.clone(),
            }),
            ExprKind::AffApply { aff, .. } => Some(Ty::Index(self.program.aff_endpoints(aff).1)),
            ExprKind::Pullback { table, aff } => {
                let Ty::Table { elem, layout, .. } = self.expr_ty(table)? else {
                    return None;
                };
                Some(Ty::Table {
                    dom: self.program.aff_endpoints(aff).0,
                    elem,
                    layout,
                })
            }
            ExprKind::PushAdd { table, aff, layout } => {
                let Ty::Table { elem, .. } = self.expr_ty(table)? else {
                    return None;
                };
                Some(Ty::Table {
                    dom: self.program.aff_endpoints(aff).1,
                    elem,
                    layout: layout.clone(),
                })
            }
            ExprKind::CosetIndex { table, .. }
            | ExprKind::Index { table, .. }
            | ExprKind::AffIndex { table, .. } => match self.expr_ty(table)? {
                Ty::CosetTable { elem, .. } | Ty::Table { elem, .. } => Some(*elem),
                _ => None,
            },
            _ => None,
        }
    }
    fn bandlimited_ty(&mut self, e: &Expr) -> Option<Ty> {
        match &e.kind {
            ExprKind::BandlimitedScale { field, .. } => self.expr_ty(field),
            ExprKind::BandlimitedAdd { lhs, rhs, .. } => {
                band_sum(self.expr_ty(lhs)?, self.expr_ty(rhs)?)
            }
            ExprKind::BandlimitedResample { field, out_lattice } => {
                let Ty::Bandlimited { poly, window, .. } = self.expr_ty(field)? else {
                    return None;
                };
                Some(Ty::Bandlimited {
                    poly,
                    lattice: *out_lattice,
                    window,
                })
            }
            ExprKind::BandlimitedModulate { field, shift } => {
                let Ty::Bandlimited {
                    poly,
                    lattice,
                    window,
                } = self.expr_ty(field)?
                else {
                    return None;
                };
                Some(Ty::Bandlimited {
                    poly: PolyExpr::Translate {
                        poly: Box::new(poly),
                        shift: shift.clone(),
                    },
                    lattice,
                    window,
                })
            }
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
            _ => None,
        }
    }
    fn binary_ty(&mut self, op: BinaryOp, a: &Expr, b: &Expr) -> Option<Ty> {
        if op == BinaryOp::Dot {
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
        } else if op == BinaryOp::VecScale {
            self.expr_ty(b)
        } else {
            let a = self.expr_ty(a)?;
            let b = self.expr_ty(b)?;
            if matches!(a, Ty::Bandlimited { .. }) || matches!(b, Ty::Bandlimited { .. }) {
                return match op {
                    BinaryOp::Add | BinaryOp::Sub => band_sum(a, b),
                    BinaryOp::Mul | BinaryOp::Div => Some(if matches!(a, Ty::Bandlimited { .. }) {
                        a
                    } else {
                        b
                    }),
                    _ => None,
                };
            }
            if matches!(a, Ty::VecR { .. }) {
                Some(a)
            } else if matches!(b, Ty::VecR { .. }) {
                Some(b)
            } else if a == Ty::Complex || b == Ty::Complex {
                Some(Ty::Complex)
            } else if a == Ty::Float || b == Ty::Float {
                Some(Ty::Float)
            } else {
                Some(a)
            }
        }
    }
    fn promote(&mut self, e: Expr) -> Expr {
        if matches!(self.expr_ty(&e), Some(Ty::Coset(_))) {
            let span = e.span;
            return Expr::with_span(ExprKind::CosetToVecR(Box::new(e)), span);
        }
        if let ExprKind::Var(n) = &e.kind
            && matches!(self.locals.types.get(n), Some(Ty::Index(_)))
        {
            return Expr::with_span(ExprKind::IndexToVecR(n.clone()), e.span);
        }
        e
    }
    fn index_lattice(&self, name: &str) -> Option<&Lattice> {
        let id = match self.locals.get(name)? {
            Ty::Index(d) => self.dom_lattice(d),
            Ty::Coset(cid) => self.program.coset(*cid).superlattice,
            _ => return None,
        };
        Some(&self.program.lattice(id).lattice)
    }
    // Expand each component of a vector-valued affine expression. Ambient
    // index coordinates use a synthetic name that cannot occur in the lexer.
    fn index_component(&self, node: &Node, row: usize, dim: usize) -> Result<Node> {
        if let Some(name) = representative(node)
            && let Some(lattice) = self.index_lattice(name)
            && (node.atom().is_some() || matches!(self.locals.get(name), Some(Ty::Coset(_))))
        {
            if lattice.dim() != dim {
                return Err(node.error("index dimension mismatch"));
            }
            return Ok(Node {
                kind: Kind::Atom(format!("{name}@{row}")),
                span: node.span,
            });
        }
        let kind = match &node.kind {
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
            (0..dim)
                .map(|row| self.index_component(arg, row, dim))
                .collect::<Result<Vec<_>>>()?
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
                    let lattice = self
                        .index_lattice(var)
                        .ok_or_else(|| arg.error("unknown index"))?;
                    if axis >= lattice.dim() {
                        return Err(arg.error("coordinate axis out of range"));
                    }
                    let m = vars
                        .entry(self.locals.ir_name(var).to_owned())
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
            let error = |e: toric_geom::GeomError| SyntaxError {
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
        self.runtime_with_layout(n, expected, None)
    }
    fn index_coordinate(&mut self, value: Expr, axis: usize, span: Span) -> ExprKind {
        if let ExprKind::Var(var) = value.kind {
            return ExprKind::LatticeCoord { var, axis };
        }
        // LatticeCoord needs a variable, even for the result of an application.
        let name = self.fresh("index");
        let coord = ExprKind::LatticeCoord {
            var: name.clone(),
            axis,
        };
        ExprKind::Let {
            name,
            ty: None,
            value: Box::new(value),
            body: Box::new(Expr::with_span(coord, span)),
        }
    }
    fn field(&mut self, n: &Node, base: &Node, field: &str) -> Result<ExprKind> {
        let axis =
            coordinate_axis(field).ok_or_else(|| n.error("expected coordinate or tuple field"))?;
        let value = self.runtime(base, None)?;
        Ok(match self.expr_ty(&value) {
            Some(Ty::Index(_)) => self.index_coordinate(value, axis, n.span),
            Some(Ty::Tuple(_)) if field.parse::<usize>().is_ok() => {
                ExprKind::TupleField(Box::new(value), axis)
            }
            _ => ExprKind::VecCoord {
                vec: Box::new(self.promote(value)),
                axis,
            },
        })
    }
    fn phase(&mut self, name: &str, a: &Node) -> Result<ExprKind> {
        let mut angle = self.runtime(a, Some(&Ty::Float))?;
        if self.expr_ty(&angle) == Some(Ty::Int) {
            angle = Expr::with_span(
                ExprKind::Unary(UnaryOp::IntToFloat, Box::new(angle)),
                a.span,
            );
        }
        if let ExprKind::Unary(UnaryOp::IntToFloat, inner) = &angle.kind {
            angle.span = inner.span;
        }
        let scale = if name == "e2pi" {
            std::f64::consts::TAU
        } else {
            -std::f64::consts::TAU
        };
        let span = angle.span;
        let mut scaled = Expr::binary(BinaryOp::Mul, Expr::float(scale), angle);
        scaled.span = span;
        Ok(ExprKind::Unary(UnaryOp::ExpI, Box::new(scaled)))
    }
    fn runtime_with_layout(
        &mut self,
        n: &Node,
        expected: Option<&Ty>,
        layout: Option<LayoutHint>,
    ) -> Result<Expr> {
        let kind = match &n.kind {
            Kind::Atom(s) => self.runtime_atom(n, s, expected)?,
            Kind::Unary(op, a) => ExprKind::Unary(
                if op == "-" {
                    UnaryOp::Neg
                } else {
                    UnaryOp::Not
                },
                Box::new(self.runtime(a, expected)?),
            ),
            Kind::Binary(op, a, b) => self.runtime_binary(n, op, a, b, expected)?,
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
            Kind::Field(base, field) => self.field(n, base, field)?,
            Kind::Index(base, args) => self.runtime_index(n, base, args)?,
            Kind::Call(base, args) => {
                if let Some((aff, inputs)) = self.try_aff_call(n)? {
                    self.apply_aff(aff, inputs, n.span, None)?
                } else {
                    return self.runtime_call(n, base, args, expected, layout);
                }
            }
            Kind::FacetSum(facet, normal, source, body) => {
                self.facet_sum(n, facet, normal, source, body, expected)?
            }
            Kind::Comprehension(op, var, names, domain, body) => {
                self.comprehension(op, (var, names, domain), Some(body), expected, layout)?
            }
            Kind::Block(pos) => return self.nested_block(*pos, expected),
            Kind::If(cond, yes, no) => ExprKind::If {
                cond: Box::new(self.runtime(cond, Some(&Ty::Bool))?),
                then_br: Box::new(self.nested_block(*yes, expected)?),
                else_br: Box::new(self.nested_block(*no, expected)?),
            },
            Kind::Match(var, names, domain, pos) => {
                let mut bindings = FiberBindings::default();
                let dom = self.pattern_dom(names, domain, &mut bindings)?;
                let elem = match expected {
                    Some(Ty::Table { elem, .. }) => Some(elem.as_ref()),
                    _ => None,
                };
                let saved = self.parser.seek(*pos);
                let arms = self.parse_arms(var, names, elem, &mut bindings);
                self.parser.seek(saved);
                let (var, arms) = arms?;
                let kind = ExprKind::TableMatch {
                    layout: layout
                        .or_else(|| expected_layout(expected))
                        .unwrap_or_else(|| self.default_dom_layout(&dom)),
                    var,
                    dom,
                    arms,
                };
                bindings.wrap(kind, n.span)
            }
            Kind::Set(..) => return Err(n.error("unexpected set in scalar expression")),
        };
        let mut e = Expr::with_span(kind, n.span);
        if expected == Some(&Ty::Float) && self.expr_ty(&e) == Some(Ty::Int) {
            e = Expr::with_span(ExprKind::Unary(UnaryOp::IntToFloat, Box::new(e)), n.span);
        }
        Ok(e)
    }

    fn runtime_atom(&self, n: &Node, s: &str, expected: Option<&Ty>) -> Result<ExprKind> {
        Ok(if let Some((var, axis)) = self.coords.get(s) {
            ExprKind::LatticeCoord {
                var: self.locals.ir_name(var).into(),
                axis: *axis,
            }
        } else if let Some((src, aff)) = self.locals.views.get(s) {
            ExprKind::Pullback {
                table: Box::new(Expr::var(src)),
                aff: Box::new(aff.clone()),
            }
        } else if self.locals.contains_key(s) {
            ExprKind::Var(self.locals.ir_name(s).into())
        } else if self.poly_locals.contains_key(s) {
            return Err(n.error("expected a runtime value, found a facet polytope"));
        } else if self.params.iter().any(|p| p.name == s) {
            ExprKind::ParamRef(s.into())
        } else if s == "true" || s == "false" {
            ExprKind::BoolLit(s == "true")
        } else if s == "tau" {
            ExprKind::FloatLit(std::f64::consts::TAU)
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
            ExprKind::Var(s.into())
        })
    }
    fn runtime_binary(
        &mut self,
        n: &Node,
        op: &str,
        a: &Node,
        b: &Node,
        expected: Option<&Ty>,
    ) -> Result<ExprKind> {
        if op == "^" {
            return self.power(a, b, expected);
        }
        if scalars::comparison(op)
            && matches!(&a.kind, Kind::Binary(prev, _, _) if scalars::comparison(prev))
        {
            return self.chain(n);
        }
        let scalar_expected = expected.filter(|t| matches!(t, Ty::Float | Ty::Complex));
        let lhs = self.runtime(
            a,
            expected
                .filter(|t| matches!(t, Ty::VecR { .. }))
                .or(scalar_expected),
        )?;
        let lhs_ty = self.expr_ty(&lhs);
        let rhs_hint = match &lhs_ty {
            Some(Ty::Index(dom)) => {
                Some(self.vector_ty(self.program.lattice(self.dom_lattice(dom)).space))
            }
            Some(Ty::VecR { .. }) => lhs_ty.clone(),
            _ => None,
        };
        let rhs = self.runtime(b, rhs_hint.as_ref().or(scalar_expected))?;
        self.binary_pair(n, op, lhs, rhs, expected)
    }
    fn binary_pair(
        &mut self,
        n: &Node,
        op: &str,
        lhs: Expr,
        rhs: Expr,
        expected: Option<&Ty>,
    ) -> Result<ExprKind> {
        let (mut a, mut b) = if matches!(self.expr_ty(&lhs), Some(Ty::Coset(_)))
            && matches!(self.expr_ty(&rhs), Some(Ty::Coset(_)))
            && !matches!(expected, Some(Ty::VecR { .. }))
        {
            (lhs, rhs)
        } else {
            (self.promote(lhs), self.promote(rhs))
        };
        let at = self.expr_ty(&a);
        let bt = self.expr_ty(&b);
        if at == Some(Ty::Int) && bt == Some(Ty::Float) {
            a = Expr::unary(UnaryOp::IntToFloat, a);
        }
        if bt == Some(Ty::Int) && at == Some(Ty::Float) {
            b = Expr::unary(UnaryOp::IntToFloat, b);
        }
        let op = match op {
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
        Ok(ExprKind::Binary(op, Box::new(a), Box::new(b)))
    }
    fn runtime_index(&mut self, n: &Node, base: &Node, args: &[Node]) -> Result<ExprKind> {
        let table = self.runtime(base, None)?;
        if let ExprKind::Pullback { table, aff } = table.kind {
            return self.apply_aff(*aff, args, n.span, Some(*table));
        }
        Ok(match self.expr_ty(&table) {
            Some(Ty::CosetTable { coset, .. }) => {
                let [arg] = args else {
                    return Err(n.error("expected one coset index"));
                };
                ExprKind::CosetIndex {
                    table: Box::new(table),
                    index: Box::new(self.runtime(arg, Some(&Ty::Coset(coset)))?),
                }
            }
            Some(ty @ (Ty::VecR { .. } | Ty::Index(_))) => {
                let [axis] = args else {
                    return Err(n.error("expected coordinate axis"));
                };
                let axis = usize::try_from(integer(&constant(axis)?, axis)?)
                    .map_err(|_| axis.error("invalid axis"))?;
                if matches!(ty, Ty::Index(_)) {
                    self.index_coordinate(table, axis, n.span)
                } else {
                    ExprKind::VecCoord {
                        vec: Box::new(table),
                        axis,
                    }
                }
            }
            Some(Ty::Table { dom, .. }) => {
                if let [single] = args
                    && let Some((aff, inputs)) = self.try_aff_call(single)?
                {
                    return self.apply_aff(aff, inputs, n.span, Some(table));
                }
                let dim = self.program.lattice(self.dom_lattice(&dom)).lattice.dim();
                let direct = {
                    let target_lattice = &self.program.lattice(self.dom_lattice(&dom)).lattice;
                    self.index(args, target_lattice, n.span)
                };
                match (direct, args) {
                    (Ok(index), _) => ExprKind::Index {
                        table: Box::new(table),
                        index,
                    },
                    (Err(err), [single]) => {
                        let Ok(value) = self.runtime(single, None) else {
                            return Err(err);
                        };
                        if !matches!(self.expr_ty(&value), Some(Ty::Index(_))) {
                            return Err(err);
                        }
                        self.bind_computed_index(table, value, dim, single.span, n.span, None)
                    }
                    (Err(err), _) => return Err(err),
                }
            }
            _ => return Err(n.error("expected table")),
        })
    }
    fn facet_sum(
        &mut self,
        n: &Node,
        facet: &str,
        normal: &str,
        source: &Node,
        body: &Node,
        expected: Option<&Ty>,
    ) -> Result<ExprKind> {
        let (space, poly) = self.poly(source)?;
        let name = format!(
            "__facet_{}_{}_{facet}",
            self.program.polys.len(),
            n.span.start
        );
        let facet_poly = self
            .program
            .add_poly(name, space, vec![], PolyExpr::Empty(space));
        let normal_var = self.binder_name(normal);
        let body = self.scoped([(facet, facet), (normal, &normal_var)], |lower| {
            lower.poly_locals.insert(facet.into(), (space, facet_poly));
            lower.locals.insert(normal.into(), lower.vector_ty(space));
            lower.runtime(body, expected)
        });
        Ok(ExprKind::FacetSum {
            poly,
            facet_poly,
            normal_var,
            body: Box::new(body?),
        })
    }
    fn project(&self, coset: CosetId, args: &[Node], span: Span) -> Result<ExprKind> {
        let sup = &self
            .program
            .lattice(self.program.coset(coset).superlattice)
            .lattice;
        Ok(ExprKind::CosetProject {
            coset,
            index: self.index(args, sup, span)?,
        })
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
    fn runtime_call(
        &mut self,
        n: &Node,
        base: &Node,
        args: &[Node],
        expected: Option<&Ty>,
        layout: Option<LayoutHint>,
    ) -> Result<Expr> {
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
            if matches!(method.as_str(), "at" | "push_add") {
                let [aff] = args else {
                    return Err(n.error(format!("{method} expects one morphism argument")));
                };
                let kind = self.table_morphism(method, receiver, aff, expected, layout)?;
                return Ok(Expr::with_span(kind, n.span));
            }
            let mut all = vec![receiver.as_ref().clone()];
            all.extend_from_slice(args);
            let base = Node {
                kind: Kind::Atom(method.clone()),
                span: base.span,
            };
            return self.runtime_call(n, &base, &all, expected, layout);
        }
        let (name, param_args) = reference(base)?;
        if param_args.is_empty() {
            if let [a] = args
                && let Some(op) = lattice_invariant(name)
            {
                return Ok(Expr::with_span(
                    ExprKind::LatticeInvariant {
                        op,
                        lattice: self.lattice(a)?,
                    },
                    n.span,
                ));
            }
            if args.is_empty()
                && let Some(cid) = name
                    .strip_suffix("::zero")
                    .and_then(|s| self.named_coset(s))
            {
                return Ok(Expr::with_span(ExprKind::CosetZero(cid), n.span));
            }
            if !args.is_empty()
                && let Some(cid) = self.named_coset(name)
            {
                return Ok(Expr::with_span(self.project(cid, args, n.span)?, n.span));
            }
        }
        self.named_call(n, name, param_args, args, expected, layout)
    }
    fn runtime_pair(&mut self, lhs: &Node, rhs: &Node) -> Result<(Expr, Expr)> {
        if matches!(lhs.kind, Kind::List(_)) && !matches!(rhs.kind, Kind::List(_)) {
            let b = self.runtime(rhs, None)?;
            let promoted = self.promote(b.clone());
            let hint = self
                .expr_ty(&promoted)
                .filter(|t| matches!(t, Ty::VecR { .. }));
            Ok((self.runtime(lhs, hint.as_ref())?, b))
        } else {
            let a = self.runtime(lhs, None)?;
            let promoted = self.promote(a.clone());
            let hint = self
                .expr_ty(&promoted)
                .filter(|t| matches!(t, Ty::VecR { .. }));
            Ok((a, self.runtime(rhs, hint.as_ref())?))
        }
    }
    #[allow(clippy::many_single_char_names)]
    fn assertion(&mut self, n: &Node, name: &str, args: &[Node]) -> Result<Expr> {
        use toric_ir::AssertKind;
        let assertion = match (name.trim_end_matches('!'), args) {
            ("assert", [cond]) => AssertKind::Bool(Box::new(self.runtime(cond, Some(&Ty::Bool))?)),
            ("assert_eq", [lhs, rhs]) => {
                let (a, b) = self.runtime_pair(lhs, rhs)?;
                AssertKind::Eq(Box::new(a), Box::new(b))
            }
            ("assert_near", [lhs, rhs, ..]) if args.len() <= 3 => {
                let (a, b) = self.runtime_pair(lhs, rhs)?;
                AssertKind::Near {
                    lhs: Box::new(a),
                    rhs: Box::new(b),
                    tol: Box::new(if let Some(t) = args.get(2) {
                        self.runtime(t, Some(&Ty::Float))?
                    } else {
                        Expr::with_span(ExprKind::FloatLit(1e-10), n.span)
                    }),
                }
            }
            (op, _) => {
                let count = match op {
                    "assert" => "1 argument",
                    "assert_eq" => "2 arguments",
                    _ => "2 or 3 arguments",
                };
                return Err(n.error(format!("{name} expects {count}")));
            }
        };
        Ok(Expr::with_span(ExprKind::Assert(assertion), n.span))
    }
    fn card(&mut self, node: &Node, span: Span) -> Result<ExprKind> {
        if let Some(cid) = self.try_coset(node)? {
            return Ok(ExprKind::CosetOrder(cid));
        }
        let mut bindings = FiberBindings::default();
        let dom = self.runtime_domain(node, &mut bindings)?;
        Ok(bindings.wrap(ExprKind::Card(dom), span))
    }

    fn named_call(
        &mut self,
        n: &Node,
        name: &str,
        param_args: Vec<ParamAff>,
        args: &[Node],
        expected: Option<&Ty>,
        layout: Option<LayoutHint>,
    ) -> Result<Expr> {
        let kind = match (name, args) {
            ("pullback" | "push_add", [table, aff]) => {
                self.table_morphism(name, table, aff, expected, layout)?
            }
            ("pullback" | "push_add", _) => {
                return Err(n.error(format!("{name} expects two arguments (table, morphism)")));
            }
            (
                "assert" | "assert!" | "assert_eq" | "assert_eq!" | "assert_near" | "assert_near!",
                _,
            ) => return self.assertion(n, name, args),
            ("card", [a]) => self.card(a, n.span)?,
            ("order", [a]) => ExprKind::CosetOrder(self.coset(a)?),
            ("zero", [a]) => ExprKind::CosetZero(self.coset(a)?),
            ("offset" | "rep", [a]) => ExprKind::CosetToVecR(Box::new(self.runtime(a, None)?)),
            ("character" | "inv_character", [a, b]) => ExprKind::CosetCharacter {
                primal: Box::new(self.runtime(a, None)?),
                dual: Box::new(self.runtime(b, None)?),
                inverse: name == "inv_character",
            },
            ("coset", [x, c]) => {
                let cid = self.coset(c)?;
                self.project(cid, std::slice::from_ref(x), n.span)?
            }
            ("dim", [a]) => ExprKind::PolyDim(self.poly(a)?.1),
            ("hausdorff_vol", [a]) => ExprKind::HausdorffVol(self.poly(a)?.1),
            ("vol", [a]) => ExprKind::Vol(self.poly(a)?.1),
            ("det", [a]) => ExprKind::LatticeDet(self.lattice(a)?),
            ("inner", [a, b]) => ExprKind::BandlimitedInner {
                lhs: Box::new(self.runtime(a, None)?),
                rhs: Box::new(self.runtime(b, None)?),
            },
            ("resample", [f, l]) => ExprKind::BandlimitedResample {
                field: Box::new(self.runtime(f, None)?),
                out_lattice: self.lattice(l)?,
            },
            ("modulate", [f, shift]) => ExprKind::BandlimitedModulate {
                field: Box::new(self.runtime(f, None)?),
                shift: vector(shift)?,
            },
            ("bandlimited", [p, s]) => {
                let poly = self.poly(p)?.1;
                let samples = self.runtime(s, None)?;
                let (lattice,window)=self.infer_sample_window(&samples).ok_or_else(||s.error("cannot infer continuous reconstruction window `W` from samples; pass `bandlimited(P, L, W, samples)` explicitly"))?;
                ExprKind::BandlimitedMake {
                    poly,
                    lattice,
                    window,
                    samples: Box::new(samples),
                }
            }
            ("bandlimited", [p, l, w, samples]) => ExprKind::BandlimitedMake {
                poly: self.poly(p)?.1,
                lattice: self.lattice(l)?,
                window: self.poly(w)?.1,
                samples: Box::new(self.runtime(samples, None)?),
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
            _ => return self.scalar_call(n, name, param_args, args),
        };
        Ok(Expr::with_span(kind, n.span))
    }
    fn infer_sample_window(&mut self, samples: &Expr) -> Option<(LatticeId, PolyExpr)> {
        let Ty::Table { mut dom, .. } = self.expr_ty(samples)? else {
            return None;
        };
        for _ in 0..32 {
            let DomExpr::Ref { id, param_args } = dom else {
                break;
            };
            let def = self.program.dom(id);
            dom = def.expr.substitute_params(&def.params, &param_args);
        }
        if let DomExpr::PolyAtLattice { poly, lattice } = dom {
            Some((lattice, poly))
        } else {
            None
        }
    }
    fn scalar_call(
        &mut self,
        n: &Node,
        name: &str,
        param_args: Vec<ParamAff>,
        args: &[Node],
    ) -> Result<Expr> {
        let kind = match (name, args) {
            ("e2pi" | "inv_e2pi", [a]) => self.phase(name, a)?,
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
                        | "norm_sq"
                        | "float"
                        | "complex"
                ) =>
            {
                self.unary_call(name, a)?
            }
            (name, [arg]) if self.kernels.contains_key(name) => {
                self.fourier_eval(self.kernels[name].clone(), arg)?
            }
            _ => {
                let (param_args, arg_hints) = if let Some(f) = self.program.function(name) {
                    let hints: Vec<Option<Ty>> = f
                        .args
                        .iter()
                        .map(|d| matches!(d.ty, Ty::VecR { .. }).then(|| d.ty.clone()))
                        .collect();
                    let params = f.params.clone();
                    (self.reference_args(param_args, &params, n)?, hints)
                } else {
                    (param_args, Vec::new())
                };
                let args = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| self.runtime(a, arg_hints.get(i).and_then(Option::as_ref)))
                    .collect::<Result<_>>()?;
                ExprKind::Call {
                    func: name.into(),
                    param_args,
                    args,
                }
            }
        };
        Ok(Expr::with_span(kind, n.span))
    }
    fn unary_call(&mut self, name: &str, a: &Node) -> Result<ExprKind> {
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
            "norm_sq" => UnaryOp::NormSq,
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
        let mut a = if let Some(phase) = phase {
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
        // Show the phase expression that must be affine inside a float cast.
        if op == UnaryOp::ExpI
            && let ExprKind::Unary(UnaryOp::IntToFloat, inner) = &a.kind
        {
            a.span = inner.span;
        }
        Ok(ExprKind::Unary(op, Box::new(a)))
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

fn restore<T>(map: &mut BTreeMap<String, T>, name: &str, old: Option<T>) {
    if let Some(value) = old {
        map.insert(name.into(), value);
    } else {
        map.remove(name);
    }
}

fn expected_layout(ty: Option<&Ty>) -> Option<LayoutHint> {
    if let Some(Ty::Table { layout, .. }) = ty {
        Some(layout.clone())
    } else {
        None
    }
}
fn numeric_join(a: Ty, b: Ty) -> Ty {
    match (&a, &b) {
        (Ty::Int | Ty::Float, Ty::Complex) | (Ty::Int, Ty::Float) => b,
        _ => a,
    }
}
