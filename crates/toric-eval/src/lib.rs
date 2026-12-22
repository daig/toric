//! Reference interpreter for typed toric-ir programs.
#![forbid(unsafe_code)]
#![allow(clippy::enum_glob_use)]

mod geometry;
mod reduction;
mod scalar;

use std::{
    cell::{OnceCell, RefCell},
    collections::{BTreeMap, BTreeSet, HashMap},
    fmt,
    rc::Rc,
};
use toric_geom::ConstraintRel::{Eq, Ge, Gt, Le, Lt};
use toric_geom::{
    Complex, DiscreteBrion, Dom, GeomError, Lattice, NncPoly, PolyFourier, Rat, RatVec,
};
use toric_ir::{
    AffExpr, BinaryOp, CosetId, DomExpr, Expr, ExprKind, IndexExpr, LatticeId, ParamAff,
    ParamConstraint, ParamDecl, PolyExpr, Program, SpaceId, Ty, UnaryOp,
};

#[derive(Clone, Debug, PartialEq)]
#[allow(clippy::large_enum_variant)] // The public IR value API stores the field by value.
pub enum Value {
    Int(i64),
    Float(f64),
    Complex(Complex),
    Bool(bool),
    VecR {
        space: SpaceId,
        coords: Vec<f64>,
    },
    Index {
        lattice: LatticeId,
        lattice_coords: Vec<i64>,
        ambient_coords: Vec<f64>,
    },
    /// Canonical HNF remainder in the superlattice basis.
    Coset {
        coset: CosetId,
        coords: Vec<i64>,
    },
    /// One entry per coset in ascending rank order.
    CosetTable {
        coset: CosetId,
        entries: Vec<Value>,
    },
    Table(TableValue),
    Bandlimited(BandlimitedValue),
    Tuple(Vec<Value>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct TableValue {
    pub lattice: LatticeId,
    pub entries: BTreeMap<Vec<i64>, Value>,
}
impl TableValue {
    pub fn len(&self) -> usize {
        self.entries.len()
    }
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
    pub fn get(&self, k: &[i64]) -> Option<&Value> {
        self.entries.get(k)
    }
}

#[derive(Clone, Debug)]
pub struct BandlimitedValue {
    pub poly: NncPoly,
    pub lattice: LatticeId,
    pub window: NncPoly,
    pub fourier: PolyFourier,
    pub samples: TableValue,
}
impl PartialEq for BandlimitedValue {
    fn eq(&self, other: &Self) -> bool {
        self.lattice == other.lattice && self.samples == other.samples
    }
}

#[derive(Debug)]
pub enum EvalError {
    AssertionFailed {
        span: toric_ir::Span,
        message: String,
    },
    Geom(GeomError),
    Isl(isl::IslError),
    UnknownFunction(String),
    UnknownVar(String),
    TypeMismatch(String),
    OutOfBounds(Vec<i64>),
    NonExhaustiveMatch(Vec<i64>),
    CyclicRecurrence(String),
    DivisionByZero,
    ParamConstraintViolated(String),
    InvalidArgs(String),
}
impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AssertionFailed { message, .. } => write!(f, "assertion failed: {message}"),
            Self::Geom(e) => e.fmt(f),
            Self::Isl(e) => e.fmt(f),
            Self::UnknownFunction(n) => write!(f, "unknown function {n}"),
            Self::UnknownVar(n) => write!(f, "unknown variable {n}"),
            Self::TypeMismatch(n) => write!(f, "type mismatch: {n}"),
            Self::OutOfBounds(k) => write!(f, "out of bounds: {k:?}"),
            Self::NonExhaustiveMatch(k) => write!(f, "non-exhaustive match at {k:?}"),
            Self::CyclicRecurrence(n) => write!(f, "cyclic recurrence {n}"),
            Self::DivisionByZero => write!(f, "division by zero"),
            Self::ParamConstraintViolated(n) => write!(f, "parameter constraint violated: {n}"),
            Self::InvalidArgs(n) => write!(f, "invalid arguments: {n}"),
        }
    }
}
impl std::error::Error for EvalError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Geom(error) => Some(error),
            Self::Isl(error) => Some(error),
            _ => None,
        }
    }
}
impl From<GeomError> for EvalError {
    fn from(e: GeomError) -> Self {
        Self::Geom(e)
    }
}
impl From<isl::IslError> for EvalError {
    fn from(e: isl::IslError) -> Self {
        Self::Isl(e)
    }
}
impl From<isl::LimitError> for EvalError {
    fn from(e: isl::LimitError) -> Self {
        Self::Geom(e.into())
    }
}
impl From<isl::ScanError> for EvalError {
    fn from(e: isl::ScanError) -> Self {
        Self::Geom(e.into())
    }
}
pub type EvalResult<T> = Result<T, EvalError>;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ClosedSumMode {
    #[default]
    DiscreteBrion,
    /// Enumerate the domain independently of the generating function.
    BruteForce,
}

type Params = BTreeMap<String, i64>;
type Env = HashMap<String, Binding>;
#[derive(Clone)]
enum Binding {
    Value(Rc<Value>, Option<Rc<Ty>>),
    Rec(Rc<Recurrence>),
}
struct Recurrence {
    name: String,
    var: String,
    elem_ty: Ty,
    lattice: LatticeId,
    dom: Dom,
    arms: Vec<(Dom, Expr)>,
    env: Env,
    params: Params,
    memo: RefCell<BTreeMap<Vec<i64>, Value>>,
    visiting: RefCell<BTreeSet<Vec<i64>>>,
    pending: RefCell<Option<Vec<i64>>>,
}

fn bind(env: &mut Env, name: &str, value: Value) {
    env.insert(name.to_owned(), Binding::Value(Rc::new(value), None));
}
fn mismatch(msg: &str) -> EvalError {
    EvalError::TypeMismatch(msg.into())
}
fn invalid(msg: &str) -> EvalError {
    EvalError::InvalidArgs(msg.into())
}
fn lookup<'a>(env: &'a Env, name: &str) -> EvalResult<&'a Binding> {
    env.get(name)
        .ok_or_else(|| EvalError::UnknownVar(name.into()))
}
fn lattice_coord(env: &Env, var: &str, axis: usize) -> EvalResult<i64> {
    let Binding::Value(value, _) = lookup(env, var)? else {
        return Err(mismatch("index"));
    };
    let coords = match value.as_ref() {
        Value::Index { lattice_coords, .. } => lattice_coords,
        Value::Coset { coords, .. } => coords,
        _ => return Err(mismatch("index")),
    };
    coords
        .get(axis)
        .copied()
        .ok_or_else(|| invalid("coordinate axis"))
}
fn param(params: &Params, name: &str) -> EvalResult<i64> {
    params
        .get(name)
        .copied()
        .ok_or_else(|| EvalError::UnknownVar(name.into()))
}
fn affine(p: &ParamAff, params: &Params) -> EvalResult<i64> {
    let mut result = i128::from(p.constant);
    for (name, coeff) in &p.terms {
        result = result
            .checked_add(i128::from(*coeff) * i128::from(param(params, name)?))
            .ok_or_else(|| invalid("parameter overflow"))?;
    }
    i64::try_from(result).map_err(|_| invalid("parameter overflow"))
}
fn parameters(
    decls: &[ParamDecl],
    constraints: &[ParamConstraint],
    values: &[i64],
) -> EvalResult<Params> {
    if decls.len() != values.len() {
        return Err(invalid("parameter count"));
    }
    let params = decls
        .iter()
        .zip(values)
        .map(|(d, v)| (d.name.clone(), *v))
        .collect();
    for c in constraints {
        let v = affine(&c.lhs, &params)?;
        if !match c.rel {
            Le => v <= 0,
            Lt => v < 0,
            Ge => v >= 0,
            Gt => v > 0,
            Eq => v == 0,
        } {
            return Err(EvalError::ParamConstraintViolated(format!("{:?}", c.lhs)));
        }
    }
    Ok(params)
}
// A slice of a stencil graph often consists entirely of equalities fixing
// each coordinate. Read that point without starting a polyhedral scan.
fn singleton_point(set: &isl::Set) -> Option<Vec<i64>> {
    if !set.plain_is_singleton() {
        return None;
    }
    (0..set.set_space().n_set())
        .map(|i| set.plain_val_if_fixed(isl::SetDim::Set, i).to_i64())
        .collect()
}

fn points(dom: &Dom) -> EvalResult<Vec<Vec<i64>>> {
    let set = dom.raw_coords();
    if let Some(point) = singleton_point(set) {
        dom.ctx().check()?;
        return Ok(vec![point]);
    }
    if !dom.is_bounded()? {
        return Err(GeomError::UnboundedPolytope.into());
    }
    set.points()?
        .map(|p| {
            let p = p?;
            (0..dom.dim())
                .map(|i| {
                    p.coordinate(isl::SetDim::Set, i)
                        .to_i64()
                        .ok_or_else(|| invalid("lattice coordinate overflow"))
                })
                .collect()
        })
        .collect()
}

pub fn eval_function(
    ctx: &isl::Context,
    program: &Program,
    func_name: &str,
    param_values: &[i64],
    args: &[Value],
) -> EvalResult<Value> {
    Evaluator::new(ctx, program).call(func_name, param_values, args)
}

pub fn eval_function_with_max_ops(
    ctx: &isl::Context,
    program: &Program,
    func_name: &str,
    param_values: &[i64],
    args: &[Value],
    max_operations: u64,
) -> EvalResult<Value> {
    Evaluator::new(ctx, program)
        .with_max_operations(max_operations)
        .call(func_name, param_values, args)
}

pub fn eval_test_with_max_ops(
    ctx: &isl::Context,
    program: &Program,
    test_index: usize,
    max_operations: u64,
) -> EvalResult<()> {
    Evaluator::new(ctx, program)
        .with_max_operations(max_operations)
        .eval_test(test_index)
}

pub fn eval_all_tests_with_max_ops(
    ctx: &isl::Context,
    program: &Program,
    max_operations: u64,
) -> Vec<(String, EvalResult<()>)> {
    let mut evaluator = Evaluator::new(ctx, program).with_max_operations(max_operations);
    program
        .tests
        .iter()
        .enumerate()
        .map(|(i, test)| (test.name.clone(), evaluator.eval_test(i)))
        .collect()
}

struct CachedMorphism {
    expr: AffExpr,
    params: Params,
    morphism: toric_geom::Morphism,
    outputs: OnceCell<Vec<isl::PwAff>>,
}

impl CachedMorphism {
    // Fibers, images and preimages use only the graph. Extract coordinate
    // functions once, on the first pointwise application.
    fn outputs(&self) -> EvalResult<&[isl::PwAff]> {
        if let Some(outputs) = self.outputs.get() {
            return Ok(outputs);
        }
        let pma = self.morphism.as_pw_multi_aff()?;
        let outputs = (0..self.morphism.target().dim())
            .map(|j| pma.pw_aff_at(j))
            .collect::<Result<_, _>>()?;
        Ok(self.outputs.get_or_init(|| outputs))
    }

    fn map_key(&self, source: &[i64]) -> EvalResult<Vec<i64>> {
        let m = &self.morphism;
        if source.len() != m.source().dim() {
            return Err(invalid("morphism input dimension mismatch"));
        }
        let point = isl::Point::new(
            m.source().raw_coords().set_space(),
            1,
            m.ctx().int_vec(source.iter().copied()),
        );
        if !m.source().raw_coords().contains_point(&point)? {
            return Err(EvalError::OutOfBounds(source.to_vec()));
        }
        let mut out = Vec::with_capacity(m.target().dim());
        for pw in self.outputs()? {
            let Some(coord) = pw.eval(&point)?.to_i64() else {
                return Ok(m.apply_lattice_point(&[], source)?);
            };
            out.push(coord);
        }
        // Morphism construction proves that every source point maps into the target.
        Ok(out)
    }
}

enum TableKey<'a> {
    Index(&'a IndexExpr),
    Mapped(LatticeId, Vec<i64>),
}

pub struct Evaluator<'a> {
    ctx: &'a isl::Context,
    program: &'a Program,
    max_operations: Option<u64>,
    pub closed_sum_mode: ClosedSumMode,
    fourier_cache: Vec<(PolyExpr, bool, Params, PolyFourier)>,
    brion_cache: Vec<(DomExpr, Params, DiscreteBrion)>,
    morphism_cache: RefCell<Vec<Rc<CachedMorphism>>>,
}
impl<'a> Evaluator<'a> {
    pub fn new(ctx: &'a isl::Context, program: &'a Program) -> Self {
        Self {
            ctx,
            program,
            max_operations: None,
            closed_sum_mode: ClosedSumMode::default(),
            fourier_cache: Vec::new(),
            brion_cache: Vec::new(),
            morphism_cache: RefCell::new(Vec::new()),
        }
    }
    pub fn with_max_operations(mut self, max_operations: u64) -> Self {
        self.max_operations = Some(max_operations);
        self
    }
    pub fn with_closed_sum_mode(mut self, mode: ClosedSumMode) -> Self {
        self.closed_sum_mode = mode;
        self
    }
    pub fn set_closed_sum_mode(&mut self, mode: ClosedSumMode) {
        self.closed_sum_mode = mode;
    }

    pub fn eval_test(&mut self, index: usize) -> EvalResult<()> {
        let test = self
            .program
            .tests
            .get(index)
            .ok_or_else(|| invalid("test index out of range"))?;
        let max = self.max_operations.filter(|&n| n > 0);
        let ctx = self.ctx;
        let mut run = || self.eval(&test.body, &Params::new(), &Env::new()).map(drop);
        if let Some(max) = max {
            ctx.with_max_operations(max, |_| run())
        } else {
            run()
        }
    }

    pub fn call(
        &mut self,
        func_name: &str,
        param_values: &[i64],
        args: &[Value],
    ) -> EvalResult<Value> {
        if let Some(max) = self.max_operations.filter(|&n| n > 0) {
            self.ctx
                .with_max_operations(max, |_| self.call_inner(func_name, param_values, args))
        } else {
            self.call_inner(func_name, param_values, args)
        }
    }
    fn call_inner(
        &mut self,
        func_name: &str,
        param_values: &[i64],
        args: &[Value],
    ) -> EvalResult<Value> {
        let func = self
            .program
            .function(func_name)
            .ok_or_else(|| EvalError::UnknownFunction(func_name.into()))?;
        let params = parameters(&func.params, &func.param_constraints, param_values)?;
        if args.len() != func.args.len() {
            return Err(invalid("argument count"));
        }
        let mut env = Env::new();
        for (decl, value) in func.args.iter().zip(args) {
            env.insert(
                decl.name.clone(),
                Binding::Value(Rc::new(value.clone()), Some(Rc::new(decl.ty.clone()))),
            );
        }
        self.eval(&func.body, &params, &env)
    }

    fn vector_coordinate(&self, value: Value, axis: usize) -> EvalResult<Value> {
        let coordinate = match value {
            Value::VecR { coords, .. }
            | Value::Index {
                ambient_coords: coords,
                ..
            } => coords.get(axis).copied(),
            Value::Coset { coset, coords } => self
                .resolve_coset(coset)?
                .superlattice()
                .to_ambient_coords(&RatVec::from_ints(&coords))?
                .as_slice()
                .get(axis)
                .map(Rat::to_f64),
            _ => return Err(mismatch("vector")),
        };
        coordinate
            .map(Value::Float)
            .ok_or_else(|| invalid("vector coordinate out of range"))
    }
    fn ambient(&self, lattice: LatticeId, k: &[i64]) -> EvalResult<RatVec> {
        Ok(self
            .program
            .lattice(lattice)
            .lattice
            .to_ambient_coords(&RatVec::from_ints(k))?)
    }
    fn coset_vector(&self, value: Value) -> EvalResult<Value> {
        let Value::Coset { coset, coords } = value else {
            return Err(mismatch("coset"));
        };
        let sup = self.program.coset(coset).superlattice;
        Ok(Value::VecR {
            space: self.program.lattice(sup).space,
            coords: self.ambient(sup, &coords)?.to_f64_vec(),
        })
    }
    fn index_value(&self, lattice: LatticeId, k: &[i64]) -> EvalResult<Value> {
        Ok(Value::Index {
            lattice,
            lattice_coords: k.to_vec(),
            ambient_coords: self.ambient(lattice, k)?.to_f64_vec(),
        })
    }
    fn index_key(
        &self,
        lattice: &Lattice,
        index: &IndexExpr,
        params: &Params,
        env: &Env,
    ) -> EvalResult<Vec<i64>> {
        let mut x = index.offset.clone();
        for (name, mat) in &index.var_terms {
            let Binding::Value(v, _) = lookup(env, name)? else {
                return Err(mismatch("index"));
            };
            let point = match v.as_ref() {
                Value::Index {
                    lattice,
                    lattice_coords,
                    ..
                } => self.ambient(*lattice, lattice_coords)?,
                Value::Coset { coset, coords } => {
                    self.ambient(self.program.coset(*coset).superlattice, coords)?
                }
                _ => return Err(mismatch("index")),
            };
            x = x.add(&mat.mul_vec(&point)?)?;
        }
        for (name, vec) in &index.param_terms {
            x = x.add(&vec.scale(&Rat::from_int(param(params, name)?)))?;
        }
        integer_coords(&lattice.to_lattice_coords(&x)?)
    }

    fn mapped_key(
        &self,
        aff: &AffExpr,
        index: &IndexExpr,
        params: &Params,
        env: &Env,
    ) -> EvalResult<Vec<i64>> {
        let entry = self.cached_morphism(aff, params)?;
        let source = self.index_key(entry.morphism.source().lattice(), index, params, env)?;
        entry.map_key(&source)
    }
    fn choose_arm<'b>(
        &self,
        arms: &'b [(Dom, Expr)],
        lattice: LatticeId,
        k: &[i64],
    ) -> EvalResult<&'b Expr> {
        let x = self.ambient(lattice, k)?;
        let mut selected = None;
        for (dom, expr) in arms {
            if dom.contains_point(&x)? {
                if selected.is_some() {
                    return Err(invalid("overlapping match arms"));
                }
                selected = Some(expr);
            }
        }
        selected.ok_or_else(|| EvalError::NonExhaustiveMatch(k.to_vec()))
    }
    // Suspend a pure arm expression when it needs a new point. The driver
    // evaluates that dependency on its explicit stack, then retries the arm.
    // This keeps long dependence chains off the native call stack.
    fn rec_lookup(&self, rec: &Recurrence, k: &[i64]) -> EvalResult<Value> {
        if let Some(v) = rec.memo.borrow().get(k) {
            return Ok(v.clone());
        }
        if rec.visiting.borrow().contains(k) {
            return Err(EvalError::CyclicRecurrence(rec.name.clone()));
        }
        if !rec.dom.contains_point(&self.ambient(rec.lattice, k)?)? {
            return Err(EvalError::OutOfBounds(k.to_vec()));
        }
        rec.pending.replace(Some(k.to_vec()));
        Err(invalid("suspended recurrence dependency"))
    }

    fn rec_point(&mut self, rec: &Rc<Recurrence>, root: &[i64]) -> EvalResult<Value> {
        if let Some(v) = rec.memo.borrow().get(root) {
            return Ok(v.clone());
        }
        let mut stack = vec![root.to_vec()];
        rec.visiting.borrow_mut().insert(root.to_vec());
        while let Some(k) = stack.last() {
            let expr = self.choose_arm(&rec.arms, rec.lattice, k)?;
            let mut env = rec.env.clone();
            env.insert(rec.name.clone(), Binding::Rec(Rc::clone(rec)));
            bind(&mut env, &rec.var, self.index_value(rec.lattice, k)?);
            let result = self.eval(expr, &rec.params, &env);
            if let Some(dependency) = rec.pending.take() {
                rec.visiting.borrow_mut().insert(dependency.clone());
                stack.push(dependency);
                continue;
            }
            let value = result?;
            rec.visiting.borrow_mut().remove(k);
            rec.memo.borrow_mut().insert(k.clone(), value);
            stack.pop();
        }
        Ok(rec.memo.borrow()[root].clone())
    }
    fn eval_arms(&self, arms: &[(DomExpr, Expr)], params: &Params) -> EvalResult<Vec<(Dom, Expr)>> {
        arms.iter()
            .map(|(d, e)| Ok((self.resolve_dom(d, params)?.1, e.clone())))
            .collect()
    }

    fn eval(&mut self, mut expr: &Expr, params: &Params, env: &Env) -> EvalResult<Value> {
        use ExprKind::*;
        let mut owned_env: Option<Env> = None;
        loop {
            let cur = owned_env.as_ref().unwrap_or(env);
            match &expr.kind {
                Let {
                    name,
                    value,
                    body,
                    ty,
                } => {
                    let v = self.eval(value, params, cur)?;
                    let inferred = ty.clone().or_else(|| self.expr_ty(value, cur)).map(Rc::new);
                    let target = owned_env.get_or_insert_with(|| env.clone());
                    target.insert(name.clone(), Binding::Value(Rc::new(v), inferred));
                    expr = body;
                }
                If {
                    cond,
                    then_br,
                    else_br,
                } => {
                    let Value::Bool(c) = self.eval(cond, params, cur)? else {
                        return Err(mismatch("boolean condition"));
                    };
                    expr = if c { then_br } else { else_br };
                }
                _ => break,
            }
        }
        let env = owned_env.as_ref().unwrap_or(env);
        match &expr.kind {
            IntLit(_)
            | FloatLit(_)
            | ComplexLit(_)
            | BoolLit(_)
            | ParamRef(_)
            | Var(_)
            | VecLit { .. }
            | LatticeCoord { .. }
            | IndexToVecR(_) => self.eval_value(expr, params, env),
            CosetToVecR(_)
            | CosetLit { .. }
            | CosetZero(_)
            | CosetOrder(_)
            | CosetProject { .. }
            | CosetCharacter { .. } => self.eval_coset(expr, params, env),
            CosetIndex { .. }
            | CosetFor { .. }
            | CosetRuntimeSum { .. }
            | CosetStaticSum { .. } => self.eval_coset_table(expr, params, env),
            Let { .. } | If { .. } => unreachable!("handled by iterative tail loop"),
            Unary(..)
            | Binary(..)
            | Tuple(_)
            | TupleField(..)
            | VecCoord { .. }
            | Assert(_)
            | Call { .. }
            | LetParam { .. }
            | WithIndexParams { .. } => self.eval_op(expr, params, env),
            TableFor { .. }
            | TableMatch { .. }
            | RecTable { .. }
            | Pullback { .. }
            | PushAdd { .. }
            | Index { .. }
            | AffApply { .. }
            | AffIndex { .. } => self.eval_table(expr, params, env),
            Sum { .. }
            | ClosedSum { .. }
            | Card(_)
            | PolyDim(_)
            | HausdorffVol(_)
            | FacetSum { .. }
            | Vol(_)
            | LatticeInvariant { .. }
            | LatticeDet(_)
            | FourierEval { .. }
            | HausdorffFourierEval { .. } => self.eval_geometry(expr, params, env),
            BandlimitedScale { .. }
            | BandlimitedAdd { .. }
            | BandlimitedInner { .. }
            | BandlimitedResample { .. }
            | BandlimitedModulate { .. }
            | BandlimitedMake { .. }
            | BandlimitedEval { .. }
            | BandlimitedSamples(_)
            | BandlimitedMulResample { .. } => self.eval_bandlimited_op(&expr.kind, params, env),
        }
    }

    // A plain index needs the evaluated table's lattice. Defer its conversion
    // so computed tables are evaluated once and named tables stay borrowed.
    fn lookup_table_at(
        &mut self,
        mut table: &Expr,
        mut key: TableKey<'_>,
        params: &Params,
        env: &Env,
    ) -> EvalResult<Value> {
        let resolve = |eval: &Self, key, lattice: LatticeId| {
            let lat = &eval.program.lattice(lattice).lattice;
            match key {
                TableKey::Index(index) => eval.index_key(lat, index, params, env),
                TableKey::Mapped(id, k) if eval.program.lattice(id).lattice == *lat => Ok(k),
                TableKey::Mapped(..) => Err(mismatch("morphism target lattice")),
            }
        };
        // Apply outer views first. A recurrence at the base must only be
        // demanded at the final key, never evaluated as a whole table.
        while let ExprKind::Pullback { table: inner, aff } = &table.kind {
            let entry = self.cached_morphism(aff, params)?;
            let (src, dst) = self.program.aff_lattices(aff);
            let k = resolve(self, key, src)?;
            key = TableKey::Mapped(dst, entry.map_key(&k)?);
            table = inner;
        }
        let computed;
        let value = if let ExprKind::Var(name) = &table.kind {
            match lookup(env, name)? {
                Binding::Rec(rec) => {
                    return self.rec_lookup(rec, &resolve(self, key, rec.lattice)?);
                }
                Binding::Value(value, _) => value.as_ref(),
            }
        } else {
            computed = self.eval(table, params, env)?;
            &computed
        };
        let Value::Table(t) = value else {
            return Err(mismatch("table"));
        };
        let k = resolve(self, key, t.lattice)?;
        t.get(&k).cloned().ok_or(EvalError::OutOfBounds(k))
    }

    fn eval_value(&mut self, expr: &Expr, params: &Params, env: &Env) -> EvalResult<Value> {
        use ExprKind::*;
        Ok(match &expr.kind {
            IntLit(v) => Value::Int(*v),
            FloatLit(v) => Value::Float(*v),
            ComplexLit(v) => Value::Complex(*v),
            BoolLit(v) => Value::Bool(*v),
            ParamRef(n) => Value::Int(param(params, n)?),
            Var(n) => match lookup(env, n)? {
                Binding::Value(v, _) => v.as_ref().clone(),
                Binding::Rec(_) => return Err(mismatch("recurrence requires indexed access")),
            },
            VecLit { space, elements } => Value::VecR {
                space: *space,
                coords: elements
                    .iter()
                    .map(|e| self.eval(e, params, env)?.float())
                    .collect::<EvalResult<_>>()?,
            },
            LatticeCoord { var, axis } => Value::Int(lattice_coord(env, var, *axis)?),
            IndexToVecR(var) => {
                let value = self.eval(&Expr::var(var), params, env)?;
                match value {
                    Value::Index {
                        lattice,
                        ambient_coords,
                        ..
                    } => Value::VecR {
                        space: self.program.lattice(lattice).space,
                        coords: ambient_coords,
                    },
                    _ => self.coset_vector(value)?,
                }
            }
            _ => unreachable!("expected value expression"),
        })
    }

    fn eval_coset(&mut self, expr: &Expr, params: &Params, env: &Env) -> EvalResult<Value> {
        use ExprKind::*;
        Ok(match &expr.kind {
            CosetToVecR(inner) => {
                let value = self.eval(inner, params, env)?;
                self.coset_vector(value)?
            }
            CosetLit { coset, coords } => Value::Coset {
                coset: *coset,
                coords: self.resolve_coset(*coset)?.reduce_coords(coords)?,
            },
            CosetZero(coset) => Value::Coset {
                coset: *coset,
                coords: self.resolve_coset(*coset)?.zero_coords(),
            },
            CosetOrder(coset) => Value::Int(
                i64::try_from(self.resolve_coset(*coset)?.order())
                    .map_err(|_| invalid("coset order overflow"))?,
            ),
            CosetProject { coset, index } => {
                let lattice = self.program.coset(*coset).superlattice;
                let key =
                    self.index_key(&self.program.lattice(lattice).lattice, index, params, env)?;
                Value::Coset {
                    coset: *coset,
                    coords: self.resolve_coset(*coset)?.reduce_coords(&key)?,
                }
            }
            CosetCharacter {
                primal,
                dual,
                inverse,
            } => {
                let Value::Coset {
                    coset: cp,
                    coords: a,
                } = self.eval(primal, params, env)?
                else {
                    return Err(mismatch("primal coset"));
                };
                let Value::Coset {
                    coset: cd,
                    coords: b,
                } = self.eval(dual, params, env)?
                else {
                    return Err(mismatch("dual coset"));
                };
                Value::Complex(self.resolve_coset(cp)?.character(
                    &a,
                    &self.resolve_coset(cd)?,
                    &b,
                    *inverse,
                )?)
            }
            _ => unreachable!("expected coset expression"),
        })
    }

    fn eval_coset_table(&mut self, expr: &Expr, params: &Params, env: &Env) -> EvalResult<Value> {
        use ExprKind::*;
        Ok(match &expr.kind {
            CosetIndex { table, index } => {
                // Borrow named tables to avoid cloning every entry for each lookup.
                let computed;
                let table = if let Var(name) = &table.kind {
                    let Binding::Value(value, _) = lookup(env, name)? else {
                        return Err(mismatch("coset table"));
                    };
                    value.as_ref()
                } else {
                    computed = self.eval(table, params, env)?;
                    &computed
                };
                let Value::CosetTable { coset, entries } = table else {
                    return Err(mismatch("coset table"));
                };
                let Value::Coset { coset: ci, coords } = self.eval(index, params, env)? else {
                    return Err(mismatch("coset index"));
                };
                let group = self.resolve_coset(*coset)?;
                if group != self.resolve_coset(ci)? {
                    return Err(mismatch("coset index group mismatch"));
                }
                let rank = group.rank_of_coords(&coords)?;
                entries
                    .get(rank)
                    .cloned()
                    .ok_or(EvalError::OutOfBounds(coords))?
            }
            CosetFor { var, coset, body }
            | CosetRuntimeSum { var, coset, body }
            | CosetStaticSum { var, coset, body } => {
                let coset = *coset;
                let group = self.resolve_coset(coset)?;
                let count = group
                    .len_usize()
                    .ok_or_else(|| invalid("coset order exceeds usize"))?;
                let mut inner = env.clone();
                let program = self.program;
                let mut values = (0..count).map(|rank| {
                    let coords = group.coords_of_rank(rank)?;
                    if matches!(expr.kind, CosetStaticSum { .. }) {
                        let shift = group
                            .superlattice()
                            .to_ambient_coords(&RatVec::from_ints(&coords))?;
                        let arm = body.substitute_coset_var(var, coset, &coords, &shift);
                        self.eval(&arm, params, env)
                    } else {
                        bind(&mut inner, var, Value::Coset { coset, coords });
                        self.eval(body, params, &inner)
                    }
                });
                if matches!(expr.kind, CosetFor { .. }) {
                    Value::CosetTable {
                        coset,
                        entries: values.collect::<EvalResult<_>>()?,
                    }
                } else {
                    let mut acc = values
                        .next()
                        .ok_or_else(|| invalid("empty coset group"))??;
                    for value in values {
                        let op = if matches!(acc, Value::VecR { .. }) {
                            BinaryOp::VecAdd
                        } else {
                            BinaryOp::Add
                        };
                        acc = scalar::binary(program, op, acc, value?)?;
                    }
                    acc
                }
            }
            _ => unreachable!("expected coset_table expression"),
        })
    }

    fn eval_op(&mut self, expr: &Expr, params: &Params, env: &Env) -> EvalResult<Value> {
        use ExprKind::*;
        Ok(match &expr.kind {
            Unary(op, e) => scalar::unary(self.program, *op, self.eval(e, params, env)?)?,
            Binary(op, a, b) => scalar::binary(
                self.program,
                *op,
                self.eval(a, params, env)?,
                self.eval(b, params, env)?,
            )?,
            Tuple(items) => Value::Tuple(
                items
                    .iter()
                    .map(|e| self.eval(e, params, env))
                    .collect::<EvalResult<_>>()?,
            ),
            TupleField(e, i) => {
                let Value::Tuple(items) = self.eval(e, params, env)? else {
                    return Err(mismatch("tuple"));
                };
                items
                    .get(*i)
                    .cloned()
                    .ok_or_else(|| invalid("tuple field"))?
            }
            VecCoord { vec, axis } => {
                let value = self.eval(vec, params, env)?;
                self.vector_coordinate(value, *axis)?
            }
            Assert(kind) => self.assertion(kind, expr.span, params, env)?,
            Call {
                func,
                param_args,
                args,
            } => {
                let values = param_args
                    .iter()
                    .map(|p| affine(p, params))
                    .collect::<EvalResult<Vec<_>>>()?;
                let args = args
                    .iter()
                    .map(|e| self.eval(e, params, env))
                    .collect::<EvalResult<Vec<_>>>()?;
                self.call_inner(func, &values, &args)?
            }
            LetParam { name, value, body } => {
                let Value::Int(n) = self.eval(value, params, env)? else {
                    return Err(mismatch("Int"));
                };
                let mut inner_params = params.clone();
                inner_params.insert(name.clone(), n);
                let mut inner_env = env.clone();
                inner_env.remove(name);
                self.eval(body, &inner_params, &inner_env)?
            }
            WithIndexParams {
                index,
                dom,
                param_names,
                body,
            } => {
                let Binding::Value(value, _) = lookup(env, index)? else {
                    return Err(mismatch("index"));
                };
                let Value::Index {
                    lattice,
                    lattice_coords,
                    ..
                } = value.as_ref()
                else {
                    return Err(mismatch("index"));
                };
                if param_names.len() != lattice_coords.len() {
                    return Err(invalid("WithIndexParams arity mismatch"));
                }
                if *lattice != toric_ir::analytic::domain_lattice(self.program, dom) {
                    return Err(mismatch("index lattice"));
                }
                let mut inner_params = params.clone();
                inner_params.extend(
                    param_names
                        .iter()
                        .cloned()
                        .zip(lattice_coords.iter().copied()),
                );
                self.eval(body, &inner_params, env)?
            }
            _ => unreachable!("expected op expression"),
        })
    }

    fn eval_table(&mut self, expr: &Expr, params: &Params, env: &Env) -> EvalResult<Value> {
        use ExprKind::*;
        Ok(match &expr.kind {
            TableFor { var, dom, body, .. } => {
                let (lattice, d) = self.resolve_dom(dom, params)?;
                let mut entries = BTreeMap::new();
                let mut inner = env.clone();
                for k in points(&d)? {
                    bind(&mut inner, var, self.index_value(lattice, &k)?);
                    entries.insert(k, self.eval(body, params, &inner)?);
                }
                Value::Table(TableValue { lattice, entries })
            }
            TableMatch { var, dom, arms, .. } => {
                let (lattice, d) = self.resolve_dom(dom, params)?;
                let arms = self.eval_arms(arms, params)?;
                let mut entries = BTreeMap::new();
                let mut inner = env.clone();
                for k in points(&d)? {
                    bind(&mut inner, var, self.index_value(lattice, &k)?);
                    let v = self.eval(self.choose_arm(&arms, lattice, &k)?, params, &inner)?;
                    entries.insert(k, v);
                }
                Value::Table(TableValue { lattice, entries })
            }
            RecTable {
                name,
                elem_ty,
                var,
                dom,
                arms,
                ..
            } => {
                let (lattice, dom) = self.resolve_dom(dom, params)?;
                let rec = Rc::new(Recurrence {
                    name: name.clone(),
                    var: var.clone(),
                    elem_ty: elem_ty.as_ref().clone(),
                    lattice,
                    dom,
                    arms: self.eval_arms(arms, params)?,
                    env: env.clone(),
                    params: params.clone(),
                    memo: RefCell::default(),
                    visiting: RefCell::default(),
                    pending: RefCell::default(),
                });
                for k in points(&rec.dom)? {
                    self.rec_point(&rec, &k)?;
                }
                Value::Table(TableValue {
                    lattice,
                    entries: rec.memo.take(),
                })
            }
            Pullback { table, aff } => self.pullback(table, aff, params, env)?,
            PushAdd { table, aff, .. } => self.push_add(table, aff, params, env)?,
            Index { table, index } => {
                self.lookup_table_at(table, TableKey::Index(index), params, env)?
            }
            AffApply { aff, arg } => {
                let key = self.mapped_key(aff, arg, params, env)?;
                self.index_value(self.program.aff_lattices(aff).1, &key)?
            }
            AffIndex { table, aff, index } => {
                let key = self.mapped_key(aff, index, params, env)?;
                let target = self.program.aff_lattices(aff).1;
                self.lookup_table_at(table, TableKey::Mapped(target, key), params, env)?
            }
            _ => unreachable!("expected table expression"),
        })
    }

    fn pullback(
        &mut self,
        table: &Expr,
        aff: &AffExpr,
        params: &Params,
        env: &Env,
    ) -> EvalResult<Value> {
        let Value::Table(src) = self.eval(table, params, env)? else {
            return Err(mismatch("table"));
        };
        let entry = self.cached_morphism(aff, params)?;
        let m = &entry.morphism;
        if m.target().lattice() != &self.program.lattice(src.lattice).lattice {
            return Err(mismatch("morphism target lattice"));
        }
        let (lattice, _) = self.program.aff_lattices(aff);
        let mut entries = BTreeMap::new();
        for k in points(m.source())? {
            let target = entry.map_key(&k)?;
            let value = src
                .get(&target)
                .cloned()
                .ok_or(EvalError::OutOfBounds(target))?;
            entries.insert(k, value);
        }
        Ok(Value::Table(TableValue { lattice, entries }))
    }

    fn push_add(
        &mut self,
        table: &Expr,
        aff: &AffExpr,
        params: &Params,
        env: &Env,
    ) -> EvalResult<Value> {
        let Value::Table(src) = self.eval(table, params, env)? else {
            return Err(mismatch("table"));
        };
        let entry = self.cached_morphism(aff, params)?;
        let m = &entry.morphism;
        let (source, lattice) = self.program.aff_lattices(aff);
        if src.lattice != source {
            return Err(mismatch("morphism source lattice"));
        }
        if !m.target().is_bounded()? || !m.source().is_bounded()? {
            return Err(invalid("push_add requires bounded source and target"));
        }
        let elem = match src.entries.values().next() {
            Some(value) => reduction::value_ty(value),
            None => match self.expr_ty(table, env) {
                Some(Ty::Table { elem, .. }) => Some(*elem),
                _ => None,
            },
        };
        let Some(ty @ (Ty::Int | Ty::Float | Ty::Complex)) = elem else {
            return Err(mismatch("push_add requires a numeric table"));
        };
        let zero = reduction::zero_ty(&ty)?;
        let mut entries = BTreeMap::new();
        for y in points(m.target())? {
            entries.insert(y, zero.clone());
        }
        for x in points(m.source())? {
            let y = entry.map_key(&x)?;
            let value = src.get(&x).cloned().ok_or(EvalError::OutOfBounds(x))?;
            let sum = entries.get_mut(&y).ok_or(EvalError::OutOfBounds(y))?;
            *sum = scalar::binary(self.program, BinaryOp::Add, sum.clone(), value)?;
        }
        Ok(Value::Table(TableValue { lattice, entries }))
    }

    fn eval_geometry(&mut self, expr: &Expr, params: &Params, env: &Env) -> EvalResult<Value> {
        use ExprKind::*;
        Ok(match &expr.kind {
            Sum { var, dom, body } | ClosedSum { var, dom, body } => self.sum(
                var,
                dom,
                body,
                params,
                env,
                matches!(&expr.kind, ClosedSum { .. }),
            )?,
            Card(dom) => {
                let (_, resolved) = self.resolve_dom(dom, params)?;
                let count = resolved
                    .raw_coords()
                    .count_upto(257)?
                    .to_i64()
                    .ok_or_else(|| invalid("cardinality overflow"))?;
                if count < 257 {
                    return Ok(Value::Int(count));
                }
                let brion = self.brion(dom, params)?;
                Value::Int(
                    reduction::eval_poly(&brion.ehrhart_card()?)?
                        .to_i64()
                        .ok_or_else(|| invalid("cardinality overflow"))?,
                )
            }
            PolyDim(poly) => Value::Int(self.resolve_poly(poly, params)?.intrinsic_dim()? as i64),
            HausdorffVol(poly) => {
                Value::Float(self.resolve_poly(poly, params)?.hausdorff_volume()?)
            }
            FacetSum {
                poly,
                facet_poly,
                normal_var,
                body,
            } => self.facet_sum(poly, *facet_poly, normal_var, body, params, env)?,
            Vol(poly) => Value::Float(
                self.resolve_poly(poly, params)?
                    .volume_squared()?
                    .to_f64()
                    .sqrt(),
            ),
            LatticeInvariant { op, lattice } => {
                use toric_ir::LatticeInvariantOp::*;
                let lat = &self.program.lattice(*lattice).lattice;
                match op {
                    MinNormSq => Value::Float(lat.shortest_norm_sq()?.to_f64()),
                    Lambda1 => Value::Float(lat.lambda1()?),
                    PackingRadius => Value::Float(lat.packing_radius()?),
                    KissingNumber => Value::Int(
                        i64::try_from(lat.kissing_number()?)
                            .map_err(|_| invalid("kissing number overflow"))?,
                    ),
                    PackingDensity => Value::Float(lat.packing_density()?),
                }
            }
            LatticeDet(lid) => Value::Float(self.program.lattice(*lid).lattice.det_f64()?),
            FourierEval { poly, arg, inverse } | HausdorffFourierEval { poly, arg, inverse } => {
                let Value::VecR { coords, .. } = self.eval(arg, params, env)? else {
                    return Err(mismatch("Fourier argument"));
                };
                let intrinsic = matches!(&expr.kind, HausdorffFourierEval { .. });
                let fourier = self.fourier(poly, intrinsic, params)?;
                Value::Complex(if *inverse {
                    fourier.eval_inverse(&coords)?
                } else {
                    fourier.eval(&coords)?
                })
            }
            _ => unreachable!("expected geometry expression"),
        })
    }

    // Keep field temporaries off the recursive evaluator's stack for scalar programs.
    fn eval_bandlimited_op(
        &mut self,
        kind: &ExprKind,
        params: &Params,
        env: &Env,
    ) -> EvalResult<Value> {
        use ExprKind::*;
        Ok(match kind {
            BandlimitedScale { scalar, field } => {
                let c = self.eval(scalar, params, env)?.promoted_complex()?;
                self.field(field, params, env)?.scale(c)?
            }
            BandlimitedAdd { lhs, rhs, subtract } => {
                let a = self.field(lhs, params, env)?;
                let b = self.field(rhs, params, env)?;
                a.add(self.program, &b, *subtract)?
            }
            BandlimitedInner { lhs, rhs } => {
                let a = self.field(lhs, params, env)?;
                let b = self.field(rhs, params, env)?;
                let mut sum = Complex::ZERO;
                a.for_each_pair(self.program, &b, |_, x, y| sum = sum + x * y.conj())?;
                Value::Complex(sum * self.program.lattice(a.lattice).lattice.det_f64()?)
            }
            BandlimitedResample { field, out_lattice } => {
                let mut f = self.field(field, params, env)?;
                let lattice = *out_lattice;
                let dom = f.window.at(&self.program.lattice(lattice).lattice)?;
                let mut entries = BTreeMap::new();
                for k in points(&dom)? {
                    let x = self.ambient(lattice, &k)?.to_f64_vec();
                    entries.insert(k, Value::Complex(self.reconstruct(&f, &x)?));
                }
                f.lattice = lattice;
                f.samples = TableValue { lattice, entries };
                Value::Bandlimited(f)
            }
            BandlimitedModulate { field, shift } => {
                let mut f = self.field(field, params, env)?;
                let lat = self.program.lattice(f.lattice);
                let frequency = self.program.space(lat.space).space.gram().mul_vec(shift)?;
                f.poly = f.poly.translate(shift)?;
                f.fourier = PolyFourier::compile(&f.poly)?;
                for (k, val) in &mut f.samples.entries {
                    let x = lat.lattice.to_ambient_coords(&RatVec::from_ints(k))?;
                    let theta = x.dot(&frequency)?;
                    let frac = &theta - &Rat::from_int(theta.floor());
                    *val = Value::Complex(
                        val.complex()? * Complex::exp_i(std::f64::consts::TAU * frac.to_f64()),
                    );
                }
                Value::Bandlimited(f)
            }
            BandlimitedMake {
                poly,
                lattice,
                window,
                samples,
            } => {
                let Value::Table(samples) = self.eval(samples, params, env)? else {
                    return Err(mismatch("samples"));
                };
                if samples.lattice != *lattice {
                    return Err(mismatch("sample lattice"));
                }
                Value::Bandlimited(BandlimitedValue {
                    poly: self.resolve_poly(poly, params)?,
                    lattice: *lattice,
                    window: self.resolve_poly(window, params)?,
                    fourier: self.fourier(poly, false, params)?.clone(),
                    samples,
                })
            }
            BandlimitedEval { field, point } => {
                let field = self.field(field, params, env)?;
                let Value::VecR { coords, .. } = self.eval(point, params, env)? else {
                    return Err(mismatch("field point"));
                };
                Value::Complex(self.reconstruct(&field, &coords)?)
            }
            BandlimitedSamples(field) => {
                let field = self.field(field, params, env)?;
                Value::Table(field.samples)
            }
            BandlimitedMulResample {
                lhs,
                rhs,
                out_lattice,
            } => {
                let lhs = self.field(lhs, params, env)?;
                let rhs = self.field(rhs, params, env)?;
                self.multiply_fields(&lhs, &rhs, *out_lattice)?
            }
            _ => return Err(mismatch("bandlimited operation")),
        })
    }

    fn multiply_fields(
        &self,
        lhs: &BandlimitedValue,
        rhs: &BandlimitedValue,
        lattice: LatticeId,
    ) -> EvalResult<Value> {
        let poly = lhs.poly.minkowski_sum(&rhs.poly)?;
        let window = lhs.window.intersect(&rhs.window)?;
        let d = window.at(&self.program.lattice(lattice).lattice)?;
        let mut entries = BTreeMap::new();
        for k in points(&d)? {
            let x = self.ambient(lattice, &k)?.to_f64_vec();
            entries.insert(
                k,
                Value::Complex(self.reconstruct(lhs, &x)? * self.reconstruct(rhs, &x)?),
            );
        }
        let fourier = PolyFourier::compile(&poly)?;
        Ok(Value::Bandlimited(BandlimitedValue {
            poly,
            window,
            fourier,
            lattice,
            samples: TableValue { lattice, entries },
        }))
    }

    fn field(&mut self, expr: &Expr, params: &Params, env: &Env) -> EvalResult<BandlimitedValue> {
        match self.eval(expr, params, env)? {
            Value::Bandlimited(f) => Ok(f),
            _ => Err(mismatch("bandlimited field")),
        }
    }
    fn reconstruct(&self, field: &BandlimitedValue, x: &[f64]) -> EvalResult<Complex> {
        if x.len() != field.fourier.dim() {
            return Err(mismatch("field point dimension"));
        }
        let mut result = Complex::ZERO;
        for (k, v) in &field.samples.entries {
            let n = self.ambient(field.lattice, k)?.to_f64_vec();
            let delta = x.iter().zip(n).map(|(a, b)| a - b).collect::<Vec<_>>();
            result = result + v.complex()? * field.fourier.eval_inverse(&delta)?;
        }
        Ok(result * self.program.lattice(field.lattice).lattice.det_f64()?)
    }
}

fn integer_coords(k: &RatVec) -> EvalResult<Vec<i64>> {
    k.as_slice()
        .iter()
        .map(|r| {
            if !r.is_integer() {
                return Err(EvalError::OutOfBounds(Vec::new()));
            }
            i64::try_from(r.num()).map_err(|_| invalid("lattice coordinate overflow"))
        })
        .collect()
}

impl BandlimitedValue {
    fn scale(mut self, c: Complex) -> EvalResult<Value> {
        for v in self.samples.entries.values_mut() {
            *v = Value::Complex(v.complex()? * c);
        }
        Ok(Value::Bandlimited(self))
    }

    fn sample(&self, k: &[i64]) -> EvalResult<Complex> {
        self.samples
            .get(k)
            .ok_or_else(|| EvalError::OutOfBounds(k.to_vec()))?
            .complex()
    }

    fn for_each_pair(
        &self,
        program: &Program,
        other: &Self,
        mut visit: impl FnMut(Vec<i64>, Complex, Complex),
    ) -> EvalResult<NncPoly> {
        let lat = &program.lattice(self.lattice).lattice;
        let rhs = &program.lattice(other.lattice).lattice;
        if lat != rhs {
            return Err(mismatch("Bandlimited lattice mismatch"));
        }
        let window = self.window.intersect(&other.window)?;
        for k in points(&window.at(lat)?)? {
            let a = self.sample(&k)?;
            let b = if self.lattice == other.lattice {
                other.sample(&k)?
            } else {
                let x = lat.to_ambient_coords(&RatVec::from_ints(&k))?;
                other.sample(&integer_coords(&rhs.to_lattice_coords(&x)?)?)?
            };
            visit(k, a, b);
        }
        Ok(window)
    }

    fn add(&self, program: &Program, other: &Self, subtract: bool) -> EvalResult<Value> {
        let mut entries = BTreeMap::new();
        let window = self.for_each_pair(program, other, |k, a, b| {
            entries.insert(k, Value::Complex(if subtract { a - b } else { a + b }));
        })?;
        let poly = self.poly.union(&other.poly)?;
        let fourier = PolyFourier::compile(&poly)?;
        let lattice = self.lattice;
        Ok(Value::Bandlimited(Self {
            poly,
            lattice,
            window,
            fourier,
            samples: TableValue { lattice, entries },
        }))
    }
}
