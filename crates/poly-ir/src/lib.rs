//! 3-stage typed Core IR for the `poly` geometric & spectral index-set language.
//!
//! - **Stage 0 (Compile-Time Geometry):** Ambient metric spaces (`SpaceDef`), rational-Gram
//!   lattices (`LatticeDef`), and polytope facet normals.
//! - **Stage 1 (Symbolic Presburger Parameters):** Runtime integer parameters (`ParamDecl`)
//!   appearing affinely in polytope bounds, domain definitions, and geometric predicates.
//! - **Stage 2 (Runtime Computation):** Pointful tables (`TableFor`, `TableMatch`, `RecTable`),
//!   exact affine indexing (`Index`), reductions (`Sum`, `ClosedSum`), spectral kernels
//!   (`FourierEval`), and Nyquist-checked continuous fields (`Bandlimited`).

#![forbid(unsafe_code)]

pub mod analytic;

use std::fmt;

use poly_geom::{
    AmbientSpace, Complex, ConstraintRel, Lattice, ParamHalfSpace, Rat, RatMat, RatVec,
};

/// Byte offset span in source code (optional for programmatically built IR).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub const fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }
}

/// Identifier of an ambient space definition in a `Program`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SpaceId(pub usize);

/// Identifier of a lattice definition in a `Program`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LatticeId(pub usize);

/// Identifier of a named continuous polytope definition in a `Program`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PolyId(pub usize);

/// Identifier of a named discrete domain definition in a `Program`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DomId(pub usize);

/// Symbolic Stage-1 integer parameter declaration.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ParamDecl {
    pub name: String,
    pub span: Span,
}

impl ParamDecl {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            span: Span::default(),
        }
    }
}

/// Linear affine expression over Stage-1 symbolic parameters:
/// `sum_i coeff_i * param_i + constant`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ParamAff {
    pub terms: Vec<(String, i64)>,
    pub constant: i64,
}

impl ParamAff {
    pub fn constant(value: i64) -> Self {
        Self {
            terms: Vec::new(),
            constant: value,
        }
    }

    pub fn var(name: impl Into<String>) -> Self {
        Self {
            terms: vec![(name.into(), 1)],
            constant: 0,
        }
    }

    pub fn new(terms: Vec<(String, i64)>, constant: i64) -> Self {
        Self { terms, constant }
    }
}

/// Linear constraint over Stage-1 symbolic parameters: `lhs <rel> 0`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ParamConstraint {
    pub lhs: ParamAff,
    pub rel: ConstraintRel,
    pub span: Span,
}

impl ParamConstraint {
    pub fn ge(name: impl Into<String>, min_val: i64) -> Self {
        Self {
            lhs: ParamAff::new(vec![(name.into(), 1)], -min_val),
            rel: ConstraintRel::Ge,
            span: Span::default(),
        }
    }

    pub fn le(name: impl Into<String>, max_val: i64) -> Self {
        Self {
            lhs: ParamAff::new(vec![(name.into(), -1)], max_val),
            rel: ConstraintRel::Ge,
            span: Span::default(),
        }
    }
}

/// Stage-0 ambient metric space definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpaceDef {
    pub name: String,
    pub space: AmbientSpace,
    pub span: Span,
}

/// Stage-0 lattice definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LatticeDef {
    pub name: String,
    pub space: SpaceId,
    pub lattice: Lattice,
    pub span: Span,
}

/// Continuous NNC rational polyhedron expression (Stage 0 / Stage 1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolyExpr {
    Ref {
        id: PolyId,
        param_args: Vec<ParamAff>,
    },
    Universe(SpaceId),
    Empty(SpaceId),
    HalfSpaces {
        space: SpaceId,
        param_names: Vec<String>,
        halfspaces: Vec<ParamHalfSpace>,
    },
    Vertices {
        space: SpaceId,
        vertices: Vec<RatVec>,
    },
    BoxClosed {
        space: SpaceId,
        bounds: Vec<(Rat, Rat)>,
    },
    BoxHalfOpen {
        space: SpaceId,
        bounds: Vec<(Rat, Rat)>,
    },
    /// Parametric box `lo_i <= x_i < hi_i` (if `half_open`) or `<= hi_i`.
    ParamBox {
        space: SpaceId,
        bounds: Vec<(ParamAff, ParamAff)>,
        half_open: bool,
    },
    Voronoi(LatticeId),
    Interior(Box<Self>),
    RelInt(Box<Self>),
    Closure(Box<Self>),
    Complement(Box<Self>),
    Intersect(Box<Self>, Box<Self>),
    Union(Box<Self>, Box<Self>),
    Subtract(Box<Self>, Box<Self>),
    Translate {
        poly: Box<Self>,
        shift: RatVec,
    },
    Scale {
        poly: Box<Self>,
        factor: Rat,
    },
    /// Symbolic positive integer dilation `param * poly` (scales constant RHS terms by `param`).
    DilateParam {
        poly: Box<Self>,
        param: String,
    },
    MinkowskiSum(Box<Self>, Box<Self>),
    MinkowskiDiff(Box<Self>, Box<Self>),
}

/// Named continuous polyhedron definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolyDef {
    pub name: String,
    pub space: SpaceId,
    pub params: Vec<ParamDecl>,
    pub param_constraints: Vec<ParamConstraint>,
    pub expr: PolyExpr,
    pub span: Span,
}

/// Discrete Presburger lattice domain expression `D ⊆ L` (Stage 1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DomExpr {
    Ref {
        id: DomId,
        param_args: Vec<ParamAff>,
    },
    PolyAtLattice {
        poly: PolyExpr,
        lattice: LatticeId,
    },
    Empty(LatticeId),
    Universe(LatticeId),
    Intersect(Box<Self>, Box<Self>),
    Union(Box<Self>, Box<Self>),
    Subtract(Box<Self>, Box<Self>),
    Translate {
        dom: Box<Self>,
        shift: RatVec,
    },
}

/// Named discrete lattice domain definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomDef {
    pub name: String,
    pub lattice: LatticeId,
    pub params: Vec<ParamDecl>,
    pub param_constraints: Vec<ParamConstraint>,
    pub expr: DomExpr,
    pub span: Span,
}

/// Compile-time geometric proof obligation / `static_assert!`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GeoPredicate {
    Packs {
        poly: PolyExpr,
        lattice: LatticeId,
        span: Span,
    },
    Tiles {
        poly: PolyExpr,
        lattice: LatticeId,
        level: usize,
        span: Span,
    },
    DomSubset {
        sub: DomExpr,
        sup: DomExpr,
        span: Span,
    },
    DomDisjoint {
        lhs: DomExpr,
        rhs: DomExpr,
        span: Span,
    },
    DomPartition {
        target: DomExpr,
        pieces: Vec<DomExpr>,
        span: Span,
    },
}

impl GeoPredicate {
    pub fn span(&self) -> Span {
        match self {
            Self::Packs { span, .. }
            | Self::Tiles { span, .. }
            | Self::DomSubset { span, .. }
            | Self::DomDisjoint { span, .. }
            | Self::DomPartition { span, .. } => *span,
        }
    }
}

/// A proof obligation quantified over integer parameters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamStaticAssert {
    pub params: Vec<ParamDecl>,
    pub param_constraints: Vec<ParamConstraint>,
    pub predicate: GeoPredicate,
    pub span: Span,
}

/// Decoupled physical storage layout strategy (Decision 4 in `LANGUAGE_DESIGN.md`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum LayoutHint {
    /// Coset-split + skewed `FixedBox` affine indexing (default).
    #[default]
    Affine,
    /// Zero-padding exact Ehrhart lexicographic ranking via `ehrhart_lex_rank`.
    Packed,
    /// Explicit affine storage map `k -> M * k + offset`, statically checked for injectivity.
    Custom { matrix: RatMat, offset: RatVec },
}

/// Optional user schedule hint for `TableFor` / `RecTable` lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScheduleHint {
    /// Tile the outer band with constant tile sizes.
    Tile(Vec<usize>),
    /// Explicit affine schedule matrix (rows are schedule dimensions applied to lattice coords).
    Affine(RatMat),
}

/// Static type in `poly-ir`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Int,
    Float,
    Complex,
    Bool,
    /// Continuous ambient coordinate vector `R^dim`.
    VecR {
        space: SpaceId,
        dim: usize,
    },
    /// Discrete index point residing in `dom`.
    Index(DomExpr),
    /// Pointful memoized table `dom => elem` with decoupled physical storage layout.
    Table {
        dom: DomExpr,
        elem: Box<Self>,
        layout: LayoutHint,
    },
    /// Continuous `P`-bandlimited function stored as samples on `W @ L` (`packs(P, L*)`).
    Bandlimited {
        poly: PolyExpr,
        lattice: LatticeId,
        window: PolyExpr,
    },
    Tuple(Vec<Self>),
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int => write!(f, "Int"),
            Self::Float => write!(f, "Float"),
            Self::Complex => write!(f, "Complex"),
            Self::Bool => write!(f, "Bool"),
            Self::VecR { dim, .. } => write!(f, "R^{dim}"),
            Self::Index(_) => write!(f, "Index<Dom>"),
            Self::Table { elem, .. } => write!(f, "Dom => {elem}"),
            Self::Bandlimited { .. } => write!(f, "Bandlimited<P, L, W>"),
            Self::Tuple(items) => {
                write!(f, "(")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{item}")?;
                }
                write!(f, ")")
            }
        }
    }
}

/// Affine index expression in ambient coordinates for statically verified `table[index]`.
///
/// Represents `sum_k (mat_k * var_k) + sum_p (param_vec_p * p) + offset`, where each
/// `var_k` is an in-scope discrete `Index` variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexExpr {
    pub var_terms: Vec<(String, RatMat)>,
    pub param_terms: Vec<(String, RatVec)>,
    pub offset: RatVec,
    pub span: Span,
}

impl IndexExpr {
    /// Identity reference to an in-scope index variable `var` of dimension `dim`.
    pub fn var(name: impl Into<String>, dim: usize) -> Self {
        Self {
            var_terms: vec![(name.into(), RatMat::identity(dim))],
            param_terms: Vec::new(),
            offset: RatVec::zeros(dim),
            span: Span::default(),
        }
    }

    /// Shifted reference `var + offset` (e.g., `n + [-1, 0]` for `dp[i - 1, j]`).
    pub fn shifted(name: impl Into<String>, offset: RatVec) -> Self {
        let dim = offset.len();
        Self {
            var_terms: vec![(name.into(), RatMat::identity(dim))],
            param_terms: Vec::new(),
            offset,
            span: Span::default(),
        }
    }

    /// Constant point index in ambient coordinates.
    pub fn constant(point: RatVec) -> Self {
        Self {
            var_terms: Vec::new(),
            param_terms: Vec::new(),
            offset: point,
            span: Span::default(),
        }
    }
}

/// Unary scalar/complex/vector operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    Neg,
    Not,
    Conj,
    Re,
    Im,
    Norm,
    Exp,
    /// `exp(i * theta)` mapping `Float -> Complex`.
    ExpI,
    Sin,
    Cos,
    Sqrt,
    IntToFloat,
    FloatToComplex,
}

/// Binary scalar/complex/vector operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    /// Inner product `<lhs, rhs>_G` in the ambient space of `VecR` operands.
    Dot,
    /// Vector addition `VecR + VecR -> VecR`.
    VecAdd,
    /// Vector subtraction `VecR - VecR -> VecR`.
    VecSub,
    /// Vector scaling `Float * VecR -> VecR`.
    VecScale,
}

/// Function argument declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArgDecl {
    pub name: String,
    pub ty: Ty,
    pub span: Span,
}

impl ArgDecl {
    pub fn new(name: impl Into<String>, ty: Ty) -> Self {
        Self {
            name: name.into(),
            ty,
            span: Span::default(),
        }
    }
}

/// Stage-2 runtime expression node.
#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

impl Expr {
    pub fn new(kind: ExprKind) -> Self {
        Self {
            kind,
            span: Span::default(),
        }
    }

    pub fn with_span(kind: ExprKind, span: Span) -> Self {
        Self { kind, span }
    }

    pub fn int(v: i64) -> Self {
        Self::new(ExprKind::IntLit(v))
    }

    pub fn float(v: f64) -> Self {
        Self::new(ExprKind::FloatLit(v))
    }

    pub fn complex(v: Complex) -> Self {
        Self::new(ExprKind::ComplexLit(v))
    }

    pub fn var(name: impl Into<String>) -> Self {
        Self::new(ExprKind::Var(name.into()))
    }

    pub fn param(name: impl Into<String>) -> Self {
        Self::new(ExprKind::ParamRef(name.into()))
    }

    pub fn unary(op: UnaryOp, operand: Self) -> Self {
        Self::new(ExprKind::Unary(op, Box::new(operand)))
    }

    pub fn binary(op: BinaryOp, lhs: Self, rhs: Self) -> Self {
        Self::new(ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)))
    }
}

/// Expression variants in `poly-ir`.
#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    IntLit(i64),
    FloatLit(f64),
    ComplexLit(Complex),
    BoolLit(bool),
    VecLit {
        space: SpaceId,
        elements: Vec<Expr>,
    },
    /// Reference to a Stage-1 symbolic integer parameter as a runtime `Int`.
    ParamRef(String),
    /// Reference to an in-scope value or index variable.
    Var(String),
    /// Integer lattice coordinate `k_axis` of an in-scope `Index` variable (`-> Int`).
    LatticeCoord {
        var: String,
        axis: usize,
    },
    /// Ambient continuous coordinate vector of an in-scope `Index` variable (`-> VecR`).
    IndexToVecR(String),
    Unary(UnaryOp, Box<Expr>),
    Binary(BinaryOp, Box<Expr>, Box<Expr>),
    Let {
        name: String,
        ty: Option<Ty>,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    If {
        cond: Box<Expr>,
        then_br: Box<Expr>,
        else_br: Box<Expr>,
    },
    Tuple(Vec<Expr>),
    TupleField(Box<Expr>, usize),
    Call {
        func: String,
        param_args: Vec<ParamAff>,
        args: Vec<Expr>,
    },
    /// Data-parallel table comprehension: `for var in dom => body`.
    TableFor {
        var: String,
        dom: DomExpr,
        body: Box<Expr>,
        layout: LayoutHint,
    },
    /// Piecewise total table constructor: `match var in dom { | arm_dom => arm_expr, ... }`.
    TableMatch {
        var: String,
        dom: DomExpr,
        arms: Vec<(DomExpr, Expr)>,
        layout: LayoutHint,
    },
    /// Declarative self-referential recurrence table checked for acyclicity via `isl`.
    RecTable {
        name: String,
        elem_ty: Box<Ty>,
        var: String,
        dom: Box<DomExpr>,
        arms: Vec<(DomExpr, Expr)>,
        layout: LayoutHint,
        schedule_hint: Option<ScheduleHint>,
    },
    /// Statically bounds-checked affine table lookup `table[index]`.
    Index {
        table: Box<Expr>,
        index: IndexExpr,
    },
    /// General reduction `sum var in dom => body` over `Int`, `Float`, or `Complex`.
    Sum {
        var: String,
        dom: DomExpr,
        body: Box<Expr>,
    },
    /// Guaranteed O(1) Discrete Brion / Barvinok symbolic reduction `closed_sum var in dom => body`.
    ClosedSum {
        var: String,
        dom: DomExpr,
        body: Box<Expr>,
    },
    /// Exact O(1) Ehrhart cardinality `card(dom) -> Int`.
    Card(DomExpr),
    /// Exact continuous Euclidean volume `vol(poly) -> Float`.
    Vol(PolyExpr),
    /// Exact lattice determinant `det(L) -> Float`.
    LatticeDet(LatticeId),
    /// Compiled singularity-free polytope Fourier kernel `fourier(poly)(arg)` (`inverse=false`)
    /// or `inv_fourier(poly)(arg)` (`inverse=true`).
    FourierEval {
        poly: PolyExpr,
        arg: Box<Expr>,
        inverse: bool,
    },
    /// Construct `Bandlimited<P, L, W>` from samples `(W @ L) => Complex` (proves `packs(P, L*)`).
    BandlimitedMake {
        poly: PolyExpr,
        lattice: LatticeId,
        window: PolyExpr,
        samples: Box<Expr>,
    },
    /// Continuous Shannon reconstruction `field.eval(point) -> Complex` (Robins Thm. 15.5).
    BandlimitedEval {
        field: Box<Expr>,
        point: Box<Expr>,
    },
    /// Extract underlying sample table `(W @ L) => Complex`.
    BandlimitedSamples(Box<Expr>),
    /// Pointwise product resampled onto `out_lattice` with Minkowski-sum bandwidth `P + Q`
    /// (proves `packs(P + Q, out_lattice*)`, Robins Lemma 15.2).
    BandlimitedMulResample {
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        out_lattice: LatticeId,
    },
}

/// Top-level function definition in a `Program`.
#[derive(Clone, Debug, PartialEq)]
pub struct FuncDef {
    pub name: String,
    pub params: Vec<ParamDecl>,
    pub param_constraints: Vec<ParamConstraint>,
    pub geo_obligations: Vec<GeoPredicate>,
    pub args: Vec<ArgDecl>,
    pub ret_ty: Ty,
    pub body: Expr,
    pub span: Span,
}

/// Self-contained `poly-ir` program/module.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Program {
    pub spaces: Vec<SpaceDef>,
    pub lattices: Vec<LatticeDef>,
    pub polys: Vec<PolyDef>,
    pub doms: Vec<DomDef>,
    pub static_asserts: Vec<GeoPredicate>,
    pub param_static_asserts: Vec<ParamStaticAssert>,
    pub functions: Vec<FuncDef>,
}

impl Program {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_space(&mut self, name: impl Into<String>, space: AmbientSpace) -> SpaceId {
        let id = SpaceId(self.spaces.len());
        self.spaces.push(SpaceDef {
            name: name.into(),
            space,
            span: Span::default(),
        });
        id
    }

    pub fn add_lattice(
        &mut self,
        name: impl Into<String>,
        space: SpaceId,
        lattice: Lattice,
    ) -> LatticeId {
        let id = LatticeId(self.lattices.len());
        self.lattices.push(LatticeDef {
            name: name.into(),
            space,
            lattice,
            span: Span::default(),
        });
        id
    }

    pub fn add_poly(
        &mut self,
        name: impl Into<String>,
        space: SpaceId,
        params: Vec<ParamDecl>,
        expr: PolyExpr,
    ) -> PolyId {
        self.add_poly_constrained(name, space, params, Vec::new(), expr)
    }

    pub fn add_poly_constrained(
        &mut self,
        name: impl Into<String>,
        space: SpaceId,
        params: Vec<ParamDecl>,
        param_constraints: Vec<ParamConstraint>,
        expr: PolyExpr,
    ) -> PolyId {
        let id = PolyId(self.polys.len());
        self.polys.push(PolyDef {
            name: name.into(),
            space,
            params,
            param_constraints,
            expr,
            span: Span::default(),
        });
        id
    }

    pub fn add_dom(
        &mut self,
        name: impl Into<String>,
        lattice: LatticeId,
        params: Vec<ParamDecl>,
        expr: DomExpr,
    ) -> DomId {
        self.add_dom_constrained(name, lattice, params, Vec::new(), expr)
    }

    pub fn add_dom_constrained(
        &mut self,
        name: impl Into<String>,
        lattice: LatticeId,
        params: Vec<ParamDecl>,
        param_constraints: Vec<ParamConstraint>,
        expr: DomExpr,
    ) -> DomId {
        let id = DomId(self.doms.len());
        self.doms.push(DomDef {
            name: name.into(),
            lattice,
            params,
            param_constraints,
            expr,
            span: Span::default(),
        });
        id
    }

    pub fn add_static_assert(&mut self, pred: GeoPredicate) {
        self.static_asserts.push(pred);
    }

    pub fn add_param_static_assert(&mut self, assertion: ParamStaticAssert) {
        self.param_static_asserts.push(assertion);
    }

    pub fn total_static_asserts(&self) -> usize {
        self.static_asserts.len() + self.param_static_asserts.len()
    }

    pub fn add_function(&mut self, func: FuncDef) {
        self.functions.push(func);
    }

    pub fn space(&self, id: SpaceId) -> &SpaceDef {
        &self.spaces[id.0]
    }

    pub fn lattice(&self, id: LatticeId) -> &LatticeDef {
        &self.lattices[id.0]
    }

    pub fn poly(&self, id: PolyId) -> &PolyDef {
        &self.polys[id.0]
    }

    pub fn dom(&self, id: DomId) -> &DomDef {
        &self.doms[id.0]
    }

    pub fn function(&self, name: &str) -> Option<&FuncDef> {
        self.functions.iter().find(|f| f.name == name)
    }
}
