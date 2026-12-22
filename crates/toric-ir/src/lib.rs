//! 3-stage typed Core IR for the `toric` geometric & spectral index-set language.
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
mod format;

use std::fmt;

pub use toric_geom::{AffCoordMode, ConstraintRel, ParamHalfSpace, PresburgerExpr, PresburgerPred};
use toric_geom::{AmbientSpace, Complex, Lattice, Rat, RatMat, RatVec};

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

/// Handle to a finite lattice quotient.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct CosetId(pub usize);

/// Stage-0 finite lattice quotient `superlattice / sublattice` (`sublattice ⊆ superlattice`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CosetDef {
    pub name: String,
    pub superlattice: LatticeId,
    pub sublattice: LatticeId,
    pub span: Span,
}

/// Identifier of a named continuous polytope definition in a `Program`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PolyId(pub usize);

/// Identifier of a named discrete domain definition in a `Program`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DomId(pub usize);

/// Identifier of a named Stage-1 affine morphism definition in a `Program`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AffId(pub usize);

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
    /// Whether this value references the symbolic parameter `param`.
    pub fn mentions_param(&self, param: &str) -> bool {
        self.terms
            .iter()
            .any(|(name, coeff)| *coeff != 0 && name == param)
    }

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

    /// Substitute formal Stage-1 parameters `params` with `args`.
    pub fn substitute_params(&self, params: &[ParamDecl], args: &[Self]) -> Self {
        let mut constant = self.constant;
        let mut combined = std::collections::BTreeMap::<String, i64>::new();
        for (name, coeff) in &self.terms {
            if let Some(idx) = params.iter().position(|p| p.name == *name)
                && let Some(arg) = args.get(idx)
            {
                constant += coeff * arg.constant;
                for (arg_name, arg_c) in &arg.terms {
                    *combined.entry(arg_name.clone()).or_insert(0) += coeff * arg_c;
                }
            } else {
                *combined.entry(name.clone()).or_insert(0) += *coeff;
            }
        }
        Self {
            terms: combined.into_iter().filter(|(_, c)| *c != 0).collect(),
            constant,
        }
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
    /// Relative boundary `closure(P) \ rel_int(P)`.
    Boundary(Box<Self>),
    /// Closed convex hull `hull(P)`.
    ConvexHull(Box<Self>),
    /// Polar dual with respect to the ambient Gram matrix.
    Polar(Box<Self>),
    Complement(Box<Self>),
    Intersect(Box<Self>, Box<Self>),
    Union(Box<Self>, Box<Self>),
    Subtract(Box<Self>, Box<Self>),
    /// Symbolic shift `poly ± g` by a static `coset_sum` variable `var` (`sign` is 1 or -1).
    ShiftCoset {
        poly: Box<Self>,
        var: String,
        sign: i8,
    },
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
    /// Discrete Presburger comprehension `{ [x_0, ..., x_{d-1}] in lattice | pred }`.
    Presburger {
        lattice: LatticeId,
        param_names: Vec<String>,
        pred: PresburgerPred,
    },
    /// Restrict a domain to a commensurate sublattice (`dom @ sublattice`).
    Sublattice {
        dom: Box<Self>,
        sublattice: LatticeId,
    },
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
    /// Symbolic shift `dom ± g` by a static `coset_sum` variable `var` (`sign` is 1 or -1).
    ShiftCoset {
        dom: Box<Self>,
        var: String,
        sign: i8,
    },
    Translate {
        dom: Box<Self>,
        shift: RatVec,
    },
    /// Image of a subdomain `dom` under a Stage-1 morphism `aff` (`aff.image(dom)`).
    Image {
        aff: Box<AffExpr>,
        dom: Box<Self>,
    },
    /// Preimage of a target subset `dom` under a Stage-1 morphism `aff` (`aff.preimage(dom)`).
    Preimage {
        aff: Box<AffExpr>,
        dom: Box<Self>,
    },
    /// Fiber (point preimage) `aff.fiber(point) = { x in source(aff) | aff(x) == point }`.
    Fiber {
        aff: Box<AffExpr>,
        point: Vec<ParamAff>,
    },
}

/// Construct a canonical Stage-1 parameter name for a promoted `Index` coordinate.
pub fn format_fiber_param(var: &str, uid: usize, axis: usize) -> String {
    format!("__fib_{var}__{uid}_{axis}")
}

/// Parse a canonical Stage-1 parameter name created by [`format_fiber_param`].
pub fn parse_fiber_param(name: &str) -> Option<(&str, usize, usize)> {
    let rest = name.strip_prefix("__fib_")?;
    let (var, tail) = rest.rsplit_once("__")?;
    if var.is_empty() {
        return None;
    }
    let (uid, axis) = tail.split_once('_')?;
    Some((var, uid.parse().ok()?, axis.parse().ok()?))
}

/// Stage-1 piecewise quasi-affine morphism expression `source -> target`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AffExpr {
    /// Reference to a declared `AffDef` with Stage-1 affine parameter arguments.
    Ref {
        id: AffId,
        param_args: Vec<ParamAff>,
    },
    /// Identity morphism `Aff::id(dom)` (`dom -> dom`).
    Identity(Box<DomExpr>),
    /// Quasi-affine literal `[i, j] -> [...]` (`Component`) or `ambient [x, y] -> [...]` (`Ambient`).
    QuasiAffine {
        source: Box<DomExpr>,
        target: Box<DomExpr>,
        param_names: Vec<String>,
        outputs: Vec<PresburgerExpr>,
        mode: AffCoordMode,
    },
    /// Piecewise morphism `match [i, j] in source { | arm_dom => arm_aff, ... }`.
    Piecewise {
        source: Box<DomExpr>,
        target: Box<DomExpr>,
        arms: Vec<(DomExpr, Self)>,
    },
    /// Sequential composition `first.then(second)` (`x -> second(first(x))`).
    Then(Box<Self>, Box<Self>),
    /// Inverse `aff.inv()` (`target -> source`, requires bijectivity onto `target`).
    Inverse(Box<Self>),
    /// Source restriction `aff.restrict(subdomain)` (`subdomain -> target`).
    Restrict {
        aff: Box<Self>,
        subdomain: Box<DomExpr>,
    },
    /// Narrow declared codomain to exact image `aff.onto_image()`.
    OntoImage(Box<Self>),
    /// Replace declared codomain `aff.with_target(target)` (requires `image(aff) ⊆ target`).
    WithTarget {
        aff: Box<Self>,
        target: Box<DomExpr>,
    },
}

/// Named Stage-1 piecewise quasi-affine morphism definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AffDef {
    pub name: String,
    pub params: Vec<ParamDecl>,
    pub param_constraints: Vec<ParamConstraint>,
    pub source: DomExpr,
    pub target: DomExpr,
    pub expr: AffExpr,
    pub span: Span,
}

/// Named discrete lattice domain definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomDef {
    pub name: String,
    pub lattice: LatticeId,
    pub params: Vec<ParamDecl>,
    pub param_constraints: Vec<ParamConstraint>,
    pub expr: DomExpr,
    pub default_layout: LayoutHint,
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
    AffInjective {
        aff: AffExpr,
        span: Span,
    },
    AffSurjective {
        aff: AffExpr,
        span: Span,
    },
    AffBijective {
        aff: AffExpr,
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
            | Self::DomPartition { span, .. }
            | Self::AffInjective { span, .. }
            | Self::AffSurjective { span, .. }
            | Self::AffBijective { span, .. } => *span,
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
    /// Coset-split multi-buffer layout over `sublattice ⊆ D.lattice()`.
    Coset { sublattice: LatticeId },
    /// Explicit affine storage map `k -> M * k + offset`, statically checked for injectivity.
    Custom { matrix: RatMat, offset: RatVec },
    /// Verified CuTe-style Stage-1 morphism layout `#[layout(custom(aff))]`.
    CustomAff(Box<AffExpr>),
}

/// Optional user schedule hint for `RecTable` lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScheduleHint {
    /// Tile the outer band with constant tile sizes.
    Tile(Vec<usize>),
    /// Explicit affine schedule matrix (rows are schedule dimensions applied to lattice coords).
    Affine(RatMat),
    /// First-class Stage-1 morphism schedule `#[schedule(aff)]`, optionally composed with `#[tile(...)]`.
    Morph {
        aff: Box<AffExpr>,
        tile: Option<Vec<usize>>,
    },
}

/// Static type in `toric-ir`.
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
    /// Element of the Stage-0 quotient group `L_fine / L_coarse`.
    Coset(CosetId),
    /// Dense finite table indexed by every coset of `L_fine / L_coarse`.
    CosetTable {
        coset: CosetId,
        elem: Box<Self>,
    },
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
            Self::Coset(_) => write!(f, "Coset"),
            Self::CosetTable { elem, .. } => write!(f, "Coset => {elem}"),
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
    /// Replace free uses of a static coset variable with its representative.
    pub fn substitute_coset_var(
        &self,
        var: &str,
        coset: CosetId,
        coords: &[i64],
        shift: &RatVec,
    ) -> Self {
        let mut result = self.clone();
        Substitution::Coset {
            var,
            coset,
            coords,
            shift,
        }
        .index(&mut result);
        result
    }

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
    /// Exact squared norm (`|z|^2`, `<v, v>_G`, or `||f||_{L^2}^2`) without square-root roundoff.
    NormSq,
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

/// Stage-0 geometry-of-numbers invariant on a full-rank lattice.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LatticeInvariantOp {
    /// Exact minimum nonzero squared norm `min_{v in L \ {0}} ||v||_G^2 -> Float`.
    MinNormSq,
    /// First successive minimum `lambda_1(L) -> Float`.
    Lambda1,
    /// Sphere packing radius `rho(L) = lambda_1(L) / 2 -> Float`.
    PackingRadius,
    /// Kissing number `tau(L) -> Int`.
    KissingNumber,
    /// Sphere packing density `Delta(L) = vol_d(B(rho(L))) / det(L) -> Float`.
    PackingDensity,
}

/// Runtime assertion payload returning `()` (`Ty::Tuple(vec![])`).
#[derive(Clone, Debug, PartialEq)]
pub enum AssertKind {
    /// `assert!(cond)`
    Bool(Box<Expr>),
    /// `assert_eq!(lhs, rhs)`
    Eq(Box<Expr>, Box<Expr>),
    /// `assert_near!(lhs, rhs, tol)` over `Float`, `Complex`, or `VecR`.
    Near {
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        tol: Box<Expr>,
    },
}

/// Top-level executable test block `test "name" { ... }`.
#[derive(Clone, Debug, PartialEq)]
pub struct TestDef {
    pub name: String,
    pub body: Expr,
    pub span: Span,
}

/// Expression variants in `toric-ir`.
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
    /// Canonical Stage-0 representative in superlattice integer basis coordinates.
    CosetLit {
        coset: CosetId,
        coords: Vec<i64>,
    },
    /// Finite quotient cardinality `card(C)` / `order(C) -> Int`.
    CosetOrder(CosetId),
    /// Identity coset `zero(C)`.
    CosetZero(CosetId),
    /// Project a point on a sublattice of the superlattice via `C(index)`.
    CosetProject {
        coset: CosetId,
        index: IndexExpr,
    },
    /// Canonical representative ambient vector `g.offset() -> VecR`.
    CosetToVecR(Box<Expr>),
    /// Pontryagin character `exp(∓2*pi*i * (<r_g, r_gamma>_G mod 1)) -> Complex`.
    CosetCharacter {
        primal: Box<Expr>,
        dual: Box<Expr>,
        inverse: bool,
    },
    /// Finite quotient table comprehension `for var in coset => body`.
    CosetFor {
        var: String,
        coset: CosetId,
        body: Box<Expr>,
    },
    /// Total finite quotient table lookup `table[index]`.
    CosetIndex {
        table: Box<Expr>,
        index: Box<Expr>,
    },
    /// Runtime reduction `sum var in coset => body`.
    CosetRuntimeSum {
        var: String,
        coset: CosetId,
        body: Box<Expr>,
    },
    /// Compile-time unrolled `coset_sum var in coset => body`, allowing `var` in `ShiftCoset`.
    CosetStaticSum {
        var: String,
        coset: CosetId,
        body: Box<Expr>,
    },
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
    /// Unpack a runtime `Int` value as a scoped Stage-1 symbolic parameter in `body`.
    LetParam {
        name: String,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    /// Promote the integer lattice coordinates of an in-scope `Index<dom>` variable
    /// into scoped Stage-1 symbolic parameters `param_names` inside `body`.
    WithIndexParams {
        index: String,
        dom: Box<DomExpr>,
        param_names: Vec<String>,
        body: Box<Expr>,
    },
    If {
        cond: Box<Expr>,
        then_br: Box<Expr>,
        else_br: Box<Expr>,
    },
    Tuple(Vec<Expr>),
    TupleField(Box<Expr>, usize),
    /// Coordinate `axis` of a continuous `VecR` vector (`-> Float`).
    VecCoord {
        vec: Box<Expr>,
        axis: usize,
    },
    /// Runtime assertion (`assert!`, `assert_eq!`, `assert_near!`) evaluating to `()`.
    Assert(AssertKind),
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
    /// Apply a Stage-1 morphism `aff` to an affine source index expression (`-> Index<target>`).
    AffApply {
        aff: Box<AffExpr>,
        arg: IndexExpr,
    },
    /// Statically verified morphism table lookup `table[aff(index)]`.
    AffIndex {
        table: Box<Expr>,
        aff: Box<AffExpr>,
        index: IndexExpr,
    },
    /// Contravariant zero-copy pullback view `table.at(aff)` (`source(aff) => Elem`).
    Pullback {
        table: Box<Expr>,
        aff: Box<AffExpr>,
    },
    /// Covariant additive pushforward / scatter-free adjoint `table.push_add(aff)` (`target(aff) => Elem`).
    PushAdd {
        table: Box<Expr>,
        aff: Box<AffExpr>,
        layout: LayoutHint,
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
    /// Intrinsic dimension `dim(poly)`, or -1 for the empty set.
    PolyDim(PolyExpr),
    /// Intrinsic Hausdorff measure of the top stratum.
    HausdorffVol(PolyExpr),
    /// Exact lattice determinant `det(L) -> Float`.
    LatticeDet(LatticeId),
    /// Compiled singularity-free polytope Fourier kernel `fourier(poly)(arg)` (`inverse=false`)
    /// or `inv_fourier(poly)(arg)` (`inverse=true`).
    FourierEval {
        poly: PolyExpr,
        arg: Box<Expr>,
        inverse: bool,
    },
    /// Top-stratum Hausdorff Fourier kernel, forward or inverse.
    HausdorffFourierEval {
        poly: PolyExpr,
        arg: Box<Expr>,
        inverse: bool,
    },
    /// Unroll `facet_sum (F, n) in poly => body` with facet placeholder
    /// `facet_poly` and outward unit normal `normal_var` bound in the body.
    FacetSum {
        poly: PolyExpr,
        facet_poly: PolyId,
        normal_var: String,
        body: Box<Expr>,
    },
    /// Geometry-of-numbers lattice invariant (`KissingNumber -> Int`, others `-> Float`).
    LatticeInvariant {
        op: LatticeInvariantOp,
        lattice: LatticeId,
    },
    /// Scalar multiplication `scalar * field -> Bandlimited<P, L, W>`.
    BandlimitedScale {
        scalar: Box<Expr>,
        field: Box<Expr>,
    },
    /// Sum or difference on the same lattice (`-> Bandlimited<P | Q, L, W1 & W2>`).
    BandlimitedAdd {
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        subtract: bool,
    },
    /// Parseval inner product `<lhs, rhs>_{L^2} -> Complex` (Robins Thm. 15.2).
    BandlimitedInner {
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    /// Resample onto `out_lattice` (`-> Bandlimited<P, out_lattice, W>`, proves `packs(P, out_lattice*)`).
    BandlimitedResample {
        field: Box<Expr>,
        out_lattice: LatticeId,
    },
    /// Modulate by `exp(2*pi*i * <shift, x>_G)` (`-> Bandlimited<P + shift, L, W>`).
    BandlimitedModulate {
        field: Box<Expr>,
        shift: RatVec,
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

impl PolyExpr {
    /// Whether this value references the symbolic parameter `param`.
    pub fn mentions_param(&self, param: &str) -> bool {
        match self {
            Self::Ref { param_args, .. } => param_args.iter().any(|a| a.mentions_param(param)),
            Self::HalfSpaces {
                param_names,
                halfspaces,
                ..
            } => param_names
                .iter()
                .position(|n| n == param)
                .is_some_and(|idx| {
                    halfspaces.iter().any(|h| {
                        h.param_coeffs
                            .as_slice()
                            .get(idx)
                            .is_some_and(|c| !c.is_zero())
                    })
                }),
            Self::ParamBox { bounds, .. } => bounds
                .iter()
                .any(|(lo, hi)| lo.mentions_param(param) || hi.mentions_param(param)),
            Self::DilateParam { poly, param: p } => p == param || poly.mentions_param(param),
            Self::Interior(poly)
            | Self::RelInt(poly)
            | Self::Closure(poly)
            | Self::Boundary(poly)
            | Self::ConvexHull(poly)
            | Self::Polar(poly)
            | Self::Complement(poly)
            | Self::ShiftCoset { poly, .. }
            | Self::Translate { poly, .. }
            | Self::Scale { poly, .. } => poly.mentions_param(param),
            Self::Intersect(a, b)
            | Self::Union(a, b)
            | Self::Subtract(a, b)
            | Self::MinkowskiSum(a, b)
            | Self::MinkowskiDiff(a, b) => a.mentions_param(param) || b.mentions_param(param),
            Self::Universe(_)
            | Self::Empty(_)
            | Self::Vertices { .. }
            | Self::BoxClosed { .. }
            | Self::BoxHalfOpen { .. }
            | Self::Voronoi(_) => false,
        }
    }

    /// Replace free uses of a static coset variable with its representative.
    pub fn substitute_coset_var(
        &self,
        var: &str,
        coset: CosetId,
        coords: &[i64],
        shift: &RatVec,
    ) -> Self {
        let mut result = self.clone();
        Substitution::Coset {
            var,
            coset,
            coords,
            shift,
        }
        .poly(&mut result);
        result
    }

    /// Replace free, unparameterized references to `target` with `replacement`.
    pub fn substitute_poly_ref(&self, target: PolyId, replacement: &PolyExpr) -> Self {
        let mut result = self.clone();
        Substitution::Poly {
            target,
            replacement,
        }
        .poly(&mut result);
        result
    }

    /// Substitute formal Stage-1 parameters `params` with `args`.
    pub fn substitute_params(&self, params: &[ParamDecl], args: &[ParamAff]) -> Self {
        if params.is_empty() {
            return self.clone();
        }
        let sub = |p: &Self| Box::new(p.substitute_params(params, args));
        match self {
            Self::Ref { id, param_args } => Self::Ref {
                id: *id,
                param_args: param_args
                    .iter()
                    .map(|a| a.substitute_params(params, args))
                    .collect(),
            },
            Self::ParamBox {
                space,
                bounds,
                half_open,
            } => Self::ParamBox {
                space: *space,
                bounds: bounds
                    .iter()
                    .map(|(lo, hi)| {
                        (
                            lo.substitute_params(params, args),
                            hi.substitute_params(params, args),
                        )
                    })
                    .collect(),
                half_open: *half_open,
            },
            Self::DilateParam { poly, param } => {
                let inner = sub(poly);
                if let Some(idx) = params.iter().position(|p| p.name == *param)
                    && let Some(arg) = args.get(idx)
                {
                    if arg.terms.is_empty() {
                        return Self::Scale {
                            poly: inner,
                            factor: Rat::from(arg.constant),
                        };
                    }
                    if arg.constant == 0 && arg.terms.len() == 1 && arg.terms[0].1 == 1 {
                        return Self::DilateParam {
                            poly: inner,
                            param: arg.terms[0].0.clone(),
                        };
                    }
                }
                Self::DilateParam {
                    poly: inner,
                    param: param.clone(),
                }
            }
            Self::HalfSpaces {
                space,
                param_names,
                halfspaces,
            } => subst_halfspaces(*space, param_names, halfspaces, params, args),
            Self::Interior(x) => Self::Interior(sub(x)),
            Self::RelInt(x) => Self::RelInt(sub(x)),
            Self::Closure(x) => Self::Closure(sub(x)),
            Self::Boundary(x) => Self::Boundary(sub(x)),
            Self::ConvexHull(x) => Self::ConvexHull(sub(x)),
            Self::Polar(x) => Self::Polar(sub(x)),
            Self::Complement(x) => Self::Complement(sub(x)),
            Self::ShiftCoset { poly, var, sign } => Self::ShiftCoset {
                poly: sub(poly),
                var: var.clone(),
                sign: *sign,
            },
            Self::Translate { poly, shift } => Self::Translate {
                poly: sub(poly),
                shift: shift.clone(),
            },
            Self::Scale { poly, factor } => Self::Scale {
                poly: sub(poly),
                factor: factor.clone(),
            },
            Self::Intersect(a, b) => Self::Intersect(sub(a), sub(b)),
            Self::Union(a, b) => Self::Union(sub(a), sub(b)),
            Self::Subtract(a, b) => Self::Subtract(sub(a), sub(b)),
            Self::MinkowskiSum(a, b) => Self::MinkowskiSum(sub(a), sub(b)),
            Self::MinkowskiDiff(a, b) => Self::MinkowskiDiff(sub(a), sub(b)),
            Self::Universe(_)
            | Self::Empty(_)
            | Self::Vertices { .. }
            | Self::BoxClosed { .. }
            | Self::BoxHalfOpen { .. }
            | Self::Voronoi(_) => self.clone(),
        }
    }
}

fn subst_halfspaces(
    space: SpaceId,
    param_names: &[String],
    halfspaces: &[ParamHalfSpace],
    params: &[ParamDecl],
    args: &[ParamAff],
) -> PolyExpr {
    let mut new_names = Vec::<String>::new();
    for name in param_names {
        if let Some(idx) = params.iter().position(|p| p.name == *name)
            && let Some(arg) = args.get(idx)
        {
            for (n, _) in &arg.terms {
                if !new_names.contains(n) {
                    new_names.push(n.clone());
                }
            }
        } else if !new_names.contains(name) {
            new_names.push(name.clone());
        }
    }
    let mapped = halfspaces
        .iter()
        .map(|h| {
            let mut coeffs = vec![Rat::zero(); new_names.len()];
            let mut rhs = h.rhs.clone();
            for (name, c) in param_names.iter().zip(h.param_coeffs.as_slice()) {
                if c.is_zero() {
                    continue;
                }
                if let Some(idx) = params.iter().position(|p| p.name == *name)
                    && let Some(arg) = args.get(idx)
                {
                    rhs = &rhs - &(c * &Rat::from(arg.constant));
                    for (arg_name, arg_c) in &arg.terms {
                        let pos = new_names.iter().position(|n| n == arg_name).unwrap();
                        coeffs[pos] = &coeffs[pos] + &(c * &Rat::from(*arg_c));
                    }
                } else {
                    let pos = new_names.iter().position(|n| n == name).unwrap();
                    coeffs[pos] = &coeffs[pos] + c;
                }
            }
            ParamHalfSpace::new(h.var_coeffs.clone(), RatVec::new(coeffs), h.rel, rhs)
        })
        .collect();
    PolyExpr::HalfSpaces {
        space,
        param_names: new_names,
        halfspaces: mapped,
    }
}

fn subst_presburger_expr(
    expr: &PresburgerExpr,
    params: &[ParamDecl],
    args: &[ParamAff],
) -> PresburgerExpr {
    use PresburgerExpr as E;
    let sub = |x: &E| Box::new(subst_presburger_expr(x, params, args));
    match expr {
        E::Const(_) | E::Coord(_) => expr.clone(),
        E::Param(name) => {
            if let Some(idx) = params.iter().position(|p| p.name == *name)
                && let Some(arg) = args.get(idx)
            {
                let mut sum = E::Const(Rat::from(arg.constant));
                for (n, c) in &arg.terms {
                    let term = E::Scale(Rat::from(*c), Box::new(E::Param(n.clone())));
                    sum = E::Add(Box::new(sum), Box::new(term));
                }
                sum
            } else {
                expr.clone()
            }
        }
        E::Neg(x) => E::Neg(sub(x)),
        E::Add(a, b) => E::Add(sub(a), sub(b)),
        E::Sub(a, b) => E::Sub(sub(a), sub(b)),
        E::Scale(k, x) => E::Scale(k.clone(), sub(x)),
        E::Div(x, k) => E::Div(sub(x), *k),
        E::Mod(x, k) => E::Mod(sub(x), *k),
    }
}

fn subst_presburger_pred(
    pred: &PresburgerPred,
    params: &[ParamDecl],
    args: &[ParamAff],
) -> PresburgerPred {
    use PresburgerPred as P;
    let sub = |p: &P| Box::new(subst_presburger_pred(p, params, args));
    match pred {
        P::True | P::False => pred.clone(),
        P::Compare { lhs, rel, rhs } => P::Compare {
            lhs: subst_presburger_expr(lhs, params, args),
            rel: *rel,
            rhs: subst_presburger_expr(rhs, params, args),
        },
        P::NotEqual(a, b) => P::NotEqual(
            subst_presburger_expr(a, params, args),
            subst_presburger_expr(b, params, args),
        ),
        P::And(a, b) => P::And(sub(a), sub(b)),
        P::Or(a, b) => P::Or(sub(a), sub(b)),
        P::Not(x) => P::Not(sub(x)),
    }
}

fn expr_mentions_param(expr: &PresburgerExpr, param: &str) -> bool {
    use PresburgerExpr as E;
    match expr {
        E::Const(_) | E::Coord(_) => false,
        E::Param(name) => name == param,
        E::Neg(x) | E::Div(x, _) | E::Mod(x, _) => expr_mentions_param(x, param),
        E::Scale(r, x) => !r.is_zero() && expr_mentions_param(x, param),
        E::Add(a, b) | E::Sub(a, b) => {
            expr_mentions_param(a, param) || expr_mentions_param(b, param)
        }
    }
}

fn pred_mentions_param(pred: &PresburgerPred, param: &str) -> bool {
    use PresburgerPred as P;
    match pred {
        P::True | P::False => false,
        P::Compare { lhs, rhs, .. } | P::NotEqual(lhs, rhs) => {
            expr_mentions_param(lhs, param) || expr_mentions_param(rhs, param)
        }
        P::And(a, b) | P::Or(a, b) => {
            pred_mentions_param(a, param) || pred_mentions_param(b, param)
        }
        P::Not(x) => pred_mentions_param(x, param),
    }
}

impl DomExpr {
    /// Whether this value references the symbolic parameter `param`.
    pub fn mentions_param(&self, param: &str) -> bool {
        match self {
            Self::Ref { param_args, .. } => param_args.iter().any(|a| a.mentions_param(param)),
            Self::Presburger { pred, .. } => pred_mentions_param(pred, param),
            Self::PolyAtLattice { poly, .. } => poly.mentions_param(param),
            Self::Sublattice { dom, .. }
            | Self::ShiftCoset { dom, .. }
            | Self::Translate { dom, .. } => dom.mentions_param(param),
            Self::Intersect(a, b) | Self::Union(a, b) | Self::Subtract(a, b) => {
                a.mentions_param(param) || b.mentions_param(param)
            }
            Self::Image { aff, dom } | Self::Preimage { aff, dom } => {
                aff.mentions_param(param) || dom.mentions_param(param)
            }
            Self::Fiber { aff, point } => {
                aff.mentions_param(param) || point.iter().any(|p| p.mentions_param(param))
            }
            Self::Empty(_) | Self::Universe(_) => false,
        }
    }

    /// Replace free uses of a static coset variable with its representative.
    pub fn substitute_coset_var(
        &self,
        var: &str,
        coset: CosetId,
        coords: &[i64],
        shift: &RatVec,
    ) -> Self {
        let mut result = self.clone();
        Substitution::Coset {
            var,
            coset,
            coords,
            shift,
        }
        .dom(&mut result);
        result
    }

    /// Replace free, unparameterized references to `target` with `replacement`.
    pub fn substitute_poly_ref(&self, target: PolyId, replacement: &PolyExpr) -> Self {
        let mut result = self.clone();
        Substitution::Poly {
            target,
            replacement,
        }
        .dom(&mut result);
        result
    }

    /// Substitute formal Stage-1 parameters `params` with `args`.
    pub fn substitute_params(&self, params: &[ParamDecl], args: &[ParamAff]) -> Self {
        if params.is_empty() {
            return self.clone();
        }
        let sub = |d: &Self| Box::new(d.substitute_params(params, args));
        match self {
            Self::Ref { id, param_args } => Self::Ref {
                id: *id,
                param_args: param_args
                    .iter()
                    .map(|a| a.substitute_params(params, args))
                    .collect(),
            },
            Self::PolyAtLattice { poly, lattice } => Self::PolyAtLattice {
                poly: poly.substitute_params(params, args),
                lattice: *lattice,
            },
            Self::Presburger {
                lattice,
                param_names,
                pred,
            } => {
                let mut names = Vec::<String>::new();
                for name in param_names {
                    if let Some(idx) = params.iter().position(|p| p.name == *name)
                        && let Some(arg) = args.get(idx)
                    {
                        for (n, _) in &arg.terms {
                            if !names.contains(n) {
                                names.push(n.clone());
                            }
                        }
                    } else if !names.contains(name) {
                        names.push(name.clone());
                    }
                }
                Self::Presburger {
                    lattice: *lattice,
                    param_names: names,
                    pred: subst_presburger_pred(pred, params, args),
                }
            }
            Self::Sublattice { dom, sublattice } => Self::Sublattice {
                dom: sub(dom),
                sublattice: *sublattice,
            },
            Self::ShiftCoset { dom, var, sign } => Self::ShiftCoset {
                dom: sub(dom),
                var: var.clone(),
                sign: *sign,
            },
            Self::Translate { dom, shift } => Self::Translate {
                dom: sub(dom),
                shift: shift.clone(),
            },
            Self::Intersect(a, b) => Self::Intersect(sub(a), sub(b)),
            Self::Union(a, b) => Self::Union(sub(a), sub(b)),
            Self::Subtract(a, b) => Self::Subtract(sub(a), sub(b)),
            Self::Image { aff, dom } => Self::Image {
                aff: Box::new(aff.substitute_params(params, args)),
                dom: sub(dom),
            },
            Self::Preimage { aff, dom } => Self::Preimage {
                aff: Box::new(aff.substitute_params(params, args)),
                dom: sub(dom),
            },
            Self::Fiber { aff, point } => Self::Fiber {
                aff: Box::new(aff.substitute_params(params, args)),
                point: point
                    .iter()
                    .map(|p| p.substitute_params(params, args))
                    .collect(),
            },
            Self::Empty(_) | Self::Universe(_) => self.clone(),
        }
    }
}

fn subst_param_name_list(
    param_names: &[String],
    params: &[ParamDecl],
    args: &[ParamAff],
) -> Vec<String> {
    let mut names = Vec::<String>::new();
    for name in param_names {
        if let Some(idx) = params.iter().position(|p| p.name == *name)
            && let Some(arg) = args.get(idx)
        {
            for (n, _) in &arg.terms {
                if !names.contains(n) {
                    names.push(n.clone());
                }
            }
        } else if !names.contains(name) {
            names.push(name.clone());
        }
    }
    names
}

impl AffExpr {
    /// Whether this morphism references the symbolic parameter `param`.
    pub fn mentions_param(&self, param: &str) -> bool {
        match self {
            Self::Ref { param_args, .. } => param_args.iter().any(|a| a.mentions_param(param)),
            Self::Identity(dom) => dom.mentions_param(param),
            Self::QuasiAffine {
                source,
                target,
                outputs,
                ..
            } => {
                source.mentions_param(param)
                    || target.mentions_param(param)
                    || outputs.iter().any(|o| expr_mentions_param(o, param))
            }
            Self::Piecewise {
                source,
                target,
                arms,
            } => {
                source.mentions_param(param)
                    || target.mentions_param(param)
                    || arms
                        .iter()
                        .any(|(d, a)| d.mentions_param(param) || a.mentions_param(param))
            }
            Self::Then(a, b) => a.mentions_param(param) || b.mentions_param(param),
            Self::Inverse(a) | Self::OntoImage(a) => a.mentions_param(param),
            Self::Restrict { aff, subdomain } => {
                aff.mentions_param(param) || subdomain.mentions_param(param)
            }
            Self::WithTarget { aff, target } => {
                aff.mentions_param(param) || target.mentions_param(param)
            }
        }
    }

    /// Substitute formal Stage-1 parameters `params` with `args`.
    pub fn substitute_params(&self, params: &[ParamDecl], args: &[ParamAff]) -> Self {
        if params.is_empty() {
            return self.clone();
        }
        let sub = |a: &Self| Box::new(a.substitute_params(params, args));
        let sub_dom = |d: &DomExpr| Box::new(d.substitute_params(params, args));
        match self {
            Self::Ref { id, param_args } => Self::Ref {
                id: *id,
                param_args: param_args
                    .iter()
                    .map(|a| a.substitute_params(params, args))
                    .collect(),
            },
            Self::Identity(dom) => Self::Identity(sub_dom(dom)),
            Self::QuasiAffine {
                source,
                target,
                param_names,
                outputs,
                mode,
            } => Self::QuasiAffine {
                source: sub_dom(source),
                target: sub_dom(target),
                param_names: subst_param_name_list(param_names, params, args),
                outputs: outputs
                    .iter()
                    .map(|o| subst_presburger_expr(o, params, args))
                    .collect(),
                mode: *mode,
            },
            Self::Piecewise {
                source,
                target,
                arms,
            } => Self::Piecewise {
                source: sub_dom(source),
                target: sub_dom(target),
                arms: arms
                    .iter()
                    .map(|(d, a)| {
                        (
                            d.substitute_params(params, args),
                            a.substitute_params(params, args),
                        )
                    })
                    .collect(),
            },
            Self::Then(a, b) => Self::Then(sub(a), sub(b)),
            Self::Inverse(a) => Self::Inverse(sub(a)),
            Self::OntoImage(a) => Self::OntoImage(sub(a)),
            Self::Restrict { aff, subdomain } => Self::Restrict {
                aff: sub(aff),
                subdomain: sub_dom(subdomain),
            },
            Self::WithTarget { aff, target } => Self::WithTarget {
                aff: sub(aff),
                target: sub_dom(target),
            },
        }
    }
}

impl LayoutHint {
    /// Whether this layout references the symbolic parameter `param`.
    pub fn mentions_param(&self, param: &str) -> bool {
        match self {
            Self::CustomAff(aff) => aff.mentions_param(param),
            Self::Affine | Self::Packed | Self::Coset { .. } | Self::Custom { .. } => false,
        }
    }

    /// Substitute formal Stage-1 parameters `params` with `args`.
    pub fn substitute_params(&self, params: &[ParamDecl], args: &[ParamAff]) -> Self {
        match self {
            Self::CustomAff(aff) => Self::CustomAff(Box::new(aff.substitute_params(params, args))),
            Self::Affine | Self::Packed | Self::Coset { .. } | Self::Custom { .. } => self.clone(),
        }
    }
}

impl ScheduleHint {
    /// Whether this schedule hint references the symbolic parameter `param`.
    pub fn mentions_param(&self, param: &str) -> bool {
        match self {
            Self::Morph { aff, .. } => aff.mentions_param(param),
            Self::Tile(_) | Self::Affine(_) => false,
        }
    }

    /// Substitute formal Stage-1 parameters `params` with `args`.
    pub fn substitute_params(&self, params: &[ParamDecl], args: &[ParamAff]) -> Self {
        match self {
            Self::Morph { aff, tile } => Self::Morph {
                aff: Box::new(aff.substitute_params(params, args)),
                tile: tile.clone(),
            },
            Self::Tile(_) | Self::Affine(_) => self.clone(),
        }
    }
}

impl Ty {
    /// Whether this value references the symbolic parameter `param`.
    pub fn mentions_param(&self, param: &str) -> bool {
        match self {
            Self::Index(dom) => dom.mentions_param(param),
            Self::Table { dom, elem, layout } => {
                dom.mentions_param(param)
                    || elem.mentions_param(param)
                    || layout.mentions_param(param)
            }
            Self::CosetTable { elem, .. } => elem.mentions_param(param),
            Self::Bandlimited { poly, window, .. } => {
                poly.mentions_param(param) || window.mentions_param(param)
            }
            Self::Tuple(items) => items.iter().any(|t| t.mentions_param(param)),
            Self::Int
            | Self::Float
            | Self::Complex
            | Self::Bool
            | Self::VecR { .. }
            | Self::Coset(_) => false,
        }
    }

    /// Replace free uses of a static coset variable with its representative.
    pub fn substitute_coset_var(
        &self,
        var: &str,
        coset: CosetId,
        coords: &[i64],
        shift: &RatVec,
    ) -> Self {
        let mut result = self.clone();
        Substitution::Coset {
            var,
            coset,
            coords,
            shift,
        }
        .ty(&mut result);
        result
    }

    /// Replace free, unparameterized references to `target` with `replacement`.
    pub fn substitute_poly_ref(&self, target: PolyId, replacement: &PolyExpr) -> Self {
        let mut result = self.clone();
        Substitution::Poly {
            target,
            replacement,
        }
        .ty(&mut result);
        result
    }

    /// Substitute formal Stage-1 parameters `params` with `args`.
    pub fn substitute_params(&self, params: &[ParamDecl], args: &[ParamAff]) -> Self {
        if params.is_empty() {
            return self.clone();
        }
        match self {
            Self::Index(d) => Self::Index(d.substitute_params(params, args)),
            Self::Table { dom, elem, layout } => Self::Table {
                dom: dom.substitute_params(params, args),
                elem: Box::new(elem.substitute_params(params, args)),
                layout: layout.substitute_params(params, args),
            },
            Self::CosetTable { coset, elem } => Self::CosetTable {
                coset: *coset,
                elem: Box::new(elem.substitute_params(params, args)),
            },
            Self::Bandlimited {
                poly,
                lattice,
                window,
            } => Self::Bandlimited {
                poly: poly.substitute_params(params, args),
                lattice: *lattice,
                window: window.substitute_params(params, args),
            },
            Self::Tuple(items) => Self::Tuple(
                items
                    .iter()
                    .map(|t| t.substitute_params(params, args))
                    .collect(),
            ),
            Self::Int
            | Self::Float
            | Self::Complex
            | Self::Bool
            | Self::VecR { .. }
            | Self::Coset(_) => self.clone(),
        }
    }
}

impl Expr {
    /// Replace free uses of a static coset variable with its representative.
    pub fn substitute_coset_var(
        &self,
        var: &str,
        coset: CosetId,
        coords: &[i64],
        shift: &RatVec,
    ) -> Self {
        let mut result = self.clone();
        Substitution::Coset {
            var,
            coset,
            coords,
            shift,
        }
        .expr(&mut result);
        result
    }

    /// Replace free, unparameterized references to `target` with `replacement`.
    pub fn substitute_poly_ref(&self, target: PolyId, replacement: &PolyExpr) -> Self {
        let mut result = self.clone();
        Substitution::Poly {
            target,
            replacement,
        }
        .expr(&mut result);
        result
    }
}

// Walk a single clone so spans and other metadata are preserved.
enum Substitution<'a> {
    Poly {
        target: PolyId,
        replacement: &'a PolyExpr,
    },
    Coset {
        var: &'a str,
        coset: CosetId,
        coords: &'a [i64],
        shift: &'a RatVec,
    },
}

impl Substitution<'_> {
    fn shadows(&self, name: &str) -> bool {
        matches!(self, Self::Coset { var, .. } if *var == name)
    }

    fn signed_shift(&self, name: &str, sign: i8) -> Option<RatVec> {
        match self {
            Self::Coset { var, shift, .. } if *var == name => Some(if sign < 0 {
                shift.neg()
            } else {
                (*shift).clone()
            }),
            _ => None,
        }
    }

    fn index(&self, index: &mut IndexExpr) {
        let Self::Coset { var, shift, .. } = self else {
            return;
        };
        index.var_terms.retain(|(name, mat)| {
            if name != var {
                return true;
            }
            let delta = mat
                .mul_vec(shift)
                .expect("coset shift dimension matches index matrix");
            index.offset = index
                .offset
                .add(&delta)
                .expect("index offset dimension matches matrix");
            false
        });
    }

    fn poly(&self, p: &mut PolyExpr) {
        use PolyExpr as P;
        match p {
            P::Ref { id, param_args } => {
                if let Self::Poly {
                    target,
                    replacement,
                } = self
                    && id == target
                    && param_args.is_empty()
                {
                    p.clone_from(replacement);
                }
            }
            P::ShiftCoset { poly, var, sign } => {
                self.poly(poly);
                if let Some(shift) = self.signed_shift(var, *sign) {
                    let poly = std::mem::replace(poly, Box::new(P::Empty(SpaceId(0))));
                    *p = P::Translate { poly, shift };
                }
            }
            P::Interior(x)
            | P::RelInt(x)
            | P::Closure(x)
            | P::Boundary(x)
            | P::ConvexHull(x)
            | P::Polar(x)
            | P::Complement(x)
            | P::Translate { poly: x, .. }
            | P::Scale { poly: x, .. }
            | P::DilateParam { poly: x, .. } => self.poly(x),
            P::Intersect(a, b)
            | P::Union(a, b)
            | P::Subtract(a, b)
            | P::MinkowskiSum(a, b)
            | P::MinkowskiDiff(a, b) => {
                self.poly(a);
                self.poly(b);
            }
            P::Universe(_)
            | P::Empty(_)
            | P::HalfSpaces { .. }
            | P::Vertices { .. }
            | P::BoxClosed { .. }
            | P::BoxHalfOpen { .. }
            | P::ParamBox { .. }
            | P::Voronoi(_) => {}
        }
    }

    fn dom(&self, d: &mut DomExpr) {
        use DomExpr as D;
        match d {
            D::PolyAtLattice { poly, .. } => self.poly(poly),
            D::Intersect(a, b) | D::Union(a, b) | D::Subtract(a, b) => {
                self.dom(a);
                self.dom(b);
            }
            D::ShiftCoset { dom, var, sign } => {
                self.dom(dom);
                if let Some(shift) = self.signed_shift(var, *sign) {
                    let dom = std::mem::replace(dom, Box::new(D::Empty(LatticeId(0))));
                    *d = D::Translate { dom, shift };
                }
            }
            D::Sublattice { dom, .. } | D::Translate { dom, .. } => self.dom(dom),
            D::Image { aff, dom } | D::Preimage { aff, dom } => {
                self.aff(aff);
                self.dom(dom);
            }
            D::Fiber { aff, .. } => self.aff(aff),
            D::Presburger { .. } | D::Ref { .. } | D::Empty(_) | D::Universe(_) => {}
        }
    }

    fn aff(&self, a: &mut AffExpr) {
        use AffExpr as A;
        match a {
            A::Identity(d) => self.dom(d),
            A::QuasiAffine { source, target, .. } => {
                self.dom(source);
                self.dom(target);
            }
            A::Piecewise {
                source,
                target,
                arms,
            } => {
                self.dom(source);
                self.dom(target);
                for (d, arm) in arms {
                    self.dom(d);
                    self.aff(arm);
                }
            }
            A::Then(x, y) => {
                self.aff(x);
                self.aff(y);
            }
            A::Inverse(x) | A::OntoImage(x) => self.aff(x),
            A::Restrict { aff, subdomain } => {
                self.aff(aff);
                self.dom(subdomain);
            }
            A::WithTarget { aff, target } => {
                self.aff(aff);
                self.dom(target);
            }
            A::Ref { .. } => {}
        }
    }

    fn layout(&self, layout: &mut LayoutHint) {
        if let LayoutHint::CustomAff(aff) = layout {
            self.aff(aff);
        }
    }

    fn schedule_hint(&self, hint: &mut ScheduleHint) {
        if let ScheduleHint::Morph { aff, .. } = hint {
            self.aff(aff);
        }
    }

    fn ty(&self, ty: &mut Ty) {
        match ty {
            Ty::CosetTable { elem, .. } => self.ty(elem),
            Ty::Index(dom) => self.dom(dom),
            Ty::Table { dom, elem, layout } => {
                self.dom(dom);
                self.ty(elem);
                self.layout(layout);
            }
            Ty::Bandlimited { poly, window, .. } => {
                self.poly(poly);
                self.poly(window);
            }
            Ty::Tuple(items) => {
                for item in items {
                    self.ty(item);
                }
            }
            Ty::Coset(_) | Ty::Int | Ty::Float | Ty::Complex | Ty::Bool | Ty::VecR { .. } => {}
        }
    }

    fn arms(&self, arms: &mut [(DomExpr, Expr)], shadowed: bool) {
        for (dom, body) in arms {
            self.dom(dom);
            if !shadowed {
                self.expr(body);
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    fn expr(&self, e: &mut Expr) {
        use ExprKind as E;
        if let Self::Coset {
            var, coset, coords, ..
        } = self
        {
            let lit = || E::CosetLit {
                coset: *coset,
                coords: coords.to_vec(),
            };
            match &e.kind {
                E::Var(v) if v == var => e.kind = lit(),
                E::IndexToVecR(v) if v == var => {
                    e.kind = E::CosetToVecR(Box::new(Expr::with_span(lit(), e.span)));
                }
                E::LatticeCoord { var: v, axis } if v == var => e.kind = E::IntLit(coords[*axis]),
                _ => {}
            }
        }
        match &mut e.kind {
            E::Index { table, index } => {
                self.expr(table);
                self.index(index);
            }
            E::AffApply { aff, arg } => {
                self.aff(aff);
                self.index(arg);
            }
            E::AffIndex { table, aff, index } => {
                self.expr(table);
                self.aff(aff);
                self.index(index);
            }
            E::Pullback { table, aff } => {
                self.expr(table);
                self.aff(aff);
            }
            E::PushAdd { table, aff, layout } => {
                self.expr(table);
                self.aff(aff);
                self.layout(layout);
            }
            E::CosetProject { index, .. } => self.index(index),
            E::CosetFor { var, body, .. }
            | E::CosetRuntimeSum { var, body, .. }
            | E::CosetStaticSum { var, body, .. } => {
                if !self.shadows(var) {
                    self.expr(body);
                }
            }
            E::CosetLit { .. }
            | E::CosetOrder(_)
            | E::CosetZero(_)
            | E::IntLit(_)
            | E::FloatLit(_)
            | E::ComplexLit(_)
            | E::BoolLit(_)
            | E::ParamRef(_)
            | E::Var(_)
            | E::LatticeCoord { .. }
            | E::IndexToVecR(_)
            | E::LatticeInvariant { .. }
            | E::LatticeDet(_) => {}
            E::VecLit { elements, .. } | E::Tuple(elements) | E::Call { args: elements, .. } => {
                for element in elements {
                    self.expr(element);
                }
            }
            E::Unary(_, x)
            | E::TupleField(x, _)
            | E::VecCoord { vec: x, .. }
            | E::Assert(AssertKind::Bool(x))
            | E::CosetToVecR(x)
            | E::BandlimitedResample { field: x, .. }
            | E::BandlimitedModulate { field: x, .. }
            | E::BandlimitedSamples(x) => {
                self.expr(x);
            }
            E::Assert(AssertKind::Eq(lhs, rhs))
            | E::CosetCharacter {
                primal: lhs,
                dual: rhs,
                ..
            }
            | E::CosetIndex {
                table: lhs,
                index: rhs,
            }
            | E::Binary(_, lhs, rhs)
            | E::BandlimitedScale {
                scalar: lhs,
                field: rhs,
            }
            | E::BandlimitedAdd { lhs, rhs, .. }
            | E::BandlimitedInner { lhs, rhs }
            | E::BandlimitedMulResample { lhs, rhs, .. }
            | E::BandlimitedEval {
                field: lhs,
                point: rhs,
            } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            E::LetParam { name, value, body } => {
                self.expr(value);
                if !self.shadows(name) {
                    self.expr(body);
                }
            }
            E::WithIndexParams {
                dom,
                param_names,
                body,
                ..
            } => {
                self.dom(dom);
                if !param_names.iter().any(|name| self.shadows(name)) {
                    self.expr(body);
                }
            }
            E::Let {
                ty,
                value,
                body,
                name,
            } => {
                if let Some(ty) = ty {
                    self.ty(ty);
                }
                self.expr(value);
                if !self.shadows(name) {
                    self.expr(body);
                }
            }
            E::Assert(AssertKind::Near {
                lhs: cond,
                rhs: then_br,
                tol: else_br,
            })
            | E::If {
                cond,
                then_br,
                else_br,
            } => {
                self.expr(cond);
                self.expr(then_br);
                self.expr(else_br);
            }
            E::TableFor {
                var,
                dom,
                body,
                layout,
            } => {
                self.dom(dom);
                self.layout(layout);
                if !self.shadows(var) {
                    self.expr(body);
                }
            }
            E::Sum { var, dom, body, .. } | E::ClosedSum { var, dom, body, .. } => {
                self.dom(dom);
                if !self.shadows(var) {
                    self.expr(body);
                }
            }
            E::TableMatch {
                var,
                dom,
                arms,
                layout,
            } => {
                self.dom(dom);
                self.layout(layout);
                self.arms(arms, self.shadows(var));
            }
            E::RecTable {
                name,
                var,
                elem_ty,
                dom,
                arms,
                layout,
                schedule_hint,
            } => {
                self.ty(elem_ty);
                self.dom(dom);
                self.layout(layout);
                if let Some(hint) = schedule_hint {
                    self.schedule_hint(hint);
                }
                self.arms(arms, self.shadows(var) || self.shadows(name));
            }
            E::Card(dom) => self.dom(dom),
            E::Vol(poly) | E::PolyDim(poly) | E::HausdorffVol(poly) => self.poly(poly),
            E::FourierEval { poly, arg, .. } | E::HausdorffFourierEval { poly, arg, .. } => {
                self.poly(poly);
                self.expr(arg);
            }
            E::FacetSum {
                poly,
                facet_poly,
                body,
                normal_var,
            } => {
                self.poly(poly);
                if !self.shadows(normal_var)
                    && !matches!(self, Self::Poly { target, .. } if target == facet_poly)
                {
                    self.expr(body);
                }
            }
            E::BandlimitedMake {
                poly,
                window,
                samples,
                ..
            } => {
                self.poly(poly);
                self.poly(window);
                self.expr(samples);
            }
        }
    }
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

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExplainTarget {
    Space(SpaceId),
    Lattice(LatticeId),
    Coset(CosetId),
    Poly(PolyId),
    Dom(DomId),
    Aff(AffId),
    Func(String),
}

/// Self-contained `toric-ir` program/module.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Program {
    pub explain_targets: Vec<ExplainTarget>,
    pub spaces: Vec<SpaceDef>,
    pub lattices: Vec<LatticeDef>,
    pub cosets: Vec<CosetDef>,
    pub polys: Vec<PolyDef>,
    pub doms: Vec<DomDef>,
    pub affs: Vec<AffDef>,
    pub static_asserts: Vec<GeoPredicate>,
    pub param_static_asserts: Vec<ParamStaticAssert>,
    pub functions: Vec<FuncDef>,
    pub tests: Vec<TestDef>,
}

impl Program {
    pub fn add_explain(&mut self, target: ExplainTarget) {
        self.explain_targets.push(target);
    }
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

    pub fn add_coset(
        &mut self,
        name: impl Into<String>,
        superlattice: LatticeId,
        sublattice: LatticeId,
    ) -> CosetId {
        let id = CosetId(self.cosets.len());
        self.cosets.push(CosetDef {
            name: name.into(),
            superlattice,
            sublattice,
            span: Span::default(),
        });
        id
    }

    pub fn coset(&self, id: CosetId) -> &CosetDef {
        &self.cosets[id.0]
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
        self.add_dom_with_layout(
            name,
            lattice,
            params,
            param_constraints,
            expr,
            LayoutHint::Affine,
        )
    }

    pub fn add_dom_with_layout(
        &mut self,
        name: impl Into<String>,
        lattice: LatticeId,
        params: Vec<ParamDecl>,
        param_constraints: Vec<ParamConstraint>,
        expr: DomExpr,
        default_layout: LayoutHint,
    ) -> DomId {
        let id = DomId(self.doms.len());
        self.doms.push(DomDef {
            name: name.into(),
            lattice,
            params,
            param_constraints,
            expr,
            default_layout,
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

    pub fn add_test(&mut self, test: TestDef) {
        self.tests.push(test);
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

    pub fn add_aff(
        &mut self,
        name: impl Into<String>,
        params: Vec<ParamDecl>,
        source: DomExpr,
        target: DomExpr,
        expr: AffExpr,
    ) -> AffId {
        self.add_aff_constrained(name, params, Vec::new(), source, target, expr)
    }

    pub fn add_aff_constrained(
        &mut self,
        name: impl Into<String>,
        params: Vec<ParamDecl>,
        param_constraints: Vec<ParamConstraint>,
        source: DomExpr,
        target: DomExpr,
        expr: AffExpr,
    ) -> AffId {
        let id = AffId(self.affs.len());
        self.affs.push(AffDef {
            name: name.into(),
            params,
            param_constraints,
            source,
            target,
            expr,
            span: Span::default(),
        });
        id
    }

    pub fn aff(&self, id: AffId) -> &AffDef {
        &self.affs[id.0]
    }

    /// Return the symbolic `(source, target)` domain expressions of `aff`.
    pub fn aff_endpoints(&self, aff: &AffExpr) -> (DomExpr, DomExpr) {
        match aff {
            AffExpr::Ref { id, param_args } => {
                let def = self.aff(*id);
                (
                    def.source.substitute_params(&def.params, param_args),
                    def.target.substitute_params(&def.params, param_args),
                )
            }
            AffExpr::Identity(dom) => ((**dom).clone(), (**dom).clone()),
            AffExpr::QuasiAffine { source, target, .. }
            | AffExpr::Piecewise { source, target, .. } => ((**source).clone(), (**target).clone()),
            AffExpr::Then(first, second) => {
                (self.aff_endpoints(first).0, self.aff_endpoints(second).1)
            }
            AffExpr::Inverse(inner) => {
                let (source, target) = self.aff_endpoints(inner);
                (target, source)
            }
            AffExpr::Restrict { aff, subdomain } => {
                ((**subdomain).clone(), self.aff_endpoints(aff).1)
            }
            AffExpr::OntoImage(inner) => {
                let (source, _) = self.aff_endpoints(inner);
                let image = DomExpr::Image {
                    aff: inner.clone(),
                    dom: Box::new(source.clone()),
                };
                (source, image)
            }
            AffExpr::WithTarget { aff, target } => (self.aff_endpoints(aff).0, (**target).clone()),
        }
    }

    /// Return the `(source_lattice, target_lattice)` arena IDs of `aff`.
    pub fn aff_lattices(&self, aff: &AffExpr) -> (LatticeId, LatticeId) {
        let (source, target) = self.aff_endpoints(aff);
        (
            analytic::domain_lattice(self, &source),
            analytic::domain_lattice(self, &target),
        )
    }

    pub fn function(&self, name: &str) -> Option<&FuncDef> {
        self.functions.iter().find(|f| f.name == name)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ExprKind as E;

    #[test]
    fn source_names_and_generated_geometry() {
        let mut program = Program::new();
        let space = program.add_space("__space_1", AmbientSpace::euclidean(2));
        let z = Lattice::standard(AmbientSpace::euclidean(2));
        let lattice = program.add_lattice("__lattice_1", space, z.clone());
        let coarse = program.add_lattice("", space, z.scale(&Rat::from(2)).unwrap());
        assert_eq!(program.format_space(space), "R^2");
        assert_eq!(program.format_lattice(lattice), "Z^2");
        assert_eq!(program.format_lattice(coarse), "2 * Z^2");
        let id = program.add_poly(
            "__facet_Tri_42",
            space,
            vec![ParamDecl::new("t")],
            PolyExpr::Empty(space),
        );
        let poly = PolyExpr::Ref {
            id,
            param_args: vec![ParamAff::new(vec![("t".into(), 2)], 1)],
        };
        assert_eq!(program.format_poly(&poly), "Tri[2*t + 1]");
        let dom = DomExpr::PolyAtLattice {
            poly: PolyExpr::Union(Box::new(poly), Box::new(PolyExpr::Voronoi(lattice))),
            lattice,
        };
        assert_eq!(
            program.format_dom(&dom),
            "(Tri[2*t + 1] | voronoi(Z^2)) @ Z^2"
        );
        assert_eq!(
            program.format_ty(&Ty::Table {
                dom,
                elem: Box::new(Ty::Int),
                layout: LayoutHint::Packed
            }),
            "#[layout(packed)] (Tri[2*t + 1] | voronoi(Z^2)) @ Z^2 => Int"
        );
        program.add_explain(ExplainTarget::Poly(id));
        assert_eq!(program.explain_targets, [ExplainTarget::Poly(id)]);
    }
    #[test]
    fn signed_parameter_bounds() {
        let p = Program::new();
        assert_eq!(
            p.format_param_constraint(&ParamConstraint::ge("t", 2)),
            "t >= 2"
        );
        let c = ParamConstraint {
            lhs: ParamAff::new(vec![("t".into(), -1)], 3),
            rel: ConstraintRel::Ge,
            span: Span::default(),
        };
        assert_eq!(p.format_param_constraint(&c), "t <= 3");
        assert_eq!(
            p.format_param_aff(&ParamAff::new(vec![("N".into(), 1)], -1)),
            "N - 1"
        );
    }
    const TARGET: PolyId = PolyId(3);

    fn placeholder() -> PolyExpr {
        PolyExpr::Ref {
            id: TARGET,
            param_args: vec![],
        }
    }

    #[test]
    fn field_parameters_follow_bounds_dilation_and_nonzero_halfspace_columns() {
        let space = SpaceId(0);
        let poly = PolyExpr::DilateParam {
            poly: Box::new(PolyExpr::ParamBox {
                space,
                bounds: vec![(ParamAff::var("lo"), ParamAff::var("hi"))],
                half_open: true,
            }),
            param: "scale".into(),
        };
        let window = PolyExpr::HalfSpaces {
            space,
            param_names: vec!["unused".into(), "width".into()],
            halfspaces: vec![ParamHalfSpace::new(
                RatVec::from_ints(&[1]),
                RatVec::from_ints(&[0, -1]),
                ConstraintRel::Le,
                Rat::zero(),
            )],
        };
        let field = Ty::Bandlimited {
            poly,
            lattice: LatticeId(0),
            window,
        };
        for name in ["lo", "hi", "scale", "width"] {
            assert!(field.mentions_param(name));
        }
        assert!(!field.mentions_param("unused"));
        assert!(!field.mentions_param("absent"));
    }

    #[test]
    fn table_parameters_follow_domain_arguments_and_nested_predicates() {
        use PresburgerExpr as X;
        use PresburgerPred as P;
        let dom = DomExpr::Ref {
            id: DomId(0),
            param_args: vec![ParamAff {
                terms: vec![("n".into(), 2), ("zero".into(), 0)],
                constant: 1,
            }],
        };
        let indices = DomExpr::Presburger {
            lattice: LatticeId(0),
            param_names: vec!["m".into(), "unused".into()],
            pred: P::Not(Box::new(P::NotEqual(
                X::Coord(0),
                X::Mod(Box::new(X::Param("m".into())), 3),
            ))),
        };
        let table = Ty::Table {
            dom,
            elem: Box::new(Ty::Index(indices)),
            layout: LayoutHint::Affine,
        };
        assert!(table.mentions_param("n"));
        assert!(table.mentions_param("m"));
        assert!(!table.mentions_param("zero"));
        assert!(!table.mentions_param("unused"));
    }

    #[test]
    fn let_param_shadows_cosets_only_in_its_body() {
        let bind = |name: &str, value, body| {
            Expr::new(E::LetParam {
                name: name.into(),
                value: Box::new(value),
                body: Box::new(body),
            })
        };
        let subst = |e: &Expr| e.substitute_coset_var("g", C, &[2], &RatVec::from_ints(&[3]));
        let g = Expr::var("g");
        let lit = subst(&g);
        assert_ne!(lit, g);
        assert_eq!(
            subst(&bind("g", g.clone(), g.clone())),
            bind("g", lit.clone(), g.clone())
        );
        assert_eq!(subst(&bind("n", g.clone(), g)), bind("n", lit.clone(), lit));
        let volume = |poly| Expr::new(E::Vol(poly));
        let replacement = PolyExpr::Empty(SpaceId(0));
        let expr = bind("n", volume(placeholder()), volume(placeholder()));
        assert_eq!(
            expr.substitute_poly_ref(TARGET, &replacement),
            bind("n", volume(replacement.clone()), volume(replacement))
        );
    }

    #[test]
    fn substitutes_table_annotations_domains_and_kernel_arguments() {
        let build = |poly: PolyExpr| {
            let dom = DomExpr::PolyAtLattice {
                poly: PolyExpr::Boundary(Box::new(poly.clone())),
                lattice: LatticeId(1),
            };
            let kernel = Expr::with_span(
                E::HausdorffFourierEval {
                    poly: poly.clone(),
                    arg: Box::new(Expr::new(E::VecLit {
                        space: SpaceId(0),
                        elements: vec![Expr::new(E::HausdorffVol(poly))],
                    })),
                    inverse: true,
                },
                Span::new(7, 15),
            );
            Expr::new(E::Let {
                name: "t".into(),
                ty: Some(Ty::Table {
                    dom: dom.clone(),
                    elem: Box::new(Ty::Complex),
                    layout: LayoutHint::Affine,
                }),
                value: Box::new(Expr::new(E::TableFor {
                    var: "i".into(),
                    dom: dom.clone(),
                    body: Box::new(kernel),
                    layout: LayoutHint::Affine,
                })),
                body: Box::new(Expr::new(E::Card(dom))),
            })
        };
        let replacement = PolyExpr::Universe(SpaceId(0));
        assert_eq!(
            build(placeholder()).substitute_poly_ref(TARGET, &replacement),
            build(replacement)
        );
    }

    #[test]
    fn facet_binding_shadows_only_in_body() {
        let sum = |poly, facet_poly, inner| {
            Expr::new(E::FacetSum {
                poly,
                facet_poly,
                normal_var: "n".into(),
                body: Box::new(Expr::new(E::HausdorffVol(inner))),
            })
        };
        let replacement = PolyExpr::Empty(SpaceId(0));
        for binder in [TARGET, PolyId(4)] {
            let expected = if binder == TARGET {
                placeholder()
            } else {
                replacement.clone()
            };
            assert_eq!(
                sum(placeholder(), binder, placeholder()).substitute_poly_ref(TARGET, &replacement),
                sum(replacement.clone(), binder, expected)
            );
        }
        let applied = PolyExpr::Ref {
            id: TARGET,
            param_args: vec![ParamAff::constant(1)],
        };
        assert_eq!(applied.substitute_poly_ref(TARGET, &replacement), applied);
    }

    const C: CosetId = CosetId(0);

    fn shifted_domain(poly: PolyExpr) -> DomExpr {
        DomExpr::ShiftCoset {
            dom: Box::new(DomExpr::Sublattice {
                dom: Box::new(DomExpr::PolyAtLattice {
                    poly: PolyExpr::ShiftCoset {
                        poly: Box::new(poly),
                        var: "g".into(),
                        sign: -1,
                    },
                    lattice: LatticeId(0),
                }),
                sublattice: LatticeId(1),
            }),
            var: "g".into(),
            sign: 1,
        }
    }

    #[test]
    fn substitutes_nested_geometry_and_coset_table_types() {
        let make = |poly| {
            Expr::new(E::CosetStaticSum {
                var: "g".into(),
                coset: C,
                body: Box::new(Expr::new(E::Let {
                    name: "t".into(),
                    ty: Some(Ty::CosetTable {
                        coset: C,
                        elem: Box::new(Ty::Index(shifted_domain(poly))),
                    }),
                    value: Box::new(Expr::var("outer")),
                    body: Box::new(Expr::var("t")),
                })),
            })
        };
        let replacement = PolyExpr::Empty(SpaceId(2));
        assert_eq!(
            make(placeholder()).substitute_poly_ref(TARGET, &replacement),
            make(replacement)
        );
        let shift = RatVec::from_ints(&[3]);
        let actual = shifted_domain(placeholder()).substitute_coset_var("g", C, &[1], &shift);
        let expected = DomExpr::Translate {
            dom: Box::new(DomExpr::Sublattice {
                dom: Box::new(DomExpr::PolyAtLattice {
                    poly: PolyExpr::Translate {
                        poly: Box::new(placeholder()),
                        shift: shift.neg(),
                    },
                    lattice: LatticeId(0),
                }),
                sublattice: LatticeId(1),
            }),
            shift,
        };
        assert_eq!(actual, expected);
    }

    #[test]
    fn folds_all_matching_index_terms_and_preserves_spans() {
        let shift = RatVec::from_ints(&[3]);
        let mut index = IndexExpr::shifted("g", RatVec::from_ints(&[1]));
        index.var_terms.extend(IndexExpr::var("x", 1).var_terms);
        index.var_terms.extend(IndexExpr::var("g", 1).var_terms);
        let expected = IndexExpr::shifted("x", RatVec::from_ints(&[7]));
        assert_eq!(index.substitute_coset_var("g", C, &[2], &shift), expected);
        let span = Span::new(4, 8);
        let lit = Expr::with_span(
            E::CosetLit {
                coset: C,
                coords: vec![2],
            },
            span,
        );
        let actual = Expr::new(E::Tuple(vec![
            Expr::with_span(E::Var("g".into()), span),
            Expr::with_span(E::IndexToVecR("g".into()), span),
            Expr::new(E::LatticeCoord {
                var: "g".into(),
                axis: 0,
            }),
            Expr::new(E::CosetProject { coset: C, index }),
        ]))
        .substitute_coset_var("g", C, &[2], &shift);
        assert_eq!(
            actual,
            Expr::new(E::Tuple(vec![
                lit.clone(),
                Expr::with_span(E::CosetToVecR(Box::new(lit)), span),
                Expr::int(2),
                Expr::new(E::CosetProject {
                    coset: C,
                    index: expected
                }),
            ]))
        );
    }

    #[test]
    fn coset_shadowing_applies_only_to_bodies() {
        let shift = RatVec::from_ints(&[3]);
        let subst = |e: &Expr| e.substitute_coset_var("g", C, &[2], &shift);
        let body = || Box::new(Expr::var("g"));
        let sum = Expr::new(E::CosetStaticSum {
            var: "g".into(),
            coset: C,
            body: body(),
        });
        assert_eq!(subst(&sum), sum);
        let binding = |value| {
            Expr::new(E::Let {
                name: "g".into(),
                ty: None,
                value: Box::new(value),
                body: body(),
            })
        };
        assert_eq!(
            subst(&binding(Expr::var("g"))),
            binding(Expr::new(E::CosetLit {
                coset: C,
                coords: vec![2]
            }))
        );
        let table = |dom| {
            Expr::new(E::TableFor {
                var: "g".into(),
                dom,
                layout: LayoutHint::default(),
                body: body(),
            })
        };
        let dom = shifted_domain(placeholder());
        assert_eq!(
            subst(&table(dom.clone())),
            table(dom.substitute_coset_var("g", C, &[2], &shift))
        );
    }

    #[test]
    fn fiber_parameter_names_and_domains_format_and_track_dependencies() {
        let mut p = Program::new();
        let space = p.add_space("R2", AmbientSpace::euclidean(2));
        let lat = p.add_lattice("Z2", space, Lattice::standard(AmbientSpace::euclidean(2)));
        let dom = DomExpr::Universe(lat);
        let id_aff = p.add_aff(
            "add",
            vec![ParamDecl::new("N")],
            dom.clone(),
            dom.clone(),
            AffExpr::Identity(Box::new(dom.clone())),
        );
        let p0 = format_fiber_param("out_pt", 3, 0);
        let p1 = format_fiber_param("out_pt", 3, 1);
        assert_eq!(parse_fiber_param(&p0), Some(("out_pt", 3, 0)));
        assert_eq!(parse_fiber_param(&p1), Some(("out_pt", 3, 1)));
        let promoted_fiber = DomExpr::Fiber {
            aff: Box::new(AffExpr::Ref {
                id: id_aff,
                param_args: vec![ParamAff::var("N")],
            }),
            point: vec![ParamAff::var(&p0), ParamAff::var(&p1)],
        };
        assert_eq!(p.format_dom(&promoted_fiber), "add[N].fiber(out_pt)");
        assert!(promoted_fiber.mentions_param(&p0));
        assert!(promoted_fiber.mentions_param("N"));
        assert!(!promoted_fiber.mentions_param("M"));
        let slice_fiber = promoted_fiber.substitute_params(
            &[ParamDecl::new("N")],
            &[ParamAff::new(vec![("M".into(), 2)], 1)],
        );
        assert!(slice_fiber.mentions_param("M"));
        assert!(!slice_fiber.mentions_param("N"));
        let stage1_fiber = DomExpr::Fiber {
            aff: Box::new(AffExpr::Identity(Box::new(dom.clone()))),
            point: vec![ParamAff::var("N"), ParamAff::constant(0)],
        };
        assert_eq!(p.format_dom(&stage1_fiber), "Aff::id(Z2).fiber([N, 0])");
        let wrapped = Expr::new(E::WithIndexParams {
            index: "out_pt".into(),
            dom: Box::new(dom),
            param_names: vec![p0, p1],
            body: Box::new(Expr::new(E::Card(promoted_fiber))),
        });
        assert!(analytic::contains_free_var(&wrapped, "out_pt"));
        assert!(!analytic::contains_free_var(&wrapped, "other"));
    }

    #[test]
    fn custom_morphism_layouts_and_schedules_track_parameters_and_format() {
        let mut p = Program::new();
        let space = p.add_space("R2", AmbientSpace::euclidean(2));
        let lat = p.add_lattice("Z2", space, Lattice::standard(AmbientSpace::euclidean(2)));
        let dom = DomExpr::Universe(lat);
        let swizzle = p.add_aff(
            "swizzle",
            vec![ParamDecl::new("N")],
            dom.clone(),
            dom.clone(),
            AffExpr::Identity(Box::new(dom.clone())),
        );
        let aff_ref = AffExpr::Ref {
            id: swizzle,
            param_args: vec![ParamAff::var("N")],
        };
        let layout = LayoutHint::CustomAff(Box::new(aff_ref.clone()));
        let ty = Ty::Table {
            dom,
            elem: Box::new(Ty::Float),
            layout,
        };
        assert_eq!(
            p.format_ty(&ty),
            "#[layout(custom(swizzle[N]))] Z2 => Float"
        );
        assert!(ty.mentions_param("N"));
        assert!(!ty.mentions_param("M"));
        let inst = ty.substitute_params(&[ParamDecl::new("N")], &[ParamAff::var("M")]);
        assert!(inst.mentions_param("M"));
        assert!(!inst.mentions_param("N"));

        let sched = ScheduleHint::Morph {
            aff: Box::new(aff_ref),
            tile: Some(vec![4, 4]),
        };
        assert!(sched.mentions_param("N"));
        let inst_sched = sched.substitute_params(&[ParamDecl::new("N")], &[ParamAff::var("K")]);
        assert!(inst_sched.mentions_param("K"));
        assert!(!inst_sched.mentions_param("N"));
    }
}
