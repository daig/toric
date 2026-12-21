//! Target-independent exact integer expressions used by physical layouts.
use crate::{CodegenError, CodegenResult};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IntegerExpr {
    Constant(i128),
    Parameter(usize),
    Coordinate(usize),
    Add(Vec<Self>),
    Mul(Vec<Self>),
    Sub(Box<Self>, Box<Self>),
    FloorDiv(Box<Self>, i128),
    ExactDiv(Box<Self>, i128),
    Pow(Box<Self>, u32),
    Max(Box<Self>, Box<Self>),
    Select(Box<Predicate>, Box<Self>, Box<Self>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Predicate {
    And(Vec<Self>),
    Or(Vec<Self>),
    EqualZero(IntegerExpr),
    Nonnegative(IntegerExpr),
}

fn overflow() -> CodegenError {
    CodegenError::Unsupported("integer expression overflow or invalid input".into())
}

impl IntegerExpr {
    pub(crate) fn simplify(self) -> Self {
        use IntegerExpr::{Add, Constant, ExactDiv, FloorDiv, Max, Mul, Pow, Select, Sub};
        let result = match self {
            Add(xs) => return Self::combine(xs, false),
            Mul(xs) => return Self::combine(xs, true),
            Sub(a, b) => match b.simplify() {
                Constant(0) => return a.simplify(),
                b => Sub(Box::new(a.simplify()), Box::new(b)),
            },
            FloorDiv(a, 1) | ExactDiv(a, 1) | Pow(a, 1) => return a.simplify(),
            FloorDiv(a, d) => FloorDiv(Box::new(a.simplify()), d),
            ExactDiv(a, d) => ExactDiv(Box::new(a.simplify()), d),
            Pow(_, 0) => return Constant(1),
            Pow(a, d) => Pow(Box::new(a.simplify()), d),
            Max(a, b) => Max(Box::new(a.simplify()), Box::new(b.simplify())),
            Select(p, a, b) => {
                let p = p.simplify();
                if let Some(truth) = p.truth() {
                    return if truth { a.simplify() } else { b.simplify() };
                }
                let (a, b) = (a.simplify(), b.simplify());
                return if a == b {
                    a
                } else {
                    Select(Box::new(p), Box::new(a), Box::new(b))
                };
            }
            other => return other,
        };
        // Keep invalid or overflowing expressions for the checked evaluator.
        result.evaluate(&[], &[]).map_or(result, Constant)
    }

    fn combine(items: Vec<Self>, product: bool) -> Self {
        let identity = i128::from(product);
        let mut constant = identity;
        let mut flat = Vec::new();
        for item in items.into_iter().map(Self::simplify) {
            match item {
                Self::Mul(xs) if product => flat.extend(xs),
                Self::Add(xs) if !product => flat.extend(xs),
                x => flat.push(x),
            }
        }
        let mut terms = Vec::new();
        for term in flat {
            if let Self::Constant(n) = term {
                if product && n == 0 {
                    return Self::Constant(0);
                }
                let folded = if product {
                    constant.checked_mul(n)
                } else {
                    constant.checked_add(n)
                };
                if let Some(value) = folded {
                    constant = value;
                    continue;
                }
            }
            terms.push(term);
        }
        if constant != identity || terms.is_empty() {
            terms.insert(0, Self::Constant(constant));
        }
        if terms.len() == 1 {
            terms.remove(0)
        } else if product {
            Self::Mul(terms)
        } else {
            Self::Add(terms)
        }
    }

    pub fn evaluate(&self, params: &[i64], coords: &[i64]) -> CodegenResult<i128> {
        let eval = |e: &Self| e.evaluate(params, coords);
        Ok(match self {
            Self::Constant(value) => *value,
            Self::Parameter(i) => i128::from(*params.get(*i).ok_or_else(overflow)?),
            Self::Coordinate(i) => i128::from(*coords.get(*i).ok_or_else(overflow)?),
            Self::Add(items) => items.iter().try_fold(0i128, |total, item| {
                total.checked_add(eval(item)?).ok_or_else(overflow)
            })?,
            Self::Mul(items) => items.iter().try_fold(1i128, |total, item| {
                total.checked_mul(eval(item)?).ok_or_else(overflow)
            })?,
            Self::Sub(a, b) => eval(a)?.checked_sub(eval(b)?).ok_or_else(overflow)?,
            Self::FloorDiv(a, d) => eval(a)?.checked_div_euclid(*d).ok_or_else(overflow)?,
            Self::ExactDiv(a, d) => {
                let value = eval(a)?;
                if value.checked_rem(*d) != Some(0) {
                    return Err(overflow());
                }
                value.checked_div(*d).ok_or_else(overflow)?
            }
            Self::Pow(a, power) => eval(a)?.checked_pow(*power).ok_or_else(overflow)?,
            Self::Max(a, b) => eval(a)?.max(eval(b)?),
            Self::Select(predicate, a, b) => {
                if predicate.evaluate(params, coords)? {
                    eval(a)?
                } else {
                    eval(b)?
                }
            }
        })
    }
    /// Substitute an affine coordinate transformation in a planned expression.
    pub(crate) fn substitute_coordinates(&self, coords: &[Self]) -> Self {
        let sub = |e: &Self| e.substitute_coordinates(coords);
        match self {
            Self::Coordinate(i) => coords[*i].clone(),
            Self::Add(items) => Self::Add(items.iter().map(sub).collect()),
            Self::Mul(items) => Self::Mul(items.iter().map(sub).collect()),
            Self::Sub(a, b) => Self::Sub(Box::new(sub(a)), Box::new(sub(b))),
            Self::FloorDiv(a, d) => Self::FloorDiv(Box::new(sub(a)), *d),
            Self::ExactDiv(a, d) => Self::ExactDiv(Box::new(sub(a)), *d),
            Self::Pow(a, p) => Self::Pow(Box::new(sub(a)), *p),
            Self::Max(a, b) => Self::Max(Box::new(sub(a)), Box::new(sub(b))),
            Self::Select(p, a, b) => Self::Select(
                Box::new(p.substitute_coordinates(coords)),
                Box::new(sub(a)),
                Box::new(sub(b)),
            ),
            _ => self.clone(),
        }
    }
    pub(crate) fn rust(&self, params: &[String], coords: &[String]) -> String {
        let emit = |e: &Self| e.rust(params, coords);
        match self {
            Self::Constant(value) => format!("{value}i128"),
            Self::Parameter(i) => format!("({} as i128)", params[*i]),
            Self::Coordinate(i) => format!("({} as i128)", coords[*i]),
            Self::Add(items) => format!(
                "({})",
                items
                    .is_empty()
                    .then(|| "0i128".to_owned())
                    .into_iter()
                    .chain(items.iter().map(emit))
                    .collect::<Vec<_>>()
                    .join(" + ")
            ),
            Self::Mul(items) => format!(
                "({})",
                items
                    .is_empty()
                    .then(|| "1i128".to_owned())
                    .into_iter()
                    .chain(items.iter().map(emit))
                    .collect::<Vec<_>>()
                    .join(" * ")
            ),
            Self::Sub(a, b) => format!("({} - {})", emit(a), emit(b)),
            Self::FloorDiv(a, d) => format!("({}).div_euclid({d}i128)", emit(a)),
            Self::ExactDiv(a, d) => format!("({} / {d}i128)", emit(a)),
            Self::Pow(a, p) => format!("({}).pow({p})", emit(a)),
            Self::Max(a, b) => format!("({}).max({})", emit(a), emit(b)),
            Self::Select(p, a, b) => format!(
                "(if {} {{ {} }} else {{ {} }})",
                p.rust(params, coords),
                emit(a),
                emit(b)
            ),
        }
    }
}

impl Predicate {
    // Empty conjunctions and disjunctions encode true and false.
    fn truth(&self) -> Option<bool> {
        match self {
            Self::And(xs) if xs.is_empty() => Some(true),
            Self::Or(xs) if xs.is_empty() => Some(false),
            _ => None,
        }
    }
    pub(crate) fn simplify(self) -> Self {
        let and = matches!(self, Self::And(_));
        let atom = match self {
            Self::And(xs) | Self::Or(xs) => {
                let mut terms = Vec::new();
                for x in xs.into_iter().map(Self::simplify) {
                    match x.truth() {
                        Some(t) if t != and => return x,
                        Some(_) => (),
                        None => terms.push(x),
                    }
                }
                return if terms.len() == 1 {
                    terms.remove(0)
                } else if and {
                    Self::And(terms)
                } else {
                    Self::Or(terms)
                };
            }
            Self::EqualZero(e) => Self::EqualZero(e.simplify()),
            Self::Nonnegative(e) => Self::Nonnegative(e.simplify()),
        };
        match atom.evaluate(&[], &[]) {
            Ok(true) => Self::And(vec![]),
            Ok(false) => Self::Or(vec![]),
            Err(_) => atom,
        }
    }

    pub fn evaluate(&self, params: &[i64], coords: &[i64]) -> CodegenResult<bool> {
        Ok(match self {
            Self::And(items) => {
                for item in items {
                    if !item.evaluate(params, coords)? {
                        return Ok(false);
                    }
                }
                true
            }
            Self::Or(items) => {
                for item in items {
                    if item.evaluate(params, coords)? {
                        return Ok(true);
                    }
                }
                false
            }
            Self::EqualZero(e) => e.evaluate(params, coords)? == 0,
            Self::Nonnegative(e) => e.evaluate(params, coords)? >= 0,
        })
    }
    fn substitute_coordinates(&self, coords: &[IntegerExpr]) -> Self {
        match self {
            Self::And(items) => Self::And(
                items
                    .iter()
                    .map(|p| p.substitute_coordinates(coords))
                    .collect(),
            ),
            Self::Or(items) => Self::Or(
                items
                    .iter()
                    .map(|p| p.substitute_coordinates(coords))
                    .collect(),
            ),
            Self::EqualZero(e) => Self::EqualZero(e.substitute_coordinates(coords)),
            Self::Nonnegative(e) => Self::Nonnegative(e.substitute_coordinates(coords)),
        }
    }
    pub(crate) fn rust(&self, params: &[String], coords: &[String]) -> String {
        match self {
            Self::And(items) => format!(
                "({})",
                items
                    .is_empty()
                    .then(|| "true".to_owned())
                    .into_iter()
                    .chain(items.iter().map(|p| p.rust(params, coords)))
                    .collect::<Vec<_>>()
                    .join(" && ")
            ),
            Self::Or(items) => format!(
                "({})",
                items
                    .is_empty()
                    .then(|| "false".to_owned())
                    .into_iter()
                    .chain(items.iter().map(|p| p.rust(params, coords)))
                    .collect::<Vec<_>>()
                    .join(" || ")
            ),
            Self::EqualZero(e) => format!("({} == 0)", e.rust(params, coords)),
            Self::Nonnegative(e) => format!("({} >= 0)", e.rust(params, coords)),
        }
    }
}

impl IntegerExpr {
    /// Render symbolic math with caller-provided parameter and coordinate names.
    pub fn display_math(&self, params: &[String], coords: &[String]) -> String {
        use IntegerExpr::{
            Add, Constant, Coordinate, ExactDiv, FloorDiv, Max, Mul, Parameter, Pow, Select, Sub,
        };
        let show = |e: &Self| e.display_math(params, coords);
        match self {
            Constant(n) => n.to_string(),
            Parameter(i) => params.get(*i).cloned().unwrap_or_else(|| format!("p{i}")),
            Coordinate(i) => coords.get(*i).cloned().unwrap_or_else(|| format!("k{i}")),
            Pow(base, exp) => format!("{}^{exp}", base.display_math_atom(params, coords)),
            Mul(items) => Self::display_product(items, params, coords),
            Add(items) => {
                let mut sum = String::new();
                for item in items {
                    let term = match item {
                        Select(..) | Add(_) | Sub(..) => item.display_math_factor(params, coords),
                        _ => show(item),
                    };
                    if sum.is_empty() {
                        sum = term;
                    } else if let Some(t) = term.strip_prefix('-') {
                        sum.push_str(" - ");
                        sum.push_str(t);
                    } else {
                        sum.push_str(" + ");
                        sum.push_str(&term);
                    }
                }
                if sum.is_empty() { "0".into() } else { sum }
            }
            Sub(a, b) => format!(
                "{} - {}",
                if matches!(**a, Select(..)) {
                    a.display_math_factor(params, coords)
                } else {
                    show(a)
                },
                b.display_math_factor(params, coords)
            ),
            ExactDiv(n, 1) | FloorDiv(n, 1) => show(n),
            ExactDiv(n, d) | FloorDiv(n, d) => {
                let numerator = if matches!(**n, Pow(..)) {
                    show(n)
                } else {
                    n.display_math_atom(params, coords)
                };
                let quotient = format!("{numerator} / {d}");
                if matches!(self, FloorDiv(..)) {
                    format!("floor({quotient})")
                } else {
                    quotient
                }
            }
            Max(a, b) => format!("max({}, {})", show(a), show(b)),
            Select(p, a, b) => format!(
                "if {} then {} else {}",
                p.display_math(params, coords),
                show(a),
                show(b)
            ),
        }
    }

    // Fold coefficients without reordering the sums inside factors.
    fn display_product(items: &[Self], params: &[String], coords: &[String]) -> String {
        let mut coefficient = 1_i128;
        let mut factors = Vec::new();
        let mut pending = items.iter().rev().collect::<Vec<_>>();
        while let Some(item) = pending.pop() {
            match item {
                Self::Mul(xs) => pending.extend(xs.iter().rev()),
                Self::Constant(0) => return "0".into(),
                Self::Constant(n) => {
                    if let Some(product) = coefficient.checked_mul(*n) {
                        coefficient = product;
                    } else {
                        factors.push(item);
                    }
                }
                _ => factors.push(item),
            }
        }
        match factors.as_slice() {
            [] => return coefficient.to_string(),
            [only] if coefficient == 1 => return only.display_math(params, coords),
            _ => (),
        }
        let product = factors
            .iter()
            .map(|item| item.display_math_factor(params, coords))
            .collect::<Vec<_>>()
            .join("*");
        match coefficient {
            -1 => format!("-{product}"),
            1 => product,
            _ => format!("{coefficient}*{product}"),
        }
    }

    fn display_math_atom(&self, p: &[String], k: &[String]) -> String {
        let s = self.display_math(p, k);
        match self {
            Self::Constant(0..)
            | Self::Parameter(_)
            | Self::Coordinate(_)
            | Self::Max(..)
            | Self::FloorDiv(_, 2..) => s,
            _ => format!("({s})"),
        }
    }
    fn display_math_factor(&self, p: &[String], k: &[String]) -> String {
        if let Self::FloorDiv(inner, 1) | Self::ExactDiv(inner, 1) = self {
            return inner.display_math_factor(p, k);
        }
        let s = self.display_math(p, k);
        if matches!(self, Self::Add(_) | Self::Sub(..) | Self::Select(..)) {
            format!("({s})")
        } else {
            s
        }
    }
}
impl Predicate {
    /// Render symbolic math with caller-provided parameter and coordinate names.
    pub fn display_math(&self, params: &[String], coords: &[String]) -> String {
        use IntegerExpr::{Add, Constant, FloorDiv, Mul};
        match self {
            Self::And(xs) | Self::Or(xs) => {
                let and = matches!(self, Self::And(_));
                if xs.is_empty() {
                    return and.to_string();
                }
                xs.iter()
                    .map(|x| {
                        let s = x.display_math(params, coords);
                        if and && matches!(x, Self::Or(_)) {
                            format!("({s})")
                        } else {
                            s
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(if and { " and " } else { " or " })
            }
            Self::EqualZero(e) | Self::Nonnegative(e) => {
                let equal = matches!(self, Self::EqualZero(_));
                let op = if equal { "==" } else { ">=" };
                let mut rhs = 0;
                let mut lhs = e.clone().simplify();
                if let Add(xs) = &lhs {
                    let rest = match xs.as_slice() {
                        [Constant(c), rest @ ..] if *c != i128::MIN => {
                            rhs = -c;
                            rest
                        }
                        rest => rest,
                    };
                    if equal
                        && let [x, Mul(fs)] = rest
                        && let [Constant(c), FloorDiv(n, d)] = fs.as_slice()
                        && *d > 0
                        && *c == -d
                        && x == n.as_ref()
                        && rhs >= 0
                        && rhs < *d
                    {
                        return format!("{} % {d} == {rhs}", x.display_math_factor(params, coords));
                    }
                    lhs = Add(rest.to_vec()).simplify();
                }
                format!("{} {op} {rhs}", lhs.display_math(params, coords))
            }
        }
    }
}
