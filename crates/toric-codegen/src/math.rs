use crate::{CodegenError, CodegenResult, IntegerExpr as I, Predicate as P};
use isl::{Aff, LocalSpace, LocalSpaceDim, PwAff, PwQPolynomial, Set};
use std::fmt::Write;

pub(crate) fn integer(value: &isl::Val) -> CodegenResult<i128> {
    value
        .to_string()
        .parse()
        .map_err(|_| CodegenError::Unsupported("integer coefficient exceeds i128".into()))
}

fn numerator(a: &Aff, params: usize, coords: usize) -> CodegenResult<(I, i128)> {
    let coeff = a
        .coefficients()
        .ok_or_else(|| CodegenError::Unsupported("NaN affine expression".into()))?;
    let den = integer(&a.denominator().unwrap())?;
    Ok((linear(a.local_space(), &coeff, params, coords)?, den))
}
pub(crate) fn integer_affine(a: &Aff, params: usize, coords: usize) -> CodegenResult<I> {
    let (n, d) = numerator(a, params, coords)?;
    Ok(I::FloorDiv(Box::new(n), d))
}
pub(crate) fn affine(a: &Aff, p: &[String], k: &[String]) -> CodegenResult<String> {
    Ok(integer_affine(a, p.len(), k.len())?.rust(p, k))
}
pub(crate) fn affine_float(a: &Aff, p: &[String], k: &[String]) -> CodegenResult<String> {
    let (num, den) = numerator(a, p.len(), k.len())?;
    Ok(format!("(({}) as f64 / {den}f64)", num.rust(p, k)))
}
fn linear(
    local: &LocalSpace,
    coeff: &isl::IntVec,
    params: usize,
    coords: usize,
) -> CodegenResult<I> {
    let mut parts = vec![I::Constant(integer(&coeff.element(0))?)];
    for (i, var) in (0..params)
        .map(I::Parameter)
        .chain((0..coords).map(I::Coordinate))
        .enumerate()
    {
        let c = integer(&coeff.element(i + 1))?;
        if c != 0 {
            parts.push(I::Mul(vec![I::Constant(c), var]));
        }
    }
    for i in 0..local.n_div() {
        let c = integer(&coeff.element(1 + params + coords + i))?;
        if c != 0 {
            if !local.div_is_known(i) {
                return Err(CodegenError::Unsupported("unknown local division".into()));
            }
            parts.push(I::Mul(vec![
                I::Constant(c),
                integer_affine(&local.div(i), params, coords)?,
            ]));
        }
    }
    Ok(I::Add(parts))
}
pub(crate) fn predicate(set: &Set, params: usize, coords: usize) -> CodegenResult<P> {
    let mut disj = Vec::new();
    for basic in set.clone().compute_divs()?.basic_sets() {
        let mut conj = Vec::new();
        for c in basic.constraints() {
            let lhs = linear(c.local_space(), &c.coefficients(), params, coords)?;
            conj.push(if c.is_equality() {
                P::EqualZero(lhs)
            } else {
                P::Nonnegative(lhs)
            });
        }
        disj.push(P::And(conj));
    }
    Ok(P::Or(disj))
}
pub(crate) fn guard(set: &Set, p: &[String], k: &[String]) -> CodegenResult<String> {
    Ok(predicate(set, p.len(), k.len())?.rust(p, k))
}
pub(crate) fn integer_pw_aff(a: &PwAff, params: usize, coords: usize) -> CodegenResult<I> {
    let mut result = I::Constant(0);
    let pieces = a.pieces().collect::<Vec<_>>();
    for (set, a) in pieces.into_iter().rev() {
        result = I::Select(
            Box::new(predicate(&set, params, coords)?),
            Box::new(integer_affine(&a, params, coords)?),
            Box::new(result),
        );
    }
    Ok(result)
}
fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
fn integer_piece(q: &isl::QPolynomial, params: usize, coords: usize) -> CodegenResult<I> {
    let mut denominator = 1i128;
    let mut terms = Vec::new();
    for term in q.terms()? {
        let coefficient = term.coefficient();
        let n = integer(&coefficient.numerator().unwrap())?;
        let d = integer(&coefficient.denominator().unwrap())?;
        denominator = (denominator / gcd(denominator, d))
            .checked_mul(d)
            .ok_or_else(|| {
                CodegenError::Unsupported("polynomial denominator exceeds i128".into())
            })?;
        let mut factors = Vec::new();
        for (dim, count) in [(LocalSpaceDim::Param, params), (LocalSpaceDim::Set, coords)] {
            for i in 0..count {
                let exp = term.exponent(dim, i);
                if exp > 0 {
                    let var = if dim == LocalSpaceDim::Param {
                        I::Parameter(i)
                    } else {
                        I::Coordinate(i)
                    };
                    factors.push(I::Pow(Box::new(var), exp));
                }
            }
        }
        for i in 0..term.dim(LocalSpaceDim::Div) {
            let exp = term.exponent(LocalSpaceDim::Div, i);
            if exp > 0 {
                factors.push(I::Pow(
                    Box::new(integer_affine(&term.div(i), params, coords)?),
                    exp,
                ));
            }
        }
        terms.push((n, d, factors));
    }
    let mut sum = Vec::new();
    for (n, d, mut factors) in terms {
        let scaled = n.checked_mul(denominator / d).ok_or_else(|| {
            CodegenError::Unsupported("scaled polynomial coefficient exceeds i128".into())
        })?;
        factors.insert(0, I::Constant(scaled));
        sum.push(I::Mul(factors));
    }
    Ok(I::ExactDiv(Box::new(I::Add(sum)), denominator).simplify())
}

// Boundary pieces may be specializations of the interior polynomial. Try the
// richest piece, and prove equality on each chamber using its affine hull.
fn common_rank(poly: &PwQPolynomial, domain: &Set) -> CodegenResult<Option<isl::QPolynomial>> {
    let mut candidate = None;
    let mut most = 0;
    for (_, q) in poly.pieces() {
        let count = q
            .terms()?
            .filter(|term| {
                (0..term.dim(LocalSpaceDim::Set)).any(|i| term.exponent(LocalSpaceDim::Set, i) > 0)
            })
            .count();
        if candidate.is_none() || count > most {
            candidate = Some(q);
            most = count;
        }
    }
    let Some(candidate) = candidate else {
        return Ok(None);
    };
    let mut uncovered = domain.clone();
    for (set, q) in poly.pieces() {
        if !candidate.plain_is_equal(&q) && !candidate.clone().sub(q)?.gist(&set)?.is_zero() {
            return Ok(None);
        }
        uncovered = uncovered.subtract(set)?;
    }
    // isl can omit the first point of each fiber because its rank is zero.
    if !uncovered.is_empty()? && !candidate.clone().gist(uncovered)?.is_zero() {
        return Ok(None);
    }
    Ok(Some(candidate))
}

pub(crate) fn integer_polynomial(
    poly: &PwQPolynomial,
    params: usize,
    coords: usize,
    rank_domain: Option<&Set>,
) -> CodegenResult<I> {
    if let Some(domain) = rank_domain
        && let Some(q) = common_rank(poly, domain)?
    {
        return integer_piece(&q, params, coords);
    }
    let mut groups: Vec<(I, Vec<P>)> = Vec::new();
    for (set, q) in poly.pieces() {
        let value = integer_piece(&q, params, coords)?;
        let guard = predicate(&set, params, coords)?;
        if let Some((_, guards)) = groups.iter_mut().find(|(v, _)| *v == value) {
            guards.push(guard);
        } else {
            groups.push((value, vec![guard]));
        }
    }
    let mut result = I::Constant(0);
    for (value, guards) in groups.into_iter().rev() {
        result = I::Select(Box::new(P::Or(guards)), Box::new(value), Box::new(result));
    }
    Ok(result.simplify())
}
pub(crate) fn polynomial(
    poly: &PwQPolynomial,
    p: &[String],
    k: &[String],
    float: bool,
) -> CodegenResult<String> {
    if !float {
        return Ok(integer_polynomial(poly, p.len(), k.len(), None)?.rust(p, k));
    }
    let mut out = String::new();
    for (set, q) in poly.pieces() {
        let mut sum = vec!["0.0f64".to_owned()];
        for term in q.terms()? {
            let mut factors = vec![format!("{:?}f64", term.coefficient().to_f64())];
            for (dim, vars) in [(LocalSpaceDim::Param, p), (LocalSpaceDim::Set, k)] {
                for (i, var) in vars.iter().enumerate() {
                    let exp = term.exponent(dim, i);
                    if exp > 0 {
                        factors.push(format!("({var} as f64).powi({exp})"));
                    }
                }
            }
            for i in 0..term.dim(LocalSpaceDim::Div) {
                let exp = term.exponent(LocalSpaceDim::Div, i);
                if exp > 0 {
                    factors.push(format!(
                        "({} as f64).powi({exp})",
                        affine(&term.div(i), p, k)?
                    ));
                }
            }
            sum.push(factors.join(" * "));
        }
        write!(
            out,
            "if {} {{ {} }} else ",
            guard(&set, p, k)?,
            sum.join(" + ")
        )
        .unwrap();
    }
    out.push_str("{ 0.0f64 }");
    Ok(format!("({out})"))
}

pub(crate) fn qpolynomial_pieces_math(
    poly: &PwQPolynomial,
    param_names: &[String],
    coord_names: &[String],
) -> CodegenResult<Vec<(Option<String>, String)>> {
    let (p, k) = (param_names.len(), coord_names.len());
    let mut pieces = Vec::new();
    for (set, q) in poly.pieces() {
        let pred = predicate(&set, p, k)?.simplify();
        let guard = (!matches!(&pred, P::And(xs) if xs.is_empty()) && !set.is_universe()?)
            .then(|| pred.display_math(param_names, coord_names));
        // A single floor can encode several residue classes in one isl
        // piece. Expose small periods without expanding large quasi-polynomials.
        if q.n_div() == 1
            && let Some(div) = q
                .terms()?
                .find_map(|term| (term.exponent(LocalSpaceDim::Div, 0) > 0).then(|| term.div(0)))
        {
            let (num, d) = numerator(&div, p, k)?;
            if (2..=8).contains(&d)
                && let I::Parameter(i) = num.simplify()
            {
                let name = param_names
                    .get(i)
                    .ok_or_else(|| CodegenError::Internal("missing parameter".into()))?;
                let modulo = div.scale_val(d as i64).mod_val(d as i64);
                for r in 0..d as i64 {
                    let residue =
                        Set::from_basic_set(modulo.clone().add_constant(-r).zero_basic_set()?);
                    if set.clone().intersect(residue.clone())?.is_empty()? {
                        continue;
                    }
                    let reduced = q.clone().gist(residue)?;
                    let parity = format!("{name} % {d} == {r}");
                    let condition = match &guard {
                        Some(g) if g.contains(" or ") => format!("({g}) and {parity}"),
                        Some(g) => format!("{g} and {parity}"),
                        None => parity,
                    };
                    pieces.push((
                        Some(condition),
                        integer_piece(&reduced, p, k)?.display_math(param_names, coord_names),
                    ));
                }
                continue;
            }
        }
        pieces.push((
            guard,
            integer_piece(&q, p, k)?
                .simplify()
                .display_math(param_names, coord_names),
        ));
    }
    Ok(pieces)
}
