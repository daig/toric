// Shared inputs for interpreter and standalone Rust checks.
use super::*;
use BinaryOp::{Dot, Mul};
use ExprKind::{ClosedSum, FourierEval, IndexToVecR, VecLit};
use UnaryOp::{Cos, ExpI, IntToFloat, Sin};

fn mul(a: Expr, b: Expr) -> Expr {
    Expr::binary(Mul, a, b)
}

fn sum(dom: &DomExpr, body: Expr) -> Expr {
    Expr::new(ClosedSum {
        var: "n".into(),
        dom: dom.clone(),
        body: Box::new(body),
    })
}

fn dot(rhs: Expr) -> Expr {
    Expr::binary(Dot, Expr::new(IndexToVecR("n".into())), rhs)
}

fn wave() -> Expr {
    Expr::unary(
        ExpI,
        mul(Expr::float(std::f64::consts::TAU), dot(Expr::var("xi"))),
    )
}

pub fn moments(dim: usize) -> (Program, SpaceId) {
    use toric_geom::ConstraintRel::{Ge, Le};
    let (mut p, space, lattice) = setup(dim);
    let hs = |a: &[i64], t, rel| {
        toric_geom::ParamHalfSpace::new(
            RatVec::from_ints(a),
            RatVec::from_ints(&[t]),
            rel,
            Rat::from_int(0),
        )
    };
    let halfspaces = if dim == 2 {
        vec![hs(&[1, 0], 0, Ge), hs(&[0, 1], 0, Ge), hs(&[2, 2], 1, Le)]
    } else {
        vec![
            hs(&[0, 0, 1], 0, Ge),
            hs(&[1, 0, 1], 1, Le),
            hs(&[-1, 0, 1], 1, Le),
            hs(&[0, 1, 1], 1, Le),
            hs(&[0, -1, 1], 1, Le),
        ]
    };
    let dom = DomExpr::PolyAtLattice {
        lattice,
        poly: PolyExpr::HalfSpaces {
            space,
            param_names: vec!["t".into()],
            halfspaces,
        },
    };
    let projection = dot(Expr::new(VecLit {
        space,
        elements: (1..=dim).map(|j| Expr::float(j as f64)).collect(),
    }));
    for (name, weight) in [
        ("first", Expr::unary(IntToFloat, coord("n", 0))),
        ("second", mul(projection.clone(), projection)),
    ] {
        function(
            &mut p,
            name,
            vec![ParamDecl::new("t")],
            vec![ArgDecl::new("xi", Ty::VecR { space, dim })],
            Ty::Complex,
            sum(&dom, mul(weight, wave())),
        );
    }
    (p, space)
}

pub fn frequencies(dim: usize) -> Vec<Vec<f64>> {
    [
        [0.13, -0.27, 0.17],
        [0.25, 0.0, 0.0],
        [1e-11, -2e-11, 3e-11],
        [0.0; 3],
    ]
    .into_iter()
    .map(|x| x[..dim].to_vec())
    .collect()
}

pub fn other_weights() -> (Program, SpaceId) {
    let (mut p, s, l) = setup(1);
    let dom = box_dom(s, l, &[(-2, 5)]);
    let k = coord("n", 0);
    let x = Expr::unary(IntToFloat, k.clone());
    let a = mul(
        mul(Expr::float(std::f64::consts::TAU), Expr::var("alpha")),
        x.clone(),
    );
    let cosine = Expr::unary(Cos, a.clone());
    let inner = sum(&dom, Expr::unary(Sin, a.clone()));
    for (name, body) in [
        (
            "mixed",
            Expr::binary(
                BinaryOp::Add,
                x.clone(),
                Expr::unary(
                    Cos,
                    Expr::binary(BinaryOp::Add, a.clone(), Expr::float(0.41)),
                ),
            ),
        ),
        ("linear", mul(x.clone(), cosine.clone())),
        (
            "quadratic",
            mul(
                Expr::unary(IntToFloat, mul(k.clone(), k)),
                Expr::unary(Sin, a),
            ),
        ),
        (
            "product",
            mul(cosine.clone(), Expr::unary(Sin, mul(Expr::float(-0.37), x))),
        ),
        ("nested", mul(inner, cosine)),
    ] {
        function(
            &mut p,
            name,
            vec![],
            vec![ArgDecl::new("alpha", Ty::Float)],
            Ty::Float,
            sum(&dom, body),
        );
    }
    let lattice = Lattice::hexagonal_a2();
    let space = p.add_space("A2", lattice.space().clone());
    let id = p.add_lattice("hex", space, lattice);
    let window = box_dom(space, id, &[(-2, 2); 2]);
    let DomExpr::PolyAtLattice { poly, .. } = window.clone() else {
        unreachable!()
    };
    let fourier = Expr::new(FourierEval {
        poly,
        arg: Box::new(Expr::var("xi")),
        inverse: false,
    });
    for (name, body) in [
        ("gram", mul(dot(Expr::new(IndexToVecR("n".into()))), wave())),
        (
            "invariant",
            mul(fourier, Expr::unary(Cos, dot(Expr::var("xi")))),
        ),
    ] {
        function(
            &mut p,
            name,
            vec![],
            vec![ArgDecl::new("xi", Ty::VecR { space, dim: 2 })],
            Ty::Complex,
            sum(&window, body),
        );
    }
    (p, space)
}

pub fn reference(ctx: &Context, p: &Program, name: &str, params: &[i64], args: &[Value]) -> Value {
    let expected = Evaluator::new(ctx, p)
        .with_closed_sum_mode(ClosedSumMode::BruteForce)
        .call(name, params, args)
        .unwrap();
    let actual = eval_function(ctx, p, name, params, args).unwrap();
    let error = match (&actual, &expected) {
        (Value::Float(a), Value::Float(b)) => (a - b).abs(),
        (Value::Complex(a), Value::Complex(b)) => (*a - *b).norm(),
        _ => panic!("unexpected result type"),
    };
    assert!(
        error < 1e-10,
        "{name} {params:?} {args:?}: {actual:?} vs {expected:?}"
    );
    expected
}
