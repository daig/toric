//! Total Presburger functions between lattice domains.

use std::fmt;

use isl::{Context, Map, MapDim, MapSpace, MultiAff, Point, PwMultiAff, Set, SetDim};

use crate::dom::AffBuilder;
use crate::{AffCoordMode, CoverageError, Dom, GeomError, GeomResult, PresburgerExpr, RatVec};

/// A point in both coordinate systems at a concrete parameter assignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MorphismPointWitness {
    pub params: Vec<(String, i64)>,
    pub lattice_coords: Vec<i64>,
    pub ambient_coords: RatVec,
}

/// A concrete counterexample to a proposed morphism.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MorphismFailure {
    /// A source point has no integer image.
    NotTotalOrNonIntegral {
        missing_source: MorphismPointWitness,
    },
    /// The same source point has two distinct images.
    NotSingleValued {
        source: MorphismPointWitness,
        first_target: MorphismPointWitness,
        second_target: MorphismPointWitness,
    },
    /// A valid lattice image lies outside the declared target.
    OutOfTarget {
        source: MorphismPointWitness,
        target_point: MorphismPointWitness,
    },
    /// The arms do not partition the source.
    InvalidPiecewisePartition {
        coverage: CoverageError,
        params: Vec<(String, i64)>,
    },
}

/// Two distinct source points with the same image.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InjectivityCollision {
    pub params: Vec<(String, i64)>,
    pub first_source: MorphismPointWitness,
    pub second_source: MorphismPointWitness,
    pub target_point: MorphismPointWitness,
}

/// A counterexample to bijectivity onto the declared target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BijectivityFailure {
    NotInjective(InjectivityCollision),
    NotSurjective {
        uncovered_target: MorphismPointWitness,
    },
}

fn write_params(f: &mut fmt::Formatter<'_>, params: &[(String, i64)]) -> fmt::Result {
    for (i, (name, value)) in params.iter().enumerate() {
        let separator = if i == 0 { " at " } else { ", " };
        write!(f, "{separator}{name}={value}")?;
    }
    Ok(())
}

impl MorphismPointWitness {
    fn write_coords(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "lattice {:?} (ambient {})",
            self.lattice_coords, self.ambient_coords
        )
    }
}

impl fmt::Display for MorphismPointWitness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_coords(f)?;
        write_params(f, &self.params)
    }
}

impl fmt::Display for MorphismFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotTotalOrNonIntegral { missing_source } => {
                write!(f, "no integer image for {missing_source}")
            }
            Self::NotSingleValued {
                source,
                first_target,
                second_target,
            } => {
                source.write_coords(f)?;
                write!(f, " maps to both ")?;
                first_target.write_coords(f)?;
                write!(f, " and {second_target}")
            }
            Self::OutOfTarget {
                source,
                target_point,
            } => {
                source.write_coords(f)?;
                write!(f, " maps outside the target to {target_point}")
            }
            Self::InvalidPiecewisePartition { coverage, params } => {
                write!(f, "{coverage}")?;
                write_params(f, params)
            }
        }
    }
}

impl fmt::Display for InjectivityCollision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.first_source.write_coords(f)?;
        write!(f, " and ")?;
        self.second_source.write_coords(f)?;
        write!(f, " both map to ")?;
        self.target_point.write_coords(f)?;
        write_params(f, &self.params)
    }
}

impl fmt::Display for BijectivityFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotInjective(collision) => collision.fmt(f),
            Self::NotSurjective { uncovered_target } => {
                write!(f, "no preimage for target point {uncovered_target}")
            }
        }
    }
}

fn coordinate(point: &Point, dim: SetDim, i: usize) -> GeomResult<i64> {
    point.coordinate(dim, i).to_i64().ok_or_else(|| {
        GeomError::InvalidInput(format!("coordinate {dim:?} {i} does not fit in i64"))
    })
}

fn parameters(dom: &Dom, point: &Point) -> GeomResult<Vec<(String, i64)>> {
    dom.param_names()
        .iter()
        .enumerate()
        .map(|(i, name)| Ok((name.clone(), coordinate(point, SetDim::Param, i)?)))
        .collect()
}

fn coordinates(point: &Point, offset: usize, count: usize) -> GeomResult<Vec<i64>> {
    (offset..offset + count)
        .map(|i| coordinate(point, SetDim::Set, i))
        .collect()
}

impl MorphismPointWitness {
    // A wrapped product stores all tuple coordinates consecutively, after the parameters.
    fn decode(dom: &Dom, point: &Point, offset: usize) -> GeomResult<Self> {
        let lattice_coords = coordinates(point, offset, dom.dim())?;
        let ambient_coords = dom
            .lattice()
            .to_ambient_coords(&RatVec::from_ints(&lattice_coords))?;
        Ok(Self {
            params: parameters(dom, point)?,
            lattice_coords,
            ambient_coords,
        })
    }
}

fn check_dim(expected: usize, actual: usize) -> GeomResult<()> {
    if expected != actual {
        return Err(GeomError::DimensionMismatch { expected, actual });
    }
    Ok(())
}

fn endpoint_space(source: &Dom, target: &Dom) -> GeomResult<MapSpace> {
    if !source.ctx().same_context(target.ctx()) {
        return Err(GeomError::ContextMismatch);
    }
    let input = source.raw_coords().set_space();
    let output = target.raw_coords().set_space();
    if source.param_names() != target.param_names()
        || !input.as_space().has_equal_params(output.as_space())
        || !input.is_proper_set()
        || !output.is_proper_set()
    {
        return Err(GeomError::SpaceMismatch);
    }
    Ok(MapSpace::from_domain_and_range(input, output))
}

fn check_map_space(graph: &Map, expected: &MapSpace) -> GeomResult<()> {
    if !graph.ctx().same_context(expected.ctx()) {
        return Err(GeomError::ContextMismatch);
    }
    if graph.basic_maps().any(|part| part.is_rational()) {
        return Err(GeomError::InvalidInput(
            "expected an integer morphism graph".into(),
        ));
    }
    let space = graph.map_space();
    check_dim(expected.n_domain(), space.n_domain())?;
    check_dim(expected.n_range(), space.n_range())?;
    if !graph.space().has_equal_params(expected.as_space())
        || !graph.space().has_equal_tuples(expected.as_space())
    {
        return Err(GeomError::SpaceMismatch);
    }
    Ok(())
}

fn check_single_valued(graph: &Map, source: &Dom, target: &Dom) -> GeomResult<()> {
    if graph.is_single_valued()? {
        return Ok(());
    }
    let ordered = Map::lex_lt(target.raw_coords().set_space())?.wrap();
    let point = graph
        .clone()
        .range_product(graph)?
        .intersect_range(ordered)?
        .wrap()
        .sample_point()?
        .ok_or_else(|| GeomError::InvalidInput("missing witness for a multivalued graph".into()))?;
    Err(MorphismFailure::NotSingleValued {
        source: MorphismPointWitness::decode(source, &point, 0)?,
        first_target: MorphismPointWitness::decode(target, &point, source.dim())?,
        second_target: MorphismPointWitness::decode(target, &point, source.dim() + target.dim())?,
    }
    .into())
}

fn check_range(graph: &Map, source: &Dom, target: &Dom) -> GeomResult<()> {
    let outside = graph.clone().subtract_range(target.raw_coords())?;
    if let Some(point) = outside.wrap().sample_point()? {
        return Err(MorphismFailure::OutOfTarget {
            source: MorphismPointWitness::decode(source, &point, 0)?,
            target_point: MorphismPointWitness::decode(target, &point, source.dim())?,
        }
        .into());
    }
    Ok(())
}

/// A validated Stage-1 piecewise quasi-affine function in canonical lattice coordinates.
#[derive(Clone, Debug)]
pub struct Morphism {
    source: Dom,
    target: Dom,
    graph: Map,
}

impl Morphism {
    /// Restrict the candidate to the source and prove it defines a total function into the target.
    pub fn from_map(source: Dom, target: Dom, graph: Map) -> GeomResult<Self> {
        check_map_space(&graph, &endpoint_space(&source, &target)?)?;
        // Clipping the range here would hide both extra images and out-of-target images.
        let graph = graph.intersect_domain(source.raw_coords())?;
        check_single_valued(&graph, &source, &target)?;
        let missing = source
            .raw_coords()
            .clone()
            .subtract(graph.clone().domain()?)?;
        if let Some(point) = missing.sample_point()? {
            return Err(MorphismFailure::NotTotalOrNonIntegral {
                missing_source: MorphismPointWitness::decode(&source, &point, 0)?,
            }
            .into());
        }
        check_range(&graph, &source, &target)?;
        Ok(Self {
            source,
            target,
            graph,
        })
    }

    /// Interpret the input and output tuples as integer lattice components.
    pub fn from_pw_multi_aff(source: Dom, target: Dom, pma: PwMultiAff) -> GeomResult<Self> {
        if !pma.space().is_map() || pma.pieces().any(|(_, value)| value.involves_nan()) {
            return Err(GeomError::InvalidInput(
                "expected a finite map-valued expression".into(),
            ));
        }
        Self::from_map(source, target, Map::from_pw_multi_aff(pma)?)
    }

    /// Compile exact rational outputs, rejecting non-integral images on the source.
    pub fn from_quasi_affine(
        source: Dom,
        target: Dom,
        outputs: &[PresburgerExpr],
        mode: AffCoordMode,
    ) -> GeomResult<Self> {
        check_dim(target.dim(), outputs.len())?;
        let space = endpoint_space(&source, &target)?;
        let builder = AffBuilder::new(
            source.raw_coords().set_space(),
            source.param_names(),
            source.lattice().basis(),
            mode,
        );
        let components = builder.outputs(outputs, target.lattice())?;
        // isl encodes each rational Aff as den * out_j = num, including local
        // divisions. Thus only integral images enter the integer graph.
        let graph = Map::from_multi_aff(MultiAff::new(space, components))?;
        Self::from_map(source, target, graph)
    }

    /// Combine functions over an exact disjoint partition, for all parameter values.
    pub fn piecewise(source: Dom, target: Dom, arms: &[(Dom, Morphism)]) -> GeomResult<Self> {
        let mut graph = Map::empty(endpoint_space(&source, &target)?);
        let pieces: Vec<_> = arms.iter().map(|(dom, _)| dom).collect();
        if let Some((coverage, point)) = source.partition_failure(&pieces)? {
            return Err(MorphismFailure::InvalidPiecewisePartition {
                coverage,
                params: parameters(&source, &point)?,
            }
            .into());
        }
        for (domain, arm) in arms {
            target.compatible(&arm.target)?;
            graph = graph.union(arm.graph_on(domain)?)?;
        }
        Self::from_map(source, target, graph)
    }

    pub fn identity(dom: &Dom) -> GeomResult<Self> {
        let identity = MultiAff::identity(endpoint_space(dom, dom)?);
        Self::from_map(dom.clone(), dom.clone(), Map::from_multi_aff(identity)?)
    }

    pub fn source(&self) -> &Dom {
        &self.source
    }
    pub fn target(&self) -> &Dom {
        &self.target
    }
    pub fn graph(&self) -> &Map {
        &self.graph
    }
    pub fn ctx(&self) -> &Context {
        self.source.ctx()
    }
    pub fn param_names(&self) -> &[String] {
        self.source.param_names()
    }

    /// Extract the piecewise function in lattice components, including on empty domains.
    pub fn as_pw_multi_aff(&self) -> GeomResult<PwMultiAff> {
        PwMultiAff::from_map(&self.graph)?.ok_or_else(|| {
            GeomError::InvalidInput("cannot extract a function from the morphism graph".into())
        })
    }

    fn apply_point(&self, params: &[i64], coords: &RatVec) -> GeomResult<Point> {
        check_dim(self.source.n_params(), params.len())?;
        check_dim(self.source.dim(), coords.len())?;
        if !coords.is_integer() {
            return Err(GeomError::InvalidInput(
                "point is off the source lattice".into(),
            ));
        }
        let mut graph = self.graph.clone();
        for (i, &value) in params.iter().enumerate() {
            graph = graph.fix_val(MapDim::Param, i, value)?;
        }
        for (i, value) in coords.as_slice().iter().enumerate() {
            graph = graph.fix_val(MapDim::In, i, value.to_isl_val(self.ctx())?)?;
        }
        graph
            .range()?
            .sample_point()?
            .ok_or_else(|| GeomError::InvalidInput("point is outside the morphism source".into()))
    }

    /// Apply the function in integer lattice coordinates at the given parameters.
    pub fn apply_lattice_point(&self, params: &[i64], coords: &[i64]) -> GeomResult<Vec<i64>> {
        let point = self.apply_point(params, &RatVec::from_ints(coords))?;
        coordinates(&point, 0, self.target.dim())
    }

    /// Apply the function in physical coordinates at the given parameters.
    pub fn apply_ambient_point(&self, params: &[i64], point: &RatVec) -> GeomResult<RatVec> {
        let coords = self.source.lattice().to_lattice_coords(point)?;
        self.target
            .ambient_point(&self.apply_point(params, &coords)?)
    }

    /// Compose in execution order. Only the actual image must lie in the next source.
    pub fn then(&self, next: &Self) -> GeomResult<Self> {
        self.target.compatible(&next.source)?;
        check_range(&self.graph, &self.source, &next.source)?;
        let graph = self.graph.clone().apply_range(&next.graph)?;
        Self::from_map(self.source.clone(), next.target.clone(), graph)
    }

    /// Apply `first`, followed by this function.
    pub fn compose(&self, first: &Self) -> GeomResult<Self> {
        first.then(self)
    }

    fn graph_on(&self, subdomain: &Dom) -> GeomResult<Map> {
        if !subdomain.is_subset(&self.source)? {
            return Err(GeomError::InvalidInput(
                "subdomain extends outside the source".into(),
            ));
        }
        Ok(self
            .graph
            .clone()
            .intersect_domain(subdomain.raw_coords())?)
    }

    /// Restrict the source to a subset while keeping the declared target.
    pub fn restrict(&self, subdomain: &Dom) -> GeomResult<Self> {
        Ok(Self {
            source: subdomain.clone(),
            target: self.target.clone(),
            graph: self.graph_on(subdomain)?,
        })
    }

    /// Change the target domain on the same lattice, checking that it contains the image.
    pub fn with_target(&self, new_target: Dom) -> GeomResult<Self> {
        self.target.compatible(&new_target)?;
        check_range(&self.graph, &self.source, &new_target)?;
        Ok(Self {
            source: self.source.clone(),
            target: new_target,
            graph: self.graph.clone(),
        })
    }

    /// Return the same graph with its exact image as the target.
    pub fn onto_image(&self) -> GeomResult<Self> {
        self.with_target(self.image()?)
    }

    /// All points reached by the graph.
    pub fn image(&self) -> GeomResult<Dom> {
        Ok(self.target.with_coords(self.graph.clone().range()?))
    }

    /// Compute the image of a subset of the source.
    pub fn image_of(&self, subdomain: &Dom) -> GeomResult<Dom> {
        Ok(self.target.with_coords(self.graph_on(subdomain)?.range()?))
    }

    /// All source points whose images belong to `target_subset`.
    pub fn preimage(&self, target_subset: &Dom) -> GeomResult<Dom> {
        self.target.compatible(target_subset)?;
        let graph = self
            .graph
            .clone()
            .intersect_range(target_subset.raw_coords())?;
        Ok(self.source.with_coords(graph.domain()?))
    }

    /// Look for two lexicographically ordered inputs sharing an output.
    pub fn check_injective(&self) -> GeomResult<Result<(), InjectivityCollision>> {
        let ordered = Map::lex_lt(self.source.raw_coords().set_space())?.wrap();
        let collisions = self
            .graph
            .clone()
            .domain_product(&self.graph)?
            .intersect_domain(ordered)?;
        let Some(point) = collisions.wrap().sample_point()? else {
            return Ok(Ok(()));
        };
        let dim = self.source.dim();
        let first_source = MorphismPointWitness::decode(&self.source, &point, 0)?;
        Ok(Err(InjectivityCollision {
            params: first_source.params.clone(),
            first_source,
            second_source: MorphismPointWitness::decode(&self.source, &point, dim)?,
            target_point: MorphismPointWitness::decode(&self.target, &point, 2 * dim)?,
        }))
    }

    pub fn is_injective(&self) -> GeomResult<bool> {
        Ok(self.graph.is_injective()?)
    }

    fn uncovered_target(&self) -> GeomResult<Set> {
        Ok(self
            .target
            .raw_coords()
            .clone()
            .subtract(self.graph.clone().range()?)?)
    }

    /// Check coverage of the declared target, including all parameter assignments.
    pub fn check_surjective(&self) -> GeomResult<Result<(), MorphismPointWitness>> {
        match self.uncovered_target()?.sample_point()? {
            None => Ok(Ok(())),
            Some(point) => Ok(Err(MorphismPointWitness::decode(&self.target, &point, 0)?)),
        }
    }

    pub fn is_surjective(&self) -> GeomResult<bool> {
        Ok(self.uncovered_target()?.is_empty()?)
    }

    /// Report a collision first, then check for uncovered target points.
    pub fn check_bijective(&self) -> GeomResult<Result<(), BijectivityFailure>> {
        if let Err(collision) = self.check_injective()? {
            return Ok(Err(BijectivityFailure::NotInjective(collision)));
        }
        Ok(self
            .check_surjective()?
            .map_err(|uncovered_target| BijectivityFailure::NotSurjective { uncovered_target }))
    }

    pub fn is_bijective(&self) -> GeomResult<bool> {
        Ok(self.is_injective()? && self.is_surjective()?)
    }

    /// Invert a bijection onto its declared target. For an injective function
    /// with a larger target, call [`Self::onto_image`] first.
    pub fn inverse(&self) -> GeomResult<Self> {
        self.check_bijective()??;
        Ok(Self {
            source: self.target.clone(),
            target: self.source.clone(),
            graph: self.graph.clone().reverse(),
        })
    }

    /// Parameterize the preimage by target lattice components. The second set
    /// is a zero-dimensional tuple describing all legal target parameters,
    /// including those whose fibers are empty.
    pub fn fiber(&self, fiber_param_names: &[String]) -> GeomResult<(Dom, Set)> {
        let dim = self.target.dim();
        let p = self.source.n_params();
        check_dim(dim, fiber_param_names.len())?;
        let mut names = self.param_names().to_vec();
        let mut space = MapSpace::from_set(self.target.raw_coords().set_space());
        for (j, name) in fiber_param_names.iter().enumerate() {
            if name.is_empty() || names.contains(name) {
                return Err(GeomError::InvalidInput(
                    "fiber parameters must have fresh, unique, nonempty names".into(),
                ));
            }
            names.push(name.clone());
            space = space.set_dim_name(MapDim::Out, j, name.as_str());
        }
        // The identity gives both copies of the target tuple the same new
        // dimension names before they become parameter identifiers.
        let rename = Map::from_multi_aff(MultiAff::identity(space))?;
        let coords = self
            .graph
            .clone()
            .apply_range(&rename)?
            .move_dims((MapDim::Param, p), (MapDim::Out, 0), dim)
            .domain()?;
        let context = self.target.raw_coords().clone().apply(rename)?.move_dims(
            (SetDim::Param, p),
            (SetDim::Set, 0),
            dim,
        );
        let fiber = Dom::from_lattice_coords(self.source.lattice().clone(), names, coords)?;
        Ok((fiber, context))
    }
}
