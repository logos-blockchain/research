//! The compiled constraint system of an AIR ([`Program`]): a DAG of nodes
//! with common sub-expressions shared, its constraints and its bus
//! interactions as node ids, evaluated at a row of the trace, at a point
//! of the quotient domain (packed), or at an out-of-domain point.

use std::collections::HashMap;

use p3_air::{Air, BaseAir};
use p3_field::{Algebra, Field, PackedField, TwoAdicField};
use p3_matrix::Matrix;
use pq_air::AirSuite;
use pq_circuit::StatementAir;

use super::symbolic::{Input, Sym, SymBuilder};
use crate::Mat;

/// The index of a node in [`Program::nodes`]; children precede parents.
pub type NodeId = usize;

/// A node of the DAG.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Node<F> {
    /// A constant.
    Const(F),
    /// An input.
    Input(Input),
    /// `x + y`.
    Add(NodeId, NodeId),
    /// `x − y`.
    Sub(NodeId, NodeId),
    /// `−x`.
    Neg(NodeId),
    /// `x · y`.
    Mul(NodeId, NodeId),
}

/// A bus interaction: on every row, the tuple `fields` with multiplicity
/// `count` on bus `bus`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interaction {
    /// The bus: its index in [`Program::buses`] (order of first use).
    pub bus: usize,
    /// The tuple's elements.
    pub fields: Vec<NodeId>,
    /// The signed multiplicity.
    pub count: NodeId,
    /// The AIR's declared per-row bound of `|count|`.
    pub count_weight: u32,
}

/// The values a row's constraints read: `V` for the trace cells, periodic
/// values and selectors (base field, packed base field, or extension at an
/// out-of-domain point), `F` for the public values.
#[derive(Clone, Copy, Debug)]
pub struct RowView<'a, V, F> {
    /// The main row.
    pub main: &'a [V],
    /// The next main row.
    pub next: &'a [V],
    /// The preprocessed row.
    pub prep: &'a [V],
    /// The next preprocessed row.
    pub prep_next: &'a [V],
    /// The periodic columns' values.
    pub periodic: &'a [V],
    /// The public values.
    pub publics: &'a [F],
    /// `L_0` at the point.
    pub first: V,
    /// `L_{N−1}` at the point.
    pub last: V,
    /// `X − ω^{N−1}` at the point.
    pub transition: V,
}

/// An AIR compiled into a DAG, with its fixed data (preprocessed trace,
/// periodic columns, height).
#[derive(Clone, Debug)]
pub struct Program<F> {
    constraints: Vec<NodeId>,
    interactions: Vec<Interaction>,
    nodes: Vec<Node<F>>,
    next_main: Vec<usize>,
    next_prep: Vec<usize>,
    degree: usize,
    node_degree: Vec<usize>,
    buses: Vec<String>,
    main_width: usize,
    num_publics: usize,
    height: usize,
    prep: Mat<F>,
    periodic: Vec<Vec<F>>,
}

/// Interns trees into the DAG: structurally equal sub-expressions become
/// one node (keyed by the node with its children's ids), and a shared
/// subtree (one `Arc`) is walked once.
struct Interner<F> {
    nodes: Vec<Node<F>>,
    index: HashMap<Node<F>, NodeId>,
    by_ptr: HashMap<*const Sym<F>, NodeId>,
}

impl<F: Field> Interner<F> {
    fn node(&mut self, node: Node<F>) -> NodeId {
        *self.index.entry(node).or_insert_with(|| {
            self.nodes.push(node);
            self.nodes.len() - 1
        })
    }

    /// The node of `root`, children first (an explicit stack: no recursion
    /// on deep trees).
    fn intern(&mut self, root: &Sym<F>) -> NodeId {
        enum Frame<'a, F> {
            Enter(&'a Sym<F>),
            Exit(&'a Sym<F>),
        }
        let mut stack = vec![Frame::Enter(root)];
        let mut ids: Vec<NodeId> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(sym) => {
                    if let Some(&id) = self.by_ptr.get(&core::ptr::from_ref(sym)) {
                        ids.push(id);
                        continue;
                    }
                    stack.push(Frame::Exit(sym));
                    match sym {
                        Sym::Const(_) | Sym::Input(_) => {}
                        Sym::Neg(x) => stack.push(Frame::Enter(x)),
                        Sym::Add(x, y) | Sym::Sub(x, y) | Sym::Mul(x, y) => {
                            // `x` is interned first: its id is pushed first.
                            stack.push(Frame::Enter(y));
                            stack.push(Frame::Enter(x));
                        }
                    }
                }
                Frame::Exit(sym) => {
                    let node = match sym {
                        Sym::Const(c) => Node::Const(*c),
                        Sym::Input(i) => Node::Input(*i),
                        Sym::Neg(_) => Node::Neg(ids.pop().expect("an operand")),
                        Sym::Add(..) | Sym::Sub(..) | Sym::Mul(..) => {
                            let y = ids.pop().expect("an operand");
                            let x = ids.pop().expect("an operand");
                            match sym {
                                Sym::Add(..) => Node::Add(x, y),
                                Sym::Sub(..) => Node::Sub(x, y),
                                _ => Node::Mul(x, y),
                            }
                        }
                    };
                    let id = self.node(node);
                    self.by_ptr.insert(core::ptr::from_ref(sym), id);
                    ids.push(id);
                }
            }
        }
        debug_assert_eq!(ids.len(), 1);
        ids[0]
    }
}

impl<F: Field> Program<F> {
    /// Compiles `air`: runs its `eval` once on B's symbolic builder, then
    /// interns the constraints and interactions into one DAG.
    pub fn compile<S: AirSuite<F = F>>(air: &StatementAir<S>) -> Self {
        Self::compile_air(air, air.height())
    }

    /// Compiles any AIR whose trace has `height` rows (a power of two).
    ///
    /// # Panics
    ///
    /// If the height is not a power of two, if the AIR declares local or
    /// exclusive interactions, if a bus has tuples of two widths, or if a
    /// periodic column's length does not divide the height.
    pub fn compile_air<A>(air: &A, height: usize) -> Self
    where
        A: BaseAir<F> + Air<SymBuilder<F>>,
    {
        assert!(height.is_power_of_two(), "height {height}");
        let main_width = air.width();
        let periodic = air.periodic_columns().into_owned();
        for column in &periodic {
            assert!(
                !column.is_empty() && height.is_multiple_of(column.len()),
                "a periodic column of length {} on a height of {height}",
                column.len()
            );
        }
        let prep = air
            .preprocessed_trace()
            .unwrap_or_else(|| Mat::new(Vec::new(), 0));
        let prep_width = air.preprocessed_width();
        assert_eq!(prep.width(), prep_width, "preprocessed width");
        assert!(
            prep_width == 0 || prep.height() == height,
            "preprocessed height"
        );
        let num_publics = air.num_public_values();
        let mut builder = SymBuilder::new(main_width, prep_width, num_publics, periodic.len());
        air.eval(&mut builder);

        let mut interner = Interner {
            nodes: Vec::new(),
            index: HashMap::new(),
            by_ptr: HashMap::new(),
        };
        let constraints: Vec<NodeId> = builder
            .constraints
            .iter()
            .map(|c| interner.intern(c))
            .collect();
        let mut buses: Vec<String> = Vec::new();
        let mut widths: Vec<usize> = Vec::new();
        let interactions = builder
            .interactions
            .iter()
            .map(|i| {
                let bus = buses.iter().position(|b| *b == i.bus).unwrap_or_else(|| {
                    buses.push(i.bus.clone());
                    widths.push(i.fields.len());
                    buses.len() - 1
                });
                assert_eq!(
                    widths[bus],
                    i.fields.len(),
                    "bus {:?}: tuples of two widths",
                    i.bus
                );
                Interaction {
                    bus,
                    fields: i.fields.iter().map(|f| interner.intern(f)).collect(),
                    count: interner.intern(&i.count),
                    count_weight: i.count_weight,
                }
            })
            .collect();
        let nodes = interner.nodes;
        let mut node_degree = Vec::with_capacity(nodes.len());
        let mut next_main = Vec::new();
        let mut next_prep = Vec::new();
        for node in &nodes {
            let d = match *node {
                Node::Const(_) => 0,
                Node::Input(i) => {
                    match i {
                        Input::Next(c) => next_main.push(c),
                        Input::PrepNext(c) => next_prep.push(c),
                        _ => {}
                    }
                    i.degree()
                }
                Node::Neg(x) => node_degree[x],
                Node::Add(x, y) | Node::Sub(x, y) => node_degree[x].max(node_degree[y]),
                Node::Mul(x, y) => node_degree[x] + node_degree[y],
            };
            node_degree.push(d);
        }
        next_main.sort_unstable();
        next_main.dedup();
        next_prep.sort_unstable();
        next_prep.dedup();
        let degree = constraints
            .iter()
            .map(|&c| node_degree[c])
            .max()
            .unwrap_or(0);
        Self {
            constraints,
            interactions,
            nodes,
            next_main,
            next_prep,
            degree,
            node_degree,
            buses,
            main_width,
            num_publics,
            height,
            prep,
            periodic,
        }
    }

    /// The constraints, in the AIR's order.
    pub fn constraints(&self) -> &[NodeId] {
        &self.constraints
    }

    /// The bus interactions, in the AIR's order.
    pub fn interactions(&self) -> &[Interaction] {
        &self.interactions
    }

    /// The nodes; children precede parents.
    pub fn nodes(&self) -> &[Node<F>] {
        &self.nodes
    }

    /// The main columns a constraint or an interaction reads on the next
    /// row, sorted.
    pub fn next_main(&self) -> &[usize] {
        &self.next_main
    }

    /// The preprocessed columns a constraint or an interaction reads on the
    /// next row, sorted (none in the statement AIRs; opened at `ζ·g` like
    /// [`Self::next_main`], spec §12.6).
    pub fn next_prep(&self) -> &[usize] {
        &self.next_prep
    }

    /// The largest constraint degree (as a multiple of the trace length).
    pub fn degree(&self) -> usize {
        self.degree
    }

    /// The degree of node `id`.
    pub fn node_degree(&self, id: NodeId) -> usize {
        self.node_degree[id]
    }

    /// The bus names, by index (order of first use).
    pub fn buses(&self) -> &[String] {
        &self.buses
    }

    /// The main width.
    pub fn main_width(&self) -> usize {
        self.main_width
    }

    /// The number of public values.
    pub fn num_publics(&self) -> usize {
        self.num_publics
    }

    /// The trace height `N`.
    pub fn height(&self) -> usize {
        self.height
    }

    /// The preprocessed trace (`N` rows; width 0 without one).
    pub fn prep(&self) -> &Mat<F> {
        &self.prep
    }

    /// The periodic columns, each of a length dividing `N` (row `r` reads
    /// entry `r mod len`).
    pub fn periodic(&self) -> &[Vec<F>] {
        &self.periodic
    }

    /// Every node's value at `row`, into `values` (cleared first).
    pub fn eval_nodes<V: Algebra<F> + Copy>(&self, row: &RowView<'_, V, F>, values: &mut Vec<V>) {
        values.clear();
        values.reserve(self.nodes.len());
        for node in &self.nodes {
            let v = match *node {
                Node::Const(c) => V::from(c),
                Node::Input(i) => match i {
                    Input::Main(c) => row.main[c],
                    Input::Next(c) => row.next[c],
                    Input::Prep(c) => row.prep[c],
                    Input::PrepNext(c) => row.prep_next[c],
                    Input::Periodic(c) => row.periodic[c],
                    Input::Public(i) => V::from(row.publics[i]),
                    Input::First => row.first,
                    Input::Last => row.last,
                    Input::Transition => row.transition,
                },
                Node::Add(x, y) => values[x] + values[y],
                Node::Sub(x, y) => values[x] - values[y],
                Node::Neg(x) => -values[x],
                Node::Mul(x, y) => values[x] * values[y],
            };
            values.push(v);
        }
    }

    /// The constraints' values at `row` (base field).
    pub fn eval_row(&self, row: RowView<'_, F, F>) -> Vec<F> {
        let mut values = Vec::new();
        self.eval_nodes(&row, &mut values);
        self.constraints.iter().map(|&c| values[c]).collect()
    }

    /// The constraints' values at `P::WIDTH` points at once (packed base
    /// field; the quotient's evaluation).
    pub fn eval_packed<P: PackedField<Scalar = F>>(&self, row: RowView<'_, P, F>) -> Vec<P> {
        let mut values = Vec::new();
        self.eval_nodes(&row, &mut values);
        self.constraints.iter().map(|&c| values[c]).collect()
    }
}

impl<F: TwoAdicField> Program<F> {
    /// Every node's value at row `r` of the trace `main` with `publics`
    /// (the trace domain `H`: the selectors are `L_0(ω^r)`, `L_{N−1}(ω^r)`,
    /// `ω^r − ω^{N−1}`; the next row of the last is row 0).
    ///
    /// # Panics
    ///
    /// If `main` does not have the program's width and height.
    pub fn trace_row_values(&self, main: &Mat<F>, publics: &[F], r: usize) -> Vec<F> {
        assert_eq!(main.width(), self.main_width, "main width");
        assert_eq!(main.height(), self.height, "main height");
        let n = self.height;
        let next = (r + 1) % n;
        fn row_of<F>(m: &Mat<F>, i: usize) -> &[F] {
            &m.values[i * m.width..(i + 1) * m.width]
        }
        let periodic: Vec<F> = self.periodic.iter().map(|c| c[r % c.len()]).collect();
        let omega = F::two_adic_generator(n.trailing_zeros() as usize);
        let last = omega.exp_u64((n - 1) as u64);
        let view = RowView {
            main: row_of(main, r),
            next: row_of(main, next),
            prep: row_of(&self.prep, if self.prep.width == 0 { 0 } else { r }),
            prep_next: row_of(&self.prep, if self.prep.width == 0 { 0 } else { next }),
            periodic: &periodic,
            publics,
            first: F::from_bool(r == 0),
            last: F::from_bool(r + 1 == n),
            transition: omega.exp_u64(r as u64) - last,
        };
        let mut values = Vec::new();
        self.eval_nodes(&view, &mut values);
        values
    }

    /// The first row of `main` on which a constraint is not zero, if any.
    pub fn first_failing_row(&self, main: &Mat<F>, publics: &[F]) -> Option<usize> {
        (0..self.height).find(|&r| {
            let values = self.trace_row_values(main, publics, r);
            self.constraints.iter().any(|&c| !values[c].is_zero())
        })
    }
}

#[cfg(test)]
mod tests {
    use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
    use p3_field::PrimeCharacteristicRing;
    use p3_goldilocks::Goldilocks;

    use super::*;

    type F = Goldilocks;

    /// A toy AIR that reads main column 1 and preprocessed column 2 on the
    /// next row, column 0 of both on the current row.
    struct NextReads;

    impl BaseAir<F> for NextReads {
        fn width(&self) -> usize {
            2
        }

        fn preprocessed_trace(&self) -> Option<Mat<F>> {
            Some(Mat::new(vec![F::ZERO; 3 * 4], 3))
        }

        fn preprocessed_width(&self) -> usize {
            3
        }
    }

    impl Air<SymBuilder<F>> for NextReads {
        fn eval(&self, b: &mut SymBuilder<F>) {
            let main = b.main();
            let prep = b.preprocessed().clone();
            let (m, p) = (main.current_slice(), prep.current_slice());
            let (mn, pn) = (main.next_slice(), prep.next_slice());
            b.assert_zero(mn[1] - pn[2]);
            b.assert_zero(m[0] * p[0]);
        }
    }

    /// The next-row reads are collected for both traces: the openings at
    /// `ζ·g` (spec §12.6, step 10) are exactly these and the accumulator.
    #[test]
    fn next_row_reads_of_main_and_preprocessed() {
        let program = Program::compile_air(&NextReads, 4);
        assert_eq!(program.next_main(), &[1]);
        assert_eq!(program.next_prep(), &[2]);
    }
}
