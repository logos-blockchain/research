//! The statement AIR: one AIR per circuit, its preprocessed trace from the
//! layout alone, its constraints and its bus interactions (layout module
//! documentation for the columns and the buses).
//!
//! # Constraints, per row
//!
//! - Gate: `q_m·w0·w1 + Σ_k q_k·w_k + q_c = 0` (degree 3).
//!
//! # Interactions, per row (Plonky3 global interactions inside the one AIR)
//!
//! In this order (Plonky3 packs same-bus interactions greedily, in order,
//! into fraction columns of degree at most the AIR's 3):
//!
//! 1. bus `"wire"`: each row-0 tuple `(id, pv_i)` or `(id, c)` with count
//!    `first · n`. Its fields are constants and public values, of symbolic
//!    degree 0, so the tuple adds nothing to a column's denominator degree.
//! 2. bus `"wire"`: `(id_k, w_k)` with count `cnt_k`, `k = 0..4`.
//! 3. bus `"byte"`: `(w0)` with count `q_rng`; `(table)` with count `−mult`.
//!
//! Every count is a preprocessed column or `first` times a constant, never a
//! row selector (Plonky3 reads `is_first_row` differently in the prover's
//! permutation trace and in the STARK). The declared per-row bound of each
//! count is its maximum over the rows (from the layout), `1` for `q_rng`, and
//! `0` for the table side (Plonky3's `Count::provided`).
//!
//! No constraint reads the next row: both opening lists for the next row are
//! empty.

use std::marker::PhantomData;
use std::sync::Arc;

use p3_air::symbolic::AirLayout;
use p3_air::{Air, BaseAir, WindowAccess};
use p3_batch_stark::symbolic::{get_log_num_quotient_chunks, get_max_constraint_degree};
use p3_field::PrimeCharacteristicRing;
use p3_lookup::{Count, InteractionBuilder, LogUpGadget, Lookups};
use p3_matrix::dense::RowMajorMatrix;
use pq_air::AirSuite;

use crate::layout::{BYTE_BUS, MAIN, PREP, Row0Tuple, Row0Value, WIRE_BUS};

/// The AIR of one circuit of suite `S`. Built by
/// [`CircuitBuilder::build`](crate::CircuitBuilder::build); everything in it
/// — height, preprocessed trace, row-0 tuples, count bounds — comes from the
/// circuit alone, never from a witness.
pub struct StatementAir<S: AirSuite> {
    height: usize,
    n_public: usize,
    row0: Vec<Row0Tuple<S::F>>,
    weights: [u32; 4],
    prep: Arc<RowMajorMatrix<S::F>>,
    _suite: PhantomData<S>,
}

impl<S: AirSuite> Clone for StatementAir<S> {
    fn clone(&self) -> Self {
        Self {
            height: self.height,
            n_public: self.n_public,
            row0: self.row0.clone(),
            weights: self.weights,
            prep: Arc::clone(&self.prep),
            _suite: PhantomData,
        }
    }
}

impl<S: AirSuite> StatementAir<S> {
    pub(crate) fn new(
        height: usize,
        n_public: usize,
        row0: Vec<Row0Tuple<S::F>>,
        weights: [u32; 4],
        prep: Arc<RowMajorMatrix<S::F>>,
    ) -> Self {
        Self {
            height,
            n_public,
            row0,
            weights,
            prep,
            _suite: PhantomData,
        }
    }

    /// The trace height.
    pub fn height(&self) -> usize {
        self.height
    }

    /// The sum of the declared per-row count bounds: Plonky3's LogUp weight
    /// (`Σ weight · height < p` must hold).
    pub(crate) fn total_count_weight(&self) -> u64 {
        let row0: u64 = self.row0.iter().map(|t| u64::from(t.n)).sum();
        let cells: u64 = self.weights.iter().map(|&w| u64::from(w)).sum();
        // The byte query: `q_rng ≤ 1`; the table side declares 0.
        row0 + cells + 1
    }

    /// The lookups as Plonky3 packs them for a non-ZK configuration: the
    /// same-bus interactions folded into fraction columns within the
    /// quotient's degree budget (`p3_batch_stark::common`).
    pub(crate) fn packed_lookups(&self) -> Lookups<S::F> {
        let gadget = LogUpGadget::new();
        let unpacked = Lookups::<S::F>::from_air::<S::F, Self>(self)
            .unwrap_or_else(|e| panic!("{}: lookups: {e}", S::NAME));
        let log_chunks = get_log_num_quotient_chunks::<S::F, S::F, Self, _>(
            self,
            AirLayout::from_air(self),
            self.height,
            &unpacked,
            0,
            &gadget,
        );
        let budget = (1usize << log_chunks) + 1;
        unpacked.pack_same_bus_with_degree(budget, |lookup| {
            gadget.constraint_degree_with_transition(lookup, 0)
        })
    }

    /// The largest constraint degree, the packed LogUp columns included
    /// (non-ZK configuration).
    pub(crate) fn max_constraint_degree(&self) -> usize {
        let packed = self.packed_lookups();
        get_max_constraint_degree::<S::F, S::F, Self, _>(
            self,
            AirLayout::from_air(self),
            self.height,
            &packed,
            &LogUpGadget::new(),
        )
    }
}

impl<S: AirSuite> BaseAir<S::F> for StatementAir<S> {
    fn width(&self) -> usize {
        MAIN.width
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<S::F>> {
        Some((*self.prep).clone())
    }

    fn preprocessed_width(&self) -> usize {
        PREP.width
    }

    fn main_next_row_columns(&self) -> Vec<usize> {
        Vec::new()
    }

    fn preprocessed_next_row_columns(&self) -> Vec<usize> {
        Vec::new()
    }

    fn num_public_values(&self) -> usize {
        self.n_public
    }
}

impl<S: AirSuite, AB: InteractionBuilder<F = S::F>> Air<AB> for StatementAir<S> {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.current_slice();
        let prep = builder.preprocessed().clone();
        let p = prep.current_slice();
        let w = |k: usize| -> AB::Expr { local[MAIN.w.start + k].into() };
        let q = |k: usize| -> AB::Expr { p[PREP.q.start + k].into() };

        // Gate.
        let product: AB::Expr = p[PREP.q_m].into() * w(0) * w(1);
        let linear = (0..4).fold(AB::Expr::ZERO, |acc, k| acc + q(k) * w(k));
        builder.assert_zero(product + linear + p[PREP.q_c].into());

        // Wire bus: the row-0 tuples first (degree-0 fields).
        let first: AB::Expr = p[PREP.first].into();
        for t in &self.row0 {
            let value: AB::Expr = match t.value {
                Row0Value::Public(i) => builder.public_values()[i].into(),
                Row0Value::Constant(c) => c.into(),
            };
            let id = AB::Expr::from(S::F::from_u32(t.id));
            let count = first.clone() * AB::Expr::from(S::F::from_u32(t.n));
            builder.push_interaction(WIRE_BUS, [id, value], Count::bounded(count, t.n));
        }
        // Wire bus: the gate cells.
        for k in 0..4 {
            let id: AB::Expr = p[PREP.id.start + k].into();
            let count: AB::Expr = p[PREP.cnt.start + k].into();
            builder.push_interaction(WIRE_BUS, [id, w(k)], Count::bounded(count, self.weights[k]));
        }
        // Byte bus.
        builder.push_interaction(BYTE_BUS, [w(0)], Count::bounded(p[PREP.q_rng].into(), 1));
        let mult: AB::Expr = local[MAIN.mult].into();
        builder.push_interaction(BYTE_BUS, [p[PREP.table].into()], Count::provided(-mult));
    }
}
