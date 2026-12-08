//! The statement AIR: one AIR per circuit, its preprocessed trace and
//! periodic columns from the layout alone, its constraints and its bus
//! interactions (layout module documentation for the columns and the
//! buses).
//!
//! # Constraints, per row
//!
//! - Gate: `q_m·w0·w1 + Σ_k q_k·w_k + q_c = 0` (degree 3).
//! - Hash part (circuits with hash calls), with `a`, `h`, `bit` the absorbed,
//!   digest and bit cells, primes the next row's:
//!   - the `HashAir` constraints on its columns (`HashAir::eval_rows`, with
//!     the round constants and selectors periodic; degree 3);
//!   - `jive_row · bit · (1 − bit) = 0` (degree 3): a Merkle bit is boolean;
//!   - `Hold · (bit' − bit) = 0` (degree 2): the bit is held across its
//!     permutation, like the absorbed cells (`HashAir`'s `Hold`). Link
//!     reads the bit on a level's row 0 and its input port on another row
//!     (the bit's slot, layout module): the hold makes them one value;
//!   - for `e < D`, `link · (1 − bit') · (a'_e − h_e) = 0` and
//!     `link · bit' · (a'_{D+e} − h_e) = 0` (degree 3): on the digest row of
//!     a call followed by a Merkle level, the level's accumulator half
//!     (`l` for bit 0, `r` for bit 1) is this digest. The other half is the
//!     sibling, a free witness. With `bit ∉ {0, 1}` both halves could be the
//!     digest: the boolean constraint excludes it.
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
//! 3. bus `"wire"` (hash part): each input port `(pin_id_p, Σ_l
//!    pin_sel_{p,l} · a_l + pin_sel_{p,W} · bit)` with count `pin_cnt_p` (one
//!    port, two on kb-rpo: layout module), then the output port
//!    `(pout_id, Σ_e pout_sel_e · h_e)` with count `pout_cnt`. The selectors
//!    are periodic, the ids and counts preprocessed. Their values have
//!    degree 2: each sits alone in its fraction column (`1 + 2`).
//! 4. bus `"byte"`: `(w0)` with count `q_rng`; `(table)` with count `−mult`.
//!
//! Every count is a preprocessed column or `first` times a constant, never a
//! row selector (Plonky3 reads `is_first_row` differently in the prover's
//! permutation trace and in the STARK). The declared per-row bound of each
//! count is its maximum over the rows (from the layout), `1` for `q_rng`, and
//! `0` for the table side (Plonky3's `Count::provided`).
//!
//! Next-row reads: the hash part's constraints read the next row of the
//! `HashAir` state, absorbed and digest columns (`HashAir::next_row_columns`)
//! and of `bit`; `main_next_row_columns` lists exactly these (none without a
//! hash part). No constraint reads the next preprocessed row (nor could a
//! periodic one be read there). Every next-row selector (`Absorb`, `Hold`,
//! `DigestWindow`, `link`, and the periodic round, concluding and idle
//! selectors) is `0` on the trace's last row: the height is a multiple of
//! the rows per permutation, so the last row is a permutation's output row,
//! of the last call or of a padding permutation, and no Merkle level
//! follows the last call.

use std::borrow::Cow;
use std::marker::PhantomData;
use std::sync::Arc;

use p3_air::symbolic::AirLayout;
use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_batch_stark::symbolic::{get_log_num_quotient_chunks, get_max_constraint_degree};
use p3_field::PrimeCharacteristicRing;
use p3_lookup::{
    Count, InteractionBuilder, InteractionSymbolicBuilder, LogUpGadget, LookupProtocol, Lookups,
};
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::AirConstraints;
use pq_air::{AirSuite, HashAir, ModeSelector};

use crate::layout::{BYTE_BUS, HashCols, MAIN, PREP, Row0Tuple, Row0Value, WIRE_BUS};

/// The hash part of a statement AIR: its columns and the declared per-row
/// bounds of its port counts.
#[derive(Debug)]
pub(crate) struct HashPart<F> {
    pub(crate) cols: HashCols,
    /// The periodic columns (`HashCols::periodic_columns`).
    pub(crate) periodic: Arc<Vec<Vec<F>>>,
    /// The count bound of each input port.
    pub(crate) pin_weight: Vec<u32>,
    pub(crate) pout_weight: u32,
}

impl<F> Clone for HashPart<F> {
    fn clone(&self) -> Self {
        Self {
            cols: self.cols.clone(),
            periodic: Arc::clone(&self.periodic),
            pin_weight: self.pin_weight.clone(),
            pout_weight: self.pout_weight,
        }
    }
}

/// The AIR of one circuit of suite `S`. Built by
/// [`CircuitBuilder::build`](crate::CircuitBuilder::build); everything in it
/// — height, preprocessed trace, row-0 tuples, count bounds — comes from the
/// circuit alone, never from a witness.
pub struct StatementAir<S: AirSuite> {
    height: usize,
    n_public: usize,
    row0: Vec<Row0Tuple<S::F>>,
    weights: [u32; 4],
    hash: Option<HashPart<S::F>>,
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
            hash: self.hash.clone(),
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
        hash: Option<HashPart<S::F>>,
        prep: Arc<RowMajorMatrix<S::F>>,
    ) -> Self {
        Self {
            height,
            n_public,
            row0,
            weights,
            hash,
            prep,
            _suite: PhantomData,
        }
    }

    /// The trace height.
    pub fn height(&self) -> usize {
        self.height
    }

    /// The hash part's columns, if the circuit has hash calls.
    pub(crate) fn hash_cols(&self) -> Option<&HashCols> {
        self.hash.as_ref().map(|h| &h.cols)
    }

    /// The sum of the declared per-row count bounds: Plonky3's LogUp weight
    /// (`Σ weight · height < p` must hold).
    pub(crate) fn total_count_weight(&self) -> u64 {
        let row0: u64 = self.row0.iter().map(|t| u64::from(t.n)).sum();
        let cells: u64 = self.weights.iter().map(|&w| u64::from(w)).sum();
        let ports = self.hash.as_ref().map_or(0, |h| {
            h.pin_weight.iter().map(|&w| u64::from(w)).sum::<u64>() + u64::from(h.pout_weight)
        });
        // The byte query: `q_rng ≤ 1`; the table side declares 0.
        row0 + cells + ports + 1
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

    /// Plonky3's check that every next-row column a constraint reads (the
    /// packed LogUp columns included) is declared in
    /// `main_next_row_columns` / `preprocessed_next_row_columns`, as its
    /// prover and verifier run it: an undeclared read is `Err` naming the
    /// column.
    pub(crate) fn check_next_row_reads(&self) -> Result<(), String> {
        let packed = self.packed_lookups();
        let gadget = LogUpGadget::new();
        let layout = AirLayout::from_air(self);
        let num_lookups = packed.len();
        let layout = AirLayout {
            permutation_width: if num_lookups == 0 { 0 } else { num_lookups + 1 },
            num_permutation_challenges: num_lookups * gadget.num_challenges(),
            num_permutation_values: usize::from(num_lookups > 0),
            ..layout
        };
        let mut builder = InteractionSymbolicBuilder::<S::F, S::F>::new(layout);
        gadget.eval_air_and_lookups(self, &mut builder, &packed);
        AirConstraints::new(self, builder.finish())
            .check_next_row_reads()
            .map_err(|e| format!("{e:?}"))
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
        self.hash.as_ref().map_or(MAIN.width, |h| h.cols.main_width)
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<S::F>> {
        Some((*self.prep).clone())
    }

    fn preprocessed_width(&self) -> usize {
        self.hash.as_ref().map_or(PREP.width, |h| h.cols.prep_width)
    }

    /// The hash part's next-row reads: the `HashAir` state, absorbed and
    /// digest columns and `bit` (module documentation).
    fn main_next_row_columns(&self) -> Vec<usize> {
        match &self.hash {
            None => Vec::new(),
            Some(h) => HashAir::<S>::next_row_columns()
                .into_iter()
                .map(|c| h.cols.main.start + c)
                .chain([h.cols.bit])
                .collect(),
        }
    }

    fn preprocessed_next_row_columns(&self) -> Vec<usize> {
        Vec::new()
    }

    fn num_public_values(&self) -> usize {
        self.n_public
    }

    /// The hash part's (layout module): none without hash calls.
    fn num_periodic_columns(&self) -> usize {
        self.hash.as_ref().map_or(0, |h| h.cols.periodic_width)
    }

    fn periodic_columns(&self) -> Cow<'_, [Vec<S::F>]> {
        match &self.hash {
            None => Cow::Borrowed(&[]),
            Some(h) => Cow::Borrowed(&h.periodic[..]),
        }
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
        if let Some(hash) = &self.hash {
            self.eval_hash(builder, hash);
        }
        // Byte bus.
        builder.push_interaction(BYTE_BUS, [w(0)], Count::bounded(p[PREP.q_rng].into(), 1));
        let mult: AB::Expr = local[MAIN.mult].into();
        builder.push_interaction(BYTE_BUS, [p[PREP.table].into()], Count::provided(-mult));
    }
}

impl<S: AirSuite> StatementAir<S> {
    /// The hash part's constraints and ports (module documentation).
    fn eval_hash<AB: InteractionBuilder<F = S::F>>(&self, builder: &mut AB, hash: &HashPart<S::F>) {
        let d = S::DIGEST_LEN;
        let cols = &hash.cols;
        let main = builder.main();
        let (local, next) = (main.current_slice(), main.next_slice());
        let prep = builder.preprocessed().clone();
        let p = prep.current_slice();
        let (hl, hn) = (&local[cols.main.clone()], &next[cols.main.clone()]);
        let hp = &p[cols.prep.clone()];
        let periodic = builder.periodic_values().to_vec();
        HashAir::<S>::eval_rows(builder, hl, hn, hp, &periodic[cols.periodic.clone()]);
        let per = |c: usize| -> AB::Expr { periodic[c].into() };

        let a_cols = HashAir::<S>::absorbed_columns();
        let (a, a_next) = (&hl[a_cols.clone()], &hn[a_cols]);
        let h = &hl[HashAir::<S>::digest_columns()];
        let (bit, bit_next): (AB::Expr, AB::Expr) = (local[cols.bit].into(), next[cols.bit].into());
        let pre = |c: usize| -> AB::Expr { p[c].into() };
        let hold: AB::Expr = hp[HashAir::<S>::selector_column(ModeSelector::Hold)].into();

        // The bit: boolean on Jive rows, held across the permutation.
        builder.assert_zero(pre(cols.jive_row) * bit.clone() * (AB::Expr::ONE - bit.clone()));
        builder.when(hold).assert_eq(bit_next.clone(), bit.clone());

        // Link: the next level's accumulator half is this digest.
        let link = pre(cols.link);
        for e in 0..d {
            let left = link.clone() * (AB::Expr::ONE - bit_next.clone());
            builder.assert_zero(left * (a_next[e].into() - h[e].into()));
            let right = link.clone() * bit_next.clone();
            builder.assert_zero(right * (a_next[d + e].into() - h[e].into()));
        }

        // The input ports: lane l of a, or the bit (periodic selectors).
        for (pin, &weight) in cols.pins.iter().zip(&hash.pin_weight) {
            let value = a
                .iter()
                .chain([&local[cols.bit]])
                .zip(pin.sel.clone())
                .fold(AB::Expr::ZERO, |acc, (&cell, sel)| {
                    acc + per(sel) * cell.into()
                });
            builder.push_interaction(
                WIRE_BUS,
                [pre(pin.id), value],
                Count::bounded(pre(pin.cnt), weight),
            );
        }
        // The output port: digest element e (periodic selectors).
        let pout = h
            .iter()
            .zip(cols.pout_sel.clone())
            .fold(AB::Expr::ZERO, |acc, (&cell, sel)| {
                acc + per(sel) * cell.into()
            });
        builder.push_interaction(
            WIRE_BUS,
            [pre(cols.pout_id), pout],
            Count::bounded(pre(cols.pout_cnt), hash.pout_weight),
        );
    }
}
