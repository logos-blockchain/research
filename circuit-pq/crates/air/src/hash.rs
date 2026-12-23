//! The sponge and Jive AIR: a fixed schedule of hash calls of one suite —
//! tagged sponges (spec §1.2) and Jive_2 compressions (§1.4) — over the
//! round-per-row permutation rows of [`PermutationAir`], with the constant
//! lanes, the state continuity and the reads of spec §2.6 O4.
//!
//! # Schedule
//!
//! An instance is a fixed list of call shapes ([`HashCallShape`]):
//! `Sponge { dst, len }` (a hash of `len` elements with the tag of `dst`) or
//! `Jive`. The shapes are the AIR's, not the prover's: the length, the tag,
//! where the data lanes are and which lanes are zero all go into the
//! preprocessed columns, which the verifier derives from the schedule. The
//! data — the absorbed blocks, the Jive inputs `l ‖ r` — is the prover's,
//! in main columns: it is the hash input, free by design.
//!
//! A sponge call of `n` elements takes `max(1, ⌈n/R⌉)` permutations
//! (`R = W − D`), a Jive call one ([`HashCallShape::permutations`]). The
//! calls' permutations follow each other in schedule order, each in the
//! `rows_per_permutation()` rows of [`PermutationAir`] (row 0: the input, or
//! its image `E(x)` for Poseidon2; the last row: the output), then padding
//! permutations up to a power of two.
//!
//! # Columns
//!
//! Main (`PermutationAir` width `+ W + D`):
//!
//! | columns | name     | content |
//! |---------|----------|---------|
//! | `PermutationAir` | | the permutation rows (state, S-box cells) |
//! | `W`     | absorbed `a` | every row of a sponge permutation: `0^D ‖ block`, the zero-filled block it absorbs; every row of a Jive permutation: `l ‖ r ‖ 0^{W−2D}`; zero elsewhere |
//! | `D`     | digest `h` | the rows ending at the output row of a call's last permutation (the call's *window*, [`HashAir::window_len`] rows: `D`, 5 on kb-rpo): the call's digest; zero elsewhere |
//!
//! The absorbed cells are held on every row of their permutation and the
//! digest on its window so that a host AIR can expose a few input lanes and
//! digest elements per row ("Embedding" below).
//!
//! Periodic, one period per permutation, evaluated by the verifier and
//! never committed: the permutation's ([`PermutationAir::periodic_table`]:
//! round constants and round selectors), then `Hold` (every row of a
//! permutation but its output row) and the output-row selector.
//!
//! Preprocessed (`1 + B + D + 4`, `B` the schedule's distinct sponge block
//! lengths, [`HashAir::blocks`]): the schedule's data,
//!
//! | columns | name | set on |
//! |---------|------|--------|
//! | 1 | `Jive` | every row of a Jive permutation |
//! | `B` | block selectors `P_k` | every row of a sponge permutation whose block holds `blocks()[k]` elements |
//! | `D` | initial capacity `c` | row 0 of a sponge call's first permutation: `[n, tag(dst)]` |
//! | 1 | `First` | row 0 of a call's first permutation |
//! | 1 | `Absorb` | the output row of a sponge permutation followed by one of the same call |
//! | 1 | `SpongeDigest` | the output row of a sponge call's last permutation |
//! | 1 | `DigestWindow` | the rows of a call's window but its output row |
//!
//! The mask of lane `i`, `1` where `a_i` is a data lane (a sponge
//! permutation's rate lanes of the elements its block holds, none for
//! `n = 0`; a Jive permutation's lanes `0..2D`), is the linear form
//! `m_i = Jive·[i < 2D] + Σ_k P_k·[D ≤ i < D + blocks()[k]]`
//! ([`HashAir::mask_expr`]), and `JiveDigest = Jive · output row`.
//!
//! Padding: permutations of the zero state (the periodic round constraints
//! hold on every row, padding included), every absorbed, digest and
//! preprocessed cell zero.
//!
//! # Constraints
//!
//! With `s`, `a`, `h` the state, absorbed and digest cells of the current
//! row, `s'`, `a'` those of the next row, `o = O(s)` the permutation output
//! of an output row ([`PermutationAir::output_expr`]: `s`, or kb-rpo's
//! `M·s + c_fin`) and `Entry(x, s)` the entry of the input `x` into a
//! permutation whose row 0 holds `s` ([`PermutationAir::eval_entry`]:
//! Poseidon2 `s = E(x)`, gl-rpo `s = x`, kb-rpo `s³ = M·(M·x + c_fwd)³ +
//! c_inv`, round 0), in this order after the permutation's own
//! (`PermutationAir::eval_rows`):
//!
//! 1. `First · Entry(c ‖ 0^R + a, s)` (`W`): the input of a call is the
//!    initial state plus the absorbed cells — sponge `[n, tag] ‖ block₀`,
//!    Jive `l ‖ r ‖ 0` (`c = 0` there).
//! 2. `Absorb · Entry(o + a', s')` (`W`): the input of the next
//!    permutation is this output plus the next absorbed cells, every capacity
//!    lane carried (O4 h).
//! 3. `(1 − m) · a = 0` (`W`, unselected): an absorbed cell outside the
//!    mask is zero, on every row.
//! 4. `Hold · (a' − a) = 0` (`W`): a permutation keeps its absorbed cells
//!    from its input row to its output row (Jive's feed-forward reads
//!    `l ‖ r` there).
//! 5. `(1 − DigestWindow) · h − SpongeDigest · o[D..2D] − JiveDigest ·
//!    (a[0..D] + a[D..2D] + o[0..D] + o[D..2D]) = 0` (`D`, unselected): on
//!    the output row the digest is the sponge's `state[D..2D]` or Jive's
//!    feed-forward sum `(x + P(x))[i] + (x + P(x))[D + i]`; outside every
//!    window it is zero; on the other window rows this is `0 = 0`.
//! 6. `DigestWindow · (h' − h) = 0` (`D`): the digest is held across the
//!    window, so every window row holds the output row's digest.
//!
//! Constraints 3, 4 and 6 have degree 2 (selector or mask times a linear
//! form), 5 degree 3 (`Jive · output row` times a linear form), and 1 and 2
//! degree 2 but on kb-rpo (degree 4, round 0): the AIR's degree is the
//! permutation's, 3 (RPO 4).
//!
//! # The obligations O4 (spec §2.6)
//!
//! - (a) initial capacity: a call's first input is `c ‖ … + a` with `c`
//!   preprocessed and `a`'s capacity lanes zero (mask) — constraints 1, 3;
//! - (b) initial rate zero: constraint 1, the rate lanes of the first input
//!   are exactly the absorbed cells;
//! - (c) zero-filled tail of the last block: mask `0` on the tail lanes,
//!   constraint 3, with 1 (one block) or 2 (later blocks);
//! - (d) Jive zero lanes `2D..W`: mask `0` there, constraints 1 and 3;
//! - (g) the reads: constraints 5 and 6, with constraint 4 for the Jive
//!   input;
//! - (h) state continuity: constraint 2.
//!
//! (e) and (f) — the right input `[i, 0, …, 0]` of an output nonce and the
//! PoQ Leader padding — constrain the *values* of a Jive or sponge input and
//! belong to the statement AIRs, which bind these absorbed cells.
//!
//! # Boundaries
//!
//! Constraints 2, 4 and 6 read the next row; their selectors (`Absorb`,
//! `Hold`, `DigestWindow`) are zero on the output row of a call's last
//! permutation, and so on the trace's last row (the output row of a call's
//! last permutation or of a padding permutation), which wraps around to row
//! 0: consecutive calls and the wrap-around are not chained. The
//! permutation's periodic selectors are zero on every output row, the last
//! row included.
//!
//! # Embedding in a larger AIR
//!
//! A statement AIR may carry the hash calls in its own trace: it reserves
//! [`HashAir::main_width`] main, [`HashAir::prep_width`] preprocessed and
//! [`HashAir::periodic_width`] periodic columns at offsets of its choice,
//! fills them row for row with this AIR's trace ([`HashAir::generate_trace`]
//! or [`HashAir::trace_from_witness`], then [`HashAir::padding_rows`]
//! repeated), preprocessed rows ([`HashAir::preprocessed_rows`], then zero
//! rows) and periodic columns ([`HashAir::periodic_table`], of period
//! `rows_per_permutation()`: the host's height must be a multiple of it, and
//! its hash rows start at row 0 of a period), and calls
//! [`HashAir::eval_rows`] on the sub-slices of its current main, next main,
//! current preprocessed and periodic rows and the block lengths
//! ([`HashAir::blocks`]), on every row. The column accessors
//! ([`HashAir::absorbed_columns`], [`HashAir::digest_columns`],
//! [`HashAir::jive_column`], [`HashAir::block_columns`],
//! [`HashAir::iv_columns`], [`HashAir::selector_column`],
//! [`HashAir::hold_column`]) are relative to those sub-slices; a call's
//! absorbed cells start on row `first_permutation(call) · n`
//! ([`HashAir::first_permutation`], `n` =
//! [`PermutationAir::rows_per_permutation`]) and are held on its `n` rows;
//! its digest is on row [`HashAir::digest_row`] and held on the
//! [`HashAir::window_len`] rows ending there. A host reading one lane per row
//! and port may read any input lane on any row of its permutation and any
//! digest element on any row of the window (`pq-circuit`: lane `(D + s) mod
//! W` at slot `s`, with as many input ports per row as `W + 1` slots need,
//! one on gl-p2 and kb-p2, two on gl-rpo and four on kb-rpo, whose
//! permutations have 8 rows for `W + 1 = 13` and 25 slots;
//! [`HashAir::digest_ports`] output ports, two on kb-rpo over a 5-row
//! window). The host must keep this contract:
//!
//! - **Bind every lane it relies on.** Every absorbed data cell (the mask's
//!   lanes) and every Jive input lane is a free hash input by design, and a
//!   digest cell is only the hash of whatever was absorbed. A data or digest
//!   lane the statement relies on but does not constrain to its own cells is
//!   a prover-chosen value: exactly the O4 attack. The fixed values of O4 (e)
//!   and (f) are the host's to constrain.
//! - **Next-row selectors are `0` on the last row.** `Absorb`, `Hold`,
//!   `DigestWindow` and the permutation's periodic next-row selectors — the
//!   round-kind, round and idle selectors — read the next row, and the host
//!   trace's last row has row 0 as its next row: there they, and any
//!   next-row selector the host adds, must be `0`.
//!   [`HashAir::preprocessed_rows`] ends on the output row of a call's last
//!   permutation, where `Absorb` and `DigestWindow` are `0`; the periodic
//!   next-row selectors (`Hold` among them) are `0` on every output row, and
//!   a host height that is a multiple of `rows_per_permutation()` ends on
//!   one.
//! - **Every row holds a permutation.** The periodic round constraints hold
//!   on every row: the host rows after the hash rows are padding
//!   permutations ([`HashAir::padding_rows`]: the zero state's, every
//!   absorbed and digest cell zero) with zero preprocessed cells.
//! - **Openings.** The constraints read the next main row of the state,
//!   the absorbed cells and the digest ([`HashAir::next_row_columns`]): a
//!   host overriding `main_next_row_columns` lists them at its offset. They read
//!   the current preprocessed and periodic rows only, so
//!   `preprocessed_next_row_columns` may leave them out (a periodic column
//!   has no next-row value in Plonky3).
//! - **Unselected.** The constraints already have the AIR's degree (3,
//!   kb-rpo 4); a host selector multiplied onto them would exceed the
//!   budget.

use std::borrow::Cow;
use std::marker::PhantomData;
use std::ops::Range;

use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use pq_primitives::{Digest, Dst, Suite, dst_tag};

use crate::permutation::PermutationAir;
use crate::rounds::AirSuite;

/// The shape of a hash call: what the AIR fixes, not the data.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum HashCallShape {
    /// The tagged sponge of `len` elements with the tag of `dst` (§1.2).
    Sponge { dst: Dst, len: usize },
    /// The Jive_2 compression of two digests (§1.4).
    Jive,
}

impl HashCallShape {
    /// The permutations of the call: `max(1, ⌈len/R⌉)` for a sponge, one for
    /// Jive (spec §5.2 "Permutation counts").
    pub fn permutations<S: Suite>(self) -> usize {
        match self {
            Self::Sponge { len, .. } => len.div_ceil(S::WIDTH - S::DIGEST_LEN).max(1),
            Self::Jive => 1,
        }
    }
}

/// A hash call with its data.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum HashCall<F> {
    /// `hash(dst, input)` (§1.2).
    Sponge { dst: Dst, input: Vec<F> },
    /// `compress(left, right)` (§1.4), `DIGEST_LEN` elements each.
    Jive { left: Vec<F>, right: Vec<F> },
}

impl<F> HashCall<F> {
    /// The call's shape.
    pub fn shape(&self) -> HashCallShape {
        match self {
            Self::Sponge { dst, input } => HashCallShape::Sponge {
                dst: *dst,
                len: input.len(),
            },
            Self::Jive { .. } => HashCallShape::Jive,
        }
    }
}

/// What a prover chooses for one permutation of the trace: its input `x`
/// and its absorbed cells `a` (`WIDTH` each). Every other cell follows: the
/// permutation rows from `x`, the digest from the outputs and `a`
/// ([`HashAir::trace_from_witness`]). Test hook for building arbitrary
/// witnesses in negative tests; not a soundness boundary.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PermutationWitness<F> {
    /// The permutation input `x`.
    pub input: Vec<F>,
    /// The absorbed cells `a` of the permutation's row 0.
    pub absorbed: Vec<F>,
}

/// The preprocessed mode selectors, in column order (module
/// documentation). `Hold` (every row of a permutation but its output row)
/// and the output-row selector are periodic
/// ([`HashAir::hold_column`], [`HashAir::output_row_column`]); `JiveDigest`
/// is `Jive · output row`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ModeSelector {
    /// Row 0 of a call's first permutation.
    First,
    /// The output row of a sponge permutation followed by one of its call.
    Absorb,
    /// The output row of a sponge call's last permutation.
    SpongeDigest,
    /// The rows of a call's digest window (the [`HashAir::window_len`] rows
    /// ending at its digest row) but the digest row: the digest is held into
    /// the next row.
    DigestWindow,
}

impl ModeSelector {
    const ALL: [Self; 4] = [
        Self::First,
        Self::Absorb,
        Self::SpongeDigest,
        Self::DigestWindow,
    ];
}

/// The AIR of a fixed schedule of hash calls of suite `S` (module
/// documentation).
pub struct HashAir<S: AirSuite> {
    /// The calls' shapes, in trace order.
    pub schedule: Vec<HashCallShape>,
    /// The distinct lengths of the sponge blocks of the schedule, ascending
    /// (an empty sponge's block has no data lane): one mask selector each.
    blocks: Vec<usize>,
    /// [`Self::periodic_table`], computed once.
    periodic: Vec<Vec<S::F>>,
    _suite: PhantomData<fn() -> S>,
}

/// Where a permutation of the trace sits in the schedule.
#[derive(Clone, Copy)]
struct Slot {
    shape: HashCallShape,
    /// The index of the permutation within its call.
    index: usize,
    /// The call's permutations.
    count: usize,
}

impl<S: AirSuite> HashAir<S> {
    /// The AIR of `schedule`. Panics for an empty schedule or a sponge length
    /// not below `p`.
    pub fn new(schedule: Vec<HashCallShape>) -> Self {
        assert!(!schedule.is_empty(), "at least one call");
        for shape in &schedule {
            if let HashCallShape::Sponge { len, .. } = shape {
                assert!(
                    (*len as u64) < S::F::ORDER_U64,
                    "sponge length must be below p"
                );
            }
        }
        // Rejects a suite the permutation AIR does not lay out.
        let _ = PermutationAir::<S>::new(1);
        let rate = S::WIDTH - S::DIGEST_LEN;
        let mut blocks: Vec<usize> = schedule
            .iter()
            .flat_map(|&shape| {
                let count = shape.permutations::<S>();
                (0..count).filter_map(move |j| match shape {
                    HashCallShape::Sponge { len, .. } => {
                        let data = len.saturating_sub(j * rate).min(rate);
                        (data > 0).then_some(data)
                    }
                    HashCallShape::Jive => None,
                })
            })
            .collect();
        blocks.sort_unstable();
        blocks.dedup();
        Self {
            schedule,
            blocks,
            periodic: Self::periodic_table(),
            _suite: PhantomData,
        }
    }

    /// The permutations of the trace.
    pub fn num_perms(&self) -> usize {
        self.schedule.iter().map(|s| s.permutations::<S>()).sum()
    }

    /// The trace height: the rows of every permutation, padded to a power of
    /// two with permutations of the zero state.
    pub fn height(&self) -> usize {
        (self.num_perms() * PermutationAir::<S>::rows_per_permutation()).next_power_of_two()
    }

    /// The index in the trace of call `call`'s first permutation.
    pub fn first_permutation(&self, call: usize) -> usize {
        self.schedule[..call]
            .iter()
            .map(|s| s.permutations::<S>())
            .sum()
    }

    /// The row holding call `call`'s digest: the output row of its last
    /// permutation.
    pub fn digest_row(&self, call: usize) -> usize {
        let last = self.first_permutation(call) + self.schedule[call].permutations::<S>();
        last * PermutationAir::<S>::rows_per_permutation() - 1
    }

    /// The digest elements a host exposes per row of the digest window:
    /// `⌈D / rows_per_permutation()⌉` (one, but two on kb-rpo: 9 digest
    /// elements, 8 rows).
    pub fn digest_ports() -> usize {
        S::DIGEST_LEN.div_ceil(PermutationAir::<S>::rows_per_permutation())
    }

    /// The rows of a call's digest window: `⌈D / digest_ports()⌉`, ending at
    /// its digest row (`D`, but 5 on kb-rpo).
    pub fn window_len() -> usize {
        S::DIGEST_LEN.div_ceil(Self::digest_ports())
    }

    /// The slot of every permutation of the trace.
    fn slots(&self) -> Vec<Slot> {
        self.schedule
            .iter()
            .flat_map(|&shape| {
                let count = shape.permutations::<S>();
                (0..count).map(move |index| Slot {
                    shape,
                    index,
                    count,
                })
            })
            .collect()
    }

    /// Main columns: the permutation's, the absorbed cells, the digest.
    pub fn main_width() -> usize {
        PermutationAir::<S>::main_width() + S::WIDTH + S::DIGEST_LEN
    }

    /// The main columns of the absorbed cells `a`, lane by lane.
    pub fn absorbed_columns() -> Range<usize> {
        let start = PermutationAir::<S>::main_width();
        start..start + S::WIDTH
    }

    /// The main columns of the digest.
    pub fn digest_columns() -> Range<usize> {
        let start = Self::absorbed_columns().end;
        start..start + S::DIGEST_LEN
    }

    /// The main columns the constraints read on the next row, relative to
    /// this AIR's columns: the permutation's
    /// ([`PermutationAir::next_row_columns`]: the state), the absorbed cells
    /// and the digest. No preprocessed column is
    /// read on the next row. A host that overrides `main_next_row_columns`
    /// lists these at its offset.
    pub fn next_row_columns() -> Vec<usize> {
        PermutationAir::<S>::next_row_columns()
            .into_iter()
            .chain(Self::absorbed_columns())
            .chain(Self::digest_columns())
            .collect()
    }

    /// The distinct sponge block lengths of the schedule, ascending: one
    /// mask selector each ([`Self::block_columns`]).
    pub fn blocks(&self) -> &[usize] {
        &self.blocks
    }

    /// Preprocessed columns of an instance with `blocks` block lengths: the
    /// Jive selector, a selector per block length, the initial capacity, the
    /// mode selectors (schedule data; the permutation's round constants and
    /// selectors, `Hold` and the output-row selector are periodic).
    pub fn prep_width_of(blocks: usize) -> usize {
        1 + blocks + S::DIGEST_LEN + ModeSelector::ALL.len()
    }

    /// Preprocessed columns ([`Self::prep_width_of`] this instance's block
    /// lengths).
    pub fn prep_width(&self) -> usize {
        Self::prep_width_of(self.blocks.len())
    }

    /// Periodic columns: the permutation's
    /// ([`PermutationAir::periodic_width`]), then `Hold` and the output-row
    /// selector.
    pub fn periodic_width() -> usize {
        PermutationAir::<S>::periodic_width() + 2
    }

    /// The periodic columns, one period per permutation: the permutation's
    /// ([`PermutationAir::periodic_table`]), then `Hold` (every row but the
    /// output row) and the output-row selector.
    pub fn periodic_table() -> Vec<Vec<S::F>> {
        let rpp = PermutationAir::<S>::rows_per_permutation();
        let mut columns = PermutationAir::<S>::periodic_table();
        columns.push((0..rpp).map(|r| S::F::from_bool(r + 1 < rpp)).collect());
        columns.push((0..rpp).map(|r| S::F::from_bool(r + 1 == rpp)).collect());
        columns
    }

    /// The periodic column of `Hold`: every row of a permutation but its
    /// output row (padding included, whose held cells are zero).
    pub fn hold_column() -> usize {
        PermutationAir::<S>::periodic_width()
    }

    /// The periodic column of the output-row selector.
    pub fn output_row_column() -> usize {
        Self::hold_column() + 1
    }

    /// The preprocessed column of the Jive selector: every row of a Jive
    /// permutation (its mask is the lanes `0..2D`).
    pub fn jive_column() -> usize {
        0
    }

    /// The preprocessed columns of the block selectors: selector `k` is set
    /// on every row of a sponge permutation whose block holds
    /// `blocks()[k]` elements (its mask is the lanes `D..D + blocks()[k]`).
    pub fn block_columns(&self) -> Range<usize> {
        1..1 + self.blocks.len()
    }

    /// The preprocessed columns of the initial capacity `[n, tag(dst)]`.
    pub fn iv_columns(&self) -> Range<usize> {
        Self::iv_columns_of(self.blocks.len())
    }

    fn iv_columns_of(blocks: usize) -> Range<usize> {
        let start = 1 + blocks;
        start..start + S::DIGEST_LEN
    }

    /// The preprocessed column of a mode selector.
    pub fn selector_column(&self, selector: ModeSelector) -> usize {
        Self::selector_column_of(self.blocks.len(), selector)
    }

    fn selector_column_of(blocks: usize, selector: ModeSelector) -> usize {
        let index = ModeSelector::ALL
            .iter()
            .position(|&s| s == selector)
            .expect("a selector");
        Self::iv_columns_of(blocks).end + index
    }

    /// The mask of lane `lane` on a row whose Jive selector is `jive` and
    /// block selectors `blocks` (one per [`Self::blocks`] length, `lengths`):
    /// `jive·[lane < 2D] + Σ_k P_k·[D ≤ lane < D + lengths[k]]`.
    pub fn mask_expr<E: PrimeCharacteristicRing + Clone>(
        lane: usize,
        jive: E,
        blocks: &[E],
        lengths: &[usize],
    ) -> E {
        let d = S::DIGEST_LEN;
        let mut m = if lane < 2 * d { jive } else { E::ZERO };
        for (p, &len) in blocks.iter().zip(lengths) {
            if (d..d + len).contains(&lane) {
                m += p.clone();
            }
        }
        m
    }

    /// The witness of `calls` (one per call of the schedule, of its shape):
    /// for a sponge call the zero-filled blocks `0^D ‖ block` as absorbed
    /// cells, each input the initial state `[n, tag] ‖ 0^R` (first) or the
    /// previous output plus the block; for a Jive call `l ‖ r ‖ 0` as both.
    /// Panics unless the calls match the schedule.
    pub fn witness(&self, calls: &[HashCall<S::F>]) -> Vec<PermutationWitness<S::F>> {
        assert_eq!(calls.len(), self.schedule.len(), "one call per shape");
        let (w, d) = (S::WIDTH, S::DIGEST_LEN);
        let mut witness = Vec::with_capacity(self.num_perms());
        for (c, (call, shape)) in calls.iter().zip(&self.schedule).enumerate() {
            assert_eq!(call.shape(), *shape, "the shape of call {c}");
            match call {
                HashCall::Sponge { dst, input } => {
                    let mut state = vec![S::F::ZERO; w];
                    state[0] = S::F::from_usize(input.len());
                    state[1..d].copy_from_slice(&dst_tag::<S>(*dst));
                    let blocks: Vec<&[S::F]> = if input.is_empty() {
                        vec![&[]]
                    } else {
                        input.chunks(w - d).collect()
                    };
                    for block in blocks {
                        let mut absorbed = vec![S::F::ZERO; w];
                        absorbed[d..d + block.len()].copy_from_slice(block);
                        for (s, &a) in state.iter_mut().zip(&absorbed) {
                            *s += a;
                        }
                        witness.push(PermutationWitness {
                            input: state.clone(),
                            absorbed,
                        });
                        S::permute(&mut state);
                    }
                }
                HashCall::Jive { left, right } => {
                    assert!(
                        left.len() == d && right.len() == d,
                        "Jive inputs of DIGEST_LEN elements"
                    );
                    let mut x = vec![S::F::ZERO; w];
                    x[..d].copy_from_slice(left);
                    x[d..2 * d].copy_from_slice(right);
                    witness.push(PermutationWitness {
                        input: x.clone(),
                        absorbed: x,
                    });
                }
            }
        }
        witness
    }

    /// The trace of a witness (one entry per permutation, whatever its
    /// values): each permutation's rows from its input, its absorbed cells
    /// on every row, each call's digest on the rows of its window from
    /// the outputs and the absorbed cells as constraint 5 reads them. The
    /// honest witness gives the honest trace; a tampered one a trace that
    /// breaks only what the tampering breaks (tests). Test hook for building
    /// arbitrary witnesses in negative tests; not a soundness boundary.
    pub fn trace_from_witness(&self, witness: &[PermutationWitness<S::F>]) -> RowMajorMatrix<S::F> {
        assert_eq!(witness.len(), self.num_perms(), "one entry per permutation");
        let (w, d) = (S::WIDTH, S::DIGEST_LEN);
        let (pw, width) = (PermutationAir::<S>::main_width(), Self::main_width());
        let rpp = PermutationAir::<S>::rows_per_permutation();
        let (a_col, h_col) = (Self::absorbed_columns().start, Self::digest_columns().start);
        let mut values = Self::padding_rows().repeat(self.height() / rpp);
        let mut perm_rows = vec![S::F::ZERO; rpp * pw];
        for (k, (slot, wit)) in self.slots().iter().zip(witness).enumerate() {
            assert!(
                wit.input.len() == w && wit.absorbed.len() == w,
                "witness lanes of WIDTH"
            );
            let states = PermutationAir::<S>::row_states(&wit.input);
            PermutationAir::<S>::fill_rows_from_states(&mut perm_rows, &states);
            let rows = &mut values[k * rpp * width..(k + 1) * rpp * width];
            // The absorbed cells, held on every row.
            for (r, row) in rows.chunks_exact_mut(width).enumerate() {
                row[..pw].copy_from_slice(&perm_rows[r * pw..(r + 1) * pw]);
                row[a_col..a_col + w].copy_from_slice(&wit.absorbed);
            }
            if slot.index + 1 < slot.count {
                continue;
            }
            // The call's digest, held on the window: the last rows.
            let out = &PermutationAir::<S>::output(&states[rpp - 1]);
            let digest: Vec<S::F> = match slot.shape {
                HashCallShape::Sponge { .. } => out[d..2 * d].to_vec(),
                HashCallShape::Jive => {
                    let a = &wit.absorbed;
                    (0..d)
                        .map(|i| a[i] + a[d + i] + out[i] + out[d + i])
                        .collect()
                }
            };
            for row in rows.chunks_exact_mut(width).skip(rpp - Self::window_len()) {
                row[h_col..h_col + d].copy_from_slice(&digest);
            }
        }
        RowMajorMatrix::new(values, width)
    }

    /// The rows of a padding permutation (`rows_per_permutation()` rows of
    /// [`Self::main_width`] cells, row-major): the permutation of the zero
    /// state, every absorbed and digest cell zero. The trace's rows after its
    /// calls' permutations, and a host's rows after its hash rows, repeat it.
    pub fn padding_rows() -> Vec<S::F> {
        let (pw, width) = (PermutationAir::<S>::main_width(), Self::main_width());
        let rpp = PermutationAir::<S>::rows_per_permutation();
        let mut perm_rows = vec![S::F::ZERO; rpp * pw];
        PermutationAir::<S>::fill_rows(&mut perm_rows, &vec![S::F::ZERO; S::WIDTH]);
        let mut rows = vec![S::F::ZERO; rpp * width];
        for (row, perm) in rows.chunks_exact_mut(width).zip(perm_rows.chunks_exact(pw)) {
            row[..pw].copy_from_slice(perm);
        }
        rows
    }

    /// The trace of `calls` (one per call of the schedule, of its shape).
    pub fn generate_trace(&self, calls: &[HashCall<S::F>]) -> RowMajorMatrix<S::F> {
        self.trace_from_witness(&self.witness(calls))
    }

    /// The digest of call `call`: the digest cells of its digest row.
    pub fn digest(&self, trace: &RowMajorMatrix<S::F>, call: usize) -> Digest<S::F> {
        let row = trace
            .row_slice(self.digest_row(call))
            .expect("digest row in the trace");
        Digest(row[Self::digest_columns()].to_vec())
    }

    /// The preprocessed rows of the permutations, in trace order (module
    /// documentation), without the padding: `num_perms() ·
    /// rows_per_permutation()` rows of [`Self::prep_width`] cells, row-major.
    /// The padding rows up to [`Self::height`] are zero.
    pub fn preprocessed_rows(&self) -> Vec<S::F> {
        let (w, d) = (S::WIDTH, S::DIGEST_LEN);
        let rpp = PermutationAir::<S>::rows_per_permutation();
        let width = self.prep_width();
        let slots = self.slots();
        let mut values = vec![S::F::ZERO; slots.len() * rpp * width];
        for (slot, rows) in slots.iter().zip(values.chunks_exact_mut(rpp * width)) {
            for (r, row) in rows.chunks_exact_mut(width).enumerate() {
                let (first_row, output_row) = (r == 0, r == rpp - 1);
                // The mask's selectors, on every row: the absorbed cells are
                // held.
                match slot.shape {
                    HashCallShape::Sponge { len, .. } => {
                        let data = len.saturating_sub(slot.index * (w - d)).min(w - d);
                        if let Ok(k) = self.blocks.binary_search(&data) {
                            row[self.block_columns().start + k] = S::F::ONE;
                        }
                    }
                    HashCallShape::Jive => row[Self::jive_column()] = S::F::ONE,
                }
                if let HashCallShape::Sponge { dst, len } = slot.shape
                    && first_row
                    && slot.index == 0
                {
                    let iv = &mut row[self.iv_columns()];
                    iv[0] = S::F::from_usize(len);
                    iv[1..].copy_from_slice(&dst_tag::<S>(dst));
                }
                let sponge = matches!(slot.shape, HashCallShape::Sponge { .. });
                let last = slot.index + 1 == slot.count;
                let window = last && r + Self::window_len() >= rpp && !output_row;
                for (selector, set) in [
                    (ModeSelector::First, first_row && slot.index == 0),
                    (ModeSelector::Absorb, sponge && output_row && !last),
                    (ModeSelector::SpongeDigest, sponge && output_row && last),
                    (ModeSelector::DigestWindow, window),
                ] {
                    row[self.selector_column(selector)] = S::F::from_bool(set);
                }
            }
        }
        values
    }

    /// Every constraint of one row against the next: the permutation's
    /// ([`PermutationAir::eval_rows`]), then the mode constraints 1–6
    /// (module documentation), in this order. `local`, `next` (main),
    /// `prep` (current preprocessed row) and `periodic` (current periodic
    /// row) are this AIR's columns only, exactly [`Self::main_width`],
    /// [`Self::prep_width`] and [`Self::periodic_width`] long: a host AIR
    /// embedding this one passes its sub-slices ("Embedding" in the module
    /// documentation). Panics on another length.
    pub fn eval_rows<AB: AirBuilder<F = S::F>>(
        builder: &mut AB,
        local: &[AB::Var],
        next: &[AB::Var],
        prep: &[AB::Var],
        periodic: &[AB::PeriodicVar],
        blocks: &[usize],
    ) {
        // A shorter slice would silently drop constraints.
        assert_eq!(local.len(), Self::main_width(), "hash AIR columns");
        assert_eq!(next.len(), Self::main_width(), "hash AIR columns");
        assert_eq!(
            prep.len(),
            Self::prep_width_of(blocks.len()),
            "preprocessed columns"
        );
        assert_eq!(periodic.len(), Self::periodic_width(), "periodic columns");
        let pw = PermutationAir::<S>::main_width();
        let perm = PermutationAir::<S>::periodic_width();
        PermutationAir::<S>::eval_rows(builder, &local[..pw], &next[..pw], &periodic[..perm]);
        let hold: AB::Expr = periodic[Self::hold_column()].into();
        let out_row: AB::Expr = periodic[Self::output_row_column()].into();
        Self::eval_modes(builder, local, next, prep, blocks, hold, out_row);
    }

    /// The mode constraints of one row against the next (module
    /// documentation, constraints 1–6).
    fn eval_modes<AB: AirBuilder<F = S::F>>(
        builder: &mut AB,
        local: &[AB::Var],
        next: &[AB::Var],
        prep: &[AB::Var],
        blocks: &[usize],
        hold: AB::Expr,
        out_row: AB::Expr,
    ) {
        let (w, d) = (S::WIDTH, S::DIGEST_LEN);
        let (a_cols, h_cols) = (Self::absorbed_columns(), Self::digest_columns());
        let (state, next_state) = (&local[..w], &next[..w]);
        let (absorbed, next_absorbed) = (&local[a_cols.clone()], &next[a_cols]);
        let (digest, next_digest) = (&local[h_cols.clone()], &next[h_cols]);
        let n = blocks.len();
        let iv = &prep[Self::iv_columns_of(n)];
        let sel = |s: ModeSelector| -> AB::Expr { prep[Self::selector_column_of(n, s)].into() };
        let jive_sel: AB::Expr = prep[Self::jive_column()].into();
        let block_sel: Vec<AB::Expr> = prep[1..1 + n].iter().map(|&p| p.into()).collect();
        let exprs = |v: &[AB::Var]| -> Vec<AB::Expr> { v.iter().map(|&x| x.into()).collect() };
        // The permutation output of this row (on an output row).
        let out = PermutationAir::<S>::output_expr(&exprs(state));

        // 1. First: the input c ‖ 0 + a enters the permutation of this row.
        let mut x = exprs(absorbed);
        for (x, &c) in x.iter_mut().zip(iv) {
            *x += c.into();
        }
        PermutationAir::<S>::eval_entry(builder, sel(ModeSelector::First), x, &exprs(state));

        // 2. Absorb: the input o + a' enters the next row's permutation.
        let x: Vec<AB::Expr> = out
            .iter()
            .zip(next_absorbed)
            .map(|(o, &a)| o.clone() + a.into())
            .collect();
        PermutationAir::<S>::eval_entry(builder, sel(ModeSelector::Absorb), x, &exprs(next_state));

        // 3. Mask: (1 − m)·a = 0 on every row, m from the selectors.
        for (lane, &a) in absorbed.iter().enumerate() {
            let m = Self::mask_expr(lane, jive_sel.clone(), &block_sel, blocks);
            builder.when(AB::Expr::ONE - m).assert_zero(a);
        }

        // 4. Hold: a' = a on every lane.
        let mut when = builder.when(hold);
        for (&n, &a) in next_absorbed.iter().zip(absorbed) {
            when.assert_eq(n, a);
        }

        // 5. Digest: (1 − DigestWindow)·h = SpongeDigest·s[D..2D]
        //    + JiveDigest·((a + s)[i] + (a + s)[D + i]).
        let (sponge, jive, window) = (
            sel(ModeSelector::SpongeDigest),
            jive_sel * out_row,
            sel(ModeSelector::DigestWindow),
        );
        for (i, &h) in digest.iter().enumerate() {
            let feed_forward = absorbed[i] + absorbed[d + i] + out[i].clone() + out[d + i].clone();
            builder.assert_eq(
                (AB::Expr::ONE - window.clone()) * h,
                sponge.clone() * out[d + i].clone() + jive.clone() * feed_forward,
            );
        }

        // 6. Window: h' = h.
        let mut when = builder.when(window);
        for (&n, &h) in next_digest.iter().zip(digest) {
            when.assert_eq(n, h);
        }
    }
}

impl<S: AirSuite> BaseAir<S::F> for HashAir<S> {
    fn width(&self) -> usize {
        Self::main_width()
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<S::F>> {
        let width = self.prep_width();
        let mut values = self.preprocessed_rows();
        values.resize(self.height() * width, S::F::ZERO);
        Some(RowMajorMatrix::new(values, width))
    }

    fn preprocessed_width(&self) -> usize {
        self.prep_width()
    }

    /// The constraints read the current preprocessed row only.
    fn preprocessed_next_row_columns(&self) -> Vec<usize> {
        Vec::new()
    }

    fn num_periodic_columns(&self) -> usize {
        Self::periodic_width()
    }

    fn periodic_columns(&self) -> Cow<'_, [Vec<S::F>]> {
        Cow::Borrowed(&self.periodic)
    }
}

impl<S: AirSuite, AB: AirBuilder<F = S::F>> Air<AB> for HashAir<S> {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let prep = builder.preprocessed().clone();
        let periodic = builder.periodic_values().to_vec();
        Self::eval_rows(
            builder,
            main.current_slice(),
            main.next_slice(),
            prep.current_slice(),
            &periodic,
            &self.blocks,
        );
    }
}
