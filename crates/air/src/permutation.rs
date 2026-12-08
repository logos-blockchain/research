//! The round-per-row permutation AIR: a column of independent permutations of
//! one suite, one trace row per round (`rounds.rs`: a Poseidon2 round or an
//! RPO half-round), checked against the native permutation `S::permute`. All
//! four suites: gl-p2, kb-p2 (Poseidon2), gl-rpo, kb-rpo (RPO).
//!
//! # Degree 3 with periodic selectors
//!
//! The round kind of a row is chosen by a one-hot selector, and the round
//! constants and selectors are **periodic** columns: they repeat every
//! permutation, so the verifier evaluates them itself (Plonky3's
//! `BaseAir::periodic_columns`, one period per permutation) and nothing of
//! them is committed or opened. A periodic column counts as a trace
//! polynomial of degree at most 1 here: a selected constraint `sel·f` has
//! degree `1 + deg f`, so a selected `f` may have degree 2 at most. The two
//! families use this differently.
//!
//! ## Poseidon2 rows: unselected S-box, selected linear transitions
//!
//! - **S-box constraints, unselected:** on *every* row and *every* lane the
//!   S-box of `u = s + c` (state plus the row's periodic constants) is
//!   committed in auxiliary columns, `y = u^α`, of degree 3 (`α = 3`: `y = u³`;
//!   `α = 7`: `x3 = u³`, `y = x3²·u`). They hold on any row whose auxiliary
//!   cells are computed from its state, padding and output rows included.
//! - **Transition constraints, selected and linear:** `sel_k·(next − L_k(z)) = 0`
//!   with `z = y` for a full round and `z = (y₀, u₁, …, u_{W−1})` for a partial
//!   round: degree 2.
//!
//! A partial round uses lane 0 of the S-box columns only; the other lanes are
//! still constrained (to `u_i^α`), never free. A selected S-box (`sel·(y − u³)`)
//! would have degree 4, so `α = 3` needs its `y` column and `α = 7` both `x3`
//! and `y`: `2W` and `3W` main columns.
//!
//! ## RPO rows: one selected S-box chain for both half-rounds
//!
//! An RPO half-round is linear first (`rpo.rs`): with `u = M·s + c` (the MDS
//! image of the state plus the row's constants, degree 1) and `t` the next
//! row's state, the forward half-round is `t = u^α` and the inverse one
//! `t^α = u` — the AIR never computes `x^{1/α}`. Both are one S-box relation
//! `v^α = w`, with `(v, w) = (u, t)` forward and `(t, u)` inverse. Each lane
//! commits an addition chain of `v` in the same auxiliary columns for both
//! kinds, every step selected by the row's kind with an inner degree 2:
//!
//! - `α = 3`, one cell: `p₂ = v²`, then `w = p₂·v` (kb-rpo uses the paired
//!   layout below instead);
//! - `α = 7` (gl-rpo), three cells: `p₂ = v²`, `p₃ = p₂·v`, `p₆ = p₃²`, then
//!   `w = p₆·v`.
//!
//! Each `sel_k·(p₂ − v²)`, …, `sel_k·(w − p_last·v)` has degree 3. On an
//! inverse row they force `t^α = u`, whose root `t` is unique because
//! `gcd(α, p − 1) = 1` (`x ↦ x^α` is a bijection of the field): the next
//! state is the inverse S-box output and nothing else.
//!
//! The chain is selected rather than unselected as for Poseidon2 because an
//! unselected S-box of `u` serves the forward half-round only; the inverse
//! one would need a second set (`z = s^α` on every row, read through the
//! next row as `sel·(next.z − u)`), `5W = 60` main columns for gl-rpo and
//! `3W = 72` for kb-rpo. The shared chain needs `4W = 48` and `2W = 48`.
//!
//! Every chain cell is constrained on every row: on a round row the selected
//! chain fixes it from `v`, which is fixed by the row and the next row's
//! state; off round rows (a concluding row, idle and output rows)
//! `(1 − sel_fwd − sel_inv)·p = 0` (degree 2) forces it to zero.
//!
//! **A concluding step** (`M·s + c_fin` after the last half-round, exactly as
//! `rpo.rs`) in this layout takes one more row between the last half-round
//! and the output, whose state is the last half-round's output, whose
//! constants are `c_fin` and whose concluding selector checks
//! `sel_fin·(next − u) = 0` (linear, degree 2). No suite uses it now: kb-rpo,
//! the only suite with a concluding step, is paired.
//!
//! **Idle rows** (gl-p2, gl-rpo): a periodic column's period must divide the
//! trace height, so a permutation takes a power-of-two number of rows; the
//! rows between the last round and the output row are idle,
//! `sel_idle·(next − s) = 0` (degree 2): the state is carried unchanged to
//! the output row. Their constants are zero; the Poseidon2 S-box cells hold
//! `s^α` there, the RPO chain cells zero.
//!
//! ## kb-rpo: two rows per round (the paired layout)
//!
//! One S-box layer per row, kb-rpo's 16 half-rounds need 17 rows (with the
//! concluding step folded in), so 32 with idle rows. The paired layout
//! ([`PermutationAir::paired`], RPO with `α = 3`) checks both half-rounds of
//! round `k` across rows `2k` and `2k + 1`, in 16 rows and the same 48
//! columns. With `A` the row's S-box block, primes the next row's,
//! `u = M·x + c_fwd` and `w = M·(A ⊙ u) + c_inv`:
//!
//! - even row `2k`: state `x` (the round's input), `A = u²`; the pair check
//!   `A'·t' = w` (degree 3), with `t'` the next row's state;
//! - odd row `2k + 1`: state `t`, the round's output, `A = t²`, and the copy
//!   `s' = s` into the next round's even row.
//!
//! With `A' = t'²` the pair check is `t'³ = M·u³ + c_inv`: the forward
//! half-round `u³` (`A·u`) feeds the inverse one, whose root `t'` is unique
//! (`gcd(3, p − 1) = 1`). The concluding step folds into the last pair: its
//! odd row (the output row) holds the permutation output `o = M·t + c_fin`,
//! and the checks read `t = M⁻¹·(o − c_fin)` there (linear,
//! [`AirSuite::concluding_inverse`](crate::AirSuite::concluding_inverse)).
//! Periodic columns: `c_fwd`, `c_inv` on even rows (`2W`) and four
//! selectors (`pair`, `pair_last`, `odd`, `last`). The pair check reads the
//! next row's S-box block: [`PermutationAir::next_row_columns`] lists it.
//!
//! # Layout
//!
//! Main columns (`width = W·(1 + a)`, `a` auxiliary columns per lane,
//! [`PermutationAir::sbox_columns_per_lane`]): the state `s` in `0..W`, then
//! `a` blocks of `W`:
//!
//! | suite  | `a` | blocks after the state      | width |
//! |--------|-----|-----------------------------|-------|
//! | gl-p2  | 2   | `x3 = u³`, `y = x3²·u`      | 36    |
//! | kb-p2  | 1   | `y = u³`                    | 48    |
//! | gl-rpo | 3   | `p₂`, `p₃`, `p₆` of `v`     | 48    |
//! | kb-rpo | 1   | paired: `u²` (even rows), `t²` (odd rows) | 48 |
//!
//! Preprocessed columns: none. Periodic columns ([`PermutationAir::periodic_table`],
//! period `n`): the round constants `c` (`W`), one selector per round kind
//! of the suite in [`PermutationAir::selector_kinds`] order (Poseidon2:
//! full, partial; RPO: forward, inverse), a concluding selector, then the
//! idle selector (suites with idle rows): 15 (gl-p2, gl-rpo), 26 (kb-p2);
//! kb-rpo (paired) `2W + 4 = 52`.
//!
//! Rows: permutation `p` occupies rows `p·n .. (p + 1)·n`, with `n` the
//! next power of two of `R + 1` (`R = ROUND_KINDS.len()`): gl-p2 30 rounds,
//! 32 rows (one idle); kb-p2 31 rounds, 32 rows; gl-rpo 14 half-rounds, 16
//! rows (one idle); kb-rpo (paired) `R = 16` rows, two per round.
//!
//! | row     | state                               | `c`          | selector of |
//! |---------|-------------------------------------|--------------|-------------|
//! | `0`     | Poseidon2: `E(x)`, the input after the initial layer; RPO: `x` | round 0's | round 0's kind |
//! | `r < R` | the input of round `r`              | round `r`'s  | round `r`'s kind |
//! | idle    | the output `P(x)`                   | `0`          | idle        |
//! | `n − 1` | the output `P(x)`                   | `0`          | none        |
//!
//! (kb-rpo: the paired rows above, its last odd row the output row.)
//!
//! then padding permutations up to the next power of two: permutations of
//! the zero state (the periodic constraints hold on every row; a padding
//! permutation is tied to no input).
//!
//! Poseidon2's initial external layer `E` is linear, so the AIR stores its
//! image: the permutation input is `x = E⁻¹(row 0 state)`, a fixed linear map
//! ([`PermutationAir::inverse_initial_layer`]); the sponge and Jive AIR
//! (`hash.rs`) constrains an input `x` through the forward layer instead,
//! `row 0 state = E(x)`. RPO has no initial layer: row 0 holds `x`. The output is
//! the state of row `n − 1`, constrained by the transition into it.
//!
//! # Boundaries and padding
//!
//! Every row but the output row carries a selector, so the transition out of
//! an output row (into the next, independent permutation) is not
//! constrained, and neither is the wrap-around from the last row to row 0:
//! the height is a multiple of `n`, so the last row is an output row. The
//! output of a permutation is fixed by its input, row by row; a padding
//! permutation is one more permutation, of any input (the trace generator
//! uses the zero state), and is read by nothing.
//!
//! For a hash-mode AIR (`hash.rs`): the output row of permutation `j` sits
//! right above row 0 of permutation `j + 1`, so a carry or an absorption is a
//! forward next-row constraint, linear and selected by a preprocessed
//! selector on output rows (`sel·(next − E(f(local))) = 0` for Poseidon2,
//! `sel·(next − f(local)) = 0` for RPO, degree 2). That selector must be `0`
//! on the output row of the last permutation of the trace: that row may be
//! the trace's last row, whose "next" row wraps around to row 0. RPO's chain
//! cells are forced to `0` on output rows: they cannot carry anything there.

use std::borrow::Cow;
use std::marker::PhantomData;
use std::ops::Range;

use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;

use crate::rounds::{AirSuite, RoundKind, apply_round_with};

/// The selectors of the paired layout: `pair`, `pair_last`, `odd`, `last`.
const PAIR_SELECTORS: usize = 4;

/// The two permutation families, laid out differently (module documentation).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Family {
    Poseidon2,
    Rpo,
}

/// The AIR of `num_perms` independent permutations of suite `S`, laid out as
/// in the module documentation.
pub struct PermutationAir<S: AirSuite> {
    /// The number of permutations.
    pub num_perms: usize,
    /// [`Self::periodic_table`], computed once.
    periodic: Vec<Vec<S::F>>,
    _suite: PhantomData<fn() -> S>,
}

/// The periodic selectors of one row (module documentation): one per round
/// kind, then the concluding and the idle selector where the suite has
/// them.
struct Selectors<'a, E> {
    kinds: &'a [E],
    concluding: Option<&'a E>,
    idle: Option<&'a E>,
}

impl<S: AirSuite> PermutationAir<S> {
    /// The AIR of `num_perms ≥ 1` permutations. Panics for no permutation, a
    /// suite whose rounds mix the two families or whose initial or concluding
    /// layer does not match its family, or an S-box exponent other than 3
    /// and 7.
    pub fn new(num_perms: usize) -> Self {
        assert!(num_perms > 0, "at least one permutation");
        let family = Self::family();
        let (kinds, initial) = match family {
            Family::Poseidon2 => ([RoundKind::Full, RoundKind::Partial], Some(RoundKind::Full)),
            Family::Rpo => ([RoundKind::RpoForward, RoundKind::RpoInverse], None),
        };
        assert!(
            S::ROUND_KINDS.iter().all(|k| kinds.contains(k)),
            "{}: rounds of both families",
            S::NAME
        );
        assert_eq!(S::INITIAL_LAYER, initial, "{}: initial layer", S::NAME);
        assert!(
            family == Family::Rpo || S::concluding_constants().is_none(),
            "{}: a Poseidon2 suite has no concluding step",
            S::NAME
        );
        // Rejects an exponent without a decomposition.
        let _ = Self::sbox_columns_per_lane();
        if Self::paired() {
            let n = S::ROUND_KINDS.len();
            assert!(
                n.is_power_of_two()
                    && (0..n).all(|r| {
                        let kind = [RoundKind::RpoForward, RoundKind::RpoInverse][r % 2];
                        S::ROUND_KINDS[r] == kind
                    }),
                "{}: the paired layout takes forward/inverse pairs, a power of two of half-rounds",
                S::NAME
            );
            assert_eq!(
                S::concluding_constants().is_some(),
                S::concluding_inverse().is_some(),
                "{}: the concluding step and its inverse",
                S::NAME
            );
        }
        Self {
            num_perms,
            periodic: Self::periodic_table(),
            _suite: PhantomData,
        }
    }

    /// The paired layout (module documentation): RPO with `α = 3`
    /// (kb-rpo), the two half-rounds of a round checked across two rows, the
    /// concluding step folded into the last pair.
    pub fn paired() -> bool {
        Self::family() == Family::Rpo && S::ALPHA == 3
    }

    fn family() -> Family {
        match S::ROUND_KINDS[0] {
            RoundKind::Full | RoundKind::Partial => Family::Poseidon2,
            RoundKind::RpoForward | RoundKind::RpoInverse => Family::Rpo,
        }
    }

    /// The row of a permutation holding the state before a concluding step
    /// of its own (`ROUND_KINDS.len()`); `None` for the suites without a
    /// concluding step and for the paired layout, which folds it into the
    /// last pair (kb-rpo).
    pub fn concluding_row() -> Option<usize> {
        if Self::paired() {
            return None;
        }
        S::concluding_constants().map(|_| S::ROUND_KINDS.len())
    }

    /// The rows a permutation needs: one per round, a concluding row and the
    /// output row; paired, two per round (the last one the output row).
    fn needed_rows() -> usize {
        if Self::paired() {
            return S::ROUND_KINDS.len();
        }
        S::ROUND_KINDS.len() + usize::from(Self::concluding_row().is_some()) + 1
    }

    /// The rows of a permutation whose transition checks half-round `round`
    /// and whose state is its output: `(round, round + 1)`; paired, the
    /// pair's even row, and its odd row for an inverse half-round (the
    /// forward one's output is not a row state: `None`).
    pub fn half_round_rows(round: usize) -> (usize, Option<usize>) {
        if Self::paired() {
            let even = round - round % 2;
            (even, (round % 2 == 1).then_some(even + 1))
        } else {
            (round, Some(round + 1))
        }
    }

    /// Rows per permutation: the rows it needs (rounds, a concluding
    /// row, the output row) up to a power of two with idle rows, so that a
    /// periodic column of one period per permutation divides every
    /// power-of-two height of whole permutations.
    pub fn rows_per_permutation() -> usize {
        Self::needed_rows().next_power_of_two()
    }

    /// The idle rows of a permutation: after the last round (or a
    /// concluding row), before the output row, each with an identity
    /// transition (the idle selector). Empty for kb-p2, whose 32 rows need
    /// none.
    pub fn idle_rows() -> Range<usize> {
        Self::needed_rows() - 1..Self::rows_per_permutation() - 1
    }

    /// The trace height: the rows of every permutation, padded to a power of
    /// two with permutations of the zero state.
    pub fn height(&self) -> usize {
        (self.num_perms * Self::rows_per_permutation()).next_power_of_two()
    }

    /// Auxiliary columns per lane: Poseidon2 `y` (`α = 3`) or `x3`, `y`
    /// (`α = 7`); RPO the chain `p₂` (`α = 3`) or `p₂`, `p₃`, `p₆` (`α = 7`).
    pub fn sbox_columns_per_lane() -> usize {
        match (Self::family(), S::ALPHA) {
            (_, 3) => 1,
            (Family::Poseidon2, 7) => 2,
            (Family::Rpo, 7) => 3,
            (_, alpha) => panic!("{}: no degree-3 decomposition of x^{alpha}", S::NAME),
        }
    }

    /// Main columns: the state and the auxiliary columns.
    pub fn main_width() -> usize {
        S::WIDTH * (1 + Self::sbox_columns_per_lane())
    }

    /// The round kinds of the suite, each with a selector column, in order of
    /// first appearance in `ROUND_KINDS` (Poseidon2: full, partial; RPO:
    /// forward, inverse).
    pub fn selector_kinds() -> Vec<RoundKind> {
        let mut kinds = Vec::new();
        for &kind in S::ROUND_KINDS {
            if !kinds.contains(&kind) {
                kinds.push(kind);
            }
        }
        kinds
    }

    /// Preprocessed columns: none. The round constants and selectors are
    /// periodic ([`Self::periodic_table`]).
    pub fn prep_width() -> usize {
        0
    }

    /// Periodic columns: the round constants (`W`), one selector per round
    /// kind, the concluding selector, the idle selector (suites with idle
    /// rows); paired, the forward and inverse constants (`2W`) and the four
    /// pair selectors.
    pub fn periodic_width() -> usize {
        if Self::paired() {
            return 2 * S::WIDTH + PAIR_SELECTORS;
        }
        S::WIDTH
            + Self::selector_kinds().len()
            + usize::from(Self::concluding_row().is_some())
            + usize::from(!Self::idle_rows().is_empty())
    }

    /// The constants each row carries: `W`; paired, `2W` (forward and
    /// inverse).
    pub fn constants_per_row() -> usize {
        if Self::paired() {
            2 * S::WIDTH
        } else {
            S::WIDTH
        }
    }

    /// The constants `c` of row `row` of a permutation: round `row`'s, the
    /// concluding constants on a concluding row, zero on the idle and output
    /// rows; paired, half-rounds `row` and `row + 1`'s on an even row, zero
    /// on an odd row.
    fn row_constant(row: usize) -> Vec<S::F> {
        if Self::paired() {
            return if row.is_multiple_of(2) {
                [S::round_constants(row), S::round_constants(row + 1)].concat()
            } else {
                vec![S::F::ZERO; 2 * S::WIDTH]
            };
        }
        if row < S::ROUND_KINDS.len() {
            S::round_constants(row).to_vec()
        } else if Some(row) == Self::concluding_row() {
            S::concluding_constants()
                .expect("the concluding constants")
                .to_vec()
        } else {
            vec![S::F::ZERO; S::WIDTH]
        }
    }

    /// The constants `c` of every row of a permutation
    /// (`rows_per_permutation()` rows of [`Self::constants_per_row`]): the
    /// periodic constant columns, row by row.
    pub fn row_constants() -> Vec<Vec<S::F>> {
        (0..Self::rows_per_permutation())
            .map(Self::row_constant)
            .collect()
    }

    /// The periodic columns (module documentation), each one period long:
    /// `rows_per_permutation()` values, one per row of a permutation. The
    /// verifier evaluates them itself; nothing of them is committed.
    pub fn periodic_table() -> Vec<Vec<S::F>> {
        let rpp = Self::rows_per_permutation();
        let constants = Self::row_constants();
        let mut columns: Vec<Vec<S::F>> = (0..Self::constants_per_row())
            .map(|i| constants.iter().map(|c| c[i]).collect())
            .collect();
        let selector = |set: &dyn Fn(usize) -> bool| -> Vec<S::F> {
            (0..rpp).map(|r| S::F::from_bool(set(r))).collect()
        };
        if Self::paired() {
            let last = rpp - 1;
            columns.push(selector(&|r| r.is_multiple_of(2) && r + 1 < last));
            columns.push(selector(&|r| r + 1 == last));
            columns.push(selector(&|r| r % 2 == 1 && r < last));
            columns.push(selector(&|r| r == last));
            debug_assert_eq!(columns.len(), Self::periodic_width());
            return columns;
        }
        for kind in Self::selector_kinds() {
            columns.push(selector(&|r| S::ROUND_KINDS.get(r) == Some(&kind)));
        }
        if let Some(row) = Self::concluding_row() {
            columns.push(selector(&|r| r == row));
        }
        let idle = Self::idle_rows();
        if !idle.is_empty() {
            columns.push(selector(&|r| idle.contains(&r)));
        }
        debug_assert_eq!(columns.len(), Self::periodic_width());
        columns
    }

    /// The selectors among a row's periodic values (after the constants).
    fn selectors<E>(selectors: &[E]) -> Selectors<'_, E> {
        let (kinds, rest) = selectors.split_at(Self::selector_kinds().len());
        let (concluding, rest) = match Self::concluding_row() {
            Some(_) => (rest.first(), &rest[1..]),
            None => (None, rest),
        };
        Selectors {
            kinds,
            concluding,
            idle: rest.first(),
        }
    }

    /// The trace of the permutations of `inputs`, one per permutation of the
    /// instance, then permutations of the zero state up to the height.
    /// Panics unless `inputs.len() == num_perms` and every input has `WIDTH`
    /// elements.
    pub fn generate_trace(&self, inputs: &[Vec<S::F>]) -> RowMajorMatrix<S::F> {
        assert_eq!(inputs.len(), self.num_perms, "one input per permutation");
        let (w, rpp) = (Self::main_width(), Self::rows_per_permutation());
        let mut values = vec![S::F::ZERO; self.height() * w];
        let zero = vec![S::F::ZERO; S::WIDTH];
        let padded = inputs.iter().chain(std::iter::repeat(&zero));
        for (rows, input) in values.chunks_exact_mut(rpp * w).zip(padded) {
            Self::fill_rows(rows, input);
        }
        RowMajorMatrix::new(values, w)
    }

    /// Writes the `rows_per_permutation()` rows of the permutation of `input`
    /// into `rows` (row-major, `main_width()` columns).
    pub fn fill_rows(rows: &mut [S::F], input: &[S::F]) {
        Self::fill_rows_from_states(rows, &Self::row_states(input));
    }

    /// The state of each of the `rows_per_permutation()` rows of the
    /// permutation of `input` (row 0: the input after the initial layer, the
    /// last: the output). Panics unless `input.len() == WIDTH`.
    pub fn row_states(input: &[S::F]) -> Vec<Vec<S::F>> {
        Self::row_states_with(input, &Self::row_constants())
    }

    /// [`Self::row_states`] computed with the row constants `constants` (as
    /// [`Self::row_constants`]) in place of the suite's: the states of a
    /// prover holding other constants (tests: the AIR's constants are its
    /// periodic columns, not the prover's).
    pub fn row_states_with(input: &[S::F], constants: &[Vec<S::F>]) -> Vec<Vec<S::F>> {
        assert_eq!(input.len(), S::WIDTH, "input length must equal WIDTH");
        assert_eq!(
            constants.len(),
            Self::rows_per_permutation(),
            "constants of every row"
        );
        let mut state = input.to_vec();
        if let Some(kind) = S::INITIAL_LAYER {
            S::linear_layer(kind, &mut state);
        }
        let mut states = vec![state.clone()];
        for (row, c) in constants.iter().enumerate().take(constants.len() - 1) {
            Self::next_state_with(row, &mut state, c);
            states.push(state.clone());
        }
        states
    }

    /// The state of row `row + 1` of a permutation from that of row `row`:
    /// round `row`, a concluding step `M·s + c_fin`, or the identity of an
    /// idle row; paired, the round of an even row (and the concluding step
    /// on the last pair), the identity of an odd row. Panics for the output row and beyond, or unless
    /// `state.len() == WIDTH`.
    pub fn next_state(row: usize, state: &mut [S::F]) {
        Self::next_state_with(row, state, &Self::row_constant(row));
    }

    /// [`Self::next_state`] with the constants `c` of row `row`.
    fn next_state_with(row: usize, state: &mut [S::F], c: &[S::F]) {
        if Self::paired() {
            let last = Self::rows_per_permutation() - 1;
            assert!(row < last, "{}: no transition out of row {row}", S::NAME);
            if row.is_multiple_of(2) {
                let w = S::WIDTH;
                apply_round_with::<S>(RoundKind::RpoForward, &c[..w], state);
                apply_round_with::<S>(RoundKind::RpoInverse, &c[w..], state);
                if row + 1 == last
                    && let Some(c_fin) = S::concluding_constants()
                {
                    S::linear_layer(RoundKind::RpoForward, state);
                    state.iter_mut().zip(c_fin).for_each(|(x, c)| *x += *c);
                }
            }
            return;
        }
        if let Some(&kind) = S::ROUND_KINDS.get(row) {
            apply_round_with::<S>(kind, c, state);
        } else if Some(row) == Self::concluding_row() {
            S::linear_layer(RoundKind::RpoForward, state);
            state.iter_mut().zip(c).for_each(|(x, c)| *x += *c);
        } else {
            assert!(
                Self::idle_rows().contains(&row),
                "{}: no transition out of row {row}",
                S::NAME
            );
        }
    }

    /// Writes the rows of one permutation whose row states are `states`
    /// (`rows_per_permutation()` of them, `WIDTH` each) into `rows`, with
    /// every auxiliary cell computed from the states, whatever they are. With
    /// [`Self::row_states`] this is [`Self::fill_rows`]; with tampered states
    /// it builds a trace that breaks only the transitions the tampering
    /// breaks (tests).
    pub fn fill_rows_from_states(rows: &mut [S::F], states: &[Vec<S::F>]) {
        Self::fill_rows_with(rows, states, &Self::row_constants());
    }

    /// [`Self::fill_rows_from_states`] with the auxiliary cells computed from
    /// the row constants `constants` in place of the suite's (tests, with
    /// [`Self::row_states_with`]).
    pub fn fill_rows_with(rows: &mut [S::F], states: &[Vec<S::F>], constants: &[Vec<S::F>]) {
        let (w, rpp) = (S::WIDTH, Self::rows_per_permutation());
        assert_eq!(states.len(), rpp, "one state per row");
        assert_eq!(constants.len(), rpp, "constants of every row");
        assert!(states.iter().all(|s| s.len() == w), "states of WIDTH");
        assert_eq!(rows.len(), rpp * Self::main_width());
        for (r, row) in rows.chunks_exact_mut(Self::main_width()).enumerate() {
            let (state, aux) = row.split_at_mut(w);
            state.copy_from_slice(&states[r]);
            let c = &constants[r];
            if Self::paired() {
                // Even row: (M·s + c_fwd)²; odd row: t², `t` the round's
                // output (the last: read back from the permutation output).
                let v = if r.is_multiple_of(2) {
                    let mut u = states[r].clone();
                    S::linear_layer(RoundKind::RpoForward, &mut u);
                    u.iter_mut().zip(c).for_each(|(u, &c)| *u += c);
                    u
                } else if r + 1 == rpp {
                    Self::unconclude(&states[r])
                } else {
                    states[r].clone()
                };
                Self::write_lanes(aux, &v, |v| vec![v.square()]);
                continue;
            }
            match (Self::family(), S::ROUND_KINDS.get(r)) {
                (Family::Poseidon2, _) => {
                    let u: Vec<S::F> = states[r].iter().zip(c).map(|(&s, &c)| s + c).collect();
                    Self::write_lanes(aux, &u, |u| match S::ALPHA {
                        3 => vec![u.cube()],
                        _ => vec![u.cube(), u.cube().square() * u],
                    });
                }
                (Family::Rpo, Some(RoundKind::RpoForward)) => {
                    let mut u = states[r].clone();
                    S::linear_layer(RoundKind::RpoForward, &mut u);
                    u.iter_mut().zip(c).for_each(|(u, &c)| *u += c);
                    Self::write_lanes(aux, &u, Self::rpo_chain);
                }
                (Family::Rpo, Some(_)) => Self::write_lanes(aux, &states[r + 1], Self::rpo_chain),
                (Family::Rpo, None) => aux.fill(S::F::ZERO),
            }
        }
    }

    /// The last round's output `t = M⁻¹·(o − c_fin)` from a permutation
    /// output `o` (paired layout); `o` itself without a concluding step.
    fn unconclude(o: &[S::F]) -> Vec<S::F> {
        let (Some(c_fin), Some(m_inv)) = (S::concluding_constants(), S::concluding_inverse())
        else {
            return o.to_vec();
        };
        let x: Vec<S::F> = o.iter().zip(c_fin).map(|(&o, &c)| o - c).collect();
        m_inv
            .chunks_exact(S::WIDTH)
            .map(|row| row.iter().zip(&x).map(|(&m, &x)| m * x).sum())
            .collect()
    }

    /// The main columns the constraints read on the next row: the state;
    /// paired, also the S-box cells (the pair check reads the odd row's).
    pub fn next_row_columns() -> Vec<usize> {
        let w = S::WIDTH;
        if Self::paired() {
            (0..2 * w).collect()
        } else {
            (0..w).collect()
        }
    }

    /// Writes `cells(v_i)` of each lane `i` into the auxiliary blocks: cell
    /// `j` of lane `i` at `aux[j·W + i]`.
    fn write_lanes(aux: &mut [S::F], v: &[S::F], cells: impl Fn(S::F) -> Vec<S::F>) {
        for (i, &v) in v.iter().enumerate() {
            for (j, cell) in cells(v).into_iter().enumerate() {
                aux[j * S::WIDTH + i] = cell;
            }
        }
    }

    /// The RPO chain cells of `v`: `[v²]` (`α = 3`), `[v², v³, v⁶]` (`α = 7`).
    fn rpo_chain(v: S::F) -> Vec<S::F> {
        let p2 = v.square();
        match S::ALPHA {
            3 => vec![p2],
            _ => vec![p2, p2 * v, (p2 * v).square()],
        }
    }

    /// The output of permutation `perm`: the state of its output row.
    pub fn outputs(trace: &RowMajorMatrix<S::F>, perm: usize) -> Vec<S::F> {
        let row = (perm + 1) * Self::rows_per_permutation() - 1;
        trace.row_slice(row).expect("output row in the trace")[..S::WIDTH].to_vec()
    }

    /// The input of permutation `perm`: the state of its first row through
    /// [`Self::inverse_initial_layer`] (RPO: the state itself).
    pub fn inputs(trace: &RowMajorMatrix<S::F>, perm: usize) -> Vec<S::F> {
        let row = perm * Self::rows_per_permutation();
        let state = trace.row_slice(row).expect("first row in the trace")[..S::WIDTH].to_vec();
        match Self::inverse_initial_layer() {
            None => state,
            Some(m) => m
                .iter()
                .map(|row| row.iter().zip(&state).map(|(&a, &s)| a * s).sum())
                .collect(),
        }
    }

    /// The matrix (row-major, `W × W`) of the inverse of the suite's initial
    /// layer: `x = M · (row 0 state)`. `None` if the suite has none (RPO).
    /// Computed on each call; keep it.
    pub fn inverse_initial_layer() -> Option<Vec<Vec<S::F>>> {
        let kind = S::INITIAL_LAYER?;
        let w = S::WIDTH;
        // Column j of the layer's matrix is the image of the unit vector e_j.
        let mut matrix = vec![vec![S::F::ZERO; w]; w];
        for j in 0..w {
            let mut e = vec![S::F::ZERO; w];
            e[j] = S::F::ONE;
            S::linear_layer(kind, &mut e);
            for (row, v) in matrix.iter_mut().zip(e) {
                row[j] = v;
            }
        }
        Some(invert(matrix))
    }

    /// The constraints of one row against the next (module documentation):
    /// `local` and `next` are the `main_width()` permutation columns of the
    /// two rows, `periodic` the `periodic_width()` periodic values of the
    /// current row ([`Self::periodic_table`] order). For reuse by AIRs that
    /// embed permutation rows.
    pub fn eval_rows<AB: AirBuilder<F = S::F>>(
        builder: &mut AB,
        local: &[AB::Var],
        next: &[AB::Var],
        periodic: &[AB::PeriodicVar],
    ) {
        // A shorter slice would silently drop constraints.
        assert_eq!(local.len(), Self::main_width(), "permutation columns");
        assert_eq!(next.len(), Self::main_width(), "permutation columns");
        assert_eq!(periodic.len(), Self::periodic_width(), "periodic columns");
        let periodic: Vec<AB::Expr> = periodic.iter().map(|&p| p.into()).collect();
        if Self::paired() {
            return Self::eval_paired(builder, local, next, &periodic);
        }
        let (c, selectors) = periodic.split_at(S::WIDTH);
        let selectors = Self::selectors(selectors);
        match Self::family() {
            Family::Poseidon2 => Self::eval_poseidon2(builder, local, next, c, selectors.kinds),
            Family::Rpo => Self::eval_rpo(builder, local, next, c, &selectors),
        }
        // Idle rows: the identity transition (degree 2).
        if let Some(idle) = selectors.idle {
            let mut when = builder.when(idle.clone());
            for (&n, &s) in next[..S::WIDTH].iter().zip(&local[..S::WIDTH]) {
                when.assert_eq(n, s);
            }
        }
    }

    /// Poseidon2 rows: unselected S-box of `u = s + c`, selected linear
    /// transitions.
    fn eval_poseidon2<AB: AirBuilder<F = S::F>>(
        builder: &mut AB,
        local: &[AB::Var],
        next: &[AB::Var],
        c: &[AB::Expr],
        selectors: &[AB::Expr],
    ) {
        let w = S::WIDTH;
        let (state, sbox) = local.split_at(w);

        // S-box of u = s + c on every lane, unselected (degree 3).
        let u: Vec<AB::Expr> = state.iter().zip(c).map(|(&s, c)| c.clone() + s).collect();
        let y: Vec<AB::Expr> = match S::ALPHA {
            3 => {
                for (&y, u) in sbox[..w].iter().zip(&u) {
                    builder.assert_eq(y, u.cube());
                }
                sbox[..w].iter().map(|&y| y.into()).collect()
            }
            _ => {
                let (x3, y) = sbox.split_at(w);
                for ((&x3, &y), u) in x3.iter().zip(y).zip(&u) {
                    builder.assert_eq(x3, u.cube());
                    builder.assert_eq(y, x3.into().square() * u.clone());
                }
                y.iter().map(|&y| y.into()).collect()
            }
        };

        // Selected linear transitions (degree 2).
        for (&kind, selector) in Self::selector_kinds().iter().zip(selectors) {
            let mut image: Vec<AB::Expr> = match kind {
                RoundKind::Full => y.clone(),
                RoundKind::Partial => std::iter::once(y[0].clone())
                    .chain(u[1..].iter().cloned())
                    .collect(),
                RoundKind::RpoForward | RoundKind::RpoInverse => {
                    unreachable!("PermutationAir::new rejects mixed suites")
                }
            };
            S::linear_layer(kind, &mut image);
            let mut when = builder.when(selector.clone());
            for (&n, image) in next[..w].iter().zip(image) {
                when.assert_eq(n, image);
            }
        }
    }

    /// RPO rows: the selected S-box chain `v^α = w` of each half-round, zero
    /// chain cells off round rows, kb-rpo's selected linear concluding step.
    fn eval_rpo<AB: AirBuilder<F = S::F>>(
        builder: &mut AB,
        local: &[AB::Var],
        next: &[AB::Var],
        c: &[AB::Expr],
        selectors: &Selectors<'_, AB::Expr>,
    ) {
        let w = S::WIDTH;
        let (state, chain) = local.split_at(w);
        let kinds = Self::selector_kinds();
        let next = &next[..w];

        // u = M·s + c (degree 1).
        let mut u: Vec<AB::Expr> = state.iter().map(|&s| s.into()).collect();
        S::linear_layer(RoundKind::RpoForward, &mut u);
        for (u, c) in u.iter_mut().zip(c) {
            *u += c.clone();
        }

        // The half-rounds: v^α = w through the chain, selected (degree 3).
        for (&kind, selector) in kinds.iter().zip(selectors.kinds) {
            let mut when = builder.when(selector.clone());
            for (i, u) in u.iter().enumerate() {
                let (v, target): (AB::Expr, AB::Expr) = match kind {
                    RoundKind::RpoForward => (u.clone(), next[i].into()),
                    RoundKind::RpoInverse => (next[i].into(), u.clone()),
                    RoundKind::Full | RoundKind::Partial => {
                        unreachable!("PermutationAir::new rejects mixed suites")
                    }
                };
                let cell = |j: usize| -> AB::Expr { chain[j * w + i].into() };
                when.assert_eq(cell(0), v.square());
                let last = if S::ALPHA == 3 {
                    cell(0)
                } else {
                    when.assert_eq(cell(1), cell(0) * v.clone());
                    when.assert_eq(cell(2), cell(1).square());
                    cell(2)
                };
                when.assert_eq(target, last * v);
            }
        }

        // Chain cells are zero off round rows (degree 2).
        let off_round = AB::Expr::ONE - selectors.kinds.iter().cloned().sum::<AB::Expr>();
        for &p in chain {
            builder.when(off_round.clone()).assert_zero(p);
        }

        // A concluding step: next = M·s + c_fin (degree 2).
        if let Some(selector) = selectors.concluding {
            let mut when = builder.when(selector.clone());
            for (&n, u) in next.iter().zip(u) {
                when.assert_eq(n, u);
            }
        }
    }
}

impl<S: AirSuite> PermutationAir<S> {
    /// The paired layout's rows (module documentation): with `s`, `A` the
    /// state and S-box cells of this row, primes the next row's,
    /// `u = M·s + c_fwd`, `w = M·(A ⊙ u) + c_inv` (degree 2), and `T(s)`
    /// the identity, or `M⁻¹·(s − c_fin)` on the last pair:
    /// - even rows (`pair`, `pair_last`): `A = u²`, and `A'·T(s') = w`;
    /// - odd rows but the last (`odd`): `A = s²` and `s' = s`;
    /// - the last row (`last`): `A = T(s)²`.
    ///
    /// All degree 3. With `A' = T(s')²` the pair check is `T(s')³ = M·u³ +
    /// c_inv`, whose root is unique (`gcd(3, p − 1) = 1`).
    fn eval_paired<AB: AirBuilder<F = S::F>>(
        builder: &mut AB,
        local: &[AB::Var],
        next: &[AB::Var],
        periodic: &[AB::Expr],
    ) {
        let w = S::WIDTH;
        let (state, aux) = local.split_at(w);
        let (next_state, next_aux) = next.split_at(w);
        let (c_fwd, rest) = periodic.split_at(w);
        let (c_inv, sel) = rest.split_at(w);
        let [pair, pair_last, odd, last] = [0, 1, 2, 3].map(|i| sel[i].clone());

        // u = M·s + c_fwd (degree 1); w = M·(A ⊙ u) + c_inv (degree 2).
        let mut u: Vec<AB::Expr> = state.iter().map(|&s| s.into()).collect();
        S::linear_layer(RoundKind::RpoForward, &mut u);
        for (u, c) in u.iter_mut().zip(c_fwd) {
            *u += c.clone();
        }
        let mut cube: Vec<AB::Expr> = aux.iter().zip(&u).map(|(&a, u)| u.clone() * a).collect();
        S::linear_layer(RoundKind::RpoForward, &mut cube);
        for (x, c) in cube.iter_mut().zip(c_inv) {
            *x += c.clone();
        }
        let t = |s: &[AB::Var]| -> Vec<AB::Expr> {
            let s: Vec<AB::Expr> = s.iter().map(|&s| s.into()).collect();
            match (S::concluding_constants(), S::concluding_inverse()) {
                (Some(c_fin), Some(m_inv)) => m_inv
                    .chunks_exact(w)
                    .map(|row| {
                        row.iter()
                            .zip(&s)
                            .zip(c_fin)
                            .map(|((&m, s), &c)| (s.clone() - AB::Expr::from(c)) * m)
                            .sum()
                    })
                    .collect(),
                _ => s,
            }
        };
        let (t_local, t_next) = (t(state), t(next_state));

        for i in 0..w {
            // Even rows: A = u².
            builder
                .when(pair.clone() + pair_last.clone())
                .assert_eq(aux[i], u[i].square());
            // The pair: A'·T(s') = w.
            builder
                .when(pair.clone())
                .assert_eq(next_aux[i] * next_state[i], cube[i].clone());
            builder
                .when(pair_last.clone())
                .assert_eq(t_next[i].clone() * next_aux[i], cube[i].clone());
            // Odd rows: A = s², s' = s.
            let mut when = builder.when(odd.clone());
            when.assert_eq(aux[i], state[i].into().square());
            when.assert_eq(next_state[i], state[i]);
            // The last row: A = T(s)².
            builder
                .when(last.clone())
                .assert_eq(aux[i], t_local[i].square());
        }
    }
}

impl<S: AirSuite> BaseAir<S::F> for PermutationAir<S> {
    fn width(&self) -> usize {
        Self::main_width()
    }

    /// No constraint reads a preprocessed column (there is none).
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

impl<S: AirSuite, AB: AirBuilder<F = S::F>> Air<AB> for PermutationAir<S> {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let periodic = builder.periodic_values().to_vec();
        Self::eval_rows(builder, main.current_slice(), main.next_slice(), &periodic);
    }
}

/// The inverse of an invertible square matrix (Gauss–Jordan). Panics if the
/// matrix is singular.
pub(crate) fn invert<F: Field>(mut a: Vec<Vec<F>>) -> Vec<Vec<F>> {
    let n = a.len();
    let mut inv: Vec<Vec<F>> = (0..n)
        .map(|i| (0..n).map(|j| F::from_bool(i == j)).collect())
        .collect();
    for col in 0..n {
        let pivot = (col..n)
            .find(|&r| !a[r][col].is_zero())
            .expect("initial layer must be invertible");
        a.swap(col, pivot);
        inv.swap(col, pivot);
        let scale = a[col][col].inverse();
        a[col].iter_mut().for_each(|x| *x *= scale);
        inv[col].iter_mut().for_each(|x| *x *= scale);
        for r in 0..n {
            if r != col && !a[r][col].is_zero() {
                let factor = a[r][col];
                let (pa, pi) = (a[col].clone(), inv[col].clone());
                a[r].iter_mut()
                    .zip(&pa)
                    .for_each(|(x, &p)| *x -= factor * p);
                inv[r]
                    .iter_mut()
                    .zip(&pi)
                    .for_each(|(x, &p)| *x -= factor * p);
            }
        }
    }
    inv
}
