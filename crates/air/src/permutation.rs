//! The round-per-row permutation AIR: a column of independent permutations of
//! one suite, one trace row per round (`rounds.rs`), checked against the
//! native permutation `S::permute`. Poseidon2 suites (gl-p2, kb-p2); the RPO
//! rows are plan 2a Task 3.
//!
//! # Degree 3 with preprocessed selectors
//!
//! The round kind of a row (full or partial) is chosen by a preprocessed
//! one-hot selector, and a selector is a trace polynomial of degree 1: a
//! selected constraint `sel·(next − E(σ(u)))` has degree `1 + deg σ(u)`.
//! To keep every constraint at degree ≤ 3 the AIR splits each row in two:
//!
//! - **S-box constraints, unselected:** on *every* row and *every* lane the
//!   S-box of `u = s + c` (state plus the row's preprocessed constants) is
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
//! # Layout
//!
//! Main columns (`width = W·(1 + a)`, `a` S-box columns per lane):
//!
//! | columns           | content                                    |
//! |-------------------|--------------------------------------------|
//! | `0..W`            | state `s`                                  |
//! | `W..2W`           | `α = 3`: `y = u³`; `α = 7`: `x3 = u³`      |
//! | `2W..3W` (`α = 7`)| `y = x3²·u`                                |
//!
//! Preprocessed columns (`W + k`, `k` round kinds of the suite, in
//! [`PermutationAir::selector_kinds`] order): the round constants `c` (`W`),
//! then one selector per round kind.
//!
//! Rows: permutation `p` occupies rows `p·(R + 1) .. (p + 1)·(R + 1)`, with
//! `R = ROUND_KINDS.len()` (gl-p2: 30 rounds, 31 rows; kb-p2: 31 rounds, 32
//! rows):
//!
//! | row     | state                               | `c`          | selector of |
//! |---------|-------------------------------------|--------------|-------------|
//! | `0`     | `E(x)`: the input after the initial layer | round 0's | round 0's kind |
//! | `r < R` | the input of round `r`              | round `r`'s  | round `r`'s kind |
//! | `R`     | the output `P(x)`                   | `0`          | none        |
//!
//! then padding rows up to the next power of two: state `0`, S-box cells `0`,
//! every preprocessed cell `0`.
//!
//! Poseidon2's initial external layer `E` is linear, so the AIR stores its
//! image: the permutation input is `x = E⁻¹(row 0 state)`, a fixed linear map
//! ([`PermutationAir::inverse_initial_layer`]) that a hash-mode AIR applies to
//! constrain inputs. The output is the state of row `R`, constrained by round
//! `R − 1`'s transition.
//!
//! # Boundaries and padding
//!
//! Only round rows carry a selector, so the transition out of an output row
//! (into the next, independent permutation) and out of a padding row is not
//! constrained, and neither is the wrap-around from the last row to row 0:
//! the last row is an output or a padding row, since an output row follows
//! every round row. The output of a permutation is still fixed by its input,
//! round by round, so a padding row admits no forged output.
//!
//! For a hash-mode AIR (Task 4): the output row of permutation `j` sits right
//! above row 0 of permutation `j + 1`, so a carry or an absorption can be a
//! forward next-row constraint, linear and selected by a preprocessed
//! selector on output rows (`sel·(E⁻¹(next) − f(local)) = 0`, degree 2). That
//! selector must be `0` on the output row of the last permutation of the
//! trace: that row may be the trace's last row, whose "next" row wraps
//! around to row 0.

use std::marker::PhantomData;

use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;

use crate::rounds::{AirSuite, RoundKind, apply_round};

/// The AIR of `num_perms` independent permutations of suite `S`, laid out as
/// in the module documentation.
pub struct PermutationAir<S: AirSuite> {
    /// The number of permutations.
    pub num_perms: usize,
    _suite: PhantomData<fn() -> S>,
}

impl<S: AirSuite> PermutationAir<S> {
    /// The AIR of `num_perms ≥ 1` permutations. Panics for no permutation,
    /// an RPO suite (plan 2a Task 3) or an S-box exponent other than 3 and 7.
    pub fn new(num_perms: usize) -> Self {
        assert!(num_perms > 0, "at least one permutation");
        assert_eq!(
            S::INITIAL_LAYER,
            Some(RoundKind::Full),
            "{}: only the Poseidon2 rows exist so far",
            S::NAME
        );
        // Rejects an exponent without a decomposition.
        let _ = Self::sbox_columns_per_lane();
        Self {
            num_perms,
            _suite: PhantomData,
        }
    }

    /// Rows per permutation: one per round and the output row.
    pub fn rows_per_permutation() -> usize {
        S::ROUND_KINDS.len() + 1
    }

    /// The trace height: the rows of every permutation, padded to a power of
    /// two.
    pub fn height(&self) -> usize {
        (self.num_perms * Self::rows_per_permutation()).next_power_of_two()
    }

    /// S-box columns per lane: `y` for `α = 3`, `x3` and `y` for `α = 7`.
    pub fn sbox_columns_per_lane() -> usize {
        match S::ALPHA {
            3 => 1,
            7 => 2,
            alpha => panic!("{}: no degree-3 decomposition of x^{alpha}", S::NAME),
        }
    }

    /// Main columns: the state and the S-box columns.
    pub fn main_width() -> usize {
        S::WIDTH * (1 + Self::sbox_columns_per_lane())
    }

    /// The round kinds of the suite, each with a selector column, in order of
    /// first appearance in `ROUND_KINDS` (Poseidon2: full, partial).
    pub fn selector_kinds() -> Vec<RoundKind> {
        let mut kinds = Vec::new();
        for &kind in S::ROUND_KINDS {
            if !kinds.contains(&kind) {
                kinds.push(kind);
            }
        }
        kinds
    }

    /// Preprocessed columns: the round constants and the selectors.
    pub fn prep_width() -> usize {
        S::WIDTH + Self::selector_kinds().len()
    }

    /// The trace of the permutations of `inputs`, one per permutation of the
    /// instance. Panics unless `inputs.len() == num_perms` and every input
    /// has `WIDTH` elements.
    pub fn generate_trace(&self, inputs: &[Vec<S::F>]) -> RowMajorMatrix<S::F> {
        assert_eq!(inputs.len(), self.num_perms, "one input per permutation");
        let (w, rpp) = (Self::main_width(), Self::rows_per_permutation());
        let mut values = vec![S::F::ZERO; self.height() * w];
        for (rows, input) in values.chunks_exact_mut(rpp * w).zip(inputs) {
            Self::fill_rows(rows, input);
        }
        RowMajorMatrix::new(values, w)
    }

    /// Writes the `rows_per_permutation()` rows of the permutation of `input`
    /// into `rows` (row-major, `main_width()` columns).
    pub fn fill_rows(rows: &mut [S::F], input: &[S::F]) {
        assert_eq!(input.len(), S::WIDTH, "input length must equal WIDTH");
        let w = Self::main_width();
        assert_eq!(rows.len(), Self::rows_per_permutation() * w);
        let mut state = input.to_vec();
        if let Some(kind) = S::INITIAL_LAYER {
            S::linear_layer(kind, &mut state);
        }
        let mut rows = rows.chunks_exact_mut(w);
        for (round, row) in (0..S::ROUND_KINDS.len()).zip(&mut rows) {
            Self::fill_row(row, &state, S::round_constants(round));
            apply_round::<S>(round, &mut state);
        }
        let output = rows.next().expect("the output row");
        Self::fill_row(output, &state, &vec![S::F::ZERO; S::WIDTH]);
    }

    /// One row: the state and the S-box cells of `u = state + c`.
    fn fill_row(row: &mut [S::F], state: &[S::F], c: &[S::F]) {
        let w = S::WIDTH;
        row[..w].copy_from_slice(state);
        for (i, (&s, &c)) in state.iter().zip(c).enumerate() {
            let u = s + c;
            let x3 = u.cube();
            match S::ALPHA {
                3 => row[w + i] = x3,
                _ => {
                    row[w + i] = x3;
                    row[2 * w + i] = x3.square() * u;
                }
            }
        }
    }

    /// The preprocessed rows of one permutation (`rows_per_permutation()`
    /// rows of `prep_width()` columns): each round's constants and the
    /// selector of its kind, then the output row's zeros.
    pub fn preprocessed_rows() -> Vec<S::F> {
        let kinds = Self::selector_kinds();
        let mut rows = Vec::with_capacity(Self::rows_per_permutation() * Self::prep_width());
        for (round, &kind) in S::ROUND_KINDS.iter().enumerate() {
            rows.extend_from_slice(S::round_constants(round));
            rows.extend(kinds.iter().map(|&k| S::F::from_bool(k == kind)));
        }
        rows.extend(std::iter::repeat_n(S::F::ZERO, Self::prep_width()));
        rows
    }

    /// The output of permutation `perm`: the state of its output row.
    pub fn outputs(trace: &RowMajorMatrix<S::F>, perm: usize) -> Vec<S::F> {
        let row = perm * Self::rows_per_permutation() + S::ROUND_KINDS.len();
        trace.row_slice(row).expect("output row in the trace")[..S::WIDTH].to_vec()
    }

    /// The input of permutation `perm`: the state of its first row through
    /// [`Self::inverse_initial_layer`].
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
    /// two rows, `prep` the `prep_width()` preprocessed columns of the
    /// current row. For reuse by AIRs that embed permutation rows.
    pub fn eval_rows<AB: AirBuilder<F = S::F>>(
        builder: &mut AB,
        local: &[AB::Var],
        next: &[AB::Var],
        prep: &[AB::Var],
    ) {
        // A shorter slice would silently drop constraints.
        assert_eq!(local.len(), Self::main_width(), "permutation columns");
        assert_eq!(next.len(), Self::main_width(), "permutation columns");
        assert_eq!(prep.len(), Self::prep_width(), "preprocessed columns");
        let w = S::WIDTH;
        let (state, sbox) = local.split_at(w);
        let (c, selectors) = prep.split_at(w);

        // S-box of u = s + c on every lane, unselected (degree 3).
        let u: Vec<AB::Expr> = state.iter().zip(c).map(|(&s, &c)| s + c).collect();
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
        for (&kind, &selector) in Self::selector_kinds().iter().zip(selectors) {
            let mut image: Vec<AB::Expr> = match kind {
                RoundKind::Full => y.clone(),
                RoundKind::Partial => std::iter::once(y[0].clone())
                    .chain(u[1..].iter().cloned())
                    .collect(),
                RoundKind::RpoForward | RoundKind::RpoInverse => {
                    unreachable!("PermutationAir::new rejects RPO suites")
                }
            };
            S::linear_layer(kind, &mut image);
            let mut when = builder.when(selector);
            for (&n, image) in next[..w].iter().zip(image) {
                when.assert_eq(n, image);
            }
        }
    }
}

impl<S: AirSuite> BaseAir<S::F> for PermutationAir<S> {
    fn width(&self) -> usize {
        Self::main_width()
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<S::F>> {
        let width = Self::prep_width();
        let mut values = Self::preprocessed_rows().repeat(self.num_perms);
        values.resize(self.height() * width, S::F::ZERO);
        Some(RowMajorMatrix::new(values, width))
    }

    fn preprocessed_width(&self) -> usize {
        Self::prep_width()
    }

    /// The constraints read the current preprocessed row only.
    fn preprocessed_next_row_columns(&self) -> Vec<usize> {
        Vec::new()
    }
}

impl<S: AirSuite, AB: AirBuilder<F = S::F>> Air<AB> for PermutationAir<S> {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let prep = builder.preprocessed().clone();
        Self::eval_rows(
            builder,
            main.current_slice(),
            main.next_slice(),
            prep.current_slice(),
        );
    }
}

/// The inverse of an invertible square matrix (Gauss–Jordan). Panics if the
/// matrix is singular.
fn invert<F: Field>(mut a: Vec<Vec<F>>) -> Vec<Vec<F>> {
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
