//! Tests of the round-per-row permutation AIR on the four suites (gl-p2,
//! kb-p2, gl-rpo, kb-rpo): the honest trace satisfies every constraint and
//! its outputs equal the native permutation, it proves and verifies, a single
//! changed cell is caught, a whole row replaced by a consistent one is caught,
//! and the transition into every row is the one that catches a replaced tail
//! (every round kind, kb-rpo's concluding step and the idle rows), padding
//! permutations and the wrap-around row are free without letting an output
//! be forged, the round constants and selectors are periodic (none is
//! preprocessed, and a trace computed with another constant is rejected,
//! kb-rpo's concluding constants included), the RPO inverse S-box admits one
//! root only, a trace of one suite is rejected by the instance of another,
//! and the constraint degree is at most 3.

use std::collections::BTreeSet;
use std::panic::{AssertUnwindSafe, catch_unwind};

use p3_air::symbolic::AirLayout;
use p3_air::symbolic::get_max_constraint_degree;
use p3_air::{BaseAir, check_all_constraints};
use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use pq_air::config::{test_config_gl, test_config_kb};
use pq_air::{AirSuite, PermutationAir, RoundKind};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

fn random_inputs<S: AirSuite>(n: usize, seed: u64) -> Vec<Vec<S::F>> {
    let mut rng = SmallRng::seed_from_u64(seed);
    (0..n)
        .map(|_| {
            (0..S::WIDTH)
                .map(|_| S::F::from_u64(rng.random::<u64>() % S::F::ORDER_U64))
                .collect()
        })
        .collect()
}

fn satisfied<S: AirSuite>(air: &PermutationAir<S>, trace: &RowMajorMatrix<S::F>) -> bool {
    check_all_constraints(air, trace, &[], None).is_ok()
}

/// The trace rows at which some constraint fails.
fn failing_rows<S: AirSuite>(
    air: &PermutationAir<S>,
    trace: &RowMajorMatrix<S::F>,
) -> BTreeSet<usize> {
    check_all_constraints(air, trace, &[], None)
        .failures
        .iter()
        .map(|f| f.row)
        .collect()
}

fn is_rpo<S: AirSuite>() -> bool {
    S::INITIAL_LAYER.is_none()
}

/// What the transition out of row `r` of a permutation is, for messages.
/// Paired (kb-rpo): an even row checks the pair of half-rounds of round
/// `r / 2` (the last pair with the folded concluding step), an odd row
/// copies the round output into the next round's row.
fn transition_name<S: AirSuite>(r: usize) -> String {
    if PermutationAir::<S>::paired() {
        let rpp = PermutationAir::<S>::rows_per_permutation();
        return match (r % 2, r + 2 == rpp) {
            (0, true) => format!("round {} pair check with the concluding step", r / 2),
            (0, false) => format!("round {} pair check", r / 2),
            _ => format!("round {} output copy", r / 2),
        };
    }
    match S::ROUND_KINDS.get(r) {
        Some(kind) => format!("{kind:?} round"),
        None if Some(r) == PermutationAir::<S>::concluding_row() => "concluding step".to_string(),
        None => "idle row".to_string(),
    }
}

/// The honest trace of `n` permutations satisfies the constraints, and the
/// permutation inputs and outputs read from it are the native ones.
fn honest_trace<S: AirSuite>(n: usize) {
    let inputs = random_inputs::<S>(n, 0x5eed ^ n as u64);
    let air = PermutationAir::<S>::new(n);
    let trace = air.generate_trace(&inputs);
    assert_eq!(trace.height(), air.height(), "{}", S::NAME);
    assert!(trace.height().is_power_of_two(), "{}", S::NAME);
    assert_eq!(
        trace.width(),
        <PermutationAir<S> as BaseAir<S::F>>::width(&air)
    );
    assert!(satisfied(&air, &trace), "{} with {n} permutations", S::NAME);
    for (p, x) in inputs.iter().enumerate() {
        let mut native = x.clone();
        S::permute(&mut native);
        assert_eq!(
            PermutationAir::<S>::outputs(&trace, p),
            native,
            "{} perm {p}",
            S::NAME
        );
        assert_eq!(
            &PermutationAir::<S>::inputs(&trace, p),
            x,
            "{} perm {p}",
            S::NAME
        );
    }
}

/// One row per round, idle rows up to a power of two, then the output row:
/// gl-p2 has 30 rounds (one idle row, 32), kb-p2 31 (32, none idle), gl-rpo
/// 14 half-rounds (one idle row, 16). kb-rpo is paired: its 16 half-rounds
/// are 8 rounds of two rows each, the concluding step folded into the last
/// pair (16 rows, none idle).
#[test]
fn rows_per_permutation() {
    assert_eq!(PermutationAir::<GlP2>::rows_per_permutation(), 32);
    assert_eq!(PermutationAir::<KbP2>::rows_per_permutation(), 32);
    assert_eq!(PermutationAir::<GlRpo>::rows_per_permutation(), 16);
    assert_eq!(PermutationAir::<KbRpo>::rows_per_permutation(), 16);
    assert_eq!(PermutationAir::<GlP2>::concluding_row(), None);
    assert_eq!(PermutationAir::<GlRpo>::concluding_row(), None);
    // kb-rpo's concluding step is folded into its last pair of rows.
    assert_eq!(PermutationAir::<KbRpo>::concluding_row(), None);
    assert!(PermutationAir::<KbRpo>::paired());
    assert!(!PermutationAir::<GlRpo>::paired() && !PermutationAir::<KbP2>::paired());
    assert_eq!(PermutationAir::<GlP2>::idle_rows(), 30..31);
    assert_eq!(PermutationAir::<KbP2>::idle_rows(), 31..31);
    assert_eq!(PermutationAir::<GlRpo>::idle_rows(), 14..15);
    assert!(PermutationAir::<KbRpo>::idle_rows().is_empty());
    // kb-p2 fills a power of two exactly: no padding row, so the last row is
    // an output row and the wrap-around transition to row 0 is exercised.
    assert_eq!(PermutationAir::<KbP2>::new(4).height(), 128);
    assert_eq!(PermutationAir::<GlP2>::new(3).height(), 128);
    assert_eq!(PermutationAir::<GlRpo>::new(3).height(), 64);
    assert_eq!(PermutationAir::<KbRpo>::new(3).height(), 64);
}

/// A periodic column's period must divide the trace height: every suite's
/// rows per permutation are a power of two, so every power-of-two height of
/// whole permutations is a multiple of it; the idle rows lie between the
/// last round (or a concluding row) and the output row; kb-rpo's paired
/// layout has none.
fn rows_per_permutation_is_power_of_two<S: AirSuite>() {
    let rpp = PermutationAir::<S>::rows_per_permutation();
    assert!(rpp.is_power_of_two(), "{}: {rpp}", S::NAME);
    if PermutationAir::<S>::paired() {
        assert_eq!(rpp, S::ROUND_KINDS.len(), "{}: two rows per round", S::NAME);
        assert!(PermutationAir::<S>::idle_rows().is_empty(), "{}", S::NAME);
    } else {
        let used = S::ROUND_KINDS.len() + usize::from(S::concluding_constants().is_some());
        assert_eq!(
            PermutationAir::<S>::idle_rows(),
            used..rpp - 1,
            "{}",
            S::NAME
        );
    }
    for n in [1, 3, 17] {
        assert!(PermutationAir::<S>::new(n).height().is_multiple_of(rpp));
    }
    for column in PermutationAir::<S>::periodic_table() {
        assert_eq!(
            column.len(),
            rpp,
            "{}: one period = one permutation",
            S::NAME
        );
    }
}

/// Changing any single cell of a middle-permutation row makes the constraints
/// fail: the first row of each round kind after row 0, the last round row,
/// a concluding row, the idle rows and the output row (kb-rpo's paired rows
/// among them). A flipped auxiliary (chain)
/// cell breaks its defining step and the next step that reads it, so this
/// test does not show that each chain step is constrained: a single dropped
/// step would still be caught by the next one. `adversarial_chain` checks
/// every chain step alone, `row_swap_fails` and `tail_swap_fails` the
/// transitions alone.
fn single_cell_flip_fails<S: AirSuite>() {
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    let trace = air.generate_trace(&random_inputs::<S>(n, 7));
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let rounds = S::ROUND_KINDS.len();
    let middle = rpp;
    let mut rows: BTreeSet<usize> = PermutationAir::<S>::selector_kinds()
        .iter()
        .map(|&kind| {
            (1..rounds)
                .find(|&r| S::ROUND_KINDS[r] == kind)
                .expect("a round of each kind after round 0")
        })
        .collect();
    rows.insert(rounds - 1);
    rows.extend(rounds..rpp);
    for row in rows.into_iter().map(|r| middle + r) {
        for col in 0..trace.width() {
            let mut bad = trace.clone();
            bad.values[row * trace.width() + col] += S::F::ONE;
            assert!(
                !satisfied(&air, &bad),
                "{}: cell (row {row}, column {col}) changed and still accepted",
                S::NAME
            );
        }
    }
}

/// Padding rows and the transition out of an output row are unconstrained
/// (so independent permutations can follow each other and the trace can wrap
/// around), but an output cannot be forged: changing the first round row of a
/// permutation only changes its input, and the output row stays tied to it.
fn boundaries<S: AirSuite>() {
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    let inputs = random_inputs::<S>(n, 11);
    let trace = air.generate_trace(&inputs);
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let w = trace.width();

    // Padding: whole permutations of the zero state (the round constants
    // and selectors are periodic, so padding rows are round rows too). Any
    // other permutation passes there (padding is a free permutation, tied to
    // no input), a bare state does not.
    let used = n * rpp;
    assert!(used < trace.height(), "{}: no padding row", S::NAME);
    let zero = vec![S::F::ZERO; S::WIDTH];
    for p in n..trace.height() / rpp {
        assert_eq!(PermutationAir::<S>::inputs(&trace, p), zero, "{}", S::NAME);
    }
    let other = air.generate_trace(&random_inputs::<S>(n, 12));
    let mut spliced = trace.clone();
    for row in used..trace.height() {
        let r = row % rpp;
        spliced.values[row * w..(row + 1) * w].copy_from_slice(&other.values[r * w..(r + 1) * w]);
    }
    assert!(
        satisfied(&air, &spliced),
        "{}: a padding permutation rejected",
        S::NAME
    );
    let mut bare = trace.clone();
    for row in used..trace.height() {
        bare.values[row * w..(row + 1) * w].copy_from_slice(&other.values[(rpp - 1) * w..rpp * w]);
    }
    assert!(
        !satisfied(&air, &bare),
        "{}: padding rows unconstrained",
        S::NAME
    );

    // The output row of permutation 0 is not tied to the input of
    // permutation 1: replacing permutation 1 by another honest one passes.
    let other = air.generate_trace(&random_inputs::<S>(n, 13));
    let mut swapped = trace.clone();
    swapped.values[rpp * w..2 * rpp * w].copy_from_slice(&other.values[rpp * w..2 * rpp * w]);
    assert!(
        satisfied(&air, &swapped),
        "{}: boundary constrained",
        S::NAME
    );

    // Forging an output: put another permutation's output in the output row
    // of permutation 1 (state cells only, auxiliary cells recomputed honestly
    // by copying the whole row) fails at the transition into it.
    let out_row = 2 * rpp - 1;
    let mut forged = trace.clone();
    forged.values[out_row * w..(out_row + 1) * w]
        .copy_from_slice(&other.values[(rpp - 1) * w..rpp * w]);
    assert!(
        !satisfied(&air, &forged),
        "{}: forged output accepted",
        S::NAME
    );
}

/// No preprocessed column (`no_round_constant_in_preprocessed`): the round
/// constants, one selector per round kind of the suite, (kb-rpo) the
/// concluding selector and (idle rows) the idle selector are periodic, one
/// period per permutation. On the concluding row the constants are the
/// concluding step's and only the concluding selector is set; on idle rows
/// only the idle selector; on the output row every cell is zero.
fn periodic_shape<S: AirSuite>() {
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    assert_eq!(PermutationAir::<S>::prep_width(), 0, "{}", S::NAME);
    assert_eq!(air.preprocessed_width(), 0, "{}", S::NAME);
    assert!(air.preprocessed_trace().is_none(), "{}", S::NAME);
    let kinds = PermutationAir::<S>::selector_kinds();
    let expected_kinds = if is_rpo::<S>() {
        vec![RoundKind::RpoForward, RoundKind::RpoInverse]
    } else {
        vec![RoundKind::Full, RoundKind::Partial]
    };
    assert_eq!(kinds, expected_kinds, "{}", S::NAME);
    if PermutationAir::<S>::paired() {
        return paired_periodic_shape::<S>(&air);
    }
    let concluding = S::concluding_constants();
    let idle = PermutationAir::<S>::idle_rows();
    let sel_count = kinds.len() + usize::from(concluding.is_some()) + usize::from(!idle.is_empty());
    let columns = PermutationAir::<S>::periodic_table();
    assert_eq!(columns.len(), S::WIDTH + sel_count, "{}", S::NAME);
    assert_eq!(air.num_periodic_columns(), columns.len(), "{}", S::NAME);
    assert_eq!(&*air.periodic_columns(), &columns[..], "{}", S::NAME);
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let rounds = S::ROUND_KINDS.len();
    for r in 0..rpp {
        let values: Vec<S::F> = columns.iter().map(|col| col[r]).collect();
        let (c, sel) = values.split_at(S::WIDTH);
        let mut expected = vec![S::F::ZERO; sel_count];
        if r < rounds {
            assert_eq!(c, S::round_constants(r), "{} row {r}", S::NAME);
            for (k, kind) in kinds.iter().enumerate() {
                expected[k] = S::F::from_bool(*kind == S::ROUND_KINDS[r]);
            }
        } else if Some(r) == PermutationAir::<S>::concluding_row() {
            assert_eq!(Some(c), concluding, "{} row {r}", S::NAME);
            expected[kinds.len()] = S::F::ONE;
        } else {
            assert!(c.iter().all(|v| v.is_zero()), "{} row {r}", S::NAME);
            if idle.contains(&r) {
                expected[sel_count - 1] = S::F::ONE;
            }
        }
        assert_eq!(sel, expected, "{} row {r}: selectors", S::NAME);
    }
}

/// The paired layout's periodic columns (kb-rpo): on even row `2k` the
/// constants of half-rounds `2k` (forward) and `2k + 1` (inverse) and the
/// `pair` selector (`pair_last` on the last pair); on odd rows zero
/// constants and the `odd` selector (`last` on the output row).
fn paired_periodic_shape<S: AirSuite>(air: &PermutationAir<S>) {
    let (w, rpp) = (S::WIDTH, PermutationAir::<S>::rows_per_permutation());
    assert_eq!(rpp, S::ROUND_KINDS.len(), "{}: two rows per round", S::NAME);
    let columns = PermutationAir::<S>::periodic_table();
    assert_eq!(columns.len(), 2 * w + 4, "{}", S::NAME);
    assert_eq!(air.num_periodic_columns(), columns.len(), "{}", S::NAME);
    assert_eq!(&*air.periodic_columns(), &columns[..], "{}", S::NAME);
    for r in 0..rpp {
        let values: Vec<S::F> = columns.iter().map(|col| col[r]).collect();
        let (c, sel) = values.split_at(2 * w);
        let last = rpp - 1;
        if r.is_multiple_of(2) {
            assert_eq!(&c[..w], S::round_constants(r), "{} row {r}", S::NAME);
            assert_eq!(&c[w..], S::round_constants(r + 1), "{} row {r}", S::NAME);
        } else {
            assert!(c.iter().all(|v| v.is_zero()), "{} row {r}", S::NAME);
        }
        let expected = [
            r.is_multiple_of(2) && r + 1 < last,
            r + 1 == last,
            r % 2 == 1 && r < last,
            r == last,
        ]
        .map(S::F::from_bool);
        assert_eq!(sel, expected, "{} row {r}: selectors", S::NAME);
    }
}

/// A trace computed with one changed round constant (as a prover holding
/// other constants would compute it: that round's S-box cells and the rest
/// of the permutation from them) is rejected at that round's row and nowhere
/// else: the constants are the verifier's periodic columns, not the
/// prover's. Every row with constants (each round, a concluding row; paired:
/// each even row, both halves), lanes 0 and `W − 1` of each half.
fn tampered_round_constant_row_rejected<S: AirSuite>() {
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    let inputs = random_inputs::<S>(n, 61);
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let w = PermutationAir::<S>::main_width();
    let honest = PermutationAir::<S>::row_constants();
    let rows = (0..rpp).filter(|&r| honest[r].iter().any(|c| !c.is_zero()));
    let lanes: Vec<usize> = (0..PermutationAir::<S>::constants_per_row() / S::WIDTH)
        .flat_map(|half| [half * S::WIDTH, (half + 1) * S::WIDTH - 1])
        .collect();
    let mut tested = 0;
    for r in rows {
        tested += 1;
        for &lane in &lanes {
            let mut constants = honest.clone();
            constants[r][lane] += S::F::ONE;
            let states = PermutationAir::<S>::row_states_with(&inputs[1], &constants);
            assert_ne!(
                states[rpp - 1],
                PermutationAir::<S>::row_states(&inputs[1])[rpp - 1],
                "{} row {r}, lane {lane}: another output",
                S::NAME
            );
            let mut trace = air.generate_trace(&inputs);
            PermutationAir::<S>::fill_rows_with(
                &mut trace.values[rpp * w..2 * rpp * w],
                &states,
                &constants,
            );
            assert_eq!(
                failing_rows(&air, &trace),
                BTreeSet::from([rpp + r]),
                "{}: constant of row {r} ({}), lane {lane}",
                S::NAME,
                transition_name::<S>(r)
            );
        }
    }
    let expected = if PermutationAir::<S>::paired() {
        S::ROUND_KINDS.len() / 2
    } else {
        S::ROUND_KINDS.len() + usize::from(S::concluding_constants().is_some())
    };
    assert_eq!(tested, expected, "{}: rows with constants", S::NAME);
}

/// kb-rpo's concluding constants `c_fin` (and `M⁻¹`) are literals of the
/// paired constraints, not periodic columns: a prover holding another
/// `c_fin` computes the middle permutation's output row as `M·t + c_fin'`
/// (its S-box block `t²` from its own round output `t`, every earlier row
/// honest). The AIR reads `t̃ = M⁻¹·(o − c_fin) ≠ t` there, so the last pair
/// check (row `rpp − 2`) and the output row's square (row `rpp − 1`) fail,
/// and nothing else; lanes 0 and `W − 1`.
fn tampered_concluding_constant_rejected() {
    type S = KbRpo;
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    let inputs = random_inputs::<S>(n, 63);
    let (rpp, mw, w) = (
        PermutationAir::<S>::rows_per_permutation(),
        PermutationAir::<S>::main_width(),
        S::WIDTH,
    );
    let c_fin = S::concluding_constants().expect("kb-rpo concludes");
    let honest = PermutationAir::<S>::row_states(&inputs[1]);
    // The last round's output t = M⁻¹·(o − c_fin), from the honest output o.
    let t: Vec<_> = {
        let m_inv = S::concluding_inverse().expect("kb-rpo concludes");
        let x: Vec<_> = honest[rpp - 1]
            .iter()
            .zip(c_fin)
            .map(|(&o, &c)| o - c)
            .collect();
        m_inv
            .chunks_exact(w)
            .map(|row| row.iter().zip(&x).map(|(&m, &x)| m * x).sum())
            .collect()
    };
    for lane in [0, w - 1] {
        let mut out = t.clone();
        S::linear_layer(RoundKind::RpoForward, &mut out);
        for (i, (o, &c)) in out.iter_mut().zip(c_fin).enumerate() {
            *o += c + if i == lane {
                <S as Suite>::F::ONE
            } else {
                <S as Suite>::F::ZERO
            };
        }
        assert_ne!(out, honest[rpp - 1], "lane {lane}: another output");
        let mut trace = air.generate_trace(&inputs);
        let base = (2 * rpp - 1) * mw;
        trace.values[base..base + w].copy_from_slice(&out);
        for (a, t) in trace.values[base + w..base + 2 * w].iter_mut().zip(&t) {
            *a = t.square();
        }
        assert_eq!(
            failing_rows(&air, &trace),
            BTreeSet::from([2 * rpp - 2, 2 * rpp - 1]),
            "kb-rpo: c_fin changed on lane {lane}"
        );
    }
}

#[test]
fn kb_rpo_tampered_concluding_constant_rejected() {
    tampered_concluding_constant_rejected();
}

/// The trace of `n = 3` permutations whose middle one is computed with round
/// 1's constant on lane 0 changed (on the row that checks round 1).
fn tampered_constant_trace<S: AirSuite>() -> (PermutationAir<S>, RowMajorMatrix<S::F>) {
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    let inputs = random_inputs::<S>(n, 62);
    let (rpp, w) = (
        PermutationAir::<S>::rows_per_permutation(),
        PermutationAir::<S>::main_width(),
    );
    let mut constants = PermutationAir::<S>::row_constants();
    let (row, _) = PermutationAir::<S>::half_round_rows(1);
    // Paired: round 1 is the inverse half of row 0, its constants after W.
    let lane = if PermutationAir::<S>::paired() {
        S::WIDTH
    } else {
        0
    };
    constants[row][lane] += S::F::ONE;
    let states = PermutationAir::<S>::row_states_with(&inputs[1], &constants);
    let mut trace = air.generate_trace(&inputs);
    PermutationAir::<S>::fill_rows_with(
        &mut trace.values[rpp * w..2 * rpp * w],
        &states,
        &constants,
    );
    (air, trace)
}

/// Plonky3's symbolic evaluation reports degree 3.
fn max_degree<S: AirSuite>() {
    let air = PermutationAir::<S>::new(3);
    let degree =
        get_max_constraint_degree::<S::F, _>(&air, AirLayout::from_air(&air), air.height());
    assert!(degree <= 3, "{}: constraint degree {degree}", S::NAME);
    assert_eq!(degree, 3, "{}", S::NAME);
}

/// Proves `trace` and verifies the proof; `Err` if the prover panics (its
/// debug constraint check) or the verifier rejects.
macro_rules! prove_verify {
    ($config:expr, $air:expr, $trace:expr) => {{
        let config = $config;
        let air = $air;
        let trace = $trace;
        let degree_bits = trace.height().trailing_zeros() as usize;
        // The verifier key comes from the AIR alone (its periodic columns;
        // no preprocessed trace), never from the prover's trace (as in
        // `pq_air::costs`).
        let preprocessed =
            setup_preprocessed(&config, air, degree_bits).expect("preprocessing commitment");
        assert!(preprocessed.is_none(), "no preprocessed column");
        catch_unwind(AssertUnwindSafe(|| {
            prove_with_preprocessed(&config, air, trace, &[], None)
        }))
        .map_err(|_| "prover panicked".to_string())
        .and_then(|proof| proof.map_err(|e| format!("prover: {e:?}")))
        .and_then(|proof| {
            verify_with_preprocessed(&config, air, &proof, &[], None)
                .map_err(|e| format!("verifier: {e:?}"))
        })
    }};
}

/// Tampered traces, each with the first replaced row index (within the
/// permutation).
type Swapped<F> = Vec<(usize, RowMajorMatrix<F>)>;

/// The traces of `n = 3` permutations where the middle permutation's row `r`
/// (`tail = false`) or rows `r..` (`tail = true`) are replaced by the same
/// rows of another honest trace, for every `r` in `1..rows_per_permutation()`
/// (round rows, a concluding row, the idle rows and the output row; kb-rpo:
/// both rows of every pair).
fn swapped_traces<S: AirSuite>(tail: bool) -> (PermutationAir<S>, Swapped<S::F>) {
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    let trace = air.generate_trace(&random_inputs::<S>(n, 7));
    let other = air.generate_trace(&random_inputs::<S>(n, 8));
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let w = trace.width();
    let swapped = (1..rpp)
        .map(|r| {
            let (start, end) = (rpp + r, if tail { 2 * rpp } else { rpp + r + 1 });
            let mut bad = trace.clone();
            bad.values[start * w..end * w].copy_from_slice(&other.values[start * w..end * w]);
            (r, bad)
        })
        .collect();
    (air, swapped)
}

/// A consistent whole row replaced at any row `1..rows_per_permutation()` of
/// a permutation (round rows, a concluding row, the idle rows, the output
/// row; kb-rpo: both rows of every pair) is caught.
fn row_swap_fails<S: AirSuite>() {
    let (air, traces) = swapped_traces::<S>(false);
    assert_eq!(
        traces.len(),
        PermutationAir::<S>::rows_per_permutation() - 1
    );
    for (r, bad) in &traces {
        assert!(
            !satisfied(&air, bad),
            "{}: row {r} of a permutation replaced and still accepted",
            S::NAME
        );
    }
}

/// The tail `r..` of a permutation replaced by another honest permutation's
/// tail is caught by the transition into row `r` alone: the only failing row
/// is `r − 1`. Every transition class (each round kind, a concluding step,
/// an idle row; kb-rpo: the pair check and the odd-row copy, the last pair
/// with the folded concluding step) is so exercised on its own: an AIR that
/// dropped one would accept.
fn tail_swap_fails<S: AirSuite>() {
    let (air, traces) = swapped_traces::<S>(true);
    let rpp = PermutationAir::<S>::rows_per_permutation();
    for (r, bad) in &traces {
        assert_eq!(
            failing_rows(&air, bad),
            BTreeSet::from([rpp + r - 1]),
            "{}: tail from row {r} replaced (transition from a {})",
            S::NAME,
            transition_name::<S>(r - 1)
        );
    }
}

/// A trace whose output row of the middle permutation is another honest
/// trace's (consistent auxiliary cells: a forged output, not a corrupted row)
/// yields no accepted proof: in a debug build the prover's constraint check
/// panics, in a release build the verifier rejects.
fn forged_output<S: AirSuite>(seed: u64) -> (PermutationAir<S>, RowMajorMatrix<S::F>) {
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    let mut trace = air.generate_trace(&random_inputs::<S>(n, seed));
    let other = air.generate_trace(&random_inputs::<S>(n, seed + 100));
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let w = trace.width();
    let out = 2 * rpp - 1;
    trace.values[out * w..(out + 1) * w].copy_from_slice(&other.values[out * w..(out + 1) * w]);
    assert_ne!(
        PermutationAir::<S>::outputs(&trace, 1),
        PermutationAir::<S>::outputs(&air.generate_trace(&random_inputs::<S>(n, seed)), 1)
    );
    (air, trace)
}

/// Poseidon2: the input map inverts the initial layer, `M · E(e_j) = e_j` for
/// every unit vector. RPO has no initial layer: row 0 holds the input.
fn initial_layer<S: AirSuite>() {
    let Some(m) = PermutationAir::<S>::inverse_initial_layer() else {
        assert!(is_rpo::<S>(), "{}", S::NAME);
        return;
    };
    assert_eq!(m.len(), S::WIDTH);
    for j in 0..S::WIDTH {
        let mut e = vec![S::F::ZERO; S::WIDTH];
        e[j] = S::F::ONE;
        let unit = e.clone();
        S::linear_layer(RoundKind::Full, &mut e);
        let back: Vec<S::F> = m
            .iter()
            .map(|row| row.iter().zip(&e).map(|(&a, &x)| a * x).sum())
            .collect();
        assert_eq!(back, unit, "{} unit vector {j}", S::NAME);
    }
}

/// The tests every suite runs, in a module named after the suite.
macro_rules! suite_tests {
    ($module:ident, $suite:ty, $config:expr) => {
        mod $module {
            use super::*;

            type S = $suite;

            #[test]
            fn honest_trace() {
                for n in [1, 3, 17] {
                    super::honest_trace::<S>(n);
                }
            }

            #[test]
            fn prove_verify() {
                for n in [1, 3, 17] {
                    let air = PermutationAir::<S>::new(n);
                    let trace = air.generate_trace(&random_inputs::<S>(n, 21));
                    prove_verify!($config, &air, trace)
                        .unwrap_or_else(|e| panic!("honest {} proof: {e}", S::NAME));
                }
            }

            #[test]
            fn single_cell_flip_fails() {
                super::single_cell_flip_fails::<S>();
            }

            #[test]
            fn boundaries() {
                super::boundaries::<S>();
            }

            #[test]
            fn rows_per_permutation_is_power_of_two() {
                super::rows_per_permutation_is_power_of_two::<S>();
            }

            #[test]
            fn no_round_constant_in_preprocessed() {
                super::periodic_shape::<S>();
            }

            #[test]
            fn tampered_round_constant_row_rejected() {
                super::tampered_round_constant_row_rejected::<S>();
            }

            /// No accepted proof of a trace computed with another round
            /// constant (debug: the prover panics; release: the verifier
            /// rejects).
            #[test]
            fn tampered_round_constant_not_proven() {
                let (air, trace) = tampered_constant_trace::<S>();
                let result = prove_verify!($config, &air, trace);
                assert!(result.is_err(), "{}: constant changed and accepted", S::NAME);
                #[cfg(not(debug_assertions))]
                assert!(
                    matches!(&result, Err(e) if e.starts_with("verifier")),
                    "{}: expected a verifier rejection, got {result:?}",
                    S::NAME
                );
            }

            #[test]
            fn max_degree() {
                super::max_degree::<S>();
            }

            #[test]
            fn row_swap_fails() {
                super::row_swap_fails::<S>();
            }

            #[test]
            fn tail_swap_fails() {
                super::tail_swap_fails::<S>();
            }

            #[test]
            fn adversarial_chain() {
                super::adversarial_chain::<S>();
            }

            #[test]
            fn initial_layer() {
                super::initial_layer::<S>();
            }

            /// No accepted proof of a forged output (debug: the prover
            /// panics; release: the verifier rejects).
            #[test]
            fn forged_output_not_proven() {
                let (air, trace) = forged_output::<S>(23);
                let result = prove_verify!($config, &air, trace);
                assert!(result.is_err(), "{}: forged output accepted", S::NAME);
                #[cfg(not(debug_assertions))]
                assert!(
                    matches!(&result, Err(e) if e.starts_with("verifier")),
                    "{}: expected a verifier rejection, got {result:?}",
                    S::NAME
                );
            }

            /// Release builds only (the debug prover panics on its own
            /// constraint check first): the prover produces a proof of a
            /// row-swapped trace and the verifier rejects it, for every
            /// replaced row.
            #[cfg(not(debug_assertions))]
            #[test]
            fn row_swap_not_verified() {
                let (air, traces) = swapped_traces::<S>(false);
                for (r, bad) in traces {
                    let result = prove_verify!($config, &air, bad);
                    assert!(
                        matches!(&result, Err(e) if e.starts_with("verifier")),
                        "{} row {r}: {result:?}",
                        S::NAME
                    );
                }
            }
        }
    };
}

suite_tests!(gl_p2, GlP2, test_config_gl());
suite_tests!(kb_p2, KbP2, test_config_kb());
suite_tests!(gl_rpo, GlRpo, test_config_gl());
suite_tests!(kb_rpo, KbRpo, test_config_kb());

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn alpha_coprime<S: AirSuite>() -> bool {
    gcd(S::ALPHA, S::F::ORDER_U64 - 1) == 1
}

/// `x ↦ x^α` is a bijection of each field, `gcd(α, p − 1) = 1`: the RPO
/// inverse S-box output `y` with `y^α = x` is unique (review focus 3).
#[test]
fn alpha_is_invertible() {
    assert!(alpha_coprime::<GlRpo>());
    assert!(alpha_coprime::<KbRpo>());
    assert!(alpha_coprime::<GlP2>());
    assert!(alpha_coprime::<KbP2>());
}

/// RPO inverse S-box (review focus 3): replacing an inverse half-round's
/// output `y` (the next row's state) by `y + 1` on one lane — every other
/// cell recomputed honestly, the auxiliary cells from the row states and the
/// rest of the permutation from the changed state — fails at that inverse
/// row and nowhere else, since `(y + 1)^α ≠ y^α`. The same construction with
/// `y` unchanged passes.
fn inverse_sbox_root_unique<S: AirSuite>() {
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    let inputs = random_inputs::<S>(n, 41);
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let w = PermutationAir::<S>::main_width();
    let states = PermutationAir::<S>::row_states(&inputs[1]);
    assert_eq!(states.len(), rpp, "{}", S::NAME);
    let inverse_rows: Vec<usize> = (0..S::ROUND_KINDS.len())
        .filter(|&r| S::ROUND_KINDS[r] == RoundKind::RpoInverse)
        .collect();
    assert_eq!(inverse_rows.len(), S::ROUND_KINDS.len() / 2, "{}", S::NAME);
    for &r in &inverse_rows {
        // The row checking half-round r and the row holding its output
        // (paired: the pair's even and odd rows; on the last pair the odd row
        // holds the permutation output, from which the AIR reads y back).
        let (check, out) = PermutationAir::<S>::half_round_rows(r);
        let out = out.expect("an inverse half-round's output is a row state");
        for lane in [0, S::WIDTH - 1] {
            for delta in [S::F::ZERO, S::F::ONE] {
                let mut st = states.clone();
                st[out][lane] += delta;
                for k in out..rpp - 1 {
                    let mut next = st[k].clone();
                    PermutationAir::<S>::next_state(k, &mut next);
                    st[k + 1] = next;
                }
                let mut trace = air.generate_trace(&inputs);
                PermutationAir::<S>::fill_rows_from_states(
                    &mut trace.values[rpp * w..2 * rpp * w],
                    &st,
                );
                let failing = failing_rows(&air, &trace);
                if delta == S::F::ZERO {
                    assert!(failing.is_empty(), "{}: honest rebuild fails", S::NAME);
                } else {
                    assert_eq!(
                        failing,
                        BTreeSet::from([rpp + check]),
                        "{}: inverse half-round {r}, lane {lane}: y + 1 not caught (only) there",
                        S::NAME
                    );
                }
            }
        }
    }
}

#[test]
fn inverse_sbox_root_unique_gl_rpo() {
    inverse_sbox_root_unique::<GlRpo>();
}

#[test]
fn inverse_sbox_root_unique_kb_rpo() {
    inverse_sbox_root_unique::<KbRpo>();
}

/// The checks of the S-box steps of lane 0 of a row whose state is `state`
/// and whose next state is `next`, given that lane's auxiliary cells, in the
/// order of the AIR's constraints (module documentation of `permutation.rs`):
/// - Poseidon2, `u = s + c`: `α = 3`: `[y = u³]`; `α = 7`: `[x3 = u³, y = x3²·u]`.
/// - RPO, `u = M·s + c`, `(v, w) = (u, next)` forward, `(next, u)` inverse:
///   `α = 3`: `[p₂ = v², w = p₂·v]`; `α = 7`:
///   `[p₂ = v², p₃ = p₂·v, p₆ = p₃², w = p₆·v]`.
fn chain_steps<S: AirSuite>(
    round: usize,
    state: &[S::F],
    next: &[S::F],
    cells: &[S::F],
) -> Vec<bool> {
    let c = S::round_constants(round);
    if !is_rpo::<S>() {
        let u = state[0] + c[0];
        return match S::ALPHA {
            3 => vec![cells[0] == u.cube()],
            _ => vec![cells[0] == u.cube(), cells[1] == cells[0].square() * u],
        };
    }
    let u = rpo_u::<S>(round, state);
    let (v, w) = match S::ROUND_KINDS[round] {
        RoundKind::RpoForward => (u, next[0]),
        _ => (next[0], u),
    };
    match S::ALPHA {
        3 => vec![cells[0] == v.square(), w == cells[0] * v],
        _ => vec![
            cells[0] == v.square(),
            cells[1] == cells[0] * v,
            cells[2] == cells[1].square(),
            w == cells[2] * v,
        ],
    }
}

/// Lane 0 of RPO's `u = M·s + c` for round `round`.
fn rpo_u<S: AirSuite>(round: usize, state: &[S::F]) -> S::F {
    let mut u = state.to_vec();
    S::linear_layer(RoundKind::RpoForward, &mut u);
    u[0] + S::round_constants(round)[0]
}

/// A malicious prover's lane 0 of round `round`, which breaks S-box step `j`
/// only: the lane's auxiliary cells and the next state, chosen so that every
/// other step and the round's linear part hold. A free cell (the honest
/// value + 1) is picked and the rest, including the next state, solved from
/// it. The cells before the broken step are honest in a Poseidon2 or RPO
/// forward round; in an inverse round, whose `v` is the forged next state,
/// they are consistent with that forged `v`, not honest.
fn forged_round<S: AirSuite>(round: usize, j: usize, state: &[S::F]) -> (Vec<S::F>, Vec<S::F>) {
    let one = S::F::ONE;
    let mut next = state.to_vec();
    PermutationAir::<S>::next_state(round, &mut next);
    let y = next[0];
    if !is_rpo::<S>() {
        // Poseidon2: y₀ is forged, then the next state is the round's linear
        // layer of (y₀, …) exactly as the AIR's transition reads it.
        let c = S::round_constants(round);
        let u: Vec<S::F> = state.iter().zip(c).map(|(&s, &c)| s + c).collect();
        let cells = match (S::ALPHA, j) {
            (3, _) => vec![u[0].cube() + one],
            (_, 0) => {
                let x3 = u[0].cube() + one;
                vec![x3, x3.square() * u[0]]
            }
            _ => {
                let x3 = u[0].cube();
                vec![x3, x3.square() * u[0] + one]
            }
        };
        let kind = S::ROUND_KINDS[round];
        let mut image: Vec<S::F> = match kind {
            RoundKind::Full => u.iter().map(|&u| u.exp_u64(S::ALPHA)).collect(),
            _ => u.clone(),
        };
        image[0] = *cells.last().expect("a y cell");
        S::linear_layer(kind, &mut image);
        return (cells, image);
    }
    let u = rpo_u::<S>(round, state);
    let chain = |v: S::F| match S::ALPHA {
        3 => vec![v.square()],
        _ => vec![v.square(), v.cube(), v.cube().square()],
    };
    let last = chain(one).len();
    let (cells, forged) = match S::ROUND_KINDS[round] {
        // v = u is fixed; the next state w is free: the cells from step j on
        // follow from the free cell j, and w = last·u.
        RoundKind::RpoForward => {
            if j == last {
                (chain(u), y + one)
            } else {
                let mut cells = chain(u);
                cells[j] += one;
                for i in j + 1..last {
                    cells[i] = if i == 1 {
                        cells[0] * u
                    } else {
                        cells[1].square()
                    };
                }
                let w = cells[last - 1] * u;
                (cells, w)
            }
        }
        // w = u is fixed; the next state v is free and solved from the last
        // cell, v = u / last; the cells after the free one follow from it
        // without v (p₆ = p₃²), those before it from v.
        _ => match (S::ALPHA, j) {
            (3, 0) => {
                let p2 = y.square() + one;
                (vec![p2], u * p2.inverse())
            }
            (3, _) => {
                let v = y + one;
                (chain(v), v)
            }
            (_, 0 | 1) => {
                let p3 = y.cube() + one;
                let p6 = p3.square();
                let v = u * p6.inverse();
                let p2 = if j == 0 { p3 * v.inverse() } else { v.square() };
                (vec![p2, p3, p6], v)
            }
            (_, 2) => {
                let p6 = y.cube().square() + one;
                let v = u * p6.inverse();
                (vec![v.square(), v.cube(), p6], v)
            }
            _ => {
                let v = y + one;
                (chain(v), v)
            }
        },
    };
    next[0] = forged;
    (cells, next)
}

/// Every S-box step of every round kind is constrained on its own: for every
/// round of the middle permutation and every step `j`, lane 0 is forged by
/// [`forged_round`] so that step `j` alone fails — the rest of the
/// permutation recomputed honestly from the forged next state — and the AIR
/// rejects at that row and nowhere else. A dropped step would accept a forged
/// round output.
fn adversarial_chain<S: AirSuite>() {
    if PermutationAir::<S>::paired() {
        return adversarial_pairs::<S>();
    }
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    let inputs = random_inputs::<S>(n, 51);
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let (w, lanes) = (PermutationAir::<S>::main_width(), S::WIDTH);
    let states = PermutationAir::<S>::row_states(&inputs[1]);
    let aux = PermutationAir::<S>::sbox_columns_per_lane();
    let steps = aux + usize::from(is_rpo::<S>());
    for round in 0..S::ROUND_KINDS.len() {
        for j in 0..steps {
            let (cells, next) = forged_round::<S>(round, j, &states[round]);
            assert_eq!(cells.len(), aux);
            let holds = chain_steps::<S>(round, &states[round], &next, &cells);
            let expected: Vec<bool> = (0..steps).map(|i| i != j).collect();
            assert_eq!(
                holds,
                expected,
                "{} round {round}: forgery breaks step {j} only",
                S::NAME
            );
            assert_ne!(
                next,
                states[round + 1],
                "{} round {round}: a forged output",
                S::NAME
            );

            let mut st = states.clone();
            st[round + 1] = next;
            for k in round + 1..rpp - 1 {
                let mut next = st[k].clone();
                PermutationAir::<S>::next_state(k, &mut next);
                st[k + 1] = next;
            }
            let mut trace = air.generate_trace(&inputs);
            PermutationAir::<S>::fill_rows_from_states(
                &mut trace.values[rpp * w..2 * rpp * w],
                &st,
            );
            let row = rpp + round;
            for (k, &cell) in cells.iter().enumerate() {
                trace.values[row * w + lanes + k * lanes] = cell;
            }
            assert_eq!(
                failing_rows(&air, &trace),
                BTreeSet::from([row]),
                "{}: round {round} ({:?}), S-box step {j} broken alone",
                S::NAME,
                S::ROUND_KINDS[round]
            );
        }
    }
}

/// `y` with `y^α = x` (`gcd(α, p − 1) = 1`).
fn sbox_root<S: AirSuite>(x: S::F) -> S::F {
    let n = i128::from(S::F::ORDER_U64 - 1);
    let (mut r0, mut r1, mut t0, mut t1) = (n, i128::from(S::ALPHA), 0i128, 1i128);
    while r1 != 0 {
        let q = r0 / r1;
        (r0, r1) = (r1, r0 - q * r1);
        (t0, t1) = (t1, t0 - q * t1);
    }
    x.exp_u64(t0.rem_euclid(n) as u64)
}

/// The paired layout (kb-rpo): every S-box step of every round is
/// constrained on its own. A round `k` is checked on rows `e = 2k` (`s = x`,
/// `A = u²`, `u = M·x + c_fwd`) and `o = 2k + 1` (`s` the round output `t`,
/// or on the last pair the permutation output `o = M·t + c_fin`; `A = t²`),
/// with the pair check `A_o·t = w`, `w = M·(A_e ⊙ u) + c_inv`. For each
/// step a prover forges lane 0 so that that step alone fails — the even
/// square (`A_e,0 = u₀² + 1`, the round output recomputed from it), the pair
/// check (`t₀ + 1`, its square honest), the odd square (`A_o,0 = t₀² + 1`,
/// `t₀ = w₀ / A_o,0`) — the rest of the permutation recomputed honestly, and
/// the AIR rejects at that step's row (`e`, `e`, `o`) and nowhere else.
fn adversarial_pairs<S: AirSuite>() {
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    let inputs = random_inputs::<S>(n, 52);
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let (mw, w) = (PermutationAir::<S>::main_width(), S::WIDTH);
    let states = PermutationAir::<S>::row_states(&inputs[1]);
    let conclude = |t: &[S::F]| -> Vec<S::F> {
        let mut o = t.to_vec();
        if let Some(c_fin) = S::concluding_constants() {
            S::linear_layer(RoundKind::RpoForward, &mut o);
            o.iter_mut().zip(c_fin).for_each(|(o, c)| *o += *c);
        }
        o
    };
    for k in 0..rpp / 2 {
        let (e, o) = (2 * k, 2 * k + 1);
        let last = o + 1 == rpp;
        let mut u = states[e].clone();
        S::linear_layer(RoundKind::RpoForward, &mut u);
        u.iter_mut()
            .zip(S::round_constants(e))
            .for_each(|(u, c)| *u += *c);
        let w_of = |a: &[S::F]| -> Vec<S::F> {
            let mut x: Vec<S::F> = a.iter().zip(&u).map(|(&a, &u)| a * u).collect();
            S::linear_layer(RoundKind::RpoForward, &mut x);
            x.iter_mut()
                .zip(S::round_constants(o))
                .for_each(|(x, c)| *x += *c);
            x
        };
        let a_even: Vec<S::F> = u.iter().map(|u| u.square()).collect();
        let t: Vec<S::F> = w_of(&a_even).into_iter().map(sbox_root::<S>).collect();
        assert_eq!(
            if last { conclude(&t) } else { t.clone() },
            states[o],
            "{} round {k}: the honest pair",
            S::NAME
        );
        for step in 0..3 {
            let (mut a_e, mut t_f, mut a_o0) = (a_even.clone(), t.clone(), None);
            match step {
                0 => {
                    a_e[0] += S::F::ONE;
                    t_f = w_of(&a_e).into_iter().map(sbox_root::<S>).collect();
                }
                1 => t_f[0] += S::F::ONE,
                _ => {
                    let a = t[0].square() + S::F::ONE;
                    t_f[0] = w_of(&a_e)[0] * a.inverse();
                    a_o0 = Some(a);
                }
            }
            let s_o = if last { conclude(&t_f) } else { t_f.clone() };
            assert_ne!(s_o, states[o], "{} round {k}: a forged output", S::NAME);
            let mut st = states.clone();
            st[o] = s_o;
            for r in o..rpp - 1 {
                let mut next = st[r].clone();
                PermutationAir::<S>::next_state(r, &mut next);
                st[r + 1] = next;
            }
            let mut trace = air.generate_trace(&inputs);
            PermutationAir::<S>::fill_rows_from_states(
                &mut trace.values[rpp * mw..2 * rpp * mw],
                &st,
            );
            trace.values[(rpp + e) * mw + w] = a_e[0];
            if let Some(a) = a_o0 {
                trace.values[(rpp + o) * mw + w] = a;
            }
            let row = rpp + if step == 2 { o } else { e };
            assert_eq!(
                failing_rows(&air, &trace),
                BTreeSet::from([row]),
                "{}: round {k}, step {step} broken alone",
                S::NAME
            );
        }
    }
}

#[test]
#[should_panic(expected = "at least one permutation")]
fn no_permutation_rejected() {
    let _ = PermutationAir::<GlP2>::new(0);
}

/// The trace height of every cross-suite instance.
const CROSS_HEIGHT: usize = 64;

/// The fewest permutations of `S` whose trace has `height` rows.
fn perms_for_height<S: AirSuite>(height: usize) -> usize {
    let rpp = PermutationAir::<S>::rows_per_permutation();
    (1..=height / rpp)
        .find(|&n| (n * rpp).next_power_of_two() == height)
        .expect("a number of permutations of that height")
}

/// Cross-suite mix (review focus 5): an honest trace of suite `A`, its values
/// read as integers in `B`'s field (unchanged when the fields are equal), is
/// rejected by an instance of `B` of the same height, whose periodic columns
/// hold `B`'s constants and selectors. Where the main widths match the
/// constraints fail; where they differ the constraint check refuses the trace
/// (`eval_rows` asserts the width). A trace in another field cannot reach a
/// real prover or verifier: the field is part of the configuration's type.
fn cross_suite_trace_rejected<A: AirSuite, B: AirSuite>() {
    let air_a = PermutationAir::<A>::new(perms_for_height::<A>(CROSS_HEIGHT));
    let trace_a = air_a.generate_trace(&random_inputs::<A>(air_a.num_perms, 31));
    let values = trace_a
        .values
        .iter()
        .map(|v| B::F::from_u64(v.as_canonical_u64()))
        .collect();
    let trace = RowMajorMatrix::new(values, trace_a.width());
    let air_b = PermutationAir::<B>::new(perms_for_height::<B>(CROSS_HEIGHT));
    assert_eq!(air_b.height(), trace.height());
    if trace.width() == PermutationAir::<B>::main_width() {
        assert!(
            !satisfied(&air_b, &trace),
            "{} trace accepted by a {} instance",
            A::NAME,
            B::NAME
        );
    } else {
        let check = catch_unwind(AssertUnwindSafe(|| satisfied(&air_b, &trace)));
        let message = match &check {
            Ok(accepted) => format!("no panic (accepted: {accepted})"),
            Err(payload) => payload
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_default(),
        };
        assert!(
            message.contains("permutation columns"),
            "{} trace (width {}) on a {} instance (width {}): expected the width \
             assertion of eval_rows, got: {message}",
            A::NAME,
            trace.width(),
            B::NAME,
            PermutationAir::<B>::main_width()
        );
    }
}

#[test]
fn cross_suite_traces_rejected() {
    cross_suite_trace_rejected::<GlP2, GlRpo>();
    cross_suite_trace_rejected::<GlP2, KbP2>();
    cross_suite_trace_rejected::<GlP2, KbRpo>();
    cross_suite_trace_rejected::<GlRpo, GlP2>();
    cross_suite_trace_rejected::<GlRpo, KbP2>();
    cross_suite_trace_rejected::<GlRpo, KbRpo>();
    cross_suite_trace_rejected::<KbP2, GlP2>();
    cross_suite_trace_rejected::<KbP2, GlRpo>();
    cross_suite_trace_rejected::<KbP2, KbRpo>();
    cross_suite_trace_rejected::<KbRpo, GlP2>();
    cross_suite_trace_rejected::<KbRpo, GlRpo>();
    cross_suite_trace_rejected::<KbRpo, KbP2>();
}

/// An honest proof of suite `$a`'s instance does not verify against suite
/// `$b`'s instance (same field, same height).
macro_rules! cross_suite_proof_rejected {
    ($config:expr, $a:ty, $b:ty) => {{
        let config = $config;
        let air_a = PermutationAir::<$a>::new(perms_for_height::<$a>(CROSS_HEIGHT));
        let air_b = PermutationAir::<$b>::new(perms_for_height::<$b>(CROSS_HEIGHT));
        let trace = air_a.generate_trace(&random_inputs::<$a>(air_a.num_perms, 32));
        let degree_bits = CROSS_HEIGHT.trailing_zeros() as usize;
        // Neither instance has a preprocessed trace: each verifier evaluates
        // its own periodic constants and selectors.
        let pre_a = setup_preprocessed(&config, &air_a, degree_bits).expect("preprocessing");
        let pre_b = setup_preprocessed(&config, &air_b, degree_bits).expect("preprocessing");
        assert!(pre_a.is_none() && pre_b.is_none(), "no preprocessed column");
        let proof =
            prove_with_preprocessed(&config, &air_a, trace, &[], None).expect("honest proof");
        let result = catch_unwind(AssertUnwindSafe(|| {
            verify_with_preprocessed(&config, &air_b, &proof, &[], None)
        }));
        assert!(
            !matches!(result, Ok(Ok(()))),
            "{} proof verified by a {} instance",
            <$a as Suite>::NAME,
            <$b as Suite>::NAME
        );
        result
    }};
}

#[test]
fn cross_suite_proofs_rejected() {
    let results = [
        format!(
            "{:?}",
            cross_suite_proof_rejected!(test_config_gl(), GlP2, GlRpo)
        ),
        format!(
            "{:?}",
            cross_suite_proof_rejected!(test_config_gl(), GlRpo, GlP2)
        ),
        format!(
            "{:?}",
            cross_suite_proof_rejected!(test_config_kb(), KbP2, KbRpo)
        ),
        format!(
            "{:?}",
            cross_suite_proof_rejected!(test_config_kb(), KbRpo, KbP2)
        ),
    ];
    // A verifier error, not a verifier panic.
    for result in results {
        println!("{result}");
        assert!(result.starts_with("Ok(Err("), "{result}");
    }
}
