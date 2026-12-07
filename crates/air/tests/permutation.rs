//! Tests of the round-per-row permutation AIR on the four suites (gl-p2,
//! kb-p2, gl-rpo, kb-rpo): the honest trace satisfies every constraint and
//! its outputs equal the native permutation, it proves and verifies, a single
//! changed cell is caught, a whole row replaced by a consistent one is caught,
//! and the transition into every row is the one that catches a replaced tail
//! (every round kind and kb-rpo's concluding step), padding and the
//! wrap-around row are unconstrained without letting an output be forged, the
//! RPO inverse S-box admits one root only, a trace of one suite is rejected by
//! the instance of another, and the constraint degree is at most 3.

use std::collections::BTreeSet;
use std::panic::{AssertUnwindSafe, catch_unwind};

use p3_air::symbolic::AirLayout;
use p3_air::symbolic::get_max_constraint_degree;
use p3_air::{BaseAir, check_all_constraints};
use p3_field::{PrimeCharacteristicRing, PrimeField64};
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
fn transition_name<S: AirSuite>(r: usize) -> String {
    match S::ROUND_KINDS.get(r) {
        Some(kind) => format!("{kind:?} round"),
        None => "concluding step".to_string(),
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

/// One row per round, kb-rpo's concluding row, then the output row: gl-p2
/// has 30 rounds, kb-p2 31, gl-rpo 14 half-rounds, kb-rpo 16 half-rounds and
/// the concluding step.
#[test]
fn rows_per_permutation() {
    assert_eq!(PermutationAir::<GlP2>::rows_per_permutation(), 31);
    assert_eq!(PermutationAir::<KbP2>::rows_per_permutation(), 32);
    assert_eq!(PermutationAir::<GlRpo>::rows_per_permutation(), 15);
    assert_eq!(PermutationAir::<KbRpo>::rows_per_permutation(), 18);
    assert_eq!(PermutationAir::<GlP2>::concluding_row(), None);
    assert_eq!(PermutationAir::<GlRpo>::concluding_row(), None);
    assert_eq!(PermutationAir::<KbRpo>::concluding_row(), Some(16));
    // kb-p2 fills a power of two exactly: no padding row, so the last row is
    // an output row and the wrap-around transition to row 0 is exercised.
    assert_eq!(PermutationAir::<KbP2>::new(4).height(), 128);
    assert_eq!(PermutationAir::<GlP2>::new(3).height(), 128);
    assert_eq!(PermutationAir::<GlRpo>::new(3).height(), 64);
    assert_eq!(PermutationAir::<KbRpo>::new(3).height(), 64);
}

/// Changing any single cell of a middle-permutation row makes the constraints
/// fail: the first row of each round kind after row 0, the last round row,
/// kb-rpo's concluding row and the output row. Poseidon2 catches every such
/// cell with its own row's S-box constraints; RPO with its own row's S-box
/// relation or zero constraints, or (the state of a row after an inverse or
/// a concluding step) with the transition into the row. `row_swap_fails`
/// and `tail_swap_fails` exercise the transitions alone.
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

    // Padding rows with arbitrary state and consistent auxiliary cells pass:
    // fill them with an output row of another trace (no round constant and no
    // selector there, like padding).
    let used = n * rpp;
    assert!(used < trace.height(), "{}: no padding row", S::NAME);
    let other = air.generate_trace(&random_inputs::<S>(n, 12));
    let mut spliced = trace.clone();
    for row in used..trace.height() {
        spliced.values[row * w..(row + 1) * w]
            .copy_from_slice(&other.values[(rpp - 1) * w..rpp * w]);
    }
    assert!(
        satisfied(&air, &spliced),
        "{}: padding rows constrained",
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

/// Preprocessed columns: the round constants, one selector per round kind of
/// the suite and (kb-rpo) the concluding selector. On the concluding row the
/// constants are the concluding step's and only the concluding selector is
/// set; on output and padding rows every cell is zero.
fn preprocessed_shape<S: AirSuite>() {
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    let prep = air.preprocessed_trace().expect("preprocessed columns");
    let kinds = PermutationAir::<S>::selector_kinds();
    let expected_kinds = if is_rpo::<S>() {
        vec![RoundKind::RpoForward, RoundKind::RpoInverse]
    } else {
        vec![RoundKind::Full, RoundKind::Partial]
    };
    assert_eq!(kinds, expected_kinds, "{}", S::NAME);
    let concluding = S::concluding_constants();
    let sel_count = kinds.len() + usize::from(concluding.is_some());
    assert_eq!(prep.width(), S::WIDTH + sel_count, "{}", S::NAME);
    assert_eq!(
        PermutationAir::<S>::prep_width(),
        prep.width(),
        "{}",
        S::NAME
    );
    assert_eq!(air.preprocessed_width(), prep.width(), "{}", S::NAME);
    assert_eq!(prep.height(), air.height(), "{}", S::NAME);
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let rounds = S::ROUND_KINDS.len();
    for row in 0..prep.height() {
        let values = prep.row_slice(row).expect("row").to_vec();
        let (c, sel) = values.split_at(S::WIDTH);
        let (p, r) = (row / rpp, row % rpp);
        if p < n && r < rounds {
            assert_eq!(c, S::round_constants(r), "{} row {row}", S::NAME);
            for (k, kind) in kinds.iter().enumerate() {
                let expected = S::F::from_bool(*kind == S::ROUND_KINDS[r]);
                assert_eq!(sel[k], expected, "{} row {row}", S::NAME);
            }
            assert!(
                sel[kinds.len()..].iter().all(|v| *v == S::F::ZERO),
                "{} row {row}: concluding selector on a round row",
                S::NAME
            );
        } else if p < n && Some(r) == PermutationAir::<S>::concluding_row() {
            assert_eq!(Some(c), concluding, "{} row {row}", S::NAME);
            let mut expected = vec![S::F::ZERO; sel_count];
            expected[sel_count - 1] = S::F::ONE;
            assert_eq!(sel, expected, "{} row {row}", S::NAME);
        } else {
            assert!(
                values.iter().all(|v| *v == S::F::ZERO),
                "{} row {row}: output or padding row with a non-zero preprocessed cell",
                S::NAME
            );
        }
    }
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
        // The verifier key comes from the AIR alone (its preprocessed trace),
        // never from the prover's trace.
        // TODO(plan 2a Task 5): keep it so in the benchmark harness: derive
        // the verifier key from the AIR, separately from the prover data.
        let (prover_data, vk) = setup_preprocessed(&config, air, degree_bits)
            .expect("preprocessing commitment")
            .expect("preprocessed columns");
        catch_unwind(AssertUnwindSafe(|| {
            prove_with_preprocessed(&config, air, trace, &[], Some(&prover_data))
        }))
        .map_err(|_| "prover panicked".to_string())
        .and_then(|proof| proof.map_err(|e| format!("prover: {e:?}")))
        .and_then(|proof| {
            verify_with_preprocessed(&config, air, &proof, &[], Some(&vk))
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
/// (round rows, kb-rpo's concluding row and the output row).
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
/// a permutation (round rows, kb-rpo's concluding row, the output row) is
/// caught.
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
/// is `r − 1`. Every transition class (each round kind, kb-rpo's concluding
/// step) is so exercised on its own: an AIR that dropped one would accept.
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
            fn preprocessed_shape() {
                super::preprocessed_shape::<S>();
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
        for lane in [0, S::WIDTH - 1] {
            for delta in [S::F::ZERO, S::F::ONE] {
                let mut st = states.clone();
                st[r + 1][lane] += delta;
                for k in r + 1..rpp - 1 {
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
                        BTreeSet::from([rpp + r]),
                        "{}: inverse row {r}, lane {lane}: y + 1 not caught (only) there",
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
/// rejected by an instance of `B` of the same height, whose preprocessed
/// columns hold `B`'s constants and selectors. Where the main widths match the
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
        assert!(
            !matches!(check, Ok(true)),
            "{} trace (width {}) accepted by a {} instance (width {})",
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
/// `$b`'s instance and verifier key (same field, same height).
macro_rules! cross_suite_proof_rejected {
    ($config:expr, $a:ty, $b:ty) => {{
        let config = $config;
        let air_a = PermutationAir::<$a>::new(perms_for_height::<$a>(CROSS_HEIGHT));
        let air_b = PermutationAir::<$b>::new(perms_for_height::<$b>(CROSS_HEIGHT));
        let trace = air_a.generate_trace(&random_inputs::<$a>(air_a.num_perms, 32));
        let degree_bits = CROSS_HEIGHT.trailing_zeros() as usize;
        let (prover_data, _) = setup_preprocessed(&config, &air_a, degree_bits)
            .expect("preprocessing commitment")
            .expect("preprocessed columns");
        let proof = prove_with_preprocessed(&config, &air_a, trace, &[], Some(&prover_data))
            .expect("honest proof");
        let (_, vk_b) = setup_preprocessed(&config, &air_b, degree_bits)
            .expect("preprocessing commitment")
            .expect("preprocessed columns");
        let result = catch_unwind(AssertUnwindSafe(|| {
            verify_with_preprocessed(&config, &air_b, &proof, &[], Some(&vk_b))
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
