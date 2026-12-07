//! Tests of the round-per-row permutation AIR on the Poseidon2 suites (gl-p2,
//! kb-p2): the honest trace satisfies every constraint and its outputs equal
//! the native permutation, it proves and verifies, a single changed cell is
//! caught, a whole row replaced by a consistent one is caught by the
//! transition into it (every round kind), padding and the wrap-around row
//! are unconstrained without letting an output be forged, and the constraint
//! degree is at most 3.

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
use pq_primitives::{GlP2, KbP2};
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

#[test]
fn honest_trace_gl_p2() {
    for n in [1, 3, 17] {
        honest_trace::<GlP2>(n);
    }
}

#[test]
fn honest_trace_kb_p2() {
    for n in [1, 3, 17] {
        honest_trace::<KbP2>(n);
    }
}

/// One row per round plus the output row; gl-p2 has 30 rounds and kb-p2 31.
#[test]
fn rows_per_permutation() {
    assert_eq!(PermutationAir::<GlP2>::rows_per_permutation(), 31);
    assert_eq!(PermutationAir::<KbP2>::rows_per_permutation(), 32);
    // kb-p2 fills a power of two exactly: no padding row, so the last row is
    // an output row and the wrap-around transition to row 0 is exercised.
    assert_eq!(PermutationAir::<KbP2>::new(4).height(), 128);
    assert_eq!(PermutationAir::<GlP2>::new(3).height(), 128);
}

/// Changing any single cell of a middle round row, or of an output row, makes
/// the constraints fail. Every such cell is caught by its own row's S-box
/// constraints (a changed state cell no longer matches its S-box cells), so
/// this test does not exercise the transitions: `row_swap_fails` does.
fn single_cell_flip_fails<S: AirSuite>() {
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    let trace = air.generate_trace(&random_inputs::<S>(n, 7));
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let rounds = S::ROUND_KINDS.len();
    // Rows of the middle permutation: a full round, a partial round, the last
    // round and the output row.
    let middle = rpp;
    let first_partial = S::ROUND_KINDS
        .iter()
        .position(|&k| k == RoundKind::Partial)
        .expect("Poseidon2 has partial rounds");
    let rows = [
        middle + 1,
        middle + first_partial + 1,
        middle + rounds - 1,
        middle + rounds,
    ];
    for row in rows {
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

#[test]
fn single_cell_flip_fails_gl_p2() {
    single_cell_flip_fails::<GlP2>();
}

#[test]
fn single_cell_flip_fails_kb_p2() {
    single_cell_flip_fails::<KbP2>();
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

    // Padding rows with arbitrary state and consistent S-box cells pass: fill
    // them with an output row of another trace (no round constant there,
    // like padding).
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
    // of permutation 1 (state cells only, S-box cells recomputed honestly by
    // copying the whole row) fails at the last round's transition.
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

#[test]
fn boundaries_gl_p2() {
    boundaries::<GlP2>();
}

#[test]
fn boundaries_kb_p2() {
    boundaries::<KbP2>();
}

/// Preprocessed columns: the round constants and one selector per round kind
/// of the suite; on output and padding rows every selector is zero.
fn preprocessed_shape<S: AirSuite>() {
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    let prep = air.preprocessed_trace().expect("preprocessed columns");
    let kinds = PermutationAir::<S>::selector_kinds();
    assert_eq!(
        kinds,
        vec![RoundKind::Full, RoundKind::Partial],
        "{}",
        S::NAME
    );
    assert_eq!(prep.width(), S::WIDTH + kinds.len(), "{}", S::NAME);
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
        } else {
            assert!(
                values.iter().all(|v| *v == S::F::ZERO),
                "{} row {row}: output or padding row with a non-zero preprocessed cell",
                S::NAME
            );
        }
    }
}

#[test]
fn preprocessed_shape_gl_p2() {
    preprocessed_shape::<GlP2>();
}

#[test]
fn preprocessed_shape_kb_p2() {
    preprocessed_shape::<KbP2>();
}

/// Plonky3's symbolic evaluation reports degree 3: the S-box constraints are
/// cubic and unselected, the selected transitions linear.
fn max_degree<S: AirSuite>() {
    let air = PermutationAir::<S>::new(3);
    let degree =
        get_max_constraint_degree::<S::F, _>(&air, AirLayout::from_air(&air), air.height());
    assert!(degree <= 3, "{}: constraint degree {degree}", S::NAME);
    assert_eq!(degree, 3, "{}", S::NAME);
}

#[test]
fn max_degree_gl_p2() {
    max_degree::<GlP2>();
}

#[test]
fn max_degree_kb_p2() {
    max_degree::<KbP2>();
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

#[test]
fn prove_verify_gl_p2() {
    for n in [1, 3, 17] {
        let air = PermutationAir::<GlP2>::new(n);
        let trace = air.generate_trace(&random_inputs::<GlP2>(n, 21));
        prove_verify!(test_config_gl(), &air, trace).expect("honest gl-p2 proof");
    }
}

#[test]
fn prove_verify_kb_p2() {
    for n in [1, 3, 17] {
        let air = PermutationAir::<KbP2>::new(n);
        let trace = air.generate_trace(&random_inputs::<KbP2>(n, 22));
        prove_verify!(test_config_kb(), &air, trace).expect("honest kb-p2 proof");
    }
}

/// Tampered traces, each with the row index (within the permutation) replaced.
type Swapped<F> = Vec<(usize, RowMajorMatrix<F>)>;

/// The traces of `n = 3` permutations with one whole row of the middle
/// permutation replaced by the same row of another honest trace, for every
/// row `1..=R` (round rows and the output row). Each replaced row is
/// internally consistent (its S-box cells match its state and the row's
/// constants), so only the transition into it can catch it.
fn row_swapped_traces<S: AirSuite>() -> (PermutationAir<S>, Swapped<S::F>) {
    let n = 3;
    let air = PermutationAir::<S>::new(n);
    let trace = air.generate_trace(&random_inputs::<S>(n, 7));
    let other = air.generate_trace(&random_inputs::<S>(n, 8));
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let w = trace.width();
    let swapped = (1..rpp)
        .map(|r| {
            let row = rpp + r;
            let mut bad = trace.clone();
            bad.values[row * w..(row + 1) * w]
                .copy_from_slice(&other.values[row * w..(row + 1) * w]);
            (r, bad)
        })
        .collect();
    (air, swapped)
}

/// A consistent whole row replaced anywhere in a permutation fails the
/// transition from the row above: the full and the partial transitions are
/// each exercised (a dropped transition class would pass every
/// single-cell test).
fn row_swap_fails<S: AirSuite>() {
    let (air, traces) = row_swapped_traces::<S>();
    assert_eq!(traces.len(), S::ROUND_KINDS.len());
    for (r, bad) in &traces {
        assert!(
            !satisfied(&air, bad),
            "{}: row {r} of a permutation replaced and still accepted (transition from a {:?} round)",
            S::NAME,
            S::ROUND_KINDS[r - 1]
        );
    }
}

#[test]
fn row_swap_fails_gl_p2() {
    row_swap_fails::<GlP2>();
}

#[test]
fn row_swap_fails_kb_p2() {
    row_swap_fails::<KbP2>();
}

/// Release builds only (the debug prover panics on its own constraint check
/// first): the prover produces a proof of a row-swapped trace and the verifier
/// rejects it, for every replaced row.
#[cfg(not(debug_assertions))]
#[test]
fn row_swap_not_verified() {
    let (air, traces) = row_swapped_traces::<GlP2>();
    for (r, bad) in traces {
        let result = prove_verify!(test_config_gl(), &air, bad);
        assert!(
            matches!(&result, Err(e) if e.starts_with("verifier")),
            "gl-p2 row {r}: {result:?}"
        );
    }
    let (air, traces) = row_swapped_traces::<KbP2>();
    for (r, bad) in traces {
        let result = prove_verify!(test_config_kb(), &air, bad);
        assert!(
            matches!(&result, Err(e) if e.starts_with("verifier")),
            "kb-p2 row {r}: {result:?}"
        );
    }
}

/// A trace whose output row of the middle permutation is another honest
/// trace's (consistent S-box cells: a forged output, not a corrupted row)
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

#[test]
fn forged_output_not_proven() {
    let (air, trace) = forged_output::<GlP2>(23);
    let gl = prove_verify!(test_config_gl(), &air, trace);
    let (air, trace) = forged_output::<KbP2>(24);
    let kb = prove_verify!(test_config_kb(), &air, trace);
    for (suite, result) in [("gl-p2", gl), ("kb-p2", kb)] {
        assert!(result.is_err(), "{suite}: forged output accepted");
        #[cfg(not(debug_assertions))]
        assert!(
            matches!(&result, Err(e) if e.starts_with("verifier")),
            "{suite}: expected a verifier rejection, got {result:?}"
        );
    }
}

/// The input map inverts the initial layer: `M · E(e_j) = e_j` for every
/// unit vector.
fn inverse_initial_layer_inverts<S: AirSuite>() {
    let m = PermutationAir::<S>::inverse_initial_layer().expect("Poseidon2 has E");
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

#[test]
fn inverse_initial_layer_inverts_gl_p2() {
    inverse_initial_layer_inverts::<GlP2>();
}

#[test]
fn inverse_initial_layer_inverts_kb_p2() {
    inverse_initial_layer_inverts::<KbP2>();
}

#[test]
#[should_panic(expected = "at least one permutation")]
fn no_permutation_rejected() {
    let _ = PermutationAir::<GlP2>::new(0);
}

/// Cross-suite mix (review focus 5): a gl-p2 trace is rejected by an instance
/// whose preprocessed columns are gl-rpo's. Needs the RPO rows of Task 3.
#[test]
#[ignore = "TODO(plan 2a Task 3): enable once the RPO rows exist"]
fn gl_p2_trace_rejected_by_gl_rpo_instance() {}
