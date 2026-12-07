//! The cost-table generator (`pq_air::costs`, binary `hash_costs`) runs on
//! 2^4 permutations for every suite: each proof verifies against a verifier
//! key derived from the AIR alone, and the table and CSV carry every suite.
//! No timing is asserted.

use pq_air::PermutationAir;
use pq_air::costs::{Threads, csv, markdown, measure_all, shapes};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};

const SUITES: [&str; 4] = ["gl-p2", "gl-rpo", "kb-p2", "kb-rpo"];

#[test]
fn generator_runs_on_all_suites() {
    let shapes = shapes();
    assert_eq!(shapes.iter().map(|s| s.suite).collect::<Vec<_>>(), SUITES);
    let rpp = [
        PermutationAir::<GlP2>::rows_per_permutation(),
        PermutationAir::<GlRpo>::rows_per_permutation(),
        PermutationAir::<KbP2>::rows_per_permutation(),
        PermutationAir::<KbRpo>::rows_per_permutation(),
    ];
    for (shape, rpp) in shapes.iter().zip(rpp) {
        assert_eq!(shape.rows_per_permutation, rpp, "{}", shape.suite);
        assert_eq!(shape.max_degree, 3, "{}", shape.suite);
        assert!(shape.main_columns > 0 && shape.preprocessed_columns > 0);
    }

    let rows = measure_all(&[4], 1, &[Threads::One]);
    assert_eq!(rows.iter().map(|m| m.suite).collect::<Vec<_>>(), SUITES);
    for (m, shape) in rows.iter().zip(&shapes) {
        assert_eq!(m.log_perms, 4);
        assert_eq!(m.threads, 1);
        assert_eq!(
            m.trace_rows,
            (16 * shape.rows_per_permutation).next_power_of_two(),
            "{}",
            m.suite
        );
        assert!(m.proof_bytes > 0, "{}", m.suite);
    }

    let table = markdown(&shapes, &rows, "test machine");
    for needle in SUITES
        .into_iter()
        .chain(["non-ZK", "preliminary", "no security claim", "§1.5"])
    {
        assert!(table.contains(needle), "table lacks {needle:?}");
    }
    let csv = csv(&shapes, &rows);
    assert_eq!(csv.lines().count(), 1 + rows.len());
    for suite in SUITES {
        assert!(
            csv.lines().any(|l| l.starts_with(suite)),
            "CSV lacks {suite}"
        );
    }
}

/// The proof-hash permutation of the cost-table configuration is the suite's
/// native permutation, on scalars and lane by lane on packed values.
#[test]
fn suite_permutation_is_native() {
    use p3_field::{Field, PackedValue, PrimeCharacteristicRing};
    use p3_symmetric::Permutation;
    use pq_air::config::SuitePermutation;
    use pq_primitives::Suite;

    fn check<S: Suite, const W: usize>() {
        let x: [S::F; W] = core::array::from_fn(|i| S::F::from_usize(3 * i + 1));
        let mut native = x.to_vec();
        S::permute(&mut native);
        assert_eq!(SuitePermutation::<S>::new().permute(x).to_vec(), native);
        let width = <S::F as Field>::Packing::WIDTH;
        let packed: [<S::F as Field>::Packing; W] = core::array::from_fn(|i| {
            <S::F as Field>::Packing::from_fn(|lane| x[i] + S::F::from_usize(lane))
        });
        let out = SuitePermutation::<S>::new().permute(packed);
        for lane in 0..width {
            let mut native: Vec<S::F> = x.iter().map(|&v| v + S::F::from_usize(lane)).collect();
            S::permute(&mut native);
            let got: Vec<S::F> = out.iter().map(|p| p.as_slice()[lane]).collect();
            assert_eq!(got, native, "{} lane {lane}", S::NAME);
        }
    }
    check::<GlP2, 12>();
    check::<GlRpo, 12>();
    check::<KbP2, 24>();
    check::<KbRpo, 24>();
}
