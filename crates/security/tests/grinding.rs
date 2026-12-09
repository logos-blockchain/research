//! The grinding a report credits against the grinding Plonky3's transcripts
//! demand (`GrindingBudget::check`, security review S6): the interaction
//! patterns of the batch STARK, the FRI PCS and FRI, built for a ZK PoL
//! instance at prover A's parameters, carry one proof-of-work step per site
//! (the commit site once per fold round).

use p3_batch_stark::BatchShape;
use p3_challenger::testing::pow_difficulties;
use p3_field::extension::QuinticTrinomialExtensionField;
use p3_fri::{FriParameters, PcsShape};
use p3_koala_bear::KoalaBear;
use p3_security::grinding::RecordedGrind;
use pq_circuit::statements::pol::pol_circuit;
use pq_primitives::KbP2;
use pq_prover::ZkParams;
use pq_security::{FriShape, Grinding, Instance};

type F = KoalaBear;
type EF = QuinticTrinomialExtensionField<KoalaBear>;

/// The steps the three transcripts describe for `params`.
fn recorded(params: &ZkParams) -> Vec<RecordedGrind> {
    let circuit = pol_circuit::<KbP2>();
    let shape = circuit.shape();
    let inst = Instance::from_circuit(&circuit, true);
    let batch = BatchShape {
        trace_widths: vec![shape.main],
        public_value_counts: vec![circuit.num_public()],
        preprocessed_widths: vec![shape.prep],
        has_preprocessed_commitment: true,
        num_lookup_instances: 1,
        lookup_pow_bits: params.lookup_pow_bits,
        has_randomization_commitment: true,
        ood_pow_bits: params.ood_pow_bits,
    };
    let fri = FriParameters {
        log_blowup: params.log_blowup,
        log_final_poly_len: params.log_final_poly_len,
        max_log_arity: params.max_log_arity,
        num_queries: params.num_queries,
        batch_proof_of_work_bits: params.batch_pow_bits,
        commit_proof_of_work_bits: params.commit_pow_bits,
        query_proof_of_work_bits: params.query_pow_bits,
        mmcs: (),
    };
    let pcs = PcsShape {
        claimed_evaluation_counts: Vec::new(),
        batch_pow_bits: params.batch_pow_bits,
    };
    let log_lde = inst.log_trace + params.log_blowup;
    let fri_shape = p3_fri::FriShape::new(&fri, &[log_lde], log_lde);
    // The calculator's fold schedule is the transcript's.
    assert_eq!(
        fri_shape.log_arities,
        FriShape::from(params).fold_schedule(log_lde)
    );
    let mut out = Vec::new();
    for (protocol, pattern) in [
        ("p3-batch-stark", batch.pattern::<F, EF>()),
        ("p3-fri-pcs", pcs.pattern::<F, EF>()),
        ("p3-fri", fri_shape.pattern::<F, EF>()),
    ] {
        out.extend(
            pow_difficulties(&pattern)
                .into_iter()
                .map(|(label, bits)| RecordedGrind::new(protocol, label, bits)),
        );
    }
    out
}

#[test]
fn credited_grinding_is_the_transcripts() {
    for (lookup, ood, batch, commit, query, arity) in [
        (0, 0, 0, 0, 16, 1),
        (3, 1, 16, 7, 16, 1),
        (2, 4, 19, 10, 20, 3),
    ] {
        let params = ZkParams {
            lookup_pow_bits: lookup,
            ood_pow_bits: ood,
            batch_pow_bits: batch,
            commit_pow_bits: commit,
            query_pow_bits: query,
            max_log_arity: arity,
            ..ZkParams::baseline(5)
        };
        let g = FriShape::from(&params).grinding;
        let steps = recorded(&params);
        assert_eq!(g.check_transcript(&steps), Ok(()), "{g:?}");
        // One site credited differently is caught.
        let wrong = Grinding {
            commit_per_round: commit + 1,
            ..g
        };
        assert!(wrong.check_transcript(&steps).is_err(), "{wrong:?}");
        let wrong = Grinding { ood: ood + 1, ..g };
        assert!(wrong.check_transcript(&steps).is_err(), "{wrong:?}");
    }
}
