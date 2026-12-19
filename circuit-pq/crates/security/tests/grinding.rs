//! The grinding a report credits against the grinding Plonky3's transcripts
//! demand (`GrindingBudget::check`: each site credits only its own round):
//! the interaction
//! patterns of the batch STARK, the FRI PCS and FRI, built for a ZK PoL
//! instance from prover A's own configuration (its batch shape and FRI
//! parameters), carry one proof-of-work step per site (the commit site once
//! per fold round).

use p3_challenger::testing::pow_difficulties;
use p3_field::extension::QuinticTrinomialExtensionField;
use p3_fri::PcsShape;
use p3_koala_bear::KoalaBear;
use p3_security::grinding::RecordedGrind;
use pq_circuit::statements::pol::pol_circuit;
use pq_primitives::KbP2;
use pq_prover::{KbZkConfig, StatementId, ZkParams};
use pq_security::{FriShape, Grinding, Instance};

type F = KoalaBear;
type EF = QuinticTrinomialExtensionField<KoalaBear>;

/// The steps the three transcripts describe for `params`, read from prover
/// A's live configuration (`ZkConfig::batch_shape`, `ZkConfig::fri_params`),
/// not from a copy of its parameters.
fn recorded(params: &ZkParams) -> Vec<RecordedGrind> {
    let circuit = pol_circuit::<KbP2>();
    let inst = Instance::from_circuit(&circuit, true);
    let zk = KbZkConfig::<KbP2, EF>::new(StatementId::POL, *params);
    let batch = zk.batch_shape(&circuit);
    let fri = zk.fri_params(());
    let pcs = PcsShape {
        claimed_evaluation_counts: Vec::new(),
        batch_pow_bits: fri.batch_proof_of_work_bits,
    };
    // The configuration's own grinding, as the calculator credits it.
    assert_eq!(
        (batch.lookup_pow_bits, batch.ood_pow_bits),
        (params.lookup_pow_bits, params.ood_pow_bits)
    );
    assert!(batch.has_preprocessed_commitment && batch.has_randomization_commitment);
    assert_eq!(batch.num_lookup_instances, 1);
    let log_lde = inst.log_trace + fri.log_blowup;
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
