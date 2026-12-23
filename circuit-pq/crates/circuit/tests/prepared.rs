//! The prepared statement circuits (`PreparedTransfer`, `PreparedPol`,
//! `PreparedPoq`), in the four suites (release builds: they prove):
//!
//! - The key depends on the statement and suite only: each prepared key's preprocessed commitment is
//!   the one a fresh `Circuit::setup` of a separately built circuit gives
//!   (the key depends on the statement and suite only, never on a witness),
//!   and one prepared PoQ key verifies the proofs of three different
//!   witnesses (the Core, Leader and Pow vectors);
//! - a prepared proof verifies with the free `verify_*` (a key derived
//!   afresh), and a proof of the free `prove_*` with the prepared key;
//! - Malformed verifier input through `Prepared*::verify`: a changed public output is
//!   `Verify(Rejected)`, a public input with no encoding is `Malformed`;
//! - a `PreparedTransfer` of a non-default shape refuses an instance and
//!   outputs of the spec's `(4, 8)` slots, prover and verifier side
//!   (`Malformed(SlotCount)`, never a panic or a proof).
//!
//! Non-ZK Keccak test configuration (speed); the suite configuration is
//! exercised by `tests/costs.rs`.

use p3_field::PrimeCharacteristicRing;
use pq_circuit::statements::encoding::PublicEncodingError;
use pq_circuit::statements::pol::{
    PolVerifyError, PreparedPol, pol_circuit, prove_pol, verify_pol,
};
use pq_circuit::statements::poq::{
    PoqVerifyError, PreparedPoq, poq_circuit, prove_poq, verify_poq,
};
use pq_circuit::statements::transfer::{
    PreparedTransfer, TransferProveError, TransferVerifyError, prove_transfer, transfer_circuit,
    verify_transfer,
};
use pq_circuit::{VerifyError, test_config};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo};
use pq_statements::transfer::TransferShape;
use pq_statements::vectors::{SEED, generate};

/// `$constant_bits`: the capacity of a lottery constant's limbs (spec §2.5),
/// 6 × 32 = 192 bits on Goldilocks, 10 × 16 = 160 on KoalaBear.
macro_rules! suite_tests {
    ($module:ident, $suite:ty, $constant_bits:expr) => {
        mod $module {
            use super::*;

            type S = $suite;
            type F = <S as pq_primitives::Suite>::F;
            type SC = <S as pq_circuit::TestConfigSuite>::TestConfig;

            /// The prepared key is the fresh key of the statement and suite.
            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn prepared_key_is_the_fresh_key() {
                let commitment = |key: &p3_batch_stark::CommonData<SC>| {
                    key.preprocessed
                        .as_ref()
                        .expect("preprocessed columns")
                        .commitment
                        .clone()
                };
                let fresh = |c: pq_circuit::Circuit<S>| {
                    commitment(&c.setup(&test_config::<S>()).expect("setup").common)
                };
                let t = PreparedTransfer::<S, _>::new(test_config::<S>()).expect("setup");
                assert_eq!(
                    commitment(t.prepared().key()),
                    fresh(transfer_circuit::<S>())
                );
                let p = PreparedPol::<S, _>::new(test_config::<S>()).expect("setup");
                assert_eq!(commitment(p.prepared().key()), fresh(pol_circuit::<S>()));
                let q = PreparedPoq::<S, _>::new(test_config::<S>()).expect("setup");
                assert_eq!(commitment(q.prepared().key()), fresh(poq_circuit::<S>()));
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn prepared_transfer() {
                let config = test_config::<S>();
                let case = generate::<S>(SEED).transfer;
                let t = PreparedTransfer::<S, _>::new(test_config::<S>()).expect("setup");
                let (proof, outputs) = t.prove(&case.public, &case.witness).expect("prover");
                assert_eq!(outputs, case.outputs);
                t.verify(&case.public, &outputs, &proof)
                    .expect("prepared key");
                verify_transfer::<S, _>(&config, &case.public, &outputs, &proof)
                    .expect("fresh key");
                let (free, _) =
                    prove_transfer::<S, _>(&config, &case.public, &case.witness).expect("prover");
                t.verify(&case.public, &outputs, &free)
                    .expect("a one-shot proof");

                let mut changed = outputs.clone();
                changed.commitments[0].0[0] += F::ONE;
                assert!(matches!(
                    t.verify(&case.public, &changed, &proof),
                    Err(TransferVerifyError::Verify(VerifyError::Rejected(_)))
                ));
                let mut short = case.public.clone();
                short.tx_cm_root.0.pop();
                assert!(matches!(
                    t.verify(&short, &outputs, &proof),
                    Err(TransferVerifyError::Malformed(
                        PublicEncodingError::DigestLength { .. }
                    ))
                ));
                let mut no_encoding = outputs.clone();
                no_encoding.excess_value = u128::MAX;
                assert_eq!(
                    t.verify(&case.public, &no_encoding, &proof),
                    Err(TransferVerifyError::Malformed(
                        PublicEncodingError::ExcessOutOfRange(u128::MAX)
                    ))
                );
            }

            /// A circuit prepared for `(2, 3)` slots and a `(4, 8)`
            /// instance: `SlotCount` on the input flags, before any proof
            /// (prover) or any key (verifier, with a real `(4, 8)` proof).
            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn prepared_transfer_shape_mismatch() {
                let case = generate::<S>(SEED).transfer;
                let shape = TransferShape {
                    inputs: 2,
                    outputs: 3,
                };
                let t = PreparedTransfer::<S, _>::new_for(shape, test_config::<S>()).expect("setup");
                assert_eq!(t.shape(), shape);
                let mismatch = PublicEncodingError::SlotCount {
                    field: "inputs_active",
                    expected: 2,
                    got: 4,
                };
                assert!(matches!(
                    t.prove(&case.public, &case.witness),
                    Err(TransferProveError::Malformed(e)) if e == mismatch
                ));
                let (proof, outputs) =
                    prove_transfer::<S, _>(&test_config::<S>(), &case.public, &case.witness)
                        .expect("prover");
                assert_eq!(
                    t.verify(&case.public, &outputs, &proof),
                    Err(TransferVerifyError::Malformed(mismatch))
                );
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn prepared_pol() {
                let config = test_config::<S>();
                let case = generate::<S>(SEED).pol;
                let p = PreparedPol::<S, _>::new(test_config::<S>()).expect("setup");
                let (proof, outputs) = p.prove(&case.public, &case.witness).expect("prover");
                assert_eq!(outputs, case.outputs);
                p.verify(&case.public, &outputs, &proof)
                    .expect("prepared key");
                verify_pol::<S, _>(&config, &case.public, &outputs, &proof).expect("fresh key");
                let (free, _) =
                    prove_pol::<S, _>(&config, &case.public, &case.witness).expect("prover");
                p.verify(&case.public, &outputs, &free)
                    .expect("a one-shot proof");

                let mut changed = outputs.clone();
                changed.entropy_contribution.0[0] += F::ONE;
                assert!(matches!(
                    p.verify(&case.public, &changed, &proof),
                    Err(PolVerifyError::Verify(VerifyError::Rejected(_)))
                ));
                let mut short = case.public.clone();
                short.eligible_aged.0.pop();
                assert!(matches!(
                    p.verify(&short, &outputs, &proof),
                    Err(PolVerifyError::Malformed(
                        PublicEncodingError::DigestLength { .. }
                    ))
                ));
                let mut big = case.public.clone();
                big.t0 = num_bigint::BigUint::from(1u8) << 300;
                assert_eq!(
                    p.verify(&big, &outputs, &proof),
                    Err(PolVerifyError::Malformed(
                        PublicEncodingError::ConstantOutOfRange {
                            field: "t0",
                            bits: $constant_bits,
                        }
                    ))
                );
            }

            /// One prepared key verifies the proofs of the three roles'
            /// witnesses (the key does not depend on the witness).
            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn prepared_poq() {
                let config = test_config::<S>();
                let cases = generate::<S>(SEED).poq;
                let q = PreparedPoq::<S, _>::new(test_config::<S>()).expect("setup");
                for case in &cases {
                    let (proof, kn) = q.prove(&case.public, &case.witness).expect("prover");
                    assert_eq!(kn, case.outputs);
                    q.verify(&case.public, &kn, &proof).expect("prepared key");
                    verify_poq::<S, _>(&config, &case.public, &kn, &proof).expect("fresh key");
                }
                let case = &cases[0];
                let (free, kn) =
                    prove_poq::<S, _>(&config, &case.public, &case.witness).expect("prover");
                q.verify(&case.public, &kn, &free)
                    .expect("a one-shot proof");

                let mut changed = kn.clone();
                changed.0[0] += F::ONE;
                assert!(matches!(
                    q.verify(&case.public, &changed, &free),
                    Err(PoqVerifyError::Verify(VerifyError::Rejected(_)))
                ));
                let mut short = kn.clone();
                short.0.pop();
                assert!(matches!(
                    q.verify(&case.public, &short, &free),
                    Err(PoqVerifyError::Malformed(
                        PublicEncodingError::DigestLength { .. }
                    ))
                ));
            }
        }
    };
}

suite_tests!(gl_p2, GlP2, 192);
suite_tests!(kb_p2, KbP2, 160);
suite_tests!(gl_rpo, GlRpo, 192);
suite_tests!(kb_rpo, KbRpo, 160);
