//! Spec §2.6 N6 for prover B (FRI, spec §12.7) on the four suites: an
//! honest proof verifies with its honest inputs, and is rejected (an `Err`,
//! never a panic) when verified with
//!
//! - any one public input or output element changed, each in turn;
//! - another statement ID (the same circuit and byte lengths), another
//!   suite of the field (the same statement), or another protocol string
//!   (the same FRI proof under the STIR and WHIR strings);
//! - any one field of the configuration changed (`BConfig`: the extension
//!   degree, the blowup, the queries, each proof-of-work site, the
//!   batching, the salt and the cap height; `FriParams`: the arity, the
//!   final length and the input coset leaves);
//! - another byte input (`msg`, `k_part_one`, `k_part_two`), or one a byte
//!   shorter (its last byte dropped) or longer (a zero byte appended): 31
//!   or 33 bytes, 15 or 17 bytes;
//! - a preprocessed commitment supplied with the proof (B's proof never
//!   carries one: the verifier's own key is the only one it reads).
//!
//! Release builds run every statement (ZKTransfer, PoL, PoQ in its three
//! roles); debug builds the gate circuit under a `msg`-like and the hash
//! circuit under a `k_part`-like statement ID. Prover A's proofs given to B
//! and B's given to A are in `pq-bench`'s `tests/cross.rs`, which depends
//! on both provers.

mod common;

use std::panic::{AssertUnwindSafe, catch_unwind};

use common::{Instance, fri, gate, hash, params, statements};
use p3_field::{PrimeCharacteristicRing, TwoAdicField};
use pq_air::AirSuite;
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_prover::{ProofRng, StatementId};
use pq_prover_b::encode::{DecodeError, Reader, Writer};
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb8};
use pq_prover_b::iopp::fri::{FriParams, FriProof};
use pq_prover_b::iopp::{Input, Iopp};
use pq_prover_b::stark::{BParams, Prepared, VerifyError};
use pq_prover_b::{Batching, Candidate, ConfigError, Fri, Transcript};

/// The gate circuit under a statement with one 32-byte input, the hash
/// circuit under one with two 16-byte inputs (debug fixtures).
const MSG: StatementId = StatementId::new("logos-pq/test/n6-msg/v1", &[32]);
const KPARTS: StatementId = StatementId::new("logos-pq/test/n6-kparts/v1", &[16, 16]);

/// The instances: every statement in release builds, the debug fixtures
/// otherwise.
fn instances<S: AirSuite>() -> Vec<Instance<S>> {
    if cfg!(debug_assertions) {
        let mut g = gate::<S>(3);
        g.id = MSG;
        g.bytes = vec![(0u8..32).map(|i| i.wrapping_mul(7) + 1).collect()];
        let mut h = hash::<S>();
        h.id = KPARTS;
        h.bytes = vec![vec![0x11; 16], [vec![0x22; 15], vec![0]].concat()];
        vec![g, h]
    } else {
        statements::<S>()
    }
}

/// The configuration of the honest proofs: blowup 2, 16 queries, a few
/// proof-of-work bits at every site, independent batching, cap height 2;
/// binary folds to 8 coefficients, input coset leaves off.
fn config<S: Suite>() -> (BParams, FriParams) {
    let mut b = params::<S>(Batching::Independent, 16);
    b.pow.commit = 1;
    (b, fri(1, 3, false))
}

/// Asserts that `verify` returns an `Err` and does not panic.
fn rejected(what: &str, verify: impl FnOnce() -> Result<(), VerifyError>) {
    match catch_unwind(AssertUnwindSafe(verify)) {
        Ok(Err(_)) => {}
        Ok(Ok(())) => panic!("{what}: accepted"),
        Err(_) => panic!("{what}: the verifier panicked"),
    }
}

/// FRI under another candidate's protocol string: the same proofs, the
/// binding's protocol string and element those of `C`.
#[derive(Clone, Copy, Debug)]
struct Relabelled<const C: usize>;

impl<S: Suite, EF: BExt<S::F>, const C: usize> Iopp<S, EF> for Relabelled<C>
where
    S::F: TwoAdicField + Ord,
{
    type Params = FriParams;
    type Proof = FriProof<S, EF>;

    fn candidate() -> Candidate {
        Candidate::ALL[C]
    }

    fn config_elems(p: &FriParams) -> Vec<S::F> {
        <Fri as Iopp<S, EF>>::config_elems(p)
    }

    fn input_leaf_arity(p: &FriParams) -> usize {
        <Fri as Iopp<S, EF>>::input_leaf_arity(p)
    }

    fn check(
        b: &BParams,
        p: &FriParams,
        log_degree: usize,
        log_lde: usize,
    ) -> Result<(), ConfigError> {
        <Fri as Iopp<S, EF>>::check(b, p, log_degree, log_lde)
    }

    fn revealed_functionals(b: &BParams, p: &FriParams, log_degree: usize) -> usize {
        <Fri as Iopp<S, EF>>::revealed_functionals(b, p, log_degree)
    }

    fn tree_leaves(b: &BParams, p: &FriParams, log_degree: usize) -> Vec<usize> {
        <Fri as Iopp<S, EF>>::tree_leaves(b, p, log_degree)
    }

    fn prove(
        b: &BParams,
        p: &FriParams,
        codeword: &[EF],
        log_degree: usize,
        transcript: &mut Transcript<S>,
        salts: &mut ProofRng<S>,
    ) -> (Self::Proof, Vec<usize>) {
        <Fri as Iopp<S, EF>>::prove(b, p, codeword, log_degree, transcript, salts)
    }

    fn verify(
        b: &BParams,
        p: &FriParams,
        proof: &Self::Proof,
        log_degree: usize,
        transcript: &mut Transcript<S>,
        input: &mut Input<'_, EF>,
    ) -> Result<(), VerifyError> {
        <Fri as Iopp<S, EF>>::verify(b, p, proof, log_degree, transcript, input)
    }

    fn encode(proof: &Self::Proof, w: &mut Writer<S>) {
        <Fri as Iopp<S, EF>>::encode(proof, w);
    }

    fn decode(
        b: &BParams,
        p: &FriParams,
        log_degree: usize,
        r: &mut Reader<'_, S>,
    ) -> Result<Self::Proof, DecodeError> {
        <Fri as Iopp<S, EF>>::decode(b, p, log_degree, r)
    }
}

/// Every configuration one field away from `(b, p)`, named.
fn changed_configs(b: &BParams, p: &FriParams) -> Vec<(&'static str, BParams, FriParams)> {
    let mut out = Vec::new();
    let mut with = |name, f: &dyn Fn(&mut BParams, &mut FriParams)| {
        let (mut b, mut p) = (b.clone(), *p);
        f(&mut b, &mut p);
        out.push((name, b, p));
    };
    with("log_blowup + 1", &|b, _| b.log_blowup += 1);
    with("num_queries + 1", &|b, _| b.num_queries += 1);
    with("num_queries - 1", &|b, _| b.num_queries -= 1);
    with("pow_lookup + 1", &|b, _| b.pow.lookup += 1);
    with("pow_ood + 1", &|b, _| b.pow.ood += 1);
    with("pow_batch + 1", &|b, _| b.pow.batch += 1);
    with("pow_commit + 1", &|b, _| b.pow.commit += 1);
    with("pow_query + 1", &|b, _| b.pow.query += 1);
    with("pow_query - 1", &|b, _| b.pow.query -= 1);
    with("batching", &|b, _| {
        b.batching = match b.batching {
            Batching::Powers => Batching::Independent,
            Batching::Independent => Batching::Powers,
        }
    });
    with("salt_elems + 1", &|b, _| b.salt_elems += 1);
    with("cap_height + 1", &|b, _| b.cap_height += 1);
    with("cap_height - 1", &|b, _| b.cap_height -= 1);
    with("log_arity + 1", &|_, p| p.log_arity += 1);
    with("log_final_len + 1", &|_, p| p.log_final_len += 1);
    with("log_final_len - 1", &|_, p| p.log_final_len -= 1);
    with("input_coset_leaves", &|_, p| {
        p.input_coset_leaves = !p.input_coset_leaves
    });
    out
}

/// The byte inputs with input `i` replaced by `bytes`.
fn replaced(inputs: &[Vec<u8>], i: usize, bytes: Vec<u8>) -> Vec<Vec<u8>> {
    let mut out = inputs.to_vec();
    out[i] = bytes;
    out
}

fn slices(inputs: &[Vec<u8>]) -> Vec<&[u8]> {
    inputs.iter().map(Vec::as_slice).collect()
}

/// N6 on `S` with the extension `EF` (and `EF2`, the field's other one),
/// `S2` the other suite of the field.
fn n6<S, EF, EF2, S2>()
where
    S: AirSuite,
    S::F: TwoAdicField + Ord,
    EF: BExt<S::F>,
    EF2: BExt<S::F>,
    S2: AirSuite,
    S2::F: TwoAdicField + Ord,
    EF: BExt<S2::F>,
{
    let (b, p) = config::<S>();
    let mut with_prep = 0;
    for (index, inst) in instances::<S>().into_iter().enumerate() {
        let name = format!("{} {}", S::NAME, inst.name);
        let prepared = Prepared::<S, EF, Fri>::new(inst.id, (inst.circuit)(), b.clone(), p)
            .expect("configuration");
        let bytes = inst.byte_inputs();
        let proof = prepared
            .prove(&inst.publics, &inst.witness, &bytes)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        // Accepted with the honest inputs.
        prepared
            .verify(&inst.publics, &bytes, &proof)
            .unwrap_or_else(|e| panic!("{name}: honest proof rejected: {e}"));

        // Each public element changed, in turn.
        for i in 0..inst.publics.len() {
            let mut publics = inst.publics.clone();
            publics[i] += S::F::ONE;
            rejected(&format!("{name}: public {i} changed"), || {
                prepared.verify(&publics, &bytes, &proof)
            });
        }

        // Another statement ID: the same circuit and byte lengths.
        let lengths = inst.id.byte_lengths();
        let mut others = vec![StatementId::new("logos-pq/test/n6-other/v1", lengths)];
        for id in [StatementId::ZK_TRANSFER, StatementId::POL, StatementId::POQ] {
            if id != inst.id && id.byte_lengths() == lengths {
                others.push(id);
            }
        }
        for id in others {
            let other = Prepared::<S, EF, Fri>::new(id, (inst.circuit)(), b.clone(), p)
                .expect("configuration");
            rejected(&format!("{name}: statement {}", id.name()), || {
                other.verify(&inst.publics, &bytes, &proof)
            });
        }

        // Another suite of the field: the same statement, its own honest
        // instance. The proof hash differs too, so this rejection does not
        // isolate the suite name; `suite_name_binds` (`tests/transcript.rs`)
        // does, on the binding alone.
        let inst2 = instances::<S2>().swap_remove(index);
        assert_eq!(inst2.id, inst.id);
        let other = Prepared::<S2, EF, Fri>::new(inst2.id, (inst2.circuit)(), b.clone(), p)
            .expect("configuration");
        rejected(&format!("{name}: suite {}", S2::NAME), || {
            other.verify(&inst2.publics, &slices(&inst2.bytes), &proof)
        });

        // Another protocol string.
        let stir = Prepared::<S, EF, Relabelled<1>>::new(inst.id, (inst.circuit)(), b.clone(), p)
            .expect("configuration");
        let whir = Prepared::<S, EF, Relabelled<2>>::new(inst.id, (inst.circuit)(), b.clone(), p)
            .expect("configuration");
        assert_eq!(stir.config().candidate, Candidate::Stir);
        rejected(&format!("{name}: STIR's protocol string"), || {
            stir.verify(&inst.publics, &bytes, &proof)
        });
        rejected(&format!("{name}: WHIR's protocol string"), || {
            whir.verify(&inst.publics, &bytes, &proof)
        });

        // Each configuration field changed: the extension degree, then
        // every `BParams` and `FriParams` field.
        let other = Prepared::<S, EF2, Fri>::new(inst.id, (inst.circuit)(), b.clone(), p)
            .expect("configuration");
        rejected(&format!("{name}: k = {}", EF2::DIMENSION), || {
            other.verify(&inst.publics, &bytes, &proof)
        });
        for (field, b2, p2) in changed_configs(&b, &p) {
            let other = Prepared::<S, EF, Fri>::new(inst.id, (inst.circuit)(), b2, p2)
                .unwrap_or_else(|e| panic!("{name}: {field}: {e}"));
            assert_ne!(other.config(), prepared.config(), "{name}: {field}");
            rejected(&format!("{name}: {field}"), || {
                other.verify(&inst.publics, &bytes, &proof)
            });
        }

        // Another byte input; one a trailing zero byte shorter or longer.
        for (i, input) in inst.bytes.iter().enumerate() {
            for at in [0, input.len() - 1] {
                let mut changed = input.clone();
                changed[at] ^= 1;
                let inputs = replaced(&inst.bytes, i, changed);
                rejected(
                    &format!("{name}: byte input {i}, byte {at} changed"),
                    || prepared.verify(&inst.publics, &slices(&inputs), &proof),
                );
            }
            let shorter = replaced(&inst.bytes, i, input[..input.len() - 1].to_vec());
            let longer = replaced(&inst.bytes, i, [input.as_slice(), &[0]].concat());
            for (what, inputs) in [("shorter", shorter), ("longer", longer)] {
                let r = prepared.verify(&inst.publics, &slices(&inputs), &proof);
                assert!(
                    matches!(r, Err(VerifyError::ByteInputs(_))),
                    "{name}: byte input {i} one byte {what}: {r:?}"
                );
            }
        }
        let mut fewer = inst.bytes.clone();
        fewer.pop();
        rejected(&format!("{name}: a byte input missing"), || {
            prepared.verify(&inst.publics, &slices(&fewer), &proof)
        });

        // A preprocessed commitment supplied with the proof: before it,
        // after the round-1 cap, in place of the round-1 cap, after it.
        if let Some(cap) = prepared.prep_cap() {
            with_prep += 1;
            let mut w = Writer::<S>::new();
            cap.iter().for_each(|d| w.digest(d));
            let cap_bytes = w.finish();
            let round1 = prepared.parts(&proof).expect("decode").caps[0].len()
                * S::DIGEST_LEN
                * pq_prover_b::encode::elem_bytes::<S::F>();
            let forged = [
                ("before the proof", [cap_bytes.as_slice(), &proof].concat()),
                (
                    "after the round-1 cap",
                    [&proof[..round1], cap_bytes.as_slice(), &proof[round1..]].concat(),
                ),
                (
                    "in place of the round-1 cap",
                    [cap_bytes.as_slice(), &proof[round1..]].concat(),
                ),
                ("after the proof", [proof.as_slice(), &cap_bytes].concat()),
            ];
            for (what, forged) in forged {
                rejected(&format!("{name}: preprocessed cap {what}"), || {
                    prepared.verify(&inst.publics, &bytes, &forged)
                });
            }
        }

        // Still accepted with the honest inputs.
        prepared
            .verify(&inst.publics, &bytes, &proof)
            .expect("honest proof");
    }
    assert!(with_prep > 0, "an instance with preprocessed columns");
}

macro_rules! suite {
    ($module:ident, $s:ty, $ef:ty, $ef2:ty, $s2:ty) => {
        mod $module {
            use super::*;

            #[test]
            fn honest_proof_rejected_with_other_inputs() {
                n6::<$s, $ef, $ef2, $s2>();
            }
        }
    };
}

suite!(gl_p2, GlP2, Gl3, Gl5, GlRpo);
suite!(gl_rpo, GlRpo, Gl3, Gl5, GlP2);
suite!(kb_p2, KbP2, Kb5, Kb8, KbRpo);
suite!(kb_rpo, KbRpo, Kb5, Kb8, KbP2);
