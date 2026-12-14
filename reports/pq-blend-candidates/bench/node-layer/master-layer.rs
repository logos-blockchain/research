//! Blend message path as it is on master: the layer key is X25519 between keys
//! converted from Ed25519. The baseline of the KEM benchmark.
//!
//! Run with `cargo bench -p logos-blockchain-blend-message --bench layer`.
//!
//! The fixture is a real three-layer message with a block-proposal-sized
//! payload: genuine Ed25519 signatures, three genuine core-branch Proofs of
//! Quota (one per one-time key) and the Proofs of Selection that follow from
//! them. Proving happens once up front and is not measured.

use std::sync::LazyLock;

use lb_blend_crypto::{ZkHash, merkle::MerkleTree};
use lb_blend_proofs::{
    quota::{
        KeyIndex, Quota, VerifiedProofOfQuota,
        inputs::prove::{
            PrivateInputs, PublicInputs,
            private::ProofOfCoreQuotaInputs,
            public::{CoreInputs, LeaderInputs, PowInputs},
        },
    },
    selection::VerifiedProofOfSelection,
};
use lb_key_management_system_keys::keys::{
    Ed25519PublicKey, UnsecuredEd25519Key, UnsecuredZkKey, X25519PrivateKey,
};
use logos_blockchain_blend_message::{
    PaddedPayloadBody, PayloadType,
    crypto::proofs::{PoQVerificationInputsMinusSigningKey, RealProofsVerifier},
    encap::{
        MessageLayout, ProofsVerifier as _,
        decapsulated::DecapsulationOutput,
        encapsulated::EncapsulatedMessage,
        encapsulated_message_encoded_size,
        validated::{
            EncapsulatedMessageWithVerifiedPublicHeader,
            RequiredProofOfSelectionVerificationInputs,
        },
    },
    input::EncapsulationInput,
};

/// `ß_max` of the specification.
const NUM_BLEND_LAYERS: usize = 3;
/// The largest block proposal of an era that allows four uncles.
const PAYLOAD_BODY_SIZE: u16 = 18_187;
const QUOTA: Quota = Quota::new::<3>();
const CORE_NODES: u64 = 8;
/// The size of the node set the Proofs of Selection are checked against.
const MEMBERSHIP_SIZE: u64 = 32;
const SAMPLE_COUNT: u32 = 1000;
/// Nodes no layer is addressed to. What a failed attempt costs depends on how
/// far the wrongly decrypted header parses, so it is averaged over this many.
const STRANGERS: usize = 256;

fn full_width_value(seed: u64) -> ZkHash {
    UnsecuredZkKey::new(ZkHash::from(seed))
        .to_public_key()
        .into_inner()
}

/// What a sender holds for one layer before it encapsulates.
struct Layer {
    signing_key: UnsecuredEd25519Key,
    proof_of_quota: VerifiedProofOfQuota,
    proof_of_selection: VerifiedProofOfSelection,
    node_index: u64,
    node_secret_key: X25519PrivateKey,
    node_public_key: Ed25519PublicKey,
}

struct Fixture {
    layers: Vec<Layer>,
    verifier: RealProofsVerifier,
    /// Nodes no layer is addressed to.
    strangers: Vec<X25519PrivateKey>,
    /// The message as its sender releases it.
    message: EncapsulatedMessage,
    /// The message after the node of the outermost layer processed it.
    after_first_hop: EncapsulatedMessage,
    /// The message as the node of the innermost layer receives it.
    last_hop: EncapsulatedMessage,
}

fn inputs(layers: &[Layer]) -> Vec<EncapsulationInput> {
    layers
        .iter()
        .map(|layer| {
            EncapsulationInput::new(
                layer.signing_key.clone(),
                &layer.node_public_key,
                layer.proof_of_quota,
                layer.proof_of_selection,
            )
        })
        .collect()
}

fn encapsulate(layers: &[Layer]) -> EncapsulatedMessage {
    EncapsulatedMessageWithVerifiedPublicHeader::try_new(
        &inputs(layers),
        PayloadType::BlockProposal,
        PaddedPayloadBody::try_new(b"blend layer benchmark", PAYLOAD_BODY_SIZE)
            .expect("body fits in the payload"),
        NUM_BLEND_LAYERS,
    )
    .expect("fixture message is valid")
    .into()
}

fn selection_inputs(layer: &Layer) -> RequiredProofOfSelectionVerificationInputs {
    RequiredProofOfSelectionVerificationInputs {
        expected_node_index: layer.node_index,
        total_membership_size: MEMBERSHIP_SIZE,
    }
}

static FIXTURE: LazyLock<Fixture> = LazyLock::new(|| {
    let mut zk_keys: Vec<(UnsecuredZkKey, ZkHash)> = (1..=CORE_NODES)
        .map(|seed| {
            let secret_key = UnsecuredZkKey::new(ZkHash::from(seed));
            let public_key = secret_key.to_public_key().into_inner();
            (secret_key, public_key)
        })
        .collect();
    let merkle_tree = MerkleTree::new(zk_keys.iter().map(|(_, pk)| *pk).collect())
        .expect("fresh key set is non-empty, deduplicated and within capacity");
    let (prover_secret_key, prover_public_key) = zk_keys.remove(0);
    let core = CoreInputs {
        quota: QUOTA,
        zk_root: merkle_tree.root(),
    };
    let leader = LeaderInputs {
        pol_epoch_nonce: full_width_value(1001),
        pol_ledger_aged: full_width_value(1002),
        message_quota: Quota::ONE,
        lottery_0: full_width_value(1003),
        lottery_1: full_width_value(1004),
    };
    let pow = PowInputs::disabled();

    let key_indices = [
        KeyIndex::new::<0>(),
        KeyIndex::new::<1>(),
        KeyIndex::new::<2>(),
    ];
    let layers: Vec<Layer> = key_indices
        .into_iter()
        .zip(1u8..)
        .map(|(key_index, seed)| {
            let signing_key = UnsecuredEd25519Key::from_bytes(&[seed; 32]);
            let public_inputs = PublicInputs {
                signing_key: *signing_key.public_key().as_inner(),
                core,
                leader,
                pow,
            };
            let private_inputs = ProofOfCoreQuotaInputs {
                core_sk: prover_secret_key.clone().into_inner(),
                core_path_and_selectors: merkle_tree
                    .get_proof_for_key(&prover_public_key)
                    .expect("prover key is a member of the tree"),
            };
            let (proof_of_quota, selection_randomness) = VerifiedProofOfQuota::new(
                &public_inputs,
                PrivateInputs::new_proof_of_core_quota_inputs(key_index, private_inputs),
            )
            .expect("freshly generated witness is valid");
            let proof_of_selection = VerifiedProofOfSelection::new(selection_randomness);
            let node_index = proof_of_selection
                .expected_index(usize::try_from(MEMBERSHIP_SIZE).unwrap())
                .expect("membership is not empty") as u64;
            let node_key = UnsecuredEd25519Key::from_bytes(&[seed + 100; 32]);
            let (node_secret_key, node_public_key) =
                (node_key.derive_x25519(), node_key.public_key());
            Layer {
                signing_key,
                proof_of_quota,
                proof_of_selection,
                node_index,
                node_secret_key,
                node_public_key,
            }
        })
        .collect();

    let verifier = RealProofsVerifier::new(PoQVerificationInputsMinusSigningKey { core, leader, pow });
    let message = encapsulate(&layers);

    // Walk the message through its three nodes, outermost layer first.
    let mut hops = vec![message.clone()];
    for layer in layers.iter().rev() {
        let verified = hops
            .last()
            .unwrap()
            .clone()
            .verify_public_header(&verifier)
            .expect("each hop carries a valid public header");
        match verified
            .decapsulate(&layer.node_secret_key, &selection_inputs(layer), &verifier)
            .expect("each node decapsulates its layer")
        {
            DecapsulationOutput::Incompleted {
                remaining_encapsulated_message,
                ..
            } => hops.push(*remaining_encapsulated_message),
            DecapsulationOutput::Completed { .. } => {}
        }
    }
    assert_eq!(hops.len(), NUM_BLEND_LAYERS, "three layers, three hops");

    let layout = MessageLayout {
        num_blend_layers: core::num::NonZeroU64::new(NUM_BLEND_LAYERS as u64).unwrap(),
        payload_body_size: PAYLOAD_BODY_SIZE,
    };
    eprintln!(
        "KEM: none, X25519 between keys converted from Ed25519 (master)\nmessage {} B, {NUM_BLEND_LAYERS} layers",
        encapsulated_message_encoded_size(layout)
    );

    Fixture {
        after_first_hop: hops[1].clone(),
        last_hop: hops[2].clone(),
        message,
        strangers: (0..STRANGERS)
            .map(|stranger| {
                let mut seed = [77u8; 32];
                seed[..8].copy_from_slice(&(stranger as u64).to_le_bytes());
                UnsecuredEd25519Key::from_bytes(&seed).derive_x25519()
            })
            .collect(),
        layers,
        verifier,
    }
});

fn main() {
    divan::main();
}

fn verified(message: &EncapsulatedMessage) -> EncapsulatedMessageWithVerifiedPublicHeader {
    EncapsulatedMessageWithVerifiedPublicHeader::from_message_unchecked(message.clone())
}

/// The sender: three encapsulations to three nodes and the message built from
/// them. Proof generation is not included.
#[divan::bench(sample_count = SAMPLE_COUNT, sample_size = 1)]
fn sender_encapsulate_three_layers(bencher: divan::Bencher<'_, '_>) {
    let fixture = &*FIXTURE;
    bencher.bench(|| divan::black_box(encapsulate(&fixture.layers)));
}

/// Every node, every novel message: the signature and the Proof of Quota of
/// the public header.
#[divan::bench(sample_count = SAMPLE_COUNT, sample_size = 1)]
fn relay_verify_public_header(bencher: divan::Bencher<'_, '_>) {
    let fixture = &*FIXTURE;
    bencher
        .with_inputs(|| fixture.message.clone())
        .bench_values(|message| divan::black_box(message.verify_public_header(&fixture.verifier)).unwrap());
}

/// Every node, every novel message it is not the receiver of: the attempt to
/// decapsulate, which ends at the first field of the wrongly decrypted header
/// that does not parse, or at the Proof of Selection.
#[divan::bench(sample_count = 40, sample_size = 256)]
fn node_decapsulate_not_the_receiver(bencher: divan::Bencher<'_, '_>) {
    let fixture = &*FIXTURE;
    let inputs = RequiredProofOfSelectionVerificationInputs {
        expected_node_index: (fixture.layers[2].node_index + 1) % MEMBERSHIP_SIZE,
        total_membership_size: MEMBERSHIP_SIZE,
    };
    let next = core::sync::atomic::AtomicUsize::new(0);
    bencher
        .with_inputs(|| {
            let stranger =
                next.fetch_add(1, core::sync::atomic::Ordering::Relaxed) % STRANGERS;
            (verified(&fixture.message), stranger)
        })
        .bench_values(|(message, stranger)| {
            assert!(
                divan::black_box(message.decapsulate(
                    &fixture.strangers[stranger],
                    &inputs,
                    &fixture.verifier
                ))
                .is_err()
            );
        });
}

/// The receiver of the outermost layer: the layer key, both key streams, the
/// Proof of Selection, and the signature and Proof of Quota of the next header.
#[divan::bench(sample_count = SAMPLE_COUNT, sample_size = 1)]
fn node_decapsulate_receiver(bencher: divan::Bencher<'_, '_>) {
    let fixture = &*FIXTURE;
    let layer = &fixture.layers[2];
    let inputs = selection_inputs(layer);
    bencher
        .with_inputs(|| verified(&fixture.message))
        .bench_values(|message| {
            divan::black_box(message.decapsulate(&layer.node_secret_key, &inputs, &fixture.verifier))
                .unwrap()
        });
}

/// The receiver of the innermost layer, which reveals the payload.
#[divan::bench(sample_count = SAMPLE_COUNT, sample_size = 1)]
fn node_decapsulate_receiver_last_layer(bencher: divan::Bencher<'_, '_>) {
    let fixture = &*FIXTURE;
    let layer = &fixture.layers[0];
    let inputs = selection_inputs(layer);
    bencher
        .with_inputs(|| verified(&fixture.last_hop))
        .bench_values(|message| {
            divan::black_box(message.decapsulate(&layer.node_secret_key, &inputs, &fixture.verifier))
                .unwrap()
        });
}

/// The whole work of a node on a message addressed to it: the public header
/// and the decapsulation.
#[divan::bench(sample_count = SAMPLE_COUNT, sample_size = 1)]
fn node_verify_and_decapsulate_receiver(bencher: divan::Bencher<'_, '_>) {
    let fixture = &*FIXTURE;
    let layer = &fixture.layers[1];
    let inputs = selection_inputs(layer);
    bencher
        .with_inputs(|| fixture.after_first_hop.clone())
        .bench_values(|message| {
            let message = message.verify_public_header(&fixture.verifier).unwrap();
            divan::black_box(message.decapsulate(&layer.node_secret_key, &inputs, &fixture.verifier))
                .unwrap()
        });
}

/// The key agreement alone, in the build of the node: the conversion of the
/// one-time key and X25519.
#[divan::bench(sample_count = SAMPLE_COUNT, sample_size = 1)]
fn x25519_shared_key(bencher: divan::Bencher<'_, '_>) {
    let fixture = &*FIXTURE;
    let layer = &fixture.layers[0];
    bencher.bench(|| {
        divan::black_box(
            layer
                .node_secret_key
                .derive_shared_key(&layer.signing_key.public_key().derive_x25519()),
        )
    });
}
