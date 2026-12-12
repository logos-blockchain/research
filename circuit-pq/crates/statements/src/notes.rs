//! Note derivations (spec §5): keys, note commitment and nullifier, eligible
//! set leaf, output nonces, lottery ticket, entropy contribution, reward nonce;
//! and the wallet's reward randomness (spec §11.3), which no statement applies.
//!
//! Each is one tagged hash (or one compression) whose inputs are in the order
//! of its circom counterpart; 64-bit integers are encoded as [`Limbs`]. Every
//! function panics unless its digests have `DIGEST_LEN` elements and its
//! secrets `SECRET_LEN` elements.

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_primitives::{Digest, Dst, Limbs, Suite};

type D<S> = Digest<<S as Suite>::F>;

/// The elements of `d`, checked to be a digest of `S`.
fn digest<'a, S: Suite>(f: &str, name: &str, d: &'a D<S>) -> &'a [S::F] {
    assert_eq!(
        d.0.len(),
        S::DIGEST_LEN,
        "{f}: {name} must have DIGEST_LEN elements"
    );
    &d.0
}

/// `s`, checked to be a secret (or randomness) of `S`.
fn secret<'a, S: Suite>(f: &str, name: &str, s: &'a [S::F]) -> &'a [S::F] {
    assert_eq!(
        s.len(),
        S::SECRET_LEN,
        "{f}: {name} must have SECRET_LEN elements"
    );
    s
}

fn limbs<S: Suite>(x: u64) -> Vec<S::F> {
    Limbs::<S::F>::from_u64(x).0
}

/// Nullifier key of a spending secret key: the first `SECRET_LEN` elements of
/// `hash(NF_KDF_V1, spending_sk)`. A key, as `spending_sk` and `staking_sk`,
/// so that `staking_sk = nf_key` (and `stake_pk = pk`) is possible.
pub fn nullifier_key<S: Suite>(spending_sk: &[S::F]) -> Vec<S::F> {
    let sk = secret::<S>("nullifier_key", "spending_sk", spending_sk);
    let mut nf_key = S::hash(Dst::NfKdfV1, sk).0;
    nf_key.truncate(S::SECRET_LEN);
    nf_key
}

/// Public key: `hash(KDF, sk)` of a secret key (`SECRET_LEN`): the nullifier
/// key for the note public key, the staking secret key for the staking key,
/// the core secret key for the PoQ `zk_id`.
pub fn public_key<S: Suite>(sk: &[S::F]) -> D<S> {
    S::hash(Dst::Kdf, secret::<S>("public_key", "sk", sk))
}

/// Note commitment: `hash(NOTE_CM_V1, limbs(value) ‖ nonce ‖ pk ‖ stake_pk)`.
pub fn note_commitment<S: Suite>(value: u64, nonce: &D<S>, pk: &D<S>, stake_pk: &D<S>) -> D<S> {
    const F: &str = "note_commitment";
    let input = [
        &limbs::<S>(value)[..],
        digest::<S>(F, "nonce", nonce),
        digest::<S>(F, "pk", pk),
        digest::<S>(F, "stake_pk", stake_pk),
    ]
    .concat();
    S::hash(Dst::NoteCmV1, &input)
}

/// Note nullifier: `hash(NOTE_NF_V1, cm ‖ nf_key)`, `nf_key` of
/// `SECRET_LEN` elements.
pub fn note_nullifier<S: Suite>(cm: &D<S>, nf_key: &[S::F]) -> D<S> {
    const F: &str = "note_nullifier";
    let input = [digest::<S>(F, "cm", cm), secret::<S>(F, "nf_key", nf_key)].concat();
    S::hash(Dst::NoteNfV1, &input)
}

/// Leaf of a note set in the eligible tree:
/// `hash(ELIGIBLE_SET_LEAF_V1, cm_root ‖ nf_root)`.
pub fn eligible_leaf<S: Suite>(cm_root: &D<S>, nf_root: &D<S>) -> D<S> {
    const F: &str = "eligible_leaf";
    let input = [
        digest::<S>(F, "cm_root", cm_root),
        digest::<S>(F, "nf_root", nf_root),
    ]
    .concat();
    S::hash(Dst::EligibleSetLeafV1, &input)
}

/// Nonce seed of a transfer:
/// `hash(NONCE_SEED_V1, nf_0 ‖ … ‖ nf_{n−1} ‖ nonce_randomness)`.
pub fn nonce_seed<S: Suite>(input_nfs: &[D<S>], nonce_randomness: &[S::F]) -> D<S> {
    const F: &str = "nonce_seed";
    let mut input: Vec<S::F> = input_nfs
        .iter()
        .flat_map(|nf| digest::<S>(F, "input nullifier", nf))
        .copied()
        .collect();
    input.extend_from_slice(secret::<S>(F, "nonce_randomness", nonce_randomness));
    S::hash(Dst::NonceSeedV1, &input)
}

/// Nonce of output `i`: `compress(seed, [i, 0, …, 0])`. Panics unless
/// `i < p`, so that distinct indices are distinct field elements.
pub fn output_nonce<S: Suite>(seed: &D<S>, i: u32) -> D<S> {
    digest::<S>("output_nonce", "seed", seed);
    assert!(
        u64::from(i) < S::F::ORDER_U64,
        "output_nonce: index must be less than p"
    );
    let mut index = vec![S::F::ZERO; S::DIGEST_LEN];
    index[0] = S::F::from_u32(i);
    S::compress(seed, &Digest(index))
}

/// Lottery ticket: `hash(LEAD_V1, epoch_nonce ‖ limbs(slot) ‖ cm ‖ staking_sk)`.
pub fn lottery_ticket<S: Suite>(
    epoch_nonce: &D<S>,
    slot: u64,
    cm: &D<S>,
    staking_sk: &[S::F],
) -> D<S> {
    const F: &str = "lottery_ticket";
    let input = [
        digest::<S>(F, "epoch_nonce", epoch_nonce),
        &limbs::<S>(slot),
        digest::<S>(F, "cm", cm),
        secret::<S>(F, "staking_sk", staking_sk),
    ]
    .concat();
    S::hash(Dst::LeadV1, &input)
}

/// Entropy contribution of a leader:
/// `hash(NONCE_CONTRIB_V1, limbs(slot) ‖ cm ‖ staking_sk)`.
pub fn entropy_contribution<S: Suite>(slot: u64, cm: &D<S>, staking_sk: &[S::F]) -> D<S> {
    const F: &str = "entropy_contribution";
    let input = [
        &limbs::<S>(slot)[..],
        digest::<S>(F, "cm", cm),
        secret::<S>(F, "staking_sk", staking_sk),
    ]
    .concat();
    S::hash(Dst::NonceContribV1, &input)
}

/// Nonce of the leader reward note:
/// `hash(REWARD_NONCE_V1, limbs(slot) ‖ reward_randomness)`.
pub fn reward_nonce<S: Suite>(slot: u64, reward_randomness: &[S::F]) -> D<S> {
    let input = [
        &limbs::<S>(slot)[..],
        secret::<S>("reward_nonce", "reward_randomness", reward_randomness),
    ]
    .concat();
    S::hash(Dst::RewardNonceV1, &input)
}

/// Reward randomness of the leader reward note, as the wallet standard
/// recommends deriving it (spec §11.3 R3; logos-lips
/// `wallet-technical-standard.md`, "Leader Reward Notes"): the first
/// `SECRET_LEN` elements of
/// `hash(REWARD_RANDOMNESS_V1, staking_sk ‖ limbs(slot))`. Not part of any
/// statement: the PoL takes `reward_randomness` as a witness.
pub fn reward_randomness<S: Suite>(staking_sk: &[S::F], slot: u64) -> Vec<S::F> {
    let input = [
        secret::<S>("reward_randomness", "staking_sk", staking_sk),
        &limbs::<S>(slot),
    ]
    .concat();
    let mut randomness = S::hash(Dst::RewardRandomnessV1, &input).0;
    randomness.truncate(S::SECRET_LEN);
    randomness
}
