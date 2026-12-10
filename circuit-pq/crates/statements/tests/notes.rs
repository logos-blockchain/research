//! Tests of the note derivations and of the toy ledger (spec §5). Every
//! behavioural test runs for all four suites.

mod common;

use common::{random_digest, random_secret, zero};
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_primitives::{
    Digest, Dst, GlP2, GlRpo, ImtError, KbP2, KbRpo, Limbs, SparseTree, Suite, digest_lt, imt_leaf,
    path_root,
};
use pq_statements::ledger::{ELIGIBLE_DEPTH, Ledger, NOTE_SET_DEPTH, NoteSet};
use pq_statements::notes::{
    eligible_leaf, entropy_contribution, lottery_ticket, nonce_seed, note_commitment,
    note_nullifier, nullifier_key, output_nonce, public_key, reward_nonce, reward_randomness,
};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

fn rng() -> SmallRng {
    SmallRng::seed_from_u64(0x5eed)
}

fn limbs<S: Suite>(x: u64) -> Vec<S::F> {
    Limbs::<S::F>::from_u64(x).0
}

fn cat<F: Copy>(parts: &[&[F]]) -> Vec<F> {
    parts.concat()
}

// ---------------------------------------------------------------- derivations

fn key_derivations<S: Suite>() {
    let mut rng = rng();
    let sk = random_secret::<S>(&mut rng);
    // The nullifier key is a key: the first SECRET_LEN elements of the hash.
    let nf_key = nullifier_key::<S>(&sk);
    assert_eq!(nf_key, S::hash(Dst::NfKdfV1, &sk).0[..S::SECRET_LEN]);
    assert_eq!(public_key::<S>(&sk), S::hash(Dst::Kdf, &sk));
    // As in the circom (`transfer.circom` inputs_pk): the note public key is
    // derived from the nullifier key.
    let pk = public_key::<S>(&nf_key);
    assert_eq!(pk, S::hash(Dst::Kdf, &nf_key));
    assert_ne!(pk, public_key::<S>(&sk));
    // With the wallet default staking_sk = nf_key, stake_pk = pk.
    let staking_sk = nf_key.clone();
    assert_eq!(public_key::<S>(&staking_sk), pk);
}

/// `NOTE_CM_V1: value, nonce, pk, stake_pk`.
fn note_commitment_order<S: Suite>() {
    let mut rng = rng();
    let value = rng.random::<u64>();
    let (nonce, pk, stake_pk) = (
        random_digest::<S>(&mut rng),
        random_digest::<S>(&mut rng),
        random_digest::<S>(&mut rng),
    );
    let input = cat(&[&limbs::<S>(value), &nonce.0, &pk.0, &stake_pk.0]);
    assert_eq!(
        note_commitment::<S>(value, &nonce, &pk, &stake_pk),
        S::hash(Dst::NoteCmV1, &input)
    );
    assert_ne!(
        note_commitment::<S>(value, &nonce, &pk, &stake_pk),
        note_commitment::<S>(value, &nonce, &stake_pk, &pk)
    );
}

/// `NOTE_NF_V1: cm, nf_key`.
fn note_nullifier_order<S: Suite>() {
    let mut rng = rng();
    let (cm, nf_key) = (random_digest::<S>(&mut rng), random_secret::<S>(&mut rng));
    assert_eq!(
        note_nullifier::<S>(&cm, &nf_key),
        S::hash(Dst::NoteNfV1, &cat(&[&cm.0, &nf_key]))
    );
}

/// `ELIGIBLE_SET_LEAF_V1: cm_root, nf_root`.
fn eligible_leaf_order<S: Suite>() {
    let mut rng = rng();
    let (cm_root, nf_root) = (random_digest::<S>(&mut rng), random_digest::<S>(&mut rng));
    assert_eq!(
        eligible_leaf::<S>(&cm_root, &nf_root),
        S::hash(Dst::EligibleSetLeafV1, &cat(&[&cm_root.0, &nf_root.0]))
    );
}

/// `NONCE_SEED_V1: nf_0, …, nf_{n−1}, randomness`; output nonce `i` is
/// `compress(seed, [i, 0, …])`.
fn nonce_seed_and_output_nonces<S: Suite>() {
    let mut rng = rng();
    let nfs: Vec<_> = (0..4).map(|_| random_digest::<S>(&mut rng)).collect();
    let randomness = random_secret::<S>(&mut rng);
    let mut input: Vec<S::F> = nfs.iter().flat_map(|d| d.0.clone()).collect();
    input.extend(&randomness);
    let seed = nonce_seed::<S>(&nfs, &randomness);
    assert_eq!(seed, S::hash(Dst::NonceSeedV1, &input));

    for i in [0u32, 1, 7] {
        let mut idx = vec![S::F::ZERO; S::DIGEST_LEN];
        idx[0] = S::F::from_u32(i);
        assert_eq!(
            output_nonce::<S>(&seed, i),
            S::compress(&seed, &Digest::new::<S>(idx))
        );
    }
    assert_ne!(output_nonce::<S>(&seed, 0), output_nonce::<S>(&seed, 1));
}

/// `LEAD_V1: epoch_nonce, slot, cm, sk`.
fn lottery_ticket_order<S: Suite>() {
    let mut rng = rng();
    let (epoch_nonce, cm) = (random_digest::<S>(&mut rng), random_digest::<S>(&mut rng));
    let slot = rng.random::<u64>();
    let sk = random_secret::<S>(&mut rng);
    let input = cat(&[&epoch_nonce.0, &limbs::<S>(slot), &cm.0, &sk]);
    assert_eq!(
        lottery_ticket::<S>(&epoch_nonce, slot, &cm, &sk),
        S::hash(Dst::LeadV1, &input)
    );
}

/// `NONCE_CONTRIB_V1: slot, cm, sk`.
fn entropy_contribution_order<S: Suite>() {
    let mut rng = rng();
    let cm = random_digest::<S>(&mut rng);
    let slot = rng.random::<u64>();
    let sk = random_secret::<S>(&mut rng);
    let input = cat(&[&limbs::<S>(slot), &cm.0, &sk]);
    assert_eq!(
        entropy_contribution::<S>(slot, &cm, &sk),
        S::hash(Dst::NonceContribV1, &input)
    );
}

/// `REWARD_NONCE_V1: slot, randomness`.
fn reward_nonce_order<S: Suite>() {
    let mut rng = rng();
    let slot = rng.random::<u64>();
    let randomness = random_secret::<S>(&mut rng);
    let input = cat(&[&limbs::<S>(slot), &randomness]);
    assert_eq!(
        reward_nonce::<S>(slot, &randomness),
        S::hash(Dst::RewardNonceV1, &input)
    );
}

/// Wallet derivation (spec §11.3): the first `SECRET_LEN` elements of
/// `hash(REWARD_RANDOMNESS_V1, staking_sk ‖ limbs(slot))`, in the order of the
/// wallet standard (`staking_sk`, then `slot`).
fn reward_randomness_derivation<S: Suite>() {
    let mut rng = rng();
    let slot = rng.random::<u64>();
    let sk = random_secret::<S>(&mut rng);
    let r = reward_randomness::<S>(&sk, slot);
    let input = cat(&[&sk, &limbs::<S>(slot)]);
    assert_eq!(
        r,
        S::hash(Dst::RewardRandomnessV1, &input).0[..S::SECRET_LEN]
    );
    // A function of both inputs, and of its own tag: not the reward nonce's
    // hash of the same elements.
    assert_ne!(r, reward_randomness::<S>(&sk, slot ^ 1));
    let mut other = sk.clone();
    other[S::SECRET_LEN - 1] += S::F::ONE;
    assert_ne!(r, reward_randomness::<S>(&other, slot));
    assert_ne!(r, S::hash(Dst::RewardNonceV1, &input).0[..S::SECRET_LEN]);
    // It is the reward randomness of the PoL: the reward nonce takes it.
    assert_eq!(
        reward_nonce::<S>(slot, &r),
        S::hash(Dst::RewardNonceV1, &cat(&[&limbs::<S>(slot), &r]))
    );
}

// ---------------------------------------------------------------- ledger

/// Commitments by set.
type Cms<S> = Vec<Vec<Digest<<S as Suite>::F>>>;

/// A ledger of `n_sets` sets, set `i` holding `i + 1` random commitments, and
/// the commitments by set.
fn random_ledger<S: Suite>(rng: &mut SmallRng, n_sets: usize) -> (Ledger<S>, Cms<S>) {
    let mut ledger = Ledger::<S>::new();
    let mut cms = Vec::new();
    for i in 0..n_sets {
        assert_eq!(ledger.add_set(), i);
        let set_cms: Vec<_> = (0..=i).map(|_| random_digest::<S>(rng)).collect();
        for (j, cm) in set_cms.iter().enumerate() {
            assert_eq!(ledger.append_note(i, cm.clone()), j as u64);
        }
        cms.push(set_cms);
    }
    (ledger, cms)
}

/// The commitment tree is a depth-40 tree of the commitments in append order,
/// the nullifier tree an IMT holding only the sentinel when nothing is spent.
fn note_set_trees<S: Suite>() {
    let mut rng = rng();
    let mut set = NoteSet::<S>::new();
    let mut t = SparseTree::<S>::new(NOTE_SET_DEPTH);
    assert_eq!(set.cm_root(), t.root());
    let mut imt = pq_primitives::Imt::<S>::new(NOTE_SET_DEPTH);
    assert_eq!(set.nf_root(), imt.root());
    for j in 0..5u64 {
        let cm = random_digest::<S>(&mut rng);
        assert_eq!(set.append_note(cm.clone()), j);
        t.set(j, cm.clone());
        assert_eq!(set.cm_count(), j + 1);
        assert_eq!(path_root::<S>(&cm, &set.cm_path(j)), set.cm_root());
    }
    assert_eq!(set.cm_root(), t.root());
    let nf = random_digest::<S>(&mut rng);
    set.spend(nf.clone()).unwrap();
    imt.insert(nf.clone()).unwrap();
    assert_eq!(set.nf_root(), imt.root());
    assert_eq!(set.spend(nf), Err(ImtError::AlreadyPresent));
    assert_eq!(set.nf_root(), imt.root());
}

/// Leaf `i` of the eligible tree is `eligible_leaf(cm_root_i, nf_root_i)`, the
/// positions past the last set are zero.
fn eligible_tree_leaves<S: Suite>() {
    let mut rng = rng();
    assert_eq!(
        Ledger::<S>::new().eligible_root(),
        SparseTree::<S>::new(ELIGIBLE_DEPTH).root()
    );
    let (mut ledger, _) = random_ledger::<S>(&mut rng, 3);
    ledger.spend(1, random_digest::<S>(&mut rng)).unwrap();
    let mut t = SparseTree::<S>::new(ELIGIBLE_DEPTH);
    for i in 0..ledger.num_sets() {
        let set = ledger.set(i);
        t.set(i as u64, eligible_leaf::<S>(&set.cm_root(), &set.nf_root()));
    }
    assert_eq!(ledger.eligible_root(), t.root());
    // An empty set is not a zero leaf.
    let root = ledger.eligible_root();
    ledger.add_set();
    assert_ne!(ledger.eligible_root(), root);
}

fn spent_nullifier_is_in_its_set<S: Suite>() {
    let mut rng = rng();
    let (mut ledger, cms) = random_ledger::<S>(&mut rng, 3);
    let nf_key = nullifier_key::<S>(&random_secret::<S>(&mut rng));
    let nf = note_nullifier::<S>(&cms[1][0], &nf_key);
    // Unspent: a low leaf proves non-membership against the set's nf root.
    let w = ledger.low_leaf(1, &nf).unwrap();
    assert!(digest_lt(&w.low_nf, &nf));
    assert!(w.next_nf == zero::<S>() || digest_lt(&nf, &w.next_nf));
    assert_eq!(
        path_root::<S>(&imt_leaf::<S>(&w.low_nf, &w.next_nf), &w.path),
        ledger.set(1).nf_root()
    );
    assert_eq!(
        ledger.set(1).nfs().leaf(w.index),
        Some((w.low_nf, w.next_nf))
    );

    ledger.spend(1, nf.clone()).unwrap();
    assert_eq!(ledger.low_leaf(1, &nf), Err(ImtError::AlreadyPresent));
    let nfs = ledger.set(1).nfs();
    assert_eq!(
        nfs.leaf(nfs.len() as u64 - 1).map(|(x, _)| x),
        Some(nf.clone())
    );
    // Only in its own set.
    assert!(ledger.low_leaf(0, &nf).is_ok());
    assert!(ledger.low_leaf(2, &nf).is_ok());
    assert_eq!(ledger.spend(1, nf), Err(ImtError::AlreadyPresent));
}

fn eligible_root_changes_with_any_set<S: Suite>() {
    let mut rng = rng();
    let (mut ledger, _) = random_ledger::<S>(&mut rng, 3);
    for i in 0..3 {
        let root = ledger.eligible_root();
        ledger.append_note(i, random_digest::<S>(&mut rng));
        assert_ne!(ledger.eligible_root(), root, "append to set {i}");
        let root = ledger.eligible_root();
        ledger.spend(i, random_digest::<S>(&mut rng)).unwrap();
        assert_ne!(ledger.eligible_root(), root, "spend in set {i}");
    }
}

/// The witness paths: a commitment in its set, the set in the eligible tree.
fn witness_paths_verify<S: Suite>() {
    let mut rng = rng();
    let (ledger, cms) = random_ledger::<S>(&mut rng, 4);
    for (i, set_cms) in cms.iter().enumerate() {
        let set = ledger.set(i);
        for (j, cm) in set_cms.iter().enumerate() {
            let p = ledger.cm_path(i, j as u64);
            assert_eq!(path_root::<S>(cm, &p), set.cm_root());
        }
        let leaf = eligible_leaf::<S>(&set.cm_root(), &set.nf_root());
        assert_eq!(leaf, set.eligible_leaf());
        let p = ledger.set_path(i);
        assert_eq!(p.nodes.len(), ELIGIBLE_DEPTH);
        // The selectors are the bits of the set index.
        let index = p
            .selectors
            .iter()
            .rev()
            .fold(0, |acc, &b| (acc << 1) | usize::from(b));
        assert_eq!(index, i);
        assert_eq!(path_root::<S>(&leaf, &p), ledger.eligible_root());
    }
}

/// The snapshot (the aged state) keeps its roots and paths through later
/// appends, spends and new sets.
fn snapshot_is_unaffected<S: Suite>() {
    let mut rng = rng();
    let (mut ledger, cms) = random_ledger::<S>(&mut rng, 3);
    let aged = ledger.snapshot();
    let (root, set_root) = (aged.eligible_root(), aged.set(2).cm_root());
    assert_eq!(root, ledger.eligible_root());

    let nf = random_digest::<S>(&mut rng);
    ledger.append_note(2, random_digest::<S>(&mut rng));
    ledger.spend(2, nf.clone()).unwrap();
    ledger.add_set();
    assert_ne!(ledger.eligible_root(), root);

    assert_eq!(aged.eligible_root(), root);
    assert_eq!(aged.set(2).cm_root(), set_root);
    assert_eq!(aged.num_sets(), 3);
    assert_eq!(aged.set(2).cm_count(), 3);
    assert!(aged.low_leaf(2, &nf).is_ok());
    // Aged witness (PoL): commitment path in the aged set, aged set path.
    let set = aged.set(2);
    let cm_root = path_root::<S>(&cms[2][1], &aged.cm_path(2, 1));
    assert_eq!(cm_root, set.cm_root());
    let leaf = eligible_leaf::<S>(&cm_root, &set.nf_root());
    assert_eq!(path_root::<S>(&leaf, &aged.set_path(2)), root);
}

macro_rules! suite_tests {
    ($($m:ident => $S:ty),* $(,)?) => {$(
        mod $m {
            use super::*;
            #[test] fn key_derivations() { super::key_derivations::<$S>() }
            #[test] fn note_commitment_order() { super::note_commitment_order::<$S>() }
            #[test] fn note_nullifier_order() { super::note_nullifier_order::<$S>() }
            #[test] fn eligible_leaf_order() { super::eligible_leaf_order::<$S>() }
            #[test] fn nonce_seed_and_output_nonces() { super::nonce_seed_and_output_nonces::<$S>() }
            #[test] fn lottery_ticket_order() { super::lottery_ticket_order::<$S>() }
            #[test] fn entropy_contribution_order() { super::entropy_contribution_order::<$S>() }
            #[test] fn reward_nonce_order() { super::reward_nonce_order::<$S>() }
            #[test] fn reward_randomness_derivation() { super::reward_randomness_derivation::<$S>() }
            #[test] fn note_set_trees() { super::note_set_trees::<$S>() }
            #[test] fn eligible_tree_leaves() { super::eligible_tree_leaves::<$S>() }
            #[test] fn spent_nullifier_is_in_its_set() { super::spent_nullifier_is_in_its_set::<$S>() }
            #[test] fn eligible_root_changes_with_any_set() { super::eligible_root_changes_with_any_set::<$S>() }
            #[test] fn witness_paths_verify() { super::witness_paths_verify::<$S>() }
            #[test] fn snapshot_is_unaffected() { super::snapshot_is_unaffected::<$S>() }
        }
    )*};
}

suite_tests! {
    gl_p2 => GlP2,
    gl_rpo => GlRpo,
    kb_p2 => KbP2,
    kb_rpo => KbRpo,
}

// ---------------------------------------------------------------- panics

fn gl(n: usize) -> Vec<Goldilocks> {
    vec![Goldilocks::ONE; n]
}

#[test]
#[should_panic(expected = "nullifier_key: spending_sk must have SECRET_LEN elements")]
fn nullifier_key_rejects_wrong_secret_length() {
    let _ = nullifier_key::<GlP2>(&gl(GlP2::SECRET_LEN + 1));
}

#[test]
#[should_panic(expected = "public_key: sk must have SECRET_LEN elements")]
fn public_key_rejects_wrong_length() {
    let _ = public_key::<GlP2>(&gl(GlP2::SECRET_LEN + 1));
}

/// A key is never a digest: a digest-length input has no public key.
#[test]
#[should_panic(expected = "public_key: sk must have SECRET_LEN elements")]
fn public_key_rejects_digest_length() {
    let _ = public_key::<GlP2>(&gl(GlP2::DIGEST_LEN));
}

#[test]
#[should_panic(expected = "note_nullifier: nf_key must have SECRET_LEN elements")]
fn note_nullifier_rejects_digest_length_key() {
    let _ = note_nullifier::<GlP2>(&Digest(gl(4)), &gl(GlP2::DIGEST_LEN));
}

#[test]
#[should_panic(expected = "lottery_ticket: staking_sk must have SECRET_LEN elements")]
fn lottery_ticket_rejects_wrong_secret_length() {
    let d = Digest(gl(4));
    let _ = lottery_ticket::<GlP2>(&d, 1, &d, &gl(1));
}

#[test]
#[should_panic(expected = "entropy_contribution: staking_sk must have SECRET_LEN elements")]
fn entropy_contribution_rejects_wrong_secret_length() {
    let _ = entropy_contribution::<GlP2>(1, &Digest(gl(4)), &gl(4));
}

#[test]
#[should_panic(expected = "reward_nonce: reward_randomness must have SECRET_LEN elements")]
fn reward_nonce_rejects_wrong_randomness_length() {
    let _ = reward_nonce::<GlP2>(1, &gl(1));
}

#[test]
#[should_panic(expected = "reward_randomness: staking_sk must have SECRET_LEN elements")]
fn reward_randomness_rejects_wrong_secret_length() {
    let _ = reward_randomness::<GlP2>(&gl(GlP2::DIGEST_LEN), 1);
}

#[test]
#[should_panic(expected = "nonce_seed: nonce_randomness must have SECRET_LEN elements")]
fn nonce_seed_rejects_wrong_randomness_length() {
    let _ = nonce_seed::<GlP2>(&[Digest(gl(4))], &gl(GlP2::SECRET_LEN + 1));
}

#[test]
#[should_panic(expected = "note_commitment: nonce must have DIGEST_LEN elements")]
fn note_commitment_rejects_short_digest() {
    let d = Digest(gl(4));
    let _ = note_commitment::<GlP2>(1, &Digest(gl(3)), &d, &d);
}

#[test]
#[should_panic(expected = "NoteSet: index past the last commitment")]
fn cm_path_rejects_unused_index() {
    let mut set = NoteSet::<GlP2>::new();
    set.append_note(Digest(gl(4)));
    let _ = set.cm_path(1);
}

#[test]
#[should_panic(expected = "output_nonce: index must be less than p")]
fn output_nonce_rejects_index_p() {
    let seed = Digest(vec![KoalaBear::ONE; KbP2::DIGEST_LEN]);
    let _ = output_nonce::<KbP2>(&seed, KoalaBear::ORDER_U64 as u32);
}

/// Every out-of-range set index panics with the same message.
macro_rules! no_such_set {
    ($($name:ident: |$l:ident| $body:expr;)*) => {$(
        #[test]
        #[should_panic(expected = "Ledger: no such note set")]
        fn $name() {
            let mut $l = Ledger::<GlP2>::new();
            $l.add_set();
            let _ = $body;
        }
    )*};
}

no_such_set! {
    append_note_rejects_unknown_set: |l| l.append_note(1, Digest(gl(4)));
    spend_rejects_unknown_set: |l| l.spend(1, Digest(gl(4)));
    set_rejects_unknown_set: |l| l.set(1).cm_count();
    cm_path_rejects_unknown_set: |l| l.cm_path(1, 0);
    low_leaf_rejects_unknown_set: |l| l.low_leaf(1, &Digest(gl(4)));
    set_path_rejects_unknown_set: |l| l.set_path(1);
}
