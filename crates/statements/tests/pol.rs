//! Tests of the PoL relation (spec §7). Every behavioural test runs for all
//! four suites.

mod common;

use common::zero;
use num_bigint::BigUint;
use p3_field::PrimeCharacteristicRing;
use pq_primitives::{
    Digest, GlP2, GlRpo, ImtError, KbP2, KbRpo, Suite, digest_lt, imt_leaf, path_root, vrf_order,
    wins,
};
use pq_statements::ledger::Ledger;
use pq_statements::notes::{
    eligible_leaf, entropy_contribution, lottery_ticket, note_commitment, note_nullifier,
    public_key, reward_nonce,
};
use pq_statements::pol::{
    DEPTH, PolOutputs, PolPublic, PolViolation, PolWitness, build_pol, check_pol,
};
use rand::SeedableRng;
use rand::rngs::SmallRng;

type Public<S> = PolPublic<<S as Suite>::F>;
type Witness<S> = PolWitness<<S as Suite>::F>;

fn rng() -> SmallRng {
    SmallRng::seed_from_u64(0x9017)
}

fn build<S: Suite>() -> (Ledger<S>, Public<S>, Witness<S>) {
    build_pol::<S>(&mut rng())
}

/// Index of the note's set: the number whose bits are `set_selectors`.
fn set_index<S: Suite>(w: &Witness<S>) -> usize {
    w.set_selectors
        .iter()
        .rev()
        .fold(0, |acc, &bit| 2 * acc + usize::from(bit))
}

/// Commitment and nullifier of the note of `w`.
fn note<S: Suite>(w: &Witness<S>) -> (Digest<S::F>, Digest<S::F>) {
    let pk = public_key::<S>(&w.nf_sk);
    let stake_pk = public_key::<S>(&w.staking_sk);
    let cm = note_commitment::<S>(w.value, &w.nonce, &pk, &stake_pk);
    let nf = note_nullifier::<S>(&cm, &Digest::new::<S>(w.nf_sk.clone()));
    (cm, nf)
}

/// Whether the note of `w` wins the lottery of `p`.
fn note_wins<S: Suite>(p: &Public<S>, w: &Witness<S>) -> bool {
    let (cm, _) = note::<S>(w);
    let ticket = lottery_ticket::<S>(&p.epoch_nonce, p.slot, &cm, &w.staking_sk);
    wins::<S>(&ticket, w.value, &p.t0, &p.t1)
}

/// The statement outputs recomputed from the derivations of spec §5.
fn recompute<S: Suite>(p: &Public<S>, w: &Witness<S>) -> PolOutputs<S::F> {
    let (cm, _) = note::<S>(w);
    let nonce = reward_nonce::<S>(p.slot, &w.reward_randomness);
    PolOutputs {
        entropy_contribution: entropy_contribution::<S>(p.slot, &cm, &w.staking_sk),
        reward_commitment: note_commitment::<S>(
            p.reward_value,
            &nonce,
            &w.reward_public_key,
            &w.reward_public_key,
        ),
    }
}

/// Sets the latest part of the statement to the state of `ledger`, with leaf
/// `low` of the nullifier IMT of the note's set as the low leaf.
fn use_latest<S: Suite>(ledger: &Ledger<S>, low: u64, p: &mut Public<S>, w: &mut Witness<S>) {
    let set = ledger.set(set_index::<S>(w));
    (w.low_leaf_nf, w.low_leaf_next_nf) = set.nfs().leaf(low).expect("a used IMT leaf");
    w.low_leaf_path = set.nfs().path(low);
    w.cm_root_latest = set.cm_root();
    w.set_latest_path = ledger.set_path(set_index::<S>(w)).nodes;
    p.eligible_latest = ledger.eligible_root();
}

/// Index of the honest low leaf of the note in `ledger`.
fn honest_low<S: Suite>(ledger: &Ledger<S>, w: &Witness<S>) -> u64 {
    let (_, nf) = note::<S>(w);
    ledger
        .low_leaf(set_index::<S>(w), &nf)
        .expect("the note is unspent")
        .index
}

/// Index of the leaf `(nf, _)` of the IMT of the note's set.
fn leaf_of<S: Suite>(ledger: &Ledger<S>, w: &Witness<S>, nf: &Digest<S::F>) -> u64 {
    let nfs = ledger.set(set_index::<S>(w)).nfs();
    (0..nfs.len() as u64)
        .find(|&i| &nfs.leaf(i).unwrap().0 == nf)
        .expect("nf is in the IMT")
}

/// Replaces the ledger by one holding a single set with the note only, as
/// both the aged and the latest state; the low leaf is the sentinel.
fn alone<S: Suite>(p: &mut Public<S>, w: &mut Witness<S>) -> Ledger<S> {
    let mut ledger = Ledger::<S>::new();
    let set = ledger.add_set();
    let index = ledger.append_note(set, note::<S>(w).0);
    let set_path = ledger.set_path(set);
    w.set_selectors = set_path.selectors;
    w.cm_aged_path = ledger.cm_path(set, index);
    w.nf_root_aged = ledger.set(set).nf_root();
    w.set_aged_path = set_path.nodes;
    p.eligible_aged = ledger.eligible_root();
    use_latest(&ledger, 0, p, w);
    ledger
}

/// The least non-zero digest, `[0, …, 0, 1]`, plus `k`.
fn low_digest<S: Suite>(k: u64) -> Digest<S::F> {
    let mut d = zero::<S>();
    d.0[S::DIGEST_LEN - 1] = S::F::from_u64(1 + k);
    d
}

/// The greatest digest, `[p − 1, …, p − 1]`.
fn max_digest<S: Suite>() -> Digest<S::F> {
    Digest::new::<S>(vec![S::F::NEG_ONE; S::DIGEST_LEN])
}

// ---------------------------------------------------------------- honest

fn honest_pol_passes<S: Suite>() {
    for seed in 0..4 {
        let (ledger, p, w) = build_pol::<S>(&mut SmallRng::seed_from_u64(seed));
        for path in [&w.cm_aged_path, &w.low_leaf_path] {
            assert_eq!(path.nodes.len(), DEPTH);
            assert_eq!(path.selectors.len(), DEPTH);
        }
        assert_eq!(w.set_selectors.len(), DEPTH);
        assert_eq!(w.set_aged_path.len(), DEPTH);
        assert_eq!(w.set_latest_path.len(), DEPTH);
        assert_eq!(w.nf_sk.len(), S::DIGEST_LEN);

        // The latest state is the returned ledger, with several sets.
        let set = set_index::<S>(&w);
        assert!(ledger.num_sets() > 1);
        assert!(set < ledger.num_sets());
        assert_eq!(p.eligible_latest, ledger.eligible_root());
        assert_eq!(w.cm_root_latest, ledger.set(set).cm_root());
        let (cm, nf) = note::<S>(&w);
        let low = ledger.low_leaf(set, &nf).expect("the note is unspent");
        assert_eq!(
            (&low.low_nf, &low.next_nf, &low.path),
            (&w.low_leaf_nf, &w.low_leaf_next_nf, &w.low_leaf_path)
        );
        // The aged state is older: every root differs from the latest one.
        assert_ne!(p.eligible_aged, p.eligible_latest);
        assert_ne!(path_root::<S>(&cm, &w.cm_aged_path), w.cm_root_latest);
        assert_ne!(w.nf_root_aged, ledger.set(set).nf_root());
        // The lottery constants are in range and the note wins.
        assert!(p.t0 < vrf_order::<S>() && p.t1 < vrf_order::<S>());
        assert!(note_wins::<S>(&p, &w));

        let out = check_pol::<S>(&p, &w).expect("honest PoL");
        assert_eq!(out, recompute::<S>(&p, &w), "seed {seed}");
    }
}

/// `msg` takes part in no constraint and in no output.
fn msg_takes_no_part<S: Suite>() {
    let (_, mut p, w) = build::<S>();
    let expected = check_pol::<S>(&p, &w).unwrap();
    p.msg = [0xa5; 32];
    assert_eq!(check_pol::<S>(&p, &w), Ok(expected));
}

/// The reward fields reach the reward commitment and nothing else.
fn reward_fields_change_the_reward_only<S: Suite>() {
    let (_, p, w) = build::<S>();
    let before = check_pol::<S>(&p, &w).unwrap();
    for change in 0..3 {
        let (mut p, mut w) = (p.clone(), w.clone());
        match change {
            0 => p.reward_value ^= 1,
            1 => w.reward_public_key.0[0] += S::F::ONE,
            _ => w.reward_randomness[0] += S::F::ONE,
        }
        let after = check_pol::<S>(&p, &w).unwrap();
        assert_eq!(after.entropy_contribution, before.entropy_contribution);
        assert_ne!(after.reward_commitment, before.reward_commitment);
        assert_eq!(after, recompute::<S>(&p, &w));
    }
}

/// Review Focus 3: the greatest nullifier (`next_nf = 0`) is accepted, the
/// sentinel `(0, 0)` as low leaf included.
fn next_nf_zero_accepted<S: Suite>() {
    let (_, mut p, mut w) = build::<S>();
    let mut ledger = alone::<S>(&mut p, &mut w);
    let (_, nf) = note::<S>(&w);
    assert_eq!(
        (&w.low_leaf_nf, &w.low_leaf_next_nf),
        (&zero::<S>(), &zero::<S>())
    );
    assert_eq!(check_pol::<S>(&p, &w), Ok(recompute::<S>(&p, &w)));

    // A nullifier below nf: the low leaf is (low, 0).
    let low = low_digest::<S>(0);
    assert!(digest_lt(&low, &nf));
    ledger.spend(0, low.clone()).unwrap();
    use_latest(&ledger, honest_low(&ledger, &w), &mut p, &mut w);
    assert_eq!((&w.low_leaf_nf, &w.low_leaf_next_nf), (&low, &zero::<S>()));
    assert_eq!(check_pol::<S>(&p, &w), Ok(recompute::<S>(&p, &w)));

    // A nullifier above nf: the low leaf is (low, max), non-zero next.
    assert!(digest_lt(&nf, &max_digest::<S>()));
    ledger.spend(0, max_digest::<S>()).unwrap();
    use_latest(&ledger, honest_low(&ledger, &w), &mut p, &mut w);
    assert_eq!(
        (&w.low_leaf_nf, &w.low_leaf_next_nf),
        (&low, &max_digest::<S>())
    );
    assert_eq!(check_pol::<S>(&p, &w), Ok(recompute::<S>(&p, &w)));
}

// ---------------------------------------------------------------- violations

fn not_aged_fails<S: Suite>() {
    let (_, p, honest) = build::<S>();
    for change in 0..6 {
        let mut w = honest.clone();
        match change {
            0 => w.cm_aged_path.nodes[5].0[0] += S::F::ONE,
            1 => w.cm_aged_path.selectors[0] ^= true,
            2 => w.nf_root_aged.0[0] += S::F::ONE,
            3 => w.set_aged_path[0].0[0] += S::F::ONE,
            // The set selectors are shared: the aged path fails first.
            4 => w.set_selectors[0] ^= true,
            // The value is bound by the aged commitment.
            _ => w.value -= 1,
        }
        assert_eq!(
            check_pol::<S>(&p, &w),
            Err(PolViolation::NotAged),
            "change {change}"
        );
    }
}

/// The value is lowered (with a ledger holding the note of that value) until
/// the note loses; value 0 always loses (threshold 0).
fn value_lowered_until_losing<S: Suite>() {
    let (_, mut p, mut w) = build::<S>();
    loop {
        w.value /= 2;
        alone::<S>(&mut p, &mut w);
        if !note_wins::<S>(&p, &w) {
            break;
        }
        assert_eq!(check_pol::<S>(&p, &w), Ok(recompute::<S>(&p, &w)));
    }
    assert_eq!(check_pol::<S>(&p, &w), Err(PolViolation::LosesLottery));
}

/// The set selectors are shared by the aged and the latest paths: the latest
/// witness of another set, valid under that set's selectors, fails.
fn latest_witness_of_another_set_fails<S: Suite>() {
    let (ledger, p, honest) = build::<S>();
    let (_, nf) = note::<S>(&honest);
    let other = (set_index::<S>(&honest) + 1) % ledger.num_sets();
    let mut w = honest.clone();
    let low = ledger.low_leaf(other, &nf).unwrap();
    (w.low_leaf_nf, w.low_leaf_next_nf, w.low_leaf_path) = (low.low_nf, low.next_nf, low.path);
    w.cm_root_latest = ledger.set(other).cm_root();
    let other_path = ledger.set_path(other);
    w.set_latest_path = other_path.nodes.clone();
    // Valid with the other set's selectors...
    let nf_root = path_root::<S>(
        &imt_leaf::<S>(&w.low_leaf_nf, &w.low_leaf_next_nf),
        &w.low_leaf_path,
    );
    let leaf = eligible_leaf::<S>(&w.cm_root_latest, &nf_root);
    assert_eq!(path_root::<S>(&leaf, &other_path), p.eligible_latest);
    assert_ne!(other_path.selectors, w.set_selectors);
    // ...but the statement uses the note's.
    assert_eq!(check_pol::<S>(&p, &w), Err(PolViolation::NotLatest));

    for change in 0..4 {
        let mut w = honest.clone();
        match change {
            0 => w.set_latest_path[1].0[0] += S::F::ONE,
            1 => w.low_leaf_path.nodes[2].0[0] += S::F::ONE,
            2 => w.low_leaf_path.selectors[0] ^= true,
            _ => w.cm_root_latest.0[0] += S::F::ONE,
        }
        assert_eq!(
            check_pol::<S>(&p, &w),
            Err(PolViolation::NotLatest),
            "change {change}"
        );
    }
}

/// Pre-flight ruling: the note spent after the snapshot. The pre-spend witness
/// against the post-spend `eligible_latest` fails membership; the IMT leaves
/// around nf fail the order checks (`low_nf = nf`, `next_nf = nf`).
fn spent_after_snapshot_fails<S: Suite>() {
    let (mut ledger, mut p, w) = build::<S>();
    let set = set_index::<S>(&w);
    let (_, nf) = note::<S>(&w);
    ledger.spend(set, nf.clone()).unwrap();
    assert_eq!(ledger.low_leaf(set, &nf), Err(ImtError::AlreadyPresent));
    p.eligible_latest = ledger.eligible_root();
    assert_eq!(check_pol::<S>(&p, &w), Err(PolViolation::NotLatest));

    // The leaf (nf, next): low_nf = nf.
    let mut w1 = w.clone();
    use_latest(&ledger, leaf_of(&ledger, &w, &nf), &mut p, &mut w1);
    assert_eq!(w1.low_leaf_nf, nf);
    assert_eq!(check_pol::<S>(&p, &w1), Err(PolViolation::LowLeafNotBelow));

    // The leaf (low, nf), the honest low leaf before the spend: next_nf = nf.
    let mut w2 = w.clone();
    use_latest(
        &ledger,
        leaf_of(&ledger, &w, &w.low_leaf_nf),
        &mut p,
        &mut w2,
    );
    assert_eq!(w2.low_leaf_next_nf, nf);
    assert_eq!(check_pol::<S>(&p, &w2), Err(PolViolation::NextLeafNotAbove));
}

/// A low leaf above nf, in the latest IMT.
fn low_leaf_above_fails<S: Suite>() {
    let (mut ledger, mut p, mut w) = build::<S>();
    let set = set_index::<S>(&w);
    let (_, nf) = note::<S>(&w);
    ledger.spend(set, max_digest::<S>()).unwrap();
    use_latest(&ledger, honest_low(&ledger, &w), &mut p, &mut w);
    assert_eq!(check_pol::<S>(&p, &w), Ok(recompute::<S>(&p, &w)));
    use_latest(
        &ledger,
        leaf_of(&ledger, &w, &max_digest::<S>()),
        &mut p,
        &mut w,
    );
    assert!(digest_lt(&nf, &w.low_leaf_nf));
    assert_eq!(check_pol::<S>(&p, &w), Err(PolViolation::LowLeafNotBelow));
}

/// A low leaf `(a, b)` of the latest IMT with `a < b < nf`: `next_nf` is
/// below nf and non-zero.
fn next_leaf_below_fails<S: Suite>() {
    let (mut ledger, mut p, mut w) = build::<S>();
    let set = set_index::<S>(&w);
    let (_, nf) = note::<S>(&w);
    let (a, b) = (low_digest::<S>(0), low_digest::<S>(1));
    ledger.spend(set, a.clone()).unwrap();
    ledger.spend(set, b.clone()).unwrap();
    use_latest(&ledger, honest_low(&ledger, &w), &mut p, &mut w);
    assert_eq!(check_pol::<S>(&p, &w), Ok(recompute::<S>(&p, &w)));
    use_latest(&ledger, leaf_of(&ledger, &w, &a), &mut p, &mut w);
    assert_eq!((&w.low_leaf_nf, &w.low_leaf_next_nf), (&a, &b));
    assert!(digest_lt(&a, &nf) && digest_lt(&b, &nf));
    assert_eq!(check_pol::<S>(&p, &w), Err(PolViolation::NextLeafNotAbove));
}

fn public_out_of_range_fails<S: Suite>() {
    let (_, p, w) = build::<S>();
    let order = vrf_order::<S>();
    for (t0, t1) in [
        (p.t0.clone(), order.clone()),
        (order.clone(), p.t1.clone()),
        (p.t0.clone(), &order + 7u32),
    ] {
        let p = Public::<S> {
            t0,
            t1,
            ..p.clone()
        };
        assert_eq!(check_pol::<S>(&p, &w), Err(PolViolation::PublicOutOfRange));
    }
    // VRF_order − 1 is in range.
    let p = Public::<S> {
        t1: &order - 1u32,
        ..p.clone()
    };
    assert_ne!(check_pol::<S>(&p, &w), Err(PolViolation::PublicOutOfRange));
}

/// With every violation present, `check_pol` reports them in the order of
/// spec §7; removing each in turn reveals the next.
fn violations_in_order<S: Suite>() {
    let (mut ledger, honest_p, honest) = build::<S>();
    let set = set_index::<S>(&honest);
    let (a, b) = (low_digest::<S>(0), low_digest::<S>(1));
    for nf in [a.clone(), b, max_digest::<S>()] {
        ledger.spend(set, nf).unwrap();
    }
    let (mut p, mut w) = (honest_p.clone(), honest.clone());
    use_latest(
        &ledger,
        leaf_of(&ledger, &w, &max_digest::<S>()),
        &mut p,
        &mut w,
    );
    let latest_path = w.set_latest_path.clone();
    w.set_latest_path[0].0[0] += S::F::ONE;
    w.nf_root_aged.0[0] += S::F::ONE;
    (p.t0, p.t1) = (vrf_order::<S>(), BigUint::ZERO);

    use PolViolation::*;
    assert_eq!(check_pol::<S>(&p, &w), Err(PublicOutOfRange));
    p.t0 = BigUint::ZERO; // threshold 0
    assert_eq!(check_pol::<S>(&p, &w), Err(NotAged));
    w.nf_root_aged = honest.nf_root_aged.clone();
    assert_eq!(check_pol::<S>(&p, &w), Err(LosesLottery));
    (p.t0, p.t1) = (honest_p.t0.clone(), honest_p.t1.clone());
    assert_eq!(check_pol::<S>(&p, &w), Err(NotLatest));
    w.set_latest_path = latest_path;
    assert_eq!(check_pol::<S>(&p, &w), Err(LowLeafNotBelow));
    use_latest(&ledger, leaf_of(&ledger, &w, &a), &mut p, &mut w);
    assert_eq!(check_pol::<S>(&p, &w), Err(NextLeafNotAbove));
    use_latest(&ledger, honest_low(&ledger, &w), &mut p, &mut w);
    assert_eq!(check_pol::<S>(&p, &w), Ok(recompute::<S>(&p, &w)));
}

macro_rules! suite_tests {
    ($($m:ident => $S:ty),* $(,)?) => {$(
        mod $m {
            use super::*;
            #[test] fn honest_pol_passes() { super::honest_pol_passes::<$S>() }
            #[test] fn msg_takes_no_part() { super::msg_takes_no_part::<$S>() }
            #[test] fn reward_fields_change_the_reward_only() { super::reward_fields_change_the_reward_only::<$S>() }
            #[test] fn next_nf_zero_accepted() { super::next_nf_zero_accepted::<$S>() }
            #[test] fn not_aged_fails() { super::not_aged_fails::<$S>() }
            #[test] fn value_lowered_until_losing() { super::value_lowered_until_losing::<$S>() }
            #[test] fn latest_witness_of_another_set_fails() { super::latest_witness_of_another_set_fails::<$S>() }
            #[test] fn spent_after_snapshot_fails() { super::spent_after_snapshot_fails::<$S>() }
            #[test] fn low_leaf_above_fails() { super::low_leaf_above_fails::<$S>() }
            #[test] fn next_leaf_below_fails() { super::next_leaf_below_fails::<$S>() }
            #[test] fn public_out_of_range_fails() { super::public_out_of_range_fails::<$S>() }
            #[test] fn violations_in_order() { super::violations_in_order::<$S>() }
        }
    )*};
}

suite_tests! {
    gl_p2 => GlP2,
    gl_rpo => GlRpo,
    kb_p2 => KbP2,
    kb_rpo => KbRpo,
}

// ---------------------------------------------------------------- shape

#[test]
#[should_panic(expected = "check_pol: paths must have DEPTH levels")]
fn short_set_selectors_panic() {
    let (_, p, mut w) = build::<GlP2>();
    w.set_selectors.pop();
    let _ = check_pol::<GlP2>(&p, &w);
}

#[test]
#[should_panic(expected = "check_pol: paths must have DEPTH levels")]
fn short_low_leaf_path_panics() {
    let (_, p, mut w) = build::<GlP2>();
    w.low_leaf_path.nodes.pop();
    w.low_leaf_path.selectors.pop();
    let _ = check_pol::<GlP2>(&p, &w);
}

#[test]
#[should_panic(expected = "check_pol: paths must have DEPTH levels")]
fn short_set_latest_path_panics() {
    let (_, p, mut w) = build::<GlP2>();
    w.set_latest_path.pop();
    let _ = check_pol::<GlP2>(&p, &w);
}

#[test]
#[should_panic(expected = "check_pol: nf_sk must have DIGEST_LEN elements")]
fn secret_length_nf_sk_panics() {
    let (_, p, mut w) = build::<GlP2>();
    w.nf_sk.truncate(GlP2::SECRET_LEN);
    let _ = check_pol::<GlP2>(&p, &w);
}

#[test]
#[should_panic(
    expected = "check_pol: epoch_nonce, eligible_aged and eligible_latest must have DIGEST_LEN elements"
)]
fn short_public_digest_panics() {
    let (_, mut p, w) = build::<GlP2>();
    p.eligible_latest.0.pop();
    let _ = check_pol::<GlP2>(&p, &w);
}

/// A witness of another shape panics even when a violation comes first.
#[test]
#[should_panic(expected = "reward_nonce: reward_randomness must have SECRET_LEN elements")]
fn short_reward_randomness_panics_before_violations() {
    let (_, mut p, mut w) = build::<GlP2>();
    p.t1 = vrf_order::<GlP2>();
    w.reward_randomness.pop();
    let _ = check_pol::<GlP2>(&p, &w);
}

#[test]
#[should_panic(expected = "lottery_ticket: staking_sk must have SECRET_LEN elements")]
fn digest_length_staking_sk_panics() {
    let (_, p, mut w) = build::<GlP2>();
    w.staking_sk = vec![p3_goldilocks::Goldilocks::ONE; GlP2::DIGEST_LEN];
    let _ = check_pol::<GlP2>(&p, &w);
}
