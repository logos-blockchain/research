//! Tests of the PoQ relation (spec §8). Every behavioural test runs for all
//! four suites.

mod common;

use common::{random_digest, random_secret, zero};
use num_bigint::BigUint;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_primitives::{
    Digest, Dst, GlP2, GlRpo, KbP2, KbRpo, Limbs, Suite, digest_lt, imt_leaf, path_root,
    ticket_int, vrf_order,
};
use pq_statements::ledger::Ledger;
use pq_statements::notes::{note_commitment, note_nullifier, public_key};
use pq_statements::poq::{
    CORE_DEPTH, DEPTH, PoqPublic, PoqViolation, PoqWitness, QuotaRole, build_poq, check_poq,
};
use rand::SeedableRng;
use rand::rngs::SmallRng;

use QuotaRole::{Core, Leader, Pow};

type Public<S> = PoqPublic<<S as Suite>::F>;
type Witness<S> = PoqWitness<<S as Suite>::F>;

const ROLES: [QuotaRole; 3] = [Core, Leader, Pow];

fn rng() -> SmallRng {
    SmallRng::seed_from_u64(0x9009)
}

fn build<S: Suite>(role: QuotaRole) -> (Public<S>, Witness<S>) {
    build_poq::<S>(&mut rng(), role)
}

fn quota_of<S: Suite>(p: &Public<S>, role: QuotaRole) -> u32 {
    match role {
        Core => p.core_quota,
        Leader => p.leader_quota,
        Pow => p.pow_quota,
    }
}

fn set_quota<S: Suite>(p: &mut Public<S>, role: QuotaRole, quota: u32) {
    match role {
        Core => p.core_quota = quota,
        Leader => p.leader_quota = quota,
        Pow => p.pow_quota = quota,
    }
}

/// The violation of the role check of `role`.
fn role_violation(role: QuotaRole) -> PoqViolation {
    match role {
        Core => PoqViolation::NotRegistered,
        Leader => PoqViolation::NotLeader,
        Pow => PoqViolation::PowNotWinning,
    }
}

/// The key nullifier recomputed from spec §8.4.
fn expected_key_nullifier<S: Suite>(p: &Public<S>, w: &Witness<S>) -> Digest<S::F> {
    let key = match w.role {
        Core => &w.core_sk,
        Leader => &w.pol.staking_sk,
        Pow => &w.pow_nonce,
    };
    let x = match w.role {
        Leader => {
            let mut x = Limbs::<S::F>::from_u64(w.pol.pol_sl).0;
            x.resize(S::DIGEST_LEN, S::F::ZERO);
            x
        }
        Core | Pow => p.pol_epoch_nonce.0.clone(),
    };
    let input = [&key[..], &[S::F::from_u32(w.index)], &x].concat();
    let selection_randomness = S::hash(Dst::SelectionRandomnessV1, &input);
    S::hash(Dst::KeyNullifierV1, &selection_randomness.0)
}

/// The PoW ticket integer of `nonce`.
fn pow_ticket<S: Suite>(p: &Public<S>, nonce: &[S::F]) -> BigUint {
    let input = [nonce, &p.pol_epoch_nonce.0].concat();
    ticket_int::<S>(&S::hash(Dst::Empty, &input))
}

/// Commitment and nullifier of the PoL note of `w`.
fn note<S: Suite>(w: &Witness<S>) -> (Digest<S::F>, Digest<S::F>) {
    let pk = public_key::<S>(&w.pol.nf_key);
    let stake_pk = public_key::<S>(&w.pol.staking_sk);
    let cm = note_commitment::<S>(w.pol.value, &w.pol.nonce, &pk, &stake_pk);
    let nf = note_nullifier::<S>(&cm, &w.pol.nf_key);
    (cm, nf)
}

/// A witness of `role` whose three branches all hold, `index` 0.
fn all_honest<S: Suite>(role: QuotaRole) -> (Public<S>, Witness<S>) {
    let (mut p, mut w) = build::<S>(Leader);
    let (core_p, core_w) = build_poq::<S>(&mut SmallRng::seed_from_u64(7), Core);
    p.core_root = core_p.core_root;
    w.core_sk = core_w.core_sk;
    w.core_path = core_w.core_path;
    let mut rng = rng();
    w.pow_nonce = loop {
        let nonce = random_secret::<S>(&mut rng);
        if pow_ticket::<S>(&p, &nonce) < p.pow_blend_difficulty {
            break nonce;
        }
    };
    w.index = 0;
    w.role = role;
    (p, w)
}

/// Replaces the aged ledger by one holding a single set with the note only
/// and the nullifiers `spent`, with leaf `low` of its IMT as the low leaf.
fn freeze<S: Suite>(spent: &[Digest<S::F>], low: u64, p: &mut Public<S>, w: &mut Witness<S>) {
    let mut ledger = Ledger::<S>::new();
    let set = ledger.add_set();
    let index = ledger.append_note(set, note::<S>(w).0);
    for nf in spent {
        ledger.spend(set, nf.clone()).unwrap();
    }
    let set_path = ledger.set_path(set);
    w.pol.set_selectors = set_path.selectors;
    w.pol.set_aged_path = set_path.nodes;
    w.pol.cm_aged_path = ledger.cm_path(set, index);
    let nfs = ledger.set(set).nfs();
    (w.pol.low_leaf_nf, w.pol.low_leaf_next_nf) = nfs.leaf(low).expect("a used IMT leaf");
    w.pol.low_leaf_path = nfs.path(low);
    p.pol_eligible_aged = ledger.eligible_root();
}

/// Index, after inserting `spent` in order, of the IMT leaf `(nf, _)`.
fn leaf_index<S: Suite>(spent: &[Digest<S::F>], nf: &Digest<S::F>) -> u64 {
    if *nf == zero::<S>() {
        return 0;
    }
    1 + spent.iter().position(|s| s == nf).expect("nf is spent") as u64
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

fn honest_poq_passes<S: Suite>() {
    for seed in 0..3 {
        for role in ROLES {
            let (p, w) = build_poq::<S>(&mut SmallRng::seed_from_u64(seed), role);
            assert_eq!(w.role, role);
            assert_eq!(w.core_path.nodes.len(), CORE_DEPTH);
            assert_eq!(w.core_path.selectors.len(), CORE_DEPTH);
            for path in [&w.pol.cm_aged_path, &w.pol.low_leaf_path] {
                assert_eq!(path.nodes.len(), DEPTH);
                assert_eq!(path.selectors.len(), DEPTH);
            }
            assert_eq!(w.pol.set_selectors.len(), DEPTH);
            assert_eq!(w.pol.set_aged_path.len(), DEPTH);
            assert_eq!(w.core_sk.len(), S::SECRET_LEN);
            assert_eq!(w.pow_nonce.len(), S::SECRET_LEN);
            assert!(w.index < quota_of::<S>(&p, role) && quota_of::<S>(&p, role) < 1 << 20);
            assert!(p.pol_window_first_slot <= w.pol.pol_sl);
            assert!(w.pol.pol_sl <= p.pol_window_last_slot);
            let order = vrf_order::<S>();
            assert!(p.pol_t0 < order && p.pol_t1 < order && p.pow_blend_difficulty < order);

            let key_nullifier = check_poq::<S>(&p, &w).expect("honest PoQ");
            assert_eq!(key_nullifier, expected_key_nullifier::<S>(&p, &w));
        }
    }
}

/// The selected branch holds by its own definition (spec §8.4).
fn selected_branch_holds<S: Suite>() {
    let (p, w) = build::<S>(Core);
    let zk_id = public_key::<S>(&w.core_sk);
    assert_eq!(path_root::<S>(&zk_id, &w.core_path), p.core_root);

    let (p, w) = build::<S>(Leader);
    let (_, nf) = note::<S>(&w);
    assert!(digest_lt(&w.pol.low_leaf_nf, &nf));
    assert!(w.pol.low_leaf_next_nf == zero::<S>() || digest_lt(&nf, &w.pol.low_leaf_next_nf));
    let nf_root_aged = path_root::<S>(
        &imt_leaf::<S>(&w.pol.low_leaf_nf, &w.pol.low_leaf_next_nf),
        &w.pol.low_leaf_path,
    );
    assert_ne!(nf_root_aged, zero::<S>());
    assert!(check_poq::<S>(&p, &w).is_ok());

    let (p, w) = build::<S>(Pow);
    assert!(pow_ticket::<S>(&p, &w.pow_nonce) < p.pow_blend_difficulty);
}

/// The builder's other branches fail their checks: a witness of one role
/// with another role selected fails that role's check (the index is set below
/// every quota).
fn other_role_fails<S: Suite>() {
    for built in ROLES {
        let (p, honest) = build::<S>(built);
        for role in ROLES.into_iter().filter(|&r| r != built) {
            let mut w = honest.clone();
            w.role = role;
            w.index = 0;
            assert_eq!(
                check_poq::<S>(&p, &w),
                Err(role_violation(role)),
                "built {built:?}, checked as {role:?}"
            );
        }
    }
}

/// The plan's case: a Core witness with a correct core path, checked as a
/// Leader, fails.
fn core_witness_as_leader_fails<S: Suite>() {
    let (p, mut w) = build::<S>(Core);
    let zk_id = public_key::<S>(&w.core_sk);
    assert_eq!(path_root::<S>(&zk_id, &w.core_path), p.core_root);
    w.role = Leader;
    w.index = 0;
    assert_eq!(check_poq::<S>(&p, &w), Err(PoqViolation::NotLeader));
}

/// With every branch valid, each role passes and the three key nullifiers of
/// the same index differ.
fn key_nullifier_differs_between_roles<S: Suite>() {
    let nullifiers: Vec<_> = ROLES
        .into_iter()
        .map(|role| {
            let (p, w) = all_honest::<S>(role);
            let key_nullifier = check_poq::<S>(&p, &w).expect("every branch holds");
            assert_eq!(key_nullifier, expected_key_nullifier::<S>(&p, &w));
            key_nullifier
        })
        .collect();
    assert_ne!(nullifiers[0], nullifiers[1]);
    assert_ne!(nullifiers[0], nullifiers[2]);
    assert_ne!(nullifiers[1], nullifiers[2]);
}

/// The key nullifier depends on the index: distinct indices of one key give
/// distinct key nullifiers.
fn key_nullifier_differs_between_indices<S: Suite>() {
    for role in ROLES {
        let (p, mut w) = all_honest::<S>(role);
        let first = check_poq::<S>(&p, &w).unwrap();
        w.index = 1;
        let second = check_poq::<S>(&p, &w).unwrap();
        assert_ne!(first, second, "{role:?}");
    }
}

/// The unselected branches, the unselected quotas and `k_part_*` take no
/// part: changing them leaves the key nullifier unchanged.
fn unselected_parts_take_no_part<S: Suite>() {
    let mut rng = SmallRng::seed_from_u64(3);
    for role in ROLES {
        let (mut p, mut w) = build::<S>(role);
        let expected = check_poq::<S>(&p, &w).unwrap();
        p.k_part_one = [0x11; 16];
        p.k_part_two = [0x22; 16];
        for other in ROLES.into_iter().filter(|&r| r != role) {
            set_quota::<S>(&mut p, other, max_quota::<S>());
            match other {
                Core => {
                    w.core_sk = random_secret::<S>(&mut rng);
                    w.core_path.nodes[3] = random_digest::<S>(&mut rng);
                    p.core_root = random_digest::<S>(&mut rng);
                }
                Leader => {
                    w.pol.nf_key = random_secret::<S>(&mut rng);
                    w.pol.value ^= 1;
                    w.pol.low_leaf_nf = random_digest::<S>(&mut rng);
                    w.pol.cm_aged_path.nodes[0] = random_digest::<S>(&mut rng);
                    p.pol_eligible_aged = random_digest::<S>(&mut rng);
                    p.pol_t0 = BigUint::ZERO;
                }
                Pow => {
                    w.pow_nonce = random_secret::<S>(&mut rng);
                    p.pow_blend_difficulty = BigUint::ZERO;
                }
            }
        }
        if role != Leader {
            // pol_sl reaches the key nullifier of a Leader only.
            w.pol.pol_sl = p.pol_window_first_slot;
        }
        assert_eq!(check_poq::<S>(&p, &w), Ok(expected), "{role:?}");
    }
}

// ---------------------------------------------------------------- violations

/// The slot window is checked for every role, as 64-bit integers.
fn slot_out_of_window_fails<S: Suite>() {
    use PoqViolation::SlotOutOfWindow;
    for role in ROLES {
        let (honest_p, honest) = build::<S>(role);
        let sl = honest.pol.pol_sl;
        assert!(sl > 0 && sl < u64::MAX);

        let mut p = honest_p.clone();
        p.pol_window_first_slot = sl + 1;
        assert_eq!(
            check_poq::<S>(&p, &honest),
            Err(SlotOutOfWindow),
            "{role:?}"
        );
        let mut p = honest_p.clone();
        p.pol_window_last_slot = sl - 1;
        assert_eq!(
            check_poq::<S>(&p, &honest),
            Err(SlotOutOfWindow),
            "{role:?}"
        );
        // An empty window.
        let mut p = honest_p.clone();
        (p.pol_window_first_slot, p.pol_window_last_slot) = (sl + 1, sl - 1);
        assert_eq!(
            check_poq::<S>(&p, &honest),
            Err(SlotOutOfWindow),
            "{role:?}"
        );
        // The bounds are inclusive.
        let mut p = honest_p.clone();
        (p.pol_window_first_slot, p.pol_window_last_slot) = (sl, sl);
        assert!(check_poq::<S>(&p, &honest).is_ok(), "{role:?}");
    }

    // A Core witness whose slot is at the ends of the u64 range: no wrap.
    let (mut p, mut w) = build::<S>(Core);
    (p.pol_window_first_slot, p.pol_window_last_slot) = (0, u64::MAX);
    for sl in [0, u64::MAX] {
        w.pol.pol_sl = sl;
        assert!(check_poq::<S>(&p, &w).is_ok());
    }
    (p.pol_window_first_slot, p.pol_window_last_slot) = (1, u64::MAX - 1);
    for sl in [0, u64::MAX] {
        w.pol.pol_sl = sl;
        assert_eq!(check_poq::<S>(&p, &w), Err(SlotOutOfWindow));
    }
}

/// `index < quota_of(role)` with both below `2^20`; only the selected
/// role's quota counts.
fn index_over_quota_fails<S: Suite>() {
    use PoqViolation::IndexOverQuota;
    for role in ROLES {
        let (honest_p, honest) = build::<S>(role);
        let quota = quota_of::<S>(&honest_p, role);
        let check = |quota: u32, index: u32| {
            let mut p = honest_p.clone();
            set_quota::<S>(&mut p, role, quota);
            let w = Witness::<S> {
                index,
                ..honest.clone()
            };
            check_poq::<S>(&p, &w)
        };
        assert_eq!(check(quota, quota), Err(IndexOverQuota), "{role:?}");
        assert!(check(quota, quota - 1).is_ok(), "{role:?}");
        assert_eq!(check(0, 0), Err(IndexOverQuota), "{role:?}");
        // The greatest quota and index of 20 bits.
        assert!(check((1 << 20) - 1, (1 << 20) - 2).is_ok(), "{role:?}");
        // A quota of more than 20 bits fails the range check, whatever the
        // index; so does an index of more than 20 bits.
        assert_eq!(check(1 << 20, 0), Err(IndexOverQuota), "{role:?}");
        assert_eq!(check(u32::MAX, 0), Err(IndexOverQuota), "{role:?}");
        assert_eq!(check(u32::MAX, 1 << 20), Err(IndexOverQuota), "{role:?}");
        assert_eq!(check(u32::MAX, u32::MAX), Err(IndexOverQuota), "{role:?}");
    }
}

fn not_registered_fails<S: Suite>() {
    let (p, honest) = build::<S>(Core);
    for change in 0..5 {
        let (mut p, mut w) = (p.clone(), honest.clone());
        match change {
            0 => w.core_path.nodes[4].0[0] += S::F::ONE,
            1 => w.core_path.selectors[0] ^= true,
            2 => w.core_sk[0] += S::F::ONE,
            3 => p.core_root.0[0] += S::F::ONE,
            // A path of another leaf of the tree.
            _ => w.core_path.selectors[CORE_DEPTH - 1] ^= true,
        }
        assert_eq!(
            check_poq::<S>(&p, &w),
            Err(PoqViolation::NotRegistered),
            "change {change}"
        );
    }
}

/// Any break of `would_win_leadership` against `pol_eligible_aged`.
fn not_leader_fails<S: Suite>() {
    let (p, honest) = build::<S>(Leader);
    for change in 0..12 {
        let (mut p, mut w) = (p.clone(), honest.clone());
        match change {
            0 => w.pol.cm_aged_path.nodes[5].0[0] += S::F::ONE,
            1 => w.pol.cm_aged_path.selectors[0] ^= true,
            2 => w.pol.set_aged_path[0].0[0] += S::F::ONE,
            3 => w.pol.set_selectors[0] ^= true,
            // The low leaf and its path make the aged nullifier root.
            4 => w.pol.low_leaf_path.nodes[2].0[0] += S::F::ONE,
            5 => w.pol.low_leaf_path.selectors[0] ^= true,
            6 => w.pol.low_leaf_next_nf.0[0] += S::F::ONE,
            // The note is bound by the aged commitment.
            7 => w.pol.value -= 1,
            8 => w.pol.nonce.0[0] += S::F::ONE,
            9 => w.pol.staking_sk[0] += S::F::ONE,
            10 => p.pol_eligible_aged.0[0] += S::F::ONE,
            // Threshold 0: the note loses.
            _ => (p.pol_t0, p.pol_t1) = (BigUint::ZERO, BigUint::ZERO),
        }
        assert_eq!(
            check_poq::<S>(&p, &w),
            Err(PoqViolation::NotLeader),
            "change {change}"
        );
    }
}

/// Review Focus 3, at the freeze: the greatest nullifier (`next_nf = 0`) is
/// accepted, the sentinel `(0, 0)` as low leaf included.
fn unspent_at_freeze_next_nf_zero_accepted<S: Suite>() {
    let (mut p, mut w) = build::<S>(Leader);
    let (_, nf) = note::<S>(&w);
    freeze::<S>(&[], 0, &mut p, &mut w);
    assert_eq!(
        (&w.pol.low_leaf_nf, &w.pol.low_leaf_next_nf),
        (&zero::<S>(), &zero::<S>())
    );
    assert_eq!(
        check_poq::<S>(&p, &w),
        Ok(expected_key_nullifier::<S>(&p, &w))
    );

    // A nullifier below nf: the low leaf is (low, 0).
    let low = low_digest::<S>(0);
    assert!(digest_lt(&low, &nf));
    let spent = [low.clone()];
    freeze::<S>(&spent, leaf_index::<S>(&spent, &low), &mut p, &mut w);
    assert_eq!(
        (&w.pol.low_leaf_nf, &w.pol.low_leaf_next_nf),
        (&low, &zero::<S>())
    );
    assert!(check_poq::<S>(&p, &w).is_ok());

    // A nullifier above nf: the low leaf is (low, max).
    let spent = [low.clone(), max_digest::<S>()];
    freeze::<S>(&spent, leaf_index::<S>(&spent, &low), &mut p, &mut w);
    assert_eq!(w.pol.low_leaf_next_nf, max_digest::<S>());
    assert!(check_poq::<S>(&p, &w).is_ok());
}

/// A note spent before the freeze is not a leader: the leaf `(nf, ·)` has
/// `low_nf = nf`, the leaf `(·, nf)` has `next_nf = nf`, and the witness from
/// before the spend is not under the frozen root.
fn spent_before_freeze_fails<S: Suite>() {
    let (mut p, mut w) = build::<S>(Leader);
    let (_, nf) = note::<S>(&w);
    let low = low_digest::<S>(0);
    let before = [low.clone()];
    freeze::<S>(&before, leaf_index::<S>(&before, &low), &mut p, &mut w);
    assert!(check_poq::<S>(&p, &w).is_ok());
    let stale = w.clone();

    let spent = [low.clone(), nf.clone()];
    freeze::<S>(&spent, leaf_index::<S>(&spent, &nf), &mut p, &mut w);
    assert_eq!(w.pol.low_leaf_nf, nf);
    assert_eq!(check_poq::<S>(&p, &w), Err(PoqViolation::NotLeader));

    freeze::<S>(&spent, leaf_index::<S>(&spent, &low), &mut p, &mut w);
    assert_eq!(w.pol.low_leaf_next_nf, nf);
    assert_eq!(check_poq::<S>(&p, &w), Err(PoqViolation::NotLeader));

    assert_eq!(check_poq::<S>(&p, &stale), Err(PoqViolation::NotLeader));
}

/// A low leaf above nf, and a low leaf `(a, b)` with `a < b < nf`, of the
/// frozen IMT: not leaders.
fn low_leaf_not_around_nf_fails<S: Suite>() {
    let (mut p, mut w) = build::<S>(Leader);
    let (_, nf) = note::<S>(&w);
    let (a, b, max) = (low_digest::<S>(0), low_digest::<S>(1), max_digest::<S>());
    let spent = [a.clone(), b.clone(), max.clone()];
    freeze::<S>(&spent, leaf_index::<S>(&spent, &b), &mut p, &mut w);
    assert_eq!((&w.pol.low_leaf_nf, &w.pol.low_leaf_next_nf), (&b, &max));
    assert!(check_poq::<S>(&p, &w).is_ok());

    freeze::<S>(&spent, leaf_index::<S>(&spent, &max), &mut p, &mut w);
    assert!(digest_lt(&nf, &w.pol.low_leaf_nf));
    assert_eq!(check_poq::<S>(&p, &w), Err(PoqViolation::NotLeader));

    freeze::<S>(&spent, leaf_index::<S>(&spent, &a), &mut p, &mut w);
    assert_eq!((&w.pol.low_leaf_nf, &w.pol.low_leaf_next_nf), (&a, &b));
    assert!(digest_lt(&b, &nf));
    assert_eq!(check_poq::<S>(&p, &w), Err(PoqViolation::NotLeader));
}

fn pow_not_winning_fails<S: Suite>() {
    use PoqViolation::PowNotWinning;
    let (p, w) = build::<S>(Pow);
    let ticket = pow_ticket::<S>(&p, &w.pow_nonce);
    // The comparison is strict.
    for (difficulty, wins) in [
        (BigUint::ZERO, false),
        (ticket.clone(), false),
        (&ticket + 1u32, true),
    ] {
        let p = Public::<S> {
            pow_blend_difficulty: difficulty,
            ..p.clone()
        };
        assert_eq!(check_poq::<S>(&p, &w).is_ok(), wins);
        if !wins {
            assert_eq!(check_poq::<S>(&p, &w), Err(PowNotWinning));
        }
    }
    // Another nonce, or another epoch nonce, that loses.
    let mut rng = SmallRng::seed_from_u64(5);
    let mut w2 = w.clone();
    while pow_ticket::<S>(&p, &w2.pow_nonce) < p.pow_blend_difficulty {
        w2.pow_nonce = random_secret::<S>(&mut rng);
    }
    assert_eq!(check_poq::<S>(&p, &w2), Err(PowNotWinning));
    let mut p2 = p.clone();
    while pow_ticket::<S>(&p2, &w.pow_nonce) < p.pow_blend_difficulty {
        p2.pol_epoch_nonce = random_digest::<S>(&mut rng);
    }
    assert_eq!(check_poq::<S>(&p2, &w), Err(PowNotWinning));
}

/// The BN254 scalar field order `r`, the order upstream PoW targets are stated
/// against (logos-lips `proof-of-work.md`, "Puzzle Target").
const BN254_R: &str =
    "21888242871839275222246405745257275088548364400416034343698204186575808495617";

/// Review E-8: an upstream difficulty is a target below `r`. Unscaled, upstream
/// `BLEND_DIFFICULTY_BASE = r // 2^19` (≈ 2^234.6) is not below `VRF_order` and
/// is rejected (Q0, fails safe); re-based as `⌊d · VRF_order / r⌋` (spec §8.1)
/// it is in range, rounded down (never easier), and equal to `VRF_order // 2^19`.
fn upstream_difficulty_must_be_rebased<S: Suite>() {
    let r = BigUint::parse_bytes(BN254_R.as_bytes(), 10).expect("decimal");
    let base = &r >> 19u32;
    let order = vrf_order::<S>();
    let rebased = &base * &order / &r;
    assert_eq!(rebased, &order >> 19u32, "{}", S::NAME);
    assert!(&rebased * &r <= &base * &order, "{}: rounded up", S::NAME);
    for role in ROLES {
        let (p, w) = build::<S>(role);
        let unscaled = Public::<S> {
            pow_blend_difficulty: base.clone(),
            ..p.clone()
        };
        assert_eq!(
            check_poq::<S>(&unscaled, &w),
            Err(PoqViolation::PublicOutOfRange),
            "{role:?}"
        );
        let in_range = Public::<S> {
            pow_blend_difficulty: rebased.clone(),
            ..p
        };
        assert_ne!(
            check_poq::<S>(&in_range, &w),
            Err(PoqViolation::PublicOutOfRange),
            "{role:?}"
        );
    }
}

/// The greatest quota with an encoding as one element: `min(p − 1, 2^32 − 1)`.
fn max_quota<S: Suite>() -> u32 {
    (S::F::ORDER_U64 - 1).min(u64::from(u32::MAX)) as u32
}

/// `pol_t0`, `pol_t1` and `pow_blend_difficulty` are below `VRF_order`,
/// whatever the role, and the quotas of the other roles below `p`.
fn public_out_of_range_fails<S: Suite>() {
    let order = vrf_order::<S>();
    for role in ROLES {
        let (p, w) = build::<S>(role);
        for change in 0..4 {
            let mut p = p.clone();
            match change {
                0 => p.pol_t0 = order.clone(),
                1 => p.pol_t1 = order.clone(),
                2 => p.pow_blend_difficulty = order.clone(),
                _ => p.pol_t1 = &order + 7u32,
            }
            assert_eq!(
                check_poq::<S>(&p, &w),
                Err(PoqViolation::PublicOutOfRange),
                "{role:?} change {change}"
            );
        }
        // VRF_order − 1 is in range.
        let p = Public::<S> {
            pol_t1: &order - 1u32,
            pow_blend_difficulty: &order - 1u32,
            ..p.clone()
        };
        assert_ne!(check_poq::<S>(&p, &w), Err(PoqViolation::PublicOutOfRange));
        // A u32 quota of another role not below p (KoalaBear only) has no
        // encoding; p − 1 has.
        for other in ROLES.into_iter().filter(|&r| r != role) {
            let mut p = p.clone();
            set_quota::<S>(&mut p, other, max_quota::<S>());
            assert_ne!(check_poq::<S>(&p, &w), Err(PoqViolation::PublicOutOfRange));
            if let Ok(order) = u32::try_from(S::F::ORDER_U64) {
                for quota in [order, u32::MAX] {
                    set_quota::<S>(&mut p, other, quota);
                    assert_eq!(
                        check_poq::<S>(&p, &w),
                        Err(PoqViolation::PublicOutOfRange),
                        "{role:?} {other:?}"
                    );
                }
            }
        }
    }
}

/// With every violation present, `check_poq` reports them in the order of
/// spec §8.5; removing each in turn reveals the next.
fn violations_in_order<S: Suite>() {
    use PoqViolation::*;
    for role in ROLES {
        let (honest_p, honest) = build::<S>(role);
        let (mut p, mut w) = (honest_p.clone(), honest.clone());
        p.pow_blend_difficulty = vrf_order::<S>();
        p.pol_window_first_slot = honest.pol.pol_sl + 1;
        w.index = quota_of::<S>(&p, role);
        match role {
            Core => w.core_sk[0] += S::F::ONE,
            Leader => w.pol.nonce.0[0] += S::F::ONE,
            Pow => {} // the difficulty becomes 0 below
        }

        assert_eq!(check_poq::<S>(&p, &w), Err(PublicOutOfRange), "{role:?}");
        p.pow_blend_difficulty = match role {
            Pow => BigUint::ZERO,
            _ => honest_p.pow_blend_difficulty.clone(),
        };
        assert_eq!(check_poq::<S>(&p, &w), Err(SlotOutOfWindow), "{role:?}");
        p.pol_window_first_slot = honest_p.pol_window_first_slot;
        assert_eq!(check_poq::<S>(&p, &w), Err(IndexOverQuota), "{role:?}");
        w.index = honest.index;
        assert_eq!(
            check_poq::<S>(&p, &w),
            Err(role_violation(role)),
            "{role:?}"
        );
        assert_eq!(
            check_poq::<S>(&honest_p, &honest),
            Ok(expected_key_nullifier::<S>(&honest_p, &honest))
        );
    }
}

macro_rules! suite_tests {
    ($($m:ident => $S:ty),* $(,)?) => {$(
        mod $m {
            use super::*;
            #[test] fn honest_poq_passes() { super::honest_poq_passes::<$S>() }
            #[test] fn selected_branch_holds() { super::selected_branch_holds::<$S>() }
            #[test] fn other_role_fails() { super::other_role_fails::<$S>() }
            #[test] fn core_witness_as_leader_fails() { super::core_witness_as_leader_fails::<$S>() }
            #[test] fn key_nullifier_differs_between_roles() { super::key_nullifier_differs_between_roles::<$S>() }
            #[test] fn key_nullifier_differs_between_indices() { super::key_nullifier_differs_between_indices::<$S>() }
            #[test] fn unselected_parts_take_no_part() { super::unselected_parts_take_no_part::<$S>() }
            #[test] fn slot_out_of_window_fails() { super::slot_out_of_window_fails::<$S>() }
            #[test] fn index_over_quota_fails() { super::index_over_quota_fails::<$S>() }
            #[test] fn not_registered_fails() { super::not_registered_fails::<$S>() }
            #[test] fn not_leader_fails() { super::not_leader_fails::<$S>() }
            #[test] fn unspent_at_freeze_next_nf_zero_accepted() { super::unspent_at_freeze_next_nf_zero_accepted::<$S>() }
            #[test] fn spent_before_freeze_fails() { super::spent_before_freeze_fails::<$S>() }
            #[test] fn low_leaf_not_around_nf_fails() { super::low_leaf_not_around_nf_fails::<$S>() }
            #[test] fn pow_not_winning_fails() { super::pow_not_winning_fails::<$S>() }
            #[test] fn public_out_of_range_fails() { super::public_out_of_range_fails::<$S>() }
            #[test] fn upstream_difficulty_must_be_rebased() { super::upstream_difficulty_must_be_rebased::<$S>() }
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

/// Every branch has the statement's shape, whatever the role.
#[test]
#[should_panic(expected = "check_poq: core_path must have CORE_DEPTH levels")]
fn short_core_path_panics_for_a_leader() {
    let (p, mut w) = build::<GlP2>(Leader);
    w.core_path.nodes.pop();
    w.core_path.selectors.pop();
    let _ = check_poq::<GlP2>(&p, &w);
}

#[test]
#[should_panic(expected = "check_poq: PoL paths must have DEPTH levels")]
fn short_set_aged_path_panics_for_a_core_node() {
    let (p, mut w) = build::<GlP2>(Core);
    w.pol.set_aged_path.pop();
    let _ = check_poq::<GlP2>(&p, &w);
}

#[test]
#[should_panic(expected = "check_poq: PoL paths must have DEPTH levels")]
fn short_low_leaf_selectors_panic() {
    let (p, mut w) = build::<GlP2>(Pow);
    w.pol.low_leaf_path.selectors.pop();
    let _ = check_poq::<GlP2>(&p, &w);
}

#[test]
#[should_panic(expected = "check_poq: core_sk and pow_nonce must have SECRET_LEN elements")]
fn digest_length_core_sk_panics() {
    let (p, mut w) = build::<GlP2>(Core);
    w.core_sk = vec![p3_goldilocks::Goldilocks::ONE; GlP2::DIGEST_LEN];
    let _ = check_poq::<GlP2>(&p, &w);
}

#[test]
#[should_panic(expected = "check_poq: core_sk and pow_nonce must have SECRET_LEN elements")]
fn short_pow_nonce_panics_for_a_core_node() {
    let (p, mut w) = build::<GlP2>(Core);
    w.pow_nonce.pop();
    let _ = check_poq::<GlP2>(&p, &w);
}

#[test]
#[should_panic(expected = "public_key: sk must have SECRET_LEN elements")]
fn digest_length_nf_key_panics() {
    let (p, mut w) = build::<GlP2>(Leader);
    w.pol.nf_key = vec![p3_goldilocks::Goldilocks::ONE; GlP2::DIGEST_LEN];
    let _ = check_poq::<GlP2>(&p, &w);
}

#[test]
#[should_panic(expected = "public_key: sk must have SECRET_LEN elements")]
fn digest_length_staking_sk_panics_for_a_pow_node() {
    let (p, mut w) = build::<GlP2>(Pow);
    w.pol.staking_sk = vec![p3_goldilocks::Goldilocks::ONE; GlP2::DIGEST_LEN];
    let _ = check_poq::<GlP2>(&p, &w);
}

#[test]
#[should_panic(
    expected = "check_poq: core_root, pol_epoch_nonce and pol_eligible_aged must have DIGEST_LEN elements"
)]
fn short_public_digest_panics() {
    let (mut p, w) = build::<GlP2>(Core);
    p.pol_eligible_aged.0.pop();
    let _ = check_poq::<GlP2>(&p, &w);
}

/// A witness of another shape panics even when a violation comes first.
#[test]
#[should_panic(expected = "check_poq: core_path must have CORE_DEPTH levels")]
fn shape_panics_before_violations() {
    let (mut p, mut w) = build::<GlP2>(Pow);
    p.pol_t0 = vrf_order::<GlP2>();
    w.core_path.nodes.push(zero::<GlP2>());
    w.core_path.selectors.push(false);
    let _ = check_poq::<GlP2>(&p, &w);
}
