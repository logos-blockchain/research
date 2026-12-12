//! Cross-statement test: notes flow between ZKTransfer, PoL and PoQ over one
//! ledger, with the default keys of the wallet standard (logos-lips
//! `wallet-technical-standard.md` § "Staking Keys", "Leader Reward Notes"):
//! `staking_sk = nf_key`, so that `stake_pk = pk` (cold staking), and the
//! leader reward note paid to the `pk` of the note that leads. Runs for all
//! four suites.

mod common;

use common::{random_digest, random_secret};
use num_bigint::BigUint;
use pq_primitives::{
    Digest, GlP2, GlRpo, ImtError, KbP2, KbRpo, MerklePath, Suite, lottery_constants, wins,
};
use pq_statements::ledger::Ledger;
use pq_statements::notes::{
    lottery_ticket, nonce_seed, note_commitment, note_nullifier, nullifier_key, output_nonce,
    public_key, reward_nonce,
};
use pq_statements::pol::{PolPublic, PolWitness, check_pol};
use pq_statements::poq::{PoqPolBranch, QuotaRole, build_poq, check_poq};
use pq_statements::transfer::{
    DEPTH, MAX_INPUTS, MAX_OUTPUTS, TransferInput, TransferOutput, TransferPublic, TransferWitness,
    build_transfer, check_transfer,
};
use rand::rngs::SmallRng;
use rand::{Rng, RngExt, SeedableRng};

/// The note set every note of the test lives in.
const SET: usize = 0;

/// A note of the ledger, as its owner knows it.
struct Note<F> {
    value: u64,
    nonce: Digest<F>,
    /// Index in the commitment tree of [`SET`].
    index: u64,
}

/// A wallet with the default keys: `staking_sk = nf_key`, so that
/// `stake_pk = pk`.
struct Wallet<F> {
    spending_sk: Vec<F>,
    nf_key: Vec<F>,
    pk: Digest<F>,
}

fn wallet<S: Suite>(rng: &mut impl Rng) -> Wallet<S::F> {
    let spending_sk = random_secret::<S>(rng);
    let nf_key = nullifier_key::<S>(&spending_sk);
    let pk = public_key::<S>(&nf_key);
    Wallet {
        spending_sk,
        nf_key,
        pk,
    }
}

/// Commitment of a note of `wallet` with its default staking key.
fn commitment<S: Suite>(wallet: &Wallet<S::F>, note: &Note<S::F>) -> Digest<S::F> {
    note_commitment::<S>(note.value, &note.nonce, &wallet.pk, &wallet.pk)
}

/// A path of random nodes and selectors (an inactive input needs no valid
/// path).
fn random_path<S: Suite>(rng: &mut impl Rng) -> MerklePath<S::F> {
    MerklePath {
        nodes: (0..DEPTH).map(|_| random_digest::<S>(rng)).collect(),
        selectors: (0..DEPTH).map(|_| rng.random()).collect(),
    }
}

/// A transfer of `wallet` spending `notes` of [`SET`] to `outputs`, checked; the ledger then records it (its
/// nullifiers spent, its output commitments appended). Returns the notes
/// created, in output order.
fn transfer<S: Suite>(
    rng: &mut impl Rng,
    ledger: &mut Ledger<S>,
    wallet: &Wallet<S::F>,
    notes: &[&Note<S::F>],
    outputs: &[TransferOutput<S::F>],
) -> Vec<Note<S::F>> {
    let inputs: [TransferInput<S::F>; MAX_INPUTS] = std::array::from_fn(|i| match notes.get(i) {
        Some(note) => TransferInput {
            spending_sk: wallet.spending_sk.clone(),
            stake_pk: wallet.pk.clone(),
            nonce: note.nonce.clone(),
            value: note.value,
            path: ledger.cm_path(SET, note.index),
        },
        None => TransferInput {
            spending_sk: random_secret::<S>(rng),
            stake_pk: random_digest::<S>(rng),
            nonce: random_digest::<S>(rng),
            value: 0,
            path: random_path::<S>(rng),
        },
    });
    let outs: [TransferOutput<S::F>; MAX_OUTPUTS] = std::array::from_fn(|j| match outputs.get(j) {
        Some(output) => output.clone(),
        None => TransferOutput {
            pk: random_digest::<S>(rng),
            stake_pk: random_digest::<S>(rng),
            value: 0,
        },
    });
    let public = TransferPublic {
        inputs_active: (0..MAX_INPUTS).map(|i| i < notes.len()).collect(),
        outputs_active: (0..MAX_OUTPUTS).map(|j| j < outputs.len()).collect(),
        tx_cm_root: ledger.set(SET).cm_root(),
        msg: [7; 32],
    };
    let witness = TransferWitness {
        inputs: inputs.to_vec(),
        outputs: outs.to_vec(),
        nonce_randomness: random_secret::<S>(rng),
    };
    let out = check_transfer::<S>(&public, &witness).expect("honest transfer");
    // The nullifiers are those of the notes under the wallet's nullifier key.
    for (note, nf) in notes.iter().zip(&out.nullifiers) {
        assert_eq!(
            *nf,
            note_nullifier::<S>(&commitment::<S>(wallet, note), &wallet.nf_key)
        );
    }
    for nf in &out.nullifiers[..notes.len()] {
        ledger.spend(SET, nf.clone()).expect("an unspent note");
    }
    let seed = nonce_seed::<S>(&out.nullifiers, &witness.nonce_randomness);
    (0..outputs.len())
        .map(|j| Note {
            value: outputs[j].value,
            nonce: output_nonce::<S>(&seed, j as u32),
            index: ledger.append_note(SET, out.commitments[j].clone()),
        })
        .collect()
}

/// Lottery constants for an inferred total stake of a quarter of `value`, a
/// random epoch nonce, and the first slot from a random one at which the note
/// `cm` of `value`, staked with `staking_sk`, wins.
fn winning_slot<S: Suite>(
    rng: &mut impl Rng,
    cm: &Digest<S::F>,
    value: u64,
    staking_sk: &[S::F],
) -> (BigUint, BigUint, Digest<S::F>, u64) {
    let (t0, t1) = lottery_constants::<S>(value / 4);
    let epoch_nonce = random_digest::<S>(rng);
    let mut slot = rng.random_range(0..1 << 40);
    while !wins::<S>(
        &lottery_ticket::<S>(&epoch_nonce, slot, cm, staking_sk),
        value,
        &t0,
        &t1,
    ) {
        slot += 1;
    }
    (t0, t1, epoch_nonce, slot)
}

/// A PoL of `note` of `wallet`, staked with `staking_sk = nf_key`, with
/// `aged` as the aged state and `latest` as the latest state, paying the
/// reward to the wallet's `pk`. Checked; returns the reward note (not yet in
/// the ledger) and its commitment.
fn lead<S: Suite>(
    rng: &mut impl Rng,
    aged: &Ledger<S>,
    latest: &Ledger<S>,
    wallet: &Wallet<S::F>,
    note: &Note<S::F>,
) -> (Note<S::F>, Digest<S::F>) {
    let cm = commitment::<S>(wallet, note);
    let staking_sk = wallet.nf_key.clone(); // cold staking
    let (t0, t1, epoch_nonce, slot) = winning_slot::<S>(rng, &cm, note.value, &staking_sk);
    let nf = note_nullifier::<S>(&cm, &wallet.nf_key);
    let low = latest.low_leaf(SET, &nf).expect("the note is unspent");
    let reward_value = rng.random_range(1 << 20..1 << 40);
    let reward_randomness = random_secret::<S>(rng);
    let public = PolPublic {
        slot,
        epoch_nonce,
        t0,
        t1,
        eligible_aged: aged.eligible_root(),
        eligible_latest: latest.eligible_root(),
        msg: [9; 32],
        reward_value,
    };
    let aged_set_path = aged.set_path(SET);
    let witness = PolWitness {
        nf_key: wallet.nf_key.clone(),
        staking_sk,
        value: note.value,
        nonce: note.nonce.clone(),
        set_selectors: aged_set_path.selectors,
        cm_aged_path: aged.cm_path(SET, note.index),
        nf_root_aged: aged.set(SET).nf_root(),
        set_aged_path: aged_set_path.nodes,
        low_leaf_nf: low.low_nf,
        low_leaf_next_nf: low.next_nf,
        low_leaf_path: low.path,
        cm_root_latest: latest.set(SET).cm_root(),
        set_latest_path: latest.set_path(SET).nodes,
        reward_public_key: wallet.pk.clone(),
        reward_randomness: reward_randomness.clone(),
    };
    let out = check_pol::<S>(&public, &witness).expect("cold-staked note leads");
    let reward = Note {
        value: reward_value,
        nonce: reward_nonce::<S>(slot, &reward_randomness),
        index: u64::MAX, // set when the ledger records it
    };
    // The reward note is a note of the wallet with its default keys.
    assert_eq!(out.reward_commitment, commitment::<S>(wallet, &reward));
    (reward, out.reward_commitment)
}

/// A PoQ of a leader with `note` of `wallet`, staked with
/// `staking_sk = nf_key`, in the aged state `aged`. Checked.
fn quota_as_leader<S: Suite>(
    rng: &mut impl Rng,
    aged: &Ledger<S>,
    wallet: &Wallet<S::F>,
    note: &Note<S::F>,
) {
    let cm = commitment::<S>(wallet, note);
    let staking_sk = wallet.nf_key.clone();
    let (t0, t1, epoch_nonce, slot) = winning_slot::<S>(rng, &cm, note.value, &staking_sk);
    let nf = note_nullifier::<S>(&cm, &wallet.nf_key);
    let low = aged.low_leaf(SET, &nf).expect("unspent at the freeze");
    let set_path = aged.set_path(SET);
    // The core and PoW branches of an honest leader instance; the PoL
    // branch and its public inputs replaced by this note's.
    let (mut p, mut w) = build_poq::<S>(rng, QuotaRole::Leader);
    p.pol_epoch_nonce = epoch_nonce;
    p.pol_t0 = t0;
    p.pol_t1 = t1;
    p.pol_window_first_slot = slot.saturating_sub(5);
    p.pol_window_last_slot = slot.saturating_add(5);
    p.pol_eligible_aged = aged.eligible_root();
    w.pol = PoqPolBranch {
        pol_sl: slot,
        nf_key: wallet.nf_key.clone(),
        staking_sk,
        value: note.value,
        nonce: note.nonce.clone(),
        set_selectors: set_path.selectors,
        cm_aged_path: aged.cm_path(SET, note.index),
        set_aged_path: set_path.nodes,
        low_leaf_nf: low.low_nf,
        low_leaf_next_nf: low.next_nf,
        low_leaf_path: low.path,
    };
    check_poq::<S>(&p, &w).expect("a leader note created by a transfer");
}

fn notes_flow_between_statements<S: Suite>() {
    let mut rng = SmallRng::seed_from_u64(0xe2e);
    let alice = wallet::<S>(&mut rng);

    // A funding note of the builder's ledger, spent by its owner to pay
    // Alice with her default keys (stake_pk = pk).
    let (mut ledger, p, mut w) = build_transfer::<S>(&mut rng, 1, 1);
    let value = rng.random_range(1 << 20..1 << 40);
    assert!(w.inputs[0].value >= value);
    w.outputs[0] = TransferOutput {
        pk: alice.pk.clone(),
        stake_pk: alice.pk.clone(),
        value,
    };
    let out = check_transfer::<S>(&p, &w).expect("funding transfer");
    ledger.spend(SET, out.nullifiers[0].clone()).unwrap();
    let seed = nonce_seed::<S>(&out.nullifiers, &w.nonce_randomness);
    let paid = Note {
        value,
        nonce: output_nonce::<S>(&seed, 0),
        index: ledger.append_note(SET, out.commitments[0].clone()),
    };
    assert_eq!(out.commitments[0], commitment::<S>(&alice, &paid));

    // (c) PoQ: the transferred note is a leader note at a freeze.
    let freeze = ledger.snapshot();
    quota_as_leader::<S>(&mut rng, &freeze, &alice, &paid);

    // (a) PoL: Alice leads with the transferred note, cold staked
    // (staking_sk = nf_key), against a latest state one decoy later.
    let aged = ledger.snapshot();
    ledger.append_note(SET, random_digest::<S>(&mut rng));
    let (mut reward, reward_cm) = lead::<S>(&mut rng, &aged, &ledger, &alice, &paid);
    // Block execution adds the reward note to the ledger.
    reward.index = ledger.append_note(SET, reward_cm);

    // (b) PoL and PoQ: the reward note leads in turn, cold staked with the
    // same key.
    let aged = ledger.snapshot();
    let _ = lead::<S>(&mut rng, &aged, &ledger, &alice, &reward);
    quota_as_leader::<S>(&mut rng, &aged, &alice, &reward);

    // (a), (b) ZKTransfer: Alice spends both notes with her spending key.
    let bob = wallet::<S>(&mut rng);
    let created = transfer::<S>(
        &mut rng,
        &mut ledger,
        &alice,
        &[&paid, &reward],
        &[paid.value, reward.value].map(|value| TransferOutput {
            pk: bob.pk.clone(),
            stake_pk: bob.pk.clone(),
            value,
        }),
    );
    // The nullifiers PoL proved absent are those the transfer spent: the
    // notes no longer have a low leaf.
    for note in [&paid, &reward] {
        let nf = note_nullifier::<S>(&commitment::<S>(&alice, note), &alice.nf_key);
        assert_eq!(ledger.low_leaf(SET, &nf), Err(ImtError::AlreadyPresent));
    }
    // Bob's notes lead and are spent in turn.
    let aged = ledger.snapshot();
    let _ = lead::<S>(&mut rng, &aged, &ledger, &bob, &created[0]);
    transfer::<S>(
        &mut rng,
        &mut ledger,
        &bob,
        &created.iter().collect::<Vec<_>>(),
        &[],
    );
}

macro_rules! suite_tests {
    ($($m:ident => $S:ty),* $(,)?) => {$(
        mod $m {
            use super::*;
            #[test] fn notes_flow_between_statements() { super::notes_flow_between_statements::<$S>() }
        }
    )*};
}

suite_tests! {
    gl_p2 => GlP2,
    gl_rpo => GlRpo,
    kb_p2 => KbP2,
    kb_rpo => KbRpo,
}
