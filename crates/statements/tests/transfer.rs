//! Tests of the ZKTransfer relation (spec §6). Every behavioural test runs for
//! all four suites.

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::Goldilocks;
use pq_primitives::{Digest, GlP2, GlRpo, KbP2, KbRpo, MerklePath, Suite, path_root};
use pq_statements::notes::{
    nonce_seed, note_commitment, note_nullifier, nullifier_key, output_nonce, public_key,
};
use pq_statements::transfer::{
    DEPTH, MAX_INPUTS, MAX_OUTPUTS, TransferOutputs, TransferPublic, TransferViolation,
    TransferWitness, build_transfer, check_transfer,
};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

type Public<S> = TransferPublic<<S as Suite>::F>;
type Witness<S> = TransferWitness<<S as Suite>::F>;

fn rng() -> SmallRng {
    SmallRng::seed_from_u64(0x7a11)
}

fn zero<S: Suite>() -> Digest<S::F> {
    Digest::new::<S>(vec![S::F::ZERO; S::DIGEST_LEN])
}

fn random_elems<S: Suite>(rng: &mut SmallRng, n: usize) -> Vec<S::F> {
    (0..n)
        .map(|_| S::F::from_u64(rng.random_range(0..S::F::ORDER_U64)))
        .collect()
}

fn build<S: Suite>(n_in: usize, n_out: usize) -> (Public<S>, Witness<S>) {
    let (_, p, w) = build_transfer::<S>(&mut rng(), n_in, n_out);
    (p, w)
}

fn input_sum<S: Suite>(w: &Witness<S>) -> u128 {
    w.inputs.iter().map(|i| u128::from(i.value)).sum()
}

/// Sets the values of the outputs `0..n` to sum to `total` (each at most
/// `u64::MAX`), the other outputs to zero.
fn set_output_sum<S: Suite>(w: &mut Witness<S>, n: usize, total: u128) {
    let mut rem = total;
    for (i, out) in w.outputs.iter_mut().enumerate() {
        out.value = if i < n {
            let v = rem.min(u128::from(u64::MAX));
            rem -= v;
            v as u64
        } else {
            0
        };
    }
    assert_eq!(rem, 0, "total too large for {n} outputs");
}

/// The statement outputs recomputed from the derivations of spec §5.
fn recompute<S: Suite>(p: &Public<S>, w: &Witness<S>) -> TransferOutputs<S::F> {
    let nullifiers: [Digest<S::F>; MAX_INPUTS] = std::array::from_fn(|i| {
        let input = &w.inputs[i];
        let nf_key = nullifier_key::<S>(&input.spending_sk);
        let pk = public_key::<S>(&nf_key.0);
        let cm = note_commitment::<S>(input.value, &input.nonce, &pk, &input.stake_pk);
        if p.inputs_active[i] {
            assert_eq!(path_root::<S>(&cm, &input.path), p.tx_cm_root);
            note_nullifier::<S>(&cm, &nf_key)
        } else {
            zero::<S>()
        }
    });
    let seed = nonce_seed::<S>(&nullifiers, &w.nonce_randomness);
    let commitments = std::array::from_fn(|i| {
        let out = &w.outputs[i];
        let nonce = output_nonce::<S>(&seed, i as u32);
        if p.outputs_active[i] {
            note_commitment::<S>(out.value, &nonce, &out.pk, &out.stake_pk)
        } else {
            zero::<S>()
        }
    });
    let out_sum: u128 = w.outputs.iter().map(|o| u128::from(o.value)).sum();
    TransferOutputs {
        nullifiers,
        commitments,
        excess_value: input_sum::<S>(w) - out_sum,
    }
}

// ---------------------------------------------------------------- honest

fn honest_transfers_pass<S: Suite>() {
    for (n_in, n_out) in [(1, 1), (4, 8), (2, 3), (0, 1), (1, 0), (0, 0)] {
        let (ledger, p, w) = build_transfer::<S>(&mut rng(), n_in, n_out);
        assert_eq!(
            p.inputs_active,
            std::array::from_fn(|i| i < n_in),
            "({n_in}, {n_out})"
        );
        assert_eq!(p.outputs_active, std::array::from_fn(|i| i < n_out));
        assert_eq!(ledger.num_sets(), 1);
        assert_eq!(p.tx_cm_root, ledger.set(0).cm_root());
        // The set holds decoys besides the inputs.
        assert!(ledger.set(0).cm_count() > n_in as u64);
        for input in &w.inputs {
            assert_eq!(input.path.nodes.len(), DEPTH);
            assert_eq!(input.path.selectors.len(), DEPTH);
        }

        let out = check_transfer::<S>(&p, &w).expect("honest transfer");
        assert_eq!(out, recompute::<S>(&p, &w), "({n_in}, {n_out})");
        for i in 0..MAX_INPUTS {
            assert_eq!(out.nullifiers[i] == zero::<S>(), i >= n_in);
        }
        for i in 0..MAX_OUTPUTS {
            assert_eq!(out.commitments[i] == zero::<S>(), i >= n_out);
        }
    }
}

/// Spending exactly the input sum leaves no excess; the sums are `u128`
/// (four inputs of `u64::MAX` overflow a `u64`).
fn exact_balance_has_no_excess<S: Suite>() {
    let (p, mut w) = build::<S>(4, 8);
    let total = input_sum::<S>(&w);
    set_output_sum::<S>(&mut w, 8, total);
    let out = check_transfer::<S>(&p, &w).unwrap();
    assert_eq!(out.excess_value, 0);
    assert_eq!(out, recompute::<S>(&p, &w));
}

/// Review Focus 2: an inactive input needs no Merkle path.
fn inactive_input_needs_no_path<S: Suite>() {
    let (p, mut w) = build::<S>(2, 3);
    let expected = check_transfer::<S>(&p, &w).unwrap();
    w.inputs[2].path = MerklePath {
        nodes: vec![zero::<S>(); DEPTH],
        selectors: vec![false; DEPTH],
    };
    assert_eq!(check_transfer::<S>(&p, &w), Ok(expected));
    // The path is wrong: the input fails once active (its value is 0, so the
    // sums still balance).
    let mut p = p;
    p.inputs_active[2] = true;
    assert_eq!(
        check_transfer::<S>(&p, &w),
        Err(TransferViolation::InputNotInTree(2))
    );
}

/// The keys and nonce of an inactive input reach no output: its nullifier is
/// masked before the nonce seed.
fn inactive_input_keys_are_masked<S: Suite>() {
    let mut rng = rng();
    let (p, mut w) = build::<S>(2, 3);
    let expected = check_transfer::<S>(&p, &w).unwrap();
    w.inputs[3].spending_sk = random_elems::<S>(&mut rng, S::SECRET_LEN);
    w.inputs[3].nonce = Digest::new::<S>(random_elems::<S>(&mut rng, S::DIGEST_LEN));
    assert_eq!(check_transfer::<S>(&p, &w), Ok(expected));
}

/// The output nonces depend on `nonce_randomness`: changing it changes every
/// active output commitment and nothing else.
fn nonce_randomness_changes_every_output<S: Suite>() {
    let mut rng = rng();
    for (n_in, n_out) in [(4, 8), (2, 3)] {
        let (p, mut w) = build::<S>(n_in, n_out);
        let before = check_transfer::<S>(&p, &w).unwrap();
        w.nonce_randomness[0] += S::F::ONE;
        let after = check_transfer::<S>(&p, &w).unwrap();
        assert_eq!(after.nullifiers, before.nullifiers);
        assert_eq!(after.excess_value, before.excess_value);
        for i in 0..MAX_OUTPUTS {
            if i < n_out {
                assert_ne!(after.commitments[i], before.commitments[i], "output {i}");
            } else {
                assert_eq!(after.commitments[i], zero::<S>());
            }
        }
        w.nonce_randomness = random_elems::<S>(&mut rng, S::SECRET_LEN);
        let other = check_transfer::<S>(&p, &w).unwrap();
        for i in 0..n_out {
            assert_ne!(other.commitments[i], before.commitments[i], "output {i}");
        }
    }
}

/// The output nonces are distinct, so equal active outputs have distinct
/// commitments.
fn equal_outputs_have_distinct_commitments<S: Suite>() {
    let (p, mut w) = build::<S>(2, 3);
    w.outputs[1] = w.outputs[0].clone();
    let out = check_transfer::<S>(&p, &w).unwrap();
    assert_ne!(out.commitments[0], out.commitments[1]);
}

// ---------------------------------------------------------------- violations

fn inactive_input_with_value_fails<S: Suite>() {
    let (p, mut w) = build::<S>(2, 3);
    w.inputs[3].value = 1;
    assert_eq!(
        check_transfer::<S>(&p, &w),
        Err(TransferViolation::InactiveInputHasValue(3))
    );
}

fn inactive_output_with_value_fails<S: Suite>() {
    let (p, mut w) = build::<S>(2, 3);
    w.outputs[5].value = 1;
    assert_eq!(
        check_transfer::<S>(&p, &w),
        Err(TransferViolation::InactiveOutputHasValue(5))
    );
}

fn tampered_path_fails<S: Suite>() {
    let (p, mut w) = build::<S>(2, 3);
    w.inputs[1].path.nodes[7].0[0] += S::F::ONE;
    assert_eq!(
        check_transfer::<S>(&p, &w),
        Err(TransferViolation::InputNotInTree(1))
    );
    // A flipped selector too.
    let (p, mut w) = build::<S>(2, 3);
    w.inputs[0].path.selectors[0] ^= true;
    assert_eq!(
        check_transfer::<S>(&p, &w),
        Err(TransferViolation::InputNotInTree(0))
    );
}

fn duplicate_input_fails<S: Suite>() {
    let (p, mut w) = build::<S>(2, 3);
    w.inputs[1] = w.inputs[0].clone();
    assert_eq!(
        check_transfer::<S>(&p, &w),
        Err(TransferViolation::DuplicateNullifier(0, 1))
    );
    let (p, mut w) = build::<S>(4, 8);
    w.inputs[3] = w.inputs[1].clone();
    assert_eq!(
        check_transfer::<S>(&p, &w),
        Err(TransferViolation::DuplicateNullifier(1, 3))
    );
}

fn overspending_fails<S: Suite>() {
    for (n_in, n_out) in [(1, 1), (4, 8), (2, 3)] {
        let (p, mut w) = build::<S>(n_in, n_out);
        let total = input_sum::<S>(&w) + 1;
        if total > n_out as u128 * u128::from(u64::MAX) {
            continue; // not reachable with n_out outputs of 64 bits
        }
        set_output_sum::<S>(&mut w, n_out, total);
        assert_eq!(
            check_transfer::<S>(&p, &w),
            Err(TransferViolation::Unbalanced),
            "({n_in}, {n_out})"
        );
    }
}

/// With every violation present, `check_transfer` reports them in the order
/// of spec §6; removing each in turn reveals the next.
fn violations_in_order<S: Suite>() {
    let (p, honest) = build::<S>(2, 3);
    let mut w = honest.clone();
    w.inputs[3].value = 1;
    w.inputs[1] = w.inputs[0].clone();
    w.inputs[0].path.nodes[0].0[0] += S::F::ONE;
    set_output_sum::<S>(&mut w, 3, input_sum::<S>(&honest) + 2);
    w.outputs[6].value = 1;

    use TransferViolation::*;
    assert_eq!(check_transfer::<S>(&p, &w), Err(InactiveInputHasValue(3)));
    w.inputs[3].value = 0;
    assert_eq!(check_transfer::<S>(&p, &w), Err(DuplicateNullifier(0, 1)));
    w.inputs[1] = honest.inputs[1].clone();
    assert_eq!(check_transfer::<S>(&p, &w), Err(InputNotInTree(0)));
    w.inputs[0] = honest.inputs[0].clone();
    assert_eq!(check_transfer::<S>(&p, &w), Err(InactiveOutputHasValue(6)));
    w.outputs[6].value = 0;
    assert_eq!(check_transfer::<S>(&p, &w), Err(Unbalanced));
}

macro_rules! suite_tests {
    ($($m:ident => $S:ty),* $(,)?) => {$(
        mod $m {
            use super::*;
            #[test] fn honest_transfers_pass() { super::honest_transfers_pass::<$S>() }
            #[test] fn exact_balance_has_no_excess() { super::exact_balance_has_no_excess::<$S>() }
            #[test] fn inactive_input_needs_no_path() { super::inactive_input_needs_no_path::<$S>() }
            #[test] fn inactive_input_keys_are_masked() { super::inactive_input_keys_are_masked::<$S>() }
            #[test] fn nonce_randomness_changes_every_output() { super::nonce_randomness_changes_every_output::<$S>() }
            #[test] fn equal_outputs_have_distinct_commitments() { super::equal_outputs_have_distinct_commitments::<$S>() }
            #[test] fn inactive_input_with_value_fails() { super::inactive_input_with_value_fails::<$S>() }
            #[test] fn inactive_output_with_value_fails() { super::inactive_output_with_value_fails::<$S>() }
            #[test] fn tampered_path_fails() { super::tampered_path_fails::<$S>() }
            #[test] fn duplicate_input_fails() { super::duplicate_input_fails::<$S>() }
            #[test] fn overspending_fails() { super::overspending_fails::<$S>() }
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
#[should_panic(expected = "build_transfer: at most MAX_INPUTS inputs and MAX_OUTPUTS outputs")]
fn build_too_many_inputs_panics() {
    let _ = build_transfer::<GlP2>(&mut rng(), MAX_INPUTS + 1, 1);
}

#[test]
#[should_panic(expected = "build_transfer: at most MAX_INPUTS inputs and MAX_OUTPUTS outputs")]
fn build_too_many_outputs_panics() {
    let _ = build_transfer::<GlP2>(&mut rng(), 1, MAX_OUTPUTS + 1);
}

#[test]
#[should_panic(expected = "check_transfer: input paths must have DEPTH levels")]
fn short_path_panics() {
    let (p, mut w) = build::<GlP2>(1, 1);
    w.inputs[2].path.nodes.pop();
    w.inputs[2].path.selectors.pop();
    let _ = check_transfer::<GlP2>(&p, &w);
}

#[test]
#[should_panic(expected = "check_transfer: tx_cm_root must have DIGEST_LEN elements")]
fn short_root_panics() {
    let (mut p, w) = build::<GlP2>(1, 1);
    p.tx_cm_root.0.pop();
    let _ = check_transfer::<GlP2>(&p, &w);
}

#[test]
#[should_panic(expected = "nonce_seed: nonce_randomness must have SECRET_LEN elements")]
fn short_randomness_panics() {
    let (p, mut w) = build::<GlP2>(1, 1);
    w.nonce_randomness = vec![Goldilocks::ONE];
    let _ = check_transfer::<GlP2>(&p, &w);
}
