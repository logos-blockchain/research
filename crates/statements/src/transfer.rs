//! ZKTransfer (spec §6): the relation of `mantle/transfer.circom`
//! (`zkTransfer(4, 8, 40)`) over digests, and a builder of honest instances.
//!
//! The slot counts are parameters ([`TransferShape`]): the default is the
//! spec's `(4, 8)` ([`MAX_INPUTS`], [`MAX_OUTPUTS`]), fixed by the logos-lips
//! `zkTransfer(4, 8, 40)`; another shape is a spec proposal, kept here for
//! sizing it. An instance's shape is the length of its flag vectors.
//!
//! `check_transfer` checks a statement natively and returns its outputs, or
//! the first violated constraint in the order of spec §6. A witness of another
//! shape (path or digest lengths, slot counts other than the public's) is not
//! a witness of the statement: the checker panics on it.

use std::fmt;

use p3_field::PrimeCharacteristicRing;
use pq_primitives::{Digest, MerklePath, Suite, path_root};
use rand::{Rng, RngExt};

use crate::ledger::{Ledger, NOTE_SET_DEPTH};
use crate::notes::{
    nonce_seed, note_commitment, note_nullifier, nullifier_key, output_nonce, public_key,
};
use crate::random::{random_digest, random_elems};

/// Input slots of the spec's ZKTransfer (`zkTransfer(4, 8, 40)`).
pub const MAX_INPUTS: usize = 4;
/// Output slots of the spec's ZKTransfer.
pub const MAX_OUTPUTS: usize = 8;

/// The slot counts of a ZKTransfer statement: `(4, 8)` by default
/// ([`TransferShape::DEFAULT`]), any other only as a spec proposal.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TransferShape {
    /// Input slots (at least 1).
    pub inputs: usize,
    /// Output slots (at least 1).
    pub outputs: usize,
}

impl TransferShape {
    /// The spec's `(4, 8)`.
    pub const DEFAULT: Self = Self {
        inputs: MAX_INPUTS,
        outputs: MAX_OUTPUTS,
    };
}

impl Default for TransferShape {
    fn default() -> Self {
        Self::DEFAULT
    }
}
/// Depth of the commitment tree of `tx_cm_root`.
pub const DEPTH: usize = 40;

const _: () = assert!(DEPTH == NOTE_SET_DEPTH);

/// Public inputs, in the circom order (`transfer.circom:158`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TransferPublic<F> {
    /// One flag per input slot: the shape's `inputs`.
    pub inputs_active: Vec<bool>,
    /// One flag per output slot: the shape's `outputs`.
    pub outputs_active: Vec<bool>,
    pub tx_cm_root: Digest<F>,
    /// The transaction hash the proof binds to; no constraint uses it.
    pub msg: [u8; 32],
}

impl<F> TransferPublic<F> {
    /// The instance's slot counts: its flag vectors' lengths.
    pub fn shape(&self) -> TransferShape {
        TransferShape {
            inputs: self.inputs_active.len(),
            outputs: self.outputs_active.len(),
        }
    }
}

/// A note spent by the transfer, with its path to `tx_cm_root`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TransferInput<F> {
    pub spending_sk: Vec<F>,
    pub stake_pk: Digest<F>,
    pub nonce: Digest<F>,
    pub value: u64,
    pub path: MerklePath<F>,
}

/// A note created by the transfer; its nonce is derived (spec §5.2).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TransferOutput<F> {
    pub pk: Digest<F>,
    pub stake_pk: Digest<F>,
    pub value: u64,
}

/// Private witness.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TransferWitness<F> {
    /// One per input slot.
    pub inputs: Vec<TransferInput<F>>,
    /// One per output slot.
    pub outputs: Vec<TransferOutput<F>>,
    pub nonce_randomness: Vec<F>,
}

/// Statement outputs: the input nullifiers and the output commitments, each
/// the zero digest in an inactive slot, and the excess value.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TransferOutputs<F> {
    /// One per input slot.
    pub nullifiers: Vec<Digest<F>>,
    /// One per output slot.
    pub commitments: Vec<Digest<F>>,
    pub excess_value: u128,
}

/// A violated constraint, with the slots involved.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TransferViolation {
    /// An inactive input has a non-zero value.
    InactiveInputHasValue(usize),
    /// An inactive output has a non-zero value.
    InactiveOutputHasValue(usize),
    /// The commitment of an active input is not under `tx_cm_root`.
    InputNotInTree(usize),
    /// Two active inputs `(i, j)`, `i < j`, have the same nullifier.
    DuplicateNullifier(usize, usize),
    /// The outputs hold more value than the inputs.
    Unbalanced,
}

impl fmt::Display for TransferViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InactiveInputHasValue(i) => write!(f, "inactive input {i} has a value"),
            Self::InactiveOutputHasValue(i) => write!(f, "inactive output {i} has a value"),
            Self::InputNotInTree(i) => write!(f, "input {i} is not under tx_cm_root"),
            Self::DuplicateNullifier(i, j) => {
                write!(f, "inputs {i} and {j} have the same nullifier")
            }
            Self::Unbalanced => f.write_str("outputs exceed inputs"),
        }
    }
}

impl std::error::Error for TransferViolation {}

/// Checks the ZKTransfer statement (spec §6.5) and returns its outputs, or the
/// first violation in this order: inactive input with a value (by slot),
/// duplicate active nullifiers (by `(i, j)`, lexicographic), active input not
/// under `tx_cm_root` (by slot), inactive output with a value (by slot),
/// unbalanced. `msg` takes no part. Panics on a witness of another shape:
/// paths of other than [`DEPTH`] levels, digests or secrets of other lengths,
/// slot counts other than the public's.
pub fn check_transfer<S: Suite>(
    p: &TransferPublic<S::F>,
    w: &TransferWitness<S::F>,
) -> Result<TransferOutputs<S::F>, TransferViolation> {
    use TransferViolation::*;

    assert_eq!(
        p.tx_cm_root.0.len(),
        S::DIGEST_LEN,
        "check_transfer: tx_cm_root must have DIGEST_LEN elements"
    );
    let TransferShape {
        inputs: n_inputs,
        outputs: n_outputs,
    } = p.shape();
    assert!(
        w.inputs.len() == n_inputs && w.outputs.len() == n_outputs,
        "check_transfer: the witness must have the public's slot counts"
    );
    assert!(
        w.inputs
            .iter()
            .all(|i| i.path.nodes.len() == DEPTH && i.path.selectors.len() == DEPTH),
        "check_transfer: input paths must have DEPTH levels"
    );
    let zero = Digest(vec![S::F::ZERO; S::DIGEST_LEN]);

    // Every input is derived, active or not (transfer.circom:41-68); its
    // nullifier is masked to zero when inactive (:72), and its root computed
    // (:84-95), compared only when active (:97).
    let derived: Vec<_> = (0..n_inputs)
        .map(|i| {
            let input = &w.inputs[i];
            let nf_key = nullifier_key::<S>(&input.spending_sk);
            let pk = public_key::<S>(&nf_key);
            let cm = note_commitment::<S>(input.value, &input.nonce, &pk, &input.stake_pk);
            let nf = note_nullifier::<S>(&cm, &nf_key);
            let root = path_root::<S>(&cm, &input.path);
            (nf, root)
        })
        .collect();
    let nullifiers: Vec<Digest<S::F>> = (0..n_inputs)
        .map(|i| {
            if p.inputs_active[i] {
                derived[i].0.clone()
            } else {
                zero.clone()
            }
        })
        .collect();

    // 1. Inactive inputs have value 0 (:70).
    if let Some(i) = (0..n_inputs).find(|&i| !p.inputs_active[i] && w.inputs[i].value != 0) {
        return Err(InactiveInputHasValue(i));
    }
    // 2. Active nullifiers are pairwise distinct (:75-80, DistinctWhenActive).
    for i in 0..n_inputs {
        for j in i + 1..n_inputs {
            if p.inputs_active[i] && p.inputs_active[j] && nullifiers[i] == nullifiers[j] {
                return Err(DuplicateNullifier(i, j));
            }
        }
    }
    // 3. Active inputs are under tx_cm_root (:97).
    if let Some(i) = (0..n_inputs).find(|&i| p.inputs_active[i] && derived[i].1 != p.tx_cm_root) {
        return Err(InputNotInTree(i));
    }

    // Output nonces from the masked nullifiers (:101-116); every output is
    // derived (:124-128), its commitment masked to zero when inactive (:131).
    let seed = nonce_seed::<S>(&nullifiers, &w.nonce_randomness);
    let commitments = (0..n_outputs)
        .map(|i| {
            let out = &w.outputs[i];
            let nonce = output_nonce::<S>(&seed, i as u32);
            let cm = note_commitment::<S>(out.value, &nonce, &out.pk, &out.stake_pk);
            if p.outputs_active[i] {
                cm
            } else {
                zero.clone()
            }
        })
        .collect();

    // 4. Inactive outputs have value 0 (:130).
    if let Some(i) = (0..n_outputs).find(|&i| !p.outputs_active[i] && w.outputs[i].value != 0) {
        return Err(InactiveOutputHasValue(i));
    }
    // 5. Σ inputs ≥ Σ outputs; the excess is the difference (:136-155).
    let in_sum: u128 = w.inputs.iter().map(|i| u128::from(i.value)).sum();
    let out_sum: u128 = w.outputs.iter().map(|o| u128::from(o.value)).sum();
    let excess_value = in_sum.checked_sub(out_sum).ok_or(Unbalanced)?;

    Ok(TransferOutputs {
        nullifiers,
        commitments,
        excess_value,
    })
}

/// An honest instance: a ledger with one note set holding the `n_in` input
/// notes among decoys, inputs active in slots `0..n_in`, outputs active in
/// slots `0..n_out`, and `tx_cm_root` the set's commitment root. Input values
/// are uniform `u64`s; the output values sum to at most the input sum.
/// Inactive slots have value 0, random keys and nonce, and (inputs) a random
/// path. Panics unless `n_in ≤ MAX_INPUTS` and `n_out ≤ MAX_OUTPUTS`.
pub fn build_transfer<S: Suite>(
    rng: &mut impl Rng,
    n_in: usize,
    n_out: usize,
) -> (Ledger<S>, TransferPublic<S::F>, TransferWitness<S::F>) {
    assert!(
        n_in <= MAX_INPUTS && n_out <= MAX_OUTPUTS,
        "build_transfer: at most MAX_INPUTS inputs and MAX_OUTPUTS outputs"
    );
    build_transfer_shaped(rng, TransferShape::DEFAULT, n_in, n_out)
}

/// [`build_transfer`] for the slot counts of `shape`. Panics unless
/// `n_in ≤ shape.inputs` and `n_out ≤ shape.outputs`.
pub fn build_transfer_shaped<S: Suite>(
    rng: &mut impl Rng,
    shape: TransferShape,
    n_in: usize,
    n_out: usize,
) -> (Ledger<S>, TransferPublic<S::F>, TransferWitness<S::F>) {
    assert!(
        n_in <= shape.inputs && n_out <= shape.outputs,
        "build_transfer: at most the shape's inputs and outputs"
    );
    let mut ledger = Ledger::<S>::new();
    let set = ledger.add_set();

    // Inputs, each after a decoy, and a last decoy.
    let mut inputs: Vec<TransferInput<S::F>> = (0..shape.inputs)
        .map(|i| TransferInput {
            spending_sk: random_elems::<S>(rng, S::SECRET_LEN),
            stake_pk: random_digest::<S>(rng),
            nonce: random_digest::<S>(rng),
            value: if i < n_in { rng.random() } else { 0 },
            path: MerklePath {
                nodes: (0..DEPTH).map(|_| random_digest::<S>(rng)).collect(),
                selectors: (0..DEPTH).map(|_| rng.random()).collect(),
            },
        })
        .collect();
    let mut indices = Vec::with_capacity(n_in);
    for input in &inputs[..n_in] {
        ledger.append_note(set, random_digest::<S>(rng));
        let pk = public_key::<S>(&nullifier_key::<S>(&input.spending_sk));
        let cm = note_commitment::<S>(input.value, &input.nonce, &pk, &input.stake_pk);
        indices.push(ledger.append_note(set, cm));
    }
    ledger.append_note(set, random_digest::<S>(rng));
    for (input, &index) in inputs.iter_mut().zip(&indices) {
        input.path = ledger.cm_path(set, index);
    }

    // Output values: a random total of at most the input sum (and of what
    // n_out values of 64 bits hold), split at random.
    let max = u128::from(u64::MAX);
    let in_sum: u128 = inputs.iter().map(|i| u128::from(i.value)).sum();
    let mut rem = rng.random_range(0..=in_sum.min(n_out as u128 * max));
    let outputs = (0..shape.outputs)
        .map(|i| {
            let value = if i < n_out {
                let rest = (n_out - 1 - i) as u128 * max;
                let v = rng.random_range(rem.saturating_sub(rest)..=rem.min(max));
                rem -= v;
                v as u64
            } else {
                0
            };
            TransferOutput {
                pk: random_digest::<S>(rng),
                stake_pk: random_digest::<S>(rng),
                value,
            }
        })
        .collect();
    debug_assert_eq!(rem, 0);

    let mut msg = [0u8; 32];
    rng.fill_bytes(&mut msg);
    let public = TransferPublic {
        inputs_active: (0..shape.inputs).map(|i| i < n_in).collect(),
        outputs_active: (0..shape.outputs).map(|i| i < n_out).collect(),
        tx_cm_root: ledger.set(set).cm_root(),
        msg,
    };
    let witness = TransferWitness {
        inputs,
        outputs,
        nonce_randomness: random_elems::<S>(rng, S::SECRET_LEN),
    };
    (ledger, public, witness)
}
