//! The ZKTransfer circuit (spec §6, `zkTransfer(4, 8, 40)`): one AIR per
//! suite proving the statement of §6.5 with the obligations of §2.6 O2
//! (C1, C4, C5 limb-wise), O4 (e), (g) (the output nonce's right input, the
//! nullifier key's reads) and O5 (C2, C3 on every element).
//!
//! # Public values (O6)
//!
//! `encoding::transfer_public_layout`: `inputs_active` (4), `outputs_active` (8),
//! `tx_cm_root` (`D`), `msg` (5 / 11, bound by the transcript only), then
//! `N_0 … N_3`, `C_0 … C_7` (`D` each) and `excess_value` (`K` = 3 / 5
//! limbs of `b` = 32 / 16 bits).
//!
//! # The circuit, constraint by constraint
//!
//! - Flags: every `a_i`, `b_j` is a bit (`assert_bool`).
//! - Range (§6.5 Range, O1): every limb of every input and output value,
//!   and of `excess_value`, is range-checked to `b` bits.
//! - Per input `i`, active or not (§6.4): `nf_key_i` = elements `0..SE` of
//!   `hash(NF_KDF_V1, spending_sk_i)` (O4 (g): no other element has a
//!   port), `pk_i = hash(KDF, nf_key_i)`, `cm_i = hash(NOTE_CM_V1,
//!   value_i ‖ nonce_i ‖ pk_i ‖ stake_pk_i)`, `root_i` its 40-level path
//!   (Merkle calls linked to `cm_i`'s call, bits boolean in the hash part),
//!   `nf_i = hash(NOTE_NF_V1, cm_i ‖ nf_key_i)`; `N_{i,e} = a_i · nf_{i,e}`
//!   (one gate per element, on the public `N_i`).
//! - C1: `(1 − a_i) · value_{i,k} = 0` for every limb `k` (O2).
//! - C2: `assert_distinct_when(a_i · a_j, N_i, N_j)` for the 6 pairs `i < j`
//!   (O5: an inverse of `Σ_e s_e · (N_{i,e} − N_{j,e})`, sound for any
//!   hinted `s`).
//! - C3: `a_i · (root_{i,e} − tx_cm_root_e) = 0` for every `e < D` (O5).
//! - Seed: `hash(NONCE_SEED_V1, N_0 ‖ N_1 ‖ N_2 ‖ N_3 ‖ nonce_randomness)`
//!   on the public (masked) `N_i`. Output nonce `j`: `compress(seed,
//!   [j, 0, …, 0])`, its right input constant ports (O4 (e)).
//! - Per output `j`: `cm'_j = hash(NOTE_CM_V1, value'_j ‖ nonce'_j ‖ pk'_j ‖
//!   stake_pk'_j)`, `C_{j,e} = b_j · cm'_{j,e}`; C4: `(1 − b_j) ·
//!   value'_{j,k} = 0` for every limb `k` (O2).
//! - C5 (O2): for `k < K`, `Σ_i value_{i,k} + c_{k−1} = Σ_j value'_{j,k} +
//!   e_k + 2^b · c_k` (value limbs 0 for `k ≥ L`), `c_{−1} = c_{K−1} = 0`
//!   (constants: no wire), every other `c_k ∈ [−O, −O + 2^w)` with
//!   `w = ⌈log2(I + O)⌉` (`range_signed`). The honest carries lie in
//!   `[−O, I − 1]`; the range check proves its power-of-two superset
//!   `[−O, −O + 2^w)`, the same range when `I + O` is a power of two
//!   (`[−8, 7]` at the spec's `(I, O) = (4, 8)`, against the honest
//!   `[−8, 3]`). A column holds at most `I` input limbs and a carry on one
//!   side, `O` output limbs, an excess limb and a carry on the other: at the
//!   enforced bounds (the superset's) its sides differ by
//!   `|LHS − RHS| < (3(I + O) + 3)·2^b < p` (asserted when the circuit is
//!   built; `2^{b+6}` at `(4, 8)`), so each column holds over the integers
//!   and `Σ_i value_i = Σ_j value'_j + excess_value` exactly. No value or
//!   sum is one field element.
//!
//! # Slot counts
//!
//! `I = MAX_INPUTS = 4` and `O = MAX_OUTPUTS = 8` by default: the spec's
//! `zkTransfer(4, 8, 40)` (logos-lips). [`transfer_circuit_for`] builds the
//! circuit of any [`TransferShape`], for sizing a spec proposal; the
//! circuit of an instance is that of its shape
//! (`TransferPublic::shape`).
//!
//! `msg` is a public value with no constraint (`public_unconstrained`).

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_air::AirSuite;
use pq_primitives::{Dst, limb_layout};
use pq_statements::transfer::{
    DEPTH, TransferOutputs, TransferPublic, TransferShape, TransferViolation, TransferWitness,
    check_transfer,
};

use super::component::{BALANCE, COMMITMENTS, KEYS, MERKLE, NONCES, RANGES};
use super::encoding::{
    PublicEncodingError, check_transfer_shape, checked_digest, excess_limb_count, msg_elem_count,
    transfer_public_layout_for, transfer_public_values, transfer_witness,
};
use crate::gadgets::{
    DistinctWires, assert_distinct_when, assert_lin_folded, from_i64, gate, range_limbs,
    range_signed,
};
use crate::{
    Circuit, CircuitBuilder, CircuitConfig, HashOut, Prepared, Proof, ProveError, VerifyError, Wire,
};

/// The wires of input slot `i`.
#[derive(Clone, Debug)]
pub struct InputWires {
    /// Witness: `spending_sk_i` (`SE`).
    pub spending_sk: Vec<Wire>,
    /// Witness: `stake_pk_i`.
    pub stake_pk: Vec<Wire>,
    /// Witness: `nonce_i`.
    pub nonce: Vec<Wire>,
    /// Witness: the `L` limbs of `value_i`.
    pub value: Vec<Wire>,
    /// Witness: the path's siblings, from the leaf level up.
    pub siblings: Vec<Vec<Wire>>,
    /// Witness: the path's selectors.
    pub bits: Vec<Wire>,
    /// `hash(NF_KDF_V1, spending_sk_i)`: `nf_key_i` is its elements `0..SE`.
    pub nf_key: HashOut,
    /// `pk_i`.
    pub pk: HashOut,
    /// `cm_i`.
    pub cm: HashOut,
    /// `root_i` (the last path level).
    pub root: HashOut,
    /// `nf_i`.
    pub nf: HashOut,
    /// The row of each limb's C1 gate `(1 − a_i)·value_{i,k} = 0`.
    pub c1_rows: Vec<usize>,
    /// `root_{i,e} − tx_cm_root_e`, per element.
    pub root_diff: Vec<Wire>,
    /// The row of each element's C3 gate `a_i·(root_{i,e} − tx_cm_root_e) = 0`.
    pub c3_rows: Vec<usize>,
}

/// The wires of output slot `j`.
#[derive(Clone, Debug)]
pub struct OutputWires {
    /// Witness: `pk'_j`.
    pub pk: Vec<Wire>,
    /// Witness: `stake_pk'_j`.
    pub stake_pk: Vec<Wire>,
    /// Witness: the `L` limbs of `value'_j`.
    pub value: Vec<Wire>,
    /// `nonce'_j = compress(seed, [j, 0, …, 0])`.
    pub nonce: HashOut,
    /// `cm'_j`.
    pub cm: HashOut,
    /// The row of each limb's C4 gate `(1 − b_j)·value'_{j,k} = 0`.
    pub c4_rows: Vec<usize>,
}

/// C2 for one pair of input slots.
#[derive(Clone, Debug)]
pub struct C2Wires {
    /// The slots `(i, j)`, `i < j`.
    pub pair: (usize, usize),
    /// `a_i · a_j`.
    pub both: Wire,
    /// The distinctness gadget's hints.
    pub distinct: DistinctWires,
    /// The row of its gate `z · inv = a_i · a_j`.
    pub row: usize,
}

/// C5.
#[derive(Clone, Debug)]
pub struct C5Wires {
    /// The carries `c_0 … c_{K−2}` (hinted; `c_{K−1} = 0` has no wire).
    pub carries: Vec<Wire>,
    /// The last row of each column's equation.
    pub rows: Vec<usize>,
}

/// The wires of the ZKTransfer circuit (negative tests, costs).
#[derive(Clone, Debug)]
pub struct TransferWires {
    /// Public: `a_0 … a_3`.
    pub inputs_active: Vec<Wire>,
    /// Public: `b_0 … b_7`.
    pub outputs_active: Vec<Wire>,
    /// Public: `tx_cm_root`.
    pub tx_cm_root: Vec<Wire>,
    /// Public: `msg`'s elements (no constraint).
    pub msg: Vec<Wire>,
    /// Public: `N_0 … N_3`.
    pub nullifiers: Vec<Vec<Wire>>,
    /// Public: `C_0 … C_7`.
    pub commitments: Vec<Vec<Wire>>,
    /// Public: the `K` limbs of `excess_value`.
    pub excess: Vec<Wire>,
    /// Per input slot.
    pub inputs: Vec<InputWires>,
    /// Per output slot.
    pub outputs: Vec<OutputWires>,
    /// Witness: `nonce_randomness` (`SE`).
    pub nonce_randomness: Vec<Wire>,
    /// The nonce seed.
    pub seed: HashOut,
    /// C2, for the pairs in lexicographic order.
    pub c2: Vec<C2Wires>,
    /// C5.
    pub c5: C5Wires,
}

/// The ZKTransfer circuit with its wires.
pub struct TransferCircuit<S: AirSuite> {
    /// The circuit.
    pub circuit: Circuit<S>,
    /// Its wires.
    pub wires: TransferWires,
}

/// The ZKTransfer circuit of `S` (module documentation).
pub fn transfer_circuit<S: AirSuite>() -> Circuit<S> {
    transfer_circuit_wires::<S>().circuit
}

fn witnesses<S: AirSuite>(b: &mut CircuitBuilder<S>, n: usize) -> Vec<Wire> {
    (0..n).map(|_| b.witness()).collect()
}

/// `(1 − flag)·v = 0`, i.e. `v − flag·v = 0`: one gate; returns its row.
fn zero_unless<S: AirSuite>(b: &mut CircuitBuilder<S>, flag: Wire, v: Wire) -> usize {
    let (zero, one) = (S::F::ZERO, S::F::ONE);
    let row = b.num_gate_rows();
    gate(b, -one, [zero, one, zero, zero], zero, [flag, v, v, v]);
    row
}

/// `out = flag·x` on every element: one gate `flag·x_e − out_e = 0` each.
fn masked<S: AirSuite>(b: &mut CircuitBuilder<S>, flag: Wire, x: &[Wire], out: &[Wire]) {
    let (zero, one) = (S::F::ZERO, S::F::ONE);
    for (&x, &o) in x.iter().zip(out) {
        gate(b, one, [zero, zero, -one, zero], zero, [flag, x, o, o]);
    }
}

/// C2 (spec §6.5, O5): for every pair `i < j` of slots, in lexicographic
/// order, `a_i ∧ a_j ⇒ N_i ≠ N_j`, by
/// `assert_distinct_when(a_i · a_j, N_i, N_j)`. `active` must be bits
/// (constrained by the caller).
pub fn assert_active_nullifiers_distinct<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    active: &[Wire],
    nullifiers: &[Vec<Wire>],
) -> Vec<C2Wires> {
    assert_eq!(active.len(), nullifiers.len(), "one flag per nullifier");
    let mut out = Vec::new();
    for i in 0..active.len() {
        for j in i + 1..active.len() {
            let c2 = b.scoped(&format!("pair ({i}, {j})"), |b| {
                let both = b.mul(active[i], active[j]);
                let distinct = assert_distinct_when(b, both, &nullifiers[i], &nullifiers[j]);
                C2Wires {
                    pair: (i, j),
                    both,
                    distinct,
                    // The gadget's last gate.
                    row: b.num_gate_rows() - 1,
                }
            });
            out.push(c2);
        }
    }
    out
}

/// The signed integer of a carry: `[x]` or `[x] − p`, whichever is nearer 0.
fn signed<F: PrimeField64>(x: F) -> i128 {
    let v = i128::from(x.as_canonical_u64());
    let p = i128::from(F::ORDER_U64);
    if v > p / 2 { v - p } else { v }
}

/// C5 (spec §2.6 O2): the `K` column equations with signed carries in
/// `[−O, −O + 2^w)`, `w = ⌈log2(I + O)⌉` (module documentation), and the
/// last carry 0. `ins[i]`, `outs[j]`: the `L` value limbs of each of the
/// `I` and `O` slots; `excess`: the `K` limbs of `excess_value`. The limbs
/// must be range-checked to `bits` bits (the caller's). Panics if a column's
/// two sides could differ by `p` or more.
fn balance<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    ins: &[Vec<Wire>],
    outs: &[Vec<Wire>],
    excess: &[Wire],
    bits: usize,
) -> C5Wires {
    let (one, zero) = (S::F::ONE, S::F::ZERO);
    let k = excess.len();
    // The honest carries lie in [−O, I − 1]; the range check proves their
    // power-of-two superset [−O, −O + 2^w), w = ⌈log2(I + O)⌉.
    let span = (ins.len() + outs.len()).next_power_of_two() as i64;
    let (carry_lo, carry_hi) = (-(outs.len() as i64), span - 1 - outs.len() as i64);
    let bound = (3 * (ins.len() + outs.len()) as u128 + 3) << bits;
    assert!(
        bound < u128::from(S::F::ORDER_U64),
        "C5: {} inputs and {} outputs overflow a column",
        ins.len(),
        outs.len()
    );
    let mut c5 = C5Wires {
        carries: Vec::with_capacity(k - 1),
        rows: Vec::with_capacity(k),
    };
    let mut carry_in: Option<Wire> = None;
    for (col, &e_k) in excess.iter().enumerate() {
        let col_ins: Vec<Wire> = ins.iter().filter_map(|v| v.get(col).copied()).collect();
        let col_outs: Vec<Wire> = outs.iter().filter_map(|v| v.get(col).copied()).collect();
        let mut terms: Vec<(S::F, Wire)> = col_ins.iter().map(|&w| (one, w)).collect();
        terms.extend(carry_in.map(|c| (one, c)));
        terms.extend(col_outs.iter().map(|&w| (-one, w)));
        terms.push((-one, e_k));
        let carry = (col + 1 < k).then(|| {
            // The honest carry: ⌊(Σ ins + c_in − Σ outs − e_k) / 2^b⌋, exact
            // for an honest witness.
            let (n_in, has_cin, n_out) = (col_ins.len(), carry_in.is_some(), col_outs.len());
            let mut inputs = col_ins.clone();
            inputs.extend(carry_in);
            inputs.extend(&col_outs);
            inputs.push(e_k);
            b.hint1(&inputs, move |v| {
                let mut s: i128 = v[..n_in].iter().map(|&x| signed(x)).sum();
                let mut at = n_in;
                if has_cin {
                    s += signed(v[at]);
                    at += 1;
                }
                s -= v[at..at + n_out].iter().map(|&x| signed(x)).sum::<i128>();
                s -= signed(v[at + n_out]);
                from_i64(i64::try_from(s >> bits).expect("a small carry"))
            })
        });
        if let Some(c) = carry {
            terms.push((-S::F::from_u64(1 << bits), c));
        }
        b.scoped(&format!("column {col}"), |b| {
            assert_lin_folded(b, &terms, zero);
            c5.rows.push(b.num_gate_rows() - 1);
            if let Some(c) = carry {
                b.scoped("carry range", |b| range_signed(b, c, carry_lo, carry_hi));
                c5.carries.push(c);
            }
        });
        carry_in = carry;
    }
    c5
}

/// The ZKTransfer circuit of `S`, with its wires (module documentation), at
/// the spec's `(4, 8)` slots.
pub fn transfer_circuit_wires<S: AirSuite>() -> TransferCircuit<S> {
    transfer_circuit_wires_for::<S>(TransferShape::DEFAULT)
}

/// The ZKTransfer circuit of `S` with `shape`'s slot counts. Panics as
/// [`transfer_circuit_wires_for`].
pub fn transfer_circuit_for<S: AirSuite>(shape: TransferShape) -> Circuit<S> {
    transfer_circuit_wires_for::<S>(shape).circuit
}

/// The ZKTransfer circuit of `S` with `shape`'s slot counts, with its wires.
/// Panics for no input or output slot, or for so many slots that a C5
/// column could wrap (`(3(I + O) + 3)·2^b ≥ p`: more than 10 836 slots on
/// KoalaBear).
pub fn transfer_circuit_wires_for<S: AirSuite>(shape: TransferShape) -> TransferCircuit<S> {
    assert!(
        shape.inputs > 0 && shape.outputs > 0,
        "a ZKTransfer has input and output slots"
    );
    let TransferShape {
        inputs: max_inputs,
        outputs: max_outputs,
    } = shape;
    let (d, se) = (S::DIGEST_LEN, S::SECRET_LEN);
    let (l, bits) = limb_layout::<S::F>();
    let bits = bits as usize;
    let k = excess_limb_count::<S::F>();
    let mut b = CircuitBuilder::<S>::new();

    // Public values (O6): §6.1, then §6.3, in the encodings of §2.5.
    let inputs_active = b.public(max_inputs);
    let outputs_active = b.public(max_outputs);
    let tx_cm_root = b.public(d);
    let msg = b.public_unconstrained(msg_elem_count::<S::F>());
    let nullifiers: Vec<Vec<Wire>> = (0..max_inputs).map(|_| b.public(d)).collect();
    let commitments: Vec<Vec<Wire>> = (0..max_outputs).map(|_| b.public(d)).collect();
    let excess = b.public(k);
    debug_assert_eq!(
        b.program.n_public,
        transfer_public_layout_for::<S>(shape).len,
        "the public layout"
    );

    // Flags are bits; excess_value's limbs are below 2^b.
    b.scoped(RANGES, |b| {
        b.scoped("flags", |b| {
            for &flag in inputs_active.iter().chain(&outputs_active) {
                b.assert_bool(flag);
            }
        });
        b.scoped("Range / excess_value", |b| range_limbs(b, &excess, bits));
    });

    // Inputs (§6.4), active or not.
    let mut inputs = Vec::with_capacity(max_inputs);
    for (i, &a) in inputs_active.iter().enumerate() {
        let spending_sk = witnesses(&mut b, se);
        let stake_pk = witnesses(&mut b, d);
        let nonce = witnesses(&mut b, d);
        let value = witnesses(&mut b, l);
        let siblings: Vec<Vec<Wire>> = (0..DEPTH).map(|_| witnesses(&mut b, d)).collect();
        let path_bits = witnesses(&mut b, DEPTH);

        let input = format!("input {i}");
        b.scoped(&format!("{RANGES} / Range / {input} value"), |b| {
            range_limbs(b, &value, bits);
        });
        let c1_rows = b.scoped(&format!("{RANGES} / C1 / {input}"), |b| {
            value.iter().map(|&v| zero_unless(b, a, v)).collect()
        });

        let keys = format!("{KEYS} / {input}");
        let nf_key = b.scoped(&format!("{keys} / nf_key"), |b| {
            b.hash(Dst::NfKdfV1, &spending_sk)
        });
        // O4 (g): only elements 0..SE of the nullifier-key digest are read.
        let key = nf_key.digest[..se].to_vec();
        let pk = b.scoped(&format!("{keys} / pk"), |b| b.hash(Dst::Kdf, &key));
        let cm_input = [&value[..], &nonce, &pk.digest, &stake_pk].concat();
        let cm = b.scoped(&format!("{COMMITMENTS} / {input} / cm"), |b| {
            b.hash(Dst::NoteCmV1, &cm_input)
        });
        let root = b.scoped(&format!("{MERKLE} / {input}"), |b| {
            b.merkle_root(&cm, &siblings, &path_bits)
        });
        let nf = b.scoped(&format!("{keys} / nf"), |b| {
            b.hash(Dst::NoteNfV1, &[&cm.digest[..], &key].concat())
        });

        // N_i = a_i · nf_i.
        b.scoped(&format!("{keys} / N mask"), |b| {
            masked(b, a, &nf.digest, &nullifiers[i]);
        });

        // C3: a_i · (root_{i,e} − tx_cm_root_e) = 0 on every element.
        let (zero, one) = (S::F::ZERO, S::F::ONE);
        let mut root_diff = Vec::with_capacity(d);
        let mut c3_rows = Vec::with_capacity(d);
        b.scoped(&format!("{MERKLE} / {input} / C3 root check"), |b| {
            for (&r, &t) in root.digest.iter().zip(&tx_cm_root) {
                let delta = b.sub(r, t);
                c3_rows.push(b.num_gate_rows());
                gate(b, one, [zero; 4], zero, [a, delta, delta, delta]);
                root_diff.push(delta);
            }
        });

        inputs.push(InputWires {
            spending_sk,
            stake_pk,
            nonce,
            value,
            siblings,
            bits: path_bits,
            nf_key,
            pk,
            cm,
            root,
            nf,
            c1_rows,
            root_diff,
            c3_rows,
        });
    }

    // C2 on the public (masked) nullifiers.
    let c2 = b.scoped(&format!("{KEYS} / C2"), |b| {
        assert_active_nullifiers_distinct(b, &inputs_active, &nullifiers)
    });

    // Output witnesses, then the nonce randomness (witness order of §6.2).
    let out_witness: Vec<[Vec<Wire>; 3]> = (0..max_outputs)
        .map(|_| {
            [
                witnesses(&mut b, d),
                witnesses(&mut b, d),
                witnesses(&mut b, l),
            ]
        })
        .collect();
    let nonce_randomness = witnesses(&mut b, se);

    // The nonce seed on the masked nullifiers.
    let seed_input: Vec<Wire> = nullifiers
        .iter()
        .flatten()
        .chain(&nonce_randomness)
        .copied()
        .collect();
    let seed = b.scoped(&format!("{NONCES} / seed"), |b| {
        b.hash(Dst::NonceSeedV1, &seed_input)
    });

    let mut outputs = Vec::with_capacity(max_outputs);
    for (j, ([pk, stake_pk, value], &flag)) in
        out_witness.into_iter().zip(&outputs_active).enumerate()
    {
        let output = format!("output {j}");
        b.scoped(&format!("{RANGES} / Range / {output} value"), |b| {
            range_limbs(b, &value, bits);
        });
        let c4_rows = b.scoped(&format!("{RANGES} / C4 / {output}"), |b| {
            value.iter().map(|&v| zero_unless(b, flag, v)).collect()
        });
        // O4 (e): the right input [j, 0, …, 0], constant ports.
        let mut right = vec![b.constant(S::F::ZERO); d];
        right[0] = b.constant(S::F::from_usize(j));
        let nonce = b.scoped(&format!("{NONCES} / {output} nonce"), |b| {
            b.compress(&seed.digest, &right)
        });
        let cm_input = [&value[..], &nonce.digest, &pk, &stake_pk].concat();
        let cm = b.scoped(&format!("{COMMITMENTS} / {output} / cm'"), |b| {
            b.hash(Dst::NoteCmV1, &cm_input)
        });
        // C_j = b_j · cm'_j.
        b.scoped(&format!("{COMMITMENTS} / {output} / C mask"), |b| {
            masked(b, flag, &cm.digest, &commitments[j]);
        });
        outputs.push(OutputWires {
            pk,
            stake_pk,
            value,
            nonce,
            cm,
            c4_rows,
        });
    }

    // C5.
    let ins: Vec<Vec<Wire>> = inputs.iter().map(|x| x.value.clone()).collect();
    let outs: Vec<Vec<Wire>> = outputs.iter().map(|x| x.value.clone()).collect();
    let c5 = b.scoped(&format!("{BALANCE} / C5"), |b| {
        balance(b, &ins, &outs, &excess, bits)
    });

    TransferCircuit {
        circuit: b.build(),
        wires: TransferWires {
            inputs_active,
            outputs_active,
            tx_cm_root,
            msg,
            nullifiers,
            commitments,
            excess,
            inputs,
            outputs,
            nonce_randomness,
            seed,
            c2,
            c5,
        },
    }
}

/// Why [`prove_transfer`] produced no proof; `P` is the prover's error (prover
/// A's zero-knowledge wrappers, `pq_prover::statements`, use
/// `pq_prover::ZkProveError`).
#[derive(Debug)]
pub enum TransferProveError<P = ProveError> {
    /// A public input has no encoding or does not fit the circuit:
    /// `tx_cm_root` of another length
    /// ([`PublicEncodingError::DigestLength`]), or flag vectors of other
    /// slot counts than the circuit's ([`PublicEncodingError::SlotCount`]).
    /// The outputs are `check_transfer`'s, so they always encode.
    Malformed(PublicEncodingError),
    /// The instance violates the statement (`check_transfer`).
    Statement(TransferViolation),
    /// The prover failed.
    Prove(P),
}

/// Why [`verify_transfer`] rejected a proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TransferVerifyError {
    /// A public input or output has no encoding, an `excess_value` exceeds
    /// any sum of the input values, or the slot counts are not the
    /// circuit's (Review Focus 5: an `Err`, never a panic).
    Malformed(PublicEncodingError),
    /// The circuit's verifier rejected the proof.
    Verify(VerifyError),
}

/// The public values of a ZKTransfer instance and its outputs.
pub type TransferInstance<F> = super::Instance<F, TransferOutputs<F>>;

/// The public values of a ZKTransfer instance and its outputs: the encoding
/// checks and `check_transfer` before any proof, for the spec's `(4, 8)`
/// slots ([`transfer_instance_for`]).
pub fn transfer_instance<S: AirSuite, P>(
    public: &TransferPublic<S::F>,
    witness: &TransferWitness<S::F>,
) -> Result<TransferInstance<S::F>, TransferProveError<P>> {
    transfer_instance_for::<S, P>(TransferShape::DEFAULT, public, witness)
}

/// [`transfer_instance`] for a circuit of `shape`: a public of other slot
/// counts is [`PublicEncodingError::SlotCount`] (`Err`, before
/// `check_transfer`, which panics on a witness of other slot counts than the
/// public's).
pub fn transfer_instance_for<S: AirSuite, P>(
    shape: TransferShape,
    public: &TransferPublic<S::F>,
    witness: &TransferWitness<S::F>,
) -> Result<TransferInstance<S::F>, TransferProveError<P>> {
    checked_digest::<S>("tx_cm_root", 0, &public.tx_cm_root.0)
        .map_err(TransferProveError::Malformed)?;
    if public.shape() != shape {
        let (field, expected, got) = if public.inputs_active.len() != shape.inputs {
            ("inputs_active", shape.inputs, public.inputs_active.len())
        } else {
            ("outputs_active", shape.outputs, public.outputs_active.len())
        };
        return Err(TransferProveError::Malformed(
            PublicEncodingError::SlotCount {
                field,
                expected,
                got,
            },
        ));
    }
    let outputs = check_transfer::<S>(public, witness).map_err(TransferProveError::Statement)?;
    let publics =
        transfer_public_values::<S>(public, &outputs).map_err(TransferProveError::Malformed)?;
    Ok((publics, outputs))
}

/// The public values a ZKTransfer verifier of a circuit of `shape` checks a
/// proof against: `public` and `outputs` must have `shape`'s slot counts
/// ([`check_transfer_shape`]: the shape is the verifier's own, never the
/// input's), then their encoding ([`transfer_public_values`]). Malformed
/// input is an `Err`, never a panic.
pub fn transfer_verifier_publics<S: AirSuite>(
    shape: TransferShape,
    public: &TransferPublic<S::F>,
    outputs: &TransferOutputs<S::F>,
) -> Result<Vec<S::F>, TransferVerifyError> {
    check_transfer_shape(shape, public, outputs).map_err(TransferVerifyError::Malformed)?;
    transfer_public_values::<S>(public, outputs).map_err(TransferVerifyError::Malformed)
}

/// The ZKTransfer circuit of `S` with its prover data and verifier key under
/// one configuration, built once ([`Prepared`]): repeated proofs and
/// verifications pay no circuit build and no preprocessed commitment. Its
/// slot counts are fixed when it is built: an instance or outputs of other
/// slot counts is an `Err`.
pub struct PreparedTransfer<S: AirSuite, SC: CircuitConfig<S>> {
    prepared: Prepared<S, SC>,
    shape: TransferShape,
}

impl<S: AirSuite, SC: CircuitConfig<S>> PreparedTransfer<S, SC> {
    /// The circuit ([`transfer_circuit`], the spec's `(4, 8)` slots) under
    /// `config`.
    pub fn new(config: SC) -> Result<Self, ProveError> {
        Self::new_for(TransferShape::DEFAULT, config)
    }

    /// The circuit with `shape`'s slot counts ([`transfer_circuit_for`])
    /// under `config`. Panics for a shape without input or output slots, or
    /// with so many slots whose C5 column could wrap (`(3(I + O) + 3)·2^b ≥ p`: more than
    /// 10 836 slots on KoalaBear).
    pub fn new_for(shape: TransferShape, config: SC) -> Result<Self, ProveError> {
        let prepared = Prepared::new(transfer_circuit_for::<S>(shape), config)?;
        Ok(Self { prepared, shape })
    }

    /// The prepared circuit.
    pub fn prepared(&self) -> &Prepared<S, SC> {
        &self.prepared
    }

    /// The slot counts of the prepared circuit.
    pub fn shape(&self) -> TransferShape {
        self.shape
    }

    /// [`prove_transfer`] with the prepared circuit.
    pub fn prove(
        &self,
        public: &TransferPublic<S::F>,
        witness: &TransferWitness<S::F>,
    ) -> Result<(Proof<SC>, TransferOutputs<S::F>), TransferProveError> {
        let (publics, outputs) = transfer_instance_for::<S, _>(self.shape, public, witness)?;
        let proof = self
            .prepared
            .prove(&publics, &transfer_witness::<S>(witness))
            .map_err(TransferProveError::Prove)?;
        Ok((proof, outputs))
    }

    /// [`verify_transfer`] with the prepared verifier key: `public` and
    /// `outputs` of other slot counts than the prepared circuit's are an
    /// `Err`.
    pub fn verify(
        &self,
        public: &TransferPublic<S::F>,
        outputs: &TransferOutputs<S::F>,
        proof: &Proof<SC>,
    ) -> Result<(), TransferVerifyError> {
        let publics = transfer_verifier_publics::<S>(self.shape, public, outputs)?;
        self.prepared
            .verify(&publics, proof)
            .map_err(TransferVerifyError::Verify)
    }
}

/// A proof of the ZKTransfer statement for `public` and `witness`, with
/// its outputs: the outputs are `check_transfer`'s, the public values
/// [`transfer_public_values`], the witness [`transfer_witness`], the circuit
/// the spec's `(4, 8)` slots ([`prove_transfer_for`] for another shape). A
/// public of other slot counts is an `Err`; a witness of another shape
/// panics (spec §6.2: it is not a witness of the statement). One-shot: it
/// builds the circuit and its prover data on every call;
/// [`PreparedTransfer`] builds them once.
pub fn prove_transfer<S: AirSuite, SC: CircuitConfig<S>>(
    config: &SC,
    public: &TransferPublic<S::F>,
    witness: &TransferWitness<S::F>,
) -> Result<(Proof<SC>, TransferOutputs<S::F>), TransferProveError> {
    prove_transfer_for::<S, SC>(TransferShape::DEFAULT, config, public, witness)
}

/// [`prove_transfer`] with the circuit of `shape` (the caller's parameter,
/// never read from the instance). Panics for a shape without input or
/// output slots, or with so many slots whose C5 column could wrap (`(3(I + O) + 3)·2^b ≥ p`: more than
/// 10 836 slots on KoalaBear).
pub fn prove_transfer_for<S: AirSuite, SC: CircuitConfig<S>>(
    shape: TransferShape,
    config: &SC,
    public: &TransferPublic<S::F>,
    witness: &TransferWitness<S::F>,
) -> Result<(Proof<SC>, TransferOutputs<S::F>), TransferProveError> {
    let (publics, outputs) = transfer_instance_for::<S, _>(shape, public, witness)?;
    let proof = transfer_circuit_for::<S>(shape)
        .prove(config, &publics, &transfer_witness::<S>(witness))
        .map_err(TransferProveError::Prove)?;
    Ok((proof, outputs))
}

/// Verifies a ZKTransfer proof of `public` with the outputs `outputs`
/// against the spec's `(4, 8)` circuit ([`verify_transfer_for`] for another
/// shape): the verifier key comes from the statement, the suite and the
/// configuration alone. Malformed input — a digest of another length, an
/// `excess_value` with no encoding or `≥ 2^66` (above any sum of 4 input
/// values), slot vectors of other lengths than the
/// circuit's (a nullifier presented as a commitment among them) — is an
/// `Err`, never a panic. One-shot, as [`prove_transfer`]:
/// [`PreparedTransfer::verify`] reuses the key.
pub fn verify_transfer<S: AirSuite, SC: CircuitConfig<S>>(
    config: &SC,
    public: &TransferPublic<S::F>,
    outputs: &TransferOutputs<S::F>,
    proof: &Proof<SC>,
) -> Result<(), TransferVerifyError> {
    verify_transfer_for::<S, SC>(TransferShape::DEFAULT, config, public, outputs, proof)
}

/// [`verify_transfer`] against the circuit of `shape` (the verifier's
/// parameter, never read from the instance): `public` and `outputs` of
/// other slot counts are an `Err`. Panics for a shape without input or
/// output slots, or with so many slots whose C5 column could wrap (`(3(I + O) + 3)·2^b ≥ p`: more than
/// 10 836 slots on KoalaBear).
pub fn verify_transfer_for<S: AirSuite, SC: CircuitConfig<S>>(
    shape: TransferShape,
    config: &SC,
    public: &TransferPublic<S::F>,
    outputs: &TransferOutputs<S::F>,
    proof: &Proof<SC>,
) -> Result<(), TransferVerifyError> {
    let publics = transfer_verifier_publics::<S>(shape, public, outputs)?;
    transfer_circuit_for::<S>(shape)
        .verify(config, &publics, proof)
        .map_err(TransferVerifyError::Verify)
}
