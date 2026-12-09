//! Tests of the ZKTransfer circuit (spec §6, §2.6 O2, O4 (e)/(g), O5, O6)
//! on the four suites.
//!
//! - Completeness: the committed vectors (`vectors/<suite>/transfer.json`)
//!   check, and the circuit's nullifier and commitment digests are
//!   `check_transfer`'s outputs; honest instances of `build_transfer` with
//!   `(n_in, n_out)` in `{(1, 1), (4, 8), (2, 5), (0, 1)}` (inactive inputs
//!   with random keys and paths; no active input at all: Review Focus 3);
//!   four inputs of `2^64 − 1` and no output (`excess_value = 4·(2^64 − 1)`,
//!   Review Focus 4).
//! - N2a: an inactive input whose limbs are those of `p` (`(1, 2^32 − 1)` /
//!   `(1, 32512, 0, 0)`), and outputs carrying `p` more than the active
//!   input: the limb-wise balance holds over the integers, C1 rejects.
//! - N2b, N2c: outputs exceeding the inputs by `p` and by 1, with every
//!   carry the field solution of its column (every column equation holds in
//!   `F_p`, the last carry 0): the carry range checks reject.
//! - N4: the second element of an output nonce's right input `[j, 0, …, 0]`
//!   (a constant port) and Jive lane `2D` of an output-nonce compression,
//!   each set non-zero with the permutation recomputed and the new nonce
//!   carried into the output commitment: rejected.
//! - N5a: `tx_cm_root` differing from an active input's root in its last,
//!   and in its first, element: C3 rejects. N5c: two active inputs of one
//!   note (equal nullifiers) are rejected whatever the distinctness hints;
//!   two active nullifiers differing in one element only are accepted.
//! - O4 (g): the nullifier key reads only elements `0..SE` of
//!   `hash(NF_KDF_V1, spending_sk)`; no other element has a cell.
//! - N6 (release): the honest proof is rejected with any element of `N_0`,
//!   one limb of `excess_value`, one element of `tx_cm_root` or one `msg`
//!   element changed, and with a `msg` one element short. The 31- and
//!   33-byte `msg` (a trailing zero byte removed or appended) have the
//!   public values of the 32-byte one (`msg_byte_length_aliases`): only
//!   the API type and prover A's transcript binding reject them
//!   (`tests/transcript.rs`).
//!
//! Negative tests build the adversarial witness by changing witness values,
//! overriding hinted wires (`trace_with_overrides`) or the permutation
//! witness, as a cheating prover would, and assert the exact `CheckError`
//! (and row). Proving tests run in release builds only.

use std::path::PathBuf;

use p3_air::BaseAir;
use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use pq_air::{AirSuite, PermutationAir};
use pq_circuit::statements::encoding::{
    MSG_BYTES, PublicEncodingError, excess_bound_bits, excess_limb_count, excess_limbs,
    msg_elem_count, msg_elems, transfer_public_layout, transfer_public_values, transfer_witness,
};
use pq_circuit::statements::transfer::{
    PreparedTransfer, TransferCircuit, TransferProveError, TransferVerifyError,
    assert_active_nullifiers_distinct, prove_transfer, prove_transfer_for, transfer_circuit_for,
    transfer_circuit_wires, verify_transfer, verify_transfer_for,
};
use pq_circuit::{
    CheckError, Circuit, CircuitBuilder, CircuitConfig, Proof, Trace, VerifyError, Wire,
    suite_config, test_config,
};
use pq_primitives::{Digest, GlP2, GlRpo, KbP2, KbRpo, bytes_to_elems, limb_layout};
use pq_statements::ledger::Ledger;
use pq_statements::notes::{
    nonce_seed, note_commitment, note_nullifier, nullifier_key, output_nonce, public_key,
};
use pq_statements::random::{random_digest, random_elems};
use pq_statements::transfer::{
    MAX_INPUTS, MAX_OUTPUTS, TransferOutputs, TransferPublic, TransferShape, TransferViolation,
    TransferWitness, build_transfer, build_transfer_shaped, check_transfer,
};
use pq_statements::vectors::read_vectors;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

type Instance<F> = (TransferPublic<F>, TransferWitness<F>);

/// A malformed `(public, outputs)` pair and its encoding error.
type Malformed<F> = (TransferPublic<F>, TransferOutputs<F>, PublicEncodingError);

fn order<S: AirSuite>() -> u64 {
    S::F::ORDER_U64
}

/// The encoding limb count and width of a 64-bit value (§2.1): `(L, b)`.
fn enc_layout<S: AirSuite>() -> (usize, usize) {
    let (l, b) = limb_layout::<S::F>();
    (l, b as usize)
}

fn vectors_dir<S: AirSuite>() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(S::NAME)
}

/// An honest instance of `build_transfer`.
fn instance<S: AirSuite>(seed: u64, n_in: usize, n_out: usize) -> Instance<S::F> {
    let mut rng = SmallRng::seed_from_u64(seed);
    let (_, p, w) = build_transfer::<S>(&mut rng, n_in, n_out);
    (p, w)
}

/// The nullifiers and commitments the statement derives from `p`, `w`
/// (spec §6.4), with no constraint checked, and `excess_value` as given:
/// the public outputs a cheating prover publishes with its witness.
fn outputs_unchecked<S: AirSuite>(
    p: &TransferPublic<S::F>,
    w: &TransferWitness<S::F>,
    excess_value: u128,
) -> TransferOutputs<S::F> {
    let zero = Digest(vec![S::F::ZERO; S::DIGEST_LEN]);
    let nullifiers: Vec<Digest<S::F>> = w
        .inputs
        .iter()
        .zip(&p.inputs_active)
        .map(|(input, &active)| {
            let nf_key = nullifier_key::<S>(&input.spending_sk);
            let pk = public_key::<S>(&nf_key);
            let cm = note_commitment::<S>(input.value, &input.nonce, &pk, &input.stake_pk);
            if active {
                note_nullifier::<S>(&cm, &nf_key)
            } else {
                zero.clone()
            }
        })
        .collect();
    let seed = nonce_seed::<S>(&nullifiers, &w.nonce_randomness);
    let commitments = w
        .outputs
        .iter()
        .zip(&p.outputs_active)
        .enumerate()
        .map(|(j, (out, &active))| {
            let nonce = output_nonce::<S>(&seed, j as u32);
            if active {
                note_commitment::<S>(out.value, &nonce, &out.pk, &out.stake_pk)
            } else {
                zero.clone()
            }
        })
        .collect();
    TransferOutputs {
        nullifiers,
        commitments,
        excess_value,
    }
}

/// The public values and witness of an honest instance.
fn honest_io<S: AirSuite>(p: &TransferPublic<S::F>, w: &TransferWitness<S::F>) -> [Vec<S::F>; 2] {
    let outputs = check_transfer::<S>(p, w).expect("an honest instance");
    [
        transfer_public_values::<S>(p, &outputs).expect("encodable"),
        transfer_witness::<S>(w),
    ]
}

fn check_with<S: AirSuite>(
    circuit: &Circuit<S>,
    publics: &[S::F],
    witness: &[S::F],
    overrides: &[(Wire, S::F)],
) -> Result<(), CheckError> {
    let trace = circuit
        .trace_with_overrides(publics, witness, overrides)
        .expect("trace");
    circuit.check(&trace, publics)
}

fn check_honest<S: AirSuite>(
    t: &TransferCircuit<S>,
    p: &TransferPublic<S::F>,
    w: &TransferWitness<S::F>,
) {
    let [publics, witness] = honest_io::<S>(p, w);
    assert_eq!(check_with(&t.circuit, &publics, &witness, &[]), Ok(()));
}

/// The value of `w` in `trace` (a wire with a cell).
fn value<S: AirSuite>(circuit: &Circuit<S>, trace: &Trace<S::F>, w: Wire) -> S::F {
    let cell = circuit.wire_cells(w)[0];
    trace.get(cell.row, cell.column)
}

fn signed<S: AirSuite>(x: S::F) -> i128 {
    let v = x.as_canonical_u64();
    if v > order::<S>() / 2 {
        i128::from(v) - i128::from(order::<S>())
    } else {
        i128::from(v)
    }
}

// ---------------------------------------------------------------------------
// Completeness

fn vectors_check<S: AirSuite>() {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.transfer;
    let outputs = check_transfer::<S>(&case.public, &case.witness).expect("honest vector");
    assert_eq!(
        outputs, case.outputs,
        "the vector's outputs are check_transfer's"
    );
    let t = transfer_circuit_wires::<S>();
    let publics = transfer_public_values::<S>(&case.public, &outputs).expect("encodable");
    let witness = transfer_witness::<S>(&case.witness);
    let trace = t.circuit.trace(&publics, &witness).expect("trace");
    assert_eq!(t.circuit.check(&trace, &publics), Ok(()));
    // The circuit computes the outputs: its nullifier and commitment
    // digests are check_transfer's (every slot of the vector is active).
    for (i, input) in t.wires.inputs.iter().enumerate() {
        let nf: Vec<S::F> = input
            .nf
            .digest
            .iter()
            .map(|&w| value(&t.circuit, &trace, w))
            .collect();
        assert_eq!(nf, outputs.nullifiers[i].0, "N_{i}");
    }
    for (j, output) in t.wires.outputs.iter().enumerate() {
        let cm: Vec<S::F> = output
            .cm
            .digest
            .iter()
            .map(|&w| value(&t.circuit, &trace, w))
            .collect();
        assert_eq!(cm, outputs.commitments[j].0, "C_{j}");
    }
    let excess: Vec<S::F> = t.wires.excess.iter().map(|&w| publics[w.index()]).collect();
    assert_eq!(
        excess,
        excess_limbs::<S::F>(outputs.excess_value).expect("encodable")
    );
}

fn random_instances_check<S: AirSuite>() {
    let t = transfer_circuit_wires::<S>();
    for (seed, (n_in, n_out)) in [(1, 1), (4, 8), (2, 5), (0, 1)].into_iter().enumerate() {
        let (p, w) = instance::<S>(seed as u64 + 10, n_in, n_out);
        check_honest(&t, &p, &w);
    }
}

/// An honest instance with inputs `0..ins.len()` active, of values `ins`,
/// under one root (with decoys), and outputs `0..outs.len()` active, of
/// values `outs`; keys, nonces and randomness from `build_transfer`.
fn custom_instance<S: AirSuite>(seed: u64, ins: &[u64], outs: &[u64]) -> Instance<S::F> {
    let mut rng = SmallRng::seed_from_u64(seed);
    let (_, p, mut w) = build_transfer::<S>(&mut rng, ins.len(), outs.len());
    let mut ledger = Ledger::<S>::new();
    let set = ledger.add_set();
    let mut indices = Vec::new();
    for (input, &v) in w.inputs.iter_mut().zip(ins) {
        input.value = v;
        let pk = public_key::<S>(&nullifier_key::<S>(&input.spending_sk));
        let cm = note_commitment::<S>(input.value, &input.nonce, &pk, &input.stake_pk);
        ledger.append_note(set, random_digest::<S>(&mut rng));
        indices.push(ledger.append_note(set, cm));
    }
    for (input, &index) in w.inputs.iter_mut().zip(&indices) {
        input.path = ledger.cm_path(set, index);
    }
    for (output, &v) in w.outputs.iter_mut().zip(outs) {
        output.value = v;
    }
    let p = TransferPublic {
        tx_cm_root: ledger.set(set).cm_root(),
        ..p
    };
    (p, w)
}

/// The C5 carries `c_0 … c_{K−2}` of an honest trace, as integers.
fn carries<S: AirSuite>(
    t: &TransferCircuit<S>,
    p: &TransferPublic<S::F>,
    w: &TransferWitness<S::F>,
) -> Vec<i128> {
    let [publics, witness] = honest_io::<S>(p, w);
    let trace = t.circuit.trace(&publics, &witness).expect("trace");
    assert_eq!(t.circuit.check(&trace, &publics), Ok(()));
    t.wires
        .c5
        .carries
        .iter()
        .map(|&c| signed::<S>(value(&t.circuit, &trace, c)))
        .collect()
}

/// Review Focus 4: the integer extremes of C5, accepted. Four inputs of
/// `2^64 − 1` and no output (`excess_value = 4·(2^64 − 1)`, carries up to
/// +3); four inputs and four outputs of `2^64 − 1` (`excess_value = 0`);
/// one input of `2^{b+3}` and eight outputs of `2^b − 1`, whose column 0
/// carry is the least the range admits, `c_0 = −8` (`c_0 + 8 = 0`).
fn extreme_values<S: AirSuite>() {
    let t = transfer_circuit_wires::<S>();
    let (_, bits) = enc_layout::<S>();
    let max = u64::MAX;

    let (p, w) = custom_instance::<S>(20, &[max; 4], &[]);
    let outputs = check_transfer::<S>(&p, &w).expect("honest");
    assert_eq!(outputs.excess_value, 4 * u128::from(max));
    let c = carries(&t, &p, &w);
    assert_eq!(c[0], 3, "column 0: 4·(2^b − 1) = e_0 + 3·2^b");

    let (p, w) = custom_instance::<S>(21, &[max; 4], &[max; 4]);
    assert_eq!(check_transfer::<S>(&p, &w).expect("honest").excess_value, 0);
    carries(&t, &p, &w);

    let (p, w) = custom_instance::<S>(22, &[1 << (bits + 3)], &[(1 << bits) - 1; 8]);
    assert_eq!(check_transfer::<S>(&p, &w).expect("honest").excess_value, 8);
    let c = carries(&t, &p, &w);
    assert_eq!(c[0], -8, "column 0: −8·(2^b − 1) − e_0 = −8·2^b");
    assert!(c[1..].iter().all(|&x| x == 0), "{c:?}");
}

// ---------------------------------------------------------------------------
// O2: N2a, N2b, N2c

/// `p` as a 64-bit value: its limbs are `(1, 2^32 − 1)` (Goldilocks) or
/// `(1, 32512, 0, 0)` (KoalaBear), each in range.
fn p_value<S: AirSuite>() -> u64 {
    order::<S>()
}

fn inactive_input_aliasing_p_rejected<S: AirSuite>() {
    let t = transfer_circuit_wires::<S>();
    let (mut p, mut w) = instance::<S>(30, 1, 1);
    let excess = check_transfer::<S>(&p, &w).expect("honest").excess_value;
    let limbs = pq_primitives::Limbs::<S::F>::from_u64(p_value::<S>()).0;
    let expected: Vec<u64> = if enc_layout::<S>().0 == 2 {
        vec![1, (1 << 32) - 1]
    } else {
        vec![1, 32512, 0, 0]
    };
    assert_eq!(
        limbs,
        expected
            .iter()
            .map(|&x| S::F::from_u64(x))
            .collect::<Vec<_>>()
    );
    // Inactive input 1 carries p; output 1 (active) carries p more.
    w.inputs[1].value = p_value::<S>();
    p.outputs_active[1] = true;
    w.outputs[1].value = p_value::<S>();
    assert_eq!(
        check_transfer::<S>(&p, &w),
        Err(TransferViolation::InactiveInputHasValue(1))
    );
    let outputs = outputs_unchecked::<S>(&p, &w, excess);
    let publics = transfer_public_values::<S>(&p, &outputs).expect("encodable");
    let witness = transfer_witness::<S>(&w);
    // The limb-wise balance holds over the integers (the alias p is on both
    // sides); C1 on limb 0 (= 1) of the inactive input is the first failure.
    assert_eq!(
        check_with(&t.circuit, &publics, &witness, &[]),
        Err(CheckError::Constraint {
            row: t.wires.inputs[1].c1_rows[0]
        })
    );
}

/// The field solution of every C5 column but the last, as overrides of the
/// carries: `c_k = (Σ_i v_{i,k} + c_{k−1} − Σ_j v'_{j,k} − e_k) · 2^{−b}`
/// in `F_p`. Also returns the last column's value in `F_p` with its carry 0
/// (zero iff the last column holds).
fn field_carries<S: AirSuite>(
    t: &TransferCircuit<S>,
    w: &TransferWitness<S::F>,
    excess: u128,
) -> (Vec<(Wire, S::F)>, S::F) {
    let (l, bits) = enc_layout::<S>();
    let k = excess_limb_count::<S::F>();
    let inv = S::F::from_u64(1 << bits).inverse();
    let limbs = |v: u64| pq_primitives::Limbs::<S::F>::from_u64(v).0;
    let mut carry = S::F::ZERO;
    let mut overrides = Vec::new();
    let mut last = S::F::ZERO;
    for (col, e) in excess_limbs::<S::F>(excess)
        .expect("encodable")
        .into_iter()
        .enumerate()
    {
        let mut s = carry - e;
        if col < l {
            s += w.inputs.iter().map(|i| limbs(i.value)[col]).sum::<S::F>();
            s -= w.outputs.iter().map(|o| limbs(o.value)[col]).sum::<S::F>();
        }
        if col + 1 == k {
            last = s;
        } else {
            carry = s * inv;
            overrides.push((t.wires.c5.carries[col], carry));
        }
    }
    // The field solution is not the integer one: some carry is outside
    // [−8, 7].
    assert!(
        overrides
            .iter()
            .any(|&(_, c)| !(-8..=7).contains(&signed::<S>(c))),
        "a field carry out of range"
    );
    (overrides, last)
}

/// Outputs `0..n` active, carrying `total` LEPTA in all (each at most
/// `2^64 − 1`), the others empty.
fn set_outputs<S: AirSuite>(
    p: &mut TransferPublic<S::F>,
    w: &mut TransferWitness<S::F>,
    total: u128,
) {
    let mut rem = total;
    for j in 0..MAX_OUTPUTS {
        let v = rem.min(u128::from(u64::MAX));
        rem -= v;
        w.outputs[j].value = v as u64;
        p.outputs_active[j] = v > 0;
    }
    assert_eq!(rem, 0);
}

/// An instance of two active inputs whose active outputs carry `surplus`
/// more, with `excess_value = excess` (no statement: `Unbalanced`), and its
/// public values and witness. The excess limbs are encoded as is
/// (`excess_limbs`), even at or above `2^66`, which `transfer_public_values`
/// refuses: these tests are of the circuit's own checks.
fn unbalanced<S: AirSuite>(
    seed: u64,
    surplus: u128,
    excess: u128,
) -> (Instance<S::F>, [Vec<S::F>; 2]) {
    let (mut p, mut w) = instance::<S>(seed, 2, 1);
    let in_sum: u128 = w.inputs.iter().map(|i| u128::from(i.value)).sum();
    set_outputs::<S>(&mut p, &mut w, in_sum + surplus);
    assert_eq!(
        check_transfer::<S>(&p, &w),
        Err(TransferViolation::Unbalanced)
    );
    let outputs = outputs_unchecked::<S>(&p, &w, 0);
    let mut publics = transfer_public_values::<S>(&p, &outputs).expect("encodable");
    let layout = transfer_public_layout::<S>();
    publics[layout.excess].copy_from_slice(&excess_limbs::<S::F>(excess).expect("encodable"));
    let witness = transfer_witness::<S>(&w);
    ((p, w), [publics, witness])
}

/// Outputs exceeding the inputs by `surplus`, `excess_value = excess`, and
/// every carry the field solution of its column: rejected by the carries'
/// range checks (the byte bus). `last_holds`: whether the last column (carry
/// 0) holds in `F_p` as well, i.e. every column equation holds.
fn field_carry_case<S: AirSuite>(seed: u64, surplus: u128, excess: u128, last_holds: bool) {
    let t = transfer_circuit_wires::<S>();
    let ((_, w), [publics, witness]) = unbalanced::<S>(seed, surplus, excess);
    let (overrides, last) = field_carries(&t, &w, excess);
    assert_eq!(last == S::F::ZERO, last_holds, "the last column in F_p");
    assert_eq!(
        check_with(&t.circuit, &publics, &witness, &overrides),
        Err(CheckError::Byte)
    );
}

/// N2b: `Σ_j value'_j = Σ_i value_i + p`, `excess_value = 0`: the single
/// field equation holds, and so does every column with its field carry.
fn field_carries_p_rejected<S: AirSuite>() {
    field_carry_case::<S>(40, u128::from(order::<S>()), 0, true);
}

/// N2c: `Σ_j value'_j = Σ_i value_i + 1`, each carry the field solution of
/// its column. Literally (`excess_value = 0`) the last column then fails in
/// `F_p` too; with `excess_value = p − 1` (≡ −1, limbs in range) every
/// column holds in `F_p`, the carry range checks alone reject.
fn field_carries_plus_one_rejected<S: AirSuite>() {
    field_carry_case::<S>(41, 1, 0, false);
    field_carry_case::<S>(42, 1, u128::from(order::<S>() - 1), true);
}

/// The last carry is 0 (O2): `Σ_j value'_j = Σ_i value_i + 1` with
/// `excess_value = 2^{bK} − 1` (every limb `2^b − 1`) satisfies every column
/// over the integers with in-range carries if the last carry may be −1
/// (`Σ_i value_i − Σ_j value'_j − excess_value = −2^{bK}`). The honest
/// carries (`c_{K−2} = −1`) are in range; the last column, whose carry is
/// the constant 0, is the only failure.
fn last_carry_rejected<S: AirSuite>() {
    let (_, bits) = enc_layout::<S>();
    let k = excess_limb_count::<S::F>();
    let excess = (1u128 << (bits * k)) - 1;
    let t = transfer_circuit_wires::<S>();
    let (_, [publics, witness]) = unbalanced::<S>(43, 1, excess);
    let trace = t.circuit.trace(&publics, &witness).expect("trace");
    let c: Vec<i128> = t
        .wires
        .c5
        .carries
        .iter()
        .map(|&w| signed::<S>(value(&t.circuit, &trace, w)))
        .collect();
    assert!(c.iter().all(|x| (-8..=7).contains(x)), "{c:?}");
    assert_eq!(c[k - 2], -1, "the carry into the last column");
    assert_eq!(
        t.circuit.check(&trace, &publics),
        Err(CheckError::Constraint {
            row: t.wires.c5.rows[k - 1]
        })
    );
}

/// Review Focus 5: public values with no encoding are an `Err` of the
/// encoder and of `prove_transfer`, never a panic (`verify_transfer`:
/// `public_values_bound`, release).
fn malformed_public_values_rejected<S: AirSuite, SC: CircuitConfig<S>>(config: &SC) {
    let d = S::DIGEST_LEN;
    let (p, w) = instance::<S>(90, 2, 2);
    let outputs = check_transfer::<S>(&p, &w).expect("honest");
    for (p, o, expected) in malformed::<S>(&p, &outputs) {
        assert_eq!(transfer_public_values::<S>(&p, &o), Err(expected));
    }
    // The largest excess below the bound encodes (`2^66 − 4`, four inputs
    // of `2^64 − 1`, is the largest a statement outputs).
    let mut o = outputs.clone();
    o.excess_value = (1 << 66) - 1;
    assert!(transfer_public_values::<S>(&p, &o).is_ok());
    let mut short = p.clone();
    short.tx_cm_root.0.pop();
    assert!(matches!(
        prove_transfer::<S, SC>(config, &short, &w),
        Err(TransferProveError::Malformed(PublicEncodingError::DigestLength {
            field: "tx_cm_root",
            expected,
            got,
            ..
        })) if expected == d && got == d - 1
    ));
}

/// The excess bound is the least power of two above `I·(2^64 − 1)`: `2^66`
/// at the spec's 4 inputs.
#[test]
fn excess_bound_of_shapes() {
    for (inputs, bits) in [
        (1, 64),
        (2, 65),
        (3, 66),
        (4, 66),
        (5, 67),
        (8, 67),
        (9, 68),
    ] {
        assert_eq!(excess_bound_bits(inputs), bits, "{inputs} inputs");
        let max_sum = inputs as u128 * u128::from(u64::MAX);
        assert!(max_sum < 1 << bits && max_sum >= 1 << (bits - 1));
    }
}

/// Malformed variants of `(p, o)`, each with its encoding error: a
/// `tx_cm_root` one element short, a nullifier one element long, a
/// commitment empty, `excess_value = 2^100`, and `2^{bK}` (the least with
/// no encoding), and `2^66`, `2^66 + 1`, `2^{bK} − 1` (an encoding, but
/// above any sum of 4 input values).
fn malformed<S: AirSuite>(
    p: &TransferPublic<S::F>,
    o: &TransferOutputs<S::F>,
) -> Vec<Malformed<S::F>> {
    let d = S::DIGEST_LEN;
    let (_, bits) = enc_layout::<S>();
    let k = excess_limb_count::<S::F>();
    let length = |field, index, got| PublicEncodingError::DigestLength {
        field,
        index,
        expected: d,
        got,
    };
    let mut cases = Vec::new();
    let mut q = p.clone();
    q.tx_cm_root.0.pop();
    cases.push((q, o.clone(), length("tx_cm_root", 0, d - 1)));
    let mut q = o.clone();
    q.nullifiers[2].0.push(S::F::ZERO);
    cases.push((p.clone(), q, length("nullifier", 2, d + 1)));
    let mut q = o.clone();
    q.commitments[7].0.clear();
    cases.push((p.clone(), q, length("commitment", 7, 0)));
    for excess in [1u128 << 100, 1u128 << (bits * k)] {
        let mut q = o.clone();
        q.excess_value = excess;
        cases.push((p.clone(), q, PublicEncodingError::ExcessOutOfRange(excess)));
    }
    for excess in [1u128 << 66, (1 << 66) + 1, (1 << (bits * k)) - 1] {
        let mut q = o.clone();
        q.excess_value = excess;
        let error = PublicEncodingError::ExcessAboveInputs {
            excess,
            inputs: 4,
            bits: 66,
        };
        cases.push((p.clone(), q, error));
    }
    cases
}

/// A relabelling: its name, the public inputs and outputs, the error.
type Relabelled<F> = (
    &'static str,
    TransferPublic<F>,
    TransferOutputs<F>,
    PublicEncodingError,
);

/// Public inputs and outputs relabelled around a `(4, 8)` instance `(p, o)`,
/// each with the slot-count error every verifier of the `(4, 8)` circuit
/// returns:
/// - the split moved by one (`N_3` presented as a commitment), and the same
///   with the flags moved too (`a_3` presented as an output flag): the flat
///   public values are those of `(p, o)`, so only the shape check stands
///   between them and a ledger that never spends `N_3`;
/// - one nullifier too many; every slot vector empty; 1000 input slots.
fn relabelled<S: AirSuite>(
    p: &TransferPublic<S::F>,
    o: &TransferOutputs<S::F>,
) -> Vec<Relabelled<S::F>> {
    let slot = |field, expected, got| PublicEncodingError::SlotCount {
        field,
        expected,
        got,
    };
    let mut split = o.clone();
    let n3 = split.nullifiers.pop().expect("four nullifiers");
    split.commitments.insert(0, n3);
    let mut shifted = p.clone();
    let a3 = shifted.inputs_active.pop().expect("four flags");
    shifted.outputs_active.insert(0, a3);
    assert_eq!(
        transfer_public_values::<S>(&shifted, &split),
        transfer_public_values::<S>(p, o),
        "the flag-shifted split encodes to the same public values"
    );
    let mut extra = o.clone();
    extra.nullifiers.push(o.nullifiers[0].clone());
    let mut empty_p = p.clone();
    empty_p.inputs_active.clear();
    empty_p.outputs_active.clear();
    let mut empty_o = o.clone();
    empty_o.nullifiers.clear();
    empty_o.commitments.clear();
    let mut big_p = p.clone();
    big_p.inputs_active = vec![true; 1000];
    let mut big_o = o.clone();
    big_o.nullifiers = vec![o.nullifiers[0].clone(); 1000];
    vec![
        ("split", p.clone(), split.clone(), slot("nullifiers", 4, 3)),
        (
            "flags and split",
            shifted,
            split,
            slot("inputs_active", 4, 3),
        ),
        (
            "extra nullifier",
            p.clone(),
            extra,
            slot("nullifiers", 4, 5),
        ),
        ("empty", empty_p, empty_o, slot("inputs_active", 4, 0)),
        ("1000 inputs", big_p, big_o, slot("inputs_active", 4, 1000)),
    ]
}

/// The public-value encoding alone rejects slot vectors that disagree
/// (one nullifier per input flag, one commitment per output flag) and empty
/// ones; it cannot see the flag-shifted split, which agrees with itself: the
/// verifiers' shape check does (`relabelled_outputs_rejected`).
fn slot_vectors_checked<S: AirSuite>() {
    let (p, w) = instance::<S>(91, 2, 3);
    let o = check_transfer::<S>(&p, &w).expect("honest");
    let slot = |field, expected, got| {
        Err(PublicEncodingError::SlotCount {
            field,
            expected,
            got,
        })
    };
    let cases = relabelled::<S>(&p, &o);
    assert_eq!(
        transfer_public_values::<S>(&cases[0].1, &cases[0].2),
        slot("nullifiers", 4, 3)
    );
    assert!(transfer_public_values::<S>(&cases[1].1, &cases[1].2).is_ok());
    assert_eq!(
        transfer_public_values::<S>(&cases[2].1, &cases[2].2),
        slot("nullifiers", 4, 5)
    );
    assert_eq!(
        transfer_public_values::<S>(&cases[3].1, &cases[3].2),
        slot("inputs_active", 1, 0)
    );
    let mut q = o.clone();
    q.commitments.pop();
    assert_eq!(
        transfer_public_values::<S>(&p, &q),
        slot("commitments", 8, 7)
    );
}

/// C1, I1: every ZKTransfer verifier of the `(4, 8)` circuit — the
/// one-shot `verify_transfer` and `PreparedTransfer::verify` — rejects every
/// relabelling of [`relabelled`] with its slot-count error, before any
/// proof check and without a panic, and an instance of another shape
/// (`(5, 9)`): the shape is the verifier's, never the input's. That
/// instance's own proof verifies with `verify_transfer_for` its shape.
fn relabelled_outputs_rejected<S: AirSuite, SC: CircuitConfig<S> + Clone>(config: &SC) {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.transfer;
    let (proof, outputs) =
        prove_transfer::<S, SC>(config, &case.public, &case.witness).expect("prover");
    let prepared = PreparedTransfer::<S, SC>::new(config.clone()).expect("prepared");
    assert_eq!(
        prepared.verify(&case.public, &outputs, &proof),
        Ok(()),
        "honest"
    );
    for (what, p, o, error) in relabelled::<S>(&case.public, &outputs) {
        let expected = Err(TransferVerifyError::Malformed(error));
        assert_eq!(
            verify_transfer::<S, SC>(config, &p, &o, &proof),
            expected,
            "{}: one-shot, {what}",
            S::NAME
        );
        assert_eq!(
            prepared.verify(&p, &o, &proof),
            expected,
            "{}: prepared, {what}",
            S::NAME
        );
    }
    let shape = TransferShape {
        inputs: 5,
        outputs: 9,
    };
    let mut rng = SmallRng::seed_from_u64(92);
    let (_, p, w) = build_transfer_shaped::<S>(&mut rng, shape, 3, 4);
    let (proof, o) = prove_transfer_for::<S, SC>(shape, config, &p, &w).expect("prover");
    let other = Err(TransferVerifyError::Malformed(
        PublicEncodingError::SlotCount {
            field: "inputs_active",
            expected: 4,
            got: 5,
        },
    ));
    assert_eq!(verify_transfer::<S, SC>(config, &p, &o, &proof), other);
    assert_eq!(prepared.verify(&p, &o, &proof), other);
    assert!(matches!(
        prove_transfer::<S, SC>(config, &p, &w),
        Err(TransferProveError::Malformed(
            PublicEncodingError::SlotCount { .. }
        ))
    ));
    assert_eq!(
        verify_transfer_for::<S, SC>(shape, config, &p, &o, &proof),
        Ok(())
    );
}

// ---------------------------------------------------------------------------
// O4: N4, (g)

fn first_perm<S: AirSuite>(circuit: &Circuit<S>, call: usize) -> usize {
    circuit.hash_call_rows(call).start / PermutationAir::<S>::rows_per_permutation()
}

/// A trace whose output-nonce `j` compression has `lane` of its input
/// increased by one (permutation recomputed), the new nonce carried into
/// output `j`'s commitment and `C_j`: everything else consistent.
fn nonce_lane_tampered<S: AirSuite>(
    t: &TransferCircuit<S>,
    p: &TransferPublic<S::F>,
    w: &TransferWitness<S::F>,
    j: usize,
    lane: usize,
) -> (Trace<S::F>, Vec<S::F>) {
    let [publics, witness] = honest_io::<S>(p, w);
    let nonce = &t.wires.outputs[j].nonce;
    let k = first_perm(&t.circuit, nonce.call());
    let edit = |perms: &mut Vec<pq_air::PermutationWitness<S::F>>| {
        perms[k].input[lane] += S::F::ONE;
        perms[k].absorbed[lane] += S::F::ONE;
    };
    let trace = t
        .circuit
        .trace_with_hash_witness(&publics, &witness, edit)
        .expect("trace");
    let digest_cols = t.circuit.hash_columns().expect("hash part").digest;
    let digest_row = t.circuit.hash_call_rows(nonce.call()).end - 1;
    let tampered: Vec<S::F> = digest_cols.map(|c| trace.get(digest_row, c)).collect();
    let out = &w.outputs[j];
    let cm = note_commitment::<S>(out.value, &Digest(tampered.clone()), &out.pk, &out.stake_pk);
    assert!(p.outputs_active[j]);
    let mut publics = publics;
    let range = transfer_public_layout::<S>().commitments[j].clone();
    publics[range].copy_from_slice(&cm.0);
    let overrides: Vec<(Wire, S::F)> = nonce.digest.iter().copied().zip(tampered).collect();
    let trace = t
        .circuit
        .trace_with_overrides_and_hash_witness(&publics, &witness, &overrides, edit)
        .expect("trace");
    (trace, publics)
}

fn nonce_padding_lane_rejected<S: AirSuite>() {
    let d = S::DIGEST_LEN;
    let t = transfer_circuit_wires::<S>();
    let (p, w) = instance::<S>(50, 2, 3);
    for j in [0, 2] {
        // O4 (e): the second element of [j, 0, …, 0] is a port of the
        // constant 0.
        let (trace, publics) = nonce_lane_tampered(&t, &p, &w, j, d + 1);
        assert_eq!(
            t.circuit.check(&trace, &publics),
            Err(CheckError::Bus),
            "j = {j}"
        );
        // O4 (d): Jive lane 2D is zero (mask 0: the absorbed cell is
        // constrained to 0 from row 0 of the permutation).
        let (trace, publics) = nonce_lane_tampered(&t, &p, &w, j, 2 * d);
        let start = t
            .circuit
            .hash_call_rows(t.wires.outputs[j].nonce.call())
            .start;
        assert_eq!(
            t.circuit.check(&trace, &publics),
            Err(CheckError::Constraint { row: start }),
            "j = {j}"
        );
    }
    // The honest instance under the same circuit is accepted.
    check_honest(&t, &p, &w);
}

/// O4 (g): the nullifier key is elements `0..SE` of its digest; elements
/// `SE..D` have no cell (no port reads them).
fn nullifier_key_reads_first_se<S: AirSuite>() {
    let t = transfer_circuit_wires::<S>();
    for input in &t.wires.inputs {
        for (e, &w) in input.nf_key.digest.iter().enumerate() {
            let cells = t.circuit.wire_cells(w);
            if e < S::SECRET_LEN {
                assert!(!cells.is_empty(), "nf_key element {e} is read");
            } else {
                assert!(cells.is_empty(), "digest element {e} ≥ SE has no cell");
            }
        }
    }
}

// ---------------------------------------------------------------------------
// O5: N5a, N5c

fn root_element_case<S: AirSuite>(e: usize) {
    let t = transfer_circuit_wires::<S>();
    let (p, w) = instance::<S>(60, 2, 2);
    let [mut publics, witness] = honest_io::<S>(&p, &w);
    let at = transfer_public_layout::<S>().tx_cm_root.start + e;
    publics[at] += S::F::ONE;
    // Every active input's C3 fails on element e; input 0's row is first.
    assert_eq!(
        check_with(&t.circuit, &publics, &witness, &[]),
        Err(CheckError::Constraint {
            row: t.wires.inputs[0].c3_rows[e]
        })
    );
}

fn root_last_element_rejected<S: AirSuite>() {
    root_element_case::<S>(S::DIGEST_LEN - 1);
}

fn root_first_element_rejected<S: AirSuite>() {
    root_element_case::<S>(0);
}

fn duplicate_nullifiers_rejected<S: AirSuite>() {
    let t = transfer_circuit_wires::<S>();
    let (mut p, mut w) = instance::<S>(70, 1, 1);
    w.inputs[1] = w.inputs[0].clone();
    p.inputs_active[1] = true;
    assert_eq!(
        check_transfer::<S>(&p, &w),
        Err(TransferViolation::DuplicateNullifier(0, 1))
    );
    let excess = 2 * u128::from(w.inputs[0].value) - u128::from(w.outputs[0].value);
    let outputs = outputs_unchecked::<S>(&p, &w, excess);
    assert_eq!(outputs.nullifiers[0], outputs.nullifiers[1]);
    let publics = transfer_public_values::<S>(&p, &outputs).expect("encodable");
    let witness = transfer_witness::<S>(&w);
    let c2 = t
        .wires
        .c2
        .iter()
        .find(|c| c.pair == (0, 1))
        .expect("pair (0, 1)");
    let row = Err(CheckError::Constraint { row: c2.row });
    assert_eq!(check_with(&t.circuit, &publics, &witness, &[]), row);
    // Whatever the selector and inverse hints: z = 0 for equal digests.
    let mut rng = SmallRng::seed_from_u64(71);
    for _ in 0..4 {
        let mut overrides: Vec<(Wire, S::F)> = c2
            .distinct
            .selector
            .iter()
            .map(|&s| (s, S::F::from_u64(rng.random::<u64>() % order::<S>())))
            .collect();
        overrides.push((
            c2.distinct.inv,
            S::F::from_u64(rng.random_range(1..order::<S>())),
        ));
        assert_eq!(check_with(&t.circuit, &publics, &witness, &overrides), row);
    }
}

/// The C2 part of the circuit alone (`assert_active_nullifiers_distinct`),
/// on nullifier witnesses: four active nullifiers, `N_1` equal to `N_0` but
/// in element `e`, are accepted for every `e`; `N_1 = N_0` is rejected.
fn nullifiers_differing_in_one_element_accepted<S: AirSuite>() {
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let active = b.public(MAX_INPUTS);
    let nfs: Vec<Vec<Wire>> = (0..MAX_INPUTS)
        .map(|_| (0..d).map(|_| b.witness()).collect())
        .collect();
    for &a in &active {
        b.assert_bool(a);
    }
    let c2 = assert_active_nullifiers_distinct(&mut b, &active, &nfs);
    let circuit = b.build();
    let mut rng = SmallRng::seed_from_u64(80);
    let base: Vec<Vec<S::F>> = (0..MAX_INPUTS)
        .map(|_| random_elems::<S>(&mut rng, d))
        .collect();
    let publics = vec![S::F::ONE; MAX_INPUTS];
    for e in 0..d {
        let mut nfs = base.clone();
        nfs[1] = nfs[0].clone();
        nfs[1][e] += S::F::ONE;
        let witness: Vec<S::F> = nfs.concat();
        assert_eq!(
            check_with(&circuit, &publics, &witness, &[]),
            Ok(()),
            "e = {e}"
        );
    }
    let mut nfs = base.clone();
    nfs[1] = nfs[0].clone();
    let row = c2.iter().find(|c| c.pair == (0, 1)).expect("pair").row;
    assert_eq!(
        check_with(&circuit, &publics, &nfs.concat(), &[]),
        Err(CheckError::Constraint { row })
    );
    // Inactive: no comparison.
    let mut publics = publics;
    publics[1] = S::F::ZERO;
    assert_eq!(check_with(&circuit, &publics, &nfs.concat(), &[]), Ok(()));
}

// ---------------------------------------------------------------------------
// Shape, degree

/// The circuit's hash calls and permutations (spec §5.2 counts): per input
/// the nullifier key, public key, commitment, 40 path levels and nullifier;
/// the seed; per output its nonce and commitment.
fn shape<S: AirSuite>() {
    let t = transfer_circuit_wires::<S>();
    let c = &t.circuit;
    let schedule = c.hash_schedule();
    let perms: usize = schedule.iter().map(|s| s.permutations::<S>()).sum();
    let (l, _) = enc_layout::<S>();
    let cm_perms = (l + 3 * S::DIGEST_LEN).div_ceil(S::WIDTH - S::DIGEST_LEN);
    assert_eq!(schedule.len(), 4 * 44 + 1 + 8 * 2);
    assert_eq!(
        perms,
        4 * (1 + 1 + cm_perms + 40 + 1) + 3 + 8 * (1 + cm_perms)
    );
    assert_eq!(c.num_public(), transfer_public_layout::<S>().len);
    let shape = c.shape();
    let rpp = PermutationAir::<S>::rows_per_permutation();
    assert_eq!(shape.used_hash_rows, perms * rpp);
    println!(
        "{}: calls {}, permutations {}, rows/perm {}, hash rows {}, gate rows {}, height {}, \
         main {}, prep {}, periodic {}, aux (ext) {}, publics {}, witness {}, degree {}",
        S::NAME,
        schedule.len(),
        perms,
        rpp,
        shape.used_hash_rows,
        shape.used_gate_rows,
        shape.rows,
        shape.main,
        shape.prep,
        c.air().periodic_columns().len(),
        shape.aux_ext_cols,
        c.num_public(),
        c.num_witness(),
        c.max_constraint_degree(),
    );
}

fn transfer_degree<S: AirSuite>() {
    let t = transfer_circuit_wires::<S>();
    // The AIR has degree 3 (kb-rpo: 4); without zero knowledge Plonky3 packs
    // the LogUp columns within the quotient bucket, up to `2^2 + 1 = 5`.
    assert!(t.circuit.max_constraint_degree() <= 5);
    assert_eq!(t.circuit.check_next_row_reads(), Ok(()));
}

// ---------------------------------------------------------------------------
// Proving (release)

fn vectors_prove_and_verify<S: AirSuite, SC: CircuitConfig<S>>(config: &SC)
where
    Proof<SC>: serde::Serialize,
{
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.transfer;
    let (proof, outputs) =
        prove_transfer::<S, SC>(config, &case.public, &case.witness).expect("prover");
    assert_eq!(outputs, case.outputs);
    assert_eq!(
        outputs,
        check_transfer::<S>(&case.public, &case.witness).expect("honest")
    );
    verify_transfer::<S, SC>(config, &case.public, &outputs, &proof).expect("verifier");
    let bytes = postcard::to_allocvec(&proof).expect("serialize").len();
    println!(
        "{}: transfer proof {bytes} bytes (suite configuration)",
        S::NAME
    );
}

/// N6's byte-length case (spec §2.6 N6 and O6, §2.2): a `msg` of 31 or 33
/// bytes (a trailing zero byte removed or appended) has exactly the public
/// values of the 32-byte `msg`, in every suite (`bytes_to_elems` is not
/// injective across lengths). No public-value check can reject it; the API
/// type `[u8; 32]` excludes it here, and prover A's transcript binding (O6:
/// each byte input length-prefixed at its fixed length) rejects it:
/// `ZkConfig::verify` returns `VerifyError::ByteInputs` for a 31- or 33-byte
/// `msg` before absorbing anything (`tests/transcript.rs`, `n6`). The
/// unbound non-ZK baseline (`suite_config`) still has only the API type.
/// This test pins the public-value layer's aliasing (ZKTransfer and PoL share
/// `msg_elems`); it fails if the encoding stops aliasing them.
fn msg_byte_length_aliases<S: AirSuite>() {
    let mut msg = [0u8; MSG_BYTES];
    for (i, byte) in msg.iter_mut().enumerate() {
        *byte = i as u8 + 1;
    }
    msg[MSG_BYTES - 1] = 0;
    let elems = msg_elems::<S::F>(&msg);
    assert_eq!(elems.len(), msg_elem_count::<S::F>());
    let mut long = msg.to_vec();
    long.push(0);
    assert_eq!(
        bytes_to_elems::<S::F>(&msg[..MSG_BYTES - 1]),
        elems,
        "31 bytes"
    );
    assert_eq!(bytes_to_elems::<S::F>(&long), elems, "33 bytes");
}

/// N6, public part: the honest proof fails `verify` with any one public
/// element changed.
fn public_values_bound<S: AirSuite, SC: CircuitConfig<S>>(config: &SC) {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.transfer;
    let t = transfer_circuit_wires::<S>();
    let publics = transfer_public_values::<S>(&case.public, &case.outputs).expect("encodable");
    let witness = transfer_witness::<S>(&case.witness);
    let data = t.circuit.setup(config).expect("setup");
    let proof = t
        .circuit
        .prove_with(config, &data, &publics, &witness)
        .expect("prover");
    assert_eq!(
        t.circuit
            .verify_with(config, &data.common, &publics, &proof),
        Ok(())
    );
    let layout = transfer_public_layout::<S>();
    assert_eq!(publics.len(), layout.len);
    // Each public element in turn (flags, tx_cm_root, msg, every N_i and
    // C_j element, every excess limb): the transcript and the constraints
    // bind all of them.
    for at in 0..layout.len {
        let mut tampered = publics.clone();
        tampered[at] += S::F::ONE;
        assert!(
            matches!(
                t.circuit
                    .verify_with(config, &data.common, &tampered, &proof),
                Err(VerifyError::Rejected(_))
            ),
            "public value {at}"
        );
    }
    // Malformed outputs given to verify_transfer: Err, no panic.
    for (p, o, expected) in malformed::<S>(&case.public, &case.outputs) {
        assert_eq!(
            verify_transfer::<S, SC>(config, &p, &o, &proof),
            Err(TransferVerifyError::Malformed(expected))
        );
    }
    assert_eq!(
        verify_transfer::<S, SC>(config, &case.public, &case.outputs, &proof),
        Ok(())
    );
    let mut short = publics.clone();
    short.remove(layout.msg.end - 1);
    assert_eq!(
        t.circuit.verify(config, &short, &proof),
        Err(VerifyError::PublicLength {
            expected: layout.len,
            got: layout.len - 1
        })
    );
}

// ---------------------------------------------------------------------------
// Slot counts (capacity at equal proof size)

/// The largest slot counts whose circuit keeps the spec shape's height, per
/// field (the trace holds 256 permutations at that height in every suite):
/// Goldilocks `(5, 9)` and `(4, 24)`, KoalaBear `(4, 17)`; each with one more
/// output (Goldilocks `(5, 10)`, `(4, 25)`; KoalaBear `(4, 18)`) doubles the
/// height. `(4, 8)` is the spec's `zkTransfer(4, 8, 40)`: another shape is a
/// spec proposal.
fn capacity_shapes<S: AirSuite>() -> Vec<(TransferShape, TransferShape)> {
    let shape = |inputs, outputs| TransferShape { inputs, outputs };
    if S::WIDTH == 12 {
        vec![(shape(5, 9), shape(5, 10)), (shape(4, 24), shape(4, 25))]
    } else {
        vec![(shape(4, 17), shape(4, 18))]
    }
}

/// At the largest capacity of its field, an honest instance with every slot
/// active (C5's carries in `[−O, I − 1]`, wider than the spec shape's) has a
/// trace that satisfies every constraint and both buses, at the spec
/// shape's height; one more output doubles the height. The default shape is
/// the spec's.
fn capacity_at_equal_height<S: AirSuite>() {
    assert_eq!(
        TransferShape::default(),
        TransferShape {
            inputs: MAX_INPUTS,
            outputs: MAX_OUTPUTS
        }
    );
    let height = transfer_circuit_wires::<S>().circuit.height();
    for (fits, over) in capacity_shapes::<S>() {
        let circuit = transfer_circuit_for::<S>(fits);
        assert_eq!(circuit.height(), height, "{} {fits:?}", S::NAME);
        assert_eq!(
            transfer_circuit_for::<S>(over).height(),
            2 * height,
            "{} {over:?}",
            S::NAME
        );
        let mut rng = SmallRng::seed_from_u64(0xca9 + fits.outputs as u64);
        let (_, p, w) = build_transfer_shaped::<S>(&mut rng, fits, fits.inputs, fits.outputs);
        assert_eq!(p.shape(), fits);
        let [publics, witness] = honest_io::<S>(&p, &w);
        assert_eq!(publics.len(), circuit.num_public(), "{} {fits:?}", S::NAME);
        assert_eq!(
            check_with(&circuit, &publics, &witness, &[]),
            Ok(()),
            "{} {fits:?}",
            S::NAME
        );
    }
}

macro_rules! suite_tests {
    ($module:ident, $suite:ty) => {
        mod $module {
            use super::*;

            type S = $suite;

            #[test]
            fn vectors_check() {
                super::vectors_check::<S>();
            }

            #[test]
            fn capacity_at_equal_height() {
                super::capacity_at_equal_height::<S>();
            }

            #[test]
            fn random_instances_check() {
                super::random_instances_check::<S>();
            }

            #[test]
            fn extreme_values() {
                super::extreme_values::<S>();
            }

            #[test]
            fn inactive_input_aliasing_p_rejected() {
                super::inactive_input_aliasing_p_rejected::<S>();
            }

            #[test]
            fn field_carries_p_rejected() {
                super::field_carries_p_rejected::<S>();
            }

            #[test]
            fn field_carries_plus_one_rejected() {
                super::field_carries_plus_one_rejected::<S>();
            }

            #[test]
            fn last_carry_rejected() {
                super::last_carry_rejected::<S>();
            }

            #[test]
            fn slot_vectors_checked() {
                super::slot_vectors_checked::<S>();
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn relabelled_outputs_rejected() {
                super::relabelled_outputs_rejected::<S, _>(&test_config::<S>());
            }

            #[test]
            fn malformed_public_values_rejected() {
                super::malformed_public_values_rejected::<S, _>(&test_config::<S>());
            }

            #[test]
            fn nonce_padding_lane_rejected() {
                super::nonce_padding_lane_rejected::<S>();
            }

            #[test]
            fn nullifier_key_reads_first_se() {
                super::nullifier_key_reads_first_se::<S>();
            }

            #[test]
            fn root_last_element_rejected() {
                super::root_last_element_rejected::<S>();
            }

            #[test]
            fn root_first_element_rejected() {
                super::root_first_element_rejected::<S>();
            }

            #[test]
            fn duplicate_nullifiers_rejected() {
                super::duplicate_nullifiers_rejected::<S>();
            }

            #[test]
            fn nullifiers_differing_in_one_element_accepted() {
                super::nullifiers_differing_in_one_element_accepted::<S>();
            }

            #[test]
            fn msg_byte_length_aliases() {
                super::msg_byte_length_aliases::<S>();
            }

            #[test]
            fn shape() {
                super::shape::<S>();
            }

            #[test]
            fn transfer_degree() {
                super::transfer_degree::<S>();
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn vectors_prove_and_verify() {
                super::vectors_prove_and_verify::<S, _>(&suite_config::<S>());
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn public_values_bound() {
                super::public_values_bound::<S, _>(&test_config::<S>());
            }
        }
    };
}

suite_tests!(gl_p2, GlP2);
suite_tests!(kb_p2, KbP2);
suite_tests!(gl_rpo, GlRpo);
suite_tests!(kb_rpo, KbRpo);
