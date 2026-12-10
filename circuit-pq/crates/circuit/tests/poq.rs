//! Tests of the PoQ circuit (spec §8, §2.6 O1, O3, O4, O5, O6) on the four
//! suites.
//!
//! - Completeness: the committed vectors (`vectors/<suite>/poq.json`, one
//!   case per role) check, and the circuit's key nullifier is `check_poq`'s;
//!   three honest instances of `build_poq` per role, whose unselected
//!   branches hold failing data (Review Focus 3): the circuit's role bits
//!   are exactly the selected role's.
//! - Boundaries (Review Focus 4): `pol_sl` equal to the first and to the
//!   last window slot, `index = quota − 1`, the quotas of the other roles
//!   unconstrained (`< p` only, Q0); N1e `index = quota`, a selected quota
//!   of `2^20`: rejected. A PoW ticket integer equal to the difficulty loses,
//!   one below it wins (N3c, Q5).
//! - L5: the limbs `(v_0 + 2^b, v_1 − 1, …)` of `pol_sl`, with a window they
//!   pass by the borrow chains alone (shown on the chains): rejected by the
//!   limb range checks. A window slot with a limb `≥ 2^b` (the same
//!   integer): rejected (O1).
//! - Role flags: two flags set, none, or a flag 2 (the sum kept 1):
//!   rejected. The mix attack (`(1, 1, −1)` on a Core instance, one case per
//!   flag position and `(1, a, −a)`: the role check holds, the key is free)
//!   is rejected by exactly the non-bit flag's bit constraint.
//! - N1a (Q4's unspent part): a spent note's low leaf `(low_nf, nf)` with an
//!   element of `next_nf` decomposed as `[nf_e] + p` (KoalaBear full
//!   witness; every suite on the unspent builder function). N1b on the PoW
//!   ticket (KoalaBear). N1c: `pol_t0`, `pol_t1`, `pow_blend_difficulty`
//!   equal to `VRF_order`. N1d at both comparisons of Q4.
//! - N3a at Q4's lottery: a note that loses honestly, with the residue
//!   `(q − 1, r + V)`.
//! - N4: one padding element of the Leader `x` (the mux output overridden;
//!   the absorbed lane changed), one tail lane of the key nullifier (both
//!   fields) and of the PoW ticket (Goldilocks; none on KoalaBear).
//! - N5a: `core_root` (Q3) and `pol_eligible_aged` (Q4) differing from the
//!   computed root in the last, and in the first, element.
//! - N6 (release): the honest proof is rejected with any one public element
//!   changed (every position: quotas, `core_root`, `k_part_*`, …,
//!   `key_nullifier`), and with a `k_part_one` one element short or long;
//!   a 17-byte `k_part` (and a 15-byte one on Goldilocks) has the public
//!   values of the 16-byte one (`k_part_byte_length_aliases`): only the API
//!   type and prover A's transcript binding reject it
//!   (`tests/transcript.rs`);
//!   malformed public inputs are an `Err` of the encoder, `prove_poq` and
//!   `verify_poq`.
//!
//! Negative tests build the adversarial witness by changing witness values
//! or public inputs, overriding hinted or witness wires
//! (`trace_with_overrides`) or the permutation witness, as a cheating prover
//! would, and assert the exact `CheckError` (and row). Proving tests run in
//! release builds only.

use std::cell::RefCell;
use std::ops::Range;
use std::path::PathBuf;

use num_bigint::BigUint;
use p3_air::BaseAir;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_air::{AirSuite, PermutationAir, PermutationWitness};
use pq_circuit::gadgets::{CANONICAL_LIMBS, ChainWires, RangedLimbs, assert_le, mul_limb_bits};
use pq_circuit::statements::encoding::{
    K_PART_BYTES, PublicEncodingError, k_part_elem_count, k_part_elems, poq_public_layout,
    poq_public_values, poq_witness, vrf_limb_count,
};
use pq_circuit::statements::poq::{
    PoqCircuit, PoqProveError, PoqVerifyError, poq_circuit_wires, prove_poq, unspent_bit,
    verify_poq,
};
use pq_circuit::{
    CheckError, Circuit, CircuitBuilder, CircuitConfig, Proof, Trace, VerifyError, Wire,
    suite_config, test_config,
};
use pq_primitives::{
    Digest, Dst, GlP2, GlRpo, KbP2, KbRpo, Limbs, MerklePath, bytes_to_elems, imt_leaf,
    limb_layout, lottery_constants, path_root, ticket_int, vrf_order, wins,
};
use pq_statements::notes::{
    eligible_leaf, lottery_ticket, note_commitment, note_nullifier, public_key,
};
use pq_statements::poq::{
    PoqPublic, PoqViolation, PoqWitness, QUOTA_BITS, QuotaRole, build_poq, check_poq,
};
use pq_statements::random::random_elems;
use pq_statements::vectors::read_vectors;
use rand::SeedableRng;
use rand::rngs::SmallRng;

const ROLES: [QuotaRole; 3] = [QuotaRole::Core, QuotaRole::Leader, QuotaRole::Pow];

type Instance<S> = (
    PoqPublic<<S as pq_primitives::Suite>::F>,
    PoqWitness<<S as pq_primitives::Suite>::F>,
);

fn order<S: AirSuite>() -> u64 {
    S::F::ORDER_U64
}

fn is_goldilocks<S: AirSuite>() -> bool {
    order::<S>() > 1 << 63
}

fn vectors_dir<S: AirSuite>() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(S::NAME)
}

/// An honest instance of `role` (`build_poq`).
fn instance<S: AirSuite>(seed: u64, role: QuotaRole) -> Instance<S> {
    build_poq::<S>(&mut SmallRng::seed_from_u64(seed), role)
}

fn quota_of<F>(p: &PoqPublic<F>, role: QuotaRole) -> u32 {
    match role {
        QuotaRole::Core => p.core_quota,
        QuotaRole::Leader => p.leader_quota,
        QuotaRole::Pow => p.pow_quota,
    }
}

/// The note commitment of the PoL branch.
fn note_cm<S: AirSuite>(w: &PoqWitness<S::F>) -> Digest<S::F> {
    let pk = public_key::<S>(&w.pol.nf_key);
    let stake_pk = public_key::<S>(&w.pol.staking_sk);
    note_commitment::<S>(w.pol.value, &w.pol.nonce, &pk, &stake_pk)
}

/// The note nullifier of the PoL branch.
fn note_nf<S: AirSuite>(w: &PoqWitness<S::F>) -> Digest<S::F> {
    note_nullifier::<S>(&note_cm::<S>(w), &w.pol.nf_key)
}

/// The lottery ticket of the PoL branch.
fn ticket<S: AirSuite>(p: &PoqPublic<S::F>, w: &PoqWitness<S::F>) -> Digest<S::F> {
    lottery_ticket::<S>(
        &p.pol_epoch_nonce,
        w.pol.pol_sl,
        &note_cm::<S>(w),
        &w.pol.staking_sk,
    )
}

/// The PoW ticket (§8.4).
fn pow_ticket<S: AirSuite>(p: &PoqPublic<S::F>, w: &PoqWitness<S::F>) -> Digest<S::F> {
    S::hash(
        Dst::Empty,
        &[&w.pow_nonce[..], &p.pol_epoch_nonce.0].concat(),
    )
}

/// The aged eligible root the PoL branch proves (§8.4 "aged"): the public
/// `pol_eligible_aged` that makes Q4's root comparison hold for it.
fn aged_root<S: AirSuite>(w: &PoqWitness<S::F>) -> Digest<S::F> {
    let pol = &w.pol;
    let nf_root = path_root::<S>(
        &imt_leaf::<S>(&pol.low_leaf_nf, &pol.low_leaf_next_nf),
        &pol.low_leaf_path,
    );
    let cm_root = path_root::<S>(&note_cm::<S>(w), &pol.cm_aged_path);
    let leaf = eligible_leaf::<S>(&cm_root, &nf_root);
    let path = MerklePath {
        nodes: pol.set_aged_path.clone(),
        selectors: pol.set_selectors.clone(),
    };
    path_root::<S>(&leaf, &path)
}

/// The role's key and `x` (§8.4).
fn key_and_x<S: AirSuite>(p: &PoqPublic<S::F>, w: &PoqWitness<S::F>) -> (Vec<S::F>, Vec<S::F>) {
    let key = match w.role {
        QuotaRole::Core => w.core_sk.clone(),
        QuotaRole::Leader => w.pol.staking_sk.clone(),
        QuotaRole::Pow => w.pow_nonce.clone(),
    };
    let x = match w.role {
        QuotaRole::Leader => {
            let mut x = Limbs::<S::F>::from_u64(w.pol.pol_sl).0;
            x.resize(S::DIGEST_LEN, S::F::ZERO);
            x
        }
        _ => p.pol_epoch_nonce.0.clone(),
    };
    (key, x)
}

/// The selection randomness of `key ‖ [index] ‖ x`.
fn selection_randomness<S: AirSuite>(key: &[S::F], index: S::F, x: &[S::F]) -> Digest<S::F> {
    S::hash(Dst::SelectionRandomnessV1, &[key, &[index], x].concat())
}

/// The key nullifier the statement derives from `p`, `w` (§8.4), with no
/// constraint checked: what a cheating prover publishes with its witness.
fn key_nullifier_unchecked<S: AirSuite>(p: &PoqPublic<S::F>, w: &PoqWitness<S::F>) -> Digest<S::F> {
    let (key, x) = key_and_x::<S>(p, w);
    let sr = selection_randomness::<S>(&key, S::F::from_u32(w.index), &x);
    S::hash(Dst::KeyNullifierV1, &sr.0)
}

/// The public values (with the unchecked key nullifier) and witness.
fn io<S: AirSuite>(p: &PoqPublic<S::F>, w: &PoqWitness<S::F>) -> [Vec<S::F>; 2] {
    let kn = key_nullifier_unchecked::<S>(p, w);
    [
        poq_public_values::<S>(p, &kn).expect("encodable"),
        poq_witness::<S>(w),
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

/// The value of `w` in `trace` (a wire with a cell).
fn value<S: AirSuite>(circuit: &Circuit<S>, trace: &Trace<S::F>, w: Wire) -> S::F {
    let cell = circuit.wire_cells(w)[0];
    trace.get(cell.row, cell.column)
}

/// The rows holding `w`.
fn rows_of<S: AirSuite>(circuit: &Circuit<S>, w: Wire) -> Vec<usize> {
    circuit.wire_cells(w).iter().map(|c| c.row).collect()
}

/// The equation row of a required borrow chain's last column: the last row
/// holding its difference bytes.
fn last_chain_row<S: AirSuite>(circuit: &Circuit<S>, chain: &ChainWires) -> usize {
    let bytes = chain.diffs.last().expect("a column");
    bytes
        .iter()
        .flat_map(|&w| rows_of(circuit, w))
        .max()
        .expect("a row")
}

/// Asserts `r` is a constraint failure on a row of `rows`.
fn assert_constraint_in(r: Result<(), CheckError>, rows: &Range<usize>, what: &str) {
    match r {
        Err(CheckError::Constraint { row }) => {
            assert!(rows.contains(&row), "{what}: row {row} outside {rows:?}")
        }
        other => panic!("{what}: {other:?}"),
    }
}

/// The `m`-bit canonical-limb container of `x` (`CANONICAL_LIMBS` limbs),
/// or `None` if `x` does not fit it.
fn container_limbs<S: AirSuite>(x: u128) -> Option<Vec<S::F>> {
    let m = mul_limb_bits::<S::F>();
    if x >> (m * CANONICAL_LIMBS) != 0 {
        return None;
    }
    Some(
        (0..CANONICAL_LIMBS)
            .map(|j| S::F::from_u64(((x >> (m * j)) & ((1 << m) - 1)) as u64))
            .collect(),
    )
}

/// The least element whose alias `[x] + p` fails a byte check rather than
/// the canonical gate: `2^32 − 1` on Goldilocks, `2^24 − 1` on KoalaBear
/// (tests/pol.rs).
fn alias_bound<S: AirSuite>() -> u64 {
    if is_goldilocks::<S>() {
        (1 << 32) - 1
    } else {
        (1 << 24) - 1
    }
}

/// The expected rejection of an element `x` decomposed as `[x] + p`.
fn assert_alias_rejected<S: AirSuite>(
    r: Result<(), CheckError>,
    x: u64,
    rows: &Range<usize>,
    what: &str,
) {
    if x < alias_bound::<S>() {
        assert_constraint_in(r, rows, what);
    } else {
        assert_eq!(r, Err(CheckError::Byte), "{what}");
    }
}

fn first_perm<S: AirSuite>(circuit: &Circuit<S>, call: usize) -> usize {
    circuit.hash_call_rows(call).start / PermutationAir::<S>::rows_per_permutation()
}

/// The honest permutation witness of `publics`, `witness`.
fn perm_witness<S: AirSuite>(
    circuit: &Circuit<S>,
    publics: &[S::F],
    witness: &[S::F],
) -> Vec<PermutationWitness<S::F>> {
    let captured = RefCell::new(None);
    circuit
        .trace_with_hash_witness(publics, witness, |p| {
            *captured.borrow_mut() = Some(p.clone())
        })
        .expect("trace");
    captured.into_inner().expect("the witness")
}

/// The permutations of a sponge call (`perms[first..first + n]`) with lane
/// `lane` of permutation `first + j` (input and absorbed cell) increased by
/// `delta`, every later permutation of the call re-chained from the changed
/// state (its absorbed block kept): as a prover would recompute a hash with
/// that lane free. Returns the call's permutations and its new digest.
fn tampered_call<S: AirSuite>(
    honest: &[PermutationWitness<S::F>],
    (first, n): (usize, usize),
    j: usize,
    lane: usize,
    delta: u64,
) -> (Vec<PermutationWitness<S::F>>, Vec<S::F>) {
    let mut perms = honest[first..first + n].to_vec();
    perms[j].input[lane] += S::F::from_u64(delta);
    perms[j].absorbed[lane] += S::F::from_u64(delta);
    for i in j + 1..n {
        let mut state = perms[i - 1].input.clone();
        S::permute(&mut state);
        for (s, &a) in state.iter_mut().zip(&perms[i].absorbed) {
            *s += a;
        }
        perms[i].input = state;
    }
    let mut state = perms[n - 1].input.clone();
    S::permute(&mut state);
    let digest = state[S::DIGEST_LEN..2 * S::DIGEST_LEN].to_vec();
    (perms, digest)
}

/// The trace with sponge call `call`'s permutation `j` changed in `lane` by
/// the least `δ ≥ 1` whose digest `accept`s (a prover grinding the lane),
/// the new digest carried into the call's digest wires and, by `publish`,
/// into `publics` (which it may edit).
#[allow(clippy::too_many_arguments)]
fn lane_tampered<S: AirSuite>(
    t: &PoqCircuit<S>,
    publics: &mut [S::F],
    witness: &[S::F],
    call: &pq_circuit::HashOut,
    j: usize,
    lane: usize,
    accept: impl Fn(&[S::F]) -> bool,
    publish: impl Fn(&mut [S::F], &[S::F]),
) -> Trace<S::F> {
    let honest = perm_witness(&t.circuit, publics, witness);
    let first = first_perm(&t.circuit, call.call());
    let n = t.circuit.hash_schedule()[call.call()].permutations::<S>();
    let (perms, digest) = (1u64..)
        .map(|delta| tampered_call::<S>(&honest, (first, n), j, lane, delta))
        .find(|(_, d)| accept(d))
        .expect("a δ");
    publish(publics, &digest);
    let overrides: Vec<(Wire, S::F)> = call.digest.iter().copied().zip(digest).collect();
    t.circuit
        .trace_with_overrides_and_hash_witness(publics, witness, &overrides, |ps| {
            ps[first..first + n].clone_from_slice(&perms);
        })
        .expect("trace")
}

// ---------------------------------------------------------------------------
// Completeness

fn vectors_check<S: AirSuite>() {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let t = poq_circuit_wires::<S>();
    for case in &v.poq {
        let kn = check_poq::<S>(&case.public, &case.witness).expect("honest vector");
        assert_eq!(kn, case.outputs, "the vector's output is check_poq's");
        let publics = poq_public_values::<S>(&case.public, &kn).expect("encodable");
        let witness = poq_witness::<S>(&case.witness);
        let trace = t.circuit.trace(&publics, &witness).expect("trace");
        assert_eq!(
            t.circuit.check(&trace, &publics),
            Ok(()),
            "{:?}",
            case.witness.role
        );
        let digest: Vec<S::F> = t
            .wires
            .key_nullifier_out
            .digest
            .iter()
            .map(|&w| value(&t.circuit, &trace, w))
            .collect();
        assert_eq!(digest, kn.0, "the circuit computes the key nullifier");
    }
}

/// `build_poq` for each role, seeds 1–3: the circuit accepts, and its role
/// bits are exactly the selected role's (the unselected branches hold
/// failing data: Review Focus 3).
fn random_instances_check<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let bits = [t.wires.registered.bit, t.wires.leader, t.wires.pow_wins];
    for role in ROLES {
        for seed in [1, 2, 3] {
            let (p, w) = instance::<S>(seed, role);
            check_poq::<S>(&p, &w).expect("honest");
            let [publics, witness] = io::<S>(&p, &w);
            let trace = t.circuit.trace(&publics, &witness).expect("trace");
            assert_eq!(
                t.circuit.check(&trace, &publics),
                Ok(()),
                "{role:?}, seed {seed}"
            );
            let got = bits.map(|b| value(&t.circuit, &trace, b));
            let expected = ROLES.map(|r| S::F::from_bool(r == role));
            assert_eq!(got, expected, "{role:?}, seed {seed}: the role bits");
        }
    }
}

// ---------------------------------------------------------------------------
// Q1, Q2 boundaries; Q0 for the other quotas

/// Review Focus 4: `pol_sl` equal to the first, then the last, window slot;
/// `index = quota − 1`; the other roles' quotas at `p − 1` (only `< p`, Q0):
/// accepted. N1e `index = quota` and a selected quota of `2^20`: rejected
/// by Q2's range checks.
fn boundaries<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let ok = |p: &PoqPublic<S::F>, w: &PoqWitness<S::F>, what: &str| {
        check_poq::<S>(p, w).unwrap_or_else(|e| panic!("{what}: {e}"));
        let [publics, witness] = io::<S>(p, w);
        assert_eq!(
            check_with(&t.circuit, &publics, &witness, &[]),
            Ok(()),
            "{what}"
        );
    };
    for (i, role) in ROLES.into_iter().enumerate() {
        let (p, w) = instance::<S>(100 + i as u64, role);
        let mut q = p.clone();
        q.pol_window_first_slot = w.pol.pol_sl;
        ok(&q, &w, "pol_sl = first");
        let mut q = p.clone();
        q.pol_window_last_slot = w.pol.pol_sl;
        ok(&q, &w, "pol_sl = last");
        let mut v = w.clone();
        v.index = quota_of(&p, role) - 1;
        ok(&p, &v, "index = quota − 1");
        let mut q = p.clone();
        let big = u32::try_from(order::<S>() - 1).unwrap_or(u32::MAX);
        for r in ROLES.into_iter().filter(|&r| r != role) {
            match r {
                QuotaRole::Core => q.core_quota = big,
                QuotaRole::Leader => q.leader_quota = big,
                QuotaRole::Pow => q.pow_quota = big,
            }
        }
        ok(&q, &w, "the other quotas at p − 1 (u32)");

        // N1e: index = quota.
        let mut v = w.clone();
        v.index = quota_of(&p, role);
        assert_eq!(check_poq::<S>(&p, &v), Err(PoqViolation::IndexOverQuota));
        let [publics, witness] = io::<S>(&p, &v);
        let r = check_with(&t.circuit, &publics, &witness, &[]);
        assert_constraint_in(r, &t.wires.diff_rows, "N1e: index = quota");

        // The selected quota 2^20, index below it.
        let mut q = p.clone();
        match role {
            QuotaRole::Core => q.core_quota = 1 << QUOTA_BITS,
            QuotaRole::Leader => q.leader_quota = 1 << QUOTA_BITS,
            QuotaRole::Pow => q.pow_quota = 1 << QUOTA_BITS,
        }
        assert_eq!(check_poq::<S>(&q, &w), Err(PoqViolation::IndexOverQuota));
        // Its bytes (0, 0, 16) satisfy the sum gate; the top byte's range
        // check (2^4 · 16 = 256) is the only failure.
        let [publics, witness] = io::<S>(&q, &w);
        let trace = t.circuit.trace(&publics, &witness).expect("trace");
        assert_eq!(
            t.circuit.check(&trace, &publics),
            Err(CheckError::Byte),
            "quota = 2^20"
        );
        assert_eq!(t.circuit.constraints_hold(&trace, &publics), Ok(()));
    }
}

/// N3c at Q5: `pow_blend_difficulty` equal to the PoW ticket integer loses
/// (strict); one above it wins.
fn pow_difficulty_strict<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let (p, w) = instance::<S>(150, QuotaRole::Pow);
    let ticket = ticket_int::<S>(&pow_ticket::<S>(&p, &w));
    let mut q = p.clone();
    q.pow_blend_difficulty = &ticket + 1u8;
    check_poq::<S>(&q, &w).expect("ticket_int < difficulty: wins");
    let [publics, witness] = io::<S>(&q, &w);
    assert_eq!(check_with(&t.circuit, &publics, &witness, &[]), Ok(()));
    q.pow_blend_difficulty = ticket;
    assert_eq!(check_poq::<S>(&q, &w), Err(PoqViolation::PowNotWinning));
    let [publics, witness] = io::<S>(&q, &w);
    assert_eq!(
        check_with(&t.circuit, &publics, &witness, &[]),
        Err(CheckError::Constraint {
            row: t.wires.role_row
        })
    );
}

// ---------------------------------------------------------------------------
// L5, window slots (O1)

/// L5: `pol_sl = v_0 + 2^b·v_1` (`v_1 = 5`, `v_0 = 100`) in the window
/// `[pol_sl − v_0 − 1, pol_sl + 1]`, whose first slot has the low limb
/// `2^b − 1 > v_0`. The limbs `(v_0 + 2^b, v_1 − 1, …)` (the same integer)
/// pass both borrow chains of Q1 (shown on the chains alone), so only the
/// limb range checks reject them: their first failure is limb 0's range
/// check. Core role: the Leader branch takes the slot as data only.
fn non_canonical_slot_limbs_rejected<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let (l, bits) = limb_layout::<S::F>();
    let bits = bits as usize;
    let (v0, v1) = (100u64, 5u64);
    let slot = v0 + (v1 << bits);
    let (mut p, mut w) = instance::<S>(200, QuotaRole::Core);
    w.pol.pol_sl = slot;
    p.pol_window_first_slot = slot - v0 - 1;
    p.pol_window_last_slot = slot + 1;
    check_poq::<S>(&p, &w).expect("the honest slot is in the window");
    let [publics, witness] = io::<S>(&p, &w);
    assert_eq!(check_with(&t.circuit, &publics, &witness, &[]), Ok(()));

    let mut alias = Limbs::<S::F>::from_u64(slot).0;
    alias[0] += S::F::from_u64(1 << bits);
    alias[1] -= S::F::ONE;
    assert_eq!(alias.len(), l);
    // The two chains alone (their operands taken as ranged, unchecked)
    // accept the alias.
    let mut b = CircuitBuilder::<S>::new();
    let mut limbs = || {
        let w: Vec<Wire> = (0..l).map(|_| b.witness()).collect();
        RangedLimbs::assume_ranged(&w, bits)
    };
    let (first, sl, last) = (limbs(), limbs(), limbs());
    assert_le(&mut b, &first, &sl);
    assert_le(&mut b, &sl, &last);
    let chains = b.build();
    let chain_witness = [
        Limbs::<S::F>::from_u64(p.pol_window_first_slot).0,
        alias.clone(),
        Limbs::<S::F>::from_u64(p.pol_window_last_slot).0,
    ]
    .concat();
    assert_eq!(
        check_with(&chains, &[], &chain_witness, &[]),
        Ok(()),
        "the borrow chains alone accept the alias"
    );
    // The circuit: limb 0 is not below 2^b.
    let overrides: Vec<(Wire, S::F)> = t.wires.witness.pol_sl.iter().copied().zip(alias).collect();
    let r = check_with(&t.circuit, &publics, &witness, &overrides);
    assert_constraint_in(r, &t.wires.slot_range_rows[0], "pol_sl limb 0");
}

/// O1: a window slot is a 64-bit integer, every limb `< 2^b`. The first
/// (then the last) slot written `(s_0 + 2^b, s_1 − 1, …)`, the same
/// integer: rejected by its limb 0's range check.
fn window_slot_limbs_ranged<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let (_, bits) = limb_layout::<S::F>();
    let layout = poq_public_layout::<S>();
    let (p, w) = instance::<S>(210, QuotaRole::Core);
    for (range, rows, slot) in [
        (
            &layout.pol_window_first_slot,
            &t.wires.first_range_rows,
            p.pol_window_first_slot,
        ),
        (
            &layout.pol_window_last_slot,
            &t.wires.last_range_rows,
            p.pol_window_last_slot,
        ),
    ] {
        assert!(slot >> bits >= 1, "a slot with a non-zero limb 1");
        let [mut publics, witness] = io::<S>(&p, &w);
        publics[range.start] += S::F::from_u64(1 << bits);
        publics[range.start + 1] -= S::F::ONE;
        let r = check_with(&t.circuit, &publics, &witness, &[]);
        assert_constraint_in(r, &rows[0], "window slot limb 0");
    }
}

// ---------------------------------------------------------------------------
// Role flags

/// The role flags are bits summing to 1: two flags set, none, or a flag 2
/// with another `−1` (the sum kept 1), each rejected by its flag constraint,
/// the first failing constraint of the trace (later rows fail too: the
/// role check and the key nullifier follow the cheating flags; the
/// mix-attack test [`role_flag_mix_rejected`] isolates the flag
/// constraints). Quotas `3000, 2000, 1000` and `index = 500` keep the muxed
/// quota of every case but "none" in `(index, 2^20)`; with no flag the
/// muxed quota is 0 and Q2's range check fails too (the byte bus, checked
/// first).
fn role_flags<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let (mut p, mut w) = instance::<S>(300, QuotaRole::Core);
    (p.core_quota, p.leader_quota, p.pow_quota) = (3000, 2000, 1000);
    w.index = 500;
    check_poq::<S>(&p, &w).expect("honest");
    let [publics, witness] = io::<S>(&p, &w);
    let flags = t.wires.witness.role;
    let set = |v: [S::F; 3]| -> Vec<(Wire, S::F)> { flags.into_iter().zip(v).collect() };
    let (one, zero, two, minus) = (S::F::ONE, S::F::ZERO, S::F::TWO, S::F::NEG_ONE);
    for (v, row, byte, what) in [
        ([one, one, zero], t.wires.flag_sum_row, false, "two flags"),
        ([zero, zero, zero], t.wires.flag_sum_row, true, "no flag"),
        (
            [one, zero, one],
            t.wires.flag_sum_row,
            false,
            "Core and Pow",
        ),
        (
            [two, minus, zero],
            t.wires.flag_rows[0],
            false,
            "r_c = 2, r_l = −1",
        ),
        (
            [zero, two, minus],
            t.wires.flag_rows[1],
            false,
            "r_l = 2, r_p = −1",
        ),
        (
            [two, zero, minus],
            t.wires.flag_rows[0],
            false,
            "r_c = 2, r_p = −1",
        ),
    ] {
        let trace = t
            .circuit
            .trace_with_overrides(&publics, &witness, &set(v))
            .expect("trace");
        let expected = if byte {
            Err(CheckError::Byte)
        } else {
            Err(CheckError::Constraint { row })
        };
        assert_eq!(t.circuit.check(&trace, &publics), expected, "{what}");
        assert_eq!(
            t.circuit.constraints_hold(&trace, &publics),
            Err(CheckError::Constraint { row }),
            "{what}: the first failing constraint"
        );
    }
}

/// The role-flag mix attack: flags summing to 1 with one of them not a bit,
/// chosen so that the role check holds — e.g. `(1, 1, −1)` on a Core
/// instance (`registered = 1`, `leader = pow_wins = 0`), whose key
/// `core_sk + staking_sk − pow_nonce` is free (`staking_sk`, `pow_nonce` are
/// any witness): unlimited key nullifiers for one registered key. Each case
/// publishes the key nullifier its cheating key and `x` give (read from the
/// trace), so that Q2, the role check and the key-nullifier equality all
/// hold (checked on the cells), and only the bit constraint of the non-bit
/// flag rejects it: `check` and `constraints_hold` fail exactly on its row.
/// One case per flag position, and the general `(1, a, −a)`.
fn role_flag_mix_rejected<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let layout = poq_public_layout::<S>();
    let flags = t.wires.witness.role;
    let (one, minus) = (S::F::ONE, S::F::NEG_ONE);
    let a = S::F::from_u64(5);
    let cases = [
        (
            QuotaRole::Core,
            (4000, 2000, 1000),
            [one, one, minus],
            2,
            "(1, 1, −1), Core",
        ),
        (
            QuotaRole::Core,
            (4000, 2000, 1000),
            [one, minus, one],
            1,
            "(1, −1, 1), Core",
        ),
        (
            QuotaRole::Pow,
            (1000, 2000, 4000),
            [minus, one, one],
            0,
            "(−1, 1, 1), Pow",
        ),
        (
            QuotaRole::Core,
            (4000, 2000, 1000),
            [one, a, -a],
            1,
            "(1, 5, −5), Core",
        ),
    ];
    // One instance per case: seeds 310, 311, 312, 313.
    for (seed, (role, quotas, v, i, what)) in (310..).zip(cases) {
        let (mut p, mut w) = instance::<S>(seed, role);
        (p.core_quota, p.leader_quota, p.pow_quota) = quotas;
        w.index = 500;
        let honest_kn = check_poq::<S>(&p, &w).expect("honest");
        let [mut publics, witness] = io::<S>(&p, &w);
        let overrides: Vec<(Wire, S::F)> = flags.into_iter().zip(v).collect();
        // The cheating key and x, from the trace; their key nullifier.
        let trace = t
            .circuit
            .trace_with_overrides(&publics, &witness, &overrides)
            .expect("trace");
        let cells = |ws: &[Wire]| -> Vec<S::F> {
            ws.iter().map(|&x| value(&t.circuit, &trace, x)).collect()
        };
        let index = value(&t.circuit, &trace, t.wires.witness.index);
        let sr = selection_randomness::<S>(&cells(&t.wires.key), index, &cells(&t.wires.x));
        let kn = S::hash(Dst::KeyNullifierV1, &sr.0);
        assert_ne!(kn, honest_kn, "{what}: a fresh key nullifier");
        publics[layout.key_nullifier.clone()].copy_from_slice(&kn.0);
        let trace = t
            .circuit
            .trace_with_overrides(&publics, &witness, &overrides)
            .expect("trace");
        // Every other part holds: the role check and the key nullifier.
        let bits = cells(&[t.wires.registered.bit, t.wires.leader, t.wires.pow_wins]);
        let check: S::F = v.iter().zip(&bits).map(|(&r, &b)| r * b).sum();
        assert_eq!(check, one, "{what}: the role check holds");
        assert_eq!(cells(&t.wires.key_nullifier_out.digest), kn.0, "{what}");
        let quota = value(&t.circuit, &trace, t.wires.quota).as_canonical_u64();
        assert!((501..1 << QUOTA_BITS).contains(&quota), "{what}: Q2 holds");
        let row = t.wires.flag_rows[i];
        assert_eq!(
            t.circuit.check(&trace, &publics),
            Err(CheckError::Constraint { row }),
            "{what}"
        );
        assert_eq!(
            t.circuit.constraints_hold(&trace, &publics),
            Err(CheckError::Constraint { row }),
            "{what}"
        );
    }
}

// ---------------------------------------------------------------------------
// O1: N1a, N1b, N1c, N1d (Q0, Q4, Q5)

/// N1c (Q0): `pol_t0`, `pol_t1`, then `pow_blend_difficulty` equal to
/// `VRF_order`, limbs in range: rejected by its chain `< VRF_order`, for
/// every role.
fn public_at_vrf_order_rejected<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    for (i, role) in ROLES.into_iter().enumerate() {
        let (p, w) = instance::<S>(400 + i as u64, role);
        for (which, chain) in [
            (0, &t.wires.lottery.below_t0),
            (1, &t.wires.lottery.below_t1),
            (2, &t.wires.below_difficulty),
        ] {
            let mut q = p.clone();
            match which {
                0 => q.pol_t0 = vrf_order::<S>(),
                1 => q.pol_t1 = vrf_order::<S>(),
                _ => q.pow_blend_difficulty = vrf_order::<S>(),
            }
            assert_eq!(check_poq::<S>(&q, &w), Err(PoqViolation::PublicOutOfRange));
            let [publics, witness] = io::<S>(&q, &w);
            assert_eq!(
                check_with(&t.circuit, &publics, &witness, &[]),
                Err(CheckError::Constraint {
                    row: last_chain_row(&t.circuit, chain)
                }),
                "{role:?}: constant {which} = VRF_order"
            );
        }
    }
}

/// `w` with the low leaf `(low_nf, next_nf)` and `pol_eligible_aged` the
/// root it proves (Q4's root comparison holds; an aged IMT that does not
/// keep the invariants of §5.3, which the circuit does not check).
fn with_low_leaf<S: AirSuite>(
    p: &PoqPublic<S::F>,
    w: &PoqWitness<S::F>,
    low_nf: Digest<S::F>,
    next_nf: Digest<S::F>,
) -> Instance<S> {
    let mut w = w.clone();
    w.pol.low_leaf_nf = low_nf;
    w.pol.low_leaf_next_nf = next_nf;
    let mut p = p.clone();
    p.pol_eligible_aged = aged_root::<S>(&w);
    (p, w)
}

/// A Leader instance whose nullifier has `nf_0, nf_1 ∉ {0, p − 1}`.
fn interior_leader<S: AirSuite>(from: u64) -> Instance<S> {
    (from..)
        .map(|seed| instance::<S>(seed, QuotaRole::Leader))
        .find(|(_, w)| {
            note_nf::<S>(w).0[..2]
                .iter()
                .all(|x| (1..order::<S>() - 1).contains(&x.as_canonical_u64()))
        })
        .expect("a seed")
}

/// A spent note at the freeze (Leader): the low leaf `(low_nf, nf)`, the
/// aged root recomputed so that the root comparison holds; `NotLeader`.
fn spent_leader<S: AirSuite>(seed: u64) -> Instance<S> {
    let (p, w) = instance::<S>(seed, QuotaRole::Leader);
    let nf = note_nf::<S>(&w);
    let (p, w) = with_low_leaf::<S>(&p, &w, w.pol.low_leaf_nf.clone(), nf);
    assert_eq!(check_poq::<S>(&p, &w), Err(PoqViolation::NotLeader));
    (p, w)
}

/// N1a at Q4: the low leaf `(low_nf, nf)` of a note spent at the freeze is
/// rejected by the role check (honest hints); each element `e` of
/// `next_nf = nf` decomposed as `[nf_e] + p` (canonical limbs overridden:
/// the comparison bit becomes 1, the role check holds) is rejected by the
/// canonical decomposition (KoalaBear full witness; on Goldilocks a
/// hash-output element has no alias in 64 bits but below `2^32 − 1`, so
/// the alias runs on [`unspent_bit`], the circuit's function, with chosen
/// digests, in every suite).
fn spent_note_aliased_next_rejected<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let u = &t.wires.unspent;
    let p_ord = u128::from(order::<S>());
    let (p, w) = (500..)
        .map(spent_leader::<S>)
        .find(|(_, w)| {
            is_goldilocks::<S>()
                || w.pol
                    .low_leaf_next_nf
                    .0
                    .iter()
                    .any(|x| x.as_canonical_u64() < alias_bound::<S>())
        })
        .expect("a seed");
    let [publics, witness] = io::<S>(&p, &w);
    assert_eq!(
        check_with(&t.circuit, &publics, &witness, &[]),
        Err(CheckError::Constraint {
            row: t.wires.role_row
        }),
        "the spent note, honest hints: the role check"
    );
    for (e, x) in w.pol.low_leaf_next_nf.0.iter().enumerate() {
        let x = x.as_canonical_u64();
        match container_limbs::<S>(u128::from(x) + p_ord) {
            Some(alias) => {
                let overrides: Vec<(Wire, S::F)> =
                    u.next_limbs[e].iter().copied().zip(alias).collect();
                let r = check_with(&t.circuit, &publics, &witness, &overrides);
                assert_alias_rejected::<S>(r, x, &u.next_canonical_rows[e], &format!("e = {e}"));
            }
            None => assert!(is_goldilocks::<S>() && x >= alias_bound::<S>()),
        }
    }
    // On the builder function: low = 0^D, next = nf with nf_e below the
    // alias bound, the bit required 1.
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let low: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let nf: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let next: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let ub = unspent_bit(&mut b, &low, &nf, &next);
    let one = b.constant(S::F::ONE);
    let bit_row = b.num_gate_rows();
    b.assert_eq(ub.bit, one);
    let circuit = b.build();
    let mut rng = SmallRng::seed_from_u64(510);
    for e in 0..d {
        let mut nf_v = random_elems::<S>(&mut rng, d);
        nf_v[0] = S::F::from_u64(1 + nf_v[0].as_canonical_u64() % (order::<S>() - 1));
        let x = alias_bound::<S>() - 1 - e as u64;
        nf_v[e] = S::F::from_u64(x);
        let witness: Vec<S::F> = [vec![S::F::ZERO; d], nf_v.clone(), nf_v].concat();
        assert_eq!(
            check_with(&circuit, &[], &witness, &[]),
            Err(CheckError::Constraint { row: bit_row }),
            "e = {e}: next_nf = nf"
        );
        let alias = container_limbs::<S>(u128::from(x) + p_ord).expect("fits");
        let overrides: Vec<(Wire, S::F)> = ub.next_limbs[e].iter().copied().zip(alias).collect();
        let r = check_with(&circuit, &[], &witness, &overrides);
        assert_constraint_in(r, &ub.next_canonical_rows[e], &format!("e = {e}"));
    }
}

/// `x + k` in `F_p`, checked not to wrap.
fn up<S: AirSuite>(x: S::F, k: u64) -> S::F {
    assert!(x.as_canonical_u64() + k < order::<S>());
    x + S::F::from_u64(k)
}

/// `x − k` in `F_p`, checked not to wrap.
fn down<S: AirSuite>(x: S::F, k: u64) -> S::F {
    assert!(x.as_canonical_u64() >= k);
    x - S::F::from_u64(k)
}

/// N1d at Q4: `low_nf` with `[low_0] > [nf_0]`, `[low_1] < [nf_1]` (so
/// `low_nf > nf`), then `next_nf` with `[nf_0] > [next_0]`,
/// `[nf_1] < [next_1]`: rejected by the role check, and, with the
/// comparison bit claimed 1, by the per-element accumulation.
fn later_index_rejected<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let u = &t.wires.unspent;
    let (p, w) = interior_leader::<S>(520);
    let nf = note_nf::<S>(&w);
    let mut low = nf.clone();
    low.0[0] = up::<S>(nf.0[0], 1);
    low.0[1] = down::<S>(nf.0[1], 1);
    let mut next = nf.clone();
    next.0[0] = down::<S>(nf.0[0], 1);
    next.0[1] = up::<S>(nf.0[1], 1);
    for (low, next, bit, what) in [
        (low, w.pol.low_leaf_next_nf.clone(), u.low_lt, "low_nf"),
        (w.pol.low_leaf_nf.clone(), next, u.next_lt, "next_nf"),
    ] {
        let (q, v) = with_low_leaf::<S>(&p, &w, low, next);
        assert_eq!(check_poq::<S>(&q, &v), Err(PoqViolation::NotLeader));
        let [publics, witness] = io::<S>(&q, &v);
        assert_eq!(
            check_with(&t.circuit, &publics, &witness, &[]),
            Err(CheckError::Constraint {
                row: t.wires.role_row
            }),
            "{what}"
        );
        let r = check_with(&t.circuit, &publics, &witness, &[(bit, S::F::ONE)]);
        assert_constraint_in(r, &u.rows, &format!("{what}: the bit claimed 1"));
    }
}

/// N1b on the PoW ticket (Q5): a digit `d_i` (`i < k`) decomposed as
/// `[d_i] + p`: rejected within its decomposition (below `2^24 − 1`) or by
/// the top-byte check (KoalaBear full witness, a seed with such a digit).
/// On Goldilocks no hash-output digit has an alias in 64 bits but below
/// `2^32 − 1`; the chosen-digit case is `tests/lottery.rs`.
fn pow_ticket_element_plus_p_rejected<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let digits = &t.wires.pow_int.digits;
    let k = S::TICKET_LIMBS;
    let p_ord = u128::from(order::<S>());
    let (p, w) = (600..)
        .map(|seed| instance::<S>(seed, QuotaRole::Pow))
        .find(|(p, w)| {
            is_goldilocks::<S>()
                || pow_ticket::<S>(p, w).0[..k]
                    .iter()
                    .any(|x| x.as_canonical_u64() < alias_bound::<S>())
        })
        .expect("a seed");
    let [publics, witness] = io::<S>(&p, &w);
    let first_row = |limbs: &[Wire]| {
        limbs
            .iter()
            .flat_map(|&l| rows_of(&t.circuit, l))
            .min()
            .expect("a row")
    };
    let d = pow_ticket::<S>(&p, &w);
    for i in 0..k {
        let x = d.0[i].as_canonical_u64();
        let Some(alias) = container_limbs::<S>(u128::from(x) + p_ord) else {
            assert!(is_goldilocks::<S>() && x >= alias_bound::<S>(), "d_{i}");
            continue;
        };
        let overrides: Vec<(Wire, S::F)> = digits[i].iter().copied().zip(alias).collect();
        let r = check_with(&t.circuit, &publics, &witness, &overrides);
        let end = digits.get(i + 1).map_or_else(
            || first_row(t.wires.pow_int.ticket.limbs()),
            |l| first_row(l),
        );
        let rows = first_row(&digits[i])..end;
        assert_alias_rejected::<S>(r, x, &rows, &format!("d_{i}"));
    }
}

// ---------------------------------------------------------------------------
// O3: N3a at Q4

/// N3a: a Leader whose note loses honestly against
/// `lottery_constants(2^64 − 1)`; the residue `(q − 1, r + V)`, every limb in
/// range, satisfies the identity and makes the lottery bit 1 (the role
/// check holds); only `r < V` rejects it.
fn forged_residue_rejected<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let thr = &t.wires.lottery.threshold;
    let m = mul_limb_bits::<S::F>();
    let order = vrf_order::<S>();
    let (t0, t1) = lottery_constants::<S>(u64::MAX);
    let n_r = thr.r.limbs().len();
    let (p, w, q, r) = (700..)
        .find_map(|seed| {
            let (mut p, w) = instance::<S>(seed, QuotaRole::Leader);
            p.pol_t0 = t0.clone();
            p.pol_t1 = t1.clone();
            let v = BigUint::from(w.pol.value);
            let prod = &v * (&p.pol_t0 + &p.pol_t1 * &v);
            let (q, r) = (&prod / &order, &prod % &order);
            let fits = ((&r + &order).bits() as usize) <= m * n_r;
            let loses = !wins::<S>(&ticket::<S>(&p, &w), w.pol.value, &p.pol_t0, &p.pol_t1);
            (fits && loses && q >= BigUint::from(1u8)).then_some((p, w, q, r))
        })
        .expect("a seed");
    assert_eq!(check_poq::<S>(&p, &w), Err(PoqViolation::NotLeader));
    let [publics, witness] = io::<S>(&p, &w);
    assert_eq!(
        check_with(&t.circuit, &publics, &witness, &[]),
        Err(CheckError::Constraint {
            row: t.wires.role_row
        }),
        "honest hints: the lottery bit is 0"
    );
    let limbs = |x: &BigUint, n: usize| -> Vec<S::F> {
        (0..n)
            .map(|j| {
                let limb = (x >> (m * j)) & ((BigUint::from(1u8) << m) - 1u8);
                S::F::from_u64(u64::try_from(limb).expect("a limb"))
            })
            .collect()
    };
    let mut overrides: Vec<(Wire, S::F)> = thr
        .q
        .limbs()
        .iter()
        .copied()
        .zip(limbs(&(&q - 1u8), thr.q.limbs().len()))
        .collect();
    overrides.extend(
        thr.r
            .limbs()
            .iter()
            .copied()
            .zip(limbs(&(&r + &order), n_r)),
    );
    let trace = t
        .circuit
        .trace_with_overrides(&publics, &witness, &overrides)
        .expect("trace");
    assert_eq!(value(&t.circuit, &trace, t.wires.wins), S::F::ONE);
    assert_eq!(
        t.circuit.check(&trace, &publics),
        Err(CheckError::Constraint {
            row: last_chain_row(&t.circuit, &thr.below)
        })
    );
}

// ---------------------------------------------------------------------------
// O4: N4

/// N4 (f): one padding element `x_e` (`e = L`) of the Leader `x` set to 1.
/// The mux output overridden (the key nullifier recomputed and published):
/// rejected by its mux gate (`x_e = r_l·0 + (1 − r_l)·en_e`). The absorbed
/// lane of the selection randomness changed instead (the permutation and
/// the key nullifier recomputed): the lane is a port of the wire `x_e`, so
/// the wire bus rejects it, and nothing else does.
fn leader_padding_rejected<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let (l, _) = limb_layout::<S::F>();
    let (d, se) = (S::DIGEST_LEN, S::SECRET_LEN);
    let e = l;
    let (p, w) = instance::<S>(800, QuotaRole::Leader);
    let layout = poq_public_layout::<S>();

    // The mux output.
    let (key, mut x) = key_and_x::<S>(&p, &w);
    x[e] = S::F::ONE;
    let sr = selection_randomness::<S>(&key, S::F::from_u32(w.index), &x);
    let kn = S::hash(Dst::KeyNullifierV1, &sr.0);
    let [mut publics, witness] = io::<S>(&p, &w);
    publics[layout.key_nullifier.clone()].copy_from_slice(&kn.0);
    let r = check_with(&t.circuit, &publics, &witness, &[(t.wires.x[e], S::F::ONE)]);
    assert_eq!(
        r,
        Err(CheckError::Constraint {
            row: t.wires.x_rows[e].end - 1
        }),
        "the mux output"
    );

    // The absorbed lane.
    let [mut publics, witness] = io::<S>(&p, &w);
    let r_len = S::WIDTH - d;
    let at = se + 1 + e;
    let sr_call = &t.wires.selection_randomness;
    let kn_range = layout.key_nullifier.clone();
    let trace = lane_tampered(
        &t,
        &mut publics,
        &witness,
        sr_call,
        at / r_len,
        d + at % r_len,
        |_| true,
        |publics, sr| {
            let kn = S::hash(Dst::KeyNullifierV1, sr);
            publics[kn_range.clone()].copy_from_slice(&kn.0);
        },
    );
    assert_eq!(t.circuit.check(&trace, &publics), Err(CheckError::Bus));
    assert_eq!(t.circuit.constraints_hold(&trace, &publics), Ok(()));
    assert_eq!(
        t.circuit.bus_report(&trace, &publics),
        (vec![t.wires.x[e]], true),
        "only x_e is unbalanced"
    );
}

/// N4 (c): lane `W − 1`, a tail lane of the key nullifier (`n = D`) in every
/// suite, set with the new key nullifier published: rejected by the mask on
/// the permutation's first row.
fn key_nullifier_tail_lane_rejected<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let call = &t.wires.key_nullifier_out;
    assert_eq!(
        t.circuit.hash_schedule()[call.call()].permutations::<S>(),
        1
    );
    assert!(2 * S::DIGEST_LEN < S::WIDTH, "a tail lane");
    let kn_range = poq_public_layout::<S>().key_nullifier;
    for (i, role) in ROLES.into_iter().enumerate() {
        let (p, w) = instance::<S>(810 + i as u64, role);
        let [mut publics, witness] = io::<S>(&p, &w);
        let trace = lane_tampered(
            &t,
            &mut publics,
            &witness,
            call,
            0,
            S::WIDTH - 1,
            |_| true,
            |publics, kn| publics[kn_range.clone()].copy_from_slice(kn),
        );
        let rpp = PermutationAir::<S>::rows_per_permutation();
        assert_eq!(
            t.circuit.check(&trace, &publics),
            Err(CheckError::Constraint {
                row: first_perm(&t.circuit, call.call()) * rpp
            }),
            "{role:?}"
        );
    }
}

/// N4 (c): the PoW ticket (`n = SE + D`) has a tail lane on Goldilocks only
/// (7 of 8 rate lanes; 15 of 15 on KoalaBear). Lane `W − 1` ground until the
/// ticket still wins (Pow role): rejected by the mask.
fn pow_ticket_tail_lane_rejected<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let (d, se) = (S::DIGEST_LEN, S::SECRET_LEN);
    let call = &t.wires.pow_ticket;
    if se + d >= S::WIDTH - d {
        assert!(!is_goldilocks::<S>(), "no tail lane on KoalaBear only");
        return;
    }
    assert_eq!(
        t.circuit.hash_schedule()[call.call()].permutations::<S>(),
        1
    );
    let (p, w) = instance::<S>(820, QuotaRole::Pow);
    let [mut publics, witness] = io::<S>(&p, &w);
    let difficulty = p.pow_blend_difficulty.clone();
    let trace = lane_tampered(
        &t,
        &mut publics,
        &witness,
        call,
        0,
        S::WIDTH - 1,
        |dg| ticket_int::<S>(&Digest(dg.to_vec())) < difficulty,
        |_, _| {},
    );
    let rpp = PermutationAir::<S>::rows_per_permutation();
    assert_eq!(
        t.circuit.check(&trace, &publics),
        Err(CheckError::Constraint {
            row: first_perm(&t.circuit, call.call()) * rpp
        })
    );
}

// ---------------------------------------------------------------------------
// O5: N5a

/// N5a: `core_root` (Q3, Core) or `pol_eligible_aged` (Q4, Leader) increased
/// by one in its last, then its first, element: the comparison bit is 0 and
/// the role check rejects it; with that element's equality bit claimed 1,
/// its inverse gadget rejects it.
fn root_element_case<S: AirSuite>(aged: bool) {
    let t = poq_circuit_wires::<S>();
    let layout = poq_public_layout::<S>();
    let (role, range, eq, violation) = if aged {
        (
            QuotaRole::Leader,
            layout.pol_eligible_aged,
            &t.wires.aged_eq,
            PoqViolation::NotLeader,
        )
    } else {
        (
            QuotaRole::Core,
            layout.core_root,
            &t.wires.registered,
            PoqViolation::NotRegistered,
        )
    };
    let (p, w) = instance::<S>(900, role);
    for e in [S::DIGEST_LEN - 1, 0] {
        let mut q = p.clone();
        let root = if aged {
            &mut q.pol_eligible_aged
        } else {
            &mut q.core_root
        };
        root.0[e] += S::F::ONE;
        let changed = root.0[e];
        assert_eq!(check_poq::<S>(&q, &w), Err(violation));
        let [publics, witness] = io::<S>(&q, &w);
        assert_eq!(publics[range.start + e], changed);
        assert_eq!(
            check_with(&t.circuit, &publics, &witness, &[]),
            Err(CheckError::Constraint {
                row: t.wires.role_row
            }),
            "element {e}"
        );
        let r = check_with(&t.circuit, &publics, &witness, &[(eq.eqs[e], S::F::ONE)]);
        assert_constraint_in(r, &eq.rows[e], &format!("element {e}, eq claimed 1"));
    }
}

fn core_root_element_rejected<S: AirSuite>() {
    root_element_case::<S>(false);
}

fn aged_root_element_rejected<S: AirSuite>() {
    root_element_case::<S>(true);
}

// ---------------------------------------------------------------------------
// Malformed public values (Review Focus 5)

type Malformed<F> = (PoqPublic<F>, Digest<F>, PublicEncodingError);

/// Malformed variants of `(p, kn)`, each with its encoding error: a
/// `core_root` one element short, a `pol_epoch_nonce` one element long, a
/// `pol_eligible_aged` empty, a `key_nullifier` short, `pol_t0 = 2^{bK}` (the
/// least with no encoding), `pol_t1`, `pow_blend_difficulty = 2^300`, and on
/// KoalaBear a quota `= p` (no encoding as one element).
fn malformed<S: AirSuite>(p: &PoqPublic<S::F>, kn: &Digest<S::F>) -> Vec<Malformed<S::F>> {
    let d = S::DIGEST_LEN;
    let (_, bits) = limb_layout::<S::F>();
    let cap = bits as usize * vrf_limb_count::<S>();
    let length = |field, got| PublicEncodingError::DigestLength {
        field,
        index: 0,
        expected: d,
        got,
    };
    let out = |field| PublicEncodingError::ConstantOutOfRange { field, bits: cap };
    let mut cases = Vec::new();
    let mut q = p.clone();
    q.core_root.0.pop();
    cases.push((q, kn.clone(), length("core_root", d - 1)));
    let mut q = p.clone();
    q.pol_epoch_nonce.0.push(S::F::ZERO);
    cases.push((q, kn.clone(), length("pol_epoch_nonce", d + 1)));
    let mut q = p.clone();
    q.pol_eligible_aged.0.clear();
    cases.push((q, kn.clone(), length("pol_eligible_aged", 0)));
    let mut short = kn.clone();
    short.0.pop();
    cases.push((p.clone(), short, length("key_nullifier", d - 1)));
    let mut q = p.clone();
    q.pol_t0 = BigUint::from(1u8) << cap;
    cases.push((q, kn.clone(), out("pol_t0")));
    let mut q = p.clone();
    q.pol_t1 = BigUint::from(1u8) << 300;
    cases.push((q, kn.clone(), out("pol_t1")));
    let mut q = p.clone();
    q.pow_blend_difficulty = BigUint::from(1u8) << 300;
    cases.push((q, kn.clone(), out("pow_blend_difficulty")));
    if let Ok(at_p) = u32::try_from(order::<S>()) {
        let mut q = p.clone();
        q.leader_quota = at_p;
        cases.push((
            q,
            kn.clone(),
            PublicEncodingError::QuotaOutOfRange {
                field: "leader_quota",
                quota: at_p,
            },
        ));
    }
    cases
}

/// Review Focus 5: public values with no encoding are an `Err` of the
/// encoder and of `prove_poq`, never a panic.
fn malformed_public_values_rejected<S: AirSuite, SC: CircuitConfig<S>>(config: &SC) {
    let d = S::DIGEST_LEN;
    let (p, w) = instance::<S>(1000, QuotaRole::Core);
    let kn = check_poq::<S>(&p, &w).expect("honest");
    for (p, kn, expected) in malformed::<S>(&p, &kn) {
        assert_eq!(poq_public_values::<S>(&p, &kn), Err(expected));
    }
    for (field, edit) in [
        ("core_root", 0usize),
        ("pol_epoch_nonce", 1),
        ("pol_eligible_aged", 2),
    ] {
        let mut q = p.clone();
        match edit {
            0 => q.core_root.0.pop(),
            1 => q.pol_epoch_nonce.0.pop(),
            _ => q.pol_eligible_aged.0.pop(),
        };
        assert!(
            matches!(
                prove_poq::<S, SC>(config, &q, &w),
                Err(PoqProveError::Malformed(PublicEncodingError::DigestLength {
                    field: f,
                    expected,
                    got,
                    ..
                })) if f == field && expected == d && got == d - 1
            ),
            "{field}"
        );
    }
    let mut big = p.clone();
    big.pow_blend_difficulty = vrf_order::<S>();
    assert!(matches!(
        prove_poq::<S, SC>(config, &big, &w),
        Err(PoqProveError::Statement(PoqViolation::PublicOutOfRange))
    ));
    big.pow_blend_difficulty = BigUint::from(1u8) << 300;
    assert!(matches!(
        prove_poq::<S, SC>(config, &big, &w),
        Err(PoqProveError::Statement(PoqViolation::PublicOutOfRange))
    ));
}

// ---------------------------------------------------------------------------
// Shape, degree

/// The circuit's hash calls and permutations (spec §5.2 counts): the core
/// key and its 20-level path; the aged IMT leaf and its path; the note's
/// keys, commitment and path, the aged set leaf and path; the lottery
/// ticket, the nullifier, the PoW ticket, the selection randomness and the
/// key nullifier.
fn shape<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
    let c = &t.circuit;
    let schedule = c.hash_schedule();
    let perms: usize = schedule.iter().map(|s| s.permutations::<S>()).sum();
    let (l, _) = limb_layout::<S::F>();
    let (d, se) = (S::DIGEST_LEN, S::SECRET_LEN);
    let r = S::WIDTH - d;
    let p = |n: usize| n.div_ceil(r).max(1);
    let (core, pol) = (20, 40);
    assert_eq!(schedule.len(), 11 + core + 3 * pol);
    assert_eq!(
        perms,
        p(se)
            + core
            + p(2 * d)
            + pol
            + 2 * p(se)
            + p(l + 3 * d)
            + pol
            + p(2 * d)
            + pol
            + p(2 * d + l + se)
            + p(d + se)
            + p(se + d)
            + p(se + 1 + d)
            + p(d)
    );
    assert_eq!(c.num_public(), poq_public_layout::<S>().len);
    let shape = c.shape();
    let rpp = PermutationAir::<S>::rows_per_permutation();
    assert_eq!(shape.used_hash_rows, perms * rpp);
    println!(
        "{}: calls {}, permutations {}, rows/perm {}, hash rows {}, gate rows {} (lottery {}, \
         pow {}), height {}, main {}, prep {}, periodic {}, aux (ext) {}, publics {}, witness {}, \
         degree {}",
        S::NAME,
        schedule.len(),
        perms,
        rpp,
        shape.used_hash_rows,
        shape.used_gate_rows,
        t.wires.lottery_rows.len(),
        t.wires.pow_rows.len(),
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

fn poq_degree<S: AirSuite>() {
    let t = poq_circuit_wires::<S>();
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
    for case in &v.poq {
        let (proof, kn) = prove_poq::<S, SC>(config, &case.public, &case.witness).expect("prover");
        assert_eq!(kn, case.outputs);
        verify_poq::<S, SC>(config, &case.public, &kn, &proof).expect("verifier");
        let bytes = postcard::to_allocvec(&proof).expect("serialize").len();
        println!(
            "{}: PoQ ({:?}) proof {bytes} bytes (suite configuration)",
            S::NAME,
            case.witness.role
        );
    }
}

/// N6's byte-length case for `k_part_*` (spec §2.6 N6 and O6, §2.2): a
/// 17-byte `k_part` (a zero byte appended) has exactly the public values of
/// the 16-byte one in every suite, and so has a 15-byte one (a trailing
/// zero byte removed) on Goldilocks (7-byte chunks: 3 elements each). On
/// KoalaBear (3-byte chunks) 15 bytes are 5 elements, one fewer than 16
/// bytes' 6, so that case changes the public-value length (`PublicLength`,
/// `public_values_bound`). The aliased cases cannot be rejected on public
/// values; the API type `[u8; 16]` excludes them here, and prover A's
/// transcript binding (O6: each byte input length-prefixed at its fixed
/// length) rejects a 15- or 17-byte `k_part_*`: `ZkConfig::verify` returns
/// `VerifyError::ByteInputs` before absorbing anything
/// (`tests/transcript.rs`, `n6`). The unbound non-ZK baseline
/// (`suite_config`) still has only the API type. This test pins the
/// public-value layer's aliasing.
fn k_part_byte_length_aliases<S: AirSuite>() {
    let mut k = [0u8; K_PART_BYTES];
    for (i, byte) in k.iter_mut().enumerate() {
        *byte = i as u8 + 1;
    }
    k[K_PART_BYTES - 1] = 0;
    let elems = k_part_elems::<S::F>(&k);
    assert_eq!(elems.len(), k_part_elem_count::<S::F>());
    let mut long = k.to_vec();
    long.push(0);
    assert_eq!(bytes_to_elems::<S::F>(&long), elems, "17 bytes");
    let short = bytes_to_elems::<S::F>(&k[..K_PART_BYTES - 1]);
    if S::F::ORDER_U64 > 1 << 56 {
        assert_eq!(short, elems, "15 bytes (Goldilocks)");
    } else {
        assert_eq!(short.len(), elems.len() - 1, "15 bytes (KoalaBear)");
        assert_eq!(short[..], elems[..elems.len() - 1]);
    }
}

/// N6, public part: the honest proof fails `verify` with any one public
/// element changed (every position of the layout), or with a `k_part_one`
/// one element short or long; malformed inputs are an `Err` of
/// `verify_poq`.
fn public_values_bound<S: AirSuite, SC: CircuitConfig<S>>(config: &SC) {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.poq[1];
    let t = poq_circuit_wires::<S>();
    let publics = poq_public_values::<S>(&case.public, &case.outputs).expect("encodable");
    let witness = poq_witness::<S>(&case.witness);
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
    let layout = poq_public_layout::<S>();
    assert_eq!(publics.len(), layout.len);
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
    for (p, kn, expected) in malformed::<S>(&case.public, &case.outputs) {
        assert_eq!(
            verify_poq::<S, SC>(config, &p, &kn, &proof),
            Err(PoqVerifyError::Malformed(expected))
        );
    }
    assert_eq!(
        verify_poq::<S, SC>(config, &case.public, &case.outputs, &proof),
        Ok(())
    );
    let mut short = publics.clone();
    short.remove(layout.k_part_one.end - 1);
    assert_eq!(
        t.circuit.verify(config, &short, &proof),
        Err(VerifyError::PublicLength {
            expected: layout.len,
            got: layout.len - 1
        })
    );
    let mut long = publics.clone();
    long.insert(layout.k_part_one.end, S::F::ZERO);
    assert_eq!(
        t.circuit.verify(config, &long, &proof),
        Err(VerifyError::PublicLength {
            expected: layout.len,
            got: layout.len + 1
        })
    );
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
            fn random_instances_check() {
                super::random_instances_check::<S>();
            }

            #[test]
            fn boundaries() {
                super::boundaries::<S>();
            }

            #[test]
            fn pow_difficulty_strict() {
                super::pow_difficulty_strict::<S>();
            }

            #[test]
            fn non_canonical_slot_limbs_rejected() {
                super::non_canonical_slot_limbs_rejected::<S>();
            }

            #[test]
            fn window_slot_limbs_ranged() {
                super::window_slot_limbs_ranged::<S>();
            }

            #[test]
            fn role_flags() {
                super::role_flags::<S>();
            }

            #[test]
            fn role_flag_mix_rejected() {
                super::role_flag_mix_rejected::<S>();
            }

            #[test]
            fn public_at_vrf_order_rejected() {
                super::public_at_vrf_order_rejected::<S>();
            }

            #[test]
            fn spent_note_aliased_next_rejected() {
                super::spent_note_aliased_next_rejected::<S>();
            }

            #[test]
            fn later_index_rejected() {
                super::later_index_rejected::<S>();
            }

            #[test]
            fn pow_ticket_element_plus_p_rejected() {
                super::pow_ticket_element_plus_p_rejected::<S>();
            }

            #[test]
            fn forged_residue_rejected() {
                super::forged_residue_rejected::<S>();
            }

            #[test]
            fn leader_padding_rejected() {
                super::leader_padding_rejected::<S>();
            }

            #[test]
            fn key_nullifier_tail_lane_rejected() {
                super::key_nullifier_tail_lane_rejected::<S>();
            }

            #[test]
            fn pow_ticket_tail_lane_rejected() {
                super::pow_ticket_tail_lane_rejected::<S>();
            }

            #[test]
            fn core_root_element_rejected() {
                super::core_root_element_rejected::<S>();
            }

            #[test]
            fn aged_root_element_rejected() {
                super::aged_root_element_rejected::<S>();
            }

            #[test]
            fn malformed_public_values_rejected() {
                super::malformed_public_values_rejected::<S, _>(&test_config::<S>());
            }

            #[test]
            fn k_part_byte_length_aliases() {
                super::k_part_byte_length_aliases::<S>();
            }

            #[test]
            fn shape() {
                super::shape::<S>();
            }

            #[test]
            fn poq_degree() {
                super::poq_degree::<S>();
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
