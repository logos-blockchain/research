//! Tests of the PoL circuit (spec §7, §2.6 O1, O3, O4, O5, O6) on the four
//! suites.
//!
//! - Completeness: the committed vectors (`vectors/<suite>/pol.json`)
//!   check, and the circuit's entropy contribution and reward commitment
//!   are `check_pol`'s outputs; three honest instances of `build_pol`.
//! - N1a: the low leaf `(low_nf, nf)` of a spent note, with an element of
//!   `next_nf` decomposed as `[nf_e] + p`: on KoalaBear in a full witness
//!   (every element; the instance has one below `2^24 − 1`, where the alias
//!   passes the byte checks and only the canonical gate rejects it); in
//!   every suite on P4–P5's builder function with an element below
//!   `2^32 − 1`. N1b: a lottery ticket element decomposed as `[d_i] + p`
//!   (KoalaBear full witness; on Goldilocks no alias of a hash-output
//!   element fits 64 bits). N1c: `t0` or `t1` equal to `VRF_order`. N1d:
//!   `[a_0] > [c_0]`, `[a_1] < [c_1]` at P4 (deciding index 1 claimed by the
//!   one-hot selector) and at P5 (the comparison bit claimed 1).
//! - N3a: a note that loses honestly, with the residue `(q − 1, r + V)`.
//! - N4: one tail lane of the lottery ticket and of the entropy
//!   contribution, and one carried capacity lane of the ticket's second
//!   permutation, set with the permutation recomputed (ground until the
//!   ticket still wins, as a cheating prover would) and the digest carried
//!   into its uses: rejected by the hash part.
//! - N5a: `eligible_aged` / `eligible_latest` differing from the computed
//!   root in the last, and in the first, element. N5b: `next_nf` zero but
//!   its last element, with `nf > next_nf`.
//! - `set_selectors` is one set of bits, the bit ports of both set paths
//!   (each bit wire's two cells, a source and a use): a latest
//!   witness of another set is rejected (P3), and a trace whose latest set
//!   path uses that set's bits is rejected by the wire bus alone (its
//!   control, with matching bits, passes).
//! - N6 (release): the honest proof is rejected with any one public element
//!   changed, and with a `msg` one element short or long; malformed public inputs
//!   are an `Err` of the encoder, `prove_pol` and `verify_pol`.
//!
//! Negative tests build the adversarial witness by changing witness values
//! or public inputs, overriding hinted wires (`trace_with_overrides`) or
//! the permutation witness, as a cheating prover would, and assert the
//! exact `CheckError` (and row). Proving tests run in release builds only.

use std::cell::RefCell;
use std::ops::Range;
use std::path::PathBuf;

use num_bigint::BigUint;
use p3_air::BaseAir;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_air::{AirSuite, PermutationAir, PermutationWitness};
use pq_circuit::gadgets::{CANONICAL_LIMBS, ChainWires, mul_limb_bits};
use pq_circuit::statements::encoding::{
    PublicEncodingError, pol_public_layout, pol_public_values, pol_witness, vrf_limb_count,
};
use pq_circuit::statements::pol::{
    PolCircuit, PolProveError, PolVerifyError, assert_unspent, pol_circuit_wires, prove_pol,
    verify_pol,
};
use pq_circuit::{
    CellRole, CheckError, Circuit, CircuitBuilder, CircuitConfig, Proof, Trace, VerifyError, Wire,
    suite_config, test_config,
};
use pq_primitives::{
    Digest, GlP2, GlRpo, KbP2, KbRpo, MerklePath, imt_leaf, limb_layout, lottery_constants,
    path_root, vrf_order, wins,
};
use pq_statements::ledger::Ledger;
use pq_statements::notes::{
    eligible_leaf, entropy_contribution, lottery_ticket, note_commitment, note_nullifier,
    public_key, reward_nonce,
};
use pq_statements::pol::{
    DEPTH, PolOutputs, PolPublic, PolViolation, PolWitness, build_pol, check_pol,
};
use pq_statements::random::random_elems;
use pq_statements::vectors::read_vectors;
use rand::SeedableRng;
use rand::rngs::SmallRng;

type Instance<S> = (
    Ledger<S>,
    PolPublic<<S as pq_primitives::Suite>::F>,
    PolWitness<<S as pq_primitives::Suite>::F>,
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

/// An honest instance of `build_pol`, with its latest ledger.
fn instance<S: AirSuite>(seed: u64) -> Instance<S> {
    build_pol::<S>(&mut SmallRng::seed_from_u64(seed))
}

/// The note set of the witness: the integer of `set_selectors`.
fn set_index<F>(w: &PolWitness<F>) -> usize {
    w.set_selectors
        .iter()
        .enumerate()
        .map(|(i, &b)| usize::from(b) << i)
        .sum()
}

/// The note commitment of the witness (spec §7.4).
fn note_cm<S: AirSuite>(w: &PolWitness<S::F>) -> Digest<S::F> {
    let pk = public_key::<S>(&w.nf_key);
    let stake_pk = public_key::<S>(&w.staking_sk);
    note_commitment::<S>(w.value, &w.nonce, &pk, &stake_pk)
}

/// The note nullifier of the witness.
fn note_nf<S: AirSuite>(w: &PolWitness<S::F>) -> Digest<S::F> {
    note_nullifier::<S>(&note_cm::<S>(w), &w.nf_key)
}

/// The lottery ticket of the instance.
fn ticket<S: AirSuite>(p: &PolPublic<S::F>, w: &PolWitness<S::F>) -> Digest<S::F> {
    lottery_ticket::<S>(&p.epoch_nonce, p.slot, &note_cm::<S>(w), &w.staking_sk)
}

/// The outputs the statement derives from `p`, `w` (spec §7.4), with no
/// constraint checked: what a cheating prover publishes with its witness.
fn outputs_unchecked<S: AirSuite>(p: &PolPublic<S::F>, w: &PolWitness<S::F>) -> PolOutputs<S::F> {
    let cm = note_cm::<S>(w);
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

/// The latest eligible root the witness proves (spec §7.4 "latest root"):
/// the public `eligible_latest` that makes P3 hold for it.
fn latest_root<S: AirSuite>(w: &PolWitness<S::F>) -> Digest<S::F> {
    let leaf = imt_leaf::<S>(&w.low_leaf_nf, &w.low_leaf_next_nf);
    let nf_root = path_root::<S>(&leaf, &w.low_leaf_path);
    let set_leaf = eligible_leaf::<S>(&w.cm_root_latest, &nf_root);
    let path = MerklePath {
        nodes: w.set_latest_path.clone(),
        selectors: w.set_selectors.clone(),
    };
    path_root::<S>(&set_leaf, &path)
}

/// The public values (with the unchecked outputs) and witness of `p`, `w`.
fn io<S: AirSuite>(p: &PolPublic<S::F>, w: &PolWitness<S::F>) -> [Vec<S::F>; 2] {
    let outputs = outputs_unchecked::<S>(p, w);
    [
        pol_public_values::<S>(p, &outputs).expect("encodable"),
        pol_witness::<S>(w),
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

/// The least element `x` such that the alias `[x] + p` of an element below
/// it passes every range check of the canonical decomposition, the
/// canonical gate then rejecting it: `2^32 − 1` on Goldilocks (4 limbs of
/// 16 bits), `2^24 − 1` on KoalaBear (the top byte below `2^7`).
fn alias_bound<S: AirSuite>() -> u64 {
    if is_goldilocks::<S>() {
        (1 << 32) - 1
    } else {
        (1 << 24) - 1
    }
}

/// The expected rejection of an element `x` decomposed as `[x] + p` (limbs
/// in their container): a canonical-gate failure on `rows` below
/// [`alias_bound`], else the top-byte range check (KoalaBear).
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

/// The sponge digest after permuting `input`: `state[D..2D]`.
fn sponge_out<S: AirSuite>(input: &[S::F]) -> Vec<S::F> {
    let mut state = input.to_vec();
    S::permute(&mut state);
    state[S::DIGEST_LEN..2 * S::DIGEST_LEN].to_vec()
}

// ---------------------------------------------------------------------------
// Completeness

fn vectors_check<S: AirSuite>() {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.pol;
    let outputs = check_pol::<S>(&case.public, &case.witness).expect("honest vector");
    assert_eq!(
        outputs, case.outputs,
        "the vector's outputs are check_pol's"
    );
    let t = pol_circuit_wires::<S>();
    let publics = pol_public_values::<S>(&case.public, &outputs).expect("encodable");
    let witness = pol_witness::<S>(&case.witness);
    let trace = t.circuit.trace(&publics, &witness).expect("trace");
    assert_eq!(t.circuit.check(&trace, &publics), Ok(()));
    // The circuit computes the outputs.
    let digest =
        |ws: &[Wire]| -> Vec<S::F> { ws.iter().map(|&w| value(&t.circuit, &trace, w)).collect() };
    assert_eq!(
        digest(&t.wires.entropy.digest),
        outputs.entropy_contribution.0
    );
    assert_eq!(
        digest(&t.wires.reward_commitment_out.digest),
        outputs.reward_commitment.0
    );
}

fn random_instances_check<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    for seed in [1, 2, 3] {
        let (_, p, w) = instance::<S>(seed);
        check_pol::<S>(&p, &w).expect("honest");
        let [publics, witness] = io::<S>(&p, &w);
        assert_eq!(
            check_with(&t.circuit, &publics, &witness, &[]),
            Ok(()),
            "seed {seed}"
        );
    }
}

// ---------------------------------------------------------------------------
// O1: N1a, N1b, N1c, N1d

/// A full witness of a spent note: `nf` inserted into the latest IMT of its
/// set, the low leaf `(low_nf, nf)` that now precedes it (P3, P4 hold;
/// `next_nf = nf`).
fn spent<S: AirSuite>(seed: u64) -> (PolPublic<S::F>, PolWitness<S::F>) {
    let (mut ledger, mut p, mut w) = instance::<S>(seed);
    let set = set_index(&w);
    let nf = note_nf::<S>(&w);
    let low = ledger.low_leaf(set, &nf).expect("unspent");
    ledger.spend(set, nf.clone()).expect("fresh");
    w.low_leaf_nf = low.low_nf;
    w.low_leaf_next_nf = nf;
    w.low_leaf_path = ledger.set(set).nfs().path(low.index);
    w.cm_root_latest = ledger.set(set).cm_root();
    w.set_latest_path = ledger.set_path(set).nodes;
    p.eligible_latest = ledger.eligible_root();
    assert_eq!(p.eligible_latest, latest_root::<S>(&w));
    assert_eq!(check_pol::<S>(&p, &w), Err(PolViolation::NextLeafNotAbove));
    (p, w)
}

/// N1a. Full witness (KoalaBear): every element `e` of `next_nf = nf` in
/// turn decomposed as `[nf_e] + p` (P5's canonical limbs overridden): the
/// per-element bit is then 1 and P5 holds, so only the canonical
/// decomposition of `next_nf_e` rejects it — its gate below `2^24 − 1`
/// (the instance has such an element), the top-byte check above. On
/// Goldilocks the alias of a hash-output element fits 64 bits only below
/// `2^32 − 1` (probability `2^-32`): the full witness is checked honest
/// (P5 rejects it) and the alias runs on [`assert_unspent`], the function
/// the circuit uses, with chosen digests, in every suite.
fn spent_note_aliased_next_rejected<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    let u = &t.wires.unspent;
    let p_ord = u128::from(order::<S>());
    // A seed whose nullifier has an element below the alias bound (KB).
    let (p, w) = (200..)
        .map(spent::<S>)
        .find(|(_, w)| {
            is_goldilocks::<S>()
                || w.low_leaf_next_nf
                    .0
                    .iter()
                    .any(|x| x.as_canonical_u64() < alias_bound::<S>())
        })
        .expect("a seed");
    let [publics, witness] = io::<S>(&p, &w);
    assert_eq!(
        check_with(&t.circuit, &publics, &witness, &[]),
        Err(CheckError::Constraint { row: u.row }),
        "the spent note, honest hints: P5"
    );
    for (e, x) in w.low_leaf_next_nf.0.iter().enumerate() {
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
    aliased_next_on_builder::<S>();
}

/// N1a on [`assert_unspent`] alone (the circuit's P4–P5): `low_nf = 0^D`,
/// `next_nf = nf` with `nf_e < 2^32 − 1` (and `< 2^24 − 1` on KoalaBear),
/// `next_nf_e` decomposed as `[nf_e] + p`: rejected by the canonical gate.
fn aliased_next_on_builder<S: AirSuite>() {
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let low: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let nf: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let next: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let u = assert_unspent(&mut b, &low, &nf, &next);
    let circuit = b.build();
    let mut rng = SmallRng::seed_from_u64(210);
    let p_ord = u128::from(order::<S>());
    for e in 0..d {
        let mut nf_v = random_elems::<S>(&mut rng, d);
        nf_v[0] = S::F::from_u64(1 + nf_v[0].as_canonical_u64() % (order::<S>() - 1));
        let x = alias_bound::<S>() - 1 - e as u64;
        nf_v[e] = S::F::from_u64(x);
        let witness: Vec<S::F> = [vec![S::F::ZERO; d], nf_v.clone(), nf_v].concat();
        assert_eq!(
            check_with(&circuit, &[], &witness, &[]),
            Err(CheckError::Constraint { row: u.row }),
            "e = {e}: next_nf = nf"
        );
        let alias = container_limbs::<S>(u128::from(x) + p_ord).expect("fits");
        let overrides: Vec<(Wire, S::F)> = u.next_limbs[e].iter().copied().zip(alias).collect();
        let r = check_with(&circuit, &[], &witness, &overrides);
        assert_constraint_in(r, &u.next_canonical_rows[e], &format!("e = {e}"));
    }
}

/// N1b: an element `d_i` (`i < k`) of the lottery ticket decomposed as
/// `[d_i] + p` (the digit's canonical limbs overridden): rejected within
/// its decomposition below `2^24 − 1` (the KoalaBear instance has such a
/// digit), by the top-byte check above. On Goldilocks a hash-output digit
/// has no alias in 64 bits but below `2^32 − 1` (probability `2^-32`); the
/// chosen-digit case is `tests/lottery.rs` (`ticket_alias_rejected`), on
/// the same `ticket_int` gadget.
fn ticket_element_plus_p_rejected<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    let digits = &t.wires.lottery.ticket.digits;
    let k = S::TICKET_LIMBS;
    let p_ord = u128::from(order::<S>());
    let (p, w) = (300..)
        .map(|seed| {
            let (_, p, w) = instance::<S>(seed);
            (p, w)
        })
        .find(|(p, w)| {
            is_goldilocks::<S>()
                || ticket::<S>(p, w).0[..k]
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
    let d = ticket::<S>(&p, &w);
    for i in 0..k {
        let x = d.0[i].as_canonical_u64();
        let Some(alias) = container_limbs::<S>(u128::from(x) + p_ord) else {
            assert!(is_goldilocks::<S>() && x >= alias_bound::<S>(), "d_{i}");
            continue;
        };
        let overrides: Vec<(Wire, S::F)> = digits[i].iter().copied().zip(alias).collect();
        let r = check_with(&t.circuit, &publics, &witness, &overrides);
        let end = digits.get(i + 1).map_or_else(
            || first_row(t.wires.lottery.ticket.ticket.limbs()),
            |l| first_row(l),
        );
        let rows = first_row(&digits[i])..end;
        assert_alias_rejected::<S>(r, x, &rows, &format!("d_{i}"));
    }
}

/// N1c (P0): `t0` or `t1` equal to `VRF_order`, its limbs in range:
/// rejected by the borrow chain `t < VRF_order` (its last column).
fn public_at_vrf_order_rejected<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    let (_, p, w) = instance::<S>(400);
    for (which, chain) in [
        (0, &t.wires.lottery.below_t0),
        (1, &t.wires.lottery.below_t1),
    ] {
        let mut q = p.clone();
        if which == 0 {
            q.t0 = vrf_order::<S>();
        } else {
            q.t1 = vrf_order::<S>();
        }
        assert_eq!(check_pol::<S>(&q, &w), Err(PolViolation::PublicOutOfRange));
        let [publics, witness] = io::<S>(&q, &w);
        assert_eq!(
            check_with(&t.circuit, &publics, &witness, &[]),
            Err(CheckError::Constraint {
                row: last_chain_row(&t.circuit, chain)
            }),
            "t{which} = VRF_order"
        );
    }
}

/// `w` with the low leaf `(low_nf, next_nf)` and `eligible_latest` the root
/// it proves (P3 holds; a ledger whose IMT does not keep the invariants of
/// §5.3, which the circuit does not check).
fn with_low_leaf<S: AirSuite>(
    p: &PolPublic<S::F>,
    w: &PolWitness<S::F>,
    low_nf: Digest<S::F>,
    next_nf: Digest<S::F>,
) -> (PolPublic<S::F>, PolWitness<S::F>) {
    let mut w = w.clone();
    w.low_leaf_nf = low_nf;
    w.low_leaf_next_nf = next_nf;
    let mut p = p.clone();
    p.eligible_latest = latest_root::<S>(&w);
    (p, w)
}

/// `x + k` in `F_p`, checked not to wrap (`[x] + k < p`).
fn up<S: AirSuite>(x: S::F, k: u64) -> S::F {
    assert!(x.as_canonical_u64() + k < order::<S>());
    x + S::F::from_u64(k)
}

/// `x − k` in `F_p`, checked not to wrap (`[x] ≥ k`).
fn down<S: AirSuite>(x: S::F, k: u64) -> S::F {
    assert!(x.as_canonical_u64() >= k);
    x - S::F::from_u64(k)
}

/// A seed whose nullifier has `nf_0 ∉ {0, p − 1}` and `nf_1 ≠ 0, p − 1`.
fn interior_nf<S: AirSuite>(from: u64) -> Instance<S> {
    (from..)
        .map(instance::<S>)
        .find(|(_, _, w)| {
            let nf = note_nf::<S>(w);
            nf.0[..2]
                .iter()
                .all(|x| (1..order::<S>() - 1).contains(&x.as_canonical_u64()))
        })
        .expect("a seed")
}

/// N1d at P4: `low_nf` with `[low_0] > [nf_0]` and `[low_1] < [nf_1]`, so
/// `low_nf > nf`; rejected with the honest one-hot selector (index 0) and
/// with the deciding index claimed to be 1.
fn low_leaf_later_index_rejected<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    let u = &t.wires.unspent;
    let (_, p, w) = interior_nf::<S>(500);
    let nf = note_nf::<S>(&w);
    let mut low = nf.clone();
    low.0[0] = up::<S>(nf.0[0], 1);
    low.0[1] = down::<S>(nf.0[1], 1);
    let (p, w) = with_low_leaf::<S>(&p, &w, low, w.low_leaf_next_nf.clone());
    assert_eq!(check_pol::<S>(&p, &w), Err(PolViolation::LowLeafNotBelow));
    let [publics, witness] = io::<S>(&p, &w);
    let r = check_with(&t.circuit, &publics, &witness, &[]);
    assert_constraint_in(r, &u.p4_rows, "P4, honest selector");
    let one_hot: Vec<(Wire, S::F)> =
        u.p4.selector
            .iter()
            .enumerate()
            .map(|(i, &s)| (s, S::F::from_bool(i == 1)))
            .collect();
    let r = check_with(&t.circuit, &publics, &witness, &one_hot);
    assert_constraint_in(r, &u.p4_rows, "P4, index 1 claimed");
}

/// N1d at P5: `next_nf` with `[nf_0] > [next_0]` and `[nf_1] < [next_1]`,
/// so `nf > next_nf ≠ 0^D`; rejected by P5's gate, and with the comparison
/// bit claimed 1 by the accumulation of the per-element form.
fn next_leaf_later_index_rejected<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    let u = &t.wires.unspent;
    let (_, p, w) = interior_nf::<S>(510);
    let nf = note_nf::<S>(&w);
    let mut next = nf.clone();
    next.0[0] = down::<S>(nf.0[0], 1);
    next.0[1] = up::<S>(nf.0[1], 1);
    let (p, w) = with_low_leaf::<S>(&p, &w, w.low_leaf_nf.clone(), next);
    assert_eq!(check_pol::<S>(&p, &w), Err(PolViolation::NextLeafNotAbove));
    let [publics, witness] = io::<S>(&p, &w);
    assert_eq!(
        check_with(&t.circuit, &publics, &witness, &[]),
        Err(CheckError::Constraint { row: u.row })
    );
    let r = check_with(&t.circuit, &publics, &witness, &[(u.lt, S::F::ONE)]);
    assert_constraint_in(r, &u.p5_rows, "P5, the bit claimed 1");
}

// ---------------------------------------------------------------------------
// O3: N3a

/// N3a: the note loses honestly against `lottery_constants(2^64 − 1)`; the
/// residue `(q − 1, r + V)`, every limb in range, satisfies the identity and
/// `ticket < r + V`; only `r < V` rejects it. On Goldilocks `r + V` must fit
/// 192 bits (`r < 2^192 − p^3`): a seed whose note value is small enough.
fn forged_residue_rejected<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    let thr = &t.wires.lottery.threshold;
    let m = mul_limb_bits::<S::F>();
    let order = vrf_order::<S>();
    let (t0, t1) = lottery_constants::<S>(u64::MAX);
    let n_r = thr.r.limbs().len();
    let (p, w, q, r) = (600..)
        .find_map(|seed| {
            let (_, mut p, w) = instance::<S>(seed);
            p.t0 = t0.clone();
            p.t1 = t1.clone();
            let v = BigUint::from(w.value);
            let prod = &v * (&p.t0 + &p.t1 * &v);
            let (q, r) = (&prod / &order, &prod % &order);
            let fits = ((&r + &order).bits() as usize) <= m * n_r;
            let loses = !wins::<S>(&ticket::<S>(&p, &w), w.value, &p.t0, &p.t1);
            (fits && loses && q >= BigUint::from(1u8)).then_some((p, w, q, r))
        })
        .expect("a seed");
    assert_eq!(check_pol::<S>(&p, &w), Err(PolViolation::LosesLottery));
    let [publics, witness] = io::<S>(&p, &w);
    assert_eq!(
        check_with(&t.circuit, &publics, &witness, &[]),
        Err(CheckError::Constraint {
            row: last_chain_row(&t.circuit, &t.wires.wins)
        }),
        "honest hints: P2"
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
    assert_eq!(
        check_with(&t.circuit, &publics, &witness, &overrides),
        Err(CheckError::Constraint {
            row: last_chain_row(&t.circuit, &thr.below)
        })
    );
}

// ---------------------------------------------------------------------------
// O4: N4

/// A trace whose permutation `k` (of call `call`, a sponge) is changed by
/// `tamper(δ)` for the least `δ ≥ 1` such that `accept(digest)` holds (a
/// prover grinding the free lane), the call's new digest carried into its
/// digest wires `digest` (overrides) and into the public range `public`, if
/// any. `k` must be the call's last permutation.
#[allow(clippy::too_many_arguments)]
fn lane_tampered<S: AirSuite>(
    t: &PolCircuit<S>,
    p: &PolPublic<S::F>,
    w: &PolWitness<S::F>,
    k: usize,
    digest: &[Wire],
    public: Option<Range<usize>>,
    tamper: impl Fn(&mut PermutationWitness<S::F>, u64),
    accept: impl Fn(&[S::F]) -> bool,
) -> (Trace<S::F>, Vec<S::F>) {
    let [mut publics, witness] = io::<S>(p, w);
    let honest = perm_witness(&t.circuit, &publics, &witness);
    let (delta, out) = (1u64..)
        .find_map(|delta| {
            let mut perm = honest[k].clone();
            tamper(&mut perm, delta);
            let out = sponge_out::<S>(&perm.input);
            accept(&out).then_some((delta, out))
        })
        .expect("a δ");
    if let Some(range) = public {
        publics[range].copy_from_slice(&out);
    }
    let overrides: Vec<(Wire, S::F)> = digest.iter().copied().zip(out).collect();
    let trace = t
        .circuit
        .trace_with_overrides_and_hash_witness(&publics, &witness, &overrides, |perms| {
            tamper(&mut perms[k], delta)
        })
        .expect("trace");
    (trace, publics)
}

/// N4: lane `W − 1` (a tail lane in every suite) of the lottery ticket's
/// last block, in the input and the absorbed cells, ground until the ticket
/// still wins: rejected by the mask on the permutation's first row.
fn lottery_ticket_tail_lane_rejected<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    let (_, p, w) = instance::<S>(700);
    let call = t.wires.ticket.call();
    let k = first_perm(&t.circuit, call) + 1;
    assert_eq!(t.circuit.hash_schedule()[call].permutations::<S>(), 2);
    let lane = S::WIDTH - 1;
    let (trace, publics) = lane_tampered(
        &t,
        &p,
        &w,
        k,
        &t.wires.ticket.digest,
        None,
        |perm, delta| {
            perm.input[lane] += S::F::from_u64(delta);
            perm.absorbed[lane] += S::F::from_u64(delta);
        },
        |d| wins::<S>(&Digest(d.to_vec()), w.value, &p.t0, &p.t1),
    );
    let rpp = PermutationAir::<S>::rows_per_permutation();
    assert_eq!(
        t.circuit.check(&trace, &publics),
        Err(CheckError::Constraint { row: k * rpp })
    );
}

/// N4: lane `W − 1` (a tail lane) of the entropy contribution's last block,
/// the new digest published: rejected by the mask.
fn entropy_tail_lane_rejected<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    let (_, p, w) = instance::<S>(710);
    let call = t.wires.entropy.call();
    assert_eq!(t.circuit.hash_schedule()[call].permutations::<S>(), 2);
    let k = first_perm(&t.circuit, call) + 1;
    let lane = S::WIDTH - 1;
    let (trace, publics) = lane_tampered(
        &t,
        &p,
        &w,
        k,
        &t.wires.entropy.digest,
        Some(pol_public_layout::<S>().entropy_contribution),
        |perm, delta| {
            perm.input[lane] += S::F::from_u64(delta);
            perm.absorbed[lane] += S::F::from_u64(delta);
        },
        |_| true,
    );
    let rpp = PermutationAir::<S>::rows_per_permutation();
    assert_eq!(
        t.circuit.check(&trace, &publics),
        Err(CheckError::Constraint { row: k * rpp })
    );
}

/// N4 (h): capacity lane 1 of the lottery ticket's second permutation input
/// not carried from the first permutation's output (ground until the
/// ticket still wins): rejected on the first permutation's output row.
fn lottery_ticket_capacity_not_carried_rejected<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    let (_, p, w) = instance::<S>(720);
    let k = first_perm(&t.circuit, t.wires.ticket.call()) + 1;
    let (trace, publics) = lane_tampered(
        &t,
        &p,
        &w,
        k,
        &t.wires.ticket.digest,
        None,
        |perm, delta| perm.input[1] += S::F::from_u64(delta),
        |d| wins::<S>(&Digest(d.to_vec()), w.value, &p.t0, &p.t1),
    );
    let rpp = PermutationAir::<S>::rows_per_permutation();
    assert_eq!(
        t.circuit.check(&trace, &publics),
        Err(CheckError::Constraint { row: k * rpp - 1 })
    );
}

// ---------------------------------------------------------------------------
// O5: N5a, N5b

/// N5a: `eligible_aged` (P1) or `eligible_latest` (P3) increased by one in
/// its last, then its first, element: rejected by that element's equality.
fn root_element_case<S: AirSuite>(latest: bool) {
    let t = pol_circuit_wires::<S>();
    let (_, p, w) = instance::<S>(800);
    let layout = pol_public_layout::<S>();
    let (range, rows) = if latest {
        (layout.eligible_latest, &t.wires.p3_rows)
    } else {
        (layout.eligible_aged, &t.wires.p1_rows)
    };
    for e in [S::DIGEST_LEN - 1, 0] {
        let [mut publics, witness] = io::<S>(&p, &w);
        publics[range.start + e] += S::F::ONE;
        assert_eq!(
            check_with(&t.circuit, &publics, &witness, &[]),
            Err(CheckError::Constraint { row: rows[e] }),
            "element {e}"
        );
    }
}

fn aged_root_element_rejected<S: AirSuite>() {
    root_element_case::<S>(false);
}

fn latest_root_element_rejected<S: AirSuite>() {
    root_element_case::<S>(true);
}

/// N5b: `next_nf = (0, …, 0, x)`, `x ≠ 0`, with `nf > next_nf` (`nf_0 ≠ 0`):
/// a zero test on a prefix would take it for `0^D`; P5 rejects it.
fn next_nf_zero_but_last_element_rejected<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    let (_, p, w) = interior_nf::<S>(810);
    let d = S::DIGEST_LEN;
    let mut next = Digest(vec![S::F::ZERO; d]);
    next.0[d - 1] = S::F::from_u64(12_345);
    let (p, w) = with_low_leaf::<S>(&p, &w, w.low_leaf_nf.clone(), next);
    assert_eq!(check_pol::<S>(&p, &w), Err(PolViolation::NextLeafNotAbove));
    let [publics, witness] = io::<S>(&p, &w);
    assert_eq!(
        check_with(&t.circuit, &publics, &witness, &[]),
        Err(CheckError::Constraint {
            row: t.wires.unspent.row
        })
    );
}

// ---------------------------------------------------------------------------
// set_selectors

/// The calls of the 40-level path ending at `root_call`.
fn path_calls(root_call: usize) -> Range<usize> {
    root_call + 1 - DEPTH..root_call + 1
}

/// The trace of `publics`, `witness` whose latest set path is `path` (each
/// level's Jive input ordered by `path`'s bit and its bit cells set to it),
/// with the path's root carried into `latest`'s digest wires, as a cheating
/// prover would lay it out. With `w`'s own latest path and selectors it is
/// the honest trace. Returns the trace and the path's root.
fn latest_path_trace<S: AirSuite>(
    t: &PolCircuit<S>,
    w: &PolWitness<S::F>,
    publics: &[S::F],
    witness: &[S::F],
    path: &MerklePath<S::F>,
) -> (Trace<S::F>, Digest<S::F>) {
    let d = S::DIGEST_LEN;
    let latest_calls = path_calls(t.wires.latest_root.call());
    let bit_col = t.circuit.hash_columns().expect("hash part").bit;
    let leaf = imt_leaf::<S>(&w.low_leaf_nf, &w.low_leaf_next_nf);
    let nf_root = path_root::<S>(&leaf, &w.low_leaf_path);
    let mut acc = eligible_leaf::<S>(&w.cm_root_latest, &nf_root);
    let mut inputs = Vec::with_capacity(DEPTH);
    for (sibling, &bit) in path.nodes.iter().zip(&path.selectors) {
        let (l, r) = if bit {
            (sibling.clone(), acc.clone())
        } else {
            (acc.clone(), sibling.clone())
        };
        let mut x = vec![S::F::ZERO; S::WIDTH];
        x[..d].copy_from_slice(&l.0);
        x[d..2 * d].copy_from_slice(&r.0);
        inputs.push(x);
        acc = S::compress(&l, &r);
    }
    let perms: Vec<usize> = latest_calls
        .clone()
        .map(|c| first_perm(&t.circuit, c))
        .collect();
    let overrides: Vec<(Wire, S::F)> = t
        .wires
        .latest_root
        .digest
        .iter()
        .copied()
        .zip(acc.0.clone())
        .collect();
    let mut trace = t
        .circuit
        .trace_with_overrides_and_hash_witness(publics, witness, &overrides, |ps| {
            for (&k, x) in perms.iter().zip(&inputs) {
                ps[k].input = x.clone();
                ps[k].absorbed = x.clone();
            }
        })
        .expect("trace");
    for (c, &bit) in latest_calls.zip(&path.selectors) {
        for row in t.circuit.hash_call_rows(c) {
            trace.set(row, bit_col, S::F::from_bool(bit));
        }
    }
    // The ports' value columns (kb-rpo) read the new bits.
    t.circuit.recompute_port_values(&mut trace);
    (trace, acc)
}

/// `set_selectors` is one set of 40 bits, a port of both set paths. A
/// latest witness of another set `s'` (the note's nullifier is unspent
/// there too) with the aged set's selectors is rejected by P3; a trace
/// whose latest set path takes the bits of `s'` (its Jive inputs ordered by
/// them, its root the honest `eligible_latest`) is rejected by the wire
/// bus, and by nothing else: the same construction with the aged set's own
/// latest path and bits passes, and the cheating trace satisfies every
/// constraint and the byte bus, its only unbalanced wires being the
/// `set_selectors` bits where the two sets' positions differ.
fn set_selectors_must_match<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    let aged_calls = path_calls(t.wires.aged.root.call());
    let latest_calls = path_calls(t.wires.latest_root.call());
    // Each bit wire has two cells, the bit ports of level i of both paths:
    // a source and a use on the wire bus.
    let bit_col = t.circuit.hash_columns().expect("hash part").bit;
    for (i, &bit) in t.wires.witness.set_selectors.iter().enumerate() {
        let cells = t.circuit.wire_cells(bit);
        assert_eq!(cells.len(), 2, "set_selectors[{i}]");
        let (aged_call, latest_call) = (aged_calls.start + i, latest_calls.start + i);
        assert!(cells.iter().all(|c| c.column == bit_col));
        assert!(t.circuit.hash_call_rows(aged_call).contains(&cells[0].row));
        assert!(
            t.circuit
                .hash_call_rows(latest_call)
                .contains(&cells[1].row)
        );
        assert_eq!(
            [cells[0].role, cells[1].role],
            [CellRole::Source, CellRole::Use]
        );
    }
    let (ledger, p, honest) = instance::<S>(900);

    // Control: the construction with the note's own set (matching bits).
    let [publics, witness] = io::<S>(&p, &honest);
    let own = MerklePath {
        nodes: honest.set_latest_path.clone(),
        selectors: honest.set_selectors.clone(),
    };
    let (trace, root) = latest_path_trace(&t, &honest, &publics, &witness, &own);
    assert_eq!(root, p.eligible_latest);
    assert_eq!(
        t.circuit.check(&trace, &publics),
        Ok(()),
        "the control trace"
    );

    let mut w = honest.clone();
    let s = set_index(&w);
    let other = (s + 1) % ledger.num_sets();
    let nf = note_nf::<S>(&w);
    let low = ledger
        .low_leaf(other, &nf)
        .expect("unspent in the other set");
    w.low_leaf_nf = low.low_nf;
    w.low_leaf_next_nf = low.next_nf;
    w.low_leaf_path = low.path;
    w.cm_root_latest = ledger.set(other).cm_root();
    let other_path = ledger.set_path(other);
    w.set_latest_path = other_path.nodes.clone();
    assert_ne!(other_path.selectors, w.set_selectors);
    assert_eq!(check_pol::<S>(&p, &w), Err(PolViolation::NotLatest));
    let [publics, witness] = io::<S>(&p, &w);
    let computed = latest_root::<S>(&w);
    assert_ne!(computed.0[0], p.eligible_latest.0[0]);
    assert_eq!(
        check_with(&t.circuit, &publics, &witness, &[]),
        Err(CheckError::Constraint {
            row: t.wires.p3_rows[0]
        }),
        "the aged set's selectors on the other set's path"
    );

    // The cheating trace: the latest set path under the other set's bits.
    let (trace, root) = latest_path_trace(&t, &w, &publics, &witness, &other_path);
    assert_eq!(root, p.eligible_latest, "the other set's honest path");
    assert_eq!(t.circuit.check(&trace, &publics), Err(CheckError::Bus));
    assert_eq!(
        t.circuit.constraints_hold(&trace, &publics),
        Ok(()),
        "no constraint fails: only the bus rejects"
    );
    let differing: Vec<Wire> = t
        .wires
        .witness
        .set_selectors
        .iter()
        .zip(other_path.selectors.iter().zip(&w.set_selectors))
        .filter(|(_, (a, b))| a != b)
        .map(|(&bit, _)| bit)
        .collect();
    assert!(!differing.is_empty());
    assert_eq!(
        t.circuit.bus_report(&trace, &publics),
        (differing, true),
        "only the differing set_selectors bits are unbalanced"
    );
}

// ---------------------------------------------------------------------------
// Malformed public values (Review Focus 5)

/// A malformed `(public, outputs)` pair and its encoding error.
type Malformed<F> = (PolPublic<F>, PolOutputs<F>, PublicEncodingError);

/// Malformed variants of `(p, o)`, each with its encoding error: an
/// `epoch_nonce` one element short, an `eligible_aged` one element long, an
/// `eligible_latest` empty, an `entropy_contribution` short, a
/// `reward_commitment` long, `t0 = 2^{bK}` (the least with no encoding),
/// `t1 = 2^300`.
fn malformed<S: AirSuite>(p: &PolPublic<S::F>, o: &PolOutputs<S::F>) -> Vec<Malformed<S::F>> {
    let d = S::DIGEST_LEN;
    let (_, bits) = limb_layout::<S::F>();
    let cap = bits as usize * vrf_limb_count::<S>();
    let length = |field, got| PublicEncodingError::DigestLength {
        field,
        index: 0,
        expected: d,
        got,
    };
    let mut cases = Vec::new();
    let mut q = p.clone();
    q.epoch_nonce.0.pop();
    cases.push((q, o.clone(), length("epoch_nonce", d - 1)));
    let mut q = p.clone();
    q.eligible_aged.0.push(S::F::ZERO);
    cases.push((q, o.clone(), length("eligible_aged", d + 1)));
    let mut q = p.clone();
    q.eligible_latest.0.clear();
    cases.push((q, o.clone(), length("eligible_latest", 0)));
    let mut q = o.clone();
    q.entropy_contribution.0.pop();
    cases.push((p.clone(), q, length("entropy_contribution", d - 1)));
    let mut q = o.clone();
    q.reward_commitment.0.push(S::F::ONE);
    cases.push((p.clone(), q, length("reward_commitment", d + 1)));
    let mut q = p.clone();
    q.t0 = BigUint::from(1u8) << cap;
    let out = |field| PublicEncodingError::ConstantOutOfRange { field, bits: cap };
    cases.push((q, o.clone(), out("t0")));
    let mut q = p.clone();
    q.t1 = BigUint::from(1u8) << 300;
    cases.push((q, o.clone(), out("t1")));
    cases
}

/// Review Focus 5: public values with no encoding are an `Err` of the
/// encoder and of `prove_pol`, never a panic (`verify_pol`:
/// `public_values_bound`, release). A constant in `[VRF_order, 2^{bK})` is
/// encodable; `prove_pol` refuses it as a statement violation (P0).
fn malformed_public_values_rejected<S: AirSuite, SC: CircuitConfig<S>>(config: &SC) {
    let d = S::DIGEST_LEN;
    let (_, p, w) = instance::<S>(1000);
    let outputs = check_pol::<S>(&p, &w).expect("honest");
    for (p, o, expected) in malformed::<S>(&p, &outputs) {
        assert_eq!(pol_public_values::<S>(&p, &o), Err(expected));
    }
    let mut short = p.clone();
    short.eligible_aged.0.pop();
    assert!(matches!(
        prove_pol::<S, SC>(config, &short, &w),
        Err(PolProveError::Malformed(PublicEncodingError::DigestLength {
            field: "eligible_aged",
            expected,
            got,
            ..
        })) if expected == d && got == d - 1
    ));
    let mut big = p.clone();
    big.t0 = vrf_order::<S>();
    assert!(matches!(
        prove_pol::<S, SC>(config, &big, &w),
        Err(PolProveError::Statement(PolViolation::PublicOutOfRange))
    ));
    big.t0 = BigUint::from(1u8) << 300;
    assert!(matches!(
        prove_pol::<S, SC>(config, &big, &w),
        Err(PolProveError::Statement(PolViolation::PublicOutOfRange))
    ));
}

// ---------------------------------------------------------------------------
// Shape, degree

/// The circuit's hash calls and permutations (spec §5.2 counts): the two
/// public keys, the commitment, its aged path, the aged set leaf and path,
/// the ticket, the nullifier, the IMT leaf and its path, the latest set
/// leaf and path, the entropy contribution, the reward nonce and the
/// reward commitment.
fn shape<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
    let c = &t.circuit;
    let schedule = c.hash_schedule();
    let perms: usize = schedule.iter().map(|s| s.permutations::<S>()).sum();
    let (l, _) = limb_layout::<S::F>();
    let (d, se) = (S::DIGEST_LEN, S::SECRET_LEN);
    let r = S::WIDTH - d;
    let p = |n: usize| n.div_ceil(r).max(1);
    assert_eq!(schedule.len(), 11 + 4 * DEPTH);
    assert_eq!(
        perms,
        2 * p(se)
            + 2 * p(l + 3 * d)
            + 4 * DEPTH
            + 2 * p(2 * d)
            + p(2 * d + l + se)
            + p(d + se)
            + p(2 * d)
            + p(l + d + se)
            + p(l + se)
    );
    assert_eq!(c.num_public(), pol_public_layout::<S>().len);
    let shape = c.shape();
    let rpp = PermutationAir::<S>::rows_per_permutation();
    assert_eq!(shape.used_hash_rows, perms * rpp);
    println!(
        "{}: calls {}, permutations {}, rows/perm {}, hash rows {}, gate rows {} (lottery {}), \
         height {}, main {}, prep {}, periodic {}, aux (ext) {}, publics {}, witness {}, degree {}",
        S::NAME,
        schedule.len(),
        perms,
        rpp,
        shape.used_hash_rows,
        shape.used_gate_rows,
        t.wires.lottery_rows.len(),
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

fn pol_degree<S: AirSuite>() {
    let t = pol_circuit_wires::<S>();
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
    let case = &v.pol;
    let (proof, outputs) = prove_pol::<S, SC>(config, &case.public, &case.witness).expect("prover");
    assert_eq!(outputs, case.outputs);
    verify_pol::<S, SC>(config, &case.public, &outputs, &proof).expect("verifier");
    let bytes = postcard::to_allocvec(&proof).expect("serialize").len();
    println!("{}: PoL proof {bytes} bytes (suite configuration)", S::NAME);
}

/// N6, public part: the honest proof fails `verify` with any one public
/// element changed, or with a `msg` one element short or long; malformed
/// inputs are an `Err` of `verify_pol`.
fn public_values_bound<S: AirSuite, SC: CircuitConfig<S>>(config: &SC) {
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.pol;
    let t = pol_circuit_wires::<S>();
    let publics = pol_public_values::<S>(&case.public, &case.outputs).expect("encodable");
    let witness = pol_witness::<S>(&case.witness);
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
    let layout = pol_public_layout::<S>();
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
    for (p, o, expected) in malformed::<S>(&case.public, &case.outputs) {
        assert_eq!(
            verify_pol::<S, SC>(config, &p, &o, &proof),
            Err(PolVerifyError::Malformed(expected))
        );
    }
    assert_eq!(
        verify_pol::<S, SC>(config, &case.public, &case.outputs, &proof),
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
    let mut long = publics.clone();
    long.insert(layout.msg.end, S::F::ZERO);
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
            fn spent_note_aliased_next_rejected() {
                super::spent_note_aliased_next_rejected::<S>();
            }

            #[test]
            fn ticket_element_plus_p_rejected() {
                super::ticket_element_plus_p_rejected::<S>();
            }

            #[test]
            fn public_at_vrf_order_rejected() {
                super::public_at_vrf_order_rejected::<S>();
            }

            #[test]
            fn low_leaf_later_index_rejected() {
                super::low_leaf_later_index_rejected::<S>();
            }

            #[test]
            fn next_leaf_later_index_rejected() {
                super::next_leaf_later_index_rejected::<S>();
            }

            #[test]
            fn forged_residue_rejected() {
                super::forged_residue_rejected::<S>();
            }

            #[test]
            fn lottery_ticket_tail_lane_rejected() {
                super::lottery_ticket_tail_lane_rejected::<S>();
            }

            #[test]
            fn entropy_tail_lane_rejected() {
                super::entropy_tail_lane_rejected::<S>();
            }

            #[test]
            fn lottery_ticket_capacity_not_carried_rejected() {
                super::lottery_ticket_capacity_not_carried_rejected::<S>();
            }

            #[test]
            fn aged_root_element_rejected() {
                super::aged_root_element_rejected::<S>();
            }

            #[test]
            fn latest_root_element_rejected() {
                super::latest_root_element_rejected::<S>();
            }

            #[test]
            fn next_nf_zero_but_last_element_rejected() {
                super::next_nf_zero_but_last_element_rejected::<S>();
            }

            #[test]
            fn set_selectors_must_match() {
                super::set_selectors_must_match::<S>();
            }

            #[test]
            fn malformed_public_values_rejected() {
                super::malformed_public_values_rejected::<S, _>(&test_config::<S>());
            }

            #[test]
            fn shape() {
                super::shape::<S>();
            }

            #[test]
            fn pol_degree() {
                super::pol_degree::<S>();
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
