//! Tests of the hash calls of the circuit builder on the four suites: tagged
//! sponges and compressions with bus ports, and Merkle paths chained by
//! adjacency (`Link`, `bit`).
//!
//! - `hash` and `compress` give the native digest for every derivation of
//!   spec §5.2's table, and `merkle_root` the native `path_root` at depths 40
//!   and 20, with input lanes bound through ports or laid out as the lane
//!   of a wire used nowhere else.
//! - A linked accumulator lane changed (bit 0 and bit 1), a non-boolean bit
//!   with both Link constraints satisfied by construction, and a port-bound
//!   input lane changed (a witness, a public, a constant) are rejected.
//! - Review Focus 2: a kb-p2 schedule whose permutations fill the power-of-
//!   two height exactly proves, and no next-row selector is set on the last
//!   row.
//! - Every data lane of every call kind has a binding (handover 3).
//! - Release builds: the next-row openings are declared (a tamper only a
//!   next-row read sees is rejected by `verify`, not only by `check`).

use std::ops::Range;

use p3_air::BaseAir;
use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use p3_matrix::Matrix;
use pq_air::{AirSuite, HashAir, HashCallShape, ModeSelector, PermutationAir};
use pq_circuit::statements::pol::pol_circuit;
use pq_circuit::statements::poq::poq_circuit;
use pq_circuit::statements::transfer::transfer_circuit;
use pq_circuit::{
    CheckError, Circuit, CircuitBuilder, HashOut, LaneBinding, Wire, suite_config, test_config,
};
use pq_primitives::{
    Digest, Dst, GlP2, GlRpo, KbP2, KbRpo, MerklePath, Suite, limb_layout, path_root,
};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

fn random_elems<S: AirSuite>(rng: &mut SmallRng, n: usize) -> Vec<S::F> {
    (0..n)
        .map(|_| S::F::from_u64(rng.random::<u64>() % S::F::ORDER_U64))
        .collect()
}

/// Spec §5.2's derivations: the DST (`None`: the compression) and the input
/// length of each, for `S`.
fn spec_table<S: AirSuite>() -> Vec<(Option<Dst>, usize)> {
    let (se, d) = (S::SECRET_LEN, S::DIGEST_LEN);
    let l = limb_layout::<S::F>().0;
    vec![
        (Some(Dst::NfKdfV1), se),
        (Some(Dst::Kdf), se),
        (Some(Dst::NoteCmV1), l + 3 * d),
        (Some(Dst::NoteNfV1), d + se),
        (Some(Dst::EligibleSetLeafV1), 2 * d),
        (Some(Dst::NullifierImtLeafV1), 2 * d),
        (Some(Dst::NonceSeedV1), 4 * d + se),
        (Some(Dst::LeadV1), 2 * d + l + se),
        (Some(Dst::NonceContribV1), l + d + se),
        (Some(Dst::RewardNonceV1), l + se),
        (Some(Dst::Empty), se + d),
        (Some(Dst::SelectionRandomnessV1), se + 1 + d),
        (Some(Dst::KeyNullifierV1), d),
        (None, 2 * d),
    ]
}

/// `n` witness wires; every odd one also enters a gate, so that its hash
/// lane is a port use, the even ones are laid out as their lane.
fn inputs<S: AirSuite>(b: &mut CircuitBuilder<S>, n: usize) -> Vec<Wire> {
    (0..n)
        .map(|i| {
            let w = b.witness();
            if i % 2 == 1 {
                b.assert_eq(w, w);
            }
            w
        })
        .collect()
}

/// `D` public wires bound to `out`'s digest.
fn expose<S: AirSuite>(b: &mut CircuitBuilder<S>, out: &HashOut) {
    let publics = b.public(S::DIGEST_LEN);
    for (&p, &h) in publics.iter().zip(&out.digest) {
        b.assert_eq(p, h);
    }
}

/// The rows of every derivation's call and its digest, exposed as publics.
struct TableCircuit<S: AirSuite> {
    circuit: Circuit<S>,
    publics: Vec<S::F>,
    witness: Vec<S::F>,
}

fn table_circuit<S: AirSuite>(seed: u64) -> TableCircuit<S> {
    let mut rng = SmallRng::seed_from_u64(seed);
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let mut witness = Vec::new();
    let mut publics = Vec::new();
    for (dst, len) in spec_table::<S>() {
        let wires = inputs(&mut b, len);
        let values = random_elems::<S>(&mut rng, len);
        let (out, native) = match dst {
            Some(dst) => (b.hash(dst, &wires), S::hash(dst, &values)),
            None => (
                b.compress(&wires[..d], &wires[d..]),
                S::compress(&Digest(values[..d].to_vec()), &Digest(values[d..].to_vec())),
            ),
        };
        expose(&mut b, &out);
        witness.extend(values);
        publics.extend(native.0);
    }
    TableCircuit {
        circuit: b.build(),
        publics,
        witness,
    }
}

fn hash_matches_native<S: AirSuite>() {
    let t = table_circuit::<S>(1);
    let trace = t.circuit.trace(&t.publics, &t.witness).expect("trace");
    assert_eq!(t.circuit.check(&trace, &t.publics), Ok(()));
    // Any other digest element is rejected: the digest wires are the
    // native digests.
    for i in [0, S::DIGEST_LEN - 1, t.publics.len() - 1] {
        let mut wrong = t.publics.clone();
        wrong[i] += S::F::ONE;
        assert_eq!(
            t.circuit.check(&trace, &wrong),
            Err(CheckError::Bus),
            "public {i}"
        );
    }
    assert_eq!(t.circuit.hash_schedule().len(), spec_table::<S>().len());
}

/// A Merkle path circuit: `leaf = hash(KDF, sk)`, then `merkle_root` over
/// `depth` levels, its root exposed. The bits of even levels also enter a
/// gate (`assert_bool`), so they are port-bound; the odd ones are laid out
/// as their lane.
struct PathCircuit<S: AirSuite> {
    circuit: Circuit<S>,
    root: HashOut,
    depth: usize,
}

fn path_circuit<S: AirSuite>(depth: usize) -> PathCircuit<S> {
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let sk: Vec<Wire> = (0..S::SECRET_LEN).map(|_| b.witness()).collect();
    let siblings: Vec<Vec<Wire>> = (0..depth)
        .map(|_| (0..d).map(|_| b.witness()).collect())
        .collect();
    let bits: Vec<Wire> = (0..depth).map(|_| b.witness()).collect();
    for &bit in bits.iter().step_by(2) {
        b.assert_bool(bit);
    }
    let leaf = b.hash(Dst::Kdf, &sk);
    let root = b.merkle_root(&leaf, &siblings, &bits);
    expose(&mut b, &root);
    PathCircuit {
        circuit: b.build(),
        root,
        depth,
    }
}

/// A secret, a Merkle path and the leaf `hash(KDF, secret)`.
type PathIo<F> = (Vec<F>, MerklePath<F>, Digest<F>);

/// A random secret, path and leaf for [`path_circuit`], with
/// `selectors[level] = bit` where given.
fn path_io<S: AirSuite>(depth: usize, seed: u64, fix: &[(usize, bool)]) -> PathIo<S::F> {
    let mut rng = SmallRng::seed_from_u64(seed);
    let d = S::DIGEST_LEN;
    let sk = random_elems::<S>(&mut rng, S::SECRET_LEN);
    let mut path = MerklePath {
        nodes: (0..depth)
            .map(|_| Digest(random_elems::<S>(&mut rng, d)))
            .collect(),
        selectors: (0..depth).map(|_| rng.random::<bool>()).collect(),
    };
    for &(level, bit) in fix {
        path.selectors[level] = bit;
    }
    let leaf = S::hash(Dst::Kdf, &sk);
    (sk, path, leaf)
}

fn path_witness<S: AirSuite>(sk: &[S::F], path: &MerklePath<S::F>) -> Vec<S::F> {
    let mut witness = sk.to_vec();
    for node in &path.nodes {
        witness.extend_from_slice(&node.0);
    }
    witness.extend(path.selectors.iter().map(|&b| S::F::from_bool(b)));
    witness
}

fn merkle_root_matches_native<S: AirSuite>(depth: usize) {
    let p = path_circuit::<S>(depth);
    assert_eq!(p.circuit.hash_schedule().len(), depth + 1);
    for seed in 0..2 {
        let (sk, path, leaf) = path_io::<S>(depth, seed, &[]);
        let root = path_root::<S>(&leaf, &path);
        let witness = path_witness::<S>(&sk, &path);
        let trace = p.circuit.trace(&root.0, &witness).expect("trace");
        assert_eq!(p.circuit.check(&trace, &root.0), Ok(()), "depth {depth}");
        let mut wrong = root.0.clone();
        wrong[1] += S::F::ONE;
        assert_eq!(p.circuit.check(&trace, &wrong), Err(CheckError::Bus));
    }
}

/// The permutation index of `call`'s first permutation.
fn first_perm<S: AirSuite>(circuit: &Circuit<S>, call: usize) -> usize {
    circuit.hash_call_rows(call).start / PermutationAir::<S>::rows_per_permutation()
}

/// The digest row of `call`: the last row of its rows.
fn digest_row<S: AirSuite>(circuit: &Circuit<S>, call: usize) -> usize {
    circuit.hash_call_rows(call).end - 1
}

/// The call of Merkle level `level` of `p`.
fn level_call<S: AirSuite>(p: &PathCircuit<S>, level: usize) -> usize {
    p.root.call() + 1 + level - p.depth
}

/// A path trace whose level-`level` accumulator lane (lane 0 for bit 0,
/// lane `D` for bit 1) is increased by one in the permutation input and the
/// absorbed cells together, that level recomputed (its permutation rows and
/// digest window), nothing else changed.
fn link_tampered<S: AirSuite>(
    p: &PathCircuit<S>,
    level: usize,
    bit: bool,
) -> (pq_circuit::Trace<S::F>, Vec<S::F>) {
    link_tampered_with(p, level, bit, None)
}

/// [`link_tampered`] with the publics `publics` in place of the honest root.
fn link_tampered_with<S: AirSuite>(
    p: &PathCircuit<S>,
    level: usize,
    bit: bool,
    publics: Option<&[S::F]>,
) -> (pq_circuit::Trace<S::F>, Vec<S::F>) {
    let (sk, path, leaf) = path_io::<S>(p.depth, 7, &[(level, bit)]);
    let root = path_root::<S>(&leaf, &path);
    let publics = publics.map_or(root.0, <[S::F]>::to_vec);
    let witness = path_witness::<S>(&sk, &path);
    let k = first_perm(&p.circuit, level_call(p, level));
    let lane = if bit { S::DIGEST_LEN } else { 0 };
    let trace = p
        .circuit
        .trace_with_hash_witness(&publics, &witness, |perms| {
            perms[k].input[lane] += S::F::ONE;
            perms[k].absorbed[lane] += S::F::ONE;
        })
        .expect("trace");
    (trace, publics)
}

fn link_tamper_rejected<S: AirSuite>() {
    let p = path_circuit::<S>(4);
    for bit in [false, true] {
        for level in 1..p.depth - 1 {
            let (trace, publics) = link_tampered(&p, level, bit);
            // The Link of the level below fails on its digest row: the
            // first failing row (the root, a public, is unchanged).
            let row = digest_row(&p.circuit, level_call(&p, level) - 1);
            assert_eq!(
                p.circuit.check(&trace, &publics),
                Err(CheckError::Constraint { row }),
                "level {level}, bit {bit}"
            );
        }
        // Level 0's accumulator is linked to the leaf call.
        let (trace, publics) = link_tampered(&p, 0, bit);
        let row = digest_row(&p.circuit, level_call(&p, 0) - 1);
        assert_eq!(
            p.circuit.check(&trace, &publics),
            Err(CheckError::Constraint { row }),
            "level 0, bit {bit}"
        );
        // The last level changes the root: with the tampered root published
        // (and the gate cells of the root's wires holding it, as a prover
        // would write them) the bus balances, and the Link into the last
        // level rejects alone.
        let last = p.depth - 1;
        let (trace, honest_root) = link_tampered(&p, last, bit);
        assert_eq!(p.circuit.check(&trace, &honest_root), Err(CheckError::Bus));
        let digest = p.circuit.hash_columns().expect("hash part").digest;
        let root_row = digest_row(&p.circuit, p.root.call());
        let root: Vec<S::F> = digest.map(|c| trace.get(root_row, c)).collect();
        assert_ne!(root, honest_root, "bit {bit}: the root changed");
        let (mut trace, root) = link_tampered_with(&p, last, bit, Some(&root));
        for (&w, &v) in p.root.digest.iter().zip(&root) {
            for cell in p.circuit.wire_cells(w) {
                trace.set(cell.row, cell.column, v);
            }
        }
        let row = digest_row(&p.circuit, level_call(&p, last) - 1);
        assert_eq!(
            p.circuit.check(&trace, &root),
            Err(CheckError::Constraint { row }),
            "last level, bit {bit}"
        );
    }
}

/// `bit = 2` on level 1, with the sibling equal to the accumulator: both
/// Link constraints hold (`(1 − 2)·(a'_e − h_e) = 0`, `2·(a'_{D+e} − h_e) =
/// 0`), the root is `compress(acc, acc)` up the path; only `bit·(1 − bit)`
/// rejects, on the level's first row. The same trace with `bit = 1` is
/// honest.
fn bit_not_boolean_rejected<S: AirSuite>() {
    let p = path_circuit::<S>(3);
    // Level 1 is odd: its bit is laid out as its lane (no gate forces it).
    let (sk, mut path, leaf) = path_io::<S>(p.depth, 8, &[]);
    let acc1 = path_root::<S>(
        &leaf,
        &MerklePath {
            nodes: path.nodes[..1].to_vec(),
            selectors: path.selectors[..1].to_vec(),
        },
    );
    path.nodes[1] = acc1;
    let root = path_root::<S>(&leaf, &path);
    let mut witness = path_witness::<S>(&sk, &path);
    let bit1 = witness.len() - p.depth + 1;
    for bit in [0u64, 1] {
        witness[bit1] = S::F::from_u64(bit);
        let trace = p.circuit.trace(&root.0, &witness).expect("trace");
        assert_eq!(p.circuit.check(&trace, &root.0), Ok(()), "bit {bit}");
    }
    witness[bit1] = S::F::from_u64(2);
    let trace = p.circuit.trace(&root.0, &witness).expect("trace");
    let row = p.circuit.hash_call_rows(level_call(&p, 1)).start;
    assert_eq!(
        p.circuit.check(&trace, &root.0),
        Err(CheckError::Constraint { row })
    );
}

/// The bit is held across its level's permutation: flipping it from the row
/// after its port row to the level's output row (still boolean, and neither
/// the port nor Link reads it there, so only the hold sees it) is rejected
/// at the transition into that row.
fn bit_held<S: AirSuite>() {
    let p = path_circuit::<S>(3);
    let (sk, path, leaf) = path_io::<S>(p.depth, 10, &[]);
    let root = path_root::<S>(&leaf, &path);
    let witness = path_witness::<S>(&sk, &path);
    let honest = p.circuit.trace(&root.0, &witness).expect("trace");
    let bit = p.circuit.hash_columns().expect("hash part").bit;
    for level in 0..p.depth {
        let rows = p.circuit.hash_call_rows(level_call(&p, level));
        let (port_row, _, _) = port_of::<S>(HashCallShape::Jive, rows.start, 2 * S::DIGEST_LEN);
        let middle = port_row + 1;
        assert!(middle < rows.end, "a row after the bit's port");
        let mut trace = honest.clone();
        for r in middle..rows.end {
            trace.set(r, bit, S::F::ONE - trace.get(r, bit));
        }
        assert_eq!(
            p.circuit.check(&trace, &root.0),
            Err(CheckError::Constraint { row: middle - 1 }),
            "level {level}"
        );
    }
}

/// The attack the bit hold blocks: the last level's bit wire is `b`
/// (port-bound: `assert_bool` on even levels), and rows `1..` of the level,
/// its port row included, hold `b`; row 0, which Link reads, holds `¬b`,
/// with the level's halves swapped to match `¬b` (the accumulator where Link
/// expects it). The tampered root is published and the root wires' gate
/// cells hold it, so the bus balances and Link holds: only the hold rejects,
/// on the level's first row. Without the row-0 flip, Link rejects the swap
/// on the previous level's digest row.
fn bit_hold_attack_rejected<S: AirSuite>() {
    let p = path_circuit::<S>(3);
    let d = S::DIGEST_LEN;
    let last = p.depth - 1;
    assert_eq!(last % 2, 0, "a port-bound bit");
    let call = level_call(&p, last);
    let (start, k) = (
        p.circuit.hash_call_rows(call).start,
        first_perm(&p.circuit, call),
    );
    let bit = p.circuit.hash_columns().expect("hash part").bit;
    for b in [false, true] {
        let (sk, path, leaf) = path_io::<S>(p.depth, 11, &[(last, b)]);
        let honest_root = path_root::<S>(&leaf, &path).0;
        let witness = path_witness::<S>(&sk, &path);
        let swap = |perms: &mut Vec<pq_air::PermutationWitness<S::F>>| {
            for lane in 0..d {
                perms[k].input.swap(lane, d + lane);
                perms[k].absorbed.swap(lane, d + lane);
            }
        };
        let trace = p
            .circuit
            .trace_with_hash_witness(&honest_root, &witness, swap)
            .expect("trace");
        let digest = p.circuit.hash_columns().expect("hash part").digest;
        let root_row = digest_row(&p.circuit, p.root.call());
        let root: Vec<S::F> = digest.map(|c| trace.get(root_row, c)).collect();
        assert_ne!(root, honest_root, "b = {b}: the root changed");
        let mut trace = p
            .circuit
            .trace_with_hash_witness(&root, &witness, swap)
            .expect("trace");
        for (&w, &v) in p.root.digest.iter().zip(&root) {
            for cell in p.circuit.wire_cells(w) {
                trace.set(cell.row, cell.column, v);
            }
        }
        // The swap alone: Link (reading bit b) rejects on the previous
        // level's digest row.
        let link_row = digest_row(&p.circuit, call - 1);
        assert_eq!(
            p.circuit.check(&trace, &root),
            Err(CheckError::Constraint { row: link_row }),
            "b = {b}: the swap without the flip"
        );
        // Row 0 holds ¬b: Link and the port both hold, the hold does not.
        // Where the bit's port is on row 0 itself (kb-rpo: slot W = 24 on
        // row 0 of port 3), Link and the port read one cell and the flip
        // unbalances the bus.
        trace.set(start, bit, S::F::from_bool(!b));
        // As a cheating prover: the ports' value columns (kb-rpo) follow.
        p.circuit.recompute_port_values(&mut trace);
        let port_on_row_0 = S::WIDTH.is_multiple_of(PermutationAir::<S>::rows_per_permutation());
        let expected = if port_on_row_0 {
            Err(CheckError::Bus)
        } else {
            Err(CheckError::Constraint { row: start })
        };
        assert_eq!(
            p.circuit.check(&trace, &root),
            expected,
            "b = {b}: the bit read by Link differs from the port's"
        );
        // The hold, on its own: whatever the bus says first (kb-rpo: the
        // bus), the bit is not held across the permutation's rows.
        assert_eq!(
            p.circuit.constraints_hold(&trace, &root),
            Err(CheckError::Constraint { row: start }),
            "b = {b}: the hold"
        );
    }
}

/// A circuit whose hash inputs are port-bound in three ways — a witness wire
/// with a gate use, a public, a constant (O4 (e): the nonce input
/// `[i, 0, …, 0]`) — and one input laid out as its lane. The digests are not
/// read, so only the ports bind the inputs.
fn port_tamper_rejected<S: AirSuite>() {
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let p = b.public(1)[0];
    let x = b.witness();
    b.assert_eq(x, x);
    let free = b.witness();
    let sponge = b.hash(Dst::Kdf, &[x, p, free]);
    let seed: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let i = b.constant(S::F::from_u64(5));
    let zero = b.constant(S::F::ZERO);
    let mut right = vec![zero; d];
    right[0] = i;
    let nonce = b.compress(&seed, &right);
    let circuit = b.build();
    assert_eq!(
        circuit.lane_binding(sponge.call(), 2),
        Some(LaneBinding::Witness(free))
    );
    for (call, lane) in [(sponge.call(), 0), (sponge.call(), 1), (nonce.call(), d)] {
        assert_eq!(circuit.lane_binding(call, lane), Some(LaneBinding::Port));
    }
    let publics = [S::F::from_u64(11)];
    let mut witness = vec![S::F::from_u64(3), S::F::from_u64(4)];
    witness.extend((0..d as u64).map(|v| S::F::from_u64(v + 20)));
    let honest = circuit.trace(&publics, &witness).expect("trace");
    assert_eq!(circuit.check(&honest, &publics), Ok(()));

    // Absorbed lane D + i of the sponge's permutation holds input i; lane
    // `l` of the compression's holds its input `l`.
    let (ks, kn) = (
        first_perm(&circuit, sponge.call()),
        first_perm(&circuit, nonce.call()),
    );
    let tamper = |k: usize, lane: usize| {
        circuit
            .trace_with_hash_witness(&publics, &witness, |perms| {
                perms[k].input[lane] += S::F::ONE;
                perms[k].absorbed[lane] += S::F::ONE;
            })
            .expect("trace")
    };
    for (what, k, lane) in [
        ("witness", ks, d),
        ("public", ks, d + 1),
        ("constant i", kn, d),
        ("constant 0", kn, d + 1),
    ] {
        assert_eq!(
            circuit.check(&tamper(k, lane), &publics),
            Err(CheckError::Bus),
            "{what}"
        );
    }
    // The lane laid out as its only wire is a free input: another value is
    // another input, accepted.
    assert_eq!(circuit.check(&tamper(ks, d + 2), &publics), Ok(()));
}

/// The kb-p2 schedule of exactly 16 permutations of 32 rows (512 rows, no
/// padding): a leaf hash, a Merkle path of 12 levels, then a 3-permutation
/// note commitment of the root. Its last row is the output row of the last
/// call; Link, Hold, Absorb and DigestWindow are 0 there.
fn exact_power_of_two<S: AirSuite>() -> (Circuit<S>, Vec<S::F>, Vec<S::F>) {
    let (d, depth) = (S::DIGEST_LEN, 12);
    let l = limb_layout::<S::F>().0;
    let mut rng = SmallRng::seed_from_u64(9);
    let mut b = CircuitBuilder::<S>::new();
    let leaf_in: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let siblings: Vec<Vec<Wire>> = (0..depth)
        .map(|_| (0..d).map(|_| b.witness()).collect())
        .collect();
    let bits: Vec<Wire> = (0..depth).map(|_| b.witness()).collect();
    let rest: Vec<Wire> = (0..l + 2 * d).map(|_| b.witness()).collect();
    let leaf = b.hash(Dst::KeyNullifierV1, &leaf_in);
    let root = b.merkle_root(&leaf, &siblings, &bits);
    let mut cm_in = root.digest.clone();
    cm_in.extend(&rest);
    let cm = b.hash(Dst::NoteCmV1, &cm_in);
    expose(&mut b, &cm);
    let circuit = b.build();

    let leaf_values = random_elems::<S>(&mut rng, d);
    let path = MerklePath {
        nodes: (0..depth)
            .map(|_| Digest(random_elems::<S>(&mut rng, d)))
            .collect(),
        selectors: (0..depth).map(|_| rng.random::<bool>()).collect(),
    };
    let rest_values = random_elems::<S>(&mut rng, rest.len());
    let root_value = path_root::<S>(&S::hash(Dst::KeyNullifierV1, &leaf_values), &path);
    let mut cm_values = root_value.0.clone();
    cm_values.extend(&rest_values);
    let publics = S::hash(Dst::NoteCmV1, &cm_values).0;
    let mut witness = leaf_values;
    witness.extend(path.nodes.iter().flat_map(|n| n.0.clone()));
    witness.extend(path.selectors.iter().map(|&b| S::F::from_bool(b)));
    witness.extend(rest_values);
    (circuit, publics, witness)
}

fn exact_power_of_two_height_checks() {
    type S = KbP2;
    let (circuit, publics, witness) = exact_power_of_two::<S>();
    let rpp = PermutationAir::<S>::rows_per_permutation();
    assert_eq!(rpp, 32);
    assert_eq!(circuit.height(), 512);
    assert_eq!(circuit.shape().used_hash_rows, 16 * rpp);
    let last = circuit.hash_schedule().len() - 1;
    assert_eq!(circuit.hash_call_rows(last).end, circuit.height());
    let trace = circuit.trace(&publics, &witness).expect("trace");
    assert_eq!(circuit.check(&trace, &publics), Ok(()));

    let cols = circuit.hash_columns().expect("hash part");
    let prep = circuit.air().preprocessed_trace().expect("preprocessed");
    let row = prep
        .row_slice(circuit.height() - 1)
        .expect("last row")
        .to_vec();
    let hash = circuit.hash_air().expect("hash calls");
    let sel = |s: ModeSelector| cols.prep.start + hash.selector_column(s);
    // Hold is periodic: zero on every output row, the last row among them.
    let hold = &circuit.air().periodic_columns()[HashAir::<S>::hold_column()];
    assert!(
        hold[(circuit.height() - 1) % rpp].is_zero(),
        "Hold on the last row"
    );
    for (what, col) in [
        ("Link", cols.link),
        ("Absorb", sel(ModeSelector::Absorb)),
        ("DigestWindow", sel(ModeSelector::DigestWindow)),
    ] {
        assert!(row[col].is_zero(), "{what} on the last row");
    }
    // Link is set on the leaf's and every level's digest row but the root's.
    let link_rows: Vec<usize> = (0..prep.height())
        .filter(|&r| !prep.get(r, cols.link).expect("cell").is_zero())
        .collect();
    let expected: Vec<usize> = (0..12).map(|c| digest_row(&circuit, c)).collect();
    assert_eq!(link_rows, expected);
}

/// The row, input port and selector exposing data lane `lane` of a call of
/// `shape` whose rows start at `start` (`lane = 2D` of a Jive call: its
/// Merkle bit). Absorbed lane `a` is slot `(a − D) mod W`, the bit slot `W`;
/// slot `s` is read by port `s / n` on row `s mod n` of a permutation
/// (`n` rows per permutation). A sponge's input `lane` is rate lane
/// `D + lane mod R` of its permutation `lane / R`.
fn port_of<S: AirSuite>(shape: HashCallShape, start: usize, lane: usize) -> (usize, usize, usize) {
    let (rpp, d, w) = (
        PermutationAir::<S>::rows_per_permutation(),
        S::DIGEST_LEN,
        S::WIDTH,
    );
    let rate = w - d;
    let (perm, sel) = match shape {
        HashCallShape::Sponge { .. } => (lane / rate, d + lane % rate),
        HashCallShape::Jive if lane == 2 * d => (0, w),
        HashCallShape::Jive => (0, lane),
    };
    let slot = if sel == w { w } else { (sel + w - d) % w };
    (start + perm * rpp + slot % rpp, slot / rpp, sel)
}

/// The number of input ports per row: the `W + 1` slots over the rows of a
/// permutation.
fn input_ports<S: AirSuite>() -> usize {
    (S::WIDTH + 1).div_ceil(PermutationAir::<S>::rows_per_permutation())
}

/// Every data lane of every call kind has a binding: a sponge of several
/// permutations (ports from a public, a constant, a digest; lanes laid out
/// as their wire), a compression (a digest port, constants), a leaf and a
/// Merkle path (Link and sibling lanes). The lanes are the mask's, and every
/// `Port` lane has its port (periodic selector, preprocessed bus id) in the
/// compiled AIR, not only in the layout's own report.
fn no_unbound_lane<S: AirSuite>() {
    let d = S::DIGEST_LEN;
    let l = limb_layout::<S::F>().0;
    let mut b = CircuitBuilder::<S>::new();
    let value = b.public(l);
    let sk: Vec<Wire> = (0..S::SECRET_LEN).map(|_| b.witness()).collect();
    let pk = b.hash(Dst::Kdf, &sk);
    let nonce_in: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let i = b.constant(S::F::from_u64(3));
    let zero = b.constant(S::F::ZERO);
    let mut right = vec![zero; d];
    right[0] = i;
    let nonce = b.compress(&nonce_in, &right);
    let mut cm_in = value.clone();
    cm_in.extend(&nonce.digest);
    cm_in.extend(&pk.digest);
    cm_in.extend(&pk.digest);
    let cm = b.hash(Dst::NoteCmV1, &cm_in);
    let siblings: Vec<Vec<Wire>> = (0..3)
        .map(|_| (0..d).map(|_| b.witness()).collect())
        .collect();
    let bits: Vec<Wire> = (0..3).map(|_| b.witness()).collect();
    for &bit in &bits {
        b.assert_bool(bit);
    }
    let root = b.merkle_root(&cm, &siblings, &bits);
    expose(&mut b, &root);
    let circuit = b.build();

    assert_eq!(circuit.hash_schedule().len(), 6);
    let _ = assert_lanes_bound(&circuit);
    let cols = circuit.hash_columns().expect("hash part");
    let prep = circuit.air().preprocessed_trace().expect("preprocessed");
    let periodic = circuit.air().periodic_columns();
    let rpp = PermutationAir::<S>::rows_per_permutation();
    // Every Merkle level's bit (port-bound: `assert_bool`) has its port too.
    assert_eq!(cols.pin_sel.len(), input_ports::<S>());
    for level in 0..3 {
        let call = root.call() - 2 + level;
        let start = circuit.hash_call_rows(call).start;
        let (row, port, sel) = port_of::<S>(HashCallShape::Jive, start, 2 * d);
        assert_eq!(sel, S::WIDTH);
        let selector = periodic[cols.pin_sel[port].start + sel][row % rpp];
        let id = prep.get(row, cols.pin_id[port]).expect("cell");
        assert!(
            selector == S::F::ONE && !id.is_zero(),
            "level {level}: no bit port {port} on row {row}"
        );
    }
    use LaneBinding::{Link, Port, Witness};
    assert_eq!(circuit.lane_binding(pk.call(), 0), Some(Witness(sk[0])));
    assert_eq!(
        circuit.lane_binding(nonce.call(), 0),
        Some(Witness(nonce_in[0]))
    );
    assert_eq!(circuit.lane_binding(nonce.call(), d), Some(Port));
    assert_eq!(circuit.lane_binding(nonce.call(), 2 * d - 1), Some(Port));
    for lane in 0..cm_in.len() {
        assert_eq!(circuit.lane_binding(cm.call(), lane), Some(Port));
    }
    for (level, sibling) in siblings.iter().enumerate() {
        let call = root.call() - 2 + level;
        for (e, &s) in sibling.iter().enumerate() {
            assert_eq!(circuit.lane_binding(call, e), Some(Link));
            assert_eq!(circuit.lane_binding(call, d + e), Some(Witness(s)));
        }
    }
}

/// Every data lane of every call of `circuit` is bound: the mask's data
/// lanes of each call are exactly its input lanes, each has a binding, and
/// every `Port` lane has its port in the compiled AIR (the lane's periodic
/// selector and a preprocessed bus id on the row that exposes it, whichever
/// input port reads it: kb-rpo's second port included). Returns the number
/// of `Port` lanes read by each input port.
fn assert_lanes_bound<S: AirSuite>(circuit: &Circuit<S>) -> Vec<usize> {
    let d = S::DIGEST_LEN;
    let mut per_port = vec![0; input_ports::<S>()];
    let schedule = circuit.hash_schedule().to_vec();
    let cols = circuit.hash_columns().expect("hash part");
    let prep = circuit.air().preprocessed_trace().expect("preprocessed");
    let rpp = PermutationAir::<S>::rows_per_permutation();
    let hash = circuit.hash_air().expect("hash calls");
    for (call, shape) in schedule.iter().enumerate() {
        let lanes = match shape {
            HashCallShape::Sponge { len, .. } => *len,
            HashCallShape::Jive => 2 * d,
        };
        // The mask's data lanes of the call, on each permutation's row 0.
        let rows: Range<usize> = circuit.hash_call_rows(call);
        let masked: usize = rows
            .step_by(rpp)
            .map(|r| {
                let cell = |c: usize| prep.get(r, cols.prep.start + c).expect("cell");
                let jive = cell(HashAir::<S>::jive_column());
                let blocks: Vec<_> = hash.block_columns().map(cell).collect();
                (0..S::WIDTH)
                    .filter(|&lane| {
                        !HashAir::<S>::mask_expr(lane, jive, &blocks, hash.blocks()).is_zero()
                    })
                    .count()
            })
            .sum();
        assert_eq!(masked, lanes, "call {call}");
        for lane in 0..lanes {
            assert!(
                circuit.lane_binding(call, lane).is_some(),
                "call {call}, lane {lane} unbound"
            );
        }
    }
    // Every Port lane has its port in the compiled AIR: the lane's periodic
    // selector and a preprocessed bus id on the row that exposes it.
    let periodic = circuit.air().periodic_columns();
    for (call, shape) in schedule.iter().enumerate() {
        let start = circuit.hash_call_rows(call).start;
        let lanes = match shape {
            HashCallShape::Sponge { len, .. } => *len,
            HashCallShape::Jive => 2 * d,
        };
        for lane in 0..lanes {
            if circuit.lane_binding(call, lane) != Some(LaneBinding::Port) {
                continue;
            }
            let (row, port, sel) = port_of::<S>(*shape, start, lane);
            let selector = periodic[cols.pin_sel[port].start + sel][row % rpp];
            let id = prep.get(row, cols.pin_id[port]).expect("cell");
            assert!(
                selector == S::F::ONE && !id.is_zero(),
                "call {call}, lane {lane}: no port {port} on row {row}"
            );
            per_port[port] += 1;
        }
    }
    per_port
}

/// Handover 3, per statement: [`assert_lanes_bound`] on the ZKTransfer, PoL
/// and PoQ circuits. Every input port reads some data lane in some statement:
/// on kb-rpo the second port reads Jive lanes `1..D` (slots `16..24`), which
/// only ZKTransfer's output-nonce compressions bind to ports (a Merkle
/// level's are `Link`; a sponge's data lanes are rate lanes, port 0).
fn statement_lanes_bound<S: AirSuite>() {
    let mut per_port = vec![0; input_ports::<S>()];
    for circuit in [
        transfer_circuit::<S>(),
        pol_circuit::<S>(),
        poq_circuit::<S>(),
    ] {
        for (total, n) in per_port.iter_mut().zip(assert_lanes_bound(&circuit)) {
            *total += n;
        }
    }
    // A port whose slots are all past the lanes (kb-rpo's fourth, the Merkle
    // bit alone) reads a lane no statement binds to a port.
    let rpp = PermutationAir::<S>::rows_per_permutation();
    for (port, &n) in per_port.iter().enumerate() {
        let lanes = port * rpp < S::WIDTH;
        assert!(n > 0 || !lanes, "{}: {per_port:?}", S::NAME);
    }
}

/// The shape of a circuit with hash calls: the AIR's degree is the
/// permutation's (3, kb-rpo 4) with the ports (each degree-2 port tuple alone
/// in its fraction column: the accumulator, the gate columns, the byte
/// column and one per port beyond the first input port).
fn degree_and_aux<S: AirSuite>() {
    let t = table_circuit::<S>(2);
    // Without zero knowledge, the RPO suites' degree-4 AIR has a quotient
    // bucket of 4 chunks, and Plonky3 packs its LogUp columns up to degree 5
    // in it.
    let rpo = S::INITIAL_LAYER.is_none();
    let degree = if rpo { 5 } else { 3 };
    assert_eq!(t.circuit.max_constraint_degree(), degree);
    let shape = t.circuit.shape();
    let ports = input_ports::<S>() + HashAir::<S>::digest_ports();
    // kb-rpo's ports read value columns of their own (degree 1).
    let degree_one = shape.main > 5 + HashAir::<S>::main_width() + 1;
    // Without zero knowledge (packing budget 3, RPO 5): the accumulator,
    // two gate columns, one per port, the byte column; RPO packs the four
    // gate tuples with the row-0 tuples and its ports two by two (degree 1:
    // four by four).
    let plain = match (rpo, degree_one) {
        (_, true) => 3 + ports.div_ceil(4),
        (true, false) => 3 + ports.div_ceil(2),
        (false, false) => 4 + ports,
    };
    assert_eq!(shape.aux_ext_cols, plain, "{shape:?}");
    // In zero knowledge (budget 4): three gate tuples with the row-0 tuples,
    // the fourth with the first input port, every other port alone (degree
    // 1: three tuples per column), the byte column.
    let zk = if degree_one {
        2 + (1 + ports).div_ceil(3)
    } else {
        2 + ports
    };
    assert_eq!(t.circuit.constraint_shape(true).lookups, zk, "{shape:?}");
    let values = if degree_one { ports } else { 0 };
    assert_eq!(
        shape.main,
        5 + HashAir::<S>::main_width() + 1 + values,
        "gate, byte, hash, bit, port values"
    );
}

/// kb-rpo's concluding constants `c_fin` are literals of the hash AIR's
/// output expression (`M·s_8 + c_fin`), bound by the circuit digest (O6):
/// a host computing a sponge's digest with another `c_fin` (lane 0 or
/// `D − 1` changed by one) writes a digest that its digest window cannot
/// hold. The digest is published and the wires' cells and port values
/// follow it (as a cheating prover would write them), so the buses balance
/// and only the hash constraints reject it, on the call's digest row.
#[test]
fn kb_rpo_tampered_concluding_constant_rejected() {
    type S = KbRpo;
    type F = <S as Suite>::F;
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let x = inputs(&mut b, S::SECRET_LEN);
    let out = b.hash(Dst::Kdf, &x);
    expose(&mut b, &out);
    let circuit = b.build();
    let mut rng = SmallRng::seed_from_u64(64);
    let witness = random_elems::<S>(&mut rng, S::SECRET_LEN);
    let honest = S::hash(Dst::Kdf, &witness).0;
    let trace = circuit.trace(&honest, &witness).expect("trace");
    assert_eq!(circuit.check(&trace, &honest), Ok(()));
    let digest_cols = circuit.hash_columns().expect("hash part").digest;
    let rows = circuit.hash_call_rows(out.call());
    for lane in [0, d - 1] {
        let mut forged = honest.clone();
        forged[lane] += F::ONE;
        let mut trace = circuit.trace(&forged, &witness).expect("trace");
        // The digest window: every row of the call holding the digest.
        let col = digest_cols.clone().nth(lane).expect("a digest column");
        for row in rows.clone() {
            if trace.get(row, col) == honest[lane] {
                trace.set(row, col, forged[lane]);
            }
        }
        for cell in circuit.wire_cells(out.digest[lane]) {
            trace.set(cell.row, cell.column, forged[lane]);
        }
        // As a cheating prover: the output port's value columns follow.
        circuit.recompute_port_values(&mut trace);
        let result = circuit.check(&trace, &forged);
        assert!(
            matches!(result, Err(CheckError::Constraint { row }) if row == rows.end - 1),
            "lane {lane}: {result:?}"
        );
        assert_eq!(
            circuit.constraints_hold(&trace, &forged),
            result,
            "lane {lane}: the hash constraints alone"
        );
    }
}

#[test]
#[should_panic(expected = "the leaf must be the last hash call")]
fn merkle_leaf_must_be_last_call() {
    let mut b = CircuitBuilder::<GlP2>::new();
    let x: Vec<Wire> = (0..4).map(|_| b.witness()).collect();
    let leaf = b.hash(Dst::Kdf, &x[..3]);
    let _other = b.hash(Dst::Kdf, &x[1..]);
    let sib: Vec<Wire> = (0..4).map(|_| b.witness()).collect();
    let bit = b.witness();
    b.merkle_root(&leaf, &[sib], &[bit]);
}

#[test]
#[should_panic(expected = "sibling")]
fn merkle_sibling_with_another_use_panics() {
    let mut b = CircuitBuilder::<GlP2>::new();
    let x: Vec<Wire> = (0..3).map(|_| b.witness()).collect();
    let sib: Vec<Wire> = (0..4).map(|_| b.witness()).collect();
    let bit = b.witness();
    b.assert_eq(sib[0], sib[0]);
    let leaf = b.hash(Dst::Kdf, &x);
    let root = b.merkle_root(&leaf, &[sib], &[bit]);
    let p = b.public(4);
    for (p, h) in p.into_iter().zip(root.digest) {
        b.assert_eq(p, h);
    }
    b.build();
}

#[test]
fn exact_power_of_two_height() {
    exact_power_of_two_height_checks();
}

#[test]
#[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
fn exact_power_of_two_height_proves() {
    type S = KbP2;
    let (circuit, publics, witness) = exact_power_of_two::<S>();
    let config = test_config::<S>();
    let proof = circuit.prove(&config, &publics, &witness).expect("prover");
    circuit.verify(&config, &publics, &proof).expect("verifier");
}

macro_rules! suite_tests {
    ($module:ident, $suite:ty) => {
        mod $module {
            use super::*;

            type S = $suite;

            #[test]
            fn hash_matches_native() {
                super::hash_matches_native::<S>();
            }

            #[test]
            fn merkle_root_matches_native_40() {
                super::merkle_root_matches_native::<S>(40);
            }

            #[test]
            fn merkle_root_matches_native_20() {
                super::merkle_root_matches_native::<S>(20);
            }

            #[test]
            fn link_tamper_rejected() {
                super::link_tamper_rejected::<S>();
            }

            #[test]
            fn bit_not_boolean_rejected() {
                super::bit_not_boolean_rejected::<S>();
            }

            #[test]
            fn bit_held() {
                super::bit_held::<S>();
            }

            #[test]
            fn bit_hold_attack_rejected() {
                super::bit_hold_attack_rejected::<S>();
            }

            #[test]
            fn port_tamper_rejected() {
                super::port_tamper_rejected::<S>();
            }

            #[test]
            fn statement_lanes_bound() {
                super::statement_lanes_bound::<S>();
            }

            #[test]
            fn no_unbound_lane() {
                super::no_unbound_lane::<S>();
            }

            /// Every next-row read of the AIR (the hash part, `bit`, Link)
            /// is declared: Plonky3's own check (its prover's and
            /// verifier's), in every build.
            #[test]
            fn next_row_reads_declared() {
                let p = path_circuit::<S>(3);
                assert_eq!(p.circuit.check_next_row_reads(), Ok(()));
                let t = table_circuit::<S>(4);
                assert_eq!(t.circuit.check_next_row_reads(), Ok(()));
            }

            #[test]
            fn degree_and_aux() {
                super::degree_and_aux::<S>();
            }

            /// Every derivation proves and verifies (Keccak test
            /// configuration, then the suite's own).
            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn table_proves() {
                let t = table_circuit::<S>(3);
                let config = test_config::<S>();
                let proof = t
                    .circuit
                    .prove(&config, &t.publics, &t.witness)
                    .expect("prover");
                t.circuit
                    .verify(&config, &t.publics, &proof)
                    .expect("verifier");
                // The auxiliary width Plonky3 committed is the shape's, in
                // challenge-extension columns (GL³, KB⁵).
                let ext_degree = if <S as pq_primitives::Suite>::WIDTH == 12 {
                    3
                } else {
                    5
                };
                assert_eq!(
                    proof.opened_values.instances[0].permutation_local.len(),
                    t.circuit.shape().aux_ext_cols * ext_degree
                );
                let config = suite_config::<S>();
                let proof = t
                    .circuit
                    .prove(&config, &t.publics, &t.witness)
                    .expect("prover (suite configuration)");
                t.circuit
                    .verify(&config, &t.publics, &proof)
                    .expect("verifier (suite configuration)");
            }

            /// The next-row openings are declared: an honest Merkle path
            /// proves, and a trace whose only failing constraints are the
            /// Link constraints (they read `a'` and `bit'` on the next row)
            /// gives a proof the verifier rejects.
            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn next_row_tamper_rejected_by_verify() {
                let p = path_circuit::<S>(4);
                let config = test_config::<S>();
                let data = p.circuit.setup(&config).expect("setup");
                let (sk, path, leaf) = path_io::<S>(p.depth, 7, &[]);
                let root = path_root::<S>(&leaf, &path);
                let witness = path_witness::<S>(&sk, &path);
                let proof = p
                    .circuit
                    .prove_with(&config, &data, &root.0, &witness)
                    .expect("prover");
                p.circuit
                    .verify(&config, &root.0, &proof)
                    .expect("honest Merkle proof");
                for bit in [false, true] {
                    let (trace, publics) = link_tampered(&p, 2, bit);
                    assert!(matches!(
                        p.circuit.check(&trace, &publics),
                        Err(CheckError::Constraint { .. })
                    ));
                    let proof = p
                        .circuit
                        .prove_trace(&config, &data, &publics, &trace)
                        .expect("a proof of the tampered trace");
                    assert!(
                        p.circuit.verify(&config, &publics, &proof).is_err(),
                        "bit {bit}: Link tamper accepted"
                    );
                }
            }
        }
    };
}

suite_tests!(gl_p2, GlP2);
suite_tests!(kb_p2, KbP2);
suite_tests!(gl_rpo, GlRpo);
suite_tests!(kb_rpo, KbRpo);
