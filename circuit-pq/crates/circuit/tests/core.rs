//! Tests of the circuit core on the four suites: wires, gates, the byte range
//! checks and the wire bus on one batch-STARK AIR, without hash calls (but
//! for the hash circuit of the zero-knowledge smoke test).
//!
//! - An honest circuit (`c = a·b`, `d = c + 5`, `a` witness, `b` and `d`
//!   public) proves and verifies, with the Keccak test configuration, the
//!   suite configuration, and prover A's zero-knowledge configuration
//!   (`pq_prover::ZkConfig`: preprocessed columns, both buses and the hiding
//!   PCS together: see `zk_smoke_preprocessed_and_bus`). So does, in zero
//!   knowledge, a small hash circuit (a sponge and a 2-level Merkle path:
//!   periodic columns, next-row reads, input and output ports, `Link`). In
//!   zero knowledge too, a key derived afresh from the circuit verifies:
//!   the preprocessed commitment's salts are public (R2).
//! - A tampered use cell, a tampered public value and an out-of-range value
//!   are rejected by `check`; a proof does not verify against another public
//!   vector, a public vector of another length, or another circuit.
//! - The layout compiler refuses a bus whose ids have two sources or whose
//!   counts do not sum to zero (Review Focus 1).
//! - A wire of another builder (or of another builder's circuit) is
//!   refused, at an index the builder also has.
//!
//! Proving tests run in release builds only (`cargo test --release`): the
//! debug prover re-checks every constraint and is slow. The `check` tests run
//! in every build.

use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_lookup::LookupTerminal;
use pq_air::AirSuite;
use pq_air::config::{GlChallenge, KbChallenge};
use pq_circuit::{
    CellRole, CheckError, Circuit, CircuitBuilder, LaneBinding, LayoutFault, Prepared, Shape,
    VerifyError, Wire, WitnessError, suite_config, test_config,
};
use pq_primitives::{Digest, Dst, GlP2, GlRpo, KbP2, KbRpo, MerklePath, path_root};
use pq_prover::{GlZkConfig, KbZkConfig, StatementId, ZkConfig, ZkParams};

/// `c = a·b`, `d2 = c + k`, `d2 = d`: `a` witness, `b` and `d` public (in
/// that order).
struct MulChain<S: AirSuite> {
    circuit: Circuit<S>,
    c: Wire,
    d2: Wire,
}

fn mul_chain_with<S: AirSuite>(k: u64) -> MulChain<S> {
    let mut b = CircuitBuilder::<S>::new();
    let publics = b.public(2);
    let (pb, pd) = (publics[0], publics[1]);
    let a = b.witness();
    let c = b.mul(a, pb);
    let d2 = b.lin(&[(S::F::ONE, c)], S::F::from_u64(k));
    b.assert_eq(d2, pd);
    MulChain {
        circuit: b.build(),
        c,
        d2,
    }
}

fn mul_chain<S: AirSuite>() -> MulChain<S> {
    mul_chain_with::<S>(5)
}

/// `(publics, witness)` of `mul_chain`: `a = 3`, `b = 7`, `d = 26`.
fn mul_chain_io<S: AirSuite>() -> (Vec<S::F>, Vec<S::F>) {
    (
        vec![S::F::from_u64(7), S::F::from_u64(26)],
        vec![S::F::from_u64(3)],
    )
}

/// The hash circuit of the zero-knowledge smoke test: `leaf = hash(KDF,
/// sk)`, then a 2-level Merkle path (`merkle_root`) from it, its root the
/// `D` public values. The odd `sk` elements and the level-0 bit also enter
/// a gate, so their lanes are port uses (on kb-rpo the bit's slot is read
/// by the second port); the others are laid out as their lanes. Level 0's
/// sibling is on the left (bit 1), level 1's on the right (bit 0), so both
/// `Link` cases occur. Returns the circuit and its `(publics, witness)`:
/// the native root, then `sk`, the siblings and the bits.
fn hash_path<S: AirSuite>() -> (Circuit<S>, Vec<S::F>, Vec<S::F>) {
    const DEPTH: usize = 2;
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let root_pub = b.public(d);
    let sk: Vec<Wire> = (0..S::SECRET_LEN).map(|_| b.witness()).collect();
    for &w in sk.iter().skip(1).step_by(2) {
        b.assert_eq(w, w);
    }
    let siblings: Vec<Vec<Wire>> = (0..DEPTH)
        .map(|_| (0..d).map(|_| b.witness()).collect())
        .collect();
    let bits: Vec<Wire> = (0..DEPTH).map(|_| b.witness()).collect();
    b.assert_bool(bits[0]);
    let leaf = b.hash(Dst::Kdf, &sk);
    let root = b.merkle_root(&leaf, &siblings, &bits);
    for (&p, &r) in root_pub.iter().zip(&root.digest) {
        b.assert_eq(p, r);
    }
    let circuit = b.build();

    let elems = |from: u64, n: u64| (from..from + n).map(S::F::from_u64).collect::<Vec<_>>();
    let sk_values = elems(11, S::SECRET_LEN as u64);
    let path = MerklePath {
        nodes: (0..DEPTH as u64)
            .map(|i| Digest(elems(100 * (i + 1), d as u64)))
            .collect(),
        selectors: vec![true, false],
    };
    let leaf_value = S::hash(Dst::Kdf, &sk_values);
    let publics = path_root::<S>(&leaf_value, &path).0;
    let mut witness = sk_values;
    for node in &path.nodes {
        witness.extend_from_slice(&node.0);
    }
    witness.extend(path.selectors.iter().map(|&bit| S::F::from_bool(bit)));
    (circuit, publics, witness)
}

/// A cell of `wire` with role `role`.
fn cell<S: AirSuite>(circuit: &Circuit<S>, wire: Wire, role: CellRole) -> (usize, usize) {
    let cell = circuit
        .wire_cells(wire)
        .into_iter()
        .find(|cell| cell.role == role)
        .unwrap_or_else(|| panic!("a {role:?} cell of {wire:?}"));
    (cell.row, cell.column)
}

fn honest_trace_checks<S: AirSuite>() {
    let m = mul_chain::<S>();
    let (publics, witness) = mul_chain_io::<S>();
    let trace = m.circuit.trace(&publics, &witness).expect("trace");
    assert_eq!(m.circuit.check(&trace, &publics), Ok(()));
}

fn shape<S: AirSuite>() {
    let m = mul_chain::<S>();
    // Main: w0..w3, mult. Preprocessed: q_m, q_0..q_3, q_c, id_0..id_3,
    // cnt_0..cnt_3, first, table, q_rng. Gates: mul, lin, assert_eq.
    // Auxiliary (non-ZK): the accumulator and three fraction columns — the
    // public tuples with (id_0, w0), (id_1, w1); (id_2, w2), (id_3, w3); the
    // byte query with the table, each at degree 3.
    assert_eq!(
        m.circuit.shape(),
        Shape {
            main: 5,
            prep: 16,
            aux_ext_cols: 4,
            rows: 256,
            used_hash_rows: 0,
            used_gate_rows: 3,
        }
    );
    assert_eq!(m.circuit.height(), 256);
    assert_eq!(m.circuit.max_constraint_degree(), 3);
    // The constraint system as the batch STARK packs and folds it: non-ZK,
    // the packing above (three fraction columns, degree 3, two chunks); in
    // zero knowledge the budget is one degree larger and the chunks double.
    let plain = m.circuit.constraint_shape(false);
    assert_eq!(plain.lookups, 3);
    assert_eq!(plain.max_degree, m.circuit.max_constraint_degree());
    assert_eq!(plain.quotient_chunks, 2);
    assert!(!plain.main_next && !plain.preprocessed_next);
    let zk = m.circuit.constraint_shape(true);
    assert_eq!(zk.quotient_chunks, 8);
    // The same three fraction columns; the degree one larger (4).
    assert_eq!(zk.lookups, plain.lookups);
    assert_eq!(zk.max_degree, plain.max_degree + 1);
    assert_eq!(zk.interactions, plain.interactions);
    assert!(zk.constraints > 0 && zk.max_message_width > 0);
}

fn height_grows<S: AirSuite>() {
    let mut b = CircuitBuilder::<S>::new();
    let w = b.witness();
    for _ in 0..300 {
        b.range_byte(w);
    }
    let circuit = b.build();
    assert_eq!(circuit.height(), 512);
    assert_eq!(circuit.shape().used_gate_rows, 300);
    let trace = circuit.trace(&[], &[S::F::from_u64(200)]).expect("trace");
    assert_eq!(circuit.check(&trace, &[]), Ok(()));
}

fn tampered_use_cell_rejected<S: AirSuite>() {
    let m = mul_chain::<S>();
    let (publics, witness) = mul_chain_io::<S>();
    let honest = m.circuit.trace(&publics, &witness).expect("trace");

    // One use cell of `c` changed.
    let (row, column) = cell(&m.circuit, m.c, CellRole::Use);
    let mut trace = honest.clone();
    trace.set(row, column, trace.get(row, column) + S::F::ONE);
    assert_eq!(m.circuit.check(&trace, &publics), Err(CheckError::Bus));

    // The same use cell and the source cell of `d2` on the same gate row,
    // changed together: `c + 5 − d2 = 0` still holds there, only the bus
    // sees the change.
    let (d2_row, d2_column) = cell(&m.circuit, m.d2, CellRole::Source);
    assert_eq!(d2_row, row, "c is used on the row that defines d2");
    let mut trace = honest;
    trace.set(row, column, trace.get(row, column) + S::F::ONE);
    trace.set(d2_row, d2_column, trace.get(d2_row, d2_column) + S::F::ONE);
    assert_eq!(m.circuit.check(&trace, &publics), Err(CheckError::Bus));
}

fn tampered_public_rejected<S: AirSuite>() {
    let m = mul_chain::<S>();
    let (publics, witness) = mul_chain_io::<S>();
    let trace = m.circuit.trace(&publics, &witness).expect("trace");
    for i in 0..publics.len() {
        let mut tampered = publics.clone();
        tampered[i] += S::F::ONE;
        assert_eq!(
            m.circuit.check(&trace, &tampered),
            Err(CheckError::Bus),
            "public {i}"
        );
    }
}

/// Builds `range_byte(w)` (`k = None`) or `range_bits(w, k)` and reports
/// whether `w = value` is accepted.
fn range_accepts<S: AirSuite>(k: Option<usize>, value: S::F) -> Result<(), CheckError> {
    let mut b = CircuitBuilder::<S>::new();
    let w = b.witness();
    match k {
        None => b.range_byte(w),
        Some(k) => {
            b.range_bits(w, k);
        }
    }
    let circuit = b.build();
    let trace = circuit.trace(&[], &[value]).expect("trace");
    circuit.check(&trace, &[])
}

fn range_byte_bounds<S: AirSuite>() {
    let f = S::F::from_u64;
    let p_minus_1 = S::F::NEG_ONE;
    let byte = Err(CheckError::Byte);
    assert_eq!(range_accepts::<S>(None, f(0)), Ok(()));
    assert_eq!(range_accepts::<S>(None, f(255)), Ok(()));
    assert_eq!(range_accepts::<S>(None, f(256)), byte);
    assert_eq!(range_accepts::<S>(None, p_minus_1), byte);

    // `range_bits(·, k)` with `8 ∤ k`: a value just over the bound has an
    // honest byte decomposition whose top byte fails the shifted check
    // (`Byte`); `p − 1` has more bytes than the gadget hints, so the hinted
    // bytes do not sum to it and the binding gate fails (`Constraint`).
    let constraint = |r: Result<(), CheckError>| matches!(r, Err(CheckError::Constraint { .. }));
    assert_eq!(range_accepts::<S>(Some(20), f(0)), Ok(()));
    assert_eq!(range_accepts::<S>(Some(20), f((1 << 20) - 1)), Ok(()));
    assert_eq!(range_accepts::<S>(Some(20), f(1 << 20)), byte);
    assert!(constraint(range_accepts::<S>(Some(20), p_minus_1)));
    assert_eq!(range_accepts::<S>(Some(4), f(15)), Ok(()));
    assert_eq!(range_accepts::<S>(Some(4), f(16)), byte);
    assert_eq!(range_accepts::<S>(Some(8), f(255)), Ok(()));
    assert_eq!(range_accepts::<S>(Some(8), f(256)), byte);
    assert_eq!(range_accepts::<S>(Some(0), f(0)), Ok(()));
    assert!(constraint(range_accepts::<S>(Some(0), f(1))));

    // The widest range the field allows without wrapping: `p − 1` fits the
    // hinted bytes there, and its top byte fails the shifted check.
    let k = max_range_bits::<S>();
    assert_eq!(range_accepts::<S>(Some(k), f((1 << k) - 1)), Ok(()));
    assert_eq!(range_accepts::<S>(Some(k), p_minus_1), byte);
}

/// `range_bits(w, 16)` with `w = 0x0105`: the honest bytes are `[5, 1]`; an
/// adversarial prover overrides them with `[261, 0]`, which still sums to `w`
/// (`261 + 256·0`), and recounts the byte multiplicities to match its
/// queries as well as it can. The byte bus rejects the "byte" 261.
fn range_bits_adversarial_bytes<S: AirSuite>() {
    let mut b = CircuitBuilder::<S>::new();
    let w = b.witness();
    let bytes = b.range_bits(w, 16);
    assert_eq!(bytes.len(), 2);
    let circuit = b.build();
    let mut trace = circuit
        .trace(&[], &[S::F::from_u64(0x0105)])
        .expect("trace");
    assert_eq!(circuit.check(&trace, &[]), Ok(()));
    for (byte, value) in bytes.iter().zip([261u64, 0]) {
        for cell in circuit.wire_cells(*byte) {
            trace.set(cell.row, cell.column, S::F::from_u64(value));
        }
    }
    circuit.recount_bytes(&mut trace);
    assert_eq!(circuit.check(&trace, &[]), Err(CheckError::Byte));
}

/// `public_unconstrained` wires (bound by the Fiat–Shamir transcript only,
/// spec §2.5) may have no use; the honest trace checks for any value.
fn public_unconstrained_unused<S: AirSuite>() {
    let mut b = CircuitBuilder::<S>::new();
    let bound = b.public(1)[0];
    let free = b.public_unconstrained(2);
    assert_eq!(free.len(), 2);
    let a = b.witness();
    b.assert_eq(a, bound);
    let circuit = b.build();
    assert_eq!(circuit.num_public(), 3);
    let publics = [S::F::from_u64(4), S::F::from_u64(5), S::F::from_u64(6)];
    let trace = circuit
        .trace(&publics, &[S::F::from_u64(4)])
        .expect("trace");
    assert_eq!(circuit.check(&trace, &publics), Ok(()));
}

/// A `public` wire with no use is a statement bug (a public value nothing
/// binds): `build()` refuses it.
fn public_unused<S: AirSuite>() {
    let mut b = CircuitBuilder::<S>::new();
    let p = b.public(2);
    let a = b.witness();
    b.assert_eq(a, p[0]);
    b.build();
}

/// A wire of another builder, at an index this builder also has: refused
/// (each wire carries its builder's id).
fn foreign_wire_in_builder<S: AirSuite>() {
    let mut other = CircuitBuilder::<S>::new();
    let foreign = other.witness();
    let mut b = CircuitBuilder::<S>::new();
    let a = b.witness();
    assert_eq!(a.index(), foreign.index());
    b.mul(a, foreign);
}

/// A wire of another circuit, at an index this circuit also has, as a
/// trace override: refused (likewise in `wire_cells`).
fn foreign_wire_in_circuit<S: AirSuite>() {
    let m = mul_chain::<S>();
    let other = mul_chain::<S>();
    assert_eq!(m.c.index(), other.c.index());
    let (publics, witness) = mul_chain_io::<S>();
    let _ = m
        .circuit
        .trace_with_overrides(&publics, &witness, &[(other.c, S::F::ONE)]);
}

/// The largest `k` with `2^k < p`.
fn max_range_bits<S: AirSuite>() -> usize {
    63 - S::F::ORDER_U64.leading_zeros() as usize
}

fn assert_bool_and_zero<S: AirSuite>() {
    let mut b = CircuitBuilder::<S>::new();
    let x = b.witness();
    let y = b.witness();
    b.assert_bool(x);
    let s = b.sub(x, y);
    b.assert_zero(s);
    let sum = b.add(x, y);
    let three = b.constant(S::F::from_u64(3));
    let prod = b.mul(sum, three);
    let twice = b.lin(&[(S::F::from_u64(6), x)], S::F::ZERO);
    b.assert_eq(prod, twice);
    let circuit = b.build();
    let check = |x: u64, y: u64| {
        let trace = circuit
            .trace(&[], &[S::F::from_u64(x), S::F::from_u64(y)])
            .expect("trace");
        circuit.check(&trace, &[])
    };
    assert_eq!(check(0, 0), Ok(()));
    assert_eq!(check(1, 1), Ok(()));
    assert!(matches!(check(2, 2), Err(CheckError::Constraint { .. })));
    assert!(matches!(check(1, 0), Err(CheckError::Constraint { .. })));
}

fn long_lin<S: AirSuite>() {
    // Ten terms: the linear combination spans several chained gates.
    let mut b = CircuitBuilder::<S>::new();
    let out = b.public(1)[0];
    let xs: Vec<Wire> = (0..10).map(|_| b.witness()).collect();
    let terms: Vec<(S::F, Wire)> = xs
        .iter()
        .enumerate()
        .map(|(i, &x)| (S::F::from_u64(i as u64 + 1), x))
        .collect();
    let sum = b.lin(&terms, S::F::from_u64(1000));
    b.assert_eq(sum, out);
    let circuit = b.build();
    let witness: Vec<S::F> = (0..10).map(|i| S::F::from_u64(2 * i + 1)).collect();
    let expected: u64 = 1000 + (0..10u64).map(|i| (i + 1) * (2 * i + 1)).sum::<u64>();
    let trace = circuit
        .trace(&[S::F::from_u64(expected)], &witness)
        .expect("trace");
    assert_eq!(circuit.check(&trace, &[S::F::from_u64(expected)]), Ok(()));
    assert_eq!(
        circuit.check(&trace, &[S::F::from_u64(expected + 1)]),
        Err(CheckError::Bus)
    );
}

fn witness_lengths_checked<S: AirSuite>() {
    let m = mul_chain::<S>();
    let (publics, witness) = mul_chain_io::<S>();
    assert_eq!(
        m.circuit.trace(&publics[..1], &witness).err(),
        Some(WitnessError::PublicLength {
            expected: 2,
            got: 1
        })
    );
    assert_eq!(
        m.circuit.trace(&publics, &[]).err(),
        Some(WitnessError::WitnessLength {
            expected: 1,
            got: 0
        })
    );
}

fn duplicate_source<S: AirSuite>() {
    let mut b = CircuitBuilder::<S>::new();
    let a = b.witness();
    let c = b.mul(a, a);
    b.assert_zero(c);
    // A use cell of `a` claims to be a second source.
    b.inject_layout_fault(LayoutFault::ExtraSource(a));
    b.build();
}

fn unbalanced_counts<S: AirSuite>() {
    let mut b = CircuitBuilder::<S>::new();
    let a = b.witness();
    let c = b.mul(a, a);
    b.assert_zero(c);
    // The source of `a` announces one use too many.
    b.inject_layout_fault(LayoutFault::SourceCount(a, 1));
    b.build();
}

macro_rules! suite_tests {
    ($module:ident, $suite:ty, $zk:ty) => {
        mod $module {
            use super::*;

            type S = $suite;
            type F = <S as pq_primitives::Suite>::F;
            /// Prover A's zero-knowledge configuration of the suite.
            type Zk = $zk;

            /// The zero-knowledge configuration of the statement `id` (no
            /// byte inputs), baseline parameters.
            fn zk_config(id: &'static str) -> Zk {
                ZkConfig::new(
                    StatementId::new(id, &[]),
                    ZkParams::baseline(Zk::EXTENSION_DEGREE),
                )
            }

            #[test]
            fn honest_trace_checks() {
                super::honest_trace_checks::<S>();
            }

            #[test]
            fn shape() {
                super::shape::<S>();
            }

            #[test]
            fn height_grows() {
                super::height_grows::<S>();
            }

            #[test]
            fn tampered_use_cell_rejected() {
                super::tampered_use_cell_rejected::<S>();
            }

            #[test]
            fn tampered_public_rejected() {
                super::tampered_public_rejected::<S>();
            }

            #[test]
            fn range_byte_bounds() {
                super::range_byte_bounds::<S>();
            }

            #[test]
            fn range_bits_adversarial_bytes() {
                super::range_bits_adversarial_bytes::<S>();
            }

            #[test]
            fn public_unconstrained_unused() {
                super::public_unconstrained_unused::<S>();
            }

            #[test]
            #[should_panic(expected = "public wire 1 has no use")]
            fn public_unused_panics() {
                super::public_unused::<S>();
            }

            #[test]
            #[should_panic(expected = "a wire of another builder")]
            fn foreign_wire_in_builder_panics() {
                super::foreign_wire_in_builder::<S>();
            }

            #[test]
            #[should_panic(expected = "a wire of another builder")]
            fn foreign_wire_in_circuit_panics() {
                super::foreign_wire_in_circuit::<S>();
            }

            #[test]
            fn assert_bool_and_zero() {
                super::assert_bool_and_zero::<S>();
            }

            #[test]
            fn long_lin() {
                super::long_lin::<S>();
            }

            #[test]
            fn witness_lengths_checked() {
                super::witness_lengths_checked::<S>();
            }

            #[test]
            #[should_panic(expected = "two sources")]
            fn duplicate_source_panics() {
                super::duplicate_source::<S>();
            }

            #[test]
            #[should_panic(expected = "counts sum to")]
            fn unbalanced_counts_panics() {
                super::unbalanced_counts::<S>();
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn mul_chain_proves() {
                let m = mul_chain::<S>();
                let (publics, witness) = mul_chain_io::<S>();
                let config = test_config::<S>();
                let proof = m
                    .circuit
                    .prove(&config, &publics, &witness)
                    .expect("prover");
                m.circuit
                    .verify(&config, &publics, &proof)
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
                    m.circuit.shape().aux_ext_cols * ext_degree
                );

                // The suite's own permutation as the proof hash.
                let config = suite_config::<S>();
                let proof = m
                    .circuit
                    .prove(&config, &publics, &witness)
                    .expect("prover (suite configuration)");
                m.circuit
                    .verify(&config, &publics, &proof)
                    .expect("verifier (suite configuration)");
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn tampered_public_proof_rejected() {
                let m = mul_chain::<S>();
                let (publics, witness) = mul_chain_io::<S>();
                let config = test_config::<S>();
                let proof = m
                    .circuit
                    .prove(&config, &publics, &witness)
                    .expect("prover");
                for i in 0..publics.len() {
                    let mut tampered = publics.clone();
                    tampered[i] += F::ONE;
                    assert!(
                        m.circuit.verify(&config, &tampered, &proof).is_err(),
                        "public {i}"
                    );
                }
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn verify_rejects_wrong_public_length() {
                let m = mul_chain::<S>();
                let (publics, witness) = mul_chain_io::<S>();
                let config = test_config::<S>();
                let proof = m
                    .circuit
                    .prove(&config, &publics, &witness)
                    .expect("prover");
                let short = &publics[..1];
                assert_eq!(
                    m.circuit.verify(&config, short, &proof).err(),
                    Some(VerifyError::PublicLength {
                        expected: 2,
                        got: 1
                    })
                );
                let mut long = publics.clone();
                long.push(F::ZERO);
                assert_eq!(
                    m.circuit.verify(&config, &long, &proof).err(),
                    Some(VerifyError::PublicLength {
                        expected: 2,
                        got: 3
                    })
                );
                assert!(m.circuit.verify(&config, &[], &proof).is_err());
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn verify_rejects_other_circuit_proof() {
                let m = mul_chain::<S>();
                let (publics, witness) = mul_chain_io::<S>();
                let config = test_config::<S>();
                let proof = m
                    .circuit
                    .prove(&config, &publics, &witness)
                    .expect("prover");

                // Same shape, another constant: another verifier key.
                let other = mul_chain_with::<S>(6).circuit;
                assert!(other.verify(&config, &publics, &proof).is_err());
                let other_publics = vec![F::from_u64(7), F::from_u64(27)];
                assert!(other.verify(&config, &other_publics, &proof).is_err());

                // Another height.
                let mut b = CircuitBuilder::<S>::new();
                let p = b.public(2);
                let w = b.witness();
                for _ in 0..300 {
                    b.range_byte(w);
                }
                b.assert_eq(p[0], p[1]);
                let taller = b.build();
                assert_eq!(taller.height(), 512);
                assert!(taller.verify(&config, &publics, &proof).is_err());
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn single_instance_terminal_is_zero() {
                let m = mul_chain::<S>();
                let (publics, witness) = mul_chain_io::<S>();
                let config = test_config::<S>();
                let proof = m
                    .circuit
                    .prove(&config, &publics, &witness)
                    .expect("prover");
                assert_eq!(proof.lookup_terminals.len(), 1, "one instance");
                let terminal = proof.lookup_terminals[0]
                    .as_ref()
                    .map(|LookupTerminal(t)| *t)
                    .expect("a lookup terminal");
                assert_eq!(terminal, PrimeCharacteristicRing::ZERO);
            }

            /// Proves `circuit` in zero knowledge; checks that the proof
            /// verifies with the prover's key, with a key derived afresh
            /// from the circuit (R2: the preprocessed commitment's salts are
            /// public), and that a changed public value `tamper` is
            /// rejected.
            fn zk_smoke(circuit: &Circuit<S>, publics: &[F], witness: &[F], tamper: usize) {
                let zk = zk_config("logos-pq/test/core/v1");
                let key = zk.setup_key(circuit).expect("setup");
                let proof = zk
                    .prove_with(circuit, &key, publics, witness, &[])
                    .expect("ZK prover");
                zk.verify_with(circuit, &key.common, publics, &[], &proof)
                    .expect("ZK verifier, the prover's key");
                zk.verify(circuit, publics, &[], &proof)
                    .expect("ZK verifier, a key derived afresh");
                let mut tampered = publics.to_vec();
                tampered[tamper] += F::ONE;
                assert!(matches!(
                    zk.verify(circuit, &tampered, &[], &proof),
                    Err(VerifyError::Rejected(_))
                ));
            }

            /// The ZK smoke test (handover 7): preprocessed columns, the
            /// bus and the hiding PCS together, on the gate part
            /// (`mul_chain`) and on the hash part ([`hash_path`]: periodic
            /// columns, next-row reads, input and output ports, `Link`; on
            /// kb-rpo the second input port), verified with a key derived
            /// afresh.
            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn zk_smoke_preprocessed_and_bus() {
                let m = mul_chain::<S>();
                let (publics, witness) = mul_chain_io::<S>();
                zk_smoke(&m.circuit, &publics, &witness, 1);

                let (circuit, publics, witness) = hash_path::<S>();
                assert_eq!(circuit.hash_schedule().len(), 3);
                assert!(matches!(
                    circuit.lane_binding(0, 0),
                    Some(LaneBinding::Witness(_))
                ));
                assert_eq!(circuit.lane_binding(0, 1), Some(LaneBinding::Port));
                assert_eq!(circuit.lane_binding(1, 0), Some(LaneBinding::Link));
                let trace = circuit.trace(&publics, &witness).expect("trace");
                assert_eq!(circuit.check(&trace, &publics), Ok(()));
                zk_smoke(&circuit, &publics, &witness, publics.len() - 1);
            }

            /// A prepared circuit (built and committed once) proves and
            /// verifies repeatedly with its one key, rejects a changed
            /// public value, and its proofs verify against a key derived
            /// afresh.
            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn prepared_proves_repeatedly() {
                let (publics, witness) = mul_chain_io::<S>();
                let prepared =
                    Prepared::new(mul_chain::<S>().circuit, test_config::<S>()).expect("setup");
                for _ in 0..2 {
                    let proof = prepared.prove(&publics, &witness).expect("prover");
                    prepared.verify(&publics, &proof).expect("verifier");
                    prepared
                        .circuit()
                        .verify(prepared.config(), &publics, &proof)
                        .expect("a fresh key");
                    let mut tampered = publics.clone();
                    tampered[1] += F::ONE;
                    assert!(matches!(
                        prepared.verify(&tampered, &proof),
                        Err(VerifyError::Rejected(_))
                    ));
                }
            }
        }
    };
}

suite_tests!(gl_p2, GlP2, GlZkConfig<GlP2, GlChallenge>);
suite_tests!(kb_p2, KbP2, KbZkConfig<KbP2, KbChallenge>);
suite_tests!(gl_rpo, GlRpo, GlZkConfig<GlRpo, GlChallenge>);
suite_tests!(kb_rpo, KbRpo, KbZkConfig<KbRpo, KbChallenge>);
