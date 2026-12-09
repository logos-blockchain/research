//! Tests of the integer and digest gadgets (spec §2.6 "From field to
//! integer", O1, O5) on the four suites, through `check`.
//!
//! - Canonical decomposition (O1): every canonical element, `p − 1`
//!   included, is accepted with its limbs; `[x] + p` decomposed in place of
//!   `x` (N1b at gadget level: every `x` on KoalaBear, `x < 2^32 − 1` on
//!   Goldilocks) is rejected.
//! - Borrow chains: the bit of `a < c` and `a ≤ c` on random and extreme
//!   64-bit values (Review Focus 4: `2^64 − 1`); a last borrow set to the
//!   field solution of its column (not a bit) is rejected.
//! - Digest order: the per-element bit matches `pq_primitives::digest_lt`
//!   on random pairs and on pairs equal up to each index; the one-hot form
//!   accepts exactly the pairs with `a < c`. N1d (a later deciding index
//!   claimed) and N1a (an element of `next_nf` decomposed as `[nf_e] + p`)
//!   are rejected.
//! - Digest equality and distinctness (O5): every element counts (N5a
//!   pattern); `gate = 1 ⇒ x ≠ y` rejects equal digests and accepts digests
//!   that differ in one element only; `gate = 0` imposes nothing (N5c).
//!
//! Negative tests override hinted wires with adversarial values
//! (`trace_with_overrides`): every later hint follows them, as a cheating
//! prover's would, so the failure is the gadget's constraints, not a stale
//! hint. They assert the exact `CheckError`: the byte bus, or the first
//! failing gate row (the one-hot form's alias: the variant only).
//! Proving tests run in release builds only.

use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use pq_air::AirSuite;
use pq_circuit::gadgets::{self, CANONICAL_LIMBS};
use pq_circuit::{CheckError, Circuit, CircuitBuilder, Wire, test_config};
use pq_primitives::{Digest, GlP2, GlRpo, KbP2, KbRpo, Limbs, digest_lt, limb_layout};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

fn fe<S: AirSuite>(v: u64) -> S::F {
    S::F::from_u64(v)
}

fn order<S: AirSuite>() -> u64 {
    S::F::ORDER_U64
}

fn is_goldilocks<S: AirSuite>() -> bool {
    order::<S>() > 1 << 63
}

/// The multiplication-limb width `m` (16 / 8).
fn m_bits<S: AirSuite>() -> usize {
    gadgets::mul_limb_bits::<S::F>()
}

/// The `n` little-endian `bits`-bit limbs of `v`.
fn limbs_of<S: AirSuite>(v: u128, bits: usize, n: usize) -> Vec<S::F> {
    assert!(
        bits * n == 128 || v >> (bits * n) == 0,
        "{v} fits {n} limbs"
    );
    (0..n)
        .map(|i| fe::<S>(((v >> (bits * i)) & ((1 << bits) - 1)) as u64))
        .collect()
}

fn random_elem<S: AirSuite>(rng: &mut SmallRng) -> S::F {
    fe::<S>(rng.random::<u64>() % order::<S>())
}

fn random_digest<S: AirSuite>(rng: &mut SmallRng) -> Vec<S::F> {
    (0..S::DIGEST_LEN).map(|_| random_elem::<S>(rng)).collect()
}

/// `check` of the trace for `publics`, `witness`, with `overrides`.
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

fn bit<S: AirSuite>(b: bool) -> S::F {
    if b { S::F::ONE } else { S::F::ZERO }
}

/// What `check` reports for a gate constraint failing first on `row`.
fn at(row: usize) -> Result<(), CheckError> {
    Err(CheckError::Constraint { row })
}

/// The last gate row of `circuit` (the binding of its last public value,
/// in most test circuits).
fn last_row<S: AirSuite>(circuit: &Circuit<S>) -> usize {
    circuit.shape().used_gate_rows - 1
}

/// How `[x] + p` decomposed in place of `x` is rejected, `last` the last
/// gate row of the decomposition: by its `hi = 2^32 − 1 ⇒ lo = 0` (resp.
/// `x_3 = 0x7f ⇒ lo24 = 0`) gate when the alias fits the limbs' bound, else
/// (KoalaBear, alias `≥ 2^31`) by the top byte's range check.
fn alias_rejection<S: AirSuite>(x: u64, last: usize) -> Result<(), CheckError> {
    if is_goldilocks::<S>() || x + order::<S>() < 1 << 31 {
        at(last)
    } else {
        Err(CheckError::Byte)
    }
}

// ---------------------------------------------------------------------------
// Canonical decomposition (O1)

/// `limbs = canonical_limbs(x)`, `x` a witness, the limbs bound to the public
/// values.
struct Canon<S: AirSuite> {
    circuit: Circuit<S>,
    limbs: Vec<Wire>,
    /// The last gate row of the decomposition.
    last: usize,
}

fn canon_circuit<S: AirSuite>() -> Canon<S> {
    let mut b = CircuitBuilder::<S>::new();
    let x = b.witness();
    let limbs = gadgets::canonical_limbs(&mut b, x);
    let last = b.num_gate_rows() - 1;
    assert_eq!(limbs.len(), CANONICAL_LIMBS);
    let publics = b.public(limbs.len());
    for (&l, &p) in limbs.iter().zip(&publics) {
        b.assert_eq(l, p);
    }
    Canon {
        circuit: b.build(),
        limbs: limbs.to_vec(),
        last,
    }
}

fn canonical_accepts_p_minus_1<S: AirSuite>() {
    let c = canon_circuit::<S>();
    let (p, m) = (order::<S>(), m_bits::<S>());
    let mut xs = vec![0, 1, p - 1, p - 2, (1 << m) - 1, 1 << m, p >> 1];
    if is_goldilocks::<S>() {
        xs.extend([(1 << 32) - 2, (1 << 32) - 1, 1 << 32, p - (1 << 32), p - 3]);
    } else {
        xs.extend([(1 << 24) - 1, 1 << 24, 0x7eff_ffff, 0x7f00_0000 - 1]);
    }
    let mut rng = SmallRng::seed_from_u64(1);
    xs.extend((0..8).map(|_| random_elem::<S>(&mut rng).as_canonical_u64()));
    for x in xs {
        let limbs = limbs_of::<S>(u128::from(x), m, CANONICAL_LIMBS);
        assert_eq!(
            check_with(&c.circuit, &limbs, &[fe::<S>(x)], &[]),
            Ok(()),
            "x = {x}"
        );
    }
}

/// The elements whose alias `[x] + p` fits the canonical limbs (`4m` bits):
/// on Goldilocks `x < 2^32 − 1`, on KoalaBear every `x` (spec §2.6 O1).
fn aliasable<S: AirSuite>(rng: &mut SmallRng) -> Vec<u64> {
    let p = order::<S>();
    if is_goldilocks::<S>() {
        let mut xs = vec![0, 1, 0xffff, 0x1_0000, (1 << 32) - 2];
        xs.extend((0..4).map(|_| rng.random::<u64>() % ((1 << 32) - 1)));
        xs
    } else {
        // Below `2^31 − p` the alias passes the 31-bit bound and meets the
        // `x_3 = 0x7f ⇒ lo24 = 0` check; above, the top-byte bound.
        let mut xs = vec![0, 1, (1 << 24) - 2, (1 << 24) - 1, 1 << 24, p - 2, p - 1];
        xs.extend((0..4).map(|_| rng.random::<u64>() % p));
        xs
    }
}

/// N1b at gadget level: `[x] + p` decomposed in place of `x`, its limbs in
/// range, every later hint recomputed from them.
fn canonical_rejects_x_plus_p<S: AirSuite>() {
    let c = canon_circuit::<S>();
    let (p, m) = (order::<S>(), m_bits::<S>());
    let mut rng = SmallRng::seed_from_u64(2);
    for x in aliasable::<S>(&mut rng) {
        let alias = u128::from(x) + u128::from(p);
        let limbs = limbs_of::<S>(alias, m, CANONICAL_LIMBS);
        let overrides: Vec<(Wire, S::F)> = c.limbs.iter().copied().zip(limbs.clone()).collect();
        let r = check_with(&c.circuit, &limbs, &[fe::<S>(x)], &overrides);
        assert_eq!(r, alias_rejection::<S>(x, c.last), "x = {x}");
    }
}

// ---------------------------------------------------------------------------
// Borrow chains

/// `a`, `c` witnesses in the encoding limbs of §2.1 (range-checked);
/// publics: the bits `a < c` (`lt_bit`) and `a ≤ c` (`1 − β` of the
/// non-strict chain).
fn chain_circuit<S: AirSuite>() -> Circuit<S> {
    let (l, bits) = limb_layout::<S::F>();
    let bits = bits as usize;
    let mut b = CircuitBuilder::<S>::new();
    let a: Vec<Wire> = (0..l).map(|_| b.witness()).collect();
    let c: Vec<Wire> = (0..l).map(|_| b.witness()).collect();
    let a = gadgets::range_limbs(&mut b, &a, bits);
    let c = gadgets::range_limbs(&mut b, &c, bits);
    let lt = gadgets::lt_bit(&mut b, &a, &c);
    let beta_le = gadgets::borrow_chain(&mut b, &a, &c, false);
    let le = b.lin(&[(S::F::NEG_ONE, beta_le)], S::F::ONE);
    let publics = b.public(2);
    b.assert_eq(lt, publics[0]);
    b.assert_eq(le, publics[1]);
    b.build()
}

/// `assert_lt(a, c)` (`strict`) or `assert_le(a, c)` on encoding limbs.
fn assert_chain_circuit<S: AirSuite>(strict: bool) -> Circuit<S> {
    let (l, bits) = limb_layout::<S::F>();
    let bits = bits as usize;
    let mut b = CircuitBuilder::<S>::new();
    let a: Vec<Wire> = (0..l).map(|_| b.witness()).collect();
    let c: Vec<Wire> = (0..l).map(|_| b.witness()).collect();
    let a = gadgets::range_limbs(&mut b, &a, bits);
    let c = gadgets::range_limbs(&mut b, &c, bits);
    if strict {
        gadgets::assert_lt(&mut b, &a, &c);
    } else {
        gadgets::assert_le(&mut b, &a, &c);
    }
    b.build()
}

fn chain_witness<S: AirSuite>(a: u64, c: u64) -> Vec<S::F> {
    let mut w = Limbs::<S::F>::from_u64(a).0;
    w.extend(Limbs::<S::F>::from_u64(c).0);
    w
}

/// Review Focus 4: the extremes, carries across every limb boundary.
fn chain_pairs(rng: &mut SmallRng) -> Vec<(u64, u64)> {
    let max = u64::MAX;
    let mut pairs = vec![
        (0, 0),
        (max, max),
        (max - 1, max),
        (max, max - 1),
        (0, max),
        (max, 0),
        (0, 1),
        (1, 0),
        ((1 << 32) - 1, 1 << 32),
        (1 << 32, (1 << 32) - 1),
        ((1 << 16) - 1, 1 << 16),
        (1 << 48, (1 << 48) - 1),
    ];
    for _ in 0..16 {
        let (a, c) = (rng.random::<u64>(), rng.random::<u64>());
        pairs.extend([(a, c), (a, a), (a, a.wrapping_add(1))]);
    }
    pairs
}

fn borrow_chain_exact<S: AirSuite>() {
    let bits = chain_circuit::<S>();
    let lt = assert_chain_circuit::<S>(true);
    let le = assert_chain_circuit::<S>(false);
    let mut rng = SmallRng::seed_from_u64(3);
    for (a, c) in chain_pairs(&mut rng) {
        let w = chain_witness::<S>(a, c);
        let publics = [bit::<S>(a < c), bit::<S>(a <= c)];
        assert_eq!(check_with(&bits, &publics, &w, &[]), Ok(()), "{a} {c}");
        for i in 0..2 {
            let mut wrong = publics;
            wrong[i] = S::F::ONE - wrong[i];
            assert_eq!(
                check_with(&bits, &wrong, &w, &[]),
                at(last_row(&bits) - 1 + i),
                "{a} {c} {i}"
            );
        }
        // A false comparison: the last column (borrow 0) fails.
        let expect = |holds: bool, circuit| if holds { Ok(()) } else { at(last_row(circuit)) };
        assert_eq!(
            check_with(&lt, &[], &w, &[]),
            expect(a < c, &lt),
            "{a} < {c}"
        );
        assert_eq!(
            check_with(&le, &[], &w, &[]),
            expect(a <= c, &le),
            "{a} <= {c}"
        );
    }
}

/// A last borrow set to the field solution of its column (difference limb
/// `0`, in range): `c_top − a_top − β_prev + 2^b · f = 0` with
/// `f ∉ {0, 1}`. Every column equation and range check holds; only the
/// borrow's bit constraint rejects it.
fn borrow_chain_field_borrow_rejected<S: AirSuite>() {
    let (l, bits) = limb_layout::<S::F>();
    let bits = bits as usize;
    let mut b = CircuitBuilder::<S>::new();
    let a: Vec<Wire> = (0..l).map(|_| b.witness()).collect();
    let c: Vec<Wire> = (0..l).map(|_| b.witness()).collect();
    let a = gadgets::range_limbs(&mut b, &a, bits);
    let c = gadgets::range_limbs(&mut b, &c, bits);
    let beta = gadgets::borrow_chain(&mut b, &a, &c, true);
    let circuit = b.build();

    let mut rng = SmallRng::seed_from_u64(4);
    let low = (l - 1) * bits;
    for _ in 0..8 {
        let (x, y) = (rng.random::<u64>(), rng.random::<u64>());
        let (av, cv) = (x.max(y), x.min(y));
        if (av >> low) <= (cv >> low) + 1 {
            continue;
        }
        let w = chain_witness::<S>(av, cv);
        assert_eq!(check_with(&circuit, &[], &w, &[]), Ok(()));
        // The honest borrow out of the low limbs of `c − a − 1`.
        let mask = (1u64 << low) - 1;
        let beta_prev = u64::from((cv & mask) < (av & mask) + 1);
        let top = (av >> low) + beta_prev - (cv >> low);
        let f = fe::<S>(top) * fe::<S>(1 << bits).inverse();
        assert!(f != S::F::ZERO && f != S::F::ONE);
        let column =
            fe::<S>(cv >> low) - fe::<S>(av >> low) - fe::<S>(beta_prev) + fe::<S>(1 << bits) * f;
        assert_eq!(column, S::F::ZERO, "the column holds with d = 0");
        assert!(matches!(
            check_with(&circuit, &[], &w, &[(beta, f)]),
            Err(CheckError::Constraint { .. })
        ));
    }
}

/// A difference limb out of range: `a > c` with the last column's
/// difference set to the (negative) field value that makes the column hold
/// with last borrow 0, in its low byte. Every equation holds; only the byte
/// range check rejects it. For `assert_lt` (last borrow the constant 0) and
/// for `borrow_chain` (last borrow overridden to 0).
fn borrow_chain_diff_out_of_range_rejected<S: AirSuite>() {
    let (l, bits) = limb_layout::<S::F>();
    let bits = bits as usize;
    let build = |asserted: bool| {
        let mut b = CircuitBuilder::<S>::new();
        let a: Vec<Wire> = (0..l).map(|_| b.witness()).collect();
        let c: Vec<Wire> = (0..l).map(|_| b.witness()).collect();
        let a = gadgets::range_limbs(&mut b, &a, bits);
        let c = gadgets::range_limbs(&mut b, &c, bits);
        let wires = if asserted {
            gadgets::assert_lt(&mut b, &a, &c)
        } else {
            gadgets::borrow_chain_wires(&mut b, &a, &c, true)
        };
        (b.build(), wires)
    };
    let mut rng = SmallRng::seed_from_u64(11);
    let low = (l - 1) * bits;
    let mask = (1u64 << low) - 1;
    for asserted in [true, false] {
        let (circuit, wires) = build(asserted);
        assert_eq!(wires.diffs.len(), l);
        assert_eq!(wires.borrows.len(), if asserted { l - 1 } else { l });
        for _ in 0..8 {
            let (x, y) = (rng.random::<u64>(), rng.random::<u64>());
            let (av, cv) = (x.max(y), x.min(y));
            let w = chain_witness::<S>(av, cv);
            // `a ≥ c` honestly: `assert_lt` fails on its last column (last
            // borrow the constant 0), the circuit's last gate row;
            // `borrow_chain` outputs the borrow and holds.
            let expected = if asserted {
                at(last_row(&circuit))
            } else {
                Ok(())
            };
            assert_eq!(check_with(&circuit, &[], &w, &[]), expected);
            let beta_prev = u64::from((cv & mask) < (av & mask) + 1);
            let diff = fe::<S>(cv >> low) - fe::<S>(av >> low) - fe::<S>(beta_prev);
            let last = &wires.diffs[l - 1];
            let mut overrides: Vec<(Wire, S::F)> = last
                .iter()
                .enumerate()
                .map(|(i, &byte)| (byte, if i == 0 { diff } else { S::F::ZERO }))
                .collect();
            if !asserted {
                overrides.push((wires.borrows[l - 1], S::F::ZERO));
            }
            if diff == S::F::ZERO {
                continue;
            }
            assert_eq!(
                check_with(&circuit, &[], &w, &overrides),
                Err(CheckError::Byte),
                "{av} < {cv}"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Digest order

/// The per-element bit (bound to the public value) and the one-hot
/// assertion, on the same `a`, `c` witnesses.
struct DigestOrder<S: AirSuite> {
    bit: Circuit<S>,
    assert: Circuit<S>,
    wires: gadgets::OneHotLt,
}

fn digest_order<S: AirSuite>() -> DigestOrder<S> {
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let a: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let c: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let lt = gadgets::digest_lt_bit(&mut b, &a, &c);
    let p = b.public(1)[0];
    b.assert_eq(lt, p);
    let bit = b.build();

    let mut b = CircuitBuilder::<S>::new();
    let a: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let c: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let wires = gadgets::assert_digest_lt(&mut b, &a, &c);
    assert_eq!(wires.selector.len(), d);
    DigestOrder {
        bit,
        assert: b.build(),
        wires,
    }
}

/// A pair of digests' elements.
type Pair<F> = (Vec<F>, Vec<F>);

/// Random pairs; pairs equal up to index `i` and differing there (both
/// ways), for every `i`; equal pairs; and the extremes `0`, `p − 1`.
fn digest_pairs<S: AirSuite>(rng: &mut SmallRng) -> Vec<Pair<S::F>> {
    let d = S::DIGEST_LEN;
    let mut pairs = Vec::new();
    for _ in 0..4 {
        pairs.push((random_digest::<S>(rng), random_digest::<S>(rng)));
    }
    for i in 0..d {
        for extreme in [false, true] {
            let a = random_digest::<S>(rng);
            let mut c = random_digest::<S>(rng);
            c[..i].copy_from_slice(&a[..i]);
            if extreme {
                c[i] = S::F::NEG_ONE;
            }
            if c[i] == a[i] {
                c[i] += S::F::ONE;
            }
            pairs.push((a.clone(), c.clone()));
            pairs.push((c, a));
        }
    }
    let a = random_digest::<S>(rng);
    pairs.push((a.clone(), a));
    pairs.push((vec![S::F::ZERO; d], vec![S::F::ZERO; d]));
    pairs.push((vec![S::F::NEG_ONE; d], vec![S::F::NEG_ONE; d]));
    let mut top = vec![S::F::ZERO; d];
    top[d - 1] = S::F::NEG_ONE;
    pairs.push((vec![S::F::ZERO; d], top.clone()));
    pairs.push((top, vec![S::F::ZERO; d]));
    pairs
}

fn digest_lt_matches_native<S: AirSuite>() {
    let order = digest_order::<S>();
    let mut rng = SmallRng::seed_from_u64(5);
    for (a, c) in digest_pairs::<S>(&mut rng) {
        let native = digest_lt(&Digest(a.clone()), &Digest(c.clone()));
        let w: Vec<S::F> = a.iter().chain(&c).copied().collect();
        assert_eq!(
            check_with(&order.bit, &[bit::<S>(native)], &w, &[]),
            Ok(()),
            "{a:?} < {c:?}"
        );
        assert_eq!(
            check_with(&order.bit, &[bit::<S>(!native)], &w, &[]),
            at(last_row(&order.bit))
        );
        // A false comparison: the chain's last column (borrow 0) fails.
        let expected = if native {
            Ok(())
        } else {
            at(last_row(&order.assert))
        };
        assert_eq!(
            check_with(&order.assert, &[], &w, &[]),
            expected,
            "{a:?} < {c:?}"
        );
    }
}

/// N1d: `[a_0] > [c_0]`, `[a_1] < [c_1]`, the deciding index claimed to be
/// 1 (the one-hot selector overridden): `a < c` is rejected, and the bit is
/// 0.
fn digest_lt_later_index_rejected<S: AirSuite>() {
    let order = digest_order::<S>();
    let d = S::DIGEST_LEN;
    let mut rng = SmallRng::seed_from_u64(6);
    let mut a = random_digest::<S>(&mut rng);
    let mut c = random_digest::<S>(&mut rng);
    (a[0], c[0]) = (fe::<S>(7), fe::<S>(5));
    (a[1], c[1]) = (fe::<S>(2), fe::<S>(9));
    assert!(!digest_lt(&Digest(a.clone()), &Digest(c.clone())));
    let w: Vec<S::F> = a.iter().chain(&c).copied().collect();
    assert_eq!(check_with(&order.bit, &[S::F::ZERO], &w, &[]), Ok(()));
    assert_eq!(
        check_with(&order.bit, &[S::F::ONE], &w, &[]),
        at(last_row(&order.bit))
    );

    assert_eq!(
        check_with(&order.assert, &[], &w, &[]),
        at(last_row(&order.assert))
    );
    let one_hot: Vec<(Wire, S::F)> = (0..d)
        .map(|i| (order.wires.selector[i], bit::<S>(i == 1)))
        .collect();
    assert!(matches!(
        check_with(&order.assert, &[], &w, &one_hot),
        Err(CheckError::Constraint { .. })
    ));
}

/// A selector that is not one-hot, for `a > c` (the one-hot form's bit and
/// sum constraints): (1) non-bit `s = (1, x, −x, 0, …)` with
/// `a = (7, 3, 10, …)`, `c = (5, 3, 4, …)` and `x = 1/2`, so that every
/// `pre_i·(a_i − c_i)` vanishes and `C = A + 1`; (2) two ones,
/// `s = (0, 1, 1, 0, …)` with `a = (k, p − 1, 1, …)`, `c = (k, p − 1, 0, …)`,
/// so that `A = (p − 1) + 1 = 0 < C = p − 1` in the field. Both satisfy
/// every other constraint; both are rejected.
fn digest_lt_selector_not_one_hot<S: AirSuite>() {
    let order = digest_order::<S>();
    let d = S::DIGEST_LEN;
    let mut rng = SmallRng::seed_from_u64(12);
    let attack = |a: Vec<S::F>, c: Vec<S::F>, s: Vec<S::F>| {
        assert!(!digest_lt(&Digest(a.clone()), &Digest(c.clone())));
        let sel_a: S::F = s.iter().zip(&a).map(|(x, y)| *x * *y).sum();
        let sel_c: S::F = s.iter().zip(&c).map(|(x, y)| *x * *y).sum();
        assert!(sel_a.as_canonical_u64() < sel_c.as_canonical_u64());
        for i in 0..d - 1 {
            let pre: S::F = s[i + 1..].iter().copied().sum();
            assert_eq!(pre * (a[i] - c[i]), S::F::ZERO);
        }
        let w: Vec<S::F> = a.iter().chain(&c).copied().collect();
        let overrides: Vec<(Wire, S::F)> = order.wires.selector.iter().copied().zip(s).collect();
        assert!(matches!(
            check_with(&order.assert, &[], &w, &overrides),
            Err(CheckError::Constraint { .. })
        ));
    };

    let rest = random_digest::<S>(&mut rng);
    let mut a = rest.clone();
    let mut c = rest.clone();
    (a[0], a[1], a[2]) = (fe::<S>(7), fe::<S>(3), fe::<S>(10));
    (c[0], c[1], c[2]) = (fe::<S>(5), fe::<S>(3), fe::<S>(4));
    let x = fe::<S>(2).inverse();
    let mut s = vec![S::F::ZERO; d];
    (s[0], s[1], s[2]) = (S::F::ONE, x, -x);
    attack(a, c, s);

    let mut a = rest.clone();
    let mut c = rest;
    (a[1], a[2]) = (S::F::NEG_ONE, S::F::ONE);
    (c[0], c[1], c[2]) = (a[0], S::F::NEG_ONE, S::F::ZERO);
    let mut s = vec![S::F::ZERO; d];
    (s[1], s[2]) = (S::F::ONE, S::F::ONE);
    attack(a, c, s);
}

/// N1a at gadget level: the low leaf `(low_nf, nf)` of a spent `nf`, so
/// `next_nf = nf`, and `nf < next_nf` required (P5 with `next_nf ≠ 0`).
/// One element `e` of `next_nf` is decomposed as `[nf_e] + p` (its limbs
/// overridden, every later hint recomputed): then `[nf_e] < [next_nf_e]`
/// holds on the limbs, and only the canonical check rejects it. For each
/// element, in both forms.
fn next_nf_alias_rejected<S: AirSuite>() {
    let d = S::DIGEST_LEN;
    let (p, m) = (order::<S>(), m_bits::<S>());

    // Per-element form, on canonical limbs taken by the caller.
    let mut b = CircuitBuilder::<S>::new();
    let nf: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let next: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let nf_limbs = gadgets::canonical_digest(&mut b, &nf);
    let mut next_last = Vec::with_capacity(d);
    let next_limbs: gadgets::CanonicalDigest = next
        .iter()
        .map(|&x| {
            let limbs = gadgets::canonical_limbs(&mut b, x);
            next_last.push(b.num_gate_rows() - 1);
            limbs
        })
        .collect();
    let lt = gadgets::digest_lt_bit_canonical(&mut b, &nf_limbs, &next_limbs);
    let one = b.constant(S::F::ONE);
    b.assert_eq(lt, one);
    let per_element = b.build();

    let order = digest_order::<S>();
    let mut rng = SmallRng::seed_from_u64(7);
    let candidates = aliasable::<S>(&mut rng);
    for e in 0..d {
        for &x in &candidates {
            let mut nf_v = random_digest::<S>(&mut rng);
            nf_v[e] = fe::<S>(x);
            let w: Vec<S::F> = nf_v.iter().chain(&nf_v).copied().collect();
            let alias = limbs_of::<S>(u128::from(x) + u128::from(p), m, CANONICAL_LIMBS);

            // Honest limbs: `nf < next_nf` is false, the bit 0.
            assert_eq!(
                check_with(&per_element, &[], &w, &[]),
                at(last_row(&per_element))
            );
            let overrides: Vec<(Wire, S::F)> =
                next_limbs[e].iter().copied().zip(alias.clone()).collect();
            let r = check_with(&per_element, &[], &w, &overrides);
            let expected = alias_rejection::<S>(x, next_last[e]);
            assert_eq!(r, expected, "per element, e = {e}, x = {x}");

            let mut overrides: Vec<(Wire, S::F)> = (0..d)
                .map(|i| (order.wires.selector[i], bit::<S>(i == e)))
                .collect();
            overrides.extend(order.wires.c_limbs.iter().copied().zip(alias));
            let r = check_with(&order.assert, &[], &w, &overrides);
            // The selected `C`'s decomposition (rows not recorded).
            match alias_rejection::<S>(x, 0) {
                Err(CheckError::Byte) => assert_eq!(r, Err(CheckError::Byte)),
                _ => assert!(
                    matches!(r, Err(CheckError::Constraint { .. })),
                    "one-hot, e = {e}, x = {x}: {r:?}"
                ),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Digest equality and distinctness (O5)

fn digest_eq_bit_full_width<S: AirSuite>() {
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let x: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let y: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let eq = gadgets::digest_eq_bit(&mut b, &x, &y);
    let zero = gadgets::digest_is_zero_bit(&mut b, &x);
    let publics = b.public(2);
    b.assert_eq(eq, publics[0]);
    b.assert_eq(zero, publics[1]);
    let bits = b.build();

    let mut b = CircuitBuilder::<S>::new();
    let x: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let y: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    gadgets::assert_digest_eq(&mut b, &x, &y);
    let asserted = b.build();

    let mut rng = SmallRng::seed_from_u64(8);
    let base = random_digest::<S>(&mut rng);
    let zero_d = vec![S::F::ZERO; d];
    let mut cases = vec![(base.clone(), base.clone()), (zero_d.clone(), zero_d)];
    for i in [0, d - 1] {
        let mut other = base.clone();
        other[i] += S::F::ONE;
        cases.push((base.clone(), other));
        let mut almost_zero = vec![S::F::ZERO; d];
        almost_zero[i] = S::F::ONE;
        cases.push((almost_zero, vec![S::F::ZERO; d]));
    }
    for (xv, yv) in cases {
        let w: Vec<S::F> = xv.iter().chain(&yv).copied().collect();
        let (eq, zero) = (xv == yv, xv.iter().all(|e| *e == S::F::ZERO));
        let publics = [bit::<S>(eq), bit::<S>(zero)];
        assert_eq!(
            check_with(&bits, &publics, &w, &[]),
            Ok(()),
            "{xv:?} {yv:?}"
        );
        for i in 0..2 {
            let mut wrong = publics;
            wrong[i] = S::F::ONE - wrong[i];
            assert_eq!(
                check_with(&bits, &wrong, &w, &[]),
                at(last_row(&bits) - 1 + i)
            );
        }
        // Unequal: the first differing element's equality fails.
        let expected = match xv.iter().zip(&yv).position(|(u, v)| u != v) {
            None => Ok(()),
            Some(i) => at(i),
        };
        assert_eq!(check_with(&asserted, &[], &w, &[]), expected);
    }
}

/// `eq_bit` with the hinted bit and inverse overridden: the bit claimed 1
/// on distinct values (inverse 0, so `δ·inv = 1 − eq` holds) and 0 on
/// equal ones (any inverse).
fn eq_bit_adversarial<S: AirSuite>() {
    let mut b = CircuitBuilder::<S>::new();
    let x = b.witness();
    let y = b.witness();
    let (eq, inv) = gadgets::eq_bit_wires(&mut b, x, y);
    // The gadget's two constraints, `δ·inv = 1 − eq` and `δ·eq = 0`, are
    // its last two rows.
    let rows = [b.num_gate_rows() - 2, b.num_gate_rows() - 1];
    let k = b.constant(fe::<S>(42));
    let (eq_k, inv_k) = gadgets::eq_bit_wires(&mut b, x, k);
    let rows_k = [b.num_gate_rows() - 2, b.num_gate_rows() - 1];
    let publics = b.public(2);
    b.assert_eq(eq, publics[0]);
    b.assert_eq(eq_k, publics[1]);
    let circuit = b.build();
    for (xv, yv) in [(42, 42), (42, 43), (0, 0), (0, order::<S>() - 1)] {
        let w = [fe::<S>(xv), fe::<S>(yv)];
        let publics = [bit::<S>(xv == yv), bit::<S>(xv == 42)];
        assert_eq!(check_with(&circuit, &publics, &w, &[]), Ok(()));
        // Equal values claimed unequal: `δ·inv = 1 − eq` is `0 = 1`. Unequal
        // values claimed equal: `δ·inv = 0` fails for `inv = 1`, else
        // `δ·eq = 0` does.
        let failing = |rows: [usize; 2], equal: bool, inv_value: S::F| {
            at(rows[usize::from(!equal && inv_value == S::F::ZERO)])
        };
        for inv_value in [S::F::ZERO, S::F::ONE] {
            let flipped = [S::F::ONE - publics[0], publics[1]];
            let overrides = [(eq, flipped[0]), (inv, inv_value)];
            assert_eq!(
                check_with(&circuit, &flipped, &w, &overrides),
                failing(rows, xv == yv, inv_value)
            );
            let flipped = [publics[0], S::F::ONE - publics[1]];
            let overrides = [(eq_k, flipped[1]), (inv_k, inv_value)];
            assert_eq!(
                check_with(&circuit, &flipped, &w, &overrides),
                failing(rows_k, xv == 42, inv_value)
            );
        }
    }
}

fn distinct_when<S: AirSuite>() {
    let d = S::DIGEST_LEN;
    let mut b = CircuitBuilder::<S>::new();
    let gate = b.witness();
    b.assert_bool(gate);
    let x: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let y: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let wires = gadgets::assert_distinct_when(&mut b, gate, &x, &y);
    assert_eq!(wires.selector.len(), d);
    let circuit = b.build();
    // Its last gate, `z·inv = gate`, the circuit's last row.
    let rejected = at(last_row(&circuit));

    let mut rng = SmallRng::seed_from_u64(9);
    let base = random_digest::<S>(&mut rng);
    let witness = |g: bool, yv: &[S::F]| -> Vec<S::F> {
        let mut w = vec![bit::<S>(g)];
        w.extend(&base);
        w.extend(yv);
        w
    };
    // Equal, gate 1: rejected, whatever selector and inverse the prover
    // supplies.
    assert_eq!(
        check_with(&circuit, &[], &witness(true, &base), &[]),
        rejected
    );
    for e in 0..d {
        let mut overrides: Vec<(Wire, S::F)> = (0..d)
            .map(|i| (wires.selector[i], bit::<S>(i == e)))
            .collect();
        overrides.push((wires.inv, S::F::ONE));
        assert_eq!(
            check_with(&circuit, &[], &witness(true, &base), &overrides),
            rejected
        );
    }
    let all_ones: Vec<(Wire, S::F)> = wires
        .selector
        .iter()
        .map(|&s| (s, S::F::ONE))
        .chain([(wires.inv, fe::<S>(3))])
        .collect();
    assert_eq!(
        check_with(&circuit, &[], &witness(true, &base), &all_ones),
        rejected
    );
    // Differing in one element only (the first, the last): accepted.
    for i in [0, d - 1] {
        let mut other = base.clone();
        other[i] += S::F::ONE;
        assert_eq!(
            check_with(&circuit, &[], &witness(true, &other), &[]),
            Ok(())
        );
        assert_eq!(
            check_with(&circuit, &[], &witness(false, &other), &[]),
            Ok(())
        );
    }
    // Gate 0: nothing imposed.
    assert_eq!(
        check_with(&circuit, &[], &witness(false, &base), &[]),
        Ok(())
    );
}

// ---------------------------------------------------------------------------
// Limbs, signed ranges, selection

fn split_exact<S: AirSuite>() {
    let m = m_bits::<S>();
    let (_, bits) = limb_layout::<S::F>();
    let bits = bits as usize;
    let widths = vec![m; bits / m];
    let mut b = CircuitBuilder::<S>::new();
    let w = b.witness();
    let parts = gadgets::split(&mut b, w, &widths);
    let publics = b.public(parts.len());
    for (&x, &p) in parts.iter().zip(&publics) {
        b.assert_eq(x, p);
    }
    let circuit = b.build();
    let max = (1u64 << bits) - 1;
    for v in [0, 1, max, max - 1, 1 << m, (1 << m) - 1, 0x1234 & max] {
        let ps = limbs_of::<S>(u128::from(v), m, widths.len());
        assert_eq!(check_with(&circuit, &ps, &[fe::<S>(v)], &[]), Ok(()), "{v}");
    }
    // Out of the container: no split (the parts' sum, the row before the
    // public bindings, fails).
    let n = widths.len();
    assert_eq!(
        check_with(&circuit, &vec![S::F::ZERO; n], &[fe::<S>(max + 1)], &[]),
        at(last_row(&circuit) - n)
    );
    // An alternative split of `v = 2^m + 5`: `(2^m + 5, 0)`, its sum right,
    // its first part out of range.
    let v = (1 << m) + 5;
    let mut alt = vec![S::F::ZERO; widths.len()];
    alt[0] = fe::<S>(v);
    let overrides: Vec<(Wire, S::F)> = parts.iter().copied().zip(alt.clone()).collect();
    // Its range check: the bytes' sum (Goldilocks, row 0) or the byte bus
    // (KoalaBear: the part is its own byte).
    let expected = if is_goldilocks::<S>() {
        at(0)
    } else {
        Err(CheckError::Byte)
    };
    assert_eq!(
        check_with(&circuit, &alt, &[fe::<S>(v)], &overrides),
        expected
    );
}

fn range_signed_bounds<S: AirSuite>() {
    let mut b = CircuitBuilder::<S>::new();
    let c = b.witness();
    gadgets::range_signed(&mut b, c, -8, 7);
    let circuit = b.build();
    let signed = |v: i64| {
        if v >= 0 {
            fe::<S>(v as u64)
        } else {
            -fe::<S>(v.unsigned_abs())
        }
    };
    for v in -8..=7 {
        assert_eq!(check_with(&circuit, &[], &[signed(v)], &[]), Ok(()), "{v}");
    }
    for v in [8, -9, 100, -100, i64::from(i32::MAX)] {
        assert_eq!(
            check_with(&circuit, &[], &[signed(v)], &[]),
            Err(CheckError::Byte),
            "{v}"
        );
    }
}

fn select_and_range_limbs<S: AirSuite>() {
    let mut b = CircuitBuilder::<S>::new();
    let s = b.witness();
    b.assert_bool(s);
    let x = b.witness();
    let y = b.witness();
    let out = gadgets::select(&mut b, s, x, y);
    gadgets::range_limbs(&mut b, &[x, y], 12);
    let p = b.public(1)[0];
    b.assert_eq(out, p);
    let circuit = b.build();
    let (x, y) = (fe::<S>(4000), fe::<S>(17));
    assert_eq!(check_with(&circuit, &[x], &[S::F::ONE, x, y], &[]), Ok(()));
    assert_eq!(check_with(&circuit, &[y], &[S::F::ZERO, x, y], &[]), Ok(()));
    assert_eq!(
        check_with(&circuit, &[y], &[S::F::ONE, x, y], &[]),
        at(last_row(&circuit))
    );
    assert_eq!(
        check_with(&circuit, &[x], &[S::F::ONE, x, fe::<S>(1 << 12)], &[]),
        Err(CheckError::Byte)
    );
}

// ---------------------------------------------------------------------------
// Costs

/// Limbs taken as ranged, unchecked: the gate counts of the comparisons
/// alone.
fn ranged(limbs: &[Wire], bits: usize) -> gadgets::RangedLimbs {
    gadgets::RangedLimbs::assume_ranged(limbs, bits)
}

/// The gate rows of `f` alone, in a builder with `n` witnesses.
fn rows<S: AirSuite>(n: usize, f: impl FnOnce(&mut CircuitBuilder<S>, &[Wire])) -> usize {
    let mut b = CircuitBuilder::<S>::new();
    let w: Vec<Wire> = (0..n).map(|_| b.witness()).collect();
    f(&mut b, &w);
    b.build().shape().used_gate_rows
}

/// Gate rows per gadget (printed with `--nocapture`; the costs of Task 9).
fn gate_counts<S: AirSuite>() {
    let d = S::DIGEST_LEN;
    let m = m_bits::<S>();
    let (l, bits) = limb_layout::<S::F>();
    let bits = bits as usize;
    let k = CANONICAL_LIMBS;
    let counts = [
        (
            "range_limbs(L, b)",
            rows::<S>(l, |b, w| {
                gadgets::range_limbs(b, w, bits);
            }),
        ),
        (
            "split(b -> m)",
            rows::<S>(1, |b, w| {
                gadgets::split(b, w[0], &vec![m; bits / m]);
            }),
        ),
        (
            "range_signed(-8, 7)",
            rows::<S>(1, |b, w| gadgets::range_signed(b, w[0], -8, 7)),
        ),
        (
            "canonical_limbs",
            rows::<S>(1, |b, w| {
                gadgets::canonical_limbs(b, w[0]);
            }),
        ),
        (
            "borrow_chain(4 x m)",
            rows::<S>(2 * k, |b, w| {
                let (x, y) = (ranged(&w[..k], m), ranged(&w[k..], m));
                gadgets::borrow_chain(b, &x, &y, true);
            }),
        ),
        (
            "assert_lt(4 x m)",
            rows::<S>(2 * k, |b, w| {
                gadgets::assert_lt(b, &ranged(&w[..k], m), &ranged(&w[k..], m));
            }),
        ),
        (
            "borrow_chain(L x b)",
            rows::<S>(2 * l, |b, w| {
                let (x, y) = (ranged(&w[..l], bits), ranged(&w[l..], bits));
                gadgets::borrow_chain(b, &x, &y, true);
            }),
        ),
        (
            "eq_bit",
            rows::<S>(2, |b, w| {
                gadgets::eq_bit(b, w[0], w[1]);
            }),
        ),
        (
            "eq_bit(x, constant)",
            rows::<S>(1, |b, w| {
                let k = b.constant(S::F::ONE);
                gadgets::eq_bit(b, w[0], k);
            }),
        ),
        (
            "select",
            rows::<S>(3, |b, w| {
                gadgets::select(b, w[0], w[1], w[2]);
            }),
        ),
        (
            "digest_eq_bit",
            rows::<S>(2 * d, |b, w| {
                gadgets::digest_eq_bit(b, &w[..d], &w[d..]);
            }),
        ),
        (
            "assert_digest_eq",
            rows::<S>(2 * d, |b, w| gadgets::assert_digest_eq(b, &w[..d], &w[d..])),
        ),
        (
            "digest_is_zero_bit",
            rows::<S>(d, |b, w| {
                gadgets::digest_is_zero_bit(b, w);
            }),
        ),
        (
            "canonical_digest",
            rows::<S>(d, |b, w| {
                gadgets::canonical_digest(b, w);
            }),
        ),
        (
            "digest_lt_bit",
            rows::<S>(2 * d, |b, w| {
                gadgets::digest_lt_bit(b, &w[..d], &w[d..]);
            }),
        ),
        ("digest_lt_bit_canonical", {
            let all = rows::<S>(2 * d, |b, w| {
                let la = gadgets::canonical_digest(b, &w[..d]);
                let lc = gadgets::canonical_digest(b, &w[d..]);
                gadgets::digest_lt_bit_canonical(b, &la, &lc);
            });
            all - 2 * rows::<S>(d, |b, w| {
                gadgets::canonical_digest(b, w);
            })
        }),
        (
            "assert_digest_lt",
            rows::<S>(2 * d, |b, w| {
                gadgets::assert_digest_lt(b, &w[..d], &w[d..]);
            }),
        ),
        (
            "assert_distinct_when",
            rows::<S>(2 * d + 1, |b, w| {
                gadgets::assert_distinct_when(b, w[0], &w[1..=d], &w[d + 1..]);
            }),
        ),
    ];
    for (name, n) in counts {
        println!("{:<8} {name:<26} {n}", <S as pq_primitives::Suite>::NAME);
    }
}

// ---------------------------------------------------------------------------
// Proving (release builds)

/// Every gadget in one circuit, proven and verified: the constraint degree
/// stays at most 3.
fn gadgets_circuit<S: AirSuite>() -> (Circuit<S>, Vec<S::F>, Vec<S::F>) {
    let d = S::DIGEST_LEN;
    let (l, bits) = limb_layout::<S::F>();
    let bits = bits as usize;
    let mut b = CircuitBuilder::<S>::new();
    let a: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let c: Vec<Wire> = (0..d).map(|_| b.witness()).collect();
    let lt = gadgets::digest_lt_bit(&mut b, &a, &c);
    gadgets::assert_digest_lt(&mut b, &a, &c);
    let one = b.constant(S::F::ONE);
    gadgets::assert_distinct_when(&mut b, one, &a, &c);
    let eq = gadgets::digest_eq_bit(&mut b, &a, &c);
    let x: Vec<Wire> = (0..l).map(|_| b.witness()).collect();
    let y: Vec<Wire> = (0..l).map(|_| b.witness()).collect();
    let x = gadgets::range_limbs(&mut b, &x, bits);
    let y = gadgets::range_limbs(&mut b, &y, bits);
    gadgets::assert_le(&mut b, &x, &y);
    let s = gadgets::select(&mut b, lt, x[0], y[0]);
    let publics = b.public(3);
    b.assert_eq(lt, publics[0]);
    b.assert_eq(eq, publics[1]);
    b.assert_eq(s, publics[2]);
    let circuit = b.build();

    let mut rng = SmallRng::seed_from_u64(10);
    let av = random_digest::<S>(&mut rng);
    let mut cv = av.clone();
    cv[d - 1] = S::F::NEG_ONE;
    if av[d - 1] == S::F::NEG_ONE {
        cv[d - 1] = S::F::ZERO;
    }
    let native = digest_lt(&Digest(av.clone()), &Digest(cv.clone()));
    let (av, cv) = if native { (av, cv) } else { (cv, av) };
    let mut witness: Vec<S::F> = av.iter().chain(&cv).copied().collect();
    witness.extend(chain_witness::<S>(u64::MAX - 1, u64::MAX));
    let x0 = Limbs::<S::F>::from_u64(u64::MAX - 1).0[0];
    let publics = vec![S::F::ONE, S::F::ZERO, x0];
    (circuit, publics, witness)
}

fn gadgets_degree<S: AirSuite>() {
    let (circuit, publics, witness) = gadgets_circuit::<S>();
    assert_eq!(circuit.max_constraint_degree(), 3);
    assert_eq!(check_with(&circuit, &publics, &witness, &[]), Ok(()));
}

macro_rules! suite_tests {
    ($module:ident, $suite:ty) => {
        mod $module {
            use super::*;

            type S = $suite;

            #[test]
            fn canonical_accepts_p_minus_1() {
                super::canonical_accepts_p_minus_1::<S>();
            }

            #[test]
            fn canonical_rejects_x_plus_p() {
                super::canonical_rejects_x_plus_p::<S>();
            }

            #[test]
            fn borrow_chain_exact() {
                super::borrow_chain_exact::<S>();
            }

            #[test]
            fn borrow_chain_field_borrow_rejected() {
                super::borrow_chain_field_borrow_rejected::<S>();
            }

            #[test]
            fn borrow_chain_diff_out_of_range_rejected() {
                super::borrow_chain_diff_out_of_range_rejected::<S>();
            }

            #[test]
            fn digest_lt_matches_native() {
                super::digest_lt_matches_native::<S>();
            }

            #[test]
            fn digest_lt_later_index_rejected() {
                super::digest_lt_later_index_rejected::<S>();
            }

            #[test]
            fn digest_lt_selector_not_one_hot() {
                super::digest_lt_selector_not_one_hot::<S>();
            }

            #[test]
            fn next_nf_alias_rejected() {
                super::next_nf_alias_rejected::<S>();
            }

            #[test]
            fn digest_eq_bit_full_width() {
                super::digest_eq_bit_full_width::<S>();
            }

            #[test]
            fn eq_bit_adversarial() {
                super::eq_bit_adversarial::<S>();
            }

            #[test]
            fn distinct_when() {
                super::distinct_when::<S>();
            }

            #[test]
            fn split_exact() {
                super::split_exact::<S>();
            }

            #[test]
            fn range_signed_bounds() {
                super::range_signed_bounds::<S>();
            }

            #[test]
            fn select_and_range_limbs() {
                super::select_and_range_limbs::<S>();
            }

            #[test]
            fn gate_counts() {
                super::gate_counts::<S>();
            }

            #[test]
            fn gadgets_degree() {
                super::gadgets_degree::<S>();
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn gadgets_prove() {
                let (circuit, publics, witness) = gadgets_circuit::<S>();
                let config = test_config::<S>();
                let proof = circuit.prove(&config, &publics, &witness).expect("prover");
                circuit.verify(&config, &publics, &proof).expect("verifier");
            }
        }
    };
}

suite_tests!(gl_p2, GlP2);
suite_tests!(kb_p2, KbP2);
suite_tests!(gl_rpo, GlRpo);
suite_tests!(kb_rpo, KbRpo);
