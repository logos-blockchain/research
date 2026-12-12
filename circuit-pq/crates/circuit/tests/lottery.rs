//! Tests of the multi-limb arithmetic and the lottery gadgets (spec §2.4,
//! §2.6 O3, §4.2) on the four suites, through `check`.
//!
//! - The threshold `r` of the circuit equals `pq_primitives::threshold` for
//!   the public constants of realistic stakes and values `0`, `1`,
//!   `2^64 − 1` and random ones; the win bit equals `pq_primitives::wins`,
//!   with a ticket integer at `r − 1` (wins) and at `r` (loses, N3c).
//! - Completeness at the largest quotient: `v = 2^64 − 1`, `t0 = t1 =
//!   VRF_order − 1` (`q = 2^128 − 2^64 − 1`) is accepted.
//! - N3a: the forged residue `(q − 1, r + V)` of a losing note, with every
//!   limb in range, is rejected by `r < V`.
//! - N3b: a product or conversion column whose carry is the field solution
//!   of its equation (an output limb moved, still in range) is rejected by
//!   the carry's range check, whatever bytes the prover gives.
//! - N1c: `t0` or `t1` equal to `VRF_order`, with limbs in range, is
//!   rejected; `VRF_order − 1` is accepted.
//! - N3d: multiplication limbs that recombine two encoding limbs into a
//!   value aliasing modulo `p` pass a careless cross-limb split and are
//!   rejected by `from_encoding`, which splits each encoding limb alone.
//! - `assert_no_wrap` reproduces the table of §2.6 O3: each listed width
//!   accepts its product count and no carry width admits one more; one
//!   product of 32-bit limbs on Goldilocks and of 16-bit limbs on
//!   KoalaBear is refused.
//!
//! Negative tests override hinted wires with adversarial values
//! (`trace_with_overrides`): every later hint follows them, as a cheating
//! prover's would, and each asserts the exact `CheckError` (and its row).
//! Proving tests run in release builds only.

use num_bigint::BigUint;
use p3_field::{Field, PrimeCharacteristicRing, PrimeField64};
use pq_air::AirSuite;
use pq_circuit::gadgets::{
    self, BigLimbs, ChainWires, Columns, MulAddWires, ThresholdWires, TicketWires,
};
use pq_circuit::{CheckError, Circuit, CircuitBuilder, Trace, Wire, test_config};
use pq_primitives::{
    Digest, GlP2, GlRpo, KbP2, KbRpo, Suite, limb_layout, lottery_constants, ticket_int, vrf_order,
};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

/// The stakes of the threshold test, in LEPTA (spec §2.4, §4.3).
const STAKES: [u64; 4] = [
    100_000_000_000_000_000,
    1_000_000_000_000_000_000,
    3_000_000_000_000_000_000,
    10_000_000_000_000_000_000,
];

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

/// The encoding limb count and width of a 64-bit value (§2.1): `(L, b)`.
fn enc_layout<S: AirSuite>() -> (usize, usize) {
    let (l, b) = limb_layout::<S::F>();
    (l, b as usize)
}

/// The encoding limb count of `t0`, `t1` (§2.5): `⌈log2(VRF_order) / b⌉`,
/// 6 / 10.
fn k_pub<S: AirSuite>() -> usize {
    let bits = vrf_order::<S>().bits() as usize;
    bits.div_ceil(enc_layout::<S>().1)
}

/// The `n` little-endian `bits`-bit limbs of `v`.
fn limbs_big<S: AirSuite>(v: &BigUint, bits: usize, n: usize) -> Vec<S::F> {
    assert!(v.bits() as usize <= bits * n, "{v} fits {n} limbs");
    let mask = (BigUint::from(1u8) << bits) - 1u8;
    (0..n)
        .map(|i| {
            let limb: BigUint = (v >> (bits * i)) & &mask;
            fe::<S>(u64::try_from(&limb).expect("a limb below 2^64"))
        })
        .collect()
}

fn big(v: u64) -> BigUint {
    BigUint::from(v)
}

/// The value of `w` in `trace` (a wire with a cell).
fn value<S: AirSuite>(circuit: &Circuit<S>, trace: &Trace<S::F>, w: Wire) -> S::F {
    let cell = circuit.wire_cells(w)[0];
    trace.get(cell.row, cell.column)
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

/// The rows holding `w`.
fn rows_of<S: AirSuite>(circuit: &Circuit<S>, w: Wire) -> Vec<usize> {
    circuit.wire_cells(w).iter().map(|c| c.row).collect()
}

/// The equation row of a required borrow chain's last column: the last row
/// holding its difference bytes (they are range-checked first).
fn last_chain_row<S: AirSuite>(circuit: &Circuit<S>, chain: &ChainWires) -> usize {
    let bytes = chain.diffs.last().expect("a column");
    bytes
        .iter()
        .flat_map(|&w| rows_of(circuit, w))
        .max()
        .expect("a row")
}

// ---------------------------------------------------------------------------
// The lottery circuit

/// The wires of [`lottery_circuit`].
struct Lottery<S: AirSuite> {
    circuit: Circuit<S>,
    v_enc: Vec<Wire>,
    v: BigLimbs,
    below_t0: ChainWires,
    below_t1: ChainWires,
    thr: ThresholdWires,
    ticket: TicketWires,
}

/// Publics: `t0`, `t1` in the encoding of §2.5, then (if `expose_r`) the
/// `m`-bit limbs of the threshold `r`, then the win bit. Witness: the value
/// `v` in the limbs of §2.1, then the ticket digest. The circuit:
/// `from_encoding` of `v`, `t0`, `t1`; `t0, t1 < VRF_order` (P0);
/// `r = threshold(v, t0, t1)`; `wins = ticket_int(digest) < r`.
fn lottery_circuit<S: AirSuite>(expose_r: bool) -> Lottery<S> {
    let (l, bits) = enc_layout::<S>();
    let k = k_pub::<S>();
    let mut b = CircuitBuilder::<S>::new();
    let t0_enc = b.public(k);
    let t1_enc = b.public(k);
    let v_enc: Vec<Wire> = (0..l).map(|_| b.witness()).collect();
    let digest: Vec<Wire> = (0..S::DIGEST_LEN).map(|_| b.witness()).collect();
    let v = gadgets::from_encoding(&mut b, &v_enc, bits);
    let t0 = gadgets::from_encoding(&mut b, &t0_enc, bits);
    let t1 = gadgets::from_encoding(&mut b, &t1_enc, bits);
    let below_t0 = gadgets::assert_below_vrf_order(&mut b, &t0);
    let below_t1 = gadgets::assert_below_vrf_order(&mut b, &t1);
    let thr = gadgets::threshold_wires(&mut b, &v, &t0, &t1);
    let ticket = gadgets::ticket_int_wires(&mut b, &digest);
    let wins = gadgets::wins_bit(&mut b, &ticket.ticket, &thr.r);
    if expose_r {
        let r_pub = b.public(thr.r.limbs().len());
        for (&r, &p) in thr.r.limbs().iter().zip(&r_pub) {
            b.assert_eq(r, p);
        }
    }
    let wins_pub = b.public(1)[0];
    b.assert_eq(wins, wins_pub);
    Lottery {
        circuit: b.build(),
        v_enc,
        v,
        below_t0,
        below_t1,
        thr,
        ticket,
    }
}

/// The digest whose first `k` elements are the base-`p` digits of `ticket`
/// (`< VRF_order`), the rest random.
fn digest_with_ticket<S: AirSuite>(ticket: &BigUint, rng: &mut SmallRng) -> Vec<S::F> {
    let p = big(order::<S>());
    let mut t = ticket.clone();
    let mut d = Vec::with_capacity(S::DIGEST_LEN);
    for _ in 0..S::TICKET_LIMBS {
        let digit = u64::try_from(&(&t % &p)).expect("a digit below p");
        d.push(fe::<S>(digit));
        t /= &p;
    }
    assert_eq!(t, BigUint::ZERO, "ticket below VRF_order");
    while d.len() < S::DIGEST_LEN {
        d.push(fe::<S>(rng.random::<u64>() % order::<S>()));
    }
    d
}

/// A lottery instance and its native results.
struct Instance<S: AirSuite> {
    t0: BigUint,
    t1: BigUint,
    v: u64,
    digest: Vec<S::F>,
}

impl<S: AirSuite> Instance<S> {
    fn new(stake: u64, v: u64, digest: Vec<S::F>) -> Self {
        let (t0, t1) = lottery_constants::<S>(stake);
        Self { t0, t1, v, digest }
    }

    fn threshold(&self) -> BigUint {
        pq_primitives::threshold::<S>(self.v, &self.t0, &self.t1)
    }

    fn ticket(&self) -> BigUint {
        ticket_int::<S>(&Digest(self.digest.clone()))
    }

    fn wins(&self) -> bool {
        pq_primitives::wins::<S>(&Digest(self.digest.clone()), self.v, &self.t0, &self.t1)
    }

    /// The quotient and residue of `v·(t0 + t1·v)` by `VRF_order`.
    fn quotient_residue(&self) -> (BigUint, BigUint) {
        let v = big(self.v);
        let prod = &v * (&self.t0 + &self.t1 * &v);
        let order = vrf_order::<S>();
        (&prod / &order, &prod % &order)
    }

    /// Publics of [`lottery_circuit`]: `r` claimed as `r`, the win bit as
    /// `wins`.
    fn publics(&self, expose_r: bool, r: &BigUint, wins: bool) -> Vec<S::F> {
        let bits = enc_layout::<S>().1;
        let k = k_pub::<S>();
        let mut p = limbs_big::<S>(&self.t0, bits, k);
        p.extend(limbs_big::<S>(&self.t1, bits, k));
        if expose_r {
            p.extend(limbs_big::<S>(r, m_bits::<S>(), r_limbs::<S>()));
        }
        p.push(S::F::from_bool(wins));
        p
    }

    fn honest_publics(&self, expose_r: bool) -> Vec<S::F> {
        self.publics(expose_r, &self.threshold(), self.wins())
    }

    fn witness(&self) -> Vec<S::F> {
        let (l, bits) = enc_layout::<S>();
        let mut w = limbs_big::<S>(&big(self.v), bits, l);
        w.extend(self.digest.iter().copied());
        w
    }
}

/// The limb count of `r` and `VRF_order`: 12 / 20.
fn r_limbs<S: AirSuite>() -> usize {
    (vrf_order::<S>().bits() as usize).div_ceil(m_bits::<S>())
}

fn random_digest<S: AirSuite>(rng: &mut SmallRng) -> Vec<S::F> {
    (0..S::DIGEST_LEN)
        .map(|_| fe::<S>(rng.random::<u64>() % order::<S>()))
        .collect()
}

fn threshold_matches_native<S: AirSuite>() {
    let lot = lottery_circuit::<S>(true);
    let mut rng = SmallRng::seed_from_u64(1);
    for stake in STAKES {
        let mut values = vec![0, 1, u64::MAX, stake / 20, stake, u64::MAX - 1];
        values.extend((0..3).map(|_| rng.random::<u64>() >> rng.random_range(0..40)));
        for v in values {
            let inst = Instance::<S>::new(stake, v, random_digest::<S>(&mut rng));
            let (q, r) = inst.quotient_residue();
            assert_eq!(r, inst.threshold());
            assert!(q.bits() <= 128, "q < 2^128 (§2.6 O3)");
            let (publics, witness) = (inst.honest_publics(true), inst.witness());
            assert_eq!(
                check_with(&lot.circuit, &publics, &witness, &[]),
                Ok(()),
                "S = {stake}, v = {v}"
            );
            // Another threshold is not the circuit's.
            let other = (&r + 1u8) % vrf_order::<S>();
            let publics = inst.publics(true, &other, inst.wins());
            assert!(
                matches!(
                    check_with(&lot.circuit, &publics, &witness, &[]),
                    Err(CheckError::Constraint { .. })
                ),
                "S = {stake}, v = {v}: threshold + 1 accepted"
            );
        }
    }
}

fn wins_matches_native<S: AirSuite>() {
    let lot = lottery_circuit::<S>(false);
    let mut rng = SmallRng::seed_from_u64(2);
    for (i, stake) in STAKES.into_iter().enumerate() {
        // Random tickets: a note of value `S` wins with probability
        // `≈ 1/30`, so most lose; a ticket below `r` is added for each.
        for _ in 0..4 {
            let v = rng.random_range(1..=stake);
            let inst = Instance::<S>::new(stake, v, random_digest::<S>(&mut rng));
            let (p, w) = (inst.honest_publics(false), inst.witness());
            assert_eq!(check_with(&lot.circuit, &p, &w, &[]), Ok(()));
            let lie = inst.publics(false, &inst.threshold(), !inst.wins());
            assert!(matches!(
                check_with(&lot.circuit, &lie, &w, &[]),
                Err(CheckError::Constraint { .. })
            ));
        }
        // The boundary (N3c): `ticket_int = r − 1` wins, `ticket_int = r`
        // loses; claiming the other bit fails.
        let v = [1, stake / 20, stake, u64::MAX][i];
        let r = Instance::<S>::new(stake, v, random_digest::<S>(&mut rng)).threshold();
        assert!(r > BigUint::ZERO);
        for (ticket, wins) in [(&r - 1u8, true), (r.clone(), false), (BigUint::ZERO, true)] {
            let inst = Instance::<S>::new(stake, v, digest_with_ticket::<S>(&ticket, &mut rng));
            assert_eq!(inst.ticket(), ticket);
            assert_eq!(inst.wins(), wins, "native");
            let w = inst.witness();
            let honest = inst.publics(false, &r, wins);
            assert_eq!(check_with(&lot.circuit, &honest, &w, &[]), Ok(()));
            let lie = inst.publics(false, &r, !wins);
            assert!(
                matches!(
                    check_with(&lot.circuit, &lie, &w, &[]),
                    Err(CheckError::Constraint { .. })
                ),
                "S = {stake}, v = {v}, ticket = r + {}: wrong bit accepted",
                if wins { "−1" } else { "0" }
            );
        }
    }
}

/// Completeness at the largest quotient (the integer extremes): `v = 2^64 − 1`,
/// `t0 = t1 = VRF_order − 1` give `v·(t0 + t1·v) = (V − 1)·(2^128 − 2^64)`,
/// so `q = 2^128 − 2^64 − 1`, the largest quotient of any statement input.
/// It fits the `128/m` limbs of `q` (§2.6 O3), and the circuit accepts it
/// with its native threshold; the trace's `q` limbs are that quotient.
fn largest_quotient_accepted<S: AirSuite>() {
    let lot = lottery_circuit::<S>(true);
    let mut rng = SmallRng::seed_from_u64(9);
    let top = vrf_order::<S>() - 1u8;
    let mut inst = Instance::<S>::new(STAKES[0], u64::MAX, random_digest::<S>(&mut rng));
    inst.t0 = top.clone();
    inst.t1 = top;
    let (q, r) = inst.quotient_residue();
    let expected = (BigUint::from(1u8) << 128) - (BigUint::from(1u8) << 64) - 1u8;
    assert_eq!(q, expected, "q = 2^128 − 2^64 − 1");
    assert_eq!(r, inst.threshold());
    let (publics, witness) = (inst.honest_publics(true), inst.witness());
    let trace = lot.circuit.trace(&publics, &witness).expect("trace");
    assert_eq!(lot.circuit.check(&trace, &publics), Ok(()));
    let m = m_bits::<S>();
    assert_eq!(lot.thr.q.len() * m, 128);
    let q_trace = lot
        .thr
        .q
        .limbs()
        .iter()
        .rev()
        .fold(BigUint::ZERO, |acc, &w| {
            (acc << m) + value(&lot.circuit, &trace, w).as_canonical_u64()
        });
    assert_eq!(q_trace, q);
}

/// N3a: for a losing note, `(q − 1, r + V)`, every limb in range, satisfies
/// the identity; `r < V` rejects it. On KoalaBear any note serves; on
/// Goldilocks `r + V` must fit 192 bits (`r < 2^192 − p^3`): a value of 1
/// LEPTA.
fn forged_residue_rejected<S: AirSuite>() {
    let lot = lottery_circuit::<S>(false);
    let order = vrf_order::<S>();
    let m = m_bits::<S>();
    let n_r = r_limbs::<S>();
    let mut rng = SmallRng::seed_from_u64(3);
    let mut notes: Vec<(u64, u64)> = STAKES.iter().map(|&s| (s, 1)).collect();
    if !is_goldilocks::<S>() {
        notes.extend(STAKES.iter().map(|&s| (s, s / 20)));
        notes.extend(STAKES.iter().map(|&s| (s, s)));
    }
    for (stake, v) in notes {
        // A losing ticket: `ticket_int = r`.
        let r = Instance::<S>::new(stake, v, random_digest::<S>(&mut rng)).threshold();
        let inst = Instance::<S>::new(stake, v, digest_with_ticket::<S>(&r, &mut rng));
        assert!(!inst.wins());
        let (q, r) = inst.quotient_residue();
        assert!(q >= big(1), "the forgery needs q ≥ 1");
        let forged_r = &r + &order;
        assert!(forged_r.bits() as usize <= m * n_r, "r + V fits the limbs");
        let mut overrides: Vec<(Wire, S::F)> = lot
            .thr
            .q
            .limbs()
            .iter()
            .copied()
            .zip(limbs_big::<S>(&(&q - 1u8), m, lot.thr.q.limbs().len()))
            .collect();
        overrides.extend(
            lot.thr
                .r
                .limbs()
                .iter()
                .copied()
                .zip(limbs_big::<S>(&forged_r, m, n_r)),
        );
        // The forger claims the win.
        let publics = inst.publics(false, &forged_r, true);
        let expected = last_chain_row(&lot.circuit, &lot.thr.below);
        assert_eq!(
            check_with(&lot.circuit, &publics, &inst.witness(), &overrides),
            Err(CheckError::Constraint { row: expected }),
            "S = {stake}, v = {v}"
        );
    }
}

/// N3b on one column of `columns`: the output limb `limb` of column `j`
/// moved by one (still in range) and the column's carry set to the field
/// solution of its equation. The carry's range check rejects it: with the
/// bytes of the carry's low bits, its binding row fails; with bytes that
/// sum to the carry in the field, a byte is out of range.
fn field_carry_case<S: AirSuite>(
    circuit: &Circuit<S>,
    publics: &[S::F],
    witness: &[S::F],
    columns: &Columns,
    limb: Wire,
    j: usize,
    what: &str,
) {
    let m = m_bits::<S>();
    let honest = circuit.trace(publics, witness).expect("trace");
    assert_eq!(circuit.check(&honest, publics), Ok(()), "{what}: honest");
    let z = value(circuit, &honest, limb).as_canonical_u64();
    let delta: i64 = if z + 1 < 1 << m { 1 } else { -1 };
    let z_new = fe::<S>(z.wrapping_add_signed(delta));
    let carry = columns.carries[j].expect("a carry wire");
    let c = value(circuit, &honest, carry);
    // limb + δ ⇒ 2^m·Δcarry = −δ.
    let shift = fe::<S>(1 << m).inverse();
    let delta_f = if delta > 0 { S::F::ONE } else { S::F::NEG_ONE };
    let c_new = c - delta_f * shift;
    assert!(
        c_new.as_canonical_u64() >= 1 << columns.widths[j],
        "{what}: the field solution is out of the carry's range"
    );
    let bytes = &columns.carry_bytes[j];
    let overrides = vec![(limb, z_new), (carry, c_new)];
    let r = check_with(circuit, publics, witness, &overrides);
    if bytes.len() > 1 {
        let bind = rows_of(circuit, carry)
            .into_iter()
            .find(|row| rows_of(circuit, bytes[0]).contains(row))
            .expect("the binding row");
        assert_eq!(r, Err(CheckError::Constraint { row: bind }), "{what}");
        // Bytes that satisfy the binding: the first one is the carry.
        let mut overrides = overrides.clone();
        overrides.push((bytes[0], c_new));
        overrides.extend(bytes[1..].iter().map(|&w| (w, S::F::ZERO)));
        assert_eq!(
            check_with(circuit, publics, witness, &overrides),
            Err(CheckError::Byte),
            "{what}: bytes summing to the carry"
        );
    } else {
        assert_eq!(r, Err(CheckError::Byte), "{what}");
    }
}

fn field_carry_rejected<S: AirSuite>() {
    let lot = lottery_circuit::<S>(false);
    let mut rng = SmallRng::seed_from_u64(4);
    let stake = STAKES[1];
    let inst = Instance::<S>::new(stake, stake / 20, random_digest::<S>(&mut rng));
    let (p, w) = (inst.honest_publics(false), inst.witness());
    let j = 1;
    // `s = t0 + t1·v`: a product column.
    let s: &MulAddWires = &lot.thr.s;
    field_carry_case(&lot.circuit, &p, &w, &s.columns, s.out.limbs()[j], j, "s");
    // `v·s = q·V + r`: a signed product column, `r_j` moved.
    let r = lot.thr.r.limbs()[j];
    field_carry_case(&lot.circuit, &p, &w, &lot.thr.identity, r, j, "identity");
    // `ticket_int`: a conversion column.
    let t = &lot.ticket;
    field_carry_case(
        &lot.circuit,
        &p,
        &w,
        &t.columns,
        t.ticket.limbs()[j],
        j,
        "ticket",
    );
}

/// The range check of `limb` (`m` bits) rejects `limb + 2^m`: its binding
/// row on Goldilocks (two bytes), the byte bus on KoalaBear (the limb is its
/// own byte). `compensate` keeps every equation that holds the limb
/// satisfied: the same integer in non-canonical limbs. The binding row is
/// the limb's `nth` row: its first for a hinted `q`, `r` limb (checked
/// before any use), its second for a column's output limb (after the
/// column's equation).
fn limb_range_case<S: AirSuite>(
    circuit: &Circuit<S>,
    publics: &[S::F],
    witness: &[S::F],
    limb: Wire,
    compensate: (Wire, i64),
    nth: usize,
    what: &str,
) {
    let m = m_bits::<S>();
    let honest = circuit.trace(publics, witness).expect("trace");
    let z = value(circuit, &honest, limb);
    let (w, d) = compensate;
    let c = value(circuit, &honest, w);
    let d_f = if d > 0 {
        fe::<S>(d as u64)
    } else {
        -fe::<S>(d.unsigned_abs())
    };
    let overrides = [(limb, z + fe::<S>(1 << m)), (w, c + d_f)];
    let r = check_with(circuit, publics, witness, &overrides);
    if m == 8 {
        assert_eq!(r, Err(CheckError::Byte), "{what}");
    } else {
        // `range_bits`: the limb and its two bytes, bound in one row.
        let mut rows = rows_of(circuit, limb);
        rows.sort_unstable();
        let bind = rows[nth];
        assert_eq!(r, Err(CheckError::Constraint { row: bind }), "{what}");
    }
}

/// Every limb `q`, `r`, `s`, `ticket_int` is range-checked: the same
/// integer with one limb `≥ 2^m` (the next limb, or the column's carry,
/// one less) is rejected at that limb's range check.
fn limb_out_of_range_rejected<S: AirSuite>() {
    let lot = lottery_circuit::<S>(false);
    let mut rng = SmallRng::seed_from_u64(9);
    let stake = STAKES[1];
    let inst = Instance::<S>::new(stake, stake / 20, random_digest::<S>(&mut rng));
    let (p, w) = (inst.honest_publics(false), inst.witness());
    let honest = lot.circuit.trace(&p, &w).expect("trace");
    // The first limb `a` whose next limb is not 0.
    let pick = |limbs: &[Wire]| -> usize {
        (0..limbs.len() - 1)
            .find(|&a| value(&lot.circuit, &honest, limbs[a + 1]) != S::F::ZERO)
            .expect("a non-zero limb")
    };
    let (q, r) = (&lot.thr.q.limbs(), &lot.thr.r.limbs());
    let a = pick(q);
    limb_range_case(&lot.circuit, &p, &w, q[a], (q[a + 1], -1), 0, "q");
    let a = pick(r);
    limb_range_case(&lot.circuit, &p, &w, r[a], (r[a + 1], -1), 0, "r");
    // An output limb `z_j + 2^m` with `carry_j − 1`.
    let carried = |cols: &Columns| -> usize {
        (0..cols.carries.len())
            .find(|&j| {
                cols.carries[j].is_some_and(|c| {
                    value(&lot.circuit, &honest, c).as_canonical_u64() > cols.offsets[j] as u64
                })
            })
            .expect("a positive carry")
    };
    let s = &lot.thr.s;
    let j = carried(&s.columns);
    let carry = s.columns.carries[j].expect("a carry");
    limb_range_case(&lot.circuit, &p, &w, s.out.limbs()[j], (carry, -1), 1, "s");
    let t = &lot.ticket;
    let j = carried(&t.columns);
    let carry = t.columns.carries[j].expect("a carry");
    limb_range_case(
        &lot.circuit,
        &p,
        &w,
        t.ticket.limbs()[j],
        (carry, -1),
        1,
        "ticket",
    );
}

/// N1b on the ticket: an element `d_i` decomposed as `[d_i] + p` (limbs in
/// range) is rejected by its canonical decomposition, before the
/// conversion. On Goldilocks for `[d_i] < 2^32 − 1`; on KoalaBear below
/// `2^24 − 1` by the `x_3 = 0x7f ⇒ lo24 = 0` gate, above by the top byte.
fn ticket_alias_rejected<S: AirSuite>() {
    let lot = lottery_circuit::<S>(false);
    let m = m_bits::<S>();
    let p = order::<S>();
    let mut rng = SmallRng::seed_from_u64(10);
    let digits = &lot.ticket.digits;
    let first_row = |limbs: &[Wire]| {
        limbs
            .iter()
            .flat_map(|&w| rows_of(&lot.circuit, w))
            .min()
            .expect("a row")
    };
    let mut cases = vec![(12_345u64, true), ((1 << 24) - 2, true)];
    if !is_goldilocks::<S>() {
        cases.push((1 << 30, false));
    }
    for i in 0..S::TICKET_LIMBS {
        for &(d, constraint) in &cases {
            let mut digest = random_digest::<S>(&mut rng);
            digest[i] = fe::<S>(d);
            let inst = Instance::<S>::new(STAKES[1], STAKES[1] / 20, digest);
            let alias = limbs_big::<S>(&big(d + p), m, gadgets::CANONICAL_LIMBS);
            let overrides: Vec<(Wire, S::F)> = digits[i].iter().copied().zip(alias).collect();
            let r = check_with(
                &lot.circuit,
                &inst.honest_publics(false),
                &inst.witness(),
                &overrides,
            );
            if constraint {
                // Within digit `i`'s decomposition.
                let start = first_row(&digits[i]);
                let end = digits
                    .get(i + 1)
                    .map_or_else(|| first_row(lot.ticket.ticket.limbs()), |l| first_row(l));
                match r {
                    Err(CheckError::Constraint { row }) => assert!(
                        (start..end).contains(&row),
                        "d_{i} = {d}: row {row} outside {start}..{end}"
                    ),
                    other => panic!("d_{i} = {d}: {other:?}"),
                }
            } else {
                assert_eq!(r, Err(CheckError::Byte), "d_{i} = {d}");
            }
        }
    }
}

/// N1c: `t0` or `t1` equal to `VRF_order`, every limb in range: rejected by
/// P0's chain. `VRF_order − 1` is accepted.
fn public_at_vrf_order_rejected<S: AirSuite>() {
    let lot = lottery_circuit::<S>(false);
    let order = vrf_order::<S>();
    let mut rng = SmallRng::seed_from_u64(5);
    let stake = STAKES[1];
    let digest = random_digest::<S>(&mut rng);
    for (which, chain) in [(0, &lot.below_t0), (1, &lot.below_t1)] {
        for (value, ok) in [(&order - 1u8, true), (order.clone(), false)] {
            let mut inst = Instance::<S>::new(stake, stake / 20, digest.clone());
            if which == 0 {
                inst.t0 = value;
            } else {
                inst.t1 = value;
            }
            let r = if ok { inst.threshold() } else { BigUint::ZERO };
            let publics = inst.publics(false, &r, ok && inst.wins());
            let expected = if ok {
                Ok(())
            } else {
                Err(CheckError::Constraint {
                    row: last_chain_row(&lot.circuit, chain),
                })
            };
            assert_eq!(
                check_with(&lot.circuit, &publics, &inst.witness(), &[]),
                expected,
                "t{which} = VRF_order{}",
                if ok { " − 1" } else { "" }
            );
        }
    }
}

/// N3d: limbs `x` of `v + p` (a 64-bit integer, `≡ v`) recombined across the
/// encoding limbs `e` of `v`. A careless split, the one field equation
/// `Σ_i e_i·2^{bi} = Σ_j x_j·2^{mj}`, accepts them; `from_encoding`, one
/// equation per encoding limb, rejects them at the first limb's binding.
fn cross_limb_split_rejected<S: AirSuite>() {
    let (l, bits) = enc_layout::<S>();
    let m = m_bits::<S>();
    let n = l * bits / m;
    let p = order::<S>();
    let mut rng = SmallRng::seed_from_u64(6);
    // `v + p < 2^64`: `v < 2^32 − 1` on Goldilocks.
    let mut values = vec![0, 1, 12_345, (1 << 32) - 2];
    values.extend((0..4).map(|_| rng.random::<u64>() % ((1 << 32) - 1)));
    for v in values {
        let alias = v + p;
        let enc = limbs_big::<S>(&big(v), bits, l);
        let x = limbs_big::<S>(&big(alias), m, n);

        // The careless split: one equation across the encoding limbs.
        let mut b = CircuitBuilder::<S>::new();
        let e: Vec<Wire> = (0..l).map(|_| b.witness()).collect();
        let xs: Vec<Wire> = (0..n).map(|_| b.witness()).collect();
        gadgets::range_limbs(&mut b, &e, bits);
        gadgets::range_limbs(&mut b, &xs, m);
        let mut terms: Vec<(S::F, Wire)> = e
            .iter()
            .enumerate()
            .map(|(i, &w)| (S::F::TWO.exp_u64((bits * i) as u64), w))
            .collect();
        terms.extend(
            xs.iter()
                .enumerate()
                .map(|(j, &w)| (-S::F::TWO.exp_u64((m * j) as u64), w)),
        );
        let diff = b.lin(&terms, S::F::ZERO);
        b.assert_zero(diff);
        let careless = b.build();
        let mut witness = enc.clone();
        witness.extend(x.iter().copied());
        assert_eq!(
            check_with(&careless, &[], &witness, &[]),
            Ok(()),
            "v = {v}: the careless split accepts v + p"
        );

        // `from_encoding`: rejected.
        let lot = lottery_circuit::<S>(false);
        let inst = Instance::<S>::new(STAKES[1], v, random_digest::<S>(&mut rng));
        let overrides: Vec<(Wire, S::F)> = lot
            .v
            .limbs()
            .iter()
            .copied()
            .zip(x.iter().copied())
            .collect();
        let binding = rows_of(&lot.circuit, lot.v_enc[0]);
        assert_eq!(binding.len(), 1, "e_0 is in its binding only");
        assert_eq!(
            check_with(
                &lot.circuit,
                &inst.honest_publics(false),
                &inst.witness(),
                &overrides
            ),
            Err(CheckError::Constraint { row: binding[0] }),
            "v = {v}"
        );
    }
}

// ---------------------------------------------------------------------------
// mul_add

/// `z = x·y + a` on random and extreme limbs (`2^m − 1` everywhere).
fn mul_add_exact<S: AirSuite>() {
    let m = m_bits::<S>();
    let (nx, ny, na) = (5, 3, 5);
    let out = nx + ny;
    let mut b = CircuitBuilder::<S>::new();
    let xw: Vec<Wire> = (0..nx).map(|_| b.witness()).collect();
    let yw: Vec<Wire> = (0..ny).map(|_| b.witness()).collect();
    let aw: Vec<Wire> = (0..na).map(|_| b.witness()).collect();
    gadgets::range_limbs(&mut b, &xw, m);
    gadgets::range_limbs(&mut b, &yw, m);
    gadgets::range_limbs(&mut b, &aw, m);
    let x = BigLimbs::assume_ranged(&xw, m);
    let y = BigLimbs::assume_ranged(&yw, m);
    let a = BigLimbs::assume_ranged(&aw, m);
    let z = gadgets::mul_add_wires(&mut b, &x, &y, Some(&a), out);
    let publics = b.public(out);
    for (&zl, &p) in z.out.limbs().iter().zip(&publics) {
        b.assert_eq(zl, p);
    }
    let circuit = b.build();
    let mut rng = SmallRng::seed_from_u64(7);
    let max = |n: usize| (BigUint::from(1u8) << (m * n)) - 1u8;
    let rand = |rng: &mut SmallRng, n: usize| {
        let bytes: Vec<u8> = (0..m * n / 8).map(|_| rng.random()).collect();
        BigUint::from_bytes_le(&bytes)
    };
    let mut cases = vec![
        (max(nx), max(ny), max(na)),
        (BigUint::ZERO, BigUint::ZERO, BigUint::ZERO),
        (max(nx), max(ny), BigUint::ZERO),
        (big(1), max(ny), max(na)),
    ];
    for _ in 0..8 {
        cases.push((rand(&mut rng, nx), rand(&mut rng, ny), rand(&mut rng, na)));
    }
    for (xv, yv, av) in cases {
        let zv = &xv * &yv + &av;
        let mut witness = limbs_big::<S>(&xv, m, nx);
        witness.extend(limbs_big::<S>(&yv, m, ny));
        witness.extend(limbs_big::<S>(&av, m, na));
        let publics = limbs_big::<S>(&zv, m, out);
        assert_eq!(check_with(&circuit, &publics, &witness, &[]), Ok(()));
        let wrong = limbs_big::<S>(&((&zv + 1u8) % max(out)), m, out);
        assert!(matches!(
            check_with(&circuit, &wrong, &witness, &[]),
            Err(CheckError::Constraint { .. })
        ));
    }
}

// ---------------------------------------------------------------------------
// The no-wrap rule (§2.6 O3 table)

type GlF = <GlP2 as Suite>::F;
type KbF = <KbP2 as Suite>::F;

/// Every row of the table: `n` products pass with `w`; `n + 1` fail with
/// every carry width. One product fails at `m = 32` (Goldilocks) and
/// `m = 16` (KoalaBear), whatever `w`.
fn no_wrap_table<F: PrimeField64>(rows: &[(usize, usize, usize)], zero_at: usize) {
    for &(m, n, w) in rows {
        assert_eq!(
            gadgets::check_no_wrap::<F>(n, m, w),
            Ok(()),
            "m = {m}: {n} products with {w}-bit carries refused"
        );
        for w in 0..64 {
            assert!(
                gadgets::check_no_wrap::<F>(n + 1, m, w).is_err(),
                "m = {m}: {} products with {w}-bit carries accepted",
                n + 1
            );
        }
    }
    for w in 0..64 {
        assert!(
            gadgets::check_no_wrap::<F>(1, zero_at, w).is_err(),
            "m = {zero_at}: one product with {w}-bit carries accepted"
        );
    }
}

#[test]
fn no_wrap_table_of_the_spec() {
    no_wrap_table::<GlF>(&[(31, 2, 32), (30, 8, 33), (16, 2_147_516_416, 47)], 32);
    no_wrap_table::<KbF>(&[(14, 4, 16), (13, 16, 17), (8, 16_448, 22)], 16);
    // The widths in use: `m = 16` / `8` with byte-multiple carries.
    assert_eq!(gadgets::check_no_wrap::<GlF>(16, 16, 24), Ok(()));
    assert_eq!(gadgets::check_no_wrap::<KbF>(32, 8, 16), Ok(()));
}

/// One product of 32-bit limbs and a carry can reach `p` (Goldilocks): with
/// the 32-bit carry the product needs (with any `w ≥ 1` the left side
/// reaches `p`; `w = 0` holds no carry: `no_wrap_table_of_the_spec`).
#[test]
#[should_panic(expected = "no wrap")]
fn no_wrap_bound_panics_goldilocks() {
    gadgets::assert_no_wrap::<GlF>(1, 32, 32);
}

/// `assert_no_wrap` asserts the two bounds only: one product of 32-bit
/// limbs with no carry (Goldilocks) has a left side of `p − 1` and passes,
/// though its honest carry does not fit (`NoWrap::Carry`, completeness).
#[test]
fn no_wrap_carry_only_passes() {
    assert_eq!(
        gadgets::check_no_wrap::<GlF>(1, 32, 0),
        Err(gadgets::NoWrap::Carry)
    );
    gadgets::assert_no_wrap::<GlF>(1, 32, 0);
}

/// One product of 16-bit limbs exceeds `p` (KoalaBear).
#[test]
#[should_panic(expected = "no wrap")]
fn no_wrap_bound_panics_koala_bear() {
    gadgets::assert_no_wrap::<KbF>(1, 16, 16);
}

// ---------------------------------------------------------------------------
// Costs, degree, proving

/// The gate rows of `f` alone, in a builder with `n` witnesses.
fn rows<S: AirSuite>(n: usize, f: impl FnOnce(&mut CircuitBuilder<S>, &[Wire])) -> usize {
    let mut b = CircuitBuilder::<S>::new();
    let w: Vec<Wire> = (0..n).map(|_| b.witness()).collect();
    f(&mut b, &w);
    b.build().shape().used_gate_rows
}

/// Gate rows per gadget (printed with `--nocapture`, for the cost tables).
/// The inputs are bare witnesses taken as range-checked limbs, so each
/// count is the gadget's own.
fn gate_counts<S: AirSuite>() {
    let m = m_bits::<S>();
    let (l, bits) = enc_layout::<S>();
    let n_v = l * bits / m;
    let n_t = k_pub::<S>() * bits / m;
    let n_r = r_limbs::<S>();
    let as_big = |w: &[Wire]| BigLimbs::assume_ranged(w, m);
    let counts = [
        (
            "from_encoding(v)",
            rows::<S>(l, |b, w| {
                gadgets::from_encoding(b, w, bits);
            }),
        ),
        (
            "from_encoding(t0)",
            rows::<S>(k_pub::<S>(), |b, w| {
                gadgets::from_encoding(b, w, bits);
            }),
        ),
        (
            "assert_below_vrf_order",
            rows::<S>(n_t, |b, w| {
                gadgets::assert_below_vrf_order(b, &as_big(w));
            }),
        ),
        (
            "threshold",
            rows::<S>(n_v + 2 * n_t, |b, w| {
                let (v, t) = w.split_at(n_v);
                let (t0, t1) = t.split_at(n_t);
                gadgets::threshold(b, &as_big(v), &as_big(t0), &as_big(t1));
            }),
        ),
        (
            "  of which s = t0 + t1·v",
            rows::<S>(n_v + 2 * n_t, |b, w| {
                let (v, t) = w.split_at(n_v);
                let (t0, t1) = t.split_at(n_t);
                gadgets::mul_add(b, &as_big(t1), &as_big(v), Some(&as_big(t0)), n_t + n_v);
            }),
        ),
        (
            "ticket_int",
            rows::<S>(S::DIGEST_LEN, |b, w| {
                gadgets::ticket_int(b, w);
            }),
        ),
        (
            "wins_bit",
            rows::<S>(2 * n_r, |b, w| {
                let (t, r) = w.split_at(n_r);
                gadgets::wins_bit(b, &as_big(t), &as_big(r));
            }),
        ),
    ];
    println!("{}: gate rows per gadget", S::NAME);
    for (name, n) in counts {
        println!("  {name:<28} {n:>5}");
        assert!(n > 0);
    }
}

/// Each carried identity's columns: carry width and offset, and the window
/// at the enforced bounds (printed with `--nocapture`), every window below
/// `p` with room to spare.
fn column_bounds<S: AirSuite>() {
    let lot = lottery_circuit::<S>(false);
    let p = order::<S>() as f64;
    println!(
        "{}: carried columns (w = carry bits, off = offset, window log2)",
        S::NAME
    );
    for (name, cols) in [
        ("s = t0 + t1·v", &lot.thr.s.columns),
        ("v·s = q·V + r", &lot.thr.identity),
        ("ticket_int", &lot.ticket.columns),
    ] {
        let line: Vec<String> = (0..cols.windows.len())
            .map(|j| {
                let (min, max) = cols.windows[j];
                format!(
                    "{}/{}/{:.1}",
                    cols.widths[j],
                    cols.offsets[j],
                    ((max - min + 1) as f64).log2()
                )
            })
            .collect();
        let widest = cols
            .windows
            .iter()
            .map(|&(min, max)| (max - min + 1) as f64)
            .fold(0.0, f64::max);
        println!(
            "  {name}: {} columns, widest window 2^{:.2} (p = 2^{:.2}): {}",
            cols.windows.len(),
            widest.log2(),
            p.log2(),
            line.join(" ")
        );
        assert!(widest < p / 16.0, "{name}: a window near p");
    }
}

fn lottery_degree<S: AirSuite>() {
    assert_eq!(
        lottery_circuit::<S>(true).circuit.max_constraint_degree(),
        3
    );
}

/// A winning instance of the lottery circuit (the proving test).
fn lottery_prove_inputs<S: AirSuite>() -> (Circuit<S>, Vec<S::F>, Vec<S::F>) {
    let lot = lottery_circuit::<S>(false);
    let mut rng = SmallRng::seed_from_u64(8);
    let stake = STAKES[2];
    let r = Instance::<S>::new(stake, stake / 20, random_digest::<S>(&mut rng)).threshold();
    let inst = Instance::<S>::new(
        stake,
        stake / 20,
        digest_with_ticket::<S>(&(&r - 1u8), &mut rng),
    );
    assert!(inst.wins());
    println!(
        "{}: lottery circuit, {} gate rows, height {}",
        S::NAME,
        lot.circuit.shape().used_gate_rows,
        lot.circuit.height()
    );
    (lot.circuit, inst.honest_publics(false), inst.witness())
}

macro_rules! suite_tests {
    ($module:ident, $suite:ty) => {
        mod $module {
            use super::*;

            type S = $suite;

            #[test]
            fn threshold_matches_native() {
                super::threshold_matches_native::<S>();
            }

            #[test]
            fn largest_quotient_accepted() {
                super::largest_quotient_accepted::<S>();
            }

            #[test]
            fn wins_matches_native() {
                super::wins_matches_native::<S>();
            }

            #[test]
            fn forged_residue_rejected() {
                super::forged_residue_rejected::<S>();
            }

            #[test]
            fn field_carry_rejected() {
                super::field_carry_rejected::<S>();
            }

            #[test]
            fn limb_out_of_range_rejected() {
                super::limb_out_of_range_rejected::<S>();
            }

            #[test]
            fn ticket_alias_rejected() {
                super::ticket_alias_rejected::<S>();
            }

            #[test]
            fn public_at_vrf_order_rejected() {
                super::public_at_vrf_order_rejected::<S>();
            }

            #[test]
            fn cross_limb_split_rejected() {
                super::cross_limb_split_rejected::<S>();
            }

            #[test]
            fn mul_add_exact() {
                super::mul_add_exact::<S>();
            }

            #[test]
            fn gate_counts() {
                super::gate_counts::<S>();
            }

            #[test]
            fn column_bounds() {
                super::column_bounds::<S>();
            }

            #[test]
            fn lottery_degree() {
                super::lottery_degree::<S>();
            }

            #[test]
            #[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
            fn lottery_prove() {
                let (circuit, publics, witness) = lottery_prove_inputs::<S>();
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
