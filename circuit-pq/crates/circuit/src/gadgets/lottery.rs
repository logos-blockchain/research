//! The lottery threshold, the ticket integer and their comparison (spec
//! §2.4, §2.6 O3, §4.2), on multiplication limbs ([`BigLimbs`]).
//!
//! With `V = VRF_order = p^k` (`k` = 3 / 5), `v` the note value and `t0`,
//! `t1` the public constants:
//!
//! - [`threshold`]: `r` with `v·(t0 + t1·v) = q·V + r`, `r < V`,
//!   `q < 2^128`;
//! - [`ticket_int`]: `Σ_{i<k} [d_i]·p^i` in `m`-bit limbs (radix
//!   conversion);
//! - [`wins_bit`]: the bit `ticket_int < r`; [`assert_wins`]: the same
//!   comparison, required (P2);
//! - [`assert_below_vrf_order`]: a public constant `< V` (P0, Q0).

use num_bigint::BigUint;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_air::AirSuite;
use pq_primitives::vrf_order;

use super::bigint::{
    Column, Columns, MulAddWires, big_limbs, constant_big_len, emit, from_limbs, mul_add_wires,
    padded, plan,
};
use super::{BigLimbs, ChainWires, assert_lt, canonical_limbs, lt_bit, mul_limb_bits};
use crate::{CircuitBuilder, Wire};

/// The limbs of `V = VRF_order` (12 on Goldilocks, 20 on KoalaBear).
fn vrf_order_limbs<S: AirSuite>(b: &mut CircuitBuilder<S>) -> BigLimbs {
    let order = vrf_order::<S>();
    let n = (order.bits() as usize).div_ceil(mul_limb_bits::<S::F>());
    constant_big_len(b, &order, n)
}

/// `a`, `c` padded to a common limb count.
fn common<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    a: &BigLimbs,
    c: &BigLimbs,
) -> (BigLimbs, BigLimbs) {
    assert_eq!(a.m, c.m, "limbs of one width");
    let n = a.len().max(c.len());
    (padded(b, a, n), padded(b, c, n))
}

/// `x < VRF_order`, required (P0, Q0; O1 table): [`assert_lt`] against the
/// constant limbs of `V`, the last borrow the constant 0. Returns the
/// chain's wires (negative tests).
///
/// Sound: the [`BigLimbs`] invariant gives the chain's precondition (limbs
/// below `2^m`; `V`'s are constants below `2^m`; the shorter operand padded
/// with constant zeros).
pub fn assert_below_vrf_order<S: AirSuite>(b: &mut CircuitBuilder<S>, x: &BigLimbs) -> ChainWires {
    let order = vrf_order_limbs(b);
    let (x, order) = common(b, x, &order);
    assert_lt(b, &x.ranged(), &order.ranged())
}

/// The bit `ticket < r`: `1 − β` of the strict borrow chain (§2.6 "borrow
/// chain"), an output bit (P2 requires it 1; in PoQ it enters the role
/// check). Sound under the [`BigLimbs`] invariant on both operands.
pub fn wins_bit<S: AirSuite>(b: &mut CircuitBuilder<S>, ticket: &BigLimbs, r: &BigLimbs) -> Wire {
    let (ticket, r) = common(b, ticket, r);
    lt_bit(b, &ticket.ranged(), &r.ranged())
}

/// `ticket < r`, required (P2): [`assert_lt`], the strict borrow chain with
/// the last borrow the constant 0 (§2.6 "borrow chain"). Returns the
/// chain's wires (negative tests). Sound under the [`BigLimbs`] invariant on
/// both operands; it cannot express a losing ticket, so it is for a
/// required win only (PoQ's Q4 takes [`wins_bit`]).
pub fn assert_wins<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    ticket: &BigLimbs,
    r: &BigLimbs,
) -> ChainWires {
    let (ticket, r) = common(b, ticket, r);
    assert_lt(b, &ticket.ranged(), &r.ranged())
}

/// The internal wires of [`threshold`] (negative tests).
#[derive(Clone, Debug)]
pub struct ThresholdWires {
    /// `s = t0 + t1·v` ([`mul_add_wires`]).
    pub s: MulAddWires,
    /// The quotient, `128/m` limbs.
    pub q: BigLimbs,
    /// The residue, the threshold: the limbs of `V`.
    pub r: BigLimbs,
    /// The carries of `v·s = q·V + r`.
    pub identity: Columns,
    /// The chain `r < V`.
    pub below: ChainWires,
}

/// The threshold `r = v·(t0 + t1·v) mod V` (§4.2, O3).
///
/// 1. `s = t0 + t1·v` ([`mul_add`]: `len(t1) + len(v)` limbs, 16 / 28;
///    exact for every limb value, `s < 2^{m·len(s)}`).
/// 2. `q`, `r` hinted: `q` in `128/m` limbs (8 / 16), `r` in the limbs of
///    `V` (12 / 20), each range-checked to `m` bits, so `q < 2^128`.
/// 3. One carried identity `v·s = q·V + r`, in column `j`
///    `Σ_{a+c=j} v_a·s_c + carry_{j−1} = Σ_{a+c=j} V_c·q_a + r_j +
///    2^m·carry_j`, the `V_c` constants (products by `V` are linear terms),
///    carries signed (`carry + off` range-checked), the last carry 0.
/// 4. `r < V` ([`assert_lt`] against the constant limbs of `V`).
///
/// Sound: every column of steps 1 and 3 lies, at the enforced bounds,
/// within fewer than `p` consecutive integers (checked at build time), so
/// `v·(t0 + t1·v) = q·V + r` holds over the integers; with `r < V` it is
/// Euclidean division, so `r` is the residue. Without `r < V` the witness
/// `(q − 1, r + V)` would satisfy the identity (N3a). The bound
/// `q < 2^128` fixes the size of `q·V` (its columns are bounded); the true
/// quotient is below `2^128 − 2^64` when `t0`, `t1 < V` (P0), so every
/// honest witness fits (§2.6 O3). Precondition: the [`BigLimbs`] invariant
/// on `v`, `t0`, `t1`; `t0`, `t1 < V` for completeness only.
///
/// Returns `r`.
///
/// [`mul_add`]: super::mul_add
pub fn threshold<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    v: &BigLimbs,
    t0: &BigLimbs,
    t1: &BigLimbs,
) -> BigLimbs {
    threshold_wires(b, v, t0, t1).r
}

/// [`threshold`], with its internal wires.
pub fn threshold_wires<S: AirSuite>(
    b: &mut CircuitBuilder<S>,
    v: &BigLimbs,
    t0: &BigLimbs,
    t1: &BigLimbs,
) -> ThresholdWires {
    let m = mul_limb_bits::<S::F>();
    assert!(
        [v, t0, t1].iter().all(|x| x.m == m && !x.is_empty()),
        "threshold: operands of {m}-bit limbs"
    );
    // 1. s = t0 + t1·v.
    let s = mul_add_wires(b, t1, v, Some(t0), (t1.len() + v.len()).max(t0.len()));
    // 2. q, r.
    let order = vrf_order::<S>();
    let order_limbs = vrf_order_limbs(b);
    let (nq, nr) = (128 / m, order_limbs.len());
    let mut inputs = v.limbs.clone();
    inputs.extend(&s.out.limbs);
    let nv = v.len();
    let qr = b.hint(
        &inputs,
        nq + nr,
        Box::new(move |vals| {
            let prod = from_limbs(&vals[..nv], m) * from_limbs(&vals[nv..], m);
            let (q, r) = (&prod / &order, &prod % &order);
            big_limbs(&q, m, nq)
                .into_iter()
                .chain(big_limbs(&r, m, nr))
                .map(S::F::from_u64)
                .collect()
        }),
    );
    let (q, r) = qr.split_at(nq);
    let q = BigLimbs {
        limbs: q.to_vec(),
        m,
    };
    let r = BigLimbs {
        limbs: r.to_vec(),
        m,
    };
    super::range_limbs(b, &q.limbs, m);
    super::range_limbs(b, &r.limbs, m);
    // 3. v·s − q·V − r = 0, carried.
    let n_cols = (nv + s.out.len() - 1).max(nq + nr - 1).max(nr);
    let mut cols: Vec<Column> = (0..n_cols).map(|_| Column::default()).collect();
    for (a, &va) in v.limbs.iter().enumerate() {
        for (c, &sc) in s.out.limbs.iter().enumerate() {
            cols[a + c].prods.push((1, va, sc));
        }
    }
    for (a, &qa) in q.limbs.iter().enumerate() {
        for (c, &vc) in order_limbs.limbs.iter().enumerate() {
            cols[a + c].prods.push((-1, qa, vc));
        }
    }
    for (j, &rj) in r.limbs.iter().enumerate() {
        cols[j].lins.push((-1, rj));
    }
    let plan = plan::<S>(b, m, cols);
    let (_, identity) = emit(b, plan);
    // 4. r < V.
    let below = assert_lt(b, &r.ranged(), &order_limbs.ranged());
    ThresholdWires {
        s,
        q,
        r,
        identity,
        below,
    }
}

/// The internal wires of [`ticket_int`] (negative tests).
#[derive(Clone, Debug)]
pub struct TicketWires {
    /// The canonical limbs of `d_0, …, d_{k−1}`.
    pub digits: Vec<Vec<Wire>>,
    /// The ticket integer, the limbs of `V`.
    pub ticket: BigLimbs,
    /// The conversion's carries.
    pub columns: Columns,
}

/// The ticket integer `Σ_{i<k} [d_i]·p^i` of a digest (§2.4) in `m`-bit
/// limbs, as many as `V`'s (12 / 20): the radix conversion of O3.
///
/// Each `[d_i]` is decomposed canonically ([`canonical_limbs`], O1: 4
/// limbs of `m` bits, proven `< p`); the conversion is one carried identity
/// with the constant limbs of `p^i` as coefficients (linear terms), in
/// column `j`
/// `Σ_i Σ_{a+c=j} d_{i,a}·(p^i)_c + carry_{j−1} = z_j + 2^m·carry_j`,
/// every `z_j` range-checked to `m` bits, the last carry 0. Each column
/// passes [`assert_no_wrap`] with its products (`[d_0]` the addend) and the
/// window check.
///
/// Sound: every column holds over the integers, so `Σ_j z_j·2^{mj}` is
/// exactly `Σ_i [d_i]·p^i` with the canonical `[d_i]`: the ticket integer,
/// a function of the digest, below `V`.
///
/// # Panics
///
/// If `digest` has fewer than `k` elements.
///
/// [`assert_no_wrap`]: super::assert_no_wrap
pub fn ticket_int<S: AirSuite>(b: &mut CircuitBuilder<S>, digest: &[Wire]) -> BigLimbs {
    ticket_int_wires(b, digest).ticket
}

/// [`ticket_int`], with its internal wires.
pub fn ticket_int_wires<S: AirSuite>(b: &mut CircuitBuilder<S>, digest: &[Wire]) -> TicketWires {
    let k = S::TICKET_LIMBS;
    assert!(
        digest.len() >= k,
        "ticket_int: a digest of at least {k} elements"
    );
    let m = mul_limb_bits::<S::F>();
    let p = BigUint::from(S::F::ORDER_U64);
    let n_out = vrf_order_limbs(b).len();
    let digits: Vec<Vec<Wire>> = digest[..k]
        .iter()
        .map(|&d| canonical_limbs(b, d).to_vec())
        .collect();
    let mut cols: Vec<Column> = (0..n_out).map(|_| Column::output()).collect();
    let mut n_products = vec![0usize; n_out];
    for (i, limbs) in digits.iter().enumerate() {
        let power = big_limbs(&p.pow(i as u32), m, n_out);
        for (a, &d) in limbs.iter().enumerate() {
            for (c, &pc) in power.iter().enumerate() {
                if pc != 0 {
                    assert!(a + c < n_out, "ticket_int: a term above V");
                    cols[a + c].lins.push((i128::from(pc), d));
                    // `[d_0]` is the addend (`p^0 = 1`).
                    n_products[a + c] += usize::from(i > 0);
                }
            }
        }
    }
    let plan = plan::<S>(b, m, cols);
    for (j, &n) in n_products.iter().enumerate().take(plan.emitted()) {
        let w = plan.widths()[j].max(if j == 0 { 0 } else { plan.widths()[j - 1] });
        super::assert_no_wrap::<S::F>(n, m, w);
    }
    let (z, columns) = emit(b, plan);
    TicketWires {
        digits,
        ticket: BigLimbs { limbs: z, m },
        columns,
    }
}
