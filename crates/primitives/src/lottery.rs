//! The leadership lottery (spec §4). A note of value `v` wins a slot with
//! probability `φ_f(α) = 1 − (1−f)^α`, `α = v / S`, `f = 1/30`. The threshold is
//! the order-2 Taylor expansion of `φ_f` at 0, scaled by
//! `VRF_order = p^TICKET_LIMBS` and computed in `Z/VRF_order`, the ring of the
//! ticket integer. The approximation originates in the logos-lips PoL
//! specification (`cryptarchia-proof-of-leadership.md`, "Lottery Approximation").

use num_bigint::BigUint;
use p3_field::PrimeField64;

use crate::encode::{ticket_int, vrf_order};
use crate::suite::{Digest, Suite};

/// `(t0_constant, t1_constant)` in hex: the output of
/// `python3 scripts/lottery_constants.py` (512-bit reals, `f = 1/30`).
/// Goldilocks, `VRF_order = p^2`.
const GOLDILOCKS_HEX: (&str, &str) = (
    "8adc5a7a9b3f6d61d4b54a3f6fec7b5",
    "25a9279c345d22a12c3cc8bce04928",
);
/// KoalaBear, `VRF_order = p^4`.
const KOALA_BEAR_HEX: (&str, &str) = (
    "86926b01ae8c9d021bed293c776e28",
    "247f6189ae44740e560e6bd398c8d",
);

const GOLDILOCKS_P: u64 = 0xffff_ffff_0000_0001;
const KOALA_BEAR_P: u64 = 0x7f00_0001;

/// The pinned hex pair of the suite's `VRF_order`.
fn constants_hex<S: Suite>() -> (&'static str, &'static str) {
    match (S::F::ORDER_U64, S::TICKET_LIMBS) {
        (GOLDILOCKS_P, 2) => GOLDILOCKS_HEX,
        (KOALA_BEAR_P, 4) => KOALA_BEAR_HEX,
        _ => unreachable!("no lottery constants for suite {}", S::NAME),
    }
}

fn parse_hex(s: &str) -> BigUint {
    BigUint::parse_bytes(s.as_bytes(), 16).expect("pinned hex")
}

/// `t0_constant = ⌊−VRF_order · ln(1−f)⌋`, pinned.
pub fn t0_constant<S: Suite>() -> BigUint {
    parse_hex(constants_hex::<S>().0)
}

/// `t1_constant = ⌊VRF_order · ln²(1−f) / 2⌋`, pinned.
pub fn t1_constant<S: Suite>() -> BigUint {
    parse_hex(constants_hex::<S>().1)
}

/// The public lottery constants `(t0, t1_pub)` for `inferred_total_stake = S`:
/// `t0 = ⌊t0_constant / S⌋` and
/// `t1_pub = (VRF_order − ⌊t1_constant / S²⌋) mod VRF_order`, i.e.
/// `−⌊t1_constant / S²⌋` modulo `VRF_order` (the reduction matters only when
/// the floor is 0). Both are in `[0, VRF_order)`. Panics if `S = 0`.
pub fn lottery_constants<S: Suite>(inferred_total_stake: u64) -> (BigUint, BigUint) {
    assert!(
        inferred_total_stake > 0,
        "lottery_constants: inferred_total_stake must be positive"
    );
    let order = vrf_order::<S>();
    let stake = BigUint::from(inferred_total_stake);
    let t0 = t0_constant::<S>() / &stake;
    let t1 = t1_constant::<S>() / (&stake * &stake);
    let t1_pub = (&order - t1) % &order;
    (t0, t1_pub)
}

/// The threshold `v · (t0 + t1_pub · v) mod VRF_order`. For `t1_pub` from
/// [`lottery_constants`] this is `(v·t0 − v²·⌊t1_constant/S²⌋) mod VRF_order`:
/// arithmetic modulo `VRF_order`, so it wraps rather than saturating once the
/// integer `v·t0 − v²·⌊t1_constant/S²⌋` becomes negative (`α ≳ 59`, far outside
/// the approximation's domain `α ≪ 1`; spec §4.4).
pub fn threshold<S: Suite>(value: u64, t0: &BigUint, t1_pub: &BigUint) -> BigUint {
    let v = BigUint::from(value);
    (&v * (t0 + t1_pub * &v)) % vrf_order::<S>()
}

/// The note of value `value` wins with `ticket` iff
/// `ticket_int(ticket) < threshold(value, t0, t1_pub)`. Panics unless `ticket`
/// has `DIGEST_LEN` elements.
pub fn wins<S: Suite>(ticket: &Digest<S::F>, value: u64, t0: &BigUint, t1_pub: &BigUint) -> bool {
    ticket_int::<S>(ticket) < threshold::<S>(value, t0, t1_pub)
}
