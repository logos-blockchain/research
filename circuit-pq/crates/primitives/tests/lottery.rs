//! Tests of the lottery (spec §4): pinned constants, `t0` / `t1_pub`, the
//! threshold and its wrap modulo `VRF_order`, and `wins`.

use num_bigint::{BigInt, BigUint, Sign};
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_primitives::{
    Digest, GlP2, GlRpo, KbP2, KbRpo, Suite, lottery_constants, t0_constant, t1_constant,
    threshold, vrf_order, wins,
};

/// A small `inferred_total_stake` (23.5e9 LEPTA, 23.5 LOGOS), at which the wrap
/// point `≈ 59·S` and `1000·S` are 64-bit values.
const STAKE: u64 = 23_500_000_000;

/// Realistic `inferred_total_stake`s in LEPTA (1 LOGOS = 10^9 LEPTA, hard cap
/// 10^19, staking target 3·10^18; logos-lips `overview-cryptoeconomics.md`,
/// `block-rewards.md`): spec §4.3.
const REALISTIC_STAKES: [u64; 4] = [
    100_000_000_000_000_000,
    1_000_000_000_000_000_000,
    3_000_000_000_000_000_000,
    10_000_000_000_000_000_000,
];

fn hex(s: &str) -> BigUint {
    BigUint::parse_bytes(s.as_bytes(), 16).expect("hex")
}

/// `x / VRF_order` as an `f64`, for `x < VRF_order`.
fn ratio<S: Suite>(x: &BigUint) -> f64 {
    let scaled = (x << 96u32) / vrf_order::<S>();
    u128::try_from(&scaled).expect("x < VRF_order") as f64 / 2f64.powi(96)
}

/// `x mod m` in `[0, m)` for a signed `x`.
fn mod_floor(x: &BigInt, m: &BigUint) -> BigUint {
    let m = BigInt::from(m.clone());
    let r = ((x % &m) + &m) % &m;
    r.to_biguint().expect("non-negative")
}

// ---------------------------------------------------------------- constants

/// Pinned hex: the output of `python3 scripts/lottery_constants.py`.
/// Goldilocks `VRF_order = p^3`, KoalaBear `p^5` (the least `k` whose `t1`
/// floor stays negligible at realistic stake, below).
const GL_T0: &str = "8adc5a7a106312e7c452375836769e7ca39841ddcd70943";
const GL_T1: &str = "25a9279c0eb3fb051d88cdb7e86982d43c6846b4addde6";
const KB_T0: &str = "42c2a3165c2a2ce5ba6744771b2ccf66ab16d3";
const KB_T1: &str = "121b316371f3571ccaf59b8c4eda12b774f35";

#[test]
fn constants_equal_script_output() {
    for (t0, t1) in [
        (t0_constant::<GlP2>(), t1_constant::<GlP2>()),
        (t0_constant::<GlRpo>(), t1_constant::<GlRpo>()),
    ] {
        assert_eq!(t0, hex(GL_T0));
        assert_eq!(t1, hex(GL_T1));
    }
    for (t0, t1) in [
        (t0_constant::<KbP2>(), t1_constant::<KbP2>()),
        (t0_constant::<KbRpo>(), t1_constant::<KbRpo>()),
    ] {
        assert_eq!(t0, hex(KB_T0));
        assert_eq!(t1, hex(KB_T1));
    }
}

/// Sanity of the pinned constants against `f64`: `t0_constant / VRF_order ≈
/// −ln(1−f)`, `t1_constant / VRF_order ≈ ln²(1−f) / 2`.
fn constants_match_f64<S: Suite>() {
    let ln = (-1.0f64 / 30.0).ln_1p();
    let rel = |a: f64, b: f64| ((a - b) / b).abs();
    assert!(rel(ratio::<S>(&t0_constant::<S>()), -ln) < 1e-12);
    assert!(rel(ratio::<S>(&t1_constant::<S>()), ln * ln / 2.0) < 1e-12);
}

#[test]
fn constants_match_f64_all_suites() {
    constants_match_f64::<GlP2>();
    constants_match_f64::<GlRpo>();
    constants_match_f64::<KbP2>();
    constants_match_f64::<KbRpo>();
}

// ---------------------------------------------------------------- t0, t1_pub

fn lottery_constants_formula<S: Suite>() {
    let (t0, t1_pub) = lottery_constants::<S>(STAKE);
    let s = BigUint::from(STAKE);
    assert_eq!(t0, t0_constant::<S>() / &s);
    assert_eq!(t1_pub, vrf_order::<S>() - t1_constant::<S>() / (&s * &s));
}

#[test]
fn lottery_constants_formula_all_suites() {
    lottery_constants_formula::<GlP2>();
    lottery_constants_formula::<GlRpo>();
    lottery_constants_formula::<KbP2>();
    lottery_constants_formula::<KbRpo>();
}

/// `⌊t1_constant / S²⌋ > 0` for every 64-bit `S` (`t1_constant > (2^64 − 1)²`),
/// so the order-2 term never vanishes (stake is counted in LEPTA): at the hard cap 10^19 and at
/// `u64::MAX`, `t1_pub = VRF_order − ⌊t1_constant / S²⌋` is not reduced to 0.
fn t1_never_floors_to_zero<S: Suite>() {
    assert!(t1_constant::<S>() > BigUint::from(u64::MAX).pow(2));
    for stake in [10_000_000_000_000_000_000, u64::MAX] {
        let s = BigUint::from(stake);
        let t1 = t1_constant::<S>() / (&s * &s);
        assert!(t1 > BigUint::ZERO, "{}: t1 = 0 at S = {stake}", S::NAME);
        let (_, t1_pub) = lottery_constants::<S>(stake);
        assert_eq!(t1_pub, vrf_order::<S>() - t1);
    }
}

#[test]
fn t1_never_floors_to_zero_all_suites() {
    t1_never_floors_to_zero::<GlP2>();
    t1_never_floors_to_zero::<GlRpo>();
    t1_never_floors_to_zero::<KbP2>();
    t1_never_floors_to_zero::<KbRpo>();
}

#[test]
#[should_panic(expected = "lottery_constants: inferred_total_stake must be positive")]
fn lottery_constants_rejects_zero_stake() {
    let _ = lottery_constants::<GlP2>(0);
}

// ---------------------------------------------------------------- threshold

fn threshold_of_zero_is_zero<S: Suite>() {
    let (t0, t1_pub) = lottery_constants::<S>(STAKE);
    assert_eq!(threshold::<S>(0, &t0, &t1_pub), BigUint::ZERO);
}

#[test]
fn threshold_of_zero_is_zero_all_suites() {
    threshold_of_zero_is_zero::<GlP2>();
    threshold_of_zero_is_zero::<GlRpo>();
    threshold_of_zero_is_zero::<KbP2>();
    threshold_of_zero_is_zero::<KbRpo>();
}

/// For `v = S/20`, `threshold / VRF_order` is within a relative `1e-6` of
/// `φ_f(1/20) = 1 − (1−f)^(1/20)`, at the small `STAKE` and at every realistic
/// stake in LEPTA (with `VRF_order = p^2 / p^4` it was `8.5e-4` from
/// `S = 10^18`). Reference in `f64`, as `−expm1(ln_1p(−f) / 20)` (no
/// cancellation); the order-2 Taylor error at `α = 1/20` is about `−4.8e-7`
/// relative, and the integer floors add at most `3.1e-9` (KoalaBear, `S = 10^19`).
fn threshold_approximates_phi<S: Suite>() {
    let want = -((-1.0f64 / 30.0).ln_1p() / 20.0).exp_m1();
    for stake in std::iter::once(STAKE).chain(REALISTIC_STAKES) {
        let (t0, t1_pub) = lottery_constants::<S>(stake);
        let got = ratio::<S>(&threshold::<S>(stake / 20, &t0, &t1_pub));
        let rel = ((got - want) / want).abs();
        assert!(
            rel < 1e-6,
            "{}: S = {stake}: relative error {rel:e}",
            S::NAME
        );
    }
}

#[test]
fn threshold_approximates_phi_all_suites() {
    threshold_approximates_phi::<GlP2>();
    threshold_approximates_phi::<GlRpo>();
    threshold_approximates_phi::<KbP2>();
    threshold_approximates_phi::<KbRpo>();
}

/// Wrap: for `v ≫ S`, `v·t0 < v²·⌊t1_constant/S²⌋` and the threshold is
/// `(v·t0 − v²·⌊t1_constant/S²⌋) mod VRF_order`, computed here with signed
/// integers. At `S = STAKE` and `S = 10^17` (the wrap point `≈ 59·S` is below
/// the hard cap 10^19 only for `S ≤ 1.7·10^17`); also for `v = u64::MAX`.
fn threshold_wraps<S: Suite>() {
    for stake in [STAKE, 100_000_000_000_000_000] {
        let (t0, t1_pub) = lottery_constants::<S>(stake);
        let s = BigUint::from(stake);
        let t1 = BigInt::from(t1_constant::<S>() / (&s * &s));
        let t0_signed = BigInt::from(t0.clone());
        let vs = [Some(60 * stake), stake.checked_mul(1000), Some(u64::MAX)];
        for v in vs.into_iter().flatten() {
            let vi = BigInt::from(v);
            let signed = &vi * &t0_signed - &vi * &vi * &t1;
            assert_eq!(signed.sign(), Sign::Minus, "{}: v = {v} must wrap", S::NAME);
            let got = threshold::<S>(v, &t0, &t1_pub);
            assert_eq!(
                got,
                mod_floor(&signed, &vrf_order::<S>()),
                "{}: S = {stake}, v = {v}",
                S::NAME
            );
        }
    }
}

/// The wrap point, the second zero `t0 / ⌊t1_constant/S²⌋` of
/// `v·t0 − v²·⌊t1_constant/S²⌋`, is `2/−ln(1−f) · S ≈ 59.0·S` within a relative
/// `1e-5` for every stake tested, up to the hard cap (with
/// `VRF_order = p^2 / p^4` it moved with `S`, to 69.9·S on KoalaBear at 10^17).
fn wrap_point_is_59_s<S: Suite>() {
    let want = 2.0 / -(-1.0f64 / 30.0).ln_1p();
    for stake in std::iter::once(STAKE).chain(REALISTIC_STAKES) {
        let (t0, _) = lottery_constants::<S>(stake);
        let s = BigUint::from(stake);
        let t1 = t1_constant::<S>() / (&s * &s);
        // (t0 / t1) / S, scaled by 2^32 and read as an integer.
        let scaled = (t0 << 32u32) / (t1 * &s);
        let got = u64::try_from(&scaled).expect("≈ 59·2^32") as f64 / 2f64.powi(32);
        let rel = ((got - want) / want).abs();
        assert!(rel < 1e-5, "{}: S = {stake}: wrap at {got}·S", S::NAME);
    }
}

#[test]
fn wrap_point_is_59_s_all_suites() {
    wrap_point_is_59_s::<GlP2>();
    wrap_point_is_59_s::<GlRpo>();
    wrap_point_is_59_s::<KbP2>();
    wrap_point_is_59_s::<KbRpo>();
}

#[test]
fn threshold_wraps_all_suites() {
    threshold_wraps::<GlP2>();
    threshold_wraps::<GlRpo>();
    threshold_wraps::<KbP2>();
    threshold_wraps::<KbRpo>();
}

// ---------------------------------------------------------------- wins

fn digest<S: Suite>(e: S::F) -> Digest<S::F> {
    Digest::new::<S>(vec![e; S::DIGEST_LEN])
}

fn wins_cases<S: Suite>() {
    let (t0, t1_pub) = lottery_constants::<S>(STAKE);
    // Ticket 0 (first TICKET_LIMBS elements zero, the rest not): wins for v > 0.
    let mut zero_ticket = digest::<S>(S::F::NEG_ONE);
    zero_ticket.0[..S::TICKET_LIMBS].fill(S::F::ZERO);
    assert!(wins::<S>(&zero_ticket, 1, &t0, &t1_pub));
    assert!(wins::<S>(&zero_ticket, STAKE / 20, &t0, &t1_pub));
    // v = 0: threshold 0, nothing wins.
    assert!(!wins::<S>(&zero_ticket, 0, &t0, &t1_pub));
    // The greatest ticket, VRF_order − 1, loses for v = S/20.
    assert!(!wins::<S>(
        &digest::<S>(S::F::NEG_ONE),
        STAKE / 20,
        &t0,
        &t1_pub
    ));
}

#[test]
fn wins_all_suites() {
    wins_cases::<GlP2>();
    wins_cases::<GlRpo>();
    wins_cases::<KbP2>();
    wins_cases::<KbRpo>();
}

/// `wins` is `ticket_int < threshold`: the ticket equal to the threshold loses,
/// one below wins.
fn wins_boundary<S: Suite>() {
    let (t0, t1_pub) = lottery_constants::<S>(STAKE);
    let v = STAKE / 20;
    let t = threshold::<S>(v, &t0, &t1_pub);
    let p = BigUint::from(S::F::ORDER_U64);
    let ticket_of = |mut x: BigUint| {
        let mut d = digest::<S>(S::F::ZERO);
        for e in &mut d.0[..S::TICKET_LIMBS] {
            *e = S::F::from_u64(u64::try_from(&x % &p).expect("limb < p"));
            x /= &p;
        }
        d
    };
    assert!(!wins::<S>(&ticket_of(t.clone()), v, &t0, &t1_pub));
    assert!(wins::<S>(&ticket_of(t - 1u32), v, &t0, &t1_pub));
}

#[test]
fn wins_boundary_all_suites() {
    wins_boundary::<GlP2>();
    wins_boundary::<KbP2>();
}
