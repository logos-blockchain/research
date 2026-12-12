//! Tests of the encodings (spec §2): 64-bit limbs, bytes to elements, digest
//! order, ticket integer and `VRF_order`.

use num_bigint::BigUint;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_primitives::{
    Digest, EncodeError, GlP2, GlRpo, KbP2, KbRpo, Limbs, Suite, bytes_to_elems, digest_lt,
    limb_layout, ticket_int, vrf_order,
};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

fn rng() -> SmallRng {
    SmallRng::seed_from_u64(0x5eed)
}

fn elems<F: PrimeField64>(v: &[u64]) -> Vec<F> {
    v.iter().map(|&x| F::from_u64(x)).collect()
}

// ---------------------------------------------------------------- limbs

#[test]
fn limb_layout_per_field() {
    assert_eq!(limb_layout::<Goldilocks>(), (2, 32));
    assert_eq!(limb_layout::<KoalaBear>(), (4, 16));
}

#[test]
fn limbs_of_u64_max() {
    assert_eq!(
        Limbs::<Goldilocks>::from_u64(u64::MAX).0,
        elems::<Goldilocks>(&[0xFFFF_FFFF, 0xFFFF_FFFF])
    );
    assert_eq!(
        Limbs::<KoalaBear>::from_u64(u64::MAX).0,
        elems::<KoalaBear>(&[0xFFFF; 4])
    );
}

#[test]
fn limbs_are_little_endian() {
    assert_eq!(
        Limbs::<Goldilocks>::from_u64(0x1_0000_0002).0,
        elems::<Goldilocks>(&[2, 1])
    );
    assert_eq!(
        Limbs::<KoalaBear>::from_u64(0x1_0000_0002).0,
        elems::<KoalaBear>(&[2, 0, 1, 0])
    );
    assert_eq!(
        Limbs::<KoalaBear>::from_u64(0x0004_0003_0002_0001).0,
        elems::<KoalaBear>(&[1, 2, 3, 4])
    );
}

fn limbs_round_trip<F: PrimeField64>() {
    let mut rng = rng();
    let fixed = [
        0,
        1,
        0xFFFF,
        0x1_0000,
        0xFFFF_FFFF,
        0x1_0000_0000,
        0x1_0000_0002,
        1 << 63,
        u64::MAX - 1,
        u64::MAX,
    ];
    let random: Vec<u64> = (0..1000).map(|_| rng.random()).collect();
    for v in fixed.into_iter().chain(random) {
        let l = Limbs::<F>::from_u64(v);
        assert_eq!(l.to_u64(), v, "{v:#x}");
        let back = Limbs::<F>::from_elems(&l.0).expect("canonical limbs are accepted");
        assert_eq!(back, l);
        assert_eq!(back.to_u64(), v);
    }
}

#[test]
fn limbs_round_trip_goldilocks() {
    limbs_round_trip::<Goldilocks>();
}

#[test]
fn limbs_round_trip_koala_bear() {
    limbs_round_trip::<KoalaBear>();
}

fn from_elems_rejects_out_of_range_limbs<F: PrimeField64>() {
    let (n, bits) = limb_layout::<F>();
    let p = F::ORDER_U64;
    for i in 0..n {
        for bad in [1u64 << bits, (1 << bits) + 1, p - 1] {
            let mut limbs = vec![F::ZERO; n];
            limbs[i] = F::from_u64(bad);
            assert!(
                matches!(
                    Limbs::<F>::from_elems(&limbs),
                    Err(EncodeError::LimbOutOfRange)
                ),
                "limb {i} = {bad:#x}"
            );
        }
        // The largest limb is accepted.
        let mut limbs = vec![F::ZERO; n];
        limbs[i] = F::from_u64((1 << bits) - 1);
        assert!(
            Limbs::<F>::from_elems(&limbs).is_ok(),
            "limb {i} = 2^bits - 1"
        );
    }
}

#[test]
fn from_elems_rejects_out_of_range_limbs_goldilocks() {
    assert!(matches!(
        Limbs::<Goldilocks>::from_elems(&[Goldilocks::from_u64(1 << 32), Goldilocks::ZERO]),
        Err(EncodeError::LimbOutOfRange)
    ));
    from_elems_rejects_out_of_range_limbs::<Goldilocks>();
}

#[test]
fn from_elems_rejects_out_of_range_limbs_koala_bear() {
    assert!(matches!(
        Limbs::<KoalaBear>::from_elems(&[
            KoalaBear::from_u64(1 << 16),
            KoalaBear::ZERO,
            KoalaBear::ZERO,
            KoalaBear::ZERO
        ]),
        Err(EncodeError::LimbOutOfRange)
    ));
    from_elems_rejects_out_of_range_limbs::<KoalaBear>();
}

#[test]
#[should_panic(expected = "to_u64: invalid limbs")]
fn to_u64_rejects_out_of_range_limb_goldilocks() {
    let _ = Limbs(vec![Goldilocks::from_u64(1 << 32), Goldilocks::ZERO]).to_u64();
}

#[test]
#[should_panic(expected = "to_u64: invalid limbs")]
fn to_u64_rejects_out_of_range_limb_koala_bear() {
    let _ = Limbs(vec![
        KoalaBear::from_u64(1 << 16),
        KoalaBear::ZERO,
        KoalaBear::ZERO,
        KoalaBear::ZERO,
    ])
    .to_u64();
}

fn from_elems_rejects_wrong_limb_count<F: PrimeField64>() {
    let (n, _) = limb_layout::<F>();
    for len in [0, 1, n - 1, n + 1, 2 * n] {
        assert!(
            matches!(
                Limbs::<F>::from_elems(&vec![F::ZERO; len]),
                Err(EncodeError::WrongLimbCount)
            ),
            "{len} limbs"
        );
    }
}

#[test]
fn from_elems_rejects_wrong_limb_count_goldilocks() {
    from_elems_rejects_wrong_limb_count::<Goldilocks>();
}

#[test]
fn from_elems_rejects_wrong_limb_count_koala_bear() {
    from_elems_rejects_wrong_limb_count::<KoalaBear>();
}

#[test]
fn encode_error_displays() {
    assert!(!EncodeError::LimbOutOfRange.to_string().is_empty());
    assert!(!EncodeError::WrongLimbCount.to_string().is_empty());
    assert_ne!(
        EncodeError::LimbOutOfRange.to_string(),
        EncodeError::WrongLimbCount.to_string()
    );
}

// ---------------------------------------------------------------- bytes

fn le(bytes: &[u8]) -> u64 {
    bytes
        .iter()
        .rev()
        .fold(0, |acc, &b| (acc << 8) | u64::from(b))
}

#[test]
fn bytes_to_elems_chunk_sizes() {
    assert_eq!(bytes_to_elems::<Goldilocks>(b"NOTE_CM_V1").len(), 2); // 10 bytes / 7
    assert_eq!(bytes_to_elems::<KoalaBear>(b"NOTE_CM_V1").len(), 4); // 10 bytes / 3
    assert!(bytes_to_elems::<Goldilocks>(b"").is_empty());
    assert!(bytes_to_elems::<KoalaBear>(b"").is_empty());
    assert_eq!(bytes_to_elems::<Goldilocks>(&[0; 7]).len(), 1);
    assert_eq!(bytes_to_elems::<Goldilocks>(&[0; 8]).len(), 2);
    assert_eq!(bytes_to_elems::<KoalaBear>(&[0; 3]).len(), 1);
    assert_eq!(bytes_to_elems::<KoalaBear>(&[0; 4]).len(), 2);
}

#[test]
fn bytes_to_elems_values_are_little_endian() {
    let s = b"NOTE_CM_V1";
    assert_eq!(
        bytes_to_elems::<Goldilocks>(s),
        elems::<Goldilocks>(&[le(&s[0..7]), le(&s[7..10])])
    );
    assert_eq!(
        bytes_to_elems::<KoalaBear>(s),
        elems::<KoalaBear>(&[le(&s[0..3]), le(&s[3..6]), le(&s[6..9]), le(&s[9..10])])
    );
    assert_eq!(
        bytes_to_elems::<KoalaBear>(&[1, 2, 3]),
        elems::<KoalaBear>(&[0x03_02_01])
    );
}

#[test]
fn bytes_to_elems_full_chunk_is_not_reduced() {
    let gl = bytes_to_elems::<Goldilocks>(&[0xFF; 7]);
    assert_eq!(gl[0].as_canonical_u64(), (1 << 56) - 1);
    let kb = bytes_to_elems::<KoalaBear>(&[0xFF; 3]);
    assert_eq!(kb[0].as_canonical_u64(), (1 << 24) - 1);
}

// ---------------------------------------------------------------- digest order

fn digest_lt_order<S: Suite>() {
    let d = S::DIGEST_LEN;
    let p = S::F::ORDER_U64;
    let dg = |v: Vec<u64>| Digest::new::<S>(elems::<S::F>(&v));

    // First element decides.
    let mut a = vec![9; d];
    a[0] = 1;
    let mut b = vec![0; d];
    b[0] = 2;
    let (a, b) = (dg(a), dg(b));
    assert!(digest_lt(&a, &b));
    assert!(!digest_lt(&b, &a));

    // Equal first element: the second decides.
    let mut a = vec![5; d];
    a[1] = 3;
    let mut b = vec![0; d];
    b[0] = 5;
    b[1] = 4;
    let (a, b) = (dg(a), dg(b));
    assert!(digest_lt(&a, &b));
    assert!(!digest_lt(&b, &a));

    // Every element takes part: only the last one differs.
    let a = vec![7; d];
    let mut b = a.clone();
    b[d - 1] = 8;
    let (a, b) = (dg(a), dg(b));
    assert!(digest_lt(&a, &b));
    assert!(!digest_lt(&b, &a));

    // Equal digests: false both ways.
    let a = dg((0..d as u64).map(|i| (i * 0x1234_5678) % p).collect());
    assert!(!digest_lt(&a, &a.clone()));
    let z = dg(vec![0; d]);
    assert!(!digest_lt(&z, &z.clone()));

    // p − 1 at index 0 beats 0 at index 0 whatever follows: compared as
    // canonical integers, not as signed or internal (Montgomery) forms.
    let mut big = vec![0; d];
    big[0] = p - 1;
    let mut small = vec![p - 1; d];
    small[0] = 0;
    let (big, small) = (dg(big), dg(small));
    assert!(digest_lt(&small, &big));
    assert!(!digest_lt(&big, &small));

    // Small values against values near p, at every index.
    for i in 0..d {
        let mut lo = vec![0; d];
        lo[i] = 1;
        let mut hi = vec![0; d];
        hi[i] = p - 1;
        let (lo, hi) = (dg(lo), dg(hi));
        assert!(digest_lt(&lo, &hi), "index {i}");
        assert!(!digest_lt(&hi, &lo), "index {i}");
    }

    // Agrees with lexicographic order on canonical integers.
    let mut rng = rng();
    for _ in 0..500 {
        let x: Vec<u64> = (0..d).map(|_| rng.random::<u64>() % 3).collect();
        let y: Vec<u64> = (0..d).map(|_| rng.random::<u64>() % 3).collect();
        assert_eq!(
            digest_lt(&dg(x.clone()), &dg(y.clone())),
            x < y,
            "{x:?} {y:?}"
        );
    }
}

#[test]
fn digest_lt_goldilocks() {
    digest_lt_order::<GlP2>();
}

#[test]
fn digest_lt_koala_bear() {
    digest_lt_order::<KbP2>();
}

#[test]
#[should_panic(expected = "digest_lt: digests must have the same length")]
fn digest_lt_rejects_length_mismatch() {
    let a = Digest(vec![Goldilocks::ZERO; 4]);
    let b = Digest(vec![Goldilocks::ZERO; 3]);
    let _ = digest_lt(&a, &b);
}

// ---------------------------------------------------------------- tickets

fn p_big<S: Suite>() -> BigUint {
    BigUint::from(S::F::ORDER_U64)
}

#[test]
fn vrf_order_is_p_to_the_ticket_limbs() {
    let gl = p_big::<GlP2>();
    let kb = p_big::<KbP2>();
    // k = 3 (Goldilocks, ≈ 2^192.0), 5 (KoalaBear, ≈ 2^154.9): the order-2
    // term does not floor to 0 at realistic stake.
    assert_eq!(vrf_order::<GlP2>(), gl.pow(3));
    assert_eq!(vrf_order::<GlRpo>(), gl.pow(3));
    assert_eq!(vrf_order::<KbP2>(), kb.pow(5));
    assert_eq!(vrf_order::<KbRpo>(), kb.pow(5));
    assert_eq!(vrf_order::<GlP2>().bits(), 192);
    assert_eq!(vrf_order::<KbP2>().bits(), 155);
}

#[test]
fn ticket_int_is_base_p_of_first_limbs() {
    let gl = p_big::<GlP2>();
    let d = Digest::new::<GlP2>(elems(&[1, 2, 3, 4]));
    assert_eq!(
        ticket_int::<GlP2>(&d),
        BigUint::from(1u32) + 2u32 * &gl + 3u32 * gl.pow(2)
    );

    let kb = p_big::<KbP2>();
    let d = Digest::new::<KbP2>(elems(&[1, 2, 3, 4, 5, 6, 7, 8, 9]));
    let expected = (0..5u32).fold(BigUint::ZERO, |acc, i| acc + (i + 1) * kb.pow(i));
    assert_eq!(ticket_int::<KbP2>(&d), expected);
}

fn ticket_int_below_vrf_order<S: Suite>() {
    let p = S::F::ORDER_U64;
    let max = Digest::new::<S>(vec![S::F::from_u64(p - 1); S::DIGEST_LEN]);
    assert_eq!(ticket_int::<S>(&max), vrf_order::<S>() - 1u32);
    let zero = Digest::new::<S>(vec![S::F::ZERO; S::DIGEST_LEN]);
    assert_eq!(ticket_int::<S>(&zero), BigUint::ZERO);

    let mut rng = rng();
    for _ in 0..200 {
        let d = Digest::new::<S>(
            (0..S::DIGEST_LEN)
                .map(|_| S::F::from_u64(rng.random::<u64>() % p))
                .collect(),
        );
        assert!(ticket_int::<S>(&d) < vrf_order::<S>());
    }
}

#[test]
fn ticket_int_below_vrf_order_all_suites() {
    ticket_int_below_vrf_order::<GlP2>();
    ticket_int_below_vrf_order::<GlRpo>();
    ticket_int_below_vrf_order::<KbP2>();
    ticket_int_below_vrf_order::<KbRpo>();
}

#[test]
#[should_panic(expected = "ticket_int: digest must have DIGEST_LEN elements")]
fn ticket_int_rejects_wrong_length() {
    let _ = ticket_int::<GlP2>(&Digest(vec![Goldilocks::ONE; 1]));
}
