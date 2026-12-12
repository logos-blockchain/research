//! Tests of the bulk-randomness generators of prover A (spec §1.5, *Bulk
//! randomness*; `BulkRng`), on the four suites (both fields).
//!
//! - Counter mode: the stream served (generated ahead in packed, parallel
//!   batches, or serially from inside a rayon worker) equals the scalar
//!   reference `proof_rng_ctr_stream` keyed by the fork's hedge digest,
//!   across several batches; every field element Plonky3 samples is the next
//!   stream element (no rejection).
//! - ChaCha12: every call returns what `ChaCha12Rng::from_seed(key)` returns,
//!   the key the first 32 bytes of the fork's hedge stream, across several
//!   batches; sampled field elements are Plonky3's rejection sampling of it.
//! - Determinism (one seed, one stream), domain separation (the forks of an
//!   attempt, two attempts, the two generators and the hedge stream itself
//!   all differ) and distribution sanity (mean and low bit of the sampled
//!   elements).
//! - `fill_elements` serves what `next_element` serves, element by element,
//!   from every generator.

use chacha20::ChaCha12Rng;
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use pq_primitives::{
    GlP2, GlRpo, KbP2, KbRpo, Suite, bytes_to_elems, proof_rng_ctr_block, proof_rng_ctr_stream,
    proof_rng_stream,
};
use pq_prover::{BulkRng, ProofRng};
use rand::distr::{Distribution, StandardUniform};
use rand::{Rng, RngExt, SeedableRng};

const SEED: [u8; 32] = [0x5a; 32];

/// Elements read in the stream tests: past the first three batches (1 024,
/// 2 048, 4 096 blocks) in release builds, past the first two in debug ones.
fn stream_len<S: Suite>() -> usize {
    let blocks = if cfg!(debug_assertions) {
        3 * 1024 + 100
    } else {
        7 * 1024 + 1000
    };
    blocks * proof_rng_ctr_block::<S>()
}

/// The counter-mode stream served equals the scalar reference keyed by the
/// first `D` elements of the seed's hedge stream, sampled by Plonky3 one
/// element each; from rayon's pool and from inside a worker alike.
fn counter_matches_reference<S: Suite>()
where
    StandardUniform: Distribution<S::F>,
{
    let n = stream_len::<S>();
    let key = proof_rng_stream::<S>(&bytes_to_elems::<S::F>(&SEED), S::DIGEST_LEN);
    let blocks = n.div_ceil(proof_rng_ctr_block::<S>());
    let reference = proof_rng_ctr_stream::<S>(&key, 0, blocks);
    let sample = || {
        let mut rng = ProofRng::<S>::bulk_from_seed(SEED, BulkRng::CounterPoseidon2);
        assert_eq!(rng.bulk(), Some(BulkRng::CounterPoseidon2));
        (0..n).map(|_| rng.random()).collect::<Vec<S::F>>()
    };
    let pooled = sample();
    assert_eq!(pooled, reference[..n], "{}: pool", S::NAME);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(3)
        .build()
        .expect("a pool");
    let in_worker = pool.install(sample);
    assert_eq!(in_worker, pooled, "{}: inside a worker", S::NAME);
    // `next_element` and the words follow the same stream.
    let mut rng = ProofRng::<S>::bulk_from_seed(SEED, BulkRng::CounterPoseidon2);
    let p = S::F::ORDER_U64;
    assert_eq!(rng.next_element(), reference[0]);
    if p > u64::from(u32::MAX) {
        assert_eq!(rng.next_u64(), reference[1].as_canonical_u64());
        assert_eq!(rng.next_u32(), reference[2].as_canonical_u64() as u32);
    } else {
        let word = |x: S::F| (2 * ((x.as_canonical_u64() << 32) % p)) as u32;
        assert_eq!(rng.next_u32(), word(reference[1]));
        assert_eq!(
            rng.next_u64(),
            u64::from(word(reference[2])) | (u64::from(word(reference[3])) << 32)
        );
    }
}

/// The ChaCha12 generator is `ChaCha12Rng::from_seed(key)` call for call,
/// the key the first 32 bytes of the seed's hedge generator; its sampled
/// elements are Plonky3's sampling of that generator.
fn chacha_is_chacha12<S: Suite>()
where
    StandardUniform: Distribution<S::F>,
{
    let mut key = [0u8; 32];
    ProofRng::<S>::from_seed(SEED).fill_bytes(&mut key);
    let mut ours = ProofRng::<S>::bulk_from_seed(SEED, BulkRng::ChaCha12);
    assert_eq!(ours.bulk(), Some(BulkRng::ChaCha12));
    let mut theirs = ChaCha12Rng::from_seed(key);
    // Three batches of 1 024, 2 048 and 4 096 blocks, 16 words each, and
    // into the fourth.
    let words = if cfg!(debug_assertions) {
        60_000
    } else {
        200_000
    };
    for i in 0..words {
        match i % 5 {
            0 | 1 => assert_eq!(ours.next_u32(), theirs.next_u32(), "word {i}"),
            2 => assert_eq!(ours.next_u64(), theirs.next_u64(), "word {i}"),
            3 => {
                let (mut a, mut b) = ([0u8; 13], [0u8; 13]);
                ours.fill_bytes(&mut a);
                theirs.fill_bytes(&mut b);
                assert_eq!(a, b, "bytes {i}");
            }
            _ => {
                let (a, b): (S::F, S::F) = (ours.random(), theirs.random());
                assert_eq!(a, b, "element {i}");
            }
        }
    }
    // `next_element` is Plonky3's sampling.
    let mut ours = ProofRng::<S>::bulk_from_seed(SEED, BulkRng::ChaCha12);
    let mut theirs = ChaCha12Rng::from_seed(key);
    for _ in 0..1000 {
        let x: S::F = theirs.random();
        assert_eq!(ours.next_element(), x);
    }
}

/// One seed gives one stream; the three forks of an attempt (MMCS, FRI
/// MMCS forked from it, PCS), two attempts, the two generators and the
/// hedge stream after the counter-mode key all differ.
fn determinism_and_domains<S: Suite>() {
    const N: usize = 64;
    let take = |rng: &mut ProofRng<S>| (0..N).map(|_| rng.next_element()).collect::<Vec<_>>();
    for bulk in BulkRng::ALL {
        let a = take(&mut ProofRng::<S>::bulk_from_seed(SEED, bulk));
        let b = take(&mut ProofRng::<S>::bulk_from_seed(SEED, bulk));
        assert_eq!(a, b, "{bulk:?}: deterministic");
    }
    let f = |xs: &[u64]| xs.iter().map(|&x| S::F::from_u64(x)).collect::<Vec<_>>();
    let (binding, publics, witness) = (f(&[1, 2, 3]), f(&[4]), f(&[5, 6]));
    let mut streams = Vec::new();
    for bulk in BulkRng::ALL {
        for attempt in [0u64, 1] {
            let mut root =
                ProofRng::<S>::attempt_root(&binding, attempt, &publics, &witness, &[7; 32]);
            let mut mmcs = ProofRng::bulk_from_rng(&mut root, bulk);
            let mut fri = ProofRng::bulk_from_rng(&mut mmcs, bulk);
            let mut pcs = ProofRng::bulk_from_rng(&mut root, bulk);
            streams.push(take(&mut mmcs));
            streams.push(take(&mut fri));
            streams.push(take(&mut pcs));
        }
    }
    // The hedge stream of the seed, past the counter-mode key.
    let hedge = proof_rng_stream::<S>(&bytes_to_elems::<S::F>(&SEED), S::DIGEST_LEN + N);
    streams.push(hedge[S::DIGEST_LEN..].to_vec());
    streams.push(take(&mut ProofRng::<S>::bulk_from_seed(
        SEED,
        BulkRng::CounterPoseidon2,
    )));
    streams.push(take(&mut ProofRng::<S>::bulk_from_seed(
        SEED,
        BulkRng::ChaCha12,
    )));
    for i in 0..streams.len() {
        for j in 0..i {
            assert_ne!(streams[i], streams[j], "{}: streams {j} and {i}", S::NAME);
            // Not even one salt block (5 elements) in common at the start.
            assert_ne!(streams[i][..5], streams[j][..5]);
        }
    }
}

/// `fill_elements` serves the same elements as `next_element` called once
/// per element, from every generator (the hedge stream and both bulk
/// generators), across batch boundaries and interleaved with single draws.
fn fill_matches_next_element<S: Suite>() {
    let n = stream_len::<S>();
    let gens = |which: usize| match which {
        0 => ProofRng::<S>::from_seed(SEED),
        1 => ProofRng::<S>::bulk_from_seed(SEED, BulkRng::CounterPoseidon2),
        _ => ProofRng::<S>::bulk_from_seed(SEED, BulkRng::ChaCha12),
    };
    for which in 0..3 {
        let mut one = gens(which);
        let expected: Vec<S::F> = (0..n).map(|_| one.next_element()).collect();
        let mut filled = gens(which);
        let mut got = Vec::with_capacity(n);
        // Pieces of uneven lengths, with single draws in between.
        let mut len = 1;
        while got.len() < n {
            let take = len.min(n - got.len());
            let mut piece = vec![S::F::ZERO; take];
            filled.fill_elements(&mut piece);
            got.extend(piece);
            if got.len() < n {
                got.push(filled.next_element());
            }
            len = len * 3 + 1;
        }
        assert_eq!(got, expected, "{} generator {which}", S::NAME);
    }
}

/// The sampled elements look uniform: mean of `u / p` and frequency of the
/// low bit within `±0.01` of `1/2` over 100 000 samples (> 10 standard
/// deviations).
fn distribution_sanity<S: Suite>()
where
    StandardUniform: Distribution<S::F>,
{
    const N: usize = 100_000;
    for bulk in BulkRng::ALL {
        let mut rng = ProofRng::<S>::bulk_from_seed(SEED, bulk);
        let (mut mean, mut odd) = (0.0, 0usize);
        for _ in 0..N {
            let x: S::F = rng.random();
            let u = x.as_canonical_u64();
            mean += u as f64 / S::F::ORDER_U64 as f64;
            odd += (u & 1) as usize;
        }
        let mean = mean / N as f64;
        let odd = odd as f64 / N as f64;
        assert!(
            (mean - 0.5).abs() < 0.01,
            "{} {bulk:?}: mean {mean}",
            S::NAME
        );
        assert!((odd - 0.5).abs() < 0.01, "{} {bulk:?}: odd {odd}", S::NAME);
    }
}

macro_rules! bulk_tests {
    ($m:ident, $suite:ty) => {
        mod $m {
            use super::*;

            #[test]
            fn counter_matches_scalar_reference() {
                counter_matches_reference::<$suite>();
            }

            #[test]
            fn chacha_is_chacha12_of_the_hedge_key() {
                chacha_is_chacha12::<$suite>();
            }

            #[test]
            fn deterministic_and_domain_separated() {
                determinism_and_domains::<$suite>();
            }

            #[test]
            fn fill_equals_one_by_one() {
                fill_matches_next_element::<$suite>();
            }

            #[test]
            fn distribution() {
                distribution_sanity::<$suite>();
            }
        }
    };
}

bulk_tests!(gl_p2, GlP2);
bulk_tests!(gl_rpo, GlRpo);
bulk_tests!(kb_p2, KbP2);
bulk_tests!(kb_rpo, KbRpo);

/// The counter mode's permutation is Poseidon2 of the suite's field in
/// every suite: the RPO suites' `poseidon2_permute` is the Poseidon2
/// suite's permutation of the same field, not their own.
#[test]
fn counter_mode_is_poseidon2_in_every_suite() {
    let mut x = vec![<GlP2 as Suite>::F::ZERO; 12];
    x[1] = <GlP2 as Suite>::F::ONE;
    let (mut a, mut b) = (x.clone(), x.clone());
    GlP2::poseidon2_permute(&mut a);
    GlRpo::poseidon2_permute(&mut b);
    assert_eq!(a, b);
    let mut c = x.clone();
    GlP2::permute(&mut c);
    assert_eq!(a, c, "gl-p2: its own permutation");
    let mut d = x;
    GlRpo::permute(&mut d);
    assert_ne!(a, d, "gl-rpo: not its own permutation");
    let mut y = vec![<KbP2 as Suite>::F::ZERO; 24];
    y[3] = <KbP2 as Suite>::F::TWO;
    let (mut a, mut b) = (y.clone(), y.clone());
    KbP2::poseidon2_permute(&mut a);
    KbRpo::poseidon2_permute(&mut b);
    assert_eq!(a, b);
    let mut c = y.clone();
    KbP2::permute(&mut c);
    assert_eq!(a, c, "kb-p2: its own permutation");
    let mut d = y;
    KbRpo::permute(&mut d);
    assert_ne!(a, d, "kb-rpo: not its own permutation");
}
