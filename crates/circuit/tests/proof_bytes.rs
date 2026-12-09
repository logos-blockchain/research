//! The bytes of a fixed statement proof are pinned: the PoL proof of the
//! committed vectors (`vectors/<suite>/pol.json`) under each suite's
//! non-ZK `suite_config` (deterministic) has the length and FNV-1a-64
//! fingerprint it had before the packed suite permutations, whatever the
//! build's packing (default or `RUSTFLAGS="-C target-cpu=native"`). The
//! batch-STARK prover commits matrices of several shapes (preprocessed,
//! main, lookup, quotient, FRI rounds) through the packed Merkle trees, so a
//! packed hash that diverged from the scalar one would change these bytes.
//! Proving: release builds only.

use std::path::PathBuf;

use pq_air::AirSuite;
use pq_circuit::statements::pol::{prove_pol, verify_pol};
use pq_circuit::{CircuitConfig, Proof, suite_config};
use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_statements::vectors::read_vectors;

fn vectors_dir<S: AirSuite>() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../vectors")
        .join(S::NAME)
}

/// FNV-1a, 64 bits: a fingerprint that does not depend on the Rust release.
fn fnv1a(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| {
        (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
    })
}

/// The PoL proof of the committed vectors under `config`, verified: its
/// serialized length and fingerprint.
fn pol_proof<S: AirSuite, SC: CircuitConfig<S>>(config: &SC) -> (usize, u64)
where
    Proof<SC>: serde::Serialize,
{
    let v = read_vectors::<S>(&vectors_dir::<S>()).expect("vectors");
    let case = &v.pol;
    let (proof, outputs) = prove_pol::<S, SC>(config, &case.public, &case.witness).expect("prover");
    assert_eq!(outputs, case.outputs);
    verify_pol::<S, SC>(config, &case.public, &outputs, &proof).expect("verifier");
    let bytes = postcard::to_allocvec(&proof).expect("serialize");
    (bytes.len(), fnv1a(&bytes))
}

#[test]
#[cfg_attr(debug_assertions, ignore = "proving: release builds only")]
fn pol_proof_bytes_unchanged() {
    let got = [
        (GlP2::NAME, pol_proof::<GlP2, _>(&suite_config::<GlP2>())),
        (GlRpo::NAME, pol_proof::<GlRpo, _>(&suite_config::<GlRpo>())),
        (KbP2::NAME, pol_proof::<KbP2, _>(&suite_config::<KbP2>())),
        (KbRpo::NAME, pol_proof::<KbRpo, _>(&suite_config::<KbRpo>())),
    ];
    for (name, (len, fingerprint)) in got {
        eprintln!("(\"{name}\", {len}, {fingerprint:#018x}),");
    }
    // Taken at the commit before the packed permutations (lane-by-lane
    // scalar permutation, scalar Merkle trees), in a default and a
    // `-C target-cpu=native` build (the same bytes).
    let expected: [(&str, usize, u64); 4] = [
        ("gl-p2", 160345, 0xebf7_65cd_af01_249c),
        // gl-rpo re-pinned with one round per row (height 4096 → 2048):
        // 149 591 bytes, 0x0886_ec0a_f368_80fb before.
        ("gl-rpo", 129699, 0x6f1d_9afa_4c66_3376),
        ("kb-p2", 166897, 0x25c0_a5a5_25e2_f4e9),
        // kb-rpo re-pinned with its folded layout (one round per row, height
        // 4096 → 2048): 139 531 bytes, 0x6503_d5a2_cd70_7a6a before.
        ("kb-rpo", 126015, 0x65d3_969e_243e_505e),
    ];
    for ((name, (len, fingerprint)), (e_name, e_len, e_fp)) in got.into_iter().zip(expected) {
        assert_eq!(name, e_name);
        assert_eq!((len, fingerprint), (e_len, e_fp), "{name}");
    }
}
