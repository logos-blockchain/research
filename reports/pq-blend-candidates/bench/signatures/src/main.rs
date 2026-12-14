// Signature candidates for the Blend per-layer key: a fresh key signs one 18,878 byte
// message. Single thread, median and p99 of N runs. Sizes are read from the libraries.
use std::time::Instant;
use signature::{Signer, Verifier, SignatureEncoding, RandomizedSignerMut, Keypair};

const MSG: usize = 18_878;

fn med(n: usize, mut f: impl FnMut()) -> (f64, f64) {
    for _ in 0..(n / 10).max(1) { f(); }
    let mut v: Vec<f64> = (0..n).map(|_| { let t = Instant::now(); f(); t.elapsed().as_nanos() as f64 / 1e3 }).collect();
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    (v[n / 2], v[(n * 99 / 100).min(n - 1)])
}
fn row(name: &str, pk: usize, sig: usize, kg: (f64, f64), sg: (f64, f64), vf: (f64, f64)) {
    println!("{name:<22}|{pk:>6}|{sig:>7}|{:>8}|{:>10.1}|{:>10.1}|{:>10.1}|{:>10.1}|{:>9.1}|{:>9.1}|{:>11.1}",
        4 * (pk + sig), kg.0, kg.1, sg.0, sg.1, vf.0, vf.1, 4.0 * (kg.0 + sg.0));
}

macro_rules! slh { ($P:ty, $name:expr, $n:expr) => {{
    use slh_dsa::SigningKey;
    let mut rng = rand::rng();
    let msg = vec![5u8; MSG];
    let kg = med($n, || { std::hint::black_box(SigningKey::<$P>::new(&mut rng)); });
    let sk = SigningKey::<$P>::new(&mut rng);
    let vk = sk.verifying_key();
    let sg = med($n, || { std::hint::black_box(sk.sign(&msg)); });
    let sig = sk.sign(&msg);
    let vf = med(($n * 20).min(2000), || { vk.verify(&msg, &sig).unwrap(); });
    row($name, vk.to_bytes().len(), SignatureEncoding::to_vec(&sig).len(), kg, sg, vf);
}}; }
macro_rules! mldsa { ($P:ty, $name:expr, $pk:expr) => {{
    use ml_dsa::{SigningKey, Generate};
    let mut msg = vec![5u8; MSG];
    let kg = med(2000, || { std::hint::black_box(SigningKey::<$P>::generate()); });
    let sk = SigningKey::<$P>::generate();
    let vk = sk.verifying_key();
    let mut ctr = 0u64;
    // deterministic signing: change the message each run so the rejection loop varies
    let sg = med(4000, || { ctr += 1; msg[..8].copy_from_slice(&ctr.to_le_bytes()); std::hint::black_box(sk.sign(&msg)); });
    let sig = sk.sign(&msg);
    let vf = med(2000, || { vk.verify(&msg, &sig).unwrap(); });
    row($name, $pk, SignatureEncoding::to_vec(&sig).len(), kg, sg, vf);
}}; }
macro_rules! lmots { ($M:ty, $name:expr) => {{
    use lms_signature::ots::SigningKey as Sk;
    let mut rng = rand::rng();
    let msg = vec![5u8; MSG];
    let mut c = 0u8;
    let kg = med(2000, || { c = c.wrapping_add(1); std::hint::black_box(Sk::<$M>::new_from_seed(0, [1; 16], [c; 32]).public()); });
    let sg = med(2000, || { let mut k = Sk::<$M>::new_from_seed(0, [1; 16], [9u8; 32]); std::hint::black_box(k.try_sign_with_rng(&mut rng, &msg).unwrap()); });
    let mut sk = Sk::<$M>::new_from_seed(0, [1; 16], [9u8; 32]);
    let pk = sk.public();
    let sig = sk.try_sign_with_rng(&mut rng, &msg).unwrap();
    let vf = med(2000, || { pk.verify(&msg, &sig).unwrap(); });
    row($name, 56, SignatureEncoding::to_vec(&sig).len(), kg, sg, vf);
}}; }
fn falcon(logn: u32, name: &str) {
    use fn_dsa::*;
    let mut rng = rand08::rngs::OsRng;
    let msg = vec![5u8; MSG];
    let mut kgen = KeyPairGeneratorStandard::default();
    let mut skb = vec![0u8; sign_key_size(logn)];
    let mut vkb = vec![0u8; vrfy_key_size(logn)];
    let kg = med(300, || { kgen.keygen(logn, &mut rng, &mut skb, &mut vkb); });
    let mut sk = SigningKeyStandard::decode(&skb).unwrap();
    let mut sig = vec![0u8; signature_size(logn)];
    let sg = med(2000, || { sk.sign(&mut rng, &DOMAIN_NONE, &HASH_ID_RAW, &msg, &mut sig); });
    let dec = med(2000, || { std::hint::black_box(SigningKeyStandard::decode(&skb).unwrap()); });
    let vk = VerifyingKeyStandard::decode(&vkb).unwrap();
    let vf = med(2000, || { assert!(VerifyingKeyStandard::decode(&vkb).unwrap().verify(&sig, &DOMAIN_NONE, &HASH_ID_RAW, &msg)); });
    let _ = vk;
    row(name, vkb.len(), sig.len(), kg, sg, vf);
    println!("  ({name}: signing key decode {:.1} us, not included in sign)", dec.0);
}
fn main() {
    println!("message {MSG} B; times in microseconds; 4x = four layers (keys + signatures); sender = 4 x (keygen + sign) medians");
    println!("{:<22}|{:>6}|{:>7}|{:>8}|{:>10}|{:>10}|{:>10}|{:>10}|{:>9}|{:>9}|{:>11}", "scheme", "pk", "sig", "4x B", "keygen", "kg p99", "sign", "sign p99", "verify", "vf p99", "sender 4x");
    {
        use ed25519_dalek::SigningKey;
        let mut rng = rand08::rngs::OsRng;
        let msg = vec![5u8; MSG];
        let kg = med(5000, || { std::hint::black_box(SigningKey::generate(&mut rng).verifying_key()); });
        let sk = SigningKey::generate(&mut rng);
        let sg = med(5000, || { std::hint::black_box(ed25519_dalek::Signer::sign(&sk, &msg)); });
        let sig = ed25519_dalek::Signer::sign(&sk, &msg);
        let vk = sk.verifying_key();
        let vf = med(5000, || { vk.verify_strict(&msg, &sig).unwrap(); });
        row("Ed25519 (today)", 32, 64, kg, sg, vf);
    }
    mldsa!(ml_dsa::MlDsa44, "ML-DSA-44", 1312);
    mldsa!(ml_dsa::MlDsa65, "ML-DSA-65", 1952);
    mldsa!(ml_dsa::MlDsa87, "ML-DSA-87", 2592);
    falcon(9, "FN-DSA-512");
    falcon(10, "FN-DSA-1024");
    lmots!(lms_signature::ots::LmsOtsSha256N32W4, "LM-OTS W4 (one-time)");
    lmots!(lms_signature::ots::LmsOtsSha256N32W8, "LM-OTS W8 (one-time)");
    slh!(slh_dsa::Sha2_128f, "SLH-DSA-SHA2-128f", 30);
    slh!(slh_dsa::Shake128f, "SLH-DSA-SHAKE-128f", 30);
    slh!(slh_dsa::Sha2_192f, "SLH-DSA-SHA2-192f", 20);
    slh!(slh_dsa::Sha2_128s, "SLH-DSA-SHA2-128s", 10);
    slh!(slh_dsa::Shake128s, "SLH-DSA-SHAKE-128s", 10);
    slh!(slh_dsa::Sha2_192s, "SLH-DSA-SHA2-192s", 10);
}
