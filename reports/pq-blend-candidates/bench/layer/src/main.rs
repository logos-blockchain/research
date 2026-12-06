// Cost model of one Blend layer with and without a hybrid KEM, and of one-time
// hash-based signatures (LM-OTS, RFC 8554). Single thread, median of N runs.
use std::time::Instant;
use blake2::{Blake2b512, Digest};
use chacha20::{ChaCha20, cipher::{KeyIvInit, StreamCipher}};
use ed25519_dalek::{Signer, SigningKey, Verifier};
use ml_kem::{KemCore, MlKem768, EncodedSizeUser, kem::{Decapsulate, Encapsulate}};
use rand::rngs::OsRng;
use x25519_dalek::{PublicKey, StaticSecret};
use lms_signature::ots::{LmsOtsSha256N32W4, LmsOtsSha256N32W8};
use signature3::{RandomizedSignerMut, Verifier as V3, SignatureEncoding};

const MSG: usize = 18_878; // blend-protocol.md, bytes per message
const CT: usize = 1_088;

fn med(name: &str, n: usize, mut f: impl FnMut()) -> f64 {
    for _ in 0..n / 10 + 1 { f(); }
    let mut v: Vec<f64> = (0..n).map(|_| { let t = Instant::now(); f(); t.elapsed().as_nanos() as f64 / 1e3 }).collect();
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let (m, p99) = (v[n / 2], v[n * 99 / 100]);
    println!("{name:<52} median {m:>9.1} us   p99 {p99:>9.1} us");
    m
}
fn kdf(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Blake2b512::new();
    for p in parts { h.update(p); }
    h.finalize()[..32].try_into().unwrap()
}
fn xor(key: &[u8; 32], buf: &mut [u8]) { ChaCha20::new(key.into(), &[0u8; 12].into()).apply_keystream(buf); }

macro_rules! ots { ($M:ty, $name:expr) => {{ let name = $name;
    use lms_signature::ots::SigningKey as Sk;
    let mut rng = rand_core10::UnwrapErr(getrandom04::SysRng);
    let msg = [7u8; 64];
    let seed = [9u8; 32];
    med(&format!("{name} keygen (public key from seed)"), 2000, || { std::hint::black_box(Sk::<$M>::new_from_seed(0, [1; 16], seed).public()); });
    let mut sk = Sk::<$M>::new_from_seed(0, [1; 16], seed);
    let pk = sk.public();
    let mut sig = None;
    med(&format!("{name} sign"), 2000, || { let mut k = Sk::<$M>::new_from_seed(0, [1; 16], seed); sig = Some(k.try_sign_with_rng(&mut rng, &msg).unwrap()); });
    med(&format!("{name} keygen only (subtract from sign)"), 2000, || { std::hint::black_box(Sk::<$M>::new_from_seed(0, [1; 16], seed)); });
    let sig = sk.try_sign_with_rng(&mut rng, &msg).unwrap();
    med(&format!("{name} verify"), 2000, || { pk.verify(&msg, &sig).unwrap(); });
    println!("{name} signature bytes {}", SignatureEncoding::to_vec(&sig).len());
}}; }

fn main() {
    let mut rng = OsRng;
    let n = 5000;
    // receiver keys
    let node_sk = StaticSecret::random_from_rng(rng);
    let node_pk = PublicKey::from(&node_sk);
    let (dk, ek) = MlKem768::generate(&mut rng);
    println!("ML-KEM-768 public key {} B, ciphertext {} B", ek.as_bytes().len(), CT);
    // one layer as the sender builds it
    let esk = SigningKey::generate(&mut rng);
    let epk = esk.verifying_key();
    let (ct, kss) = ek.encapsulate(&mut rng).unwrap();
    let mut body = vec![0u8; MSG];
    let mut body_h = vec![0u8; MSG + 3 * CT];
    let (mut scratch, mut scratch_h) = (body.clone(), body_h.clone());
    let sig = esk.sign(&body);

    println!("\n-- primitives --");
    let t_ver = med("Ed25519 verify_strict (public header)", n, || { epk.verify_strict(&body, &sig).unwrap(); });
    let t_dh = med("Ed25519 key -> X25519 + DH", n, || { std::hint::black_box(node_sk.diffie_hellman(&PublicKey::from(epk.to_montgomery().to_bytes()))); });
    let t_enc = med("ML-KEM-768 encaps", n, || { std::hint::black_box(ek.encapsulate(&mut rng).unwrap()); });
    let t_dec = med("ML-KEM-768 decaps", n, || { std::hint::black_box(dk.decapsulate(&ct).unwrap()); });
    let k = [3u8; 32];
    let t_x = med("ChaCha20 over 18,878 B", n, || xor(&k, &mut scratch));
    let t_xh = med("ChaCha20 over 22,142 B", n, || xor(&k, &mut scratch_h));

    println!("\n-- one layer, receiver (verify + key + decrypt) --");
    let c = med("classical", n, || {
        epk.verify_strict(&body, &sig).unwrap();
        let ss = node_sk.diffie_hellman(&PublicKey::from(epk.to_montgomery().to_bytes()));
        let key = kdf(&[b"blend", ss.as_bytes()]);
        xor(&key, &mut scratch);
    });
    let sig_h = esk.sign(&body_h);
    let h = med("hybrid X25519 + ML-KEM-768", n, || {
        epk.verify_strict(&body_h, &sig_h).unwrap();
        let ss = node_sk.diffie_hellman(&PublicKey::from(epk.to_montgomery().to_bytes()));
        let ks = dk.decapsulate(&ct).unwrap();
        let key = kdf(&[b"blend", ss.as_bytes(), ks.as_slice(), ct.as_slice(), epk.as_bytes(), node_pk.as_bytes()]);
        xor(&key, &mut scratch_h);
    });
    println!("receiver delta {:+.1} us ({:+.1}%)", h - c, (h - c) / c * 100.0);

    println!("\n-- three layers, sender (keys + key agreement + encrypt, no proofs) --");
    let npk_ed = SigningKey::generate(&mut rng).verifying_key();
    let c = med("classical", n / 5, || {
        for _ in 0..3 {
            let e = SigningKey::generate(&mut rng);
            let ss = StaticSecret::from(e.to_scalar_bytes()).diffie_hellman(&PublicKey::from(npk_ed.to_montgomery().to_bytes()));
            let key = kdf(&[b"blend", ss.as_bytes()]);
            xor(&key, &mut body);
            std::hint::black_box(e.sign(&body));
        }
    });
    let h = med("hybrid X25519 + ML-KEM-768", n / 5, || {
        for _ in 0..3 {
            let e = SigningKey::generate(&mut rng);
            let ss = StaticSecret::from(e.to_scalar_bytes()).diffie_hellman(&PublicKey::from(npk_ed.to_montgomery().to_bytes()));
            let (ct, ks) = ek.encapsulate(&mut rng).unwrap();
            let key = kdf(&[b"blend", ss.as_bytes(), ks.as_slice(), ct.as_slice(), e.verifying_key().as_bytes(), npk_ed.as_bytes()]);
            xor(&key, &mut body_h);
            std::hint::black_box(e.sign(&body_h));
        }
    });
    println!("sender delta {:+.1} us ({:+.1}%)", h - c, (h - c) / c * 100.0);
    let _ = (t_ver, t_dh, t_enc, t_dec, t_x, t_xh, kss);

    println!("\n-- one-time hash signatures (LM-OTS, SHA-256, n=32) vs Ed25519 --");
    med("Ed25519 keygen", n, || { std::hint::black_box(SigningKey::generate(&mut rng).verifying_key()); });
    let m64 = [7u8; 64];
    med("Ed25519 sign", n, || { std::hint::black_box(esk.sign(&m64)); });
    let s64 = esk.sign(&m64);
    med("Ed25519 verify_strict", n, || { epk.verify_strict(&m64, &s64).unwrap(); });
    ots!(LmsOtsSha256N32W4, "LM-OTS W4");
    ots!(LmsOtsSha256N32W8, "LM-OTS W8");
}
