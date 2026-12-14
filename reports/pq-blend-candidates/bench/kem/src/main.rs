// Hybrid KEM candidates for the Blend layer key: one post-quantum KEM and one
// Diffie-Hellman group, combined as the CG framework of
// draft-irtf-cfrg-concrete-hybrid-kems does (X-Wing is its X25519 instance):
//   ss = SHA3-256(ss_PQ || ss_T || ct_T || ek_T || label)
// The decapsulation key is held expanded. Single thread, median of N runs.
use std::time::Instant;

use ml_kem::kem::{Decapsulate, Encapsulate, Kem, KeyExport};
use sha3::{Digest, Sha3_256};

fn med(name: &str, n: usize, mut f: impl FnMut()) -> f64 {
    for _ in 0..n / 10 + 1 {
        f();
    }
    let mut v: Vec<f64> = (0..n)
        .map(|_| {
            let t = Instant::now();
            f();
            t.elapsed().as_nanos() as f64 / 1e3
        })
        .collect();
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let (m, p99) = (v[n / 2], v[n * 99 / 100]);
    println!("{name:<46} median {m:>8.1} us   p99 {p99:>8.1} us");
    m
}

/// A Diffie-Hellman group. Public keys and shared secrets are byte strings as
/// they travel on the wire, so parsing and validation are inside `dh`.
trait Group {
    const NAME: &'static str;
    type Sk;
    fn keygen() -> (Self::Sk, Vec<u8>);
    fn dh(sk: &Self::Sk, pk: &[u8]) -> Vec<u8>;
}

/// A post-quantum KEM with its decapsulation key in expanded form.
trait Pq {
    const NAME: &'static str;
    type Dk;
    type Ek;
    fn keygen() -> (Self::Dk, Self::Ek, Vec<u8>);
    fn parse(ek: &[u8]) -> Self::Ek;
    fn encaps(ek: &Self::Ek) -> (Vec<u8>, Vec<u8>);
    fn decaps(dk: &Self::Dk, ct: &[u8]) -> Vec<u8>;
}

// ---------------------------------------------------------------- RustCrypto

struct X25519;
impl Group for X25519 {
    const NAME: &'static str = "X25519";
    type Sk = x25519_dalek::StaticSecret;
    fn keygen() -> (Self::Sk, Vec<u8>) {
        let sk = x25519_dalek::StaticSecret::random_from_rng(&mut rand::rng());
        let pk = x25519_dalek::PublicKey::from(&sk);
        (sk, pk.as_bytes().to_vec())
    }
    fn dh(sk: &Self::Sk, pk: &[u8]) -> Vec<u8> {
        let pk: [u8; 32] = pk.try_into().unwrap();
        sk.diffie_hellman(&x25519_dalek::PublicKey::from(pk)).as_bytes().to_vec()
    }
}

struct X448;
impl Group for X448 {
    const NAME: &'static str = "X448";
    type Sk = x448::StaticSecret;
    fn keygen() -> (Self::Sk, Vec<u8>) {
        let sk = x448::StaticSecret::random_from_rng(&mut rand::rng());
        let pk = x448::PublicKey::from(&sk);
        (sk, pk.as_bytes().to_vec())
    }
    fn dh(sk: &Self::Sk, pk: &[u8]) -> Vec<u8> {
        sk.diffie_hellman(&x448::PublicKey::from_bytes(pk).unwrap()).as_bytes().to_vec()
    }
}

macro_rules! nist_group {
    ($T:ident, $krate:ident, $name:expr) => {
        struct $T;
        impl Group for $T {
            const NAME: &'static str = $name;
            type Sk = $krate::SecretKey;
            fn keygen() -> (Self::Sk, Vec<u8>) {
                let sk = <$krate::SecretKey as $krate::elliptic_curve::Generate>::generate_from_rng(&mut rand::rng());
                // Uncompressed SEC1 point, as the concrete hybrid KEMs draft encodes it.
                let pk = sk.public_key().to_sec1_bytes().to_vec();
                (sk, pk)
            }
            fn dh(sk: &Self::Sk, pk: &[u8]) -> Vec<u8> {
                let pk = $krate::PublicKey::from_sec1_bytes(pk).unwrap();
                $krate::ecdh::diffie_hellman(sk.to_nonzero_scalar(), pk.as_affine())
                    .raw_secret_bytes()
                    .to_vec()
            }
        }
    };
}
nist_group!(P384, p384, "P-384");
nist_group!(P521, p521, "P-521");

macro_rules! mlkem {
    ($T:ident, $K:ty, $name:expr) => {
        struct $T;
        impl Pq for $T {
            const NAME: &'static str = $name;
            type Dk = ml_kem::DecapsulationKey<$K>;
            type Ek = ml_kem::EncapsulationKey<$K>;
            fn keygen() -> (Self::Dk, Self::Ek, Vec<u8>) {
                let (dk, ek) = <$K>::generate_keypair_from_rng(&mut rand::rng());
                let bytes = ek.to_bytes().to_vec();
                (dk, ek, bytes)
            }
            fn parse(ek: &[u8]) -> Self::Ek {
                use ml_kem::kem::TryKeyInit;
                // Includes the encapsulation key check of FIPS 203, Section 7.2.
                <Self::Ek>::new_from_slice(ek).unwrap()
            }
            fn encaps(ek: &Self::Ek) -> (Vec<u8>, Vec<u8>) {
                let (ct, ss) = ek.encapsulate_with_rng(&mut rand::rng());
                (ct.to_vec(), ss.to_vec())
            }
            fn decaps(dk: &Self::Dk, ct: &[u8]) -> Vec<u8> {
                dk.decapsulate_slice(ct).unwrap().to_vec()
            }
        }
    };
}
mlkem!(MlKem768, ml_kem::MlKem768, "ML-KEM-768");
mlkem!(MlKem1024, ml_kem::MlKem1024, "ML-KEM-1024");

// ------------------------------------------------------------------- AWS-LC

macro_rules! aws_group {
    ($T:ident, $alg:expr, $name:expr) => {
        struct $T;
        impl Group for $T {
            const NAME: &'static str = $name;
            type Sk = aws_lc_rs::agreement::PrivateKey;
            fn keygen() -> (Self::Sk, Vec<u8>) {
                let sk = aws_lc_rs::agreement::PrivateKey::generate(&$alg).unwrap();
                let pk = sk.compute_public_key().unwrap().as_ref().to_vec();
                (sk, pk)
            }
            fn dh(sk: &Self::Sk, pk: &[u8]) -> Vec<u8> {
                let pk = aws_lc_rs::agreement::UnparsedPublicKey::new(&$alg, pk);
                aws_lc_rs::agreement::agree(sk, pk, (), |ss| Ok(ss.to_vec())).unwrap()
            }
        }
    };
}
aws_group!(AwsX25519, aws_lc_rs::agreement::X25519, "X25519");
aws_group!(AwsP384, aws_lc_rs::agreement::ECDH_P384, "P-384");
aws_group!(AwsP521, aws_lc_rs::agreement::ECDH_P521, "P-521");

macro_rules! aws_mlkem {
    ($T:ident, $alg:expr, $name:expr) => {
        struct $T;
        impl Pq for $T {
            const NAME: &'static str = $name;
            type Dk = aws_lc_rs::kem::DecapsulationKey<aws_lc_rs::kem::AlgorithmId>;
            type Ek = aws_lc_rs::kem::EncapsulationKey<aws_lc_rs::kem::AlgorithmId>;
            fn keygen() -> (Self::Dk, Self::Ek, Vec<u8>) {
                let dk = aws_lc_rs::kem::DecapsulationKey::generate(&$alg).unwrap();
                let ek = dk.encapsulation_key().unwrap();
                let bytes = ek.key_bytes().unwrap().as_ref().to_vec();
                (dk, ek, bytes)
            }
            fn parse(ek: &[u8]) -> Self::Ek {
                aws_lc_rs::kem::EncapsulationKey::new(&$alg, ek).unwrap()
            }
            fn encaps(ek: &Self::Ek) -> (Vec<u8>, Vec<u8>) {
                let (ct, ss) = ek.encapsulate().unwrap();
                (ct.as_ref().to_vec(), ss.as_ref().to_vec())
            }
            fn decaps(dk: &Self::Dk, ct: &[u8]) -> Vec<u8> {
                dk.decapsulate(ct.into()).unwrap().as_ref().to_vec()
            }
        }
    };
}
aws_mlkem!(AwsMlKem768, aws_lc_rs::kem::ML_KEM_768, "ML-KEM-768");
aws_mlkem!(AwsMlKem1024, aws_lc_rs::kem::ML_KEM_1024, "ML-KEM-1024");

// ------------------------------------------------------------------- hybrid

fn combine(ss_pq: &[u8], ss_t: &[u8], ct_t: &[u8], ek_t: &[u8], label: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(ss_pq);
    h.update(ss_t);
    h.update(ct_t);
    h.update(ek_t);
    h.update(label);
    h.finalize().into()
}

/// Returns (encapsulation key bytes, ciphertext bytes, encaps us, decaps us).
fn hybrid<Q: Pq, G: Group>(stack: &str, n: usize) -> (usize, usize, f64, f64) {
    let label = format!("{}-{}", Q::NAME, G::NAME);
    let name = format!("{stack} {} + {}", G::NAME, Q::NAME);

    med(&format!("{name}: key generation"), n / 5, || {
        std::hint::black_box((Q::keygen(), G::keygen()));
    });
    let (dk_pq, _, ek_pq) = Q::keygen();
    let (sk_t, ek_t) = G::keygen();
    let ek = [ek_pq.as_slice(), ek_t.as_slice()].concat();
    let split = ek_pq.len();

    // The sender holds the key as the bytes of a declaration.
    let encaps = |ek: &[u8]| {
        let (ct_pq, ss_pq) = Q::encaps(&Q::parse(&ek[..split]));
        let (esk, ct_t) = G::keygen();
        let ss_t = G::dh(&esk, &ek[split..]);
        let ss = combine(&ss_pq, &ss_t, &ct_t, &ek[split..], label.as_bytes());
        ([ct_pq, ct_t].concat(), ss)
    };
    let (ct, ss) = encaps(&ek);
    let ct_split = ct.len() - ek_t.len();
    let decaps = |ct: &[u8]| {
        let ss_pq = Q::decaps(&dk_pq, &ct[..ct_split]);
        let ss_t = G::dh(&sk_t, &ct[ct_split..]);
        combine(&ss_pq, &ss_t, &ct[ct_split..], &ek_t, label.as_bytes())
    };
    assert_eq!(decaps(&ct), ss, "{name}: decapsulation disagrees");

    let e = med(&format!("{name}: encapsulate"), n, || {
        std::hint::black_box(encaps(&ek));
    });
    let d = med(&format!("{name}: decapsulate"), n, || {
        std::hint::black_box(decaps(&ct));
    });
    println!("{name}: encapsulation key {} B, ciphertext {} B\n", ek.len(), ct.len());
    (ek.len(), ct.len(), e, d)
}

fn group<G: Group>(stack: &str, n: usize) {
    let (sk, pk) = G::keygen();
    med(&format!("{stack} {}: key generation", G::NAME), n, || {
        std::hint::black_box(G::keygen());
    });
    med(&format!("{stack} {}: shared secret", G::NAME), n, || {
        std::hint::black_box(G::dh(&sk, &pk));
    });
}

fn pq<Q: Pq>(stack: &str, n: usize) {
    let (dk, ek, bytes) = Q::keygen();
    let (ct, _) = Q::encaps(&ek);
    med(&format!("{stack} {}: key generation", Q::NAME), n, || {
        std::hint::black_box(Q::keygen());
    });
    med(&format!("{stack} {}: key check and parse", Q::NAME), n, || {
        std::hint::black_box(Q::parse(&bytes));
    });
    med(&format!("{stack} {}: encapsulate", Q::NAME), n, || {
        std::hint::black_box(Q::encaps(&ek));
    });
    med(&format!("{stack} {}: decapsulate", Q::NAME), n, || {
        std::hint::black_box(Q::decaps(&dk, &ct));
    });
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

/// The `x-wing` crate against the first test vector of revision 11 of the
/// X-Wing Internet-Draft, and its cost as the crate ships it.
fn xwing_crate(n: usize) {
    use x_wing::{DecapsulationKey, Decapsulator, KeyExport};
    let seed: [u8; 32] =
        unhex("7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26").try_into().unwrap();
    let eseed = unhex(
        "3cb1eea988004b93103cfb0aeefd2a686e01fa4a58e8a3639ca8a1e3f9ae57e2\
         35b8cc873c23dc62b8d260169afa2f75ab916a58d974918835d25e6a435085b2",
    );
    let dk = DecapsulationKey::from(seed);
    let ek = dk.encapsulation_key().clone();
    let (ct, ss) = ek.encapsulate_deterministic(eseed.as_slice().try_into().unwrap());
    let ok = ek.to_bytes()[..8] == unhex("e2236b35a8c24b39")[..]
        && ss[..] == unhex("d2df0522128f09dd8e2c92b1e905c793d8f57a54c3da25861f10bf4ca613e384")[..]
        && dk.decapsulate(&ct) == ss;
    println!("x-wing 0.1.1 against test vector 1 of draft revision 11: {}", if ok { "pass" } else { "FAIL" });
    assert!(ok);

    use ml_kem::kem::Decapsulate as _;
    med("x-wing crate: key generation from a seed", n, || {
        std::hint::black_box(DecapsulationKey::from(seed));
    });
    med("x-wing crate: encapsulate", n, || {
        std::hint::black_box(ek.encapsulate_with_rng(&mut rand::rng()));
    });
    med("x-wing crate: decapsulate (expands the seed)", n, || {
        std::hint::black_box(dk.decapsulate(&ct));
    });
    println!();
}

fn main() {
    let n = 2000;
    println!("-- x-wing crate --");
    xwing_crate(n);

    println!("-- components, RustCrypto --");
    group::<X25519>("rc", n);
    group::<X448>("rc", n);
    group::<P384>("rc", n);
    group::<P521>("rc", n / 4);
    pq::<MlKem768>("rc", n);
    pq::<MlKem1024>("rc", n);

    println!("\n-- components, AWS-LC --");
    group::<AwsX25519>("aws", n);
    group::<AwsP384>("aws", n);
    group::<AwsP521>("aws", n);
    pq::<AwsMlKem768>("aws", n);
    pq::<AwsMlKem1024>("aws", n);

    println!("\n-- hybrids, RustCrypto --");
    let mut rows = Vec::new();
    rows.push(("rc", "X25519 + ML-KEM-768 (X-Wing)", hybrid::<MlKem768, X25519>("rc", n)));
    rows.push(("rc", "X448 + ML-KEM-768", hybrid::<MlKem768, X448>("rc", n)));
    rows.push(("rc", "P-384 + ML-KEM-768", hybrid::<MlKem768, P384>("rc", n)));
    rows.push(("rc", "P-384 + ML-KEM-1024 (MLKEM1024-P384)", hybrid::<MlKem1024, P384>("rc", n)));
    rows.push(("rc", "P-521 + ML-KEM-1024", hybrid::<MlKem1024, P521>("rc", n / 4)));

    println!("-- hybrids, AWS-LC --");
    rows.push(("aws", "X25519 + ML-KEM-768 (X-Wing)", hybrid::<AwsMlKem768, AwsX25519>("aws", n)));
    rows.push(("aws", "P-384 + ML-KEM-768", hybrid::<AwsMlKem768, AwsP384>("aws", n)));
    rows.push(("aws", "P-384 + ML-KEM-1024 (MLKEM1024-P384)", hybrid::<AwsMlKem1024, AwsP384>("aws", n)));
    rows.push(("aws", "P-521 + ML-KEM-1024", hybrid::<AwsMlKem1024, AwsP521>("aws", n)));

    // Blend: three layers, 19313 bytes without a ciphertext, 124 messages read in a round.
    println!("-- summary --");
    println!("{:<4} {:<38} {:>6} {:>6} {:>8} {:>9} {:>9} {:>11}", "", "hybrid", "ek B", "ct B", "msg B", "encaps us", "decaps us", "124 dec ms");
    for (stack, name, (ek, ct, e, d)) in rows {
        println!("{stack:<4} {name:<38} {ek:>6} {ct:>6} {:>8} {e:>9.1} {d:>9.1} {:>11.1}", 19313 + 3 * ct, d * 124.0 / 1e3);
    }
}
