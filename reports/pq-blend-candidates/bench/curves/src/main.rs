// Groth16 on larger pairing curves, and ECDSA on larger curves: sizes and single-thread times.
use std::time::Instant;
use ark_ec::pairing::Pairing;
use ark_ff::{Field, PrimeField, UniformRand};
use ark_groth16::Groth16;
use ark_relations::{lc, r1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError, Variable}};
use ark_serialize::CanonicalSerialize;
use ark_snark::SNARK;

const N: usize = 20_000; // about the Proof of Leadership (20,460 constraints)
const PUB: usize = 9;    // its number of public signals

#[derive(Clone)]
struct Chain<F: Field> { x: Option<F> }
impl<F: Field> ConstraintSynthesizer<F> for Chain<F> {
    fn generate_constraints(self, cs: ConstraintSystemRef<F>) -> Result<(), SynthesisError> {
        // x_{i+1} = x_i * x_i, N times; PUB public inputs taken along the chain
        let mut val = self.x;
        let mut var: Variable = cs.new_witness_variable(|| val.ok_or(SynthesisError::AssignmentMissing))?;
        for i in 0..N {
            let nv = val.map(|v| v * v);
            let is_pub = i >= N - PUB;
            let nvar = if is_pub { cs.new_input_variable(|| nv.ok_or(SynthesisError::AssignmentMissing))? }
                       else { cs.new_witness_variable(|| nv.ok_or(SynthesisError::AssignmentMissing))? };
            cs.enforce_constraint(lc!() + var, lc!() + var, lc!() + nvar)?;
            val = nv; var = nvar;
        }
        Ok(())
    }
}
fn med(n: usize, mut f: impl FnMut()) -> f64 {
    let mut v: Vec<f64> = (0..n).map(|_| { let t = Instant::now(); f(); t.elapsed().as_secs_f64() * 1e3 }).collect();
    v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v[n / 2]
}
fn run<E: Pairing>(name: &str) {
    let mut rng = rand::rngs::OsRng;
    let x = E::ScalarField::rand(&mut rng);
    let t = Instant::now();
    let (pk, vk) = Groth16::<E>::circuit_specific_setup(Chain::<E::ScalarField> { x: None }, &mut rng).unwrap();
    let setup = t.elapsed().as_secs_f64();
    let mut inputs = vec![]; let mut v = x;
    for i in 0..N { v = v * v; if i >= N - PUB { inputs.push(v); } }
    let mut proof = None;
    let prove = med(3, || { proof = Some(Groth16::<E>::prove(&pk, Chain { x: Some(x) }, &mut rng).unwrap()); });
    let proof = proof.unwrap();
    let pvk = Groth16::<E>::process_vk(&vk).unwrap();
    let verify = med(30, || { assert!(Groth16::<E>::verify_with_processed_vk(&pvk, &inputs, &proof).unwrap()); });
    println!("{name:<10}| r {:>3} bits | p {:>3} bits | proof {:>4} B | vk {:>5} B | prove {:>8.1} ms | verify {:>6.2} ms | setup {:>5.1} s",
        E::ScalarField::MODULUS_BIT_SIZE, <E::BaseField as Field>::BasePrimeField::MODULUS_BIT_SIZE,
        proof.compressed_size(), vk.compressed_size(), prove, verify, setup);
}
fn main() {
    println!("Groth16, {N} constraints, {PUB} public inputs, single thread");
    run::<ark_bn254::Bn254>("BN254");
    run::<ark_bls12_381::Bls12_381>("BLS12-381");
    run::<ark_bls12_377::Bls12_377>("BLS12-377");
    run::<ark_bw6_761::BW6_761>("BW6-761");
    run::<ark_mnt4_753::MNT4_753>("MNT4-753");
    run::<ark_mnt6_753::MNT6_753>("MNT6-753");

    println!("\nSignatures over an 18,878 byte message (microseconds, median of 2000)");
    let msg = vec![5u8; 18_878];
    let us = |n: usize, f: &mut dyn FnMut()| { let mut v: Vec<f64> = (0..n).map(|_| { let t = Instant::now(); f(); t.elapsed().as_nanos() as f64 / 1e3 }).collect(); v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v[n / 2] };
    {
        use ed25519_dalek::{Signer, SigningKey};
        let mut rng = rand::rngs::OsRng;
        let sk = SigningKey::generate(&mut rng); let vk = sk.verifying_key(); let sig = sk.sign(&msg);
        println!("Ed25519     | pk 32 B | sig 64 B | keygen {:>7.1} | sign {:>7.1} | verify {:>7.1}",
            us(2000, &mut || { std::hint::black_box(SigningKey::generate(&mut rng).verifying_key()); }), us(2000, &mut || { std::hint::black_box(sk.sign(&msg)); }), us(2000, &mut || { vk.verify_strict(&msg, &sig).unwrap(); }));
    }
    {
        use p384::ecdsa::{signature::{Signer, Verifier}, Signature, SigningKey, VerifyingKey};
        let mut rng = rand::rngs::OsRng;
        let sk = SigningKey::random(&mut rng); let vk = VerifyingKey::from(&sk); let sig: Signature = sk.sign(&msg);
        println!("ECDSA P-384 | pk {} B | sig {} B | keygen {:>7.1} | sign {:>7.1} | verify {:>7.1}", vk.to_encoded_point(true).len(), sig.to_bytes().len(),
            us(2000, &mut || { std::hint::black_box(VerifyingKey::from(&SigningKey::random(&mut rng))); }), us(2000, &mut || { let s: Signature = sk.sign(&msg); std::hint::black_box(s); }), us(2000, &mut || { vk.verify(&msg, &sig).unwrap(); }));
    }
    {
        use p521::ecdsa::{signature::{Signer, Verifier}, Signature, SigningKey, VerifyingKey};
        let mut rng = rand::rngs::OsRng;
        let sk = SigningKey::random(&mut rng); let vk = VerifyingKey::from(&sk); let sig: Signature = sk.sign(&msg);
        println!("ECDSA P-521 | pk 67 B | sig {} B | keygen {:>7.1} | sign {:>7.1} | verify {:>7.1}", sig.to_bytes().len(),
            us(500, &mut || { std::hint::black_box(VerifyingKey::from(&SigningKey::random(&mut rng))); }), us(500, &mut || { let s: Signature = sk.sign(&msg); std::hint::black_box(s); }), us(500, &mut || { vk.verify(&msg, &sig).unwrap(); }));
    }
}
