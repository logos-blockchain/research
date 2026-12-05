# Blend with post-quantum primitives: the layer key exchange and the layer signature

Measurements, 2026-12-05.

**Question.** The [candidate document for Blend](https://nomos-tech.notion.site/PQ-Migration-for-Logos-Blockchain-3aa261aa09df801f9ec1e4f32f9dee75) sizes a post-quantum KEM and signature for the message encapsulation, and the benchmark document beside it measures the primitives alone. Two things were left open: what one Blend layer costs with a KEM in it, and which signature fits a key that signs once.

**Result.**

- A hybrid X25519 + ML-KEM-768 layer adds 64 µs to a receiver and 3,264 bytes to a message (+17% on 18,878 bytes).
- The layer signing key is a one-time key, so the sender generates four keys per message. Key generation, not signing, decides which signature fits.
- SLH-DSA does not fit this key: 0.58 s of sender time per message for the small sets, 68 KB per message for the fast ones.
- Falcon is the smallest lattice option (6,252 bytes per message) and costs 20 ms of key generation per message.
- A one-time hash signature (LM-OTS) costs 8,944 bytes and 0.41 ms per message at W=4, or 4,720 bytes and 3.1 ms at W=8.

**Limits.** One machine, an Apple M3, not the Raspberry Pi 5 reference of the benchmark document. The layer measurement is a model built from the same primitives, not the node code, and it leaves out the Proof of Quota. No proof system was measured. The LM-OTS and FN-DSA libraries are pre-release.

## What the specification fixes

Read from `logos-lips`, branch `tl/rollup_channels` at `4552a381`.

| | | Source |
| --- | --- | --- |
| Message size | 18,878 bytes | `blend-protocol.md` |
| Layer signing key | "a one-time signature key", bound by the Proof of Quota as two 16-byte parts | `proof-of-quota.md`, Step 6 |
| Key use | "Each key is used for a single encapsulation of a message" | `blend-protocol.md` |
| Signature covers | the private header and the payload | `message-encapsulation.md`, `signing_body` |
| Layer key | X25519 between the one-time key and the node key, both converted from Ed25519 | `message-encapsulation.md` |

The counts per message are the ones of the candidate document: 3 key exchanges (one per blending header) and 4 signatures with 4 public keys (the public header and 3 blending headers).

The candidate document sizes everything against a message of 36,039 bytes. The specification has since moved to 18,878 bytes, so its percentages are roughly half of what they are now.

## Setup

| | |
| --- | --- |
| Machine | Apple M3, macOS 26.6.2, one thread, no core pinning |
| Toolchain | rustc 1.93.0, release, `lto = true`, `codegen-units = 1`, no target flags |
| Key exchange | `x25519-dalek` 2.0.1, `ml-kem` 0.2.3 |
| Signatures | `ed25519-dalek` 2.2.0, `ml-dsa` 0.1.2, `slh-dsa` 0.2.0, `fn-dsa` 0.4.0, `lms-signature` 0.1.0-rc.2 |
| Symmetric | `blake2` 0.10.6, `chacha20` 0.9.1 |
| Timing | median and 99th percentile of N runs after a warm-up; N is 2,000 to 5,000, and 10 to 30 for SLH-DSA key generation and signing |

The layer run was repeated three times, the signature run twice. Medians of key generation and signing agree within 2% between runs, medians of verification within 6%.

## 1. One layer with a hybrid KEM

The model: the receiver verifies the Ed25519 signature over the message, converts the key and computes the X25519 secret, derives a key with BLAKE2b and applies ChaCha20 to the message. The hybrid adds one ML-KEM-768 decapsulation, feeds both secrets, the ciphertext and both public keys to the hash, and the message is 3 × 1,088 bytes longer. The sender does the same for three layers, with key generation and signing.

| | Today | Hybrid | Difference |
| --- | ---: | ---: | ---: |
| Receiver, one layer | 192 µs | 256 µs | +64 µs (+33%) |
| Sender, three layers | 667 µs | 855 µs | +188 µs (+28%) |
| Message | 18,878 B | 22,142 B | +3,264 B (+17%) |

Parts, alone: Ed25519 verification over 18,878 bytes 90 µs, X25519 with the key conversion 48 µs, ML-KEM-768 encapsulation 36 µs and decapsulation 45 µs, ChaCha20 over the message 54 µs.

The candidate document counts +3,168 bytes because it replaces the 32-byte key of each layer by the ciphertext. In the hybrid the key stays, and it is the signing key in any case, so the full 1,088 bytes are added per layer.

The node also verifies a Groth16 proof per layer, which this model leaves out. The difference in the table is therefore an upper bound on the relative cost.

## 2. A signature for a key that signs once

One fresh key signs one 18,878-byte message. "4 layers" is four public keys and four signatures. "Sender" is four key generations and four signatures, by medians.

| Scheme | Public key | Signature | 4 layers | Key generation | Sign (median / p99) | Verify | Sender |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Ed25519 (today) | 32 B | 64 B | 384 B | 17 µs | 103 / 152 µs | 90 µs | 0.48 ms |
| ML-DSA-44 | 1,312 B | 2,420 B | 14,928 B | 148 µs | 0.40 / 2.0 ms | 93 µs | 2.2 ms |
| ML-DSA-65 | 1,952 B | 3,309 B | 21,044 B | 250 µs | 0.70 / 3.8 ms | 119 µs | 3.8 ms |
| ML-DSA-87 | 2,592 B | 4,627 B | 28,876 B | 346 µs | 0.77 / 4.0 ms | 161 µs | 4.5 ms |
| FN-DSA-512 | 897 B | 666 B | 6,252 B | 4.6 ms (p99 10 ms) | 0.29 / 0.47 ms | 118 µs | 19.6 ms |
| FN-DSA-1024 | 1,793 B | 1,280 B | 12,292 B | 19 ms (p99 76 ms) | 0.48 / 0.76 ms | 144 µs | 78 ms |
| SLH-DSA-SHA2-128f | 32 B | 17,088 B | 68,480 B | 0.26 ms | 6.0 ms | 397 µs | 25 ms |
| SLH-DSA-SHA2-128s | 32 B | 7,856 B | 31,552 B | 16 ms | 128 ms | 147 µs | 576 ms |
| SLH-DSA-SHA2-192f | 48 B | 35,664 B | 142,848 B | 0.39 ms | 11 ms | 629 µs | 45 ms |
| SLH-DSA-SHA2-192s | 48 B | 16,224 B | 65,088 B | 25 ms | 253 ms | 248 µs | 1.1 s |
| LM-OTS, SHA-256, W=4 | 56 B | 2,180 B | 8,944 B | 60 µs | 43 / 66 µs | 47 µs | 0.41 ms |
| LM-OTS, SHA-256, W=8 | 56 B | 1,124 B | 4,720 B | 0.51 ms | 0.26 / 0.34 ms | 0.27 ms | 3.1 ms |

The SHAKE sets of SLH-DSA are in the result files. They are about four times slower than the SHA-2 sets in this library.

The message after the key exchange change (22,142 bytes) and then the signature change. Once the signing key is no longer an Ed25519 key, a hybrid layer carries its own 32-byte X25519 key, 96 bytes more per message, not counted here.

| Scheme | Message | Against today |
| --- | ---: | ---: |
| LM-OTS W=8 | 26,478 B | 1.40× |
| FN-DSA-512 | 28,010 B | 1.48× |
| LM-OTS W=4 | 30,702 B | 1.63× |
| ML-DSA-44 | 36,686 B | 1.94× |
| ML-DSA-65 | 42,802 B | 2.27× |
| SLH-DSA-SHA2-128s | 53,310 B | 2.82× |
| SLH-DSA-SHA2-128f | 90,238 B | 4.78× |

### Reading

- **SLH-DSA.** Its size and signing time pay for a tree of 2^64 signatures per key. A key that signs once uses none of it. It suits keys that sign rarely and are verified often: the public key is 32 bytes and verification is 147 µs for the 128s set.
- **FN-DSA.** Verification and signature size are the best of the lattice schemes. Key generation is 4.6 ms with a 99th percentile of 10 ms, and four are needed per message. For a long-lived key this cost is paid once. The library signs with floating-point arithmetic: native on this machine, and an emulation elsewhere that it describes as a best effort at constant time.
- **ML-DSA.** The only final lattice signature standard. Signing has a 99th percentile five times its median, from rejection sampling. Signing is deterministic in this library, so the benchmark changes the message on every run; the first signature run did not, and is not kept.
- **LM-OTS.** The one-time signature inside LMS (RFC 8554, approved by NIST SP 800-208 as part of LMS). Signing two messages with one key breaks that key, and here the specification already gives each key one message. The public key is a 32-byte hash plus 24 bytes of identifier that a protocol could fix.
- **Binding to the Proof of Quota.** The proof binds a 32-byte key. A hash-based public key fits as it is. An ML-DSA or FN-DSA key would be bound by its hash. This is my reading of the circuit input, not something the specification states.

## Standards, as of December 2026

- FIPS 203 (ML-KEM), FIPS 204 (ML-DSA) and FIPS 205 (SLH-DSA) are final.
- FIPS 206 (FN-DSA) is not final. I found no NIST page showing a public draft. `fn-dsa` 0.4.0 warns that its keys may not match the final standard.
- [NIST SP 800-230](https://csrc.nist.gov/pubs/sp/800/230/ipd), initial public draft of April 2026, adds six SLH-DSA sets limited to 2^24 signatures per key: signatures of 3,856, 7,752 and 14,944 bytes at categories 1, 3 and 5, with slower signing. No Rust library has them yet, so they are not measured here.
- HQC is absent from the benchmark document because `liboqs` 0.15.0 ships it disabled. I found no published draft of its standard.

## Not done

- A run on the Raspberry Pi 5 with a pinned core and the reference flags.
- The same change in the node's `blend/message` crate, with the Groth16 verification next to it.
- XMSS, and LMS with a small tree.
- A proof system for the Proof of Quota.

## Reproduce

```sh
cd bench/layer && cargo run --release
cd bench/signatures && cargo run --release
```

Outputs of the runs above are in `results/`.
