# logos-blockchain-circuits-pq

Research redesign of the Logos blockchain circuits (Proof of Leadership, ZKTransfer, Proof of Quota) as post-quantum, hash-based STARK statements over Goldilocks and KoalaBear, with Poseidon2 and Rescue-Prime Optimized as the only hashes. The normative statement specification is [`spec/pq-statements.md`](spec/pq-statements.md).

## Workspace

- `crates/primitives`: the four suites (`gl-p2`, `gl-rpo`, `kb-p2`, `kb-rpo`), the tagged sponge, Jive, Merkle paths, encodings.
- `crates/statements`: the native reference of the three statements and the test vectors (`vectors/`).
- `crates/air`: the Plonky3 hash AIRs (round-per-row permutations, sponge and Jive with the constant lanes of spec §2.6 O4) and the suite proof-hash configurations.
- `crates/circuit`: the statement AIRs — a wire / gate / byte-range circuit builder on one batch-STARK AIR per statement and suite, the integer and digest gadgets of spec §2.6, and the ZKTransfer, PoL and PoQ circuits (`statements::{transfer, pol, poq}`, with `Prepared*` circuits that build the circuit and its key once).
- `crates/prover`: prover A — the spec §1.5 proof hash and transcript as Plonky3 types, and the zero-knowledge configuration (`ZkConfig`: hiding FRI PCS, public preprocessed salts so that a verifier rebuilds the key, hedged per-proof randomness, the replay-and-retry loop on `α` and `ζ`), the transcript binding of spec §2.6 O6 (`Binding`: statement ID, suite, configuration, circuit digest, byte inputs at their fixed length) and the three statements in zero knowledge (`pq_prover::statements`). The non-ZK `suite_config` path of `crates/circuit` is the unbound plan 2b baseline.
- `crates/security`: the calculator of prover A (version 2) — soundness in three regimes (proven-UDR, proven-JB, conjectured random words) from Plonky3's `p3-security` terms with `log2|F|` floored, BCIKS20's Johnson curve bound for proven-JB on Goldilocks, the hash term derived from the proof-hash configuration and added to the algebraic terms (the composed level, capped at the permutations' 128-bit design level), per-site grinding, the quantum estimate and the zero-knowledge terms (`assess`); the fewest queries and least grinding reaching 128 bits (`tune`); the expected proof bytes (`size::size`).
- `crates/bench`: the benchmark matrix of prover A in zero knowledge (`pq-bench`, binary `matrix`): every statement, suite, extension, regime and FRI shape sized to 128 classical bits by `pq-security`, then proven, verified with a rebuilt key and measured with both bulk generators in child processes (one thread and the pool, both pinned to the performance cores); resumable CSV, progress log in `target/pq-bench/progress.log`.

## Plan 2c: prover A in zero knowledge

Plan 2c delivered:

- **The zero-knowledge prover** (`crates/prover`): Plonky3's batch STARK with the hiding FRI PCS, salts of 3 Goldilocks or 5 KoalaBear elements per leaf, public preprocessed salts (a verifier rebuilds the key from the statement, the suite and the configuration), per-attempt randomness hedged on the statement, the witness and fresh OS entropy (`PROOF_RNG_V1`, spec §1.5) and drawn from a bulk generator keyed by the hedge and computed in parallel (counter-mode Poseidon2 `PROOF_RNG_CTR_V1` or ChaCha12, spec §1.5), a replay-and-retry loop that rejects `α` in a proper subfield and `ζ` in the trace domain or the LDE coset, the spec §1.5 proof hash, and the transcript binding of spec §2.6 O6. Every statement proves and verifies in zero knowledge on every suite with GL³, GL⁵, KB⁵ or KB⁸.
- **The calculator** (`crates/security`): soundness in three regimes, per-site grinding checked against the transcript, the quantum estimate, the zero-knowledge target D4 (below), the fewest queries reaching 128 bits, and the expected proof bytes (worst error +2.93 % over the 506 measured configurations, mean absolute error 0.3–0.6 %).
- **The benchmark matrix** (`crates/bench`, [`docs/benchmarks/2026-12-09-prover-a-matrix.md`](docs/benchmarks/2026-12-09-prover-a-matrix.md)): every statement, suite, extension, regime and FRI shape sized to 128 classical bits and measured, with a sweep of the FRI shape (arity, final polynomial, cap, blowup up to 128). The smallest ZKTransfer and PoL proofs per regime of the AIR optimization's configurations, re-pinned on calculator v2 and measured with the fast prover ([2026-12-10](docs/benchmarks/2026-12-10-prover-a-fast.md#calculator-v2); the 2026-12-09 figures were calculator v1's, and its proven-JB row, gl-rpo GL³ with 33 queries, reaches only 123.45 bits under v2):

  | regime | ZKTransfer | PoL | configuration | prove, 16 threads |
  |---|---:|---:|---|---:|
  | proven-UDR (BCIKS20 unique decoding, peer-reviewed) | 413 774 B | 416 003 B | kb-rpo KB⁵, ρ = 1/16, arity 8, final polynomial 128, 123 queries | 0.67 / 0.68 s |
  | proven-JB on KoalaBear (DKT26 line count, preprint, extended to the batching curves by an unreviewed derivation; BCIKS20 gives 101.63 bits there) | 166 483 B | 167 089 B | kb-rpo KB⁵, ρ = 1/128, arity 8, final polynomial 128, 35 queries, grinding batch 16, commit 10 per round | 4.6 / 4.7 s |
  | proven-JB on Goldilocks (BCIKS20 Johnson curve bound, peer-reviewed) | 167 955 B | 168 459 B | gl-rpo GL³, ρ = 1/128, arity 8, final polynomial 128, 34 queries, grinding batch 9, commit 3 per round | 11.1 / 10.9 s |
  | conjectured (random-words heuristic, not a proof) | 91 045 B | 91 687 B | kb-rpo KB⁵, ρ = 1/128, arity 8, final polynomial 128, 17 queries, batch grinding 2 | 4.5 / 4.6 s |

  The regime decides the size far more than the suite; the FRI shape is worth 21–28 %, and larger blowups trade prove time for bytes.
- **The zero-knowledge claim** (D4, [accounting](docs/benchmarks/2026-12-09-prover-a-matrix.md#zero-knowledge-accounting)): checked per proof and per random-oracle query (`Q_P = q = 1`, `q` the distinguisher's queries to the proof hash), i.e. salts `s ≥ 128 + log2 L`, the binding rule. Over `Q_P` proofs and `q` queries the bound degrades by the factor `Q_P·q`; at the largest `L` measured, the calculator leaves a salt margin of 40.95 bits on Goldilocks and 3.95 bits on KoalaBear for it. The retry loop's excluded events (`α` in a proper subfield, `ζ` in the trace domain or the LDE coset) are handled by rejection sampling and cost no statistical distance; the abort after 8 rejected attempts (at most `2^-991.6`) is in the total. ChaCha12 in the hiding PCS and the bulk generator (counter-mode Poseidon2 as a PRF, or ChaCha12 as a PRG) are computational assumptions.
- **The AIR optimization** ([options](docs/benchmarks/2026-12-09-air-options.md), results in the matrix document's [AIR optimization](docs/benchmarks/2026-12-09-prover-a-matrix.md#air-optimization) section): RPO checked one round per row at degree 4, compressed schedule columns, degree-1 port values on kb-rpo. 6–11 % fewer bytes and about half the prove time; statement IDs are now `v2`.
- **The trace maps** ([`docs/benchmarks/2026-12-09-trace-maps.md`](docs/benchmarks/2026-12-09-trace-maps.md)): where each statement's trace goes by component, on every suite, with the proof bytes per part.
- **ZKTransfer capacity as a parameter** (`TransferShape`, `transfer_circuit_for` in `crates/circuit`): `(4, 8)` inputs and outputs stays the default, as the spec fixes it; at the same proof size Goldilocks fits `(5, 9)` or `(4, 24)` and KoalaBear `(4, 17)` ([capacity at equal proof size](docs/benchmarks/2026-12-09-air-options.md#capacity-at-equal-proof-size)). Another default needs a change of the logos-lips specification.

Open:

- the written zero-knowledge proof and its Lean formalization, at the very end and for the retained scheme only (prover A or prover B);
- the review round;
- prover B, the project's own STARK.

The cost tables of 2026-12-07 ([hash AIRs](docs/benchmarks/2026-12-07-hash-air-costs.md)) and 2026-12-08 ([statement AIRs](docs/benchmarks/2026-12-08-statement-air-costs.md)) are preliminary (non-ZK, untuned FRI parameters, no security claim) and describe the AIR before the optimization. The security review of the statement layer is internal and not published; the code and the documents cite it as "security review §x".

## Verification

```sh
cargo test --workspace
cargo test --release -p pq-prover -p pq-circuit -p pq-security -p pq-bench -p pq-air -p pq-statements   # the proving tests (ignored in debug builds)
cargo clippy --workspace --all-targets -- -D warnings
cargo clippy --workspace --all-targets --all-features -- -D warnings
cargo fmt --check
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --workspace
python3 scripts/lottery_constants.py   # lottery constants and error tables (spec §4.1, §4.3)
python3 scripts/rpo_kat.py             # independent RPO known-answer vectors (spec §1.1)
```

The release run of `pq-bench` proves a sample of the matrix and verifies each proof with a rebuilt key; `pq-bench` also checks that the fast-prover CSV, its document's wallet table and the trace maps match the calculator and the generator; the 2026-12-09 CSVs are calculator v1's and are only checked for their row sets.

`lottery_constants.py` needs `mpmath` (`pip install mpmath`).

`cargo run -p pq-statements --bin gen_vectors -- vectors` regenerates `vectors/`.

Benchmarks and cost tables:

```sh
RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-air --features parallel,test-config --bin hash_costs
RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-circuit --features costs,parallel --bin statement_costs
RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-bench --bin matrix     # every section, both generators; hours; resumable
RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-bench --bin matrix -- --repin docs/benchmarks/2026-12-10-prover-a-fast.csv   # re-pin on the current calculator
cargo run --release -p pq-bench --bin matrix -- --markdown                          # the 2026-12-10 document's tables (--csv 2026-12-09-prover-a-matrix: the 2026-12-09 document's)
cargo run --release -p pq-bench --bin trace_map                                    # the trace maps (images and document)
```

A run measures every section on the current AIR (the AIR optimization's configurations picked from the committed matrix CSV) with both bulk generators, the pool and the one-thread children pinned to the performance cores, into `docs/benchmarks/2026-12-10-prover-a-fast.csv` ([setup](docs/benchmarks/2026-12-10-prover-a-fast.md)), and skips the rows that CSV already holds (except the rows `--repin` cleared: a re-pin on a new calculator keeps the measurement of a row whose configuration it leaves unchanged and clears the others); `--keys` measures named rows only (into `target/pq-bench/` unless `--csv` is given), `--csv` and `--out` write elsewhere. The dated CSVs of 2026-12-09 (`2026-12-09-prover-a-matrix.csv`, the AIR before the optimization, and `2026-12-09-prover-a-air-opt.csv`) are kept as they are.

Benchmarks and cost tables are built with `RUSTFLAGS="-C target-cpu=native"`: the target's vector features turn on Plonky3's packed fields (AVX2 or AVX-512 on x86_64, NEON on aarch64), and with them the packed suite permutations of the proof hash (Poseidon2 through Plonky3's packed Poseidon2, `kb-rpo` through `pq_primitives::CirculantRpo`; `gl-rpo` stays scalar lane by lane, as AVX2 packed Goldilocks multiplication does not beat scalar). Without the flag the packing has width 1 on x86_64 and the proof hash runs on scalars (on aarch64 NEON is a baseline feature, so the default build already packs 2 Goldilocks / 4 KoalaBear lanes); proofs are the same bytes either way. The tests pass in both builds (`RUSTFLAGS="-C target-cpu=native" cargo test --release -p pq-air -p pq-prover -p pq-circuit` runs the packed tests at the SIMD width).
