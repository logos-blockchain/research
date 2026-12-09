# logos-blockchain-circuits-pq

Research redesign of the Logos blockchain circuits (Proof of Leadership, ZKTransfer, Proof of Quota) as post-quantum, hash-based STARK statements over Goldilocks and KoalaBear, with Poseidon2 and Rescue-Prime Optimized as the only hashes. The normative statement specification is [`spec/pq-statements.md`](spec/pq-statements.md).

## Workspace

- `crates/primitives`: the four suites (`gl-p2`, `gl-rpo`, `kb-p2`, `kb-rpo`), the tagged sponge, Jive, Merkle paths, encodings.
- `crates/statements`: the native reference of the three statements and the test vectors (`vectors/`).
- `crates/air`: the Plonky3 hash AIRs (round-per-row permutations, sponge and Jive with the constant lanes of spec §2.6 O4) and the suite proof-hash configurations.
- `crates/circuit`: the statement AIRs — a wire / gate / byte-range circuit builder on one batch-STARK AIR per statement and suite, the integer and digest gadgets of spec §2.6, and the ZKTransfer, PoL and PoQ circuits (`statements::{transfer, pol, poq}`, with `Prepared*` circuits that build the circuit and its key once).
- `crates/prover`: prover A — the spec §1.5 proof hash and transcript as Plonky3 types, and the zero-knowledge configuration (`ZkConfig`: hiding FRI PCS, public preprocessed salts so that a verifier rebuilds the key, hedged per-proof randomness, the replay-and-retry loop on `α` and `ζ`), the transcript binding of spec §2.6 O6 (`Binding`: statement ID, suite, configuration, circuit digest, byte inputs at their fixed length) and the three statements in zero knowledge (`pq_prover::statements`). The non-ZK `suite_config` path of `crates/circuit` is the unbound plan 2b baseline.
- `crates/security`: the calculator of prover A — soundness in three regimes (proven-UDR, proven-JB, conjectured random words) from Plonky3's `p3-security` terms with `log2|F|` floored, the hash term derived from the proof-hash configuration, per-site grinding, the quantum estimate and the zero-knowledge terms (`assess`); the fewest queries and least grinding reaching 128 bits (`tune`); the expected proof bytes (`size::size`).
- `crates/bench`: the benchmark matrix of prover A in zero knowledge (`pq-bench`, binary `matrix`): every statement, suite, extension, regime and FRI shape sized to 128 classical bits by `pq-security`, then proven, verified with a rebuilt key and measured, one child process per row; resumable CSV, progress log in `target/pq-bench/progress.log`.

Preliminary cost tables (non-ZK, untuned FRI parameters, no security claim): [`docs/benchmarks/2026-12-07-hash-air-costs.md`](docs/benchmarks/2026-12-07-hash-air-costs.md) (hash AIRs), [`docs/benchmarks/2026-12-08-statement-air-costs.md`](docs/benchmarks/2026-12-08-statement-air-costs.md) (statement AIRs). Prover A in zero knowledge, every row sized to 128 classical bits: [`docs/benchmarks/2026-12-09-prover-a-matrix.md`](docs/benchmarks/2026-12-09-prover-a-matrix.md), with its AIR optimization (options: [`docs/benchmarks/2026-12-09-air-options.md`](docs/benchmarks/2026-12-09-air-options.md)). The cost tables of 2026-12-07 and 2026-12-08 describe the AIR before that optimization. Trace maps, where each statement's trace goes by component on every suite: [`docs/benchmarks/2026-12-09-trace-maps.md`](docs/benchmarks/2026-12-09-trace-maps.md). The security review of the statement layer is internal and not published; the code and the documents cite it as "security review §x".

## Verification

```sh
cargo test --workspace
cargo test --release -p pq-circuit       # the proving tests (ignored in debug builds)
cargo test --release -p pq-bench         # proves a sample of the matrix, verifies with a rebuilt key
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --check
python3 scripts/lottery_constants.py   # lottery constants and error tables (spec §4.1, §4.3)
python3 scripts/rpo_kat.py             # independent RPO known-answer vectors (spec §1.1)
```

`lottery_constants.py` needs `mpmath` (`pip install mpmath`).

`cargo run -p pq-statements --bin gen_vectors -- vectors` regenerates `vectors/`.

Cost tables:

```sh
RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-air --features parallel,test-config --bin hash_costs
RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-circuit --features costs,parallel --bin statement_costs
RUSTFLAGS="-C target-cpu=native" cargo run --release -p pq-bench --bin matrix     # hours; resumable
cargo run --release -p pq-bench --bin matrix -- --markdown                          # the document's tables
cargo run --release -p pq-bench --bin trace_map                                    # the trace maps (images and document)
```

Benchmarks and cost tables are built with `RUSTFLAGS="-C target-cpu=native"`: the target's vector features turn on Plonky3's packed fields (AVX2 or AVX-512 on x86_64, NEON on aarch64), and with them the packed suite permutations of the proof hash (Poseidon2 through Plonky3's packed Poseidon2, `kb-rpo` through `pq_primitives::CirculantRpo`; `gl-rpo` stays scalar lane by lane, as AVX2 packed Goldilocks multiplication does not beat scalar). Without the flag the packing has width 1 on x86_64 and the proof hash runs on scalars (on aarch64 NEON is a baseline feature, so the default build already packs 2 Goldilocks / 4 KoalaBear lanes); proofs are the same bytes either way. The tests pass in both builds (`RUSTFLAGS="-C target-cpu=native" cargo test --release -p pq-air -p pq-prover -p pq-circuit` runs the packed tests at the SIMD width).
