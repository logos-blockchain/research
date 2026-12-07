# logos-blockchain-circuits-pq

Research redesign of the Logos blockchain circuits (Proof of Leadership, ZKTransfer, Proof of Quota) as post-quantum, hash-based STARK statements over Goldilocks and KoalaBear, with Poseidon2 and Rescue-Prime Optimized as the only hashes. The Rust workspace holds the primitives (`crates/primitives`) and the statements (`crates/statements`); the normative statement specification is [`spec/pq-statements.md`](spec/pq-statements.md).

## Verification

```sh
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --check
python3 scripts/lottery_constants.py   # lottery constants and error tables (spec §4.1, §4.3)
python3 scripts/rpo_kat.py             # independent RPO known-answer vectors (spec §1.1)
```

`lottery_constants.py` needs `mpmath` (`pip install mpmath`).

`cargo run -p pq-statements --bin gen_vectors -- vectors` regenerates `vectors/`.
