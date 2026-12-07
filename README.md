# logos-blockchain-circuits-pq

Research redesign of the Logos blockchain circuits (Proof of Leadership, ZKTransfer, Proof of Quota) as post-quantum, hash-based STARK statements over Goldilocks and KoalaBear, with Poseidon2 and Rescue-Prime Optimized as the only hashes. The Rust workspace holds the primitives (`crates/primitives`) and the statements (`crates/statements`); the normative statement specification is [`spec/pq-statements.md`](spec/pq-statements.md).
