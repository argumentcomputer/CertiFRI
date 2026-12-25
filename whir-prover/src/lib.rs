//! `whir-prover`: standalone Protocol `v7` / `v7-zk` WHIR prover & verifier over
//! `GoldilocksExt5 = Fp[X]/(X^5 - 3)` and RFC 7693 `BLAKE2b-512`.
//!
//! Includes:
//! - Exact `BLAKE2b-512` 16-byte `personal` domain tags (`ix/whir/*`) matching
//!   `Cryptix/CertiFRI/P3/V7Transcript.lean` and `Cryptix.CertiWHIR`.
//! - Two-cursor wire framing (`[0xF9, 0x04, 0x00, 0x06]` transparent and
//!   `[0xF9, 0x05, 0x00, 0x06]` hiding `v7-whir-128-zk`).
//! - Pruned binary `BLAKE2b-512` Merkle trees (`cap_height = 0`) with a
//!   `leanVM`-style `CutTree` prover memory optimization producing byte-identical
//!   proofs.
//! - Odd-characteristic multilinear folding `(1 - α) * a + α * b`, `k = 3`
//!   (8-ary leaf packing), `domain_shrink = 1`, `fln = 8`, `ood_samples = 2`,
//!   and parallel `rayon` `qpow = 28` grinding.
//! - ZOOK (`ePrint 2026/391`) zero-knowledge mode with `64 B` keyed
//!   `BLAKE2b-512` leaf salts, masking polynomial oracle, blinded sumcheck,
//!   and odd-coset witness blinding.
//! - 1-tree `pre`-free Hop-4 sumcheck-for-AIR + GKR-LogUp prototype (`hop4_air`).

pub mod field_ext5;
pub mod hop4_air;
pub mod merkle;
pub mod sumcheck;
pub mod transcript;
pub mod whir;
pub mod wire;
pub mod zook;

pub use field_ext5::{Digest64, Ext5, Val};
pub use hop4_air::{
    Hop4Instance, Hop4ProofStats, Hop4Witness, prove_hop4_transparent, prove_hop4_zk,
    prove_hop4_zk_odd_coset, verify_hop4_transparent, verify_hop4_zk, verify_hop4_zk_odd_coset,
};
pub use transcript::WhirDomain;
pub use whir::{
    WhirParams, WhirProofStats, prove_whir, prove_whir_multi, verify_whir, verify_whir_checked,
    verify_whir_multi,
};
pub use wire::{HEADER_TRANSPARENT, HEADER_ZK, IX_VERSION, WireError};
pub use zook::{
    prove_whir_zk, prove_whir_zk_multi, prove_whir_zk_odd_coset, verify_whir_zk,
    verify_whir_zk_checked, verify_whir_zk_multi, verify_whir_zk_odd_coset,
    verify_whir_zk_odd_coset_checked,
};
