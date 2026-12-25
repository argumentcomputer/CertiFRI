import CertiWhir.Params
import CertiWhir.Multilinear
import CertiWhir.Sumcheck
import CertiWhir.Wire
import CertiWhir.Verify
import CertiWhir.VerifyZk

/-!
# `CertiWhir` — Mathlib-Free Executable WHIR & WHIR-ZK Verifier

Standalone verifier library with zero external dependencies (no Mathlib):
* `CertiWhir.Params`: `Ix 0.6.0` framing, locked 128-bit PQ presets, and
  kernel-certified pure-`Nat` dyadic Johnson parameter certificates.
* `CertiWhir.Multilinear`: odd-characteristic LSB-first multilinear folds,
  `eq` evaluation, univariate-to-multilinear tensor evaluation, and bit-reversed
  two-adic coset folding over `Goldilocks` / `GoldilocksExt5`.
* `CertiWhir.Sumcheck`: odd-characteristic degree-2 sumcheck (`c_1 = claim - 2*c_0 - c_2`),
  domain-tagged transcript helpers, and single-block `whirPow` grinding.
* `CertiWhir.Wire`: two-cursor framing (`front == back`) and pruned binary
  `BLAKE2b-512` Merkle openings via `CertiFriP3.prunedMmcs`.
* `CertiWhir.Verify`: transparent `v7-whir-128` (`[0xF9, 0x04, 0x00, 0x06]`).
* `CertiWhir.VerifyZk`: hiding `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`,
  ZOOK `ePrint 2026/391` + `64 B` leaf salts).
-/
