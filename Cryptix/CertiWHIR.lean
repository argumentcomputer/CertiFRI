import Cryptix.CertiWHIR.Params
import Cryptix.CertiWHIR.Multilinear
import Cryptix.CertiWHIR.Sumcheck
import Cryptix.CertiWHIR.Wire
import Cryptix.CertiWHIR.Verify
import Cryptix.CertiWHIR.VerifyZk

/-!
# `Cryptix.CertiWHIR` — Mathlib-Free Executable WHIR & WHIR-ZK Verifier

Standalone verifier library with zero external dependencies (no Mathlib):
* `Cryptix.CertiWHIR.Params`: `Ix 0.6.0` framing, locked 128-bit PQ presets, and
  kernel-certified pure-`Nat` dyadic Johnson parameter certificates.
* `Cryptix.CertiWHIR.Multilinear`: odd-characteristic LSB-first multilinear folds,
  `eq` evaluation, univariate-to-multilinear tensor evaluation, and bit-reversed
  two-adic coset folding over `Goldilocks` / `GoldilocksExt5`.
* `Cryptix.CertiWHIR.Sumcheck`: odd-characteristic degree-2 sumcheck (`c_1 = claim - 2*c_0 - c_2`),
  domain-tagged transcript helpers, and single-block `whirPow` grinding.
* `Cryptix.CertiWHIR.Wire`: two-cursor framing (`front == back`) and pruned binary
  `BLAKE2b-512` Merkle openings via `Cryptix.CertiFRI.P3.prunedMmcs`.
* `Cryptix.CertiWHIR.Verify`: transparent `v7-whir-128` (`[0xF9, 0x04, 0x00, 0x06]`).
* `Cryptix.CertiWHIR.VerifyZk`: hiding `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`,
  ZOOK `ePrint 2026/391` + `64 B` leaf salts).
-/
