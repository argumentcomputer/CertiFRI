import Cryptix.Ntt.Goldilocks
import Cryptix.Merkle.Blake2b8Way
import Cryptix.CertiFRI.Prover.Transcript
import Cryptix.CertiFRI.Prover.Mmcs
import Cryptix.CertiFRI.Prover.Fri
import Cryptix.CertiFRI.Prover.Stark

/-!
# `Cryptix.CertiFRI.Prover` — Pure-Lean Zero-Rust CPU Prover Core

Umbrella module assembling the pure-Lean (`Init`-only, zero Mathlib, zero FFI,
zero `partial`, zero `sorry`), `IxCC`-ready CPU prover core for
`Cryptix.CertiFRI`:

* `Cryptix.Ntt.Goldilocks`: In-place radix-2 DIF/DIT NTT (8-way AVX-512 butterfly
  blocks), bit-reversed coset LDE, ZK polynomial blinding, and flat-array `Fp^5`
  (`X^5 - 3`) polynomial & NTT ops.
* `Cryptix.Merkle.Blake2b8Way`: 8-way vertical `BLAKE2b-512` compression kernel
  (with machine-checked lane parity `compress8Way_lane_eq` against scalar
  `Cryptix.CertiFRI.P3.Blake2b.compress`), multi-matrix Merkle tree builder,
  optional `64 B` `v7-zk` keyed leaf salts, and pruned / hiding multi-opening
  proofs verified directly by `Cryptix.CertiFRI.P3.prunedMmcs` and
  `Cryptix.CertiFRI.Stark.hidingMmcs`.
* `Cryptix.CertiFRI.Prover.Transcript`: Deterministic `BLAKE2b-512` counter-mode
  CSPRNG (`AT_RANDOM` seed-mix ready), `V7Challenger` prover/verifier adapter,
  and 8-way batched deterministic PoW grinder (`grindPow`).
* `Cryptix.CertiFRI.Prover.Mmcs`: Flat `Array UInt64` row-major matrices and
  `v7` / `v7-zk` commitment & opening helpers.
* `Cryptix.CertiFRI.Prover.Fri`: Multi-arity tensor-batched FRI prover supporting
  `logBlowup ∈ {2, 3, 4, ...}` and 2-ary / 4-ary / 8-ary folding (`maxLogArity = 1..3`)
  in both transparent `v7` and `64 B`-salted `v7-zk` modes.
* `Cryptix.CertiFRI.Prover.Stark`: End-to-end `v7` & `v7-zk` STARK prover
  (Stage-1 trace commit, LogUp Stage-2 trace generation, zero-extra-NTT coset
  quotient evaluation, telescoping ZK quotient blinding, randomizer `R(X)`) plus
  canonical fail-closed `[0xF9, 0x00/0x02, 0x00, 0x06]` bincode wire codec.
-/
