import Cryptix.CertiAkita
import Cryptix.CertiFRI
import Cryptix.CertiFRI.P3
import Cryptix.CertiFRI.Prover
import Cryptix.CertiWHIR
import Cryptix.CertiWHIR.Prover
import Cryptix.Ntt.Goldilocks
import Cryptix.Merkle.Blake2b8Way
import Cryptix.CertiBlake2b
import Cryptix.CertiBlake2b.Proofs
import Cryptix.CertiBlake2b.P3Bridge
import Cryptix.Sha3
import Cryptix.B2M16
import Cryptix.B2M16.Proofs
import Cryptix.Hcbpt512
import Cryptix.BlackQuartz
import Cryptix.CertiXChaCha20
import Cryptix.CertiMLKEM
import Cryptix.CertiMLDSA
import Cryptix.CertiFNDSA

/-!
# Cryptix

Unified Mathlib-free verified cryptography and proof-system library (v0.6.0).

## Naming Policy
* **`Cryptix.Certi<Algorithm>`** for formally verified implementations of
  existing published algorithms/protocols, including the reference profile
  `Cryptix.CertiAkita`, `Cryptix.CertiFRI` (incl.
  `Cryptix.CertiFRI.P3` and pure-Lean `Cryptix.CertiFRI.Prover`),
  `Cryptix.CertiWHIR` (incl. pure-Lean `Cryptix.CertiWHIR.Prover`),
  `Cryptix.CertiBlake2b`, `Cryptix.CertiXChaCha20`, `Cryptix.CertiMLKEM`,
  `Cryptix.CertiMLDSA`, `Cryptix.CertiFNDSA`.
* **Novel names** strictly for genuine algorithmic/protocol novelty:
  `Cryptix.B2M16`, `Cryptix.Hcbpt512`, `Cryptix.BlackQuartz`.

All Mathlib-dependent mathematical models, refinements, and security theorems
live in the separate `Proofs/` package (`CryptixProofs`).
-/
