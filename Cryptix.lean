import Cryptix.CertiFRI
import Cryptix.CertiFRI.P3
import Cryptix.CertiWHIR
import Cryptix.CertiBlake2b
import Cryptix.B2M16
import Cryptix.Hcbpt512
import Cryptix.BlackQuartz
import Cryptix.CertiXChaCha20

/-!
# Cryptix

Unified Mathlib-free verified cryptography and proof-system library (v0.6.0).

## Naming Policy
* **`Cryptix.Certi<Algorithm>`** for formally verified implementations of
  existing published algorithms/protocols: `Cryptix.CertiFRI` (incl.
  `Cryptix.CertiFRI.P3`), `Cryptix.CertiWHIR`, `Cryptix.CertiBlake2b`,
  `Cryptix.CertiXChaCha20`.
* **Novel names** strictly for genuine algorithmic/protocol novelty:
  `Cryptix.B2M16`, `Cryptix.Hcbpt512`, `Cryptix.BlackQuartz`.

All Mathlib-dependent mathematical models, refinements, and security theorems
live in the separate `Proofs/` package (`CryptixProofs`).
-/
