import CryptixTest.CertiWHIR.Vectors
import CryptixTest.CertiWHIR.NegativeControls

/-!
# `CryptixTest.CertiWHIR`

Self-contained Mathlib-free executable tests for `Cryptix.CertiWHIR`:
* Small-domain real proof round-trips for both transparent (`0x04`) and
  ZOOK hiding (`0x05`, single combined round-0 tree + `64 B` leaf salts).
* 1-bit-flip negative controls on every sensitive field (root, OOD, sumcheck,
  PoW, sibling, leaf, ZK salt), trailing byte, truncation, wrong header version
  `[0x01, 0x00]`, mode swap, and rejected dyadic Johnson certificates.
-/
