import CryptixProofs.CertiFRI.P3.GoldilocksExt3Qrom64
import CryptixProofs.CertiFRI.P3.GoldilocksExt3QromFull
import CryptixProofs.CertiFRI.P3.GoldilocksExt3QromFixed
import CryptixProofs.CertiFRI.P3.GoldilocksExt3QromCompact
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiKeyed

/-!
# Release 0.5 Security Audit (`Audit05Qrom64`: ≥ 127.7b Classical / ≥ 64b QROM)

Mechanically pins (via `#guard_msgs` on `#print axioms`) the Ix Release `0.5` security stack
for shipped Protocol `v6` (`Goldilocks^3` + 32-byte `BLAKE3-256` + Stage-1 pinning):

1. **Zhandry Lemma 5 Standard-QRO ↔ Compressed-Oracle Equivalence** (`StdEquiv.lean`):
   `stdQro_eq_compressedOracle_advProb`, `stdQro_eq_compressedOracle_advProb_co`,
   `stdQro_verifier_eq_compressedOracle`.
2. **Concrete `ForgePinned` QROM Lifting** (`StarkPinnedQrom.lean`):
   `forgePinned_implies_flip_or_collision`, `compressed_oracle_sponge_bad_bound`,
   `qrom_soundness_verifyBatchPinned`, `qrom64_verifyBatchTensorPinned_digest32`,
   `qrom64_verifyBatchTensorMultiArityPinned_digest32`.
3. **133-Bit Tightened `Goldilocks^3` Pinned Johnson Bounds** (`(3 / 4) / 2 ^ 133`, zero
   parameter churn):
   * Inner `v6` binary (`(2, 128, 0, 20)`, `θ = 553 / 1024`, `L = 7`, `Hmax = 25`, `Kmax = 26`):
     `rbrSound_sdoomedPinned_v6_553_133`,
     `soundness_verifyBatchPinnedPrunedSpongeJ_v6_553_133_digest32`,
     `verifyBytesPinned_soundness_v6_553_keyed_133`.
   * Endpoint 1 `compact400KBBalanced` 8-ary (`(4, 58, 0, 28)`, `θ = 289 / 1024`, `L = 13`,
     `Hmax = 27`, `Kmax = 14`):
     `rbrSound_sdoomedPinnedMulti_ep1_289_133`,
     `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133_digest32`.
4. **End-to-End 64-Bit QROM Theorems** (`GoldilocksExt3Qrom64.lean`):
   * `qrom64_verifyBatchTensorPinned_v6`, `_sub_one`, `_decay`, `_checked`,
     `stdQro64_verifyBatchTensorPinned_v6`.
   * `qrom64_verifyBatchTensorMultiArityPinned_ep1`, `_sub_one`, `_decay`, `_checked`,
     `stdQro64_verifyBatchTensorMultiArityPinned_ep1`.
5. **Honest Constructive Negative Controls**:
   * 32-byte `BLAKE3-256` (`2 ^ 256`) fails classical 128.0b (`3 * (2^128)^2 / 2^257 > 1`)
     and fails 128-bit QROM BHT (`16 * (2^128)^3 / 2^256 > 1`), clearing `127.71b` classical
     and `84.00b` QROM BHT (`83.00b` CMS19).
   * `Goldilocks^3` (`p^3 < 2^192`) fails 100-bit QROM (`(2^100)^2 / p^3 > 1`) — motivating
     `v7` (`Goldilocks^5` + `BLAKE2b-512`) for Ix `1.0` while proving `v6` clears `≥ 64b` QROM.

Every theorem audited here depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Cryptix.CertiFRI.Audit05Qrom64

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Qrom

/-! ## Honest Constructive Negative Controls -/

/-- 32-byte `BLAKE3-256` (`2^256`) does NOT clear 128.0 bits in the classical ideal sponge
(`c = 3/2`): at `N = 2^128`, `3 * N^2 / 2^257 = 3 / 2 > 1` (exact ceiling is `127.71` bits). -/
theorem negControl_blake3_256_below_128_classical :
    (1 : ℝ) < 3 * ((2 : ℝ) ^ 128) ^ 2 / (2 * (2 : ℝ) ^ 256) := by
  norm_num

/-- 32-byte `BLAKE3-256` (`2^256`) does NOT clear 128-bit QROM BHT (`16 * Q^3 / 2^256 > 1`
already at `Q = 2^84`, and `128 * Q^3 / 2^256 = 1` at `Q = 2^83`). -/
theorem negControl_blake3_256_below_128_qrom :
    (1 : ℝ) < 16 * ((2 : ℝ) ^ 85) ^ 3 / (2 : ℝ) ^ 256 := by
  norm_num

/-- `Goldilocks^3` (`p^3 < 2^192`) cannot clear 100-bit QROM (`Q^2 / p^3 > 1` at `Q = 2^100`),
even ignoring constant factors `C₁` and list-decoding overhead. -/
theorem negControl_fp3_below_100_qrom :
    (Goldilocks.order : ℕ) ^ 3 < (2 ^ 100) ^ 2 := by
  unfold Goldilocks.order
  norm_num

/-- Positive boundary check: 32-byte `BLAKE3-256` clears 64-bit QROM with > 19 bits of hash
headroom even at conservative CMS19 constant `C₂ = 128`: `128 * (2^64)^3 / 2^256 = 2^(-57)`. -/
theorem posControl_blake3_256_headroom_at_64 :
    128 * ((2 : ℝ) ^ 64) ^ 3 / (2 : ℝ) ^ 256 = 1 / (2 : ℝ) ^ 57 := by
  norm_num

/-! ## Axiom Pinning (`#guard_msgs #print axioms`) -/

/-- info: 'Cryptix.CertiFRI.Qrom.stdQro_eq_compressedOracle_advProb_co' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.stdQro_eq_compressedOracle_advProb_co

/-- info: 'Cryptix.CertiFRI.Qrom.stdQro_verifier_eq_compressedOracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.stdQro_verifier_eq_compressedOracle

/-- info: 'Cryptix.CertiFRI.Qrom.forgePinned_implies_flip_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.forgePinned_implies_flip_or_collision

/-- info: 'Cryptix.CertiFRI.Qrom.compressed_oracle_sponge_bad_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.compressed_oracle_sponge_bad_bound

/-- info: 'Cryptix.CertiFRI.Qrom.qrom_soundness_verifyBatchPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.qrom_soundness_verifyBatchPinned

/-- info: 'Cryptix.CertiFRI.Qrom.qrom64_verifyBatchTensorPinned_digest32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.qrom64_verifyBatchTensorPinned_digest32

/-- info: 'Cryptix.CertiFRI.Qrom.qrom64_verifyBatchTensorMultiArityPinned_digest32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.qrom64_verifyBatchTensorMultiArityPinned_digest32

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_sdoomedPinned_v6_553_133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_sdoomedPinned_v6_553_133

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_553_133_digest32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchPinnedPrunedSpongeJ_v6_553_133_digest32

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.verifyBytesPinned_soundness_v6_553_keyed_133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.verifyBytesPinned_soundness_v6_553_keyed_133

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_sdoomedPinnedMulti_ep1_289_133' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.rbrSound_sdoomedPinnedMulti_ep1_289_133

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133_digest32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133_digest32

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorPinned_v6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorPinned_v6

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorPinned_v6_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorPinned_v6_sub_one

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorPinned_v6_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorPinned_v6_decay

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorPinned_v6_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorPinned_v6_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorMultiArityPinned_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorMultiArityPinned_ep1

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorMultiArityPinned_ep1_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorMultiArityPinned_ep1_sub_one

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorMultiArityPinned_ep1_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorMultiArityPinned_ep1_decay

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorMultiArityPinned_ep1_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.qrom64_verifyBatchTensorMultiArityPinned_ep1_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1

/-- info: 'Cryptix.CertiFRI.Qrom.stdQro_classicalVerifier_recording_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.stdQro_classicalVerifier_recording_bound

/-- info: 'Cryptix.CertiFRI.Qrom.stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.stdQro64_verifyBatchPinned_digest32_uncond_of_pinPcsStep

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_uncond_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_uncond_sub_one

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked

/-- info: 'Cryptix.CertiFRI.Qrom.compInDomain_batchComp_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.compInDomain_batchComp_of_accepts

/-- info: 'Cryptix.CertiFRI.Qrom.stdQro_verifyBatchPinned_concrete_uncond_of_pinPcsStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.stdQro_verifyBatchPinned_concrete_uncond_of_pinPcsStep

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorPinned_v6_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorPinned_v6_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_verifyBatchTensorPinned_v6_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_verifyBatchTensorPinned_v6_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_uncond_checked_sub_one

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorMultiArityPinned_ep1_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorMultiArityPinned_ep1_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_verifyBatchTensorMultiArityPinned_ep1_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_verifyBatchTensorMultiArityPinned_ep1_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorMultiArityPinned_ep1_uncond_checked_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorMultiArityPinned_ep1_uncond_checked_sub_one

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_verifyBatchTensorMultiArityPinned_ep1Fast_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_verifyBatchTensorMultiArityPinned_ep1Compact_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked_sub_one

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked_sub_one

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_concrete_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Fast_concrete_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_concrete_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1Compact_concrete_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_133_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_133_bounded

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Fast_keyed_133_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Fast_keyed_133_bounded

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Compact_keyed_133_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Compact_keyed_133_bounded

/-- info: 'Cryptix.CertiFRI.Audit05Qrom64.negControl_blake3_256_below_128_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Audit05Qrom64.negControl_blake3_256_below_128_classical

/-- info: 'Cryptix.CertiFRI.Audit05Qrom64.negControl_blake3_256_below_128_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Audit05Qrom64.negControl_blake3_256_below_128_qrom

/-- info: 'Cryptix.CertiFRI.Audit05Qrom64.negControl_fp3_below_100_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Audit05Qrom64.negControl_fp3_below_100_qrom

/-- info: 'Cryptix.CertiFRI.Audit05Qrom64.posControl_blake3_256_headroom_at_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Audit05Qrom64.posControl_blake3_256_headroom_at_64

/-! ## P1 Axiom Pinning: Pre-Adversary Honest Keygen & 1-Shard Outer Compact (Transparent & Hiding) -/

/-- info: 'Cryptix.CertiFRI.Qrom.stdQro_verifyBatchPinned_fixedKeygenBase_concrete_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.stdQro_verifyBatchPinned_fixedKeygenBase_concrete_uncond

/-- info: 'Cryptix.CertiFRI.Qrom.stdQro_verifyBatchPinned_fixedKeygen_concrete_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.stdQro_verifyBatchPinned_fixedKeygen_concrete_uncond

/-- info: 'Cryptix.CertiFRI.Qrom.stdQro_verifySingleMulti_fixedKeygen_concrete_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.stdQro_verifySingleMulti_fixedKeygen_concrete_uncond

/-- info: 'Cryptix.CertiFRI.Qrom.stdQro_verifySingleMulti_noFixed_concrete_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.stdQro_verifySingleMulti_noFixed_concrete_uncond

/-- info: 'Cryptix.CertiFRI.Qrom.stdQro_verifySingleMultiZk_fixedKeygen_concrete_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.Qrom.stdQro_verifySingleMultiZk_fixedKeygen_concrete_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorPinned_v6_fixedKeygen_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorPinned_v6_fixedKeygen_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygen_keyChecksPinnedImported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygen_keyChecksPinnedImported

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorPinned_v6_fixedKeygenBase_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyBatchTensorPinned_v6_fixedKeygenBase_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenBase_keyChecksPinnedImported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyBatchTensorPinned_v6_fixedKeygenBase_keyChecksPinnedImported

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_fixedKeygenBase_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_fixedKeygenBase_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_fixedKeygen_uncond_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_fixedKeygen_uncond_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyCompactSingle_imported_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyCompactSingle_imported_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_imported_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_imported_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyCompactSingle_noFixed_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyCompactSingle_noFixed_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_noFixed_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactSingle_noFixed_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBBalanced_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBBalanced_fixedKeygen_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBFast_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_compact400KBFast_fixedKeygen_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_ultraCompact400KBZk_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMulti_ultraCompact400KBZk_fixedKeygen_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyCompactZk_imported_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQroFull_verifyCompactZk_imported_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactZk_imported_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro61_5_verifyCompactZk_imported_checked

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBBalanced_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBBalanced_fixedKeygen_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBFast_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_compact400KBFast_fixedKeygen_uncond

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_ultraCompact400KBZk_fixedKeygen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs(whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifySingleMultiZk_ultraCompact400KBZk_fixedKeygen_uncond

end Cryptix.CertiFRI.Audit05Qrom64
