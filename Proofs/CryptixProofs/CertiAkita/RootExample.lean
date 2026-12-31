import CryptixProofs.CertiAkita.RootJoint
import CryptixProofs.CertiAkita.RootWitness
import CryptixProofs.CertiAkita.ReferenceBound

/-!
# The two-block public disclosure profile

Fix the reference setup, one nonce, a packing cap of four and XOR
oracle updates. The adversary may still select the commitment, point,
evaluation and full packet. The non-vacuity example uses a separate
deterministic draw. It is not the uniform-oracle experiment.
-/

noncomputable section

namespace Cryptix.CertiAkita.OracleReplay.Tagged.Example

open scoped Classical

theorem root_geometry :
    params.count = 2 ∧ params.width = 18 ∧ RootBatch.recoverySlots params = 273 ∧
    RootPacket.byteSize params 1 264 = 31763 ∧ RootPacket.byteSize params 1 273 = 32735 := by
  decide +kernel

variable {W : Type} [Fintype W] (frame : W → Qrom.Frame modulus)

private theorem width : params.count ≤ 256 := by decide

/-- 264 slots suffice for existence without requiring a successful scan. -/
theorem root_existence_128
    (A : Qrom.Joint (Key params 1) (RootBatch.Key params 1 × Fin 264) Word W) (Q : ℕ) :
    A.probability₂ op Q (RootBatch.missing params 1 4 264 frame) ≤
      (((Q+1 : ℕ) : ℝ)/2^128)^2 / 2 :=
  RootBatch.existence_128 params 1 4 264 frame A op blank self_inverse Q
    width (by decide +kernel) le_rfl

/-- At 273 slots the event tests the executable extractor and its
full correctness specification on the same bytes. -/
theorem root_extraction_128
    (A : Qrom.Joint (Key params 1) (RootBatch.Key params 1 × Fin 273) Word W) (Q : ℕ) :
    A.probability₂ op Q (RootBatch.failedExtraction params 1 4 273 frame) ≤
      (((Q+1 : ℕ) : ℝ)/2^128)^2 / 2 :=
  RootBatch.extraction_128 params 1 4 273 frame A op blank self_inverse Q
    width root_geometry.2.2.1.le

theorem root_extraction_at_64
    (A : Qrom.Joint (Key params 1) (RootBatch.Key params 1 × Fin 273) Word W)
    (Q : ℕ) (limit : Q+1 ≤ 2^64) :
    A.probability₂ op Q (RootBatch.failedExtraction params 1 4 273 frame) ≤ 1/2^129 :=
  RootBatch.extraction_at_64 params 1 4 273 frame A op blank self_inverse Q
    width root_geometry.2.2.1.le limit

/-- A deterministic example verifier requiring full coverage.
This declaration has no ideal-oracle hypothesis. -/
def verifyDisclosure (bs : ByteArray) :=
  RootBatch.verifyCovered params oracle 0 point 0 4 273 rootDraw bs

theorem verifyDisclosure_sound (bs : ByteArray) (h : verifyDisclosure bs = true) :
    bs.size = 32735 ∧
      ∃ out, RootBatch.extract? params oracle 0 point 0 4 273 rootDraw bs = some out ∧
        RootBatch.Valid params oracle 0 point 0 4 273 rootDraw bs out ∧
        Params.value out.source.table point = 0 := by
  obtain ⟨out,ext,valid⟩ := (RootBatch.covered_iff params oracle 0 point 0 4 273 rootDraw bs).mp h
  exact ⟨valid.size.trans root_geometry.2.2.2.2, out,ext,valid,valid.evaluation⟩

theorem verifyDisclosure_nonempty : verifyDisclosure rootPacket = true := root_covered

end Cryptix.CertiAkita.OracleReplay.Tagged.Example
