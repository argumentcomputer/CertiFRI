import CryptixProofs.CertiFRI.Exec.Stark.BaseFieldStatement
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonLookups

/-!
# Base-field coefficients for any family of Johnson-ball members

Generic forms of `inBall_coeff_mem_base` (`Exec/Stark/BaseField.lean`) for the statements that
select their tuples differently: a family of tuples, one per pair of a preamble, each in the
Johnson ball (or the stage-1 ball) of its pair under base-field rows, has base-field coefficients
(`TuplesBase`) as soon as `1 < θ * 2 ^ lb` and every trace height of the preamble, with the
blowup, exists in the field. The height condition comes from the shape check of the opening
protocol: `twoAdic_of_verifyBatchPinned` for the pinned batch verifier, and
`twoAdic_of_verifyClaimsFromTensor`, `twoAdic_of_verifyClaimsFromTensorMultiArity` for a shard of
the unpinned verifiers, whose opening claims are `openingClaims`.

## Contents

* `inBall1_coeff_mem_base`: every member of the stage-1 ball under base-field rows has base-field
  coefficients.
* `tuplesBase_of_inBall`, `tuplesBase_of_inBall1`: a family of ball members, one per pair, is a
  family of base-field tuples.
* `twoAdic_of_verifyClaimsFromTensor`, `twoAdic_of_verifyClaimsFromTensorMultiArity`: an
  unpinned shard whose opening proof passes has every trace height within the two-adic
  subgroup.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D]

section Balls

variable {M : StarkModel F EF K} {sys : System F D}

/-- **Every member of the stage-1 ball under base-field rows has base-field coefficients**, for
`1 < θ * 2 ^ lb` and a trace height that exists in the field with the blowup. -/
theorem inBall1_coeff_mem_base {com : Compiled.Committed K D} {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 : D} {θ : ℝ} {p : ℕ × ℕ} {m : ℕ} {v : Fin m → K[X]}
    (hv : InBall1 M sys (M.baseRows com) active logDegrees stage1 θ p v)
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup)
    (hh : logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (i : Fin m) (n : ℕ) : (v i).coeff n ∈ Set.range M.base.toModel := by
  obtain ⟨hdeg, B, hB, hcard, hagree⟩ := hv
  exact coeff_mem_base_of_agree hθ hh
    (fun x _ => circWord_baseRows_mem M sys com active logDegrees stage1 stage1 stage1 p i x)
    (hdeg i) hB hcard (fun x hx => hagree x hx i) n

/-- **A family of Johnson-ball members is a family of base-field tuples**: one tuple per pair of
the preamble, each in the ball of its pair under base-field rows, with any commitments per
pair. -/
theorem tuplesBase_of_inBall {com : Compiled.Committed K D} {pre : BatchPreamble F D} {θ : ℝ}
    {wd : ℕ × ℕ → ℕ} {w : ℕ → (p : ℕ × ℕ) → Fin (wd p) → K[X]}
    {stage1 stage2 quot : ℕ × ShardHeader F D × (ℕ × ℕ) → D}
    (hw : ∀ q ∈ shardPairs pre, InBall M sys (M.baseRows com) q.2.1.active q.2.1.logDegrees
      (stage1 q) (stage2 q) (quot q) θ q.2.2 (w q.1 q.2.2))
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)) :
    TuplesBase M pre w :=
  fun q hq i n => inBall_coeff_mem_base (hw q hq) hθ (htwo q hq) i n

/-- **A family of stage-1 ball members is a family of base-field tuples.** -/
theorem tuplesBase_of_inBall1 {com : Compiled.Committed K D} {pre : BatchPreamble F D} {θ : ℝ}
    {wd : ℕ × ℕ → ℕ} {w : ℕ → (p : ℕ × ℕ) → Fin (wd p) → K[X]}
    (hw : ∀ q ∈ shardPairs pre, InBall1 M sys (M.baseRows com) q.2.1.active q.2.1.logDegrees
      q.2.1.stage1Commit θ q.2.2 (w q.1 q.2.2))
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)) :
    TuplesBase M pre w :=
  fun q hq i n => inBall1_coeff_mem_base (hw q hq) hθ (htwo q hq) i n

end Balls

section Heights

omit [DecidableEq K] [Field K] in
/-- **An unpinned shard whose opening proof passes has every trace height within the two-adic
subgroup**, with the blowup: the opening claims of a proof that passes the shape check have the
shape `starkShape`, whose first domain the shape check of the opening protocol bounds. -/
theorem twoAdic_of_verifyClaimsFromTensor {σ : Type} {inputMmcs : Mmcs F D}
    {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {s : σ} {sys : System F D}
    {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof} {ζ : EF}
    (hshape : Stark.shapeOk sys proof = true)
    (h : verifyClaimsFromTensor inputMmcs friMmcs chal s sys.fri (openingClaims sys proof ζ)
      proof.openingProof = true) :
    ∀ p ∈ (activeIndices proof.active).zipIdx,
      proof.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) := by
  intro p hp
  simp only [verifyClaimsFromTensor, verifyFromTensor, Bool.and_eq_true] at h
  have htwo := logMaxHeight_le_of_shapeOk' h.2.1
  rw [claimShape_openingClaims sys proof hshape] at htwo
  exact (height_le_logMaxHeight_of_mem (d := ExtensionOps.degree (F := F) (EF := EF)) hp).trans
    htwo

omit [DecidableEq K] [Field K] in
/-- The variable-arity form of `twoAdic_of_verifyClaimsFromTensor`. -/
theorem twoAdic_of_verifyClaimsFromTensorMultiArity {σ : Type} {inputMmcs : Mmcs F D}
    {friMmcs : Mmcs EF D} {chal : Challenger σ F EF D} {s : σ} {sys : System F D}
    {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof} {ζ : EF}
    (hshape : Stark.shapeOk sys proof = true)
    (h : verifyClaimsFromTensorMultiArity inputMmcs friMmcs chal s sys.fri
      (openingClaims sys proof ζ) proof.openingProof = true) :
    ∀ p ∈ (activeIndices proof.active).zipIdx,
      proof.logDegrees.getD p.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) := by
  intro p hp
  simp only [verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule, Bool.and_eq_true] at h
  have htwo := logMaxHeight_le_of_shapeOkMultiArity' h.2.1
  rw [claimShape_openingClaims sys proof hshape] at htwo
  exact (height_le_logMaxHeight_of_mem (d := ExtensionOps.degree (F := F) (EF := EF)) hp).trans
    htwo

end Heights

end Cryptix.CertiFRI.Exec.Stark
