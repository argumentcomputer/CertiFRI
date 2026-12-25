import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Basic
import CryptixProofs.CertiFRI.Exec.Stark.Arith

/-!
# Good points pass the point checks

An out-of-domain point that is not zero and lies outside every trace domain passes `zetaOk`; a
pinning point that is not zero and lies outside every trace domain and every committed coset
passes `pinningPointOk`. On a coset that exists in the field, `(x / shift) ^ 2 ^ h = 1` puts `x`
on the coset, since the generator is a primitive root of unity.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K)

/-- A point of `K` whose quotient by the shift is a `2 ^ h`-th root of unity lies on the coset of
`2 ^ h` points, for a height that exists in the field. -/
theorem mem_coset_of_pow_eq_one {h : ℕ} (hh : h ≤ TwoAdicOps.twoAdicity (F := F)) {x : K}
    (hx : (x * M.shift⁻¹) ^ 2 ^ h = 1) : x ∈ M.coset h := by
  obtain ⟨i, hi, he⟩ := (M.generator h hh).eq_pow_of_pow_eq_one hx
  refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
  have hs : M.shift ≠ 0 := M.shift_ne
  change M.shift * M.base.toModel (TwoAdicOps.twoAdicGenerator h) ^ i = x
  rw [he, mul_comm x, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

omit [DecidableEq K] in
/-- An executable element whose value is not `b`'s compares unequal to it. -/
theorem beq_false_of_toModel_ne {a b : EF} (h : M.ext.toModel a ≠ M.ext.toModel b) :
    (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact absurd ((M.ext.beq_iff _ _).mp hb) h

omit [DecidableEq K] in
/-- **A good out-of-domain point passes `zetaOk`.** -/
theorem zetaOk_of_good {IP CP : Type} (proof : Proof F EF D IP CP) (ζ : EF)
    (h0 : M.ext.toModel ζ ≠ 0)
    (h : ∀ pos < (activeIndices proof.active).length,
      M.ext.toModel ζ ^ 2 ^ proof.logDegrees.getD pos 0 ≠ 1) :
    zetaOk proof ζ = true := by
  rw [zetaOk, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, fun pos hpos => ?_⟩
  · rw [beq_false_of_toModel_ne M (by rwa [M.ext.map_zero])]
    rfl
  · have hne := h pos (List.mem_range.mp hpos)
    rw [beq_false_of_toModel_ne M (by rw [toModel_fieldPowTwo, M.ext.map_one]; exact hne)]
    rfl

/-- **A good pinning point passes `pinningPointOk`.** -/
theorem pinningPointOk_of_good {IP CP : Type} (lb : ℕ) (proof : Proof F EF D IP CP) (z0 : EF)
    (h0 : M.ext.toModel z0 ≠ 0)
    (h : ∀ pos < (activeIndices proof.active).length,
      M.ext.toModel z0 ^ 2 ^ proof.logDegrees.getD pos 0 ≠ 1 ∧
        proof.logDegrees.getD pos 0 + lb ≤ TwoAdicOps.twoAdicity (F := F) ∧
        M.ext.toModel z0 ∉ M.coset (proof.logDegrees.getD pos 0 + lb)) :
    pinningPointOk lb proof z0 = true := by
  rw [pinningPointOk, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, fun pos hpos => ?_⟩
  · rw [beq_false_of_toModel_ne M (by rwa [M.ext.map_zero])]
    rfl
  · obtain ⟨h1, h2, h3⟩ := h pos (List.mem_range.mp hpos)
    dsimp only
    rw [beq_false_of_toModel_ne M (by rw [toModel_fieldPowTwo, M.ext.map_one]; exact h1),
      beq_false_of_toModel_ne M (by
        rw [toModel_fieldPowTwo, M.ext.map_one, M.ext.map_mul, M.embed, M.base.map_inv]
        exact fun he => h3 (mem_coset_of_pow_eq_one M h2 he))]
    rfl

end Cryptix.CertiFRI.Exec.Stark
