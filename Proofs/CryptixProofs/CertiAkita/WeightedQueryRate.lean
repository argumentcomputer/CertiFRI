import CryptixProofs.CertiAkita.WeightedAlgebraCoupling

/-!
# Joint work, query and shift bound at the M22 transition

The first 123 words of the 192-word stream select leaf positions. The
next extension challenge is scanned starting at word 123. Its predicate
may depend on all selected positions. The work check consumes the state
digest from the same answer. Exhaustion of the shift scan is charged.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom
open scoped Classical
set_option exponentiation.threshold 512

abbrev Index := Fin (2^24)
abbrev Positions := Fin 123 → Index
abbrev Shift := Positions → Fp5Model → Prop

def positions (w : Fin 123 → UInt64) : Positions :=
  fun i => ⟨maskQueryWord 24 (w i),maskQueryWord_lt (by decide) _⟩

def indices (y : WhirQromY) : Positions :=
  positions (fun i => wordsOf y ⟨i.val,by omega⟩)

def bad (B : Finset Index) (test : Shift) (y : WhirQromY) :=
  (checkPowDigest 28 (y 0) = true ∧ ∀ j, indices y j ∈ B) ∨
    match xofScanExt5 (wordsOf y) 123 with
    | none => True
    | some (_,α) => test (indices y) α.toModel

/-- Arithmetic on the actual threshold avoids replacing this round's
query error by the looser generic ladder allowance. -/
theorem query_cost {k : ℕ} (h : 8*k < rc.cert.thrLo) :
    (1 / (2:ℝ)^28) * ((k:ℝ) / 2^24)^123 ≤ (9/16:ℝ) / 2^259 := by
  rw [costs.2.2.1] at h
  have upper : (k:ℝ) ≤ 4539819 := by exact_mod_cast (show k ≤ 4539819 by omega)
  calc
    _ ≤ (1 / (2:ℝ)^28) * ((4539819:ℝ) / 2^24)^123 := by gcongr
    _ ≤ _ := by
      rw [div_pow]
      field_simp
      exact_mod_cast (show 4539819^123 * 16 ≤ (2:ℕ)^2721 * 9 by decide +kernel)

theorem rate (B : Finset Index) (test : Shift)
    (size : 8*B.card < rc.cert.thrLo)
    (shift : ∀ q, FractionLE (test q) ((1/32:ℝ)/2^259)) :
    FractionLE (bad B test) (((3:ℝ)/4)/2^259) := by
  have h := fractionLE_whirQromY_powQueryAndShift
    (powBits := 28) (q0 := 123) (logLeaves := 24)
    (by decide) (by decide) (by decide) (by decide) B
    (fun xs => test (positions xs)) (fun xs => shift _)
  refine h.mono_right ?_
  refine (add_le_add (query_cost size) le_rfl).trans ?_
  norm_num

/-- A successful work gate and clean answer force a query outside
the exceptional set and fix the actual scanned scalar. -/
theorem clean {B : Finset Index} {test : Shift} {y : WhirQromY}
    (pow : checkPowDigest 28 (y 0) = true) (ok : ¬bad B test y) :
    (¬∀ i, indices y i ∈ B) ∧
    ∃ n r, xofScanExt5 (wordsOf y) 123 = some (n,r) ∧ ¬test (indices y) r.toModel := by
  refine ⟨fun all => ok (.inl ⟨pow,all⟩),?_⟩
  have unmarked := not_or.mp ok |>.2
  cases scan : xofScanExt5 (wordsOf y) 123 with
  | none => rw [scan] at unmarked; exact False.elim (unmarked trivial)
  | some out =>
    obtain ⟨n,r⟩ := out
    rw [scan] at unmarked
    exact ⟨n,r,rfl,unmarked⟩

end Cryptix.CertiAkita.BlindedHop.Weighted.Query
