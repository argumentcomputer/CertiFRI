import CryptixProofs.CertiAkita.DirectExtractDisturbancePath

/-!
# Gentle measurement without postselection

The bound uses any predicted label as an analysis device. The
physical readout procedure never receives the prediction or the
oracle table. The public event can depend on all final oracle values.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
open scoped Classical
open Cryptix.CertiFRI.Qrom (QState sqNorm normQ proj measProb IsUnitState IsUnitary
  permUnitary stdOraclePerm isUnitary_permUnitary)
open QuadField (F)
open TraceLine (Hash)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover probability xor)

open Cryptix.CertiFRI.Qrom (normQ_nonneg normQ_add_le normQ_proj_le
  normQ_eq_one_of_unit measProb_eq_normQ_sq sqNorm_nonneg proj_add)

variable {W L : Type} [Fintype W] [Fintype L]

theorem visible (ψ : QState (Basis (W × L))) (P : W → Prop) (l : L) :
    measProb (fun v => P v.2.2) (slice ψ l) ≤
      measProb (fun v => P v.2.2.1) ψ := by
  have eq : proj (fun v => P v.2.2) (slice ψ l) =
      slice (proj (fun v => P v.2.2.1) ψ) l := rfl
  rw [measProb,eq,measProb,slices]
  exact Finset.single_le_sum (fun i _ => sqNorm_nonneg _) (Finset.mem_univ l)

theorem gentle {S : Type} [Fintype S] (P : S → Prop)
    (x y : QState S) (hx : IsUnitState x) :
    measProb P x ≤ measProb P y + 2 * normQ (x-y) := by
  let a := normQ (proj P x)
  let b := normQ (proj P y)
  have a0 : 0 ≤ a := normQ_nonneg _
  have b0 : 0 ≤ b := normQ_nonneg _
  have a1 : a ≤ 1 := (normQ_proj_le _ _).trans_eq (normQ_eq_one_of_unit hx)
  have δ : a - b ≤ normQ (x-y) := by
    have lhs : proj P x = proj P (x-y) + proj P y := by rw [← proj_add,sub_add_cancel]
    rw [sub_le_iff_le_add]
    change normQ (proj P x) ≤ _
    rw [lhs]
    exact (normQ_add_le _ _).trans (add_le_add (normQ_proj_le _ _) le_rfl)
  rw [measProb_eq_normQ_sq,measProb_eq_normQ_sq]
  change a^2 ≤ b^2 + _
  rcases le_total a b with h | h
  · exact (pow_le_pow_left₀ a0 h 2).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (normQ_nonneg _)))
  · have prod := mul_le_mul δ (show a + b ≤ 2 by linarith only [h,a1])
      (add_nonneg a0 b0) (normQ_nonneg _)
    nlinarith only [prod]

variable (A : Prover Space Digest64 W) (r : Read W L) (Q : ℕ)

/-- The exact branch with predicted label l is one of the recorded
outcomes. All other branches remain part of the measured experiment. -/
theorem local_bound (time : r.round ≤ Q) (H : Hash) (P : W → Prop) (l : L) :
    measProb (fun i => P i.2.2) (state A Q H) ≤
      measProb (fun i => P i.2.2.1) (state (record r A) Q H) +
      2 * Real.sqrt (miss A r H l) := by
  have comparison := gentle (fun i => P i.2.2) (state A Q H)
    (slice (state (record r A) Q H) l) (state_unit A H Q)
  rw [branch_distance A r H Q time] at comparison
  exact comparison.trans (add_le_add (visible _ P l) le_rfl)

def charge (guess : Hash → L) :=
  (1 / (Fintype.card Hash : ℝ)) * ∑ H, 2 * Real.sqrt (miss A r H (guess H))

theorem comparison (time : r.round ≤ Q) (P : W → Hash → Prop) (guess : Hash → L) :
    probability A xor Q P ≤ probability (record r A) xor Q (fun w => P w.1) +
      charge A r guess := by
  unfold probability charge
  rw [← mul_add,← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun H _ => local_bound A r Q time H (fun w => P w H) (guess H)

end Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
