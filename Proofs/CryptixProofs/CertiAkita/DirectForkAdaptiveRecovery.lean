import CryptixProofs.CertiAkita.DirectForkAdaptiveSupport

/-!
# Charging failed adaptive comparisons

The comparison receives the selected digest together with all
observed work words. On supported outcomes each neighboring run
selected that same digest. A compatibility loss can be a probability
of failure or any real-valued majorant evaluated on these families.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count timeMass waitMass within exposure)
open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_zero)
open Qrom (Prover probability xor)
open scoped Classical

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (seed : Selector W) (P : W → Hash → Prop) (R : ℕ)

def selectedFailure (test : SelectedEvent W a) :=
  selectedMass A Q a seed P R (fun d H w zs => ¬test d H w zs)

def selectedAllowance :=
  (Extract.loss + 1/(R:ℝ)) * selectedOccupied A Q a seed P

theorem selected_mass_weighted (test : SelectedEvent W a) :
    selectedMass A Q a seed P R test =
      selectedWeighted A Q a seed P R (fun d H w zs => if test d H w zs then 1 else 0) :=
  Finset.sum_congr rfl fun d _ => mass_weighted A Q a d (atSeed seed P d) R (test d)

theorem selected_work {limit first : ℕ} (H : Hash) (t : Delays a R) (w : W) (zs : Replies W a)
    (nz : selectedWeight A Q a seed P R H t w zs ≠ 0)
    (actual : ∀ i, Fin ((t i).val+1) → ℕ)
    (initial : first ≤ limit) (cap : ∀ i j, actual i j ≤ limit) :
    first + width a + (∑ i, ∑ j, actual i j) ≤ (1+R)*limit + width a :=
  work a R t actual (selected_support A Q a seed P R H t w zs nz).1 initial cap

theorem selected_partition (test : SelectedEvent W a) :
    selectedNeighbors A Q a seed P R =
      selectedMass A Q a seed P R test + selectedFailure A Q a seed P R test :=
  selected_split A Q a seed P R test

theorem selected_cover (gain cost : SelectedPayoff W a)
    (cover : ∀ d H w zs, Supported a d P H w zs → Matching a seed d H w zs →
      1 ≤ gain d H w zs + cost d H w zs) :
    selectedNeighbors A Q a seed P R ≤
      selectedWeighted A Q a seed P R gain + selectedWeighted A Q a seed P R cost := by
  rw [selectedNeighbors,selectedWeighted,selectedWeighted,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ =>
    weighted_cover A Q a d (atSeed seed P d) R (gain d) (cost d) ?_
  intro H w zs ok
  obtain ⟨hit,same⟩ := (matched_iff ..).mp ok
  exact cover d H w zs hit same

variable (pos : 0 < R)
include pos

theorem selected_compatible (test : SelectedEvent W a) (loss : ℝ)
    (miss : selectedFailure A Q a seed P R test ≤ loss) :
    probability A xor Q P ≤ selectedMass A Q a seed P R test + loss +
      (Extract.loss + 1/(R:ℝ)) * selectedOccupied A Q a seed P := by
  refine (selected_finite A Q a seed P R pos).trans (add_le_add ?_ le_rfl)
  rw [selected_partition A Q a seed P R test]
  exact add_le_add le_rfl miss

theorem selected_deficit (test : SelectedEvent W a) :
    probability A xor Q P - selectedAllowance A Q a seed P R -
      selectedFailure A Q a seed P R test ≤ selectedMass A Q a seed P R test := by
  rw [sub_le_iff_le_add,sub_le_iff_le_add]
  exact selected_compatible A Q a seed P R pos test _ le_rfl

theorem selected_weighted_recovery (gain cost : SelectedPayoff W a)
    (cover : ∀ d H w zs, Supported a d P H w zs → Matching a seed d H w zs →
      1 ≤ gain d H w zs + cost d H w zs) :
    probability A xor Q P ≤ selectedWeighted A Q a seed P R gain +
      selectedWeighted A Q a seed P R cost + selectedAllowance A Q a seed P R :=
  (selected_finite A Q a seed P R pos).trans
    (add_le_add (selected_cover A Q a seed P R gain cost cover) le_rfl)

theorem selected_compatible_cost (test : SelectedEvent W a) (cost : SelectedPayoff W a)
    (cover : ∀ d H w zs, Supported a d P H w zs → Matching a seed d H w zs →
      (if test d H w zs then 0 else 1) ≤ cost d H w zs) :
    probability A xor Q P - selectedAllowance A Q a seed P R -
      selectedWeighted A Q a seed P R cost ≤ selectedMass A Q a seed P R test := by
  rw [sub_le_iff_le_add,sub_le_iff_le_add,selected_mass_weighted]
  apply selected_weighted_recovery A Q a seed P R pos
  intro d H w zs ok same
  have upper := cover d H w zs ok same
  by_cases good : test d H w zs
  · rw [ite_eq_left good] at upper ⊢
    exact le_add_of_nonneg_right upper
  · rw [ite_eq_right good] at upper ⊢
    rwa [zero_add]

end Cryptix.CertiAkita.Direct.Fork.Tail
