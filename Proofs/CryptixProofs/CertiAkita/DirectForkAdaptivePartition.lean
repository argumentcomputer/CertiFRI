import CryptixProofs.CertiAkita.DirectForkTail

/-!
# Selecting the third signed seed at the measured anchor

Acceptance is partitioned by the seed selected by the actual work
word and oracle. The selector need not be fixed before the run.
Each fresh response must accept and select the anchor's seed again.
The single budget R applies on whichever branch the anchor selects.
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

abbrev Selector (W : Type) := W → Hash → Digest64
abbrev SelectedEvent (W : Type) (a : Profile) := Digest64 → Event W a
abbrev SelectedPayoff (W : Type) (a : Profile) := Digest64 → Payoff W a

def atSeed {W : Type} (seed : Selector W) (P : W → Hash → Prop) (d : Digest64)
    (w : W) (H : Hash) : Prop :=
  P w H ∧ seed w H = d

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (seed : Selector W) (P : W → Hash → Prop) (R : ℕ)

def selectedOccupied := ∑ d, occupied A Q a d (atSeed seed P d)

def selectedNeighbors := ∑ d, neighbors A Q a d (atSeed seed P d) R

def selectedMass (test : SelectedEvent W a) :=
  ∑ d, mass A Q a d (atSeed seed P d) R (test d)

def selectedWeighted (cost : SelectedPayoff W a) :=
  ∑ d, weighted A Q a d (atSeed seed P d) R (cost d)

theorem selected_probability :
    probability A xor Q P = ∑ d, probability A xor Q (atSeed seed P d) := by
  let pick := fun w H => if P w H then some (seed w H) else none
  have all : Extract.accepted pick = P := by
    funext w H
    by_cases ok : P w H <;> simp [Extract.accepted,pick,ok]
  have part (d : Digest64) : Extract.indexed pick d = atSeed seed P d := by
    funext w H
    by_cases ok : P w H <;> simp [Extract.indexed,pick,atSeed,ok]
  simpa only [all,part] using Extract.accepted_eq A Q pick

theorem selected_upper (test : SelectedEvent W a) :
    selectedMass A Q a seed P R test ≤ probability A xor Q P := by
  rw [selected_probability A Q seed P,selectedMass]
  exact Finset.sum_le_sum fun d _ => mass_upper A Q a d (atSeed seed P d) R (test d)

theorem selected_neighbors_le :
    selectedNeighbors A Q a seed P R ≤ probability A xor Q P := by
  rw [selected_probability A Q seed P,selectedNeighbors]
  exact Finset.sum_le_sum fun d _ => neighbors_le A Q a d (atSeed seed P d) R

theorem selected_split (test : SelectedEvent W a) :
    selectedNeighbors A Q a seed P R =
      selectedMass A Q a seed P R test +
        selectedMass A Q a seed P R (fun d H w zs => ¬test d H w zs) := by
  rw [selectedMass,selectedMass,← Finset.sum_add_distrib,selectedNeighbors]
  exact Finset.sum_congr rfl fun d _ => split_mass A Q a d (atSeed seed P d) R (test d)

theorem selected_shared :
    (R:ℝ) * probability A xor Q P ≤ R * selectedNeighbors A Q a seed P R +
      (1 + R * Extract.loss) * selectedOccupied A Q a seed P := by
  rw [selected_probability A Q seed P,selectedNeighbors,selectedOccupied,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ => shared A Q a d (atSeed seed P d) R

theorem selected_finite (pos : 0 < R) :
    probability A xor Q P ≤ selectedNeighbors A Q a seed P R +
      (Extract.loss + 1/(R:ℝ)) * selectedOccupied A Q a seed P := by
  rw [selected_probability A Q seed P,selectedNeighbors,selectedOccupied,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ => finite A Q a d (atSeed seed P d) R pos

end Cryptix.CertiAkita.Direct.Fork.Tail
