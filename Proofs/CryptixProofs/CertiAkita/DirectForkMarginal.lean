import CryptixProofs.CertiAkita.DirectForkMarginalFixed

/-!
# Restricting a selected family to a property of its anchor

The property B may depend on the original oracle and work word.
It never participates in the predicate used for fresh draws.
Restricting to B loses at most the deficit of the entire family,
which is already charged by the shared retry allowance.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Shallow.ShellAdvantage.Shared (count timeMass waitMass within unrestricted delay_nonneg)
open Cryptix.CertiFRI.Oracle.Program (avg avg_mono avg_add)
open Qrom (Prover probability xor)
open scoped Classical

open Extract (anchor anchor_sum acceptAt average_accept)

variable {W : Type} [Fintype W] (A : Prover Space Digest64 W) (Q : ℕ)
    (a : Profile) (seed : Selector W) (P : W → Hash → Prop) (R : ℕ)

theorem selected_anchor (B : W → Hash → Prop) :
    selectedMass A Q a seed P R (fun _ H w _ => B w H) ≤
      probability A xor Q (fun w H => P w H ∧ B w H) := by
  rw [selectedMass,selected_probability A Q seed]
  refine Finset.sum_le_sum fun d _ => ?_
  have eq : atSeed seed (fun w H => P w H ∧ B w H) d =
      (fun w H => atSeed seed P d w H ∧ B w H) := by
    funext w H
    exact propext (and_right_comm ..)
  rw [eq]
  exact anchor_upper A Q a d (atSeed seed P d) R B

theorem anchor_deficit (B : W → Hash → Prop) :
    0 ≤ probability A xor Q (fun w H => P w H ∧ B w H) -
      selectedMass A Q a seed P R (fun _ H w _ => B w H) ∧
    probability A xor Q (fun w H => P w H ∧ B w H) -
      selectedMass A Q a seed P R (fun _ H w _ => B w H) ≤
    probability A xor Q P - selectedNeighbors A Q a seed P R := by
  refine ⟨sub_nonneg.mpr (selected_anchor A Q a seed P R B),?_⟩
  conv =>
    rhs
    rw [probability_restrict A Q P B,selected_split A Q a seed P R (fun _ H w _ => B w H),
      add_sub_add_comm]
  exact le_add_of_nonneg_right (sub_nonneg.mpr
    (selected_anchor A Q a seed P R (fun w H => ¬B w H)))

theorem conditioned (pos : 0 < R) (B : W → Hash → Prop) :
    probability A xor Q (fun w H => P w H ∧ B w H) ≤
      selectedMass A Q a seed P R (fun _ H w _ => B w H) +
      selectedAllowance A Q a seed P R :=
  sub_le_iff_le_add'.mp ((anchor_deficit A Q a seed P R B).2.trans
    (sub_le_iff_le_add'.mpr (selected_finite A Q a seed P R pos)))

end Cryptix.CertiAkita.Direct.Fork.Tail
