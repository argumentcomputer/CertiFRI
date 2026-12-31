import CryptixProofs.CertiAkita.MarkedQuery

/-!
# Exact QROM mass of a partition of the final outcomes

The partition may depend on the full oracle as well as the measured
output. It is used in the probability statement only. The prover makes
no query for its classification.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom

open Cryptix.CertiFRI.Qrom
open scoped Classical

variable {X Y W C : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W] [Fintype C]

private theorem single {P : Prop} (hit : C → Prop)
    (all : P ↔ ∃ c, hit c) (one : ∀ c d, hit c → hit d → c = d)
    (amp : ℂ) :
    ‖if P then amp else 0‖ ^ 2 = ∑ c, ‖if hit c then amp else 0‖ ^ 2 := by
  by_cases h : P
  · obtain ⟨c,hc⟩ := all.mp h
    rw [Finset.sum_eq_single c,ite_eq_left h,ite_eq_left hc]
    · intro d _ ne
      rw [ite_eq_right (fun hd => ne (one d c hd hc))]
      simp
    · simp
  · have miss (c : C) : ¬hit c := fun hc => h (all.mpr ⟨c,hc⟩)
    simp [h,miss]

theorem partition (A : Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
    (P : W → (X → Y) → Prop) (hit : C → W → (X → Y) → Prop)
    (all : ∀ w H, P w H ↔ ∃ c, hit c w H)
    (one : ∀ w H c d, hit c w H → hit d w H → c = d) :
    probability A op Q P = ∑ c, probability A op Q (hit c) := by
  unfold probability
  rw [←Finset.mul_sum,Finset.sum_comm (s := (Finset.univ : Finset C))]
  apply congrArg
  refine Finset.sum_congr rfl fun H _ => ?_
  unfold measProb sqNorm
  rw [Finset.sum_comm (s := (Finset.univ : Finset C))]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact single (fun c => hit c v.2.2 H) (all v.2.2 H) (one v.2.2 H) _

end Cryptix.CertiAkita.Qrom
