import CryptixProofs.CertiAkita.ReprogramTotal

/-!
# Averaging the interactive experiment over the measured public ticket

Every branch uses a unit state and is charged by its actual mass.
The conditional averaged functional is positive and preserves affine
combinations. No assumption about a positive probability of any
particular ticket is required.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public.FS

open Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiBlake2b (Digest64)
open Qrom.Reprogram OuterGkr
open scoped Classical

variable {W : Type} [Fintype W]
  (context : Digest64 → Context) (frame : W → ByteArray)
  (A : Qrom.Prover Domain Digest64 W) (Q : ℕ)
  (f g : Statistic W)

theorem weight_nonneg (V : Qrom.Prover Address Answers (Memory W)) (n : ℕ)
    (H : Front) (G : Table) (slot : Slot n) (x : Address) :
    0 ≤ weight context frame V n H G slot x := by
  cases slot with
  | none => exact measProb_nonneg ..
  | some p => cases p;exact sqNorm_nonneg _

theorem mean_mono (le : ∀ x U ψ, ‖ψ‖^2 = 1 → f x U ψ ≤ g x U ψ) :
    mean context frame A Q f ≤ mean context frame A Q g := by
  refine avg_mono fun H => avg_mono fun G => avg_mono fun slot => Finset.sum_le_sum fun x _ => ?_
  refine mul_le_mul_of_nonneg_left (avg_mono fun u => le x _ _ ?_) (weight_nonneg ..)
  exact normalized_unit ..

theorem mean_add :
    mean context frame A Q (fun x U ψ => f x U ψ + g x U ψ) =
      mean context frame A Q f + mean context frame A Q g := by
  simp only [mean,atSlot,avg_add,mul_add,Finset.sum_add_distrib]

theorem mean_const (a : ℝ) : mean context frame A Q (fun _ _ _ => a) = a := by
  have one (H : Front) (G : Table) (t : Step Q) :
      ∑ x, weight context frame (continuation A Q H) (Indexed.calls Q) H G t x = 1 :=
    total ..
  simp only [mean,atSlot,avg_const,←Finset.sum_mul,one,one_mul]

theorem mean_scale (a : ℝ) :
    mean context frame A Q (fun x U ψ => a * f x U ψ) = a * mean context frame A Q f := by
  have step (H : Front) (G : Table) (t : Step Q) :
      atSlot context frame (continuation A Q H) (Indexed.calls Q) H G t
        (fun x U ψ => a * f x U ψ) =
      a * atSlot context frame (continuation A Q H) (Indexed.calls Q) H G t f := by
    rw [atSlot,atSlot,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [scaled_average a,mul_left_comm]
  simp only [mean,step,scaled_average a]

theorem mean_bounds (unit : ∀ x U ψ, ‖ψ‖^2 = 1 → 0 ≤ f x U ψ ∧ f x U ψ ≤ 1) :
    0 ≤ mean context frame A Q f ∧ mean context frame A Q f ≤ 1 :=
  ⟨(mean_const context frame A Q 0).symm.le.trans
    (mean_mono context frame A Q _ _ fun x U ψ h => (unit x U ψ h).1),
   (mean_mono context frame A Q _ (fun _ _ _ => 1) fun x U ψ h => (unit x U ψ h).2).trans_eq
     (mean_const context frame A Q 1)⟩

end Cryptix.CertiAkita.OuterAir.Paired.Public.FS
