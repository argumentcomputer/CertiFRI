import CryptixProofs.CertiAkita.DirectForkAdaptive
import CryptixProofs.CertiAkita.DirectExtractTreeSwap

/-!
# Transporting an event through one retained PLane03 reply

Conditional on the anchor, the retry hazard excludes a draw with
the original shell. After multiplying the stopped failure rate by
the full fiber mass, the discrepancy between the two hazards costs
at most one repeated-draw allowance. Averaging over the changed
entry then transports the remaining term to its ordinary marginal.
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

open Shallow.ShellJoint (fiber)
open Shallow.ShellAdvantage.Shared
  (occupation average_fiber spent spent_geometric exchange_sum unrestricted delay_nonneg)
open Shallow.ShellTicket (avg_scale)
open Extract.Tree (spent_nn limited lost_mass usable)
open Extract (anchor acceptAt)

namespace Transfer

private theorem unchanged (f : Hash → ℝ) (x : Space) (H : Hash) (y : Digest64) :
    fiber f x (Function.update H x y) = fiber f x H := by
  simp [fiber,Function.update_idem]

attribute [local irreducible] avg

theorem swap_bound (f b v : Hash → ℝ) (x : Space) (δ : ℝ)
    (nf : ∀ H, 0 ≤ f H) (nb : ∀ H, 0 ≤ b H) (one : ∀ H, v H ≤ 1)
    (scale : ∀ H, fiber f x H * v H ≤ fiber b x H + δ) :
    (avg fun H => f H * v H) ≤ avg b + δ * avg (occupation f x) := by
  let pay := fun H => f H * v H
  change avg pay ≤ _
  rw [← average_fiber pay x,← average_fiber b x,← avg_scale,← avg_add]
  refine avg_mono fun H => ?_
  have nfib : 0 ≤ fiber f x H := avg_zero.symm.le.trans (avg_mono fun _ => nf _)
  rcases nfib.eq_or_lt with zero | positive
  · have small : fiber pay x H ≤ fiber f x H :=
      avg_mono fun _ => mul_le_of_le_one_right (nf _) (one _)
    have nonneg : 0 ≤ fiber b x H := avg_zero.symm.le.trans (avg_mono fun _ => nb _)
    rw [occupation,ite_eq_left zero.symm,mul_zero,add_zero]
    exact small.trans (zero.symm.le.trans nonneg)
  rw [occupation,ite_eq_right positive.ne',mul_one]
  apply le_of_mul_le_mul_left _ positive
  have expand (g : Hash → ℝ) : fiber g x H = avg (fun y => g (Function.update H x y)) := rfl
  rw [expand pay,← avg_scale,mul_comm (fiber f x H) (fiber b x H + δ),expand f,← avg_scale]
  refine avg_mono fun y => ?_
  let G := Function.update H x y
  have atG := scale G
  unfold G at atG
  rw [unchanged,unchanged] at atG
  change fiber f x H * (f G * v G) ≤ (fiber b x H + δ) * f G
  rw [mul_left_comm,mul_comm (fiber b x H + δ)]
  exact mul_le_mul_of_nonneg_left atG (nf G)

theorem stop_le (R : ℕ) {q v : ℝ} (nv : 0 ≤ v) (sq : q ≤ 1) :
    (q-v)*spent R q ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (sub_le_self q nv) (spent_nn R sq)
  rw [spent_geometric] at h
  exact h.trans (sub_le_self _ (pow_nonneg (sub_nonneg.mpr sq) _))

theorem stop_scaled (R : ℕ) {x q v b δ : ℝ}
    (nv : 0 ≤ v) (le : v ≤ q) (sq : q ≤ 1) (nd : 0 ≤ δ)
    (small : q-v ≤ b) (cover : x ≤ q+δ) :
    x * ((q-v)*spent R q) ≤ b+δ := by
  have loss := stop_le R nv sq
  refine (mul_le_mul_of_nonneg_right cover
    (mul_nonneg (sub_nonneg.mpr le) (spent_nn R sq))).trans ?_
  rw [add_mul,mul_left_comm q,spent_geometric]
  exact add_le_add ((mul_le_of_le_one_right (sub_nonneg.mpr le)
    (sub_le_self _ (pow_nonneg (sub_nonneg.mpr sq) _))).trans small)
    (mul_le_of_le_one_right nd loss)

theorem cube_le {m : ℕ} (q : Fin m → ℝ) (nn : ∀ i, 0 ≤ q i) (hi : ∀ i, q i ≤ 1)
    (R : ℕ) : within R q ≤ 1 := by
  have trim : within R q ≤ ∑ t : Fin m → Fin R, timeMass q t := by
    refine Finset.sum_le_sum fun t _ => ?_
    split
    · exact le_rfl
    · exact delay_nonneg q nn hi t
  apply trim.trans
  rw [unrestricted]
  exact Finset.prod_le_one₀ (fun i _ =>
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (hi i)) (sub_le_self _ (nn i))))
    (fun i _ => sub_le_self _ (pow_nonneg (sub_nonneg.mpr (hi i)) _))

theorem stopped_loss {m : ℕ} (q v : Fin m → ℝ) (R : ℕ) {f g b : ℝ}
    (nv : ∀ i, 0 ≤ v i) (le : ∀ i, v i ≤ q i) (hi : ∀ i, q i ≤ 1)
    (ng : 0 ≤ g) (nb : 0 ≤ b) (eq : f = g+b) :
    f * within R q ≤ g * limited q v R +
      (b + ∑ i, f * ((q i-v i)*spent R (q i))) := by
  have left := mul_le_of_le_one_right nb (cube_le q (fun i => (nv i).trans (le i)) hi R)
  have lost := mul_le_mul_of_nonneg_left (lost_mass q v nv le hi R) ng
  have right := mul_le_mul_of_nonneg_right (show g ≤ f by rw [eq];exact le_add_of_nonneg_right nb)
    (Finset.sum_nonneg (s:=Finset.univ) (fun i _ =>
      mul_nonneg (sub_nonneg.mpr (le i)) (spent_nn R (hi i))))
  rw [← Finset.mul_sum,eq,add_mul]
  rw [eq] at right
  linarith only [left,lost,right]

end Transfer
end Cryptix.CertiAkita.Direct.Fork.Tail
