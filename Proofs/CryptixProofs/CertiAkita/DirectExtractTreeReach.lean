import CryptixProofs.CertiAkita.DirectExtractTreeAnchor

/-!
# Probability of a continued anchor missing its own compatible tree

Each occurrence is tested against the original table and the actual
measured register. The bound controls the complement of the existence
event, in addition to the algorithmic mass bound. This step never
assumes the prover can decide the existence event.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Extract.Tree

open Shallow.ShellAdvantage.Shared
open Shallow.ShellJoint (fiber)
open Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.Qrom (measProb sqNorm proj)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (Prover probability)
open scoped Classical


variable {W J K : Type} [Fintype W] [Fintype K] [Fintype J] (C : Plan W J K)
  (R : ℕ) (D : Test C R) (S : ℕ) (check : Check C R S)

def reached (w : W) (H : Hash) : Prop :=
  ∃ (j : J) (r : Record C R j S),
    r.2.1.2.2.1 = w ∧ Nested C R D j H r ∧ check j H r

def absent (w : W) (H : Hash) :=
  accepted C.pick w H ∧ ¬ reached C R D S check w H

omit [Fintype J] [Fintype K] in
theorem split_event :
    probability C.prover Qrom.xor C.queries (accepted C.pick) =
      probability C.prover Qrom.xor C.queries (absent C R D S check) +
      probability C.prover Qrom.xor C.queries
        (fun w H => accepted C.pick w H ∧ reached C R D S check w H) := by
  unfold probability
  rw [←mul_add,←Finset.sum_add_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun G _ => ?_)
  unfold measProb sqNorm
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hit : reached C R D S check z.2.2 G <;> simp [proj,absent,hit]

theorem subset (fast : Bool) :
    probability C.prover Qrom.xor C.queries (absent C R D S check) +
      certified C R D S check fast ≤
      probability C.prover Qrom.xor C.queries (accepted C.pick) := by
  rw [split_event C R D S check]
  refine add_le_add le_rfl (le_trans ?_ (domination C R D (reached C R D S check) S check fast))
  unfold certified anchored
  refine Finset.sum_le_sum fun j _ => avg_mono fun H => Finset.sum_le_sum fun r _ => ?_
  rw [filtered]
  by_cases zero : contribution C R D S check fast j H r = 0
  · rw [zero]
    split <;> exact le_rfl
  obtain ⟨h,k⟩ := valid C R D S check fast j H r zero
  rw [ite_eq_left (show reached C R D S check r.2.1.2.2.1 H from ⟨j,r,rfl,h,k⟩)]

theorem missed (sp : 0 < S) (rp : 0 < R)
    {m : ℕ} (cap : ∀ j, (C.first j).width ≤ m) :
    probability C.prover Qrom.xor C.queries (absent C R D S check) ≤
    incompatible C R D S check true +
      ((m:ℝ)+1) * (childLoss C R D + (loss+1/(R:ℝ))*childCharge C) +
      (loss+1/(S:ℝ))*firstCost C := by
  have h := (subset C R D S check true).trans (retained C R D S check sp rp cap)
  linarith only [h]

theorem missed_retry (sp : 0 < S) (rp : 0 < R) :
    probability C.prover Qrom.xor C.queries (absent C R D S check) ≤
    incompatible C R D S check false + childLoss C R D +
      (loss+1/(S:ℝ))*firstCharge C R D + (loss+1/(R:ℝ))*childCharge C := by
  have h := (subset C R D S check false).trans (full C R D S check sp rp)
  linarith only [h]

/-- Pure transcript collection is unconditional. It requires no
child extraction hypothesis and makes no claim about hidden digits. -/
theorem transcripts (sp : 0 < S) (rp : 0 < R) {m : ℕ}
    (cap : ∀ j, (C.first j).width ≤ m) :
    probability C.prover Qrom.xor C.queries
      (absent C R (fun _ _ _ => True) S (fun _ _ _ => True)) ≤
      ((m:ℝ)+1) * ((loss+1/(R:ℝ))*childCharge C) + (loss+1/(S:ℝ))*firstCost C := by
  have h := missed C R (fun _ _ _ => True) S (fun _ _ _ => True) sp rp cap
  have none : childLoss C R (fun _ _ _ => True) = 0 := by
    unfold childLoss
    refine Finset.sum_eq_zero fun j _ => ?_
    have zero (H) : lost C R (fun _ _ _ => True) j H = 0 := by
      unfold lost
      exact Finset.sum_eq_zero fun _ _ => ite_eq_left trivial
    rw [show lost C R (fun _ _ _ => True) j = fun _ => 0 from funext zero,avg_zero]
  have good : incompatible C R (fun _ _ _ => True) S (fun _ _ _ => True) true = 0 := by
    unfold incompatible
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [ite_true,Finset.sum_const_zero,avg_zero]
  rw [none,good,zero_add,zero_add] at h
  exact h

end Cryptix.CertiAkita.Direct.Extract.Tree
