import CryptixProofs.CertiAkita.DirectExtractTreeRetained

/-!
# Two-edge collection with explicit child and compatibility errors

A child filter can test each complete second-edge transcript locally.
A separate final check can enforce compatibility among all first
neighbors and their descendants. Both deductions are real probability
masses. No existence, cheap extraction or consistency of registered
arrays is assumed.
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


variable {W J K : Type} [Fintype W] [Fintype K] (C : Plan W J K)
  (R : ℕ) (D : Test C R) (S : ℕ)

abbrev Check := ∀ j, Hash → Record C R j S → Prop

def value (fast : Bool) (j : J) (H : Hash) (r : Record C R j S) :=
  if fast then pooled C R D j H r else mass C R D j H r

theorem value_nn (fast : Bool) (j : J) (H : Hash) (r : Record C R j S) :
    0 ≤ value C R D S fast j H r := by
  unfold value
  split
  · exact (pooled_bounds ..).1
  · exact nonneg ..

variable (compatible : Check C R S)

def contribution (fast : Bool) (j : J) (H : Hash) (r : Record C R j S) :=
  if compatible j H r then value C R D S fast j H r else 0

theorem valid (fast : Bool) (j : J) (H : Hash) (r : Record C R j S)
    (nz : contribution C R D S compatible fast j H r ≠ 0) :
    Nested C R D j H r ∧ compatible j H r := by
  unfold contribution at nz
  split at nz
  · next ok =>
    refine ⟨?_,ok⟩
    unfold value at nz
    split at nz
    · exact pooled_nested C R D j H r nz
    · exact nested C R D j H r nz
  · exact (nz rfl).elim

variable [Fintype J]

def certified (fast : Bool) :=
  ∑ j, avg fun H => ∑ r, contribution C R D S compatible fast j H r

def incompatible (fast : Bool) :=
  ∑ j, avg fun H => ∑ r : Record C R j S,
    if compatible j H r then 0 else value C R D S fast j H r

theorem partition (fast : Bool) :
    certified C R D S compatible fast + incompatible C R D S compatible fast =
    if fast then efficientMass C R D S else treeMass C R D S := by
  have eq : certified C R D S compatible fast + incompatible C R D S compatible fast =
      ∑ j, avg fun H => ∑ r, value C R D S fast j H r := by
    rw [certified,incompatible,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [←avg_add]
    refine congrArg avg (funext fun H => ?_)
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold contribution
    split <;> simp
  rw [eq]
  cases fast
  · simp only [Bool.false_eq_true,ite_false,treeMass,value,law]
  · simp only [ite_true,efficientMass,value,pooled_law]

theorem full (sp : 0 < S) (rp : 0 < R) :
    probability C.prover Qrom.xor C.queries (accepted C.pick) ≤
    certified C R D S compatible false + incompatible C R D S compatible false +
      childLoss C R D + (loss+1/(S:ℝ))*firstCharge C R D +
      (loss+1/(R:ℝ))*childCharge C := by
  rw [partition]
  exact collection C R D S sp rp

theorem retained (sp : 0 < S) (rp : 0 < R)
    {m : ℕ} (cap : ∀ j, (C.first j).width ≤ m) :
    probability C.prover Qrom.xor C.queries (accepted C.pick) ≤
    certified C R D S compatible true + incompatible C R D S compatible true +
      ((m:ℝ)+1) * (childLoss C R D + (loss+1/(R:ℝ))*childCharge C) +
      (loss+1/(S:ℝ))*firstCost C := by
  rw [partition]
  exact efficient C R D S sp rp cap

omit [Fintype K] in
/-- A loose public charge obtained by paying every eligible lane.
Conditional support can give a strictly better count. -/
theorem all_lanes : firstCost C ≤ ∑ j, ((C.first j).width:ℝ) :=
  Finset.sum_le_sum fun _ _ => exposure_le _ _

def chargeAt (m : ℕ) := firstCost C + ((m:ℝ)+1)*childCharge C

def excess (k : ℕ) := probability C.prover Qrom.xor C.queries (accepted C.pick) - k*loss

attribute [local irreducible] loss childLoss childCharge firstCost certified incompatible

/-- S = R = 2 d k is sufficient for half of a promised gap ≥ 1/d,
before charging actual descendant and compatibility failures.
The charge k here includes the factor m+1 on the child fibers. -/
theorem calibrated {m d k : ℕ} (cap : ∀ j, (C.first j).width ≤ m)
    (hd : 0 < d) (hk : 0 < k) (paid : chargeAt C m ≤ k)
    (promise : 1/(d:ℝ) ≤ excess C k)
    (localCheck : Test C (2*d*k)) (check : Check C (2*d*k) (2*d*k)) :
    let B := 2*d*k
    excess C k/2 - ((m:ℝ)+1)*childLoss C B localCheck -
      incompatible C B localCheck B check true ≤ certified C B localCheck B check true := by
  intro B
  have positive : 0 < B := by unfold B; positivity
  have bound := retained C B localCheck B check positive positive cap
  have lp := loss_pos
  have fee := mul_le_mul_of_nonneg_left paid
    (show 0 ≤ loss + 1/(B:ℝ) by positivity)
  have scalar : (loss + 1/(B:ℝ)) * k = k*loss + 1/(d:ℝ)/2 := by
    unfold B
    push_cast
    field_simp
  rw [scalar] at fee
  unfold chargeAt at fee
  unfold excess at promise ⊢
  linarith only [fee,bound,promise]

end Cryptix.CertiAkita.Direct.Extract.Tree
