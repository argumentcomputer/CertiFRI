import CryptixProofs.CertiAkita.DirectExtractDisturbanceNative

/-!
# Transport an arbitrary-entropy measurement through a suffix

Compare the recorded execution with the unmeasured state labelled
only at the current time. The per-step distance is the square root
of a sum over the actual branch commutators. Prediction of any
particular label is unnecessary in this estimate.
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

open Cryptix.CertiFRI.Qrom (normQ_nonneg normQ_add_le normQ_zero)

variable {W L : Type} [Fintype W] [Fintype L]
    (A : Prover Space Digest64 W) (r : Read W L) (H : Hash)

/-- A comparison state. No trajectory of comparison labels is added
to the actual recorded prover. -/
def tagged (l : L) (f : Basis W → L) (ψ : QState (Basis W)) :=
  permUnitary (Read.copy ⟨0,l,f⟩) (embed l ψ)

omit [Fintype W] [Fintype L] in
theorem tagged_slice (l i : L) (f : Basis W → L) (ψ : QState (Basis W)) :
    slice (tagged l f ψ) i = proj (fun w => f w = i) ψ :=
  (Read.mk 0 l f).slice_copy ψ i

theorem tagged_norm (l : L) (f : Basis W → L) (ψ : QState (Basis W)) :
    sqNorm (tagged l f ψ) = sqNorm ψ :=
  ((isUnitary_permUnitary (Read.copy ⟨0,l,f⟩)).preserve_sqNorm _).trans (embed_norm l ψ)

theorem tagged_prob (l : L) (f : Basis W → L) (ψ : QState (Basis W)) (P : W → Prop) :
    measProb (fun w => P w.2.2.1) (tagged l f ψ) = measProb (fun w => P w.2.2) ψ := by
  have eq : proj (fun w => P w.2.2.1) (tagged l f ψ) =
      tagged l f (proj (fun w => P w.2.2) ψ) := by
    funext i
    by_cases yes : P i.2.2.1 <;>
      simp [proj,tagged,permUnitary,Read.copy,embed,layout,yes]
    split <;> simp_all
  rw [measProb,eq,tagged_norm]
  rfl

def gate (n : ℕ) := A.step (n+1) ∘ query H

theorem unit_gate (n : ℕ) : IsUnitary (gate A H n) :=
  (A.unitary _).comp (query_unitary _)

variable (track : ℕ → Basis W → L)

def target (n : ℕ) := tagged r.blank (track n) (state A n H)

def gap (n : ℕ) := normQ
  (target A r H track (n+1) - liftStep (gate A H n) (target A r H track n))

theorem gap_squared (n : ℕ) :
    gap A r H track n ^ 2 =
      ∑ i, sqNorm
        (proj (fun w => track (n+1) w = i) (state A (n+1) H) -
          gate A H n (proj (fun w => track n w = i) (state A n H))) := by
  rw [gap,CertiFRI.Qrom.normQ_sq,slices]
  refine Finset.sum_congr rfl fun i _ => ?_
  change sqNorm (slice (target A r H track (n+1)) i -
    slice (liftStep (gate A H n) (target A r H track n)) i) = _
  rw [slice_lift,target,target,tagged_slice,tagged_slice]

theorem suffix_step (n : ℕ) (time : r.round ≤ n) :
    state (record r A) (n+1) H = liftStep (gate A H n) (state (record r A) n H) := by
  rw [state_eq,before_succ]
  have step : (record r A).step (n+1) = liftStep (A.step (n+1)) :=
    ite_eq_right (by omega : n+1 ≠ r.round)
  rw [step]
  rfl

theorem transport (start : track r.round = r.label) (Q : ℕ) (time : r.round ≤ Q) :
    normQ (target A r H track Q - state (record r A) Q H) ≤
      ∑ n ∈ Finset.Ico r.round Q, gap A r H track n := by
  induction Q, time using Nat.le_induction with
  | base =>
    have eq : target A r H track r.round = state (record r A) r.round H := by
      rw [target,start,state_eq (record r A),before_copy A r H r.round le_rfl]
      have step : (record r A).step r.round =
          permUnitary r.copy ∘ liftStep (A.step r.round) := ite_eq_left rfl
      rw [step,Function.comp_apply,lift_embed _ (A.unitary _)]
      rfl
    rw [eq,sub_self,normQ_zero,Finset.Ico_self,Finset.sum_empty]
  | succ n h ih =>
    let u := liftStep (L:=L) (gate A H n)
    let x := target A r H track n
    let y := state (record r A) n H
    have unit : IsUnitary u := lift_unitary (unit_gate A H n)
    have steady : normQ (u x-u y) = normQ (x-y) := by
      rw [sub_eq_add_neg,← unit.map_neg,← unit.map_add,unit.preserve_normQ,sub_eq_add_neg]
    rw [suffix_step A r H n h,Finset.sum_Ico_succ_top h,add_comm _ (gap A r H track n)]
    have tri := normQ_add_le (target A r H track (n+1)-u x) (u x-u y)
    rw [sub_add_sub_cancel,steady] at tri
    exact tri.trans (add_le_add le_rfl ih)

end Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
