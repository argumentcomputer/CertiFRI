import CryptixProofs.CertiAkita.DirectExtractRegistryDisputes

/-!
# Transfer from a measured recovery procedure to a source prover

The recovery experiment may use a larger work register and a different
query budget. Price the positive variation of the *joint* public
readout and oracle law after forgetting its auxiliary registers. The
comparison includes rejections and has no postselection. The procedure,
its running time and a useful bound on this variation remain required.
-/
noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractRegistry
open scoped Classical

open DigitCheck (Edge Shape Ticket)
open QuadField (p F scalar)
open Cryptix.CertiAkita.Direct.Sequential (Record Book Packet Ran Owed Conclusions Surround)
open TraceLine (Hash)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover probability xor)

variable {W V : Type} [Fintype W] [Fintype V]

def law (A : Prover Space Digest64 W) (Q : ℕ) (project : W → V) (o : Hash × V) :=
  ∑ ω : World W, if (ω.1,project ω.2.2.2) = o then born A Q ω else 0

theorem law_event (A : Prover Space Digest64 W) (Q : ℕ) (project : W → V)
    (P : V → Hash → Prop) :
    probability A xor Q (fun w => P (project w)) =
      ∑ o : Hash × V, if P o.2 o.1 then law A Q project o else 0 := by
  rw [marginal]
  unfold law mass
  have distribute (o : Hash × V) :
      (if P o.2 o.1 then
        ∑ ω : World W, if (ω.1,project ω.2.2.2) = o then born A Q ω else 0 else 0) =
      ∑ ω : World W, if (ω.1,project ω.2.2.2) = o then
          (if P (project ω.2.2.2) ω.1 then born A Q ω else 0) else 0 := by
    by_cases h : P o.2 o.1
    · rw [ite_eq_left h]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split
      · next eq => rw [← eq] at h;rw [ite_eq_left h]
      · rfl
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun ω _ => ?_
      split
      · next eq => rw [← eq] at h;rw [ite_eq_right h]
      · rfl
  simp_rw [distribute]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ =>
    (Finset.sum_ite_eq_of_mem Finset.univ (ω.1,project ω.2.2.2)
      (fun _ => if P (project ω.2.2.2) ω.1 then born A Q ω else 0) (Finset.mem_univ _)).symm

def disturbance (A : Prover Space Digest64 V) (Q : ℕ)
    (M : Prover Space Digest64 W) (R : ℕ) (project : W → V) :=
  ∑ o, max (law A Q id o - law M R project o) 0

theorem compare (A : Prover Space Digest64 V) (Q : ℕ)
    (M : Prover Space Digest64 W) (R : ℕ) (project : W → V) (P : V → Hash → Prop) :
    probability A xor Q P ≤ probability M xor R (fun w => P (project w)) +
      disturbance A Q M R project := by
  have source : probability A xor Q P =
      ∑ o : Hash × V, if P o.2 o.1 then law A Q id o else 0 := law_event A Q id P
  rw [source,law_event,disturbance,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun o _ => ?_
  split
  · linarith only [le_max_left (law A Q id o - law M R project o) 0]
  · exact le_add_of_nonneg_right (le_max_right ..)

theorem disturbance_zero (A : Prover Space Digest64 V) (Q : ℕ)
    (M : Prover Space Digest64 W) (R : ℕ) (project : W → V)
    (faithful : ∀ o, law A Q id o = law M R project o) :
    disturbance A Q M R project = 0 := by
  unfold disturbance
  simp only [faithful,sub_self,max_self,Finset.sum_const_zero]

/-- Price the two readouts jointly. The source only exposes its public
measurement. Both witness vectors are read from the recovery experiment,
and its own query count is charged in the sequential range / line price. -/
theorem source_bound (T : Trial W) (A : Prover Space Digest64 V) (Q : ℕ) (project : W → V)
    (publicInput : V → Packet) (later : V → Hash → TraceLine.Claim → Prop)
    (inputEq : ∀ w, T.input w = publicInput (project w))
    (laterEq : ∀ w, T.later w = later (project w)) :
    probability A xor Q (fun v H => ∃ r,
      Ran T.verifier (publicInput v) H r ∧ later v H r.output ∧
      ¬ Conclusions T.registry H r) ≤
      T.cost + disturbance A Q T.prover T.queries project := by
  refine (compare A Q T.prover T.queries project _).trans (add_le_add ?_ le_rfl)
  let P := fun v H => ∃ r, Ran T.verifier (publicInput v) H r ∧
    later v H r.output ∧ ¬ Conclusions T.registry H r
  have same : (fun w => P (project w)) = T.wrong := by
    funext w H
    rw [Trial.wrong,inputEq,laterEq]
  change probability T.prover xor T.queries (fun w => P (project w)) ≤ _
  rw [same]
  exact T.reduction

end Cryptix.CertiAkita.Direct.ExtractRegistry
