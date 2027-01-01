import CryptixProofs.CertiAkita.DirectExtractRegistryTransfer

/-!
# Operational lower bound for the two measured hidden arrays

This conclusion mentions the actual measured labels, not the
noncomputable registry used in the proof. The experiment supplies
its packet, the two readouts and their common setup. Existence of
an efficient experiment with small recovery, disturbance and pair
losses remains an obligation.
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


namespace Trial

variable {W V : Type} [Fintype W] [Fintype V] (T : Trial W)

/-- All local opening checks and both actual recovered alphabets,
including the original second scalar prior to the trace switch. -/
def recovered (ω : World W) :=
  ∃ r, T.takes ω r ∧ T.explains ω r ∧
    DigitCheck.Ranged r.left.schema (T.read .first ω) ∧
    DigitCheck.Ranged r.right.schema (T.read .second ω) ∧
    TraceLine.Original (T.read .second ω) r.ticket.prev

def continued (w : W) (H : Hash) :=
  ∃ r, Ran T.verifier (T.input w) H r ∧ T.later w H r.output

def missed (ω : World W) :=
  T.continued ω.2.2.2 ω.1 ∧ ¬T.recovered ω ∧
  ¬Sequential.Loss T.verifier T.registry (T.input ω.2.2.2) ω.1

theorem uncovered (ω : World W) (bad : T.missed ω) :
    ∃ r, T.takes ω r ∧ ¬(T.explains ω r ∧ T.aligned ω) := by
  obtain ⟨⟨r,run,later⟩,miss,safe⟩ := bad
  have taken : T.takes ω r := ⟨run,later⟩
  refine ⟨r,taken,?_⟩
  rintro ⟨ok,agree⟩
  have conclusion := Sequential.clean run (T.owed ω taken ok agree) safe
  have a := agree .first
  have b := agree .second
  have l : T.image .first ω = r.left.header.next := by rw [image,run.1]; rfl
  have d : T.image .second ω = r.right.header.next := by rw [image,run.2.2.1]; rfl
  rw [← T.registered,l] at a
  rw [← T.registered,d] at b
  unfold Conclusions at conclusion
  rw [← a,← b] at conclusion
  exact miss ⟨r,taken,ok,conclusion⟩

theorem measure_recovery :
    probability T.prover xor T.queries T.continued ≤
    mass T.prover T.queries T.recovered + T.cost := by
  have fail := (T.losses T.missed T.uncovered).trans (add_le_add
    (add_le_add le_rfl (T.samples .first).loss_le) (T.samples .second).loss_le)
  have oracle := Sequential.joint T.verifier T.registry T.input T.prover T.queries
  refine le_trans ?_ (add_le_add le_rfl (add_le_add fail oracle))
  rw [marginal,marginal]
  unfold mass
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have pos := born_nonneg T.prover T.queries ω
  by_cases l : Sequential.Loss T.verifier T.registry (T.input ω.2.2.2) ω.1
  · rw [ite_eq_left l]
    split_ifs <;> linarith only [pos]
  by_cases r : T.recovered ω
  · rw [ite_eq_left r]
    split_ifs <;> linarith only [pos]
  by_cases a : T.continued ω.2.2.2 ω.1
  · have miss : T.missed ω := ⟨a,r,l⟩
    rw [ite_eq_left miss]
    split_ifs <;> linarith only [pos]
  · rw [ite_eq_right a]
    split_ifs <;> linarith only [pos]

theorem source_recovery (A : Prover Space Digest64 V) (Q : ℕ)
    (project : W → V) (publicInput : V → Packet) (later : V → Hash → TraceLine.Claim → Prop)
    (inputEq : ∀ w, T.input w = publicInput (project w))
    (laterEq : ∀ w, T.later w = later (project w)) :
    probability A xor Q (fun v H => ∃ r,
      Ran T.verifier (publicInput v) H r ∧ later v H r.output) ≤
      mass T.prover T.queries T.recovered + T.cost +
        disturbance A Q T.prover T.queries project := by
  let P := fun v H => ∃ r, Ran T.verifier (publicInput v) H r ∧ later v H r.output
  have same : (fun w => P (project w)) = T.continued := by
    funext w H
    rw [continued,inputEq,laterEq]
  have bound := compare A Q T.prover T.queries project P
  rw [same] at bound
  exact bound.trans (add_le_add T.measure_recovery le_rfl)

end Trial
end Cryptix.CertiAkita.Direct.ExtractRegistry
