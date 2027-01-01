import CryptixProofs.CertiAkita.DirectExtractRegistryBorn

/-!
# Joint two-layer registration by final measurement

Reduce the direct array premises to failed local recovery and the
two exact disagreement costs. The two losses are charged by a union
bound on the same accepted executions, even when both readout labels
are correlated. No hard problem or runtime estimate is assumed.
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

open Cryptix.CertiAkita.Direct.Sequential (lookup)

namespace Trial

variable {W : Type} [Fintype W] (T : Trial W)

theorem owed (ω : World W) {r : Record}
    (taken : T.takes ω r) (ok : T.explains ω r)
    (agree : ∀ e, T.read e ω = (T.samples e).mode ((T.samples e).key ω)) :
    Owed T.registry ω.1 r := by
  obtain ⟨⟨left,_,right,_⟩,_⟩ := taken
  obtain ⟨lw,rw,⟨len,_,_⟩,⟨count,_,_⟩,lc,rc,packed⟩ := ok
  have l : T.image .first ω = r.left.header.next := by
    rw [image,left]
    rfl
  have d : T.image .second ω = r.right.header.next := by
    rw [image,right]
    rfl
  have a := agree .first
  have b := agree .second
  rw [← T.registered,l] at a
  rw [← T.registered,d] at b
  unfold Owed Sequential.ValidDigits
  rw [← a,← b]
  have lsize : r.left.schema.active = (⟨.first,T.wide⟩ : Shape).active := by
    rw [Ticket.schema,lw]
  have rsize : r.right.schema.active = (⟨.second,T.wide⟩ : Shape).active := by
    rw [Ticket.schema,rw]
  exact ⟨⟨len.trans lsize.symm,lc⟩,⟨count.trans rsize.symm,rc⟩,packed⟩

def localFailure (ω : World W) :=
  ∃ r, T.takes ω r ∧ ¬T.explains ω r

def deficit (w : W) (H : Hash) :=
  ∃ r, Ran T.verifier (T.input w) H r ∧ T.later w H r.output ∧ ¬Owed T.registry H r

def aligned (ω : World W) := ∀ e, T.read e ω = (T.samples e).mode ((T.samples e).key ω)

theorem losses (event : World W → Prop)
    (bad : ∀ ω, event ω → ∃ r, T.takes ω r ∧ ¬(T.explains ω r ∧ T.aligned ω)) :
    mass T.prover T.queries event ≤
    mass T.prover T.queries T.localFailure + (T.samples .first).loss + (T.samples .second).loss := by
  rw [mass,mass,Samples.loss,Samples.loss,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have pos := born_nonneg T.prover T.queries ω
  have left := (T.samples .first).charge_nonneg ω
  have right := (T.samples .second).charge_nonneg ω
  by_cases fail : T.localFailure ω
  · rw [ite_eq_left fail]
    split <;> linarith only [pos,left,right]
  rw [ite_eq_right fail,zero_add]
  split
  · next yes =>
    obtain ⟨r,taken,wrong⟩ := bad ω yes
    have hit : T.explains ω r := by
      by_contra h
      exact fail ⟨r,taken,h⟩
    have live : T.active ω := ⟨r,taken,hit⟩
    obtain ⟨e,miss⟩ := not_forall.mp (fun good => wrong ⟨hit,good⟩)
    have same : (T.samples e).charge ω = born T.prover T.queries ω := by
      rw [Samples.charge_ne _ _ miss]
      exact ite_eq_left live
    cases e <;> linarith only [same,left,right]
  · exact add_nonneg left right

theorem deficit_le : probability T.prover xor T.queries T.deficit ≤
    mass T.prover T.queries T.localFailure + (T.samples .first).loss + (T.samples .second).loss := by
  rw [marginal]
  apply T.losses
  rintro ω ⟨r,run,later,wrong⟩
  exact ⟨r,⟨run,later⟩,fun h => wrong (T.owed _ ⟨run,later⟩ h.1 h.2)⟩

def wrong (w : W) (H : Hash) :=
  ∃ r, Ran T.verifier (T.input w) H r ∧ T.later w H r.output ∧ ¬Conclusions T.registry H r

def cost := mass T.prover T.queries T.localFailure +
  (T.samples .first).pairLoss + (T.samples .second).pairLoss + Sequential.price T.queries

theorem reduction : probability T.prover xor T.queries T.wrong ≤ T.cost := by
  have joint := Sequential.reduction T.verifier T.registry T.input T.prover T.queries T.later
  exact joint.trans (add_le_add (T.deficit_le.trans (add_le_add
    (add_le_add le_rfl (T.samples .first).loss_le) (T.samples .second).loss_le)) le_rfl)

end Trial

end Cryptix.CertiAkita.Direct.ExtractRegistry
