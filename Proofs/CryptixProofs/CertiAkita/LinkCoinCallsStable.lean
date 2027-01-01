import CryptixProofs.CertiAkita.LinkCoinCallsStableFields
import CryptixProofs.CertiAkita.LinkCoinCallsRound

/-!
# Stability under changes outside the selected digest inputs

A receipt for one link transcript suffices. If a second oracle agrees
on the finite support, replay under that oracle succeeds with the very
same transcript, including the final point and session.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin.Calls

open Cryptix.CertiFRI
open LinkDigest (place)
open LinkPath (Hash)
open LinkWire (Transcript)

private theorem pass {b : Prop} [Decidable b] (h : b) : (guard b : Option Unit) = some () := by
  simp [guard,h]

attribute [local irreducible] LinkWire.unsigned? LinkWire.report? LinkWire.moment?
  LinkGame.seed? LinkGame.bind? LinkGame.round? fields

variable {H H' : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64}
  {t : Transcript}

theorem replay_stable (h : Receipt H nv ctx root air wire t)
    (same : ∀ q ∈ support h, H' q = H q) :
    LinkGame.replay? (H' ∘ place) nv ctx root air wire (fields H') = some t := by
  have shape : (LinkWire.validContext ctx && air.size != 0 &&
      wire.size == LinkWire.wireSize nv) = true := by
    simp only [LinkWire.validContext,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bne_iff_ne]
    exact ⟨⟨⟨h.ctxSize,h.context⟩,h.nonempty⟩,h.length⟩
  have gold : (List.range LinkWire.componentCount).mapM ((fields H').gold t.seed) =
      some t.gold.toList := by
    rw [gold_field_stable h same]
    exact h.gold
  have draw := draw_field_stable h same
  have initial := bind_stable h same
  have final := session_stable h same
  have ordered := rounds_stable h same
  unfold LinkGame.replay?
  refine Option.bind_eq_some_iff.mpr ⟨(),pass h.selected,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨(),pass shape,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨t.nonce,h.nonce,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨(),pass h.work,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨t.seed,seed_stable h same,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨t.gold.toList,gold,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨t.reports.toList,h.reports,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨t.moments.toList,h.moments,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨t.state0,initial,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨t.r,(congrFun draw 0).trans h.r,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨t.s,(congrFun draw 1).trans h.s,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨t.w,(congrFun draw 2).trans h.w,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨⟨t.finalState,t.bodies,t.point⟩,ordered,?_⟩
  simp only [Option.pure_def,Array.toArray_toList,final,← h.nv_eq]

theorem receipt_stable (h : Receipt H nv ctx root air wire t)
    (same : ∀ q ∈ support h, H' q = H q) : Receipt H' nv ctx root air wire t :=
  LinkGame.replay_receipt (replay_stable h same)

end Cryptix.CertiAkita.LinkCoin.Calls
