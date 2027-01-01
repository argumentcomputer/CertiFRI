import CryptixProofs.CertiAkita.LinkCoinOutcome
import CryptixProofs.CertiAkita.LinkCoinEvents

/-!
# The three physical sampler events of an incorrect link

The selected seed, signed reports, mixer and three scalar draws all
come from the accepted packet and the same personalized oracle. The
post-report event first fixes the erased header, thereby removing
any dependence of the test inputs on the post-report row.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open Cryptix.CertiWHIR (WhirHashOracle)
open LinkDigest (toDigest)
open LinkPath (Hash Source matrix observed)
open LinkWire (Transcript)
open WideAir (Public Obligations)
open LinkCheck (Packet)

variable {H : Hash} {A : WhirHashOracle} {x : Public} {b : Packet}
  {o : Obligations} {t : Transcript} {c : Book.Checked} {a : LinkAxis.Axes}

theorem Run.picked_d0 (run : Run H A x b o t c a) :
    d0 H (LinkPath.pick A x b) = toDigest t.seed := by
  rw [run.pick]
  exact LinkPath.chosen_seed run.receipt

theorem Run.picked_d1 (run : Run H A x b o t c a) :
    d1 H (LinkPath.pick A x b) = toDigest t.state0 := by
  rw [run.pick]
  exact LinkPath.chosen_state run.receipt 0

theorem Run.picked_root (run : Run H A x b o t c a) :
    toP3Digest (LinkPath.pick A x b).seed.root = o.pcs.root := by
  rw [run.pick]
  exact toP3Digest_ofP3Digest _

theorem Run.picked_air (run : Run H A x b o t c a) :
    air? A x (LinkPath.pick A x b).seed = some o.air := by
  rw [air?,run.picked_root,run.pick]
  exact LinkPath.request (b := b) run.prepared

theorem Run.dimension (run : Run H A x b o t c a) :
    LinkAxis.nv? o.air.zWhir.size = some t.nv :=
  (LinkAxis.nv_iff ..).mpr (LinkAxis.axes_receipt run.axes).domain.modes

theorem Run.picked_gold (run : Run H A x b o t c a) :
    golds (goldStream.view H (d0 H (LinkPath.pick A x b))) = some t.gold := by
  rw [run.picked_d0]
  exact field_gold run.receipt

theorem Run.picked_header (run : Run H A x b o t c a) :
    before? (goldStream.view H) t.nv (LinkPath.pick A x b).seed
      (boundKey H (LinkPath.pick A x b)) = some (erase t) := by
  rw [run.receipt.nv_eq,boundKey,run.picked_d0,run.pick]
  exact before_parsed run.receipt (field_gold run.receipt)

theorem Run.picked_post (run : Run H A x b o t c a) :
    let v := postStream.view H (d1 H (LinkPath.pick A x b))
    post v 0 = some t.r ∧ post v 1 = some t.s ∧ post v 2 = some t.w := by
  rw [run.picked_d1]
  exact ⟨(field_draw H t.state0 0).symm.trans run.receipt.r,
    (field_draw H t.state0 1).symm.trans run.receipt.s,
    (field_draw H t.state0 2).symm.trans run.receipt.w⟩

attribute [local irreducible] air? before? golds LinkAxis.axes? LinkPath.pick
  probes LinkCombined.SignMiss LinkCombined.Test LinkCombined.Invalid

theorem split (run : Run H A x b o t c a) (X : Source)
    (bad : ¬ LinkPath.Correct X o t) (opened : ¬ LinkPath.OpeningError X o t)
    (noMistake : ¬ LinkCombined.SumcheckMiss t (matrix X o.pcs.root t)
      (LinkCombined.atWeight t a (probes (signStream.view H) t))) :
    GoldError X A x b H ∨ SignError X A x b H ∨ ReportError X A x b H := by
  have axes := LinkAxis.axes_receipt run.axes
  have fault := discrepancy run.receipt axes (signStream.view H) run.endpoint X
    opened noMistake bad
  dsimp only at fault
  rw [← run.picked_root] at fault
  rcases fault with collision | ⟨pass,invalid⟩
  · exact .inl (mixer_bad (X := X) (s := (LinkPath.pick A x b).seed) (h := axes.domain)
      collision run.picked_air run.picked_gold)
  right
  by_cases sign : LinkCombined.SignMiss
      (matrix X (toP3Digest (LinkPath.pick A x b).seed.root) t) (probes (signStream.view H) t)
  · left
    simp only [SignError,run.picked_d0]
    exact sign_bad_probes (X := X) (s := (LinkPath.pick A x b).seed)
      (t := t) (S := signStream.view H) sign run.picked_air run.dimension
  · right
    obtain ⟨r,s,w⟩ := run.picked_post
    have postFault : PostError (matrix X (toP3Digest (LinkPath.pick A x b).seed.root) t)
        (observed t a (LinkAxis.mixer t)) (probes (signStream.view H) t)
        (postStream.view H (d1 H (LinkPath.pick A x b))) :=
      ⟨t.r,t.s,t.w,r,s,w,pass,invalid⟩
    exact after_hit run.picked_air run.dimension run.picked_header run.axes sign postFault

end Cryptix.CertiAkita.LinkCoin
