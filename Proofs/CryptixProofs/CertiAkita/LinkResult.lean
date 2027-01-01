import CryptixProofs.CertiAkita.LinkAir
import CryptixProofs.CertiAkita.LinkBook
import CryptixProofs.CertiAkita.LinkFrame
import CryptixProofs.CertiAkita.LinkOutcome

/-!
# Receipt for an accepted linked verification

The AIR, sumcheck and PCS receipts use exactly the same frame. The
conditional column conclusion records every remaining opening and
sumcheck premise. The uniform algebraic bound and the three-query
block-oracle bound concern different experiments.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCheck

open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiFRI.Oracle (FractionLE)
open WideAir (Public Obligations)
open LinkWire (Transcript)
open LinkCombined (sampleSigns WeightExact Matrix Strategy Fault Matches)

variable {b : Packet} {o : Obligations} {t : Transcript} {axes : LinkAxis.Axes}

structure Bridge (b : Packet) (o : Obligations) (t : Transcript) (axes : LinkAxis.Axes) : Prop where
  wire : LinkWire.Receipt o.pcs.nv b.ctx o.pcs.root.toBytes b.air b.link t
  factors : LinkAxis.Receipt t o.air axes
  endpoint : LinkKernel.check t axes o.pcs.value = true
  history : ∃ y, LinkKernel.Replay o.pcs.nv t y ∧
    Fp128.Ext.scalar y = Fp128.Ext.scalar o.pcs.value *
      LinkCombined.mle t (LinkCombined.atWeight t axes (sampleSigns t))
  kernel : WeightExact t axes (sampleSigns t)

attribute [local irreducible] LinkKernel.check LinkAxis.axes? LinkWire.replay?

theorem bridge (h : link? o b.ctx b.air b.link = some t) : ∃ a, Bridge b o t a := by
  obtain ⟨t',parse,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,shape,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,checked,h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  have w := LinkWire.replay_receipt parse
  have s := LinkAxis.axes_receipt shape
  have valid : LinkKernel.check t' a o.pcs.value = true := by
    unfold guard at checked
    split at checked
    · assumption
    · contradiction
  have wt := LinkCombined.weight_from_wire w s
  obtain ⟨y,v,replay,read,eq⟩ := (LinkKernel.check_model w a o.pcs.value).mp valid
  rw [wt.mle_eq read] at eq
  exact ⟨a,w,s,valid,⟨y,replay,eq⟩,wt⟩

def ColumnConclusion (o : Obligations) (t : Transcript) (axes : LinkAxis.Axes)
    (h : LinkAxis.Receipt t o.air axes) :=
  ∀ X : Matrix t, ∀ c : Strategy t,
    FractionLE (Fault h.domain X c) LinkCombined.price ∧
    (Matches t axes (c (LinkAxis.mixer t)) → LinkCombined.Outcome h o.pcs.value X c)

theorem Bridge.columns (h : Bridge b o t axes) :
    ColumnConclusion o t axes h.factors := by
  intro X c
  exact ⟨LinkCombined.fault_rate h.factors.domain X c,
    LinkCombined.outcome h.wire h.factors h.endpoint X c⟩

structure Receipt (H : WhirHashOracle) (x : Public) (b : Packet) (o : Obligations)
    (t : Transcript) (c : Book.Checked) : Prop where
  publicAir : Prepared H x b.ctx b.pcs b.air o
  canonical : FrameSpec o.shape b.ctx b.pcs o.pcs
  air : ∃ u, WideBalance.Decoded H x b.bytes o u
  linked : ∃ axes, ∃ h : Bridge b o t axes, ColumnConclusion o t axes h.factors
  opened : Verified o.pcs t c

theorem receipt {H : WhirHashOracle} {x : Public} {c : Book.Checked}
    (ok : b.run H x = some (o,t,c)) : Receipt H x b o t c := by
  obtain ⟨pre,lnk,opened⟩ := (reduce_iff ..).mp ok
  have p := prepared pre
  obtain ⟨a,h⟩ := bridge (b := b) lnk
  exact ⟨p,(frame_iff ..).mp p.frame,decoded p,⟨a,h,h.columns⟩,verified opened⟩

end Cryptix.CertiAkita.LinkCheck
