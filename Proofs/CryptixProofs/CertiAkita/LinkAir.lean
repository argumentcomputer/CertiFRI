import Cryptix.CertiAkita.LinkCheck
import CryptixProofs.CertiAkita.WideResult

/-!
# Public AIR receipt and prefix query cost for the linked packet

The commitment uses the new 280-byte context. The AIR uses the exact
264-byte suffix. This distinction also applies to the recording game.
Its three queries cover the signed bus draws only.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCheck

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom
open BlindedHop.Weighted
open WideAir (Public Obligations)
open WideBalance
open scoped Classical

structure Packet where
  ctx : ByteArray
  pcs : ByteArray
  air : ByteArray
  link : ByteArray

def Packet.inner (b : Packet) := b.ctx.extract 16 280
def Packet.bytes (b : Packet) : WideBalance.Packet := ⟨b.inner,b.pcs,b.air⟩

def Packet.run (b : Packet) (H : WhirHashOracle) (x : Public) :=
  reduceWith H x b.ctx b.pcs b.air b.link

variable {H : WhirHashOracle} {x : Public} {o : Obligations} {b : Packet}
  {ctx pcs air : ByteArray}

structure Prepared (H : WhirHashOracle) (x : Public) (ctx pcs air : ByteArray)
    (o : Obligations) : Prop where
  header : LinkWire.validContext ctx = true
  limit : 0 < air.size ∧ air.size ≤ 2^20
  shape : WideAir.shape? x (ctx.extract 16 280) = some o.shape
  frame : frame? o.shape ctx pcs = some o.pcs
  replay : WideAir.replay H x o.shape air = some o.air
  root : o.air.root0 = o.pcs.root
  dimension : o.air.zWhir.size = o.shape.logN
  targets : o.air.targets.size = 20

attribute [local irreducible] WideAir.shape? frame? LinkWire.validContext

theorem prepared (h : prepareWith H x ctx pcs air = some o) : Prepared H x ctx pcs air o := by
  obtain ⟨_,header,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,shape,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f,frame,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,checked,h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  obtain ⟨run,guarded⟩ := Option.filter_eq_some_iff.mp checked
  obtain ⟨root,dim,count⟩ := of_decide_eq_true guarded
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at header
  split at header
  · next yes =>
      exact ⟨yes.1.1,⟨yes.1.2,yes.2⟩,shape,frame,run,root,dim,count⟩
  · contradiction

theorem decoded (h : Prepared H x b.ctx b.pcs b.air o) :
    ∃ u, Decoded H x b.bytes o u := by
  have eq : WideAir.context x o.shape = b.inner := (WideAir.shape_valid h.shape).2
  have accepted : Hop4Air.verifyAirSectionTransparentWithSpec H WideAir.evalAir WideAir.evalLeaves
      o.shape.params b.inner (WideAir.entries x) b.air = some o.air := by
    rw [←eq]
    exact h.replay
  obtain ⟨u,checks⟩ := WideAirPrefix.linked accepted
  exact ⟨u,checks,by rw [← h.root]; exact checks.receipt,
    WideSlotsMle.arrays checks.airChecks.leaves,checks.public_rat⟩

def Packet.recorder (b : Packet) (x : Public) : WhirComp Unit :=
  match WideAir.shape? x b.inner with
  | none => .pure ()
  | some s =>
    match frame? s b.ctx b.pcs with
    | none => .pure ()
    | some f => record s b.inner f.root

theorem Packet.bound (b : Packet) (x : Public) : (b.recorder x).QueryBound 3 := by
  unfold recorder
  split
  · exact queryBound_pure_whir _ _
  split
  · exact queryBound_pure_whir _ _
  exact calls _ _ _

theorem addresses (h : Prepared H x b.ctx b.pcs b.air o) :
    b.recorder x = record o.shape b.inner o.pcs.root := by
  simp only [Packet.recorder,Packet.inner,h.shape,h.frame]

variable {W : Type*} (p : Policy) (x : Public) (input : Adv W → Packet)

def comp (a : Adv W) := (input a).recorder x

def Failure (st : Outcome W 3) :=
  let bytes := input (verSavedAdv st.1)
  ∃ o t c, bytes.run (db st.2) x = some (o,t,c) ∧
    ¬ ∃ u, Decoded (db st.2) x bytes.bytes o u ∧ Memory p x o u

theorem failure_cases (st : Outcome W 3) (h : Failure p x input st) :
    Trouble (mark p) st.2 ∨ Missing (comp x input) 3 st := by
  obtain ⟨o,t,c,ok,bad⟩ := h
  let b := input (verSavedAdv st.1)
  have fixed := prepared ((reduce_iff ..).mp ok).1
  obtain ⟨u,d⟩ := decoded (b := b) fixed
  by_cases hit : Trouble (mark p) st.2
  · exact .inl hit
  right
  rintro ⟨H,all⟩
  change AllQueriesInDb H st.2 (b.recorder x) at all
  rw [addresses (b := b) fixed] at all
  have good := good_draws d.receipt all hit
  exact bad ⟨u,d,consequence ⟨_,_,d.receipt,good⟩ d⟩

theorem memory_bound [Fintype W] {advU : ℕ → QState (Adv W) → QState (Adv W)}
    (unitary : ∀ k, IsUnitary (advU k)) {ψ : QState (Adv W)}
    (init : IsUnitState ψ) (q : ℕ) (small : q+3 ≤ 2^64) :
    measProb (Failure p x input) (experiment (comp x input) unitary init q 3) ≤ budget (q+3) := by
  have bound := outcome_le p (comp x input) unitary init q 3 (Failure p x input)
    (fun a => (input a).bound x) (failure_cases p x input)
  exact bound.trans (by simpa only [Nat.cast_ofNat] using fits q small)

end Cryptix.CertiAkita.LinkCheck
