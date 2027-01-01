import CryptixProofs.CertiAkita.LinkCoinSeparate
import CryptixProofs.CertiAkita.LinkCoinKernel
import CryptixProofs.CertiAkita.LinkCoinSelect
import CryptixProofs.CertiAkita.LinkCoinPostTest

/-!
# Opening verification with one function for all linked queries

The public AIR and PCS checkers retain their own concrete functions.
The linked channel covers the seed, column mixer, sign rows, report
binding, all field draws, the quadratic steps and the opening session.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiWHIR (WhirHashOracle)
open LinkDigest (place blake)
open LinkPath (Hash)
open WideAir (Public Obligations)
open LinkCheck (Packet)
open LinkWire (Transcript)

structure Run (H : Hash) (A : WhirHashOracle) (x : Public) (b : Packet)
    (o : Obligations) (t : Transcript) (c : Book.Checked) (a : LinkAxis.Axes) : Prop where
  first : LinkCheck.prepareWith A x b.ctx b.pcs b.air = some o
  link : LinkGame.replay? (H ∘ place) o.pcs.nv b.ctx o.pcs.root b.air b.link (fields H) = some t
  axes : LinkAxis.axes? t o.air = some a
  endpoint : check (signStream.view H) t a o.pcs.value
  opened : LinkCheck.verifyAt? o.pcs t = some c

def Accept (H : Hash) (A : WhirHashOracle) (x : Public) (b : Packet)
    (o : Obligations) (t : Transcript) (c : Book.Checked) : Prop :=
  ∃ a, Run H A x b o t c a

variable {H : Hash} {A : WhirHashOracle} {x : Public} {b : Packet}
    {o : Obligations} {t : Transcript} {c : Book.Checked} {a : LinkAxis.Axes}

theorem Run.receipt (h : Run H A x b o t c a) :
    LinkGame.Receipt (H ∘ place) o.pcs.nv b.ctx o.pcs.root b.air b.link t (fields H) :=
  LinkGame.replay_receipt h.link

theorem Run.prepared (h : Run H A x b o t c a) :
    LinkCheck.Prepared A x b.ctx b.pcs b.air o :=
  LinkCheck.prepared h.first

theorem Run.pick (h : Run H A x b o t c a) :
    LinkPath.pick A x b = LinkPath.chosen h.receipt := by
  rw [LinkPath.pick,h.first]
  exact LinkPath.select_eq h.receipt

attribute [local irreducible] LinkCheck.prepareWith LinkCheck.verifyAt? LinkAxis.axes?
  LinkKernel.check LinkGame.replay? LinkWire.replay? LinkDigest.fullHash blake fields check

theorem true_link (o : Obligations) (b : Packet) (t : Transcript) :
    LinkCheck.link? o b.ctx b.air b.link = some t ↔
    LinkWire.replay? o.pcs.nv b.ctx o.pcs.root b.air b.link = some t ∧
    ∃ a, LinkAxis.axes? t o.air = some a ∧ LinkKernel.check t a o.pcs.value = true := by
  constructor
  · intro good
    obtain ⟨u,parsed,good⟩ := Option.bind_eq_some_iff.mp good
    obtain ⟨axes,read,good⟩ := Option.bind_eq_some_iff.mp good
    obtain ⟨_,guarded,done⟩ := Option.bind_eq_some_iff.mp good
    obtain rfl := Option.some.inj done
    refine ⟨parsed,axes,read,?_⟩
    unfold guard at guarded
    split at guarded
    · assumption
    · contradiction
  · rintro ⟨parsed,axes,read,ok⟩
    refine Option.bind_eq_some_iff.mpr ⟨_,parsed,Option.bind_eq_some_iff.mpr
      ⟨_,read,Option.bind_eq_some_iff.mpr ⟨(),?_,rfl⟩⟩⟩
    simp [guard,ok]

theorem parser_eq (o : Obligations) (b : Packet) (limit : b.air.size ≤ 2^20) :
    LinkGame.replay? (blake ∘ place) o.pcs.nv b.ctx o.pcs.root b.air b.link (fields blake) =
      LinkWire.replay? o.pcs.nv b.ctx o.pcs.root b.air b.link := by
  rw [LinkDigest.place_hash,fields_blake]
  exact LinkGame.replay_concrete _ _ _ _ _ limit

theorem accept_iff (A : WhirHashOracle) (x : Public) (b : Packet)
    (o : Obligations) (t : Transcript) (c : Book.Checked) :
    Accept blake A x b o t c ↔ b.run A x = some (o,t,c) := by
  rw [LinkCheck.Packet.run,LinkCheck.reduce_iff,true_link]
  constructor
  · rintro ⟨a,h⟩
    have r := h.receipt
    have ok := (check_blake t (LinkShapeCheck.selected r) (LinkShapeCheck.point_size r)
      _ _ h.axes).mp h.endpoint
    exact ⟨h.first,⟨(parser_eq o b h.prepared.limit.2).symm.trans h.link,a,h.axes,ok⟩,h.opened⟩
  · rintro ⟨first,⟨link,a,axes,ok⟩,opened⟩
    have parse := (parser_eq o b (LinkCheck.prepared first).limit.2).trans link
    have r := LinkGame.replay_receipt parse
    exact ⟨a,first,parse,axes,(check_blake t (LinkShapeCheck.selected r)
      (LinkShapeCheck.point_size r) _ _ axes).mpr ok,opened⟩

end Cryptix.CertiAkita.LinkCoin
