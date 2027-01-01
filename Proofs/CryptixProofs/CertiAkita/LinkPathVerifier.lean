import CryptixProofs.CertiAkita.LinkPathPolicy
import CryptixProofs.CertiAkita.LinkBook

/-!
# The linked opening verifier with an ideal sumcheck channel

This uses the same statement preparation, link equations, PCS
verification and four input sections. Only the four framed input
families of LinkDigest.Full are routed to the variable oracle.
Specializing it to fullHash preserves every result including rejection.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkPath

open Cryptix.CertiWHIR (WhirHashOracle)
open LinkDigest (Full fullHash)
open LinkWire (Transcript)
open LinkCheck (Packet)
open WideAir (Public Obligations)

def replay (H : Full) (o : Obligations) (b : Packet) : Option Transcript := do
  let t ← LinkGame.replay? H o.pcs.nv b.ctx o.pcs.root b.air b.link
  let a ← LinkAxis.axes? t o.air
  guard (LinkKernel.check t a o.pcs.value)
  return t

def verify (H : Full) (A : WhirHashOracle) (x : Public) (b : Packet) :
    Option (Obligations × Transcript × Book.Checked) := do
  let o ← LinkCheck.prepareWith A x b.ctx b.pcs b.air
  let t ← replay H o b
  let c ← LinkCheck.verifyAt? o.pcs t
  return (o,t,c)

def pick (A : WhirHashOracle) (x : Public) (b : Packet) : Input :=
  match LinkCheck.prepareWith A x b.ctx b.pcs b.air with
  | none => fallback
  | some o => select b.ctx o.pcs.root b.air b.link

variable {H : Full} {A : WhirHashOracle} {x : Public} {b : Packet}
    {o : Obligations} {t : Transcript} {c : Book.Checked}

attribute [local irreducible] LinkCheck.prepareWith LinkCheck.verifyAt?
  LinkAxis.axes? LinkKernel.check LinkWire.replay? LinkGame.replay? fullHash

private theorem equal_bind {α β : Type} {p : Option α} {f g : α → Option β}
    (ok : ∀ a, p = some a → f a = g a) : (p >>= f) = (p >>= g) := by
  cases p with
  | none => rfl
  | some v => exact ok v rfl

private theorem equal_input {α β : Type} {p q : Option α} {f : α → Option β}
    (same : p = q) : (p >>= f) = (q >>= f) := by rw [same]

theorem replay_eq (o : Obligations) (b : Packet) (size : b.air.size ≤ 2^20) :
    replay fullHash o b = LinkCheck.link? o b.ctx b.air b.link := by
  unfold replay LinkCheck.link?
  exact equal_input (LinkGame.replay_concrete _ _ _ _ _ size)

theorem concrete (A : WhirHashOracle) (x : Public) (b : Packet) :
    verify fullHash A x b = b.run A x := by
  unfold verify LinkCheck.Packet.run LinkCheck.reduceWith
  apply equal_bind
  intro o first
  exact equal_input (replay_eq o b (LinkCheck.prepared first).limit.2)

structure Accepted (H : Full) (A : WhirHashOracle) (x : Public) (b : Packet)
    (o : Obligations) (t : Transcript) (c : Book.Checked) (a : LinkAxis.Axes) : Prop where
  prepared : LinkCheck.Prepared A x b.ctx b.pcs b.air o
  chosen : pick A x b = select b.ctx o.pcs.root b.air b.link
  parsed : LinkGame.Receipt H o.pcs.nv b.ctx o.pcs.root b.air b.link t
  axes : LinkAxis.axes? t o.air = some a
  checked : LinkKernel.check t a o.pcs.value = true
  opening : LinkCheck.verifyAt? o.pcs t = some c

theorem accepted (ok : verify H A x b = some (o,t,c)) : ∃ a, Accepted H A x b o t c a := by
  obtain ⟨o',first,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t',linked,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c',opened,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rfl,pair⟩ := Prod.mk.inj (Option.some.inj ok)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  obtain ⟨t₀,parse,linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨a,shape,linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨_,checked,linked⟩ := Option.bind_eq_some_iff.mp linked
  obtain rfl := Option.some.inj linked
  refine ⟨a,LinkCheck.prepared first,?_,LinkGame.replay_receipt parse,shape,?_,opened⟩
  · rw [pick,first]
  · unfold guard at checked
    split at checked
    · assumption
    · contradiction

end Cryptix.CertiAkita.LinkPath
