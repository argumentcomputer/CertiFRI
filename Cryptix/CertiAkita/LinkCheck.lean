import Cryptix.CertiAkita.LinkKernel
import Cryptix.CertiAkita.BookVerify

/-!
# Public linked opening for the wide AIR experiment

The context and commitment have a distinct domain and exactly one
fp128 word per row and column. Both the PCS point and Akita session
are derived after replaying the AIR, range reports and sumcheck.
No caller supplies challenges or a setup. This is a functional
checker for a public, single-field benchmark.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.LinkCheck

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR (WhirHashOracle blake2bWhirOracle)
open WideAir (Frame Shape Public Obligations)
open Fp128 (F le readScalar?)
open LinkWire (Transcript)

def header (m n : Nat) (profile : ByteArray) :=
  ("IxAkPCS1".toUTF8.push n.toUInt8 ++ le 8 (20 * 2^m)) ++ profile

def frame? (s : Shape) (ctx pcs : ByteArray) : Option Frame := do
  let n ← LinkAxis.nv? s.logN
  let profile ← WideAir.profile? n
  guard (pcs.size > 576 && pcs.size ≤ 2^20)
  guard (decide (pcs.extract 0 300 = header s.logN n profile))
  guard (decide (pcs.extract 572 576 = le 4 (pcs.size-576)))
  let mut group := #[]
  for i in [:16] do
    let x ← readScalar? pcs (300+16*i)
    group := group.push x
  let value ← readScalar? pcs 556
  return ⟨n,WideAir.groupRoot ctx (pcs.extract 0 556),group,value,pcs.extract 576 pcs.size⟩

def prepareWith (H : WhirHashOracle) (x : Public) (ctx pcs air : ByteArray) :
    Option Obligations := do
  guard (LinkWire.validContext ctx && air.size > 0 && air.size ≤ 2^20)
  let s ← WideAir.shape? x (ctx.extract 16 280)
  let p ← frame? s ctx pcs
  let a ← (WideAir.replay H x s air).filter (WideAir.bound s p.root)
  return ⟨s,p,a⟩

def replayAt? (f : Frame) (point : Array F) (session : Digest64) :
    Option Book.Obligations := do
  let p ← BookWire.Profile.ofNv? f.nv
  let state ← Book.startAt? p f point session
  let frame ← BookWire.parse p f.proof
  let start : Book.Carry := ⟨⟨f.group,point,f.value⟩,⟨state,frame.messages.toList⟩⟩
  let (eqs,last) ← Book.loop? p (List.range (Book.formats p).size) start
  let top ← eqs.getLast?
  let terminal ← Book.terminal? frame top last
  return ⟨p,frame,eqs,terminal⟩

def checkpoint? (f : Frame) (t : Transcript) : Option Book.Checked := do
  let o ← replayAt? f t.point t.session
  let pending ← Book.resolveAll? o.profile o.equations
  let cs ← BookTerminal.challenges? o.profile o.terminal
  let last ← BookTerminal.checked? o.terminal cs
  return ⟨o,pending,cs,last⟩

def verifyAt? (f : Frame) (t : Transcript) :=
  (checkpoint? f t).filter Book.close

def link? (o : Obligations) (ctx air link : ByteArray) : Option Transcript := do
  let t ← LinkWire.replay? o.pcs.nv ctx o.pcs.root air link
  let axes ← LinkAxis.axes? t o.air
  guard (LinkKernel.check t axes o.pcs.value)
  return t

def reduceWith (H : WhirHashOracle) (x : Public) (ctx pcs air link : ByteArray) :
    Option (Obligations × Transcript × Book.Checked) := do
  let o ← prepareWith H x ctx pcs air
  let t ← link? o ctx air link
  let c ← verifyAt? o.pcs t
  return (o,t,c)

def check (x : Public) (ctx pcs air link : ByteArray) : Bool :=
  (reduceWith blake2bWhirOracle x ctx pcs air link).isSome

theorem reduce_iff (H : WhirHashOracle) (x : Public) (ctx pcs air link : ByteArray)
    (o : Obligations) (t : Transcript) (c : Book.Checked) :
    reduceWith H x ctx pcs air link = some (o,t,c) ↔
      prepareWith H x ctx pcs air = some o ∧ link? o ctx air link = some t ∧
      verifyAt? o.pcs t = some c := by
  simp only [reduceWith,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,a,_,b,_,d,rfl,rfl,rfl⟩
    exact ⟨a,b,d⟩
  · rintro ⟨a,b,d⟩
    exact ⟨_,a,_,b,_,d,rfl,rfl,rfl⟩

end Cryptix.CertiAkita.LinkCheck
