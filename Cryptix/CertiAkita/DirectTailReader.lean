import Cryptix.CertiAkita.DirectTailWeights
import Cryptix.CertiAkita.DirectNative

/-!
# Packed tail byte reader

The previous packet determines the trace claim and its session.
The receiver derives both challenge families and the public
projection, and returns one smaller pending evaluation. The norm
claim is in the same degree-two sum-check. No extra opening is
accepted on the strength of this reduction.
-/

namespace Cryptix.CertiAkita.Direct.Tail

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (E F)
open QuadProduct (encodeRow)
open Fp128 (le le_size)

open Reduction (Cursor Pending)
open Reduction.Projection (powers)

def Valid (a : Profile) (prev : TraceLine.Claim) : Prop :=
  prev.point.length = pointSize a ∧ (prev.sel.low ≠ 0 ∨ prev.sel.high ≠ 0)

instance (a : Profile) (p : TraceLine.Claim) : Decidable (Valid a p) := by
  unfold Valid
  infer_instance

def header? (a : Profile) (prev : TraceLine.Claim) (raw : ByteArray) : Option Header := do
  guard (Valid a prev ∧ raw.size = headerBytes)
  let op ← readImage? (raw.extract 8 264)
  let next ← readImage? (raw.extract 264 520)
  let energy ← Fp128.readBounded? (2^64) (raw ++ le 8 0) 520
  let h : Header := ⟨a,prev,op,next,energy.val⟩
  guard (h.energy ≤ maxEnergy a ∧ h.bytes = raw)
  return h

def parts (prior : ByteArray) (alpha : E) (c : Cursor) (lo hi : E) (initial : Bool) :=
  [prior,QuadField.encode alpha,QuadField.encode c.claim,points c.point,QuadField.encode lo,
    QuadField.encode hi,le 8 c.point.length,le 1 (if initial then 1 else 0)]

def advance (c : Cursor) (lo hi r : E) : Cursor :=
  ⟨c.point ++ [r],lo+r*(c.claim-lo-lo-hi+r*hi)⟩

def rounds (prior raw : ByteArray) (alpha : E) : Nat → Nat → Cursor → Option Cursor
  | 0,_,c => some c
  | n+1,off,c => do
    let lo ← QuadField.read? raw off
    let hi ← QuadField.read? raw (off+32)
    let r ← Reduction.draw? productTag (parts prior alpha c lo hi false)
      (raw.extract (off+64) (off+68))
    rounds prior raw alpha n (off+68) (advance c lo hi r)

def beta (alpha : E) : E := (powers alpha 1890)[1889]!

def finalCheck (w b y claim : E) : Bool := decide ((w + b*y)*y = claim)

def nextSession (prev : TraceLine.Claim) (proof : ByteArray) (xs : List E) (y : E) :=
  hashWithPersonal "IX.Akita.PNext03".toUTF8
    (framed [prev.bytes,proof,points xs ++ QuadField.encode y])

def run? (h : Header) (setup : Array F) (proof : ByteArray) : Option Pending := do
  guard (setup.size = h.a.capacity ∧ proof.size = proofBytes h.a)
  let alpha ← Reduction.draw? productTag (parts h.prior 0 ⟨[],0⟩ 0 0 true)
    (proof.extract headerBytes (headerBytes+4))
  let n := variables h.a
  let last ← rounds h.prior proof alpha n (headerBytes+4) ⟨[],target h alpha⟩
  let y ← QuadField.read? proof (headerBytes+4+68*n)
  guard (last.point.length = n)
  guard (finalCheck (evaluate h setup alpha last.point) (beta alpha) y last.claim)
  return ⟨h.next,last.point,y,nextSession h.prev proof last.point y⟩

def replay? (a : Profile) (prev : TraceLine.Claim) (proof : ByteArray) : Option Pending := do
  guard (proof.size = proofBytes a)
  let h ← header? a prev (proof.extract 0 headerBytes)
  let setup ← QuadSetup.derive? a.capacity
  run? h setup proof

def wholeSize (x : Input) (first second line proof : ByteArray) :=
  256+x.profile.heights+x.arithmeticSize+first.size+second.size+line.size+proof.size

def derive? (front : Front) (x : Input)
    (cm ar first second line proof : ByteArray) : Option Pending := do
  guard (wholeSize x first second line proof < 100000 ∧ proof.size = proofBytes x.profile)
  let prev ← TraceLine.derive? front x cm ar first second line
  replay? x.profile prev proof

def native? (front : Front) (pins : Native.Pins) (layout : Native.Layout)
    (heights expected stmt wire cm ar first second line proof : ByteArray) : Option Pending := do
  let x ← Native.input? pins layout heights expected stmt wire
  derive? front x cm ar first second line proof

end Cryptix.CertiAkita.Direct.Tail
