import Cryptix.CertiAkita.LinkAxis
import Cryptix.CertiAkita.QuadCodec
import Cryptix.CertiAkita.QuadPost
import Cryptix.CertiBlake2b.P3Bridge

/-!
# Candidate extension opening request over the p275 quadratic field

The signed integer reports keep their previous layout. A four-byte
work nonce now ends the report message and each degree-two message.
Each new challenge uses one digest, with a single trial at index zero.
A failed work check or a noncanonical coordinate rejects that packet.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadWire

open Cryptix.CertiFRI.P3 (Digest64 Goldilocks)
open Cryptix.CertiBlake2b.P3Bridge (ofP3Digest)
open QuadField (F E p embed)
open Fp128 (le)
open WideAir (hashParts)
open LinkWire (componentCount momentCount reportCount)

def first := LinkWire.roundsStart + 4
def roundBytes := 68
def size (nv : Nat) := first + nv*roundBytes

structure Channel where
  seed : ByteArray → Digest64 → ByteArray → Nat → Digest64
  gold : Digest64 → Nat → Option Goldilocks
  signs : Digest64 → Nat → Nat → ByteArray
  bind : Digest64 → ByteArray → Digest64
  step : Digest64 → Nat → ByteArray → Digest64
  draw : Digest64 → Nat → Cryptix.CertiBlake2b.Digest64
  session : Digest64 → Digest64 → Digest64

def concrete : Channel where
  seed := LinkWire.seedHash
  gold := LinkWire.gold?
  signs := LinkWire.signBytes
  bind seed bytes := hashParts "IX.Akita.QBody01" [seed.toBytes,bytes]
  step d i bytes := hashParts "IX.Akita.QStep01" [d.toBytes,le 4 i,bytes]
  draw d i := ofP3Digest (hashParts "IX.Akita.QDraw01" [d.toBytes,le 4 i,le 4 0])
  session root state := hashParts "IX.Akita.QOpen01" [root.toBytes,state.toBytes]

structure Header where
  nv : Nat
  nonce : Nat
  seed : Digest64
  gold : Array Goldilocks
  reports : Array Int
  moments : Array Int
  state : Digest64
  r : E
  s : E
  w : E
  deriving DecidableEq

def header? (H : Channel) (nv : Nat) (ctx : ByteArray) (root : Digest64)
    (air wire : ByteArray) : Option Header := do
  guard (nv = 30 ∨ nv = 32)
  guard (LinkWire.validContext ctx && air.size != 0 && air.size ≤ 2^20 && wire.size == size nv)
  let nonce ← LinkWire.unsigned? wire 0 4
  guard (nonce < 16)
  let seed := H.seed ctx root air nonce
  let gold ← (List.range componentCount).mapM (H.gold seed)
  let reports ← (List.range reportCount).mapM (LinkWire.report? wire)
  let moments ← (List.range (componentCount*momentCount)).mapM (LinkWire.moment? wire)
  let state := H.bind seed (wire.extract 4 first)
  let (r,s,w) ← QuadDraw.post? (fun i => H.draw state i.val)
  return ⟨nv,nonce,seed,gold.toArray,reports.toArray,moments.toArray,state,r,s,w⟩

def signed : Int → E
  | .ofNat x => embed (Fin.ofNat p x)
  | .negSucc x => -(embed (Fin.ofNat p (x+1)))

def horner (r : E) (values : Array Int) : E :=
  values.foldr (fun v acc => signed v + r * acc) 0

def initial (h : Header) : E :=
  let rows := Array.ofFn (n := 5) fun k =>
    horner h.r (h.moments.extract (k.val * momentCount) ((k.val+1) * momentCount))
  rows.foldr (fun v acc => v + h.s * acc) 0 + h.w * horner h.w h.reports

structure Progress where
  state : Digest64
  point : Array E
  claim : E
  deriving DecidableEq

def update (claim c0 c2 r : E) :=
  c0 + r * ((claim - c0 - c0 - c2) + r*c2)

def offset (i : Nat) := first + i*roundBytes

def round? (H : Channel) (wire : ByteArray) (a : Progress) (i : Nat) :
    Option Progress := do
  let c0 ← QuadField.read? wire (offset i)
  let c2 ← QuadField.read? wire (offset i+32)
  let state := H.step a.state i (wire.extract (offset i) (offset (i+1)))
  let x ← QuadDraw.draw? (H.draw state 3)
  return ⟨state,a.point.push x,update a.claim c0 c2 x⟩

def start (h : Header) : Progress := ⟨h.state,#[],initial h⟩

def rounds? (H : Channel) (h : Header) (wire : ByteArray) :=
  (List.range h.nv).foldlM (round? H wire) (start h)

structure Request where
  point : Array E
  session : Digest64
  value : E
  deriving DecidableEq

def Request.bytes (q : Request) :=
  q.point.foldl (fun acc x => acc ++ QuadField.encode x) ByteArray.empty ++
    q.session.toBytes ++ QuadField.encode q.value

end Cryptix.CertiAkita.QuadWire
