import Cryptix.CertiAkita.QuadSuccessorSum

/-!
# Degree-two product proof reader and physical challenge replay

The prior packet is length framed before hashing. Each proof contains
the batching nonce, one constant and one quadratic coefficient per
round with a nonce, and one terminal scalar. Replay takes the public
initial target and returns the endpoint that needs a public weight
check and an authenticated opening.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.ProductWire

open QuadField (E)
open QuadRoot (Profile Packet)
open Fp128 (le)
open Cryptix.CertiFRI.P3.V7 (pushU64LE)
open Cryptix.CertiBlake2b.P3Bridge (ofP3Digest)

abbrev Nonce := Fin (2^32)

structure Pair where
  low : E
  high : E
  nonce : Nonce

def Pair.bytes (m : Pair) :=
  QuadField.encode m.low ++ QuadField.encode m.high ++ le 4 m.nonce.val

structure Data where
  nonce : Nonce
  steps : List Pair
  value : E

def Data.bytes (d : Data) :=
  d.steps.foldl (fun acc m => acc ++ m.bytes) (le 4 d.nonce.val) ++ QuadField.encode d.value

def size (a : Profile) := 4 + 68*Radix16.variables a + 32

def nonce? (bs : ByteArray) (off : Nat) : Option Nonce := do
  let n ← LinkWire.unsigned? bs off 4
  if h : n < 2^32 then some ⟨n,h⟩ else none

def pair? (bs : ByteArray) (off : Nat) : Option Pair := do
  let a ← QuadField.read? bs off
  let b ← QuadField.read? bs (off+32)
  return ⟨a,b,← nonce? bs (off+64)⟩

def parse? (a : Profile) (bs : ByteArray) : Option Data := do
  guard (bs.size = size a)
  let n ← nonce? bs 0
  let steps ← (List.range (Radix16.variables a)).mapM (fun i => pair? bs (4+68*i))
  let y ← QuadField.read? bs (4+68*Radix16.variables a)
  let d : Data := ⟨n,steps,y⟩
  guard (d.bytes = bs)
  return d

def context (b : Packet) (extra sc : ByteArray) (a : Profile) :=
  [b.ctx,b.cm,b.air,b.tail,extra,sc,le 8 a.nv].foldl
    (fun acc part => pushU64LE acc part.size.toUInt64 ++ part) ByteArray.empty

def draw? (pre : ByteArray) (first : Bool) (alpha claim : E) (point : List E)
    (m : Pair) : Option E :=
  QuadDraw.draw? (ofP3Digest (WideAir.hashParts "IX.Akita.QFus016"
    [pre,QuadField.encode alpha,QuadField.encode claim,coordinates point,
     QuadField.encode m.low,QuadField.encode m.high,le 8 point.length,
     le 1 (if first then 1 else 0),le 4 m.nonce.val]))

structure Cursor where
  point : List E
  value : E

def rounds (pre : ByteArray) (alpha : E) : List Pair → Cursor → Option Cursor
  | [],c => some c
  | m::ms,c => do
    let r ← draw? pre false alpha c.value c.point m
    rounds pre alpha ms ⟨c.point ++ [r],QuadWire.update c.value m.low m.high r⟩

def replay (pre : ByteArray) (initial : E → E) (d : Data) : Option (E × Cursor) := do
  let alpha ← draw? pre true 0 0 [] ⟨0,0,d.nonce⟩
  let last ← rounds pre alpha d.steps ⟨[],initial alpha⟩
  return (alpha,last)

def endpoint? (pre : ByteArray) (initial : E → E) (weight : E → List E → E) (d : Data) :
    Option (List E × E) := do
  let (alpha,last) ← replay pre initial d
  guard (last.value = weight alpha last.point * d.value)
  return (last.point,d.value)

end Cryptix.CertiAkita.QuadSuccessor.Radix16.ProductWire
