import Cryptix.CertiAkita.WideFrame
import Cryptix.CertiAkita.BookSum

/-!
# Canonical linked range packet and transcript

The verifier selects the number of variables and supplies the
context, commitment root and AIR bytes. The packet contains a
nonce, offset sign reports, signed component-major moments and
compressed quadratic bodies. All challenges are reconstructed.
No algebraic claim or PCS opening is accepted by this parser alone.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.LinkWire

open Cryptix.CertiFRI.P3 (Digest64 Goldilocks)
open Fp128 (F le readScalar?)
open WideAir (hashParts)

def reportCount : Nat := 704
def reportBound : Nat := 2^83
def componentCount : Nat := 5
def momentCount : Nat := 127
def momentBound : Nat := 2^85 * 2^32 * 13 * 64
def momentsStart := 4 + reportCount * 11
def roundsStart := momentsStart + componentCount * momentCount * 16
def wireSize (nv : Nat) := roundsStart + nv * 32

def contextTag := "IX.Akita.Link.v1".toUTF8

def validContext (ctx : ByteArray) : Bool :=
  ctx.size == 280 && decide (ctx.extract 0 16 = contextTag)

def unsigned? (bs : ByteArray) (start width : Nat) : Option Nat :=
  (List.range width).foldlM
    (fun n i => (fun b : UInt8 => n + (b.toNat <<< (8*i))) <$> bs[start+i]?) 0

def report? (wire : ByteArray) (i : Nat) : Option Int := do
  let raw ← unsigned? wire (4 + 11*i) 11
  let x := (raw : Int) - (reportBound : Int)
  if x.natAbs ≤ reportBound then some x else none

/-- Interpret the whole word before imposing the signed magnitude cap. -/
def signed128 (raw : Nat) : Int :=
  if raw < 2^127 then (raw : Int) else (raw : Int) - 2^128

def moment? (wire : ByteArray) (i : Nat) : Option Int := do
  let raw ← unsigned? wire (momentsStart + 16*i) 16
  let x := signed128 raw
  if x.natAbs ≤ momentBound then some x else none

def seedHash (ctx : ByteArray) (root : Digest64) (air : ByteArray) (nonce : Nat) :=
  hashParts "IX.Akita.LSeed01" [ctx,root.toBytes,air,le 4 nonce]

def gold? (seed : Digest64) (idx : Nat) : Option Goldilocks :=
  (List.range 16).findSome? fun trial =>
    let d := hashParts "IX.Akita.LGold01" [seed.toBytes,le 4 idx,le 4 trial]
    Goldilocks.ofCanonical? d.w0

def draw? (state : Digest64) (idx : Nat) : Option F :=
  (List.range 16).findSome? fun trial =>
    let d := hashParts "IX.Akita.LDraw01" [state.toBytes,le 4 idx,le 4 trial]
    readScalar? d.toBytes 0

/-- For each row or column cache one 704-bit vector, low bit first.
An invalid side or unencodable coordinate yields an empty vector. -/
def signBytes (seed : Digest64) (side index : Nat) : ByteArray :=
  if side < 2 ∧ index < 2^32 then
    let block := fun j => (hashParts "IX.Akita.LSign01"
      [seed.toBytes,le 1 side,le 4 index,le 4 j]).toBytes
    block 0 ++ (block 1).extract 0 24
  else ByteArray.empty

def sign? (seed : Digest64) (side index probe : Nat) : Option Bool := do
  let b ← (signBytes seed side index)[probe/8]?
  return b.toNat.testBit (probe%8)

def bodyHash (seed : Digest64) (wire : ByteArray) :=
  hashParts "IX.Akita.LBody01" [seed.toBytes,wire.extract 4 roundsStart]

def stepHash (state : Digest64) (i : Nat) (body : ByteArray) :=
  hashParts "IX.Akita.LStep01" [state.toBytes,le 4 i,body]

def sessionHash (root finalState : Digest64) :=
  hashParts "IX.Akita.LOpen01" [root.toBytes,finalState.toBytes]

structure Rounds where
  state : Digest64
  bodies : Array (Array F)
  point : Array F
  deriving DecidableEq

/-- The exact bytes read as c0 and c2 are absorbed before drawing
the challenge for this round. The linear coefficient is omitted. -/
def round? (wire : ByteArray) (t : Rounds) (i : Nat) : Option Rounds := do
  let start := roundsStart + 32*i
  let c0 ← readScalar? wire start
  let c2 ← readScalar? wire (start+16)
  let state := stepHash t.state i (wire.extract start (start+32))
  let x ← draw? state 3
  return ⟨state,t.bodies.push #[c0,c2],t.point.push x⟩

structure Transcript where
  nv : Nat
  nonce : Nat
  reports : Array Int
  moments : Array Int
  seed : Digest64
  gold : Array Goldilocks
  state0 : Digest64
  r : F
  s : F
  w : F
  bodies : Array (Array F)
  point : Array F
  finalState : Digest64
  session : Digest64
  deriving DecidableEq

def Transcript.moment? (t : Transcript) (component power : Nat) : Option Int :=
  if component < componentCount ∧ power < momentCount then
    t.moments[component * momentCount + power]?
  else none

/-- The public size is fixed before reading any packet fields.
The session authenticates the final round state and commitment root. -/
def replay? (nv : Nat) (ctx : ByteArray) (root : Digest64) (air wire : ByteArray) :
    Option Transcript := do
  guard (nv = 30 ∨ nv = 32)
  guard (validContext ctx && air.size != 0 && wire.size == wireSize nv)
  let nonce ← unsigned? wire 0 4
  guard (nonce < 16)
  let seed := seedHash ctx root air nonce
  let gold ← (List.range componentCount).mapM (gold? seed)
  let reports ← (List.range reportCount).mapM (report? wire)
  let moments ← (List.range (componentCount*momentCount)).mapM (moment? wire)
  let state0 := bodyHash seed wire
  let r ← draw? state0 0
  let s ← draw? state0 1
  let w ← draw? state0 2
  let rounds ← (List.range nv).foldlM (round? wire) (Rounds.mk state0 #[] #[])
  return ⟨nv,nonce,reports.toArray,moments.toArray,seed,gold.toArray,state0,r,s,w,
    rounds.bodies,rounds.point,rounds.state,sessionHash root rounds.state⟩

def parse? (nv : Nat) (ctx root air wire : ByteArray) : Option Transcript := do
  let digest ← Digest64.ofBytes? root
  replay? nv ctx digest air wire

end Cryptix.CertiAkita.LinkWire
