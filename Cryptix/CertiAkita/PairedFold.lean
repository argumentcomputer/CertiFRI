import Cryptix.CertiAkita.PairedKey
import Cryptix.CertiAkita.HashPrefix
import Cryptix.CertiAkita.AirExample

/-!
# Direct paired-response packet

Both responses use the same eight B inputs, D message and exact partials.
All 17 oracle lanes share a nonce. The work lane is independent of the
16 challenge lanes. Each response needs its own coefficient checks, A
equation and both carrier equations. Only the B and D payload computations
and evaluation are shared.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired

open Fp128 OuterGkr FirstFold
open Fp128.QuadraticRoot (Point)
open Fp128.QuadraticResponse (Response Challenges sparseEncode sparseDecode?)

structure Proof where
  nonce : V2.Nonce
  pre : ByteArray
  first : Opening
  second : Response

def header := "AFQ2".toUTF8

def lengthCode (n : Nat) : ByteArray := ⟨#[n.toUInt8,(n/256).toUInt8]⟩

def lengthOf (b : ByteArray) :=
  (b[0]?.getD 0).toNat + 256 * (b[1]?.getD 0).toNat

def tail (o : Opening) (z : Response) :=
  let b := sparseEncode z
  lengthCode b.size ++ (b ++ FirstFold.encode o)

def encode (p : Proof) : ByteArray :=
  header ++ (p.nonce.val ++ (p.pre ++ tail p.first p.second))

def decodeTail? (b : ByteArray) : Option (Opening × Response) := do
  let n := lengthOf b
  let rest := b.extract 2 b.size
  let z ← sparseDecode? (rest.extract 0 n)
  let o ← FirstFold.decode? (rest.extract n rest.size)
  return (o,z)

def decode? (b : ByteArray) : Option Proof := do
  if b.size ≥ 100000 || b.extract 0 4 != header then return ← none
  let body := b.extract 4 b.size
  let nonce ← V2.nonce? body 0
  let rest := body.extract 4 body.size
  let (o,z) ← decodeTail? (rest.extract (byteSize 9) rest.size)
  return ⟨nonce,rest.extract 0 (byteSize 9),o,z⟩

def again (o : Opening) (z : Response) := {o with z := z}

def secondRows (s : Setup) (p : Point) (o : Opening) (z : Response)
    (c : Challenges) : Bool :=
  QuadraticResponse.check z &&
  same (project z p .real) (foldPartials o.partials c .real) &&
  same (project z p .imag) (foldPartials o.partials c .imag) &&
  same (image s (zCols z) (by decide)) (foldImages o.inputs c)

def ticket (cm : Commitment) (r : Request) (p : Point) (b : Proof) : Ticket :=
  (statement cm r p b.first,b.nonce)

def checkAt (G : Coins) (s : Setup) (cm : Commitment) (r : Request) (p : Point)
    (b : Proof) : Bool :=
  let h := answers G (ticket cm r p b)
  work (h 16) && checkRows s cm r p b.first (left h) &&
    secondRows s p b.first b.second (right h)

def verifyWith (H : Oracle 9) (G : Coins) (s : Setup) (ctx : Context)
    (cm : Commitment) (b : ByteArray) : Bool :=
  (decode? b).any fun o =>
    (requestWith H ctx cm o.pre).any fun r =>
      (Point.ofCoords? r.point).any fun p => checkAt G s cm r p o

def verify (b : ByteArray) : Bool :=
  if b.size ≥ 100000 then false
  else (setup? seed).any fun s => verifyWith Work.challenge blake s Example.context Example.commitment b

/-- Cache complete BLAKE2b blocks once per work search. Only the four
nonce bytes change between attempts. -/
def find? (x : Statement) (limit : Nat) : Option V2.Nonce := Id.run do
  if limit > 2^32 then return none
  let state := HashPrefix.prepare Paired.personal (lane x 16)
  for j in [0:limit] do
    let n : V2.Nonce := ⟨le 4 j,le_size 4 j⟩
    if work (HashPrefix.resume state n.val) then return some n
  return none

def matching (x : Statement) (h : Answers) (s : Setup) (g : Grid) : Opening :=
  ⟨x.msg,CommitBinding.blocks s g,x.es,QuadraticResponse.response g (left h)⟩

def finish? (s : Setup) (cm : Commitment) (g : Grid) (pre : ByteArray)
    (r : Request) (limit : Nat) : Option ByteArray := do
  let p ← Point.ofCoords? r.point
  let es := QuadraticRoot.partials g p
  let m := QuadraticRoot.message s (QuadraticRoot.digits es)
  let x : Statement := ⟨cm,r.link,p,r.value,m,es⟩
  let nonce ← find? x limit
  let h := answers Paired.blake (x,nonce)
  let b := encode ⟨nonce,pre,matching x h s g,QuadraticResponse.response g (right h)⟩
  if b.size < 100000 then some b else none

end Cryptix.CertiAkita.OuterAir.Paired
