import Cryptix.CertiAkita.FirstFold
import Cryptix.CertiAkita.AirExample

/-!
# Direct first-fold packet

After the four-byte experiment identifier and the AIR prefix come
the 512-byte D message, all B inputs, the D encoding tag and partials,
then the sparse response. The packet is length-delimited by the caller
and capped independently of the choice of encodings. This format is
separate from Rust v8 and the Ix envelope.
-/

namespace Cryptix.CertiAkita.OuterAir.FirstFold

open Fp128 OuterGkr

def header := "AFQ1".toUTF8
def tag (short : Bool) := V2.octet (if short then 1 else 0)
def short? (b : ByteArray) := b[0]? == some 1

def coefficients (o : Opening) :=
  tag (compact o.partials) ++ (partialBytes o.partials ++ QuadraticResponse.sparseEncode o.z)

def encode (o : Opening) := QuadraticRoot.encode o.msg ++
  (images o.inputs ++ coefficients o)

def frame (pre : ByteArray) (o : Opening) := header ++ (pre ++ encode o)

def body (b : ByteArray) := b.extract 4 b.size
def air (b : ByteArray) := (body b).extract 0 (byteSize 9)
def opening (b : ByteArray) := (body b).extract (byteSize 9) (body b).size

def decode? (b : ByteArray) : Option Opening := do
  let d ← QuadraticRoot.decode? (b.extract 0 512)
  let rest := b.extract 512 b.size
  let xs ← readImages? (rest.extract 0 65536)
  let coeffs := rest.extract 65536 rest.size
  let short := short? coeffs
  if coeffs.extract 0 1 != tag short then return ← none
  let tail := coeffs.extract 1 coeffs.size
  let n := partialSize short
  let es ← readPartials? short (tail.extract 0 n)
  let z ← QuadraticResponse.sparseDecode? (tail.extract n tail.size)
  return ⟨d,xs,es,z⟩

def check (G : Coins) (s : Setup) : Check := fun cm req bs =>
  (decode? bs).any (checkWith G s cm req)

def admitted (b : ByteArray) := decide (b.size < 100000) &&
  (b.extract 0 4 == header)

def verifyWith (H : Oracle 9) (G : Coins) (s : Setup) (ctx : Context) (cm : Commitment)
    (b : ByteArray) : Bool :=
  admitted b && OuterAir.verifyWith H ctx cm (air b) (opening b) (check G s)

def verify (b : ByteArray) : Bool :=
  if !admitted b then false else
    (setup? seed).any fun s => verifyWith Work.challenge blake s Example.context Example.commitment b

theorem tag_size (short : Bool) : (tag short).size = 1 := rfl

theorem size (pre : ByteArray) (len : pre.size = byteSize 9) (o : Opening) :
    (frame pre o).size = 77393 + partialSize (compact o.partials) +
      (QuadraticResponse.sparseEncode o.z).size := by
  simp only [frame,encode,coefficients,ByteArray.size_append,tag_size,images,
    words_size,QuadraticRoot.encode_size,partial_size,len,
    show header.size = 4 by decide +kernel, show byteSize 9 = 11340 by decide +kernel]
  omega

/-- The input table is only needed to produce a packet. The caller
separately pins the setup, context and public commitment for verification. -/
def finish? (s : Setup) (cm : Commitment) (g : Grid) (pre : ByteArray)
    (r : Request) : Option ByteArray := do
  let p ← QuadraticRoot.Point.ofCoords? r.point
  let o := openAt blake s g cm r p
  let bs := frame pre o
  if bs.size < 100000 then some bs else none

end Cryptix.CertiAkita.OuterAir.FirstFold
