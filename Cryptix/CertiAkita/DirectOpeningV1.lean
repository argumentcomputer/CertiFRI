import Cryptix.CertiAkita.DirectClaims
import Cryptix.CertiAkita.QuadProduct
import Cryptix.CertiAkita.QuadMatrixCommit
import Cryptix.CertiAkita.QuadCompress
import Cryptix.CertiAkita.QuadSetup
import Cryptix.CertiAkita.QuadShell

/-!
# Direct Aiur to p275²

The 232-byte prefix is fixed from trusted data and the reconstructed
layout before committing. The front end uses the resulting root in
arithmetic. Serialized requests are for conformance tests only.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Direct

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open Fp128 (le le_size)

open QuadField (F E p)
open QuadProduct (encodeRow)
abbrev Image := Vector F 16

inductive Profile where
  | a26 | a27 | c30
  deriving DecidableEq, Repr

def Profile.tag : Profile → String
  | .a26 => "IXP2LA01"
  | .a27 => "IXP2LA02"
  | .c30 => "IXP2LC01"

def Profile.nv : Profile → Nat
  | .c30 => 30
  | _ => 28

def Profile.width : Profile → Nat
  | .c30 => 1024
  | _ => 512

def Profile.rank : Profile → Nat
  | .a26 => 26
  | .a27 => 27
  | .c30 => 30

def Profile.lookup : Profile → Nat
  | .c30 => 30
  | _ => 27

def Profile.heights : Profile → Nat
  | .c30 => 232
  | _ => 277

def Profile.capacity (a : Profile) := a.width*8*1024

def Profile.descriptor (a : Profile) :=
  [a.nv,a.width,1024,256,65536,8,32,16,128,64,267].foldl
    (fun b x => b ++ le 8 x) ("IxP275m1".toUTF8 ++ le 16 p ++ Fp128.seed)

def framed (pieces : List ByteArray) :=
  pieces.foldl (fun b x => b ++ le 8 x.size ++ x) ByteArray.empty

def rootTag := "IX.Akita.PRoot01".toUTF8
def foldTag := "IX.Akita.PFold01".toUTF8
def laneTag := "IX.Akita.PLane01".toUTF8

structure Input where
  profile : Profile
  binding : Binding
  live : Nat
  arithmeticSize : Nat
  context : ByteArray
  deriving DecidableEq

def Input.allowed (x : Input) :=
  0 < x.live ∧ x.live ≤ 2^x.profile.nv ∧
    0 < x.arithmeticSize ∧ x.profile.heights+x.arithmeticSize+256 < 100000 ∧
    0 < x.context.size ∧ x.context.size ≤ 2^20

instance (x : Input) : Decidable x.allowed := by unfold Input.allowed;infer_instance

def Input.preamble (x : Input) :=
  let a := x.profile
  "IXOPREQ1".toUTF8 ++ a.tag.toUTF8 ++
    ByteArray.mk #[2,a.nv.toUInt8,a.rank.toUInt8,a.lookup.toUInt8] ++
    le 4 a.heights ++ le 4 x.arithmeticSize ++ le 8 x.live ++ le 4 0 ++
    x.binding.statement.toBytes ++ x.binding.vkAuth.toBytes ++ x.binding.claims.toBytes

def root (x : Input) (row : Image) :=
  hashWithPersonal rootTag (framed [x.profile.descriptor,x.preamble,x.context,encodeRow row])

def readImage? (cm : ByteArray) : Option Image := do
  guard (cm.size = 256)
  let row := Vector.ofFn fun i : Fin 16 =>
    (Fp128.readBounded? p cm (16*i.val)).getD 0
  guard (cm = encodeRow row)
  return row

def commit? (x : Input) (setup cells : Array F) : Option Image := do
  guard (x.allowed ∧ setup.size = x.profile.capacity ∧ cells.size = x.live)
  let w := x.profile.width
  let image := QuadMatrixCommit.outer setup (QuadMatrixCommit.images setup cells w w) w
  return QuadCompress.compress setup image

structure OpeningRequestV1 where
  root : Digest64
  point : List E
  session : Digest64
  value : E
  deriving DecidableEq

def points : List E → ByteArray
  | [] => .empty
  | z::zs => QuadField.encode z ++ points zs

def OpeningRequestV1.bytes (q : OpeningRequestV1) (x : Input) :=
  x.preamble ++ q.root.toBytes ++ points q.point ++ q.session.toBytes ++ QuadField.encode q.value

def size (a : Profile) := 360 + 32*(a.nv+1)

def Valid (x : Input) (row : Image) (q : OpeningRequestV1) :=
  x.allowed ∧ q.root = root x row ∧ q.point.length = x.profile.nv

instance (x : Input) (row : Image) (q : OpeningRequestV1) : Decidable (Valid x row q) := by
  unfold Valid
  infer_instance

def readPoints (b : ByteArray) : Nat → Nat → Option (List E)
  | 0,_ => some []
  | n+1,i => do
    let v ← QuadField.read? b i
    return v :: (← readPoints b n (i+32))

/-- Parse with an independently selected public input and F image.
This operation cannot establish the validity of the arithmetic proof. -/
def readV1? (x : Input) (cm b : ByteArray) : Option OpeningRequestV1 := do
  guard (x.allowed ∧ b.size = size x.profile)
  let row ← readImage? cm
  let d ← Digest64.ofBytes? (b.extract 232 296)
  let r ← readPoints b x.profile.nv 296
  let off := 296+32*x.profile.nv
  let session ← Digest64.ofBytes? (b.extract off (off+64))
  let value ← QuadField.read? b (off+64)
  let q : OpeningRequestV1 := ⟨d,r,session,value⟩
  guard (Valid x row q ∧ q.bytes x = b)
  return q

/-- This is the integration path. Only a request returned by the
selected arithmetic checker can reach the opening verifier. -/
abbrev Front := Input → ByteArray → Digest64 → Option OpeningRequestV1

def derive? (front : Front) (x : Input) (cm arithmetic : ByteArray) : Option OpeningRequestV1 := do
  guard (x.allowed ∧ arithmetic.size = x.arithmeticSize)
  let row ← readImage? cm
  let q ← front x arithmetic (root x row)
  guard (Valid x row q)
  return q

def seed (x : Input) (q : OpeningRequestV1) (opening : Image) :=
  hashWithPersonal foldTag (framed [q.bytes x,encodeRow opening,le 4 0])

def lane (d : Digest64) (i : Nat) :=
  QuadShell.draw (hashWithPersonal laneTag (framed [d.toBytes,le 8 i]))

end Cryptix.CertiAkita.Direct
