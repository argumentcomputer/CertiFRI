import Cryptix.CertiAkita.DirectTraceLine

/-!
# Full-width native CheckEnv input for the direct backend

A role supplies independent segmented VK authentication, package and
standalone key digests. The application verifies the role and derives
the layout from the native circuits. No proof bytes choose these pins.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Direct.Native

open Cryptix.CertiBlake2b (Digest64 hash)
open Fp128 (le)

structure Pins where
  profile : Profile
  vkAuth : Digest64
  packageId : Digest64
  standalone : Digest64
  deriving DecidableEq

def provision (a : Profile) (vkAuth : Digest64) (program key : ByteArray) : Pins :=
  ⟨a,vkAuth,hash program,hash key⟩

structure Layout where
  live : Nat
  rank : Nat
  lookups : Nat
  deriving DecidableEq

def Layout.fits (l : Layout) (a : Profile) :=
  0 < l.live ∧ l.live ≤ 2^a.nv ∧
  2^(a.rank-1) < l.rank ∧ l.rank ≤ 2^a.rank ∧
  2^(a.lookup-1) < l.lookups ∧ l.lookups ≤ 2^a.lookup

instance (l : Layout) (a : Profile) : Decidable (l.fits a) := by
  unfold Layout.fits
  infer_instance

def arithmetic : Profile → Nat
  | .a26 => 28672
  | .a27 => 28736
  | .c30 => 34688

def domain := "Ix.Akita.Native.v2".toUTF8
def entry := "IxVM::verify_claim".toUTF8

def labels (k : Pins) (d : Digest64) (heights : ByteArray) :=
  [entry,k.packageId.toBytes,k.standalone.toBytes,leafWire d,heights]

def dimensions (a : Profile) (l : Layout) :=
  le 8 l.live ++ le 8 l.rank ++ le 8 l.lookups ++ le 8 a.nv

def context (k : Pins) (d : Digest64) (l : Layout) (heights : ByteArray) :=
  domain ++ framed (labels k d heights) ++ dimensions k.profile l

def input? (k : Pins) (l : Layout) (heights expected stmt wire : ByteArray) :
    Option Input := do
  guard (l.fits k.profile ∧ heights.size = k.profile.heights)
  let binding ← leaf? k.vkAuth.toBytes expected stmt wire
  let x : Input := ⟨k.profile,binding,l.live,arithmetic k.profile,
    context k binding.statement l heights⟩
  guard x.allowed
  return x

/-- This is a pending trace claim. It has no authorization semantics. -/
def derive? (front : Front) (k : Pins) (l : Layout)
    (heights expected stmt wire cm ar first second line : ByteArray) :
    Option TraceLine.Claim := do
  let x ← input? k l heights expected stmt wire
  TraceLine.derive? front x cm ar first second line

end Cryptix.CertiAkita.Direct.Native
