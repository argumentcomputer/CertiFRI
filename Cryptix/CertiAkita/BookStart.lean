import Cryptix.CertiAkita.WideFrame
import Cryptix.CertiAkita.BookWire
import Cryptix.CertiAkita.BookSponge

/-!
# Exact standalone fp128_dense public input

The instance descriptors are derived from the three public schedule rows
by `akita-transcript profile` at revision 3bb2915. Only Lagrange mode,
one polynomial, the sample public matrix seed and direct setup checks
are supported. The standalone duplex is BLAKE2b. The commitment digest
inside it uses the SHA3-256 suite named by Akita's protocol tag.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Book

open BookWire (Profile)
open Fp128 (F le)
open Fp128.Wire (Site Message Framed)
open Cryptix.CertiWHIR.Hop3Air (hexNibble)

def descriptorHex : Profile → String
  | .nv32 =>
      "060000000000000000000000000000000000000000000000ffffffffffffffffffffffff95dc7fe101000000000000000100000000000000030000000000000080000000000000000000000000000000020000000000000004000000000000009ddc1cc05ec1ed5ba6fce62810fa88d54ecfabb6b2e361b6e834af136a89eb850000000000000000ffa04f92538f2fec90d5b9e5c473f5f6b9d64a1969ff6f01993b145825d5984eb648c54d44f8117cd1046147935acd778912865899cb8cd6d6ef00afedc97fa128e335add986f07549e21658af4aee91a26be588da9c4502fa03a785548a2f56010000000000000001000000000000002000000000000000010000000000000001000000000000000000000000000000f947213107a880fedc8086299ceb0982ead30eb8205324d0ffe6fbfb27db954a"
  | .nv28 =>
      "060000000000000000000000000000000000000000000000ffffffffffffffffffffffff95dc7fe101000000000000000100000000000000030000000000000080000000000000000000000000000000020000000000000004000000000000009ddc1cc05ec1ed5ba6fce62810fa88d54ecfabb6b2e361b6e834af136a89eb850000000000000000d8dc66b2debdd027f7b6549ef6f576dc501b67bbfa21604ebfd93af7e03450bc6095bfafbc125eeeba5fd6952308c01892f365afc62cb684f5e7351c1281733abd0ba8600a7c4d91635c1fcc0b1e3da25f56f07b3be65f54ac946c5ea07820f8010000000000000001000000000000001c00000000000000010000000000000001000000000000000000000000000000837c4c2c6fca27e033c1965386506911460ab699d8f02cecc4a3f2c02a3cf7f2"
  | .nv30 =>
      "060000000000000000000000000000000000000000000000ffffffffffffffffffffffff95dc7fe101000000000000000100000000000000030000000000000080000000000000000000000000000000020000000000000004000000000000009ddc1cc05ec1ed5ba6fce62810fa88d54ecfabb6b2e361b6e834af136a89eb8500000000000000009e49a98c7647c2ebef349c73b0c9edd83e5f0e18fee296de70afc2cafb3d98f247375109d39f137224a33457879a07a318f0d7b26b86e10db6c1600f2d60778135ff93a159651c2f922a295e1e3861b82b53e9d557f3e89acad4866fff94c26a010000000000000001000000000000001e0000000000000001000000000000000100000000000000000000000000000034f8223bac7ae6e7789b0912e6d1d38c5767e9dd4907b292d11baf2a7519010f"

def descriptor (p : Profile) : ByteArray :=
  let cs := (descriptorHex p).toList.toArray
  ⟨Array.ofFn (n := 312) fun i =>
    (16 * hexNibble (cs.getD (2*i.val) '0') + hexNibble (cs.getD (2*i.val+1) '0')).toUInt8⟩

def encode (xs : Array F) : ByteArray :=
  xs.foldl (fun b x => b ++ le 16 x.val) ByteArray.empty

def groupDigest? (p : Profile) (group : Array F) : Option ByteArray := do
  let profile ← WideAir.profile? p.nv
  guard (group.size == 16)
  let canonical := profile.extract 68 283 ++ encode group
  let tag := "akita-pcs/commitment-digest/v8".toUTF8 ++ le 2 0
  return Sha3.sha3_256 (tag ++ canonical)

def protocol (p : Profile) : ByteArray :=
  "akita-pcs/transcript/v8/sha3".toUTF8 ++ le 4 0 ++ Spongefish.bytesMsg (descriptor p)

def startAt? (p : Profile) (o : WideAir.Frame) (point : Array F)
    (session : Cryptix.CertiFRI.P3.Digest64) : Option BookSponge.State := do
  guard (o.nv == p.nv && point.size == p.nv)
  let cm ← groupDigest? p o.group
  let bytes := protocol p ++ cm ++ encode point ++ le 16 o.value.val
  return BookSponge.absorb (BookSponge.init session.toBytes) bytes

def start? (p : Profile) (o : WideAir.Frame) : Option BookSponge.State := do
  startAt? p o (← o.point?) o.session

structure Cursor where
  state : BookSponge.State
  frames : List Fp128.Wire.Frame

def Cursor.feed (c : Cursor) (bytes : ByteArray) : Cursor :=
  {c with state := BookSponge.absorb c.state bytes}

/-- A zero-length field group has a position but no absorb call. -/
def fields? (n : Nat) (c : Cursor) : Option (Array F × Cursor) := do
  let f :: fs := c.frames | none
  guard (decide (f.site = Site.fields n))
  let .fields xs := f.message | none
  guard (xs.size == n)
  let next := {c with frames := fs}
  return (xs, if n = 0 then next else next.feed (encode xs))

def fold? (c : Cursor) : Option (Nat × Cursor) := do
  let f :: fs := c.frames | none
  guard (decide (f.site = Site.fold))
  let .nonce v := f.message | none
  guard (v < 2^12)
  return (v, ⟨BookSponge.absorb c.state (le 8 v),fs⟩)

def work? (bits : Nat) (c : Cursor) : Option Cursor := do
  if bits = 0 then return c
  let f :: fs := c.frames | none
  guard (decide (f.site = Site.work bits))
  let .nonce v := f.message | none
  let s ← BookSponge.checkGrind? c.state bits v
  return ⟨s,fs⟩

def draw? (bits n : Nat) (c : Cursor) : Option (Array F × Cursor) := do
  let ready ← work? bits c
  let (v,s) ← BookSponge.draws? ready.state n
  return (v,⟨s,ready.frames⟩)

def scalar? (bits : Nat) (c : Cursor) : Option (F × Cursor) := do
  let (xs,next) ← draw? bits 1 c
  let v ← xs[0]?
  return (v,next)

def challengeTape? (bits len : Nat) (c : Cursor) : Option (ByteArray × Cursor) := do
  let ready ← work? bits c
  let (tape,s) := BookSponge.squeeze ready.state len
  return (tape,⟨s,ready.frames⟩)

/-- Disclose the reader only after successful canonical decoding
of the entire scheduled proof and terminal response. -/
def open? (p : Profile) (o : WideAir.Frame) : Option (Framed × Cursor) := do
  let state ← start? p o
  let frame ← BookWire.parse p o.proof
  return (frame, ⟨state,frame.messages.toList⟩)

theorem opened {p : Profile} {o : WideAir.Frame} {f : Framed} {c : Cursor}
    (h : open? p o = some (f,c)) :
    start? p o = some c.state ∧ BookWire.Valid (BookWire.sites p) o.proof f ∧
    c.frames = f.messages.toList := by
  obtain ⟨s,hs,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g,hg,done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
  exact ⟨hs,BookWire.parse_valid hg,rfl⟩

end Cryptix.CertiAkita.Book
