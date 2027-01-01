import Cryptix.CertiAkita.DirectWeights

/-!
# Public direct p275 reduction to a single pending evaluation

All public weights come from the setup and derived request. This
executable stops before proving the resulting evaluation under the
successor commitment. No acceptance bit is exported.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Direct.Reduction

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open Fp128 (le le_size)


open QuadField (F E)
open QuadProduct (encodeRow)

def axes (a : Profile) := dimension a + 2
def productBytes (a : Profile) := 36 + 68*axes a
def proofBytes (a : Profile) := 256 + headerBytes a + sumBytes a + productBytes a

structure Pending where
  cm : Image
  point : List E
  value : E
  session : Digest64
  deriving DecidableEq

def Pending.bytes (r : Pending) :=
  encodeRow r.cm ++ points r.point ++ QuadField.encode r.value ++ r.session.toBytes

def productDraw (pre : ByteArray) (alpha : E) (c : Cursor) (lo hi : E)
    (initial : Bool) (nonce : ByteArray) :=
  draw? "IX.Akita.QFus016" [pre,QuadField.encode alpha,QuadField.encode c.claim,points c.point,
    QuadField.encode lo,QuadField.encode hi,le 8 c.point.length,le 1 (if initial then 1 else 0)] nonce

def productRounds (pre raw : ByteArray) (alpha : E) : Nat → Nat → Cursor → Option Cursor
  | 0,_,c => some c
  | n+1,off,c => do
    let lo ← QuadField.read? raw off
    let hi ← QuadField.read? raw (off+32)
    let r ← productDraw pre alpha c lo hi false (raw.extract (off+64) (off+68))
    let next : Cursor := ⟨c.point ++ [r],lo+r*(c.claim-lo-lo-hi+r*hi)⟩
    productRounds pre raw alpha n (off+68) next

def endpoint? (setup : Array F) (h : Header) (claims : Claims) (sc prod : ByteArray) :
    Option (List E × E) := do
  let a := h.x.profile
  guard (setup.size = a.capacity ∧ Valid h.x h.cm h.q ∧ claims.point.length = dimension a ∧
    prod.size = productBytes a)
  let prior := framed (h.prior ++ [h.bytes,sc,le 8 a.nv])
  let alpha ← productDraw prior 0 ⟨[],0⟩ 0 0 true (prod.extract 0 4)
  let pub := Projection.publicData h claims setup alpha
  let last ← productRounds prior prod alpha (axes a) 4 ⟨[],Projection.target pub⟩
  let y ← QuadField.read? prod (4+68*axes a)
  guard (last.point.length = axes a ∧ last.claim = Projection.evaluate pub last.point * y)
  return (last.point,y)

def nextSession (h : Header) (proof : ByteArray) (xs : List E) (y : E) :=
  hashWithPersonal "IX.Akita.PNext01".toUTF8 (framed
    [h.q.bytes h.x,encodeRow h.cm,proof,points xs ++ QuadField.encode y])

def fits (x : Input) (proof : ByteArray) :=
  proof.size = proofBytes x.profile ∧
    256+x.profile.heights+x.arithmeticSize+proof.size < 100000

instance (x : Input) (proof : ByteArray) : Decidable (fits x proof) := by unfold fits;infer_instance

def replay? (x : Input) (cm : Image) (q : OpeningRequestV1) (proof : ByteArray) :
    Option Pending := do
  guard (fits x proof)
  let i := 256+headerBytes x.profile
  let j := i+sumBytes x.profile
  let h ← header? x cm q (proof.extract 0 256) (proof.extract 256 i)
  let sc := proof.extract i j
  let claims ← reduce? h.rangeContext sc
  let setup ← QuadSetup.derive? x.profile.capacity
  let (xs,y) ← endpoint? setup h claims sc (proof.extract j proof.size)
  return ⟨h.next,xs,y,nextSession h proof xs y⟩

/-- Only the selected front end determines q. The packet omits the
serialized request used in interoperability tests. -/
def derivePending? (front : Front) (x : Input) (cm arithmetic proof : ByteArray) :
    Option Pending := do
  let q ← derive? front x cm arithmetic
  let f ← readImage? cm
  replay? x f q proof

end Cryptix.CertiAkita.Direct.Reduction
