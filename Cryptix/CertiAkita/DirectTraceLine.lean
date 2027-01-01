import Cryptix.CertiAkita.DirectSecond

/-!
# From a direct p275 evaluation to the existing quadratic ring layout

Keep the preceding commitment. The four degree-1024 coefficient
quarters already decode to two arrays of quadratic slots. The two
endpoints of one affine line recover the original evaluation by
conjugation. The packed selector is homogeneous, with no inversion.

There is still an evaluation to authenticate under the same commitment.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Direct.TraceLine

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (E F half embed u)
open Reduction (Pending)

def tag := "IX.Akita.PLine01".toUTF8

def degree (a : Profile) := Second.variables a + 1
def size (a : Profile) := 32 * degree a + 4

structure Selector where
  low : E
  high : E
  deriving DecidableEq, Inhabited

def affine (x y t : E) := x + (y-x)*t

def weights (x y : E) : Selector × Selector :=
  let m := embed half
  let c₀ := (1-x)*(1-y)
  let c₁ := x*(1-y)
  let c₂ := (1-x)*y
  let c₃ := x*y
  let r := u*m*(c₁-c₃)
  let s := u*m*(c₁+c₃)
  (⟨m*(c₀+r),m*(c₂+s)⟩,⟨(m*(c₀-r)).conj,(m*(c₂-s)).conj⟩)

def mix (w : Selector × Selector) (t : E) : Selector :=
  ⟨affine w.1.low w.2.low t, affine w.1.high w.2.high t⟩

structure Split where
  lo : List E
  x : E
  y : E
  hi : List E

def Split.whole (r : Split) := r.lo ++ r.x :: r.y :: r.hi
def Split.rest (r : Split) := r.lo ++ r.hi
def Split.z (r : Split) (t : E) := r.rest.map fun a => affine a a.conj t

def split? (a : Profile) (prev : Pending) : Option Split := do
  guard (prev.point.length = Second.variables a + 2)
  let x :: y :: hi := prev.point.drop 8 | none
  return ⟨prev.point.take 8,x,y,hi⟩

structure Message where
  c₀ : E
  high : List E
  nonce : ByteArray

def Message.bytes (m : Message) := QuadField.encode m.c₀ ++ points m.high ++ m.nonce

def read? (a : Profile) (bs : ByteArray) : Option Message := do
  guard (bs.size = size a)
  let c ← QuadField.read? bs 0
  let hi ← readPoints bs (Second.variables a) 32
  let m : Message := ⟨c,hi,bs.extract (size a-4) (size a)⟩
  guard (m.high.length = Second.variables a ∧ m.nonce.size = 4 ∧ m.bytes = bs)
  return m

/-- R(0) + conjugate(R(1)) = v determines the missing linear term. -/
def Message.eval (m : Message) (v t : E) :=
  let c₁ := (v-m.c₀).conj - m.c₀ - Reduction.horner 1 m.high
  m.c₀ + t * (c₁ + t * Reduction.horner t m.high)

structure Claim where
  cm : Image
  point : List E
  sel : Selector
  value : E
  session : Digest64
  deriving DecidableEq

def Claim.bytes (p : Claim) :=
  QuadProduct.encodeRow p.cm ++ points p.point ++ QuadField.encode p.sel.low ++
    QuadField.encode p.sel.high ++ QuadField.encode p.value ++ p.session.toBytes

def payload (prev : Pending) (bs : ByteArray) := framed [prev.bytes,bs]

def finish? (prev : Pending) (r : Split) (m : Message) (d : Digest64) : Option Claim := do
  let t ← QuadDraw.draw? d
  let sel := mix (weights r.x r.y) t
  guard (sel.low ≠ 0 ∨ sel.high ≠ 0)
  return ⟨prev.cm,r.z t,sel,m.eval prev.value t,d⟩

def replay? (a : Profile) (prev : Pending) (bs : ByteArray) : Option Claim := do
  let r ← split? a prev
  let m ← read? a bs
  finish? prev r m (hashWithPersonal tag (payload prev bs))

def derive? (front : Front) (x : Input) (cm arithmetic first second bs : ByteArray) :
    Option Claim := do
  guard (256+x.profile.heights+x.arithmeticSize+first.size+second.size+bs.size < 100000)
  let prev ← Second.derivePending? front x cm arithmetic first second
  replay? x.profile prev bs

end Cryptix.CertiAkita.Direct.TraceLine
