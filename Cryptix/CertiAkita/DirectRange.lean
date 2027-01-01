import Cryptix.CertiAkita.DirectOpeningV1
import Cryptix.CertiAkita.QuadDraw

/-!
# Direct first-fold range transcript

The verifier absorbs the fixed direct domain, F, the complete derived
field-2 request and H. It checks every work nonce and both terminal
equations. Five evaluations of the same successor remain.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Direct.Reduction

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open Fp128 (le le_size)


open QuadField (F E)
open QuadProduct (encodeRow)

def dimension (a : Profile) := a.width.log2 + 16
def headerBytes (a : Profile) := 264 + 4*dimension a
def domain := "IX.Akita.Dir1601".toUTF8
def version := "IxQR1601".toUTF8

structure Header where
  x : Input
  cm : Image
  q : OpeningRequestV1
  opening : Image
  next : Image
  nonces : ByteArray

def Header.prior (h : Header) :=
  [domain,encodeRow h.cm,h.q.bytes h.x,encodeRow h.opening]

def Header.bytes (h : Header) :=
  version ++ encodeRow h.next ++ h.nonces

def header? (x : Input) (cm : Image) (q : OpeningRequestV1) (op raw : ByteArray) :
    Option Header := do
  guard (Valid x cm q ∧ raw.size = headerBytes x.profile)
  let opening ← readImage? op
  let next ← readImage? (raw.extract 8 264)
  let h : Header := ⟨x,cm,q,opening,next,raw.extract 264 raw.size⟩
  guard (h.bytes = raw)
  return h

def draw? (tag : String) (xs : List ByteArray) (nonce : ByteArray) : Option E := do
  guard (nonce.size = 4)
  QuadDraw.draw? (hashWithPersonal tag.toUTF8 (framed (xs ++ [nonce])))

/-- Both folds have the same range argument. Its public hash context
is assembled by the corresponding typed header. -/
structure RangeContext where
  nv : Nat
  n : Nat
  prior : List ByteArray
  next : Image
  nonces : ByteArray

def RangeContext.bytes (h : RangeContext) :=
  version ++ encodeRow h.next ++ h.nonces

def Header.rangeContext (h : Header) : RangeContext :=
  ⟨h.x.profile.nv,dimension h.x.profile,h.prior,h.next,h.nonces⟩

def rangePoint (h : RangeContext) : Nat → List E → Option (List E)
  | 0, xs => some xs
  | n+1, xs => do
    let i := xs.length
    let query := h.prior ++ [version,le 8 h.nv,encodeRow h.next,points xs,le 8 i]
    let r ← draw? "IX.Akita.QRng016" query (h.nonces.extract (4*i) (4*i+4))
    rangePoint h n (xs ++ [r])

inductive Phase where
  | range | square
  deriving DecidableEq

def Phase.degree : Phase → Nat
  | .range => 9
  | .square => 3

def Phase.code : Phase → Bool → Nat
  | .range, false => 0
  | .range, true => 1
  | .square, false => 2
  | .square, true => 3

abbrev Values := Fin 5 → E

def asList (v : Values) := [v 0,v 1,v 2,v 3,v 4]

def mix (b : E) (v : Values) := v 0 + b*(v 1 + b*(v 2 + b*(v 3 + b*v 4)))

def paired (s : E) :=
  s * (s-QuadField.embed 2) * (s-QuadField.embed 6) * (s-QuadField.embed 12) *
    (s-QuadField.embed 20) * (s-QuadField.embed 30) * (s-QuadField.embed 42) * (s-QuadField.embed 56)

def applyGate (phase : Phase) (v : Values) : Values :=
  match phase with
  | .range => fun j => if j = 0 then v j else paired (v j)
  | .square => fun j => v j * (v j + 1)

def weight : List E → List E → E
  | t :: ts, r :: rs => (t*r+(1-t)*(1-r)) * weight ts rs
  | _, _ => 1

def horner (r : E) : List E → E
  | [] => 0
  | c :: cs => c + r * horner r cs

/-- Omit the linear coefficient, recovering it from p(0)+p(1). -/
def update (claim c₀ : E) (hi : List E) (r : E) :=
  c₀ + r * (claim - c₀ - c₀ - horner 1 hi + r * horner r hi)

def values? (raw : ByteArray) (i : Nat) : Option Values := do
  let x₀ ← QuadField.read? raw i
  let x₁ ← QuadField.read? raw (i+32)
  let x₂ ← QuadField.read? raw (i+64)
  let x₃ ← QuadField.read? raw (i+96)
  let x₄ ← QuadField.read? raw (i+128)
  return fun j => match j.val with
    | 0 => x₀
    | 1 => x₁
    | 2 => x₂
    | 3 => x₃
    | _ => x₄

structure Stage where
  phase : Phase
  target : List E
  initial : Values

structure Cursor where
  point : List E
  claim : E

def sumDraw (h : RangeContext) (raw : ByteArray) (off : Nat) (s : Stage) (b : E)
    (c : Cursor) (terms : List E) :=
  let stop := off + 32*terms.length
  let query := h.prior ++ [h.bytes,raw.extract 0 off,encodeRow h.next,
    points s.target,points (asList s.initial),QuadField.encode b,
    QuadField.encode c.claim,points c.point,points terms,le 8 (s.phase.code (!terms.isEmpty)),
    le 8 c.point.length,le 8 h.nv]
  draw? "IX.Akita.QSum016" query (raw.extract stop (stop+4))

def stride (p : Phase) := 32*p.degree + 4
def span (p : Phase) (n : Nat) := 4 + n*stride p + 160
def sumSize (n : Nat) := span .range n + span .square n
def sumBytes (a : Profile) := sumSize (dimension a)

def sumRounds (h : RangeContext) (raw : ByteArray) (s : Stage) (b : E) :
    Nat → Nat → Cursor → Option Cursor
  | 0, _, c => some c
  | n+1, off, c => do
    let c₀ ← QuadField.read? raw off
    let hi ← readPoints raw (s.phase.degree-1) (off+32)
    let r ← sumDraw h raw off s b c (c₀ :: hi)
    sumRounds h raw s b n (off+stride s.phase)
      ⟨c.point ++ [r],update c.claim c₀ hi r⟩

structure Claims where
  point : List E
  values : Values

def stage? (h : RangeContext) (raw : ByteArray) (off : Nat) (s : Stage) : Option Claims := do
  let b ← sumDraw h raw off s 0 ⟨[],0⟩ []
  let n := h.n
  let c ← sumRounds h raw s b n (off+4) ⟨[],mix b s.initial⟩
  let v ← values? raw (off+4+n*stride s.phase)
  guard (c.claim = weight s.target c.point * mix b (applyGate s.phase v))
  return ⟨c.point,v⟩

def reduce? (h : RangeContext) (raw : ByteArray) : Option Claims := do
  guard (raw.size = sumSize h.n)
  let tau ← rangePoint h h.n []
  let first ← stage? h raw 0 ⟨.range,tau,fun _ => 0⟩
  stage? h raw (span .range h.n) ⟨.square,first.point,first.values⟩

end Cryptix.CertiAkita.Direct.Reduction
