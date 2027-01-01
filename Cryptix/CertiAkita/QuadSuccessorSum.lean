import Cryptix.CertiAkita.QuadSuccessorChallenge

/-!
# Two sum-checks for the private base-16 vector

The first stage evaluates the eight paired factors on the Boolean
product table. The second proves the product table comes from the
five digit lanes. Its outgoing five claims require authentication.
The first lane holds the binary suffix and has a linear predicate.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum

open QuadField (F E)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (ofP3Digest)
open Fp128 (le)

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

def readN (raw : ByteArray) : Nat → Nat → Option (List E)
  | 0,_ => some []
  | n+1,i => do
    let x ← QuadField.read? raw i
    return x :: (← readN raw n (i+32))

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

structure Query where
  header : Header
  previous : ByteArray
  stage : Stage
  beta : E
  cursor : Cursor
  terms : List E
  nonce : ByteArray

def sumTag := "IX.Akita.QSum016"

def Query.parts (q : Query) :=
  let h := q.header
  let b := h.packet
  [b.ctx,b.cm,b.air,b.tail,h.bytes,q.previous,QuadProduct.encodeRow h.row,
    coordinates q.stage.target,coordinates (asList q.stage.initial),QuadField.encode q.beta,
    QuadField.encode q.cursor.claim,coordinates q.cursor.point,coordinates q.terms,
    le 8 (q.stage.phase.code (!q.terms.isEmpty)),le 8 q.cursor.point.length,
    le 8 h.profile.nv,q.nonce]

def concrete (q : Query) := ofP3Digest (WideAir.hashParts sumTag q.parts)

def Query.live (q : Query) :=
  q.previous.size ≤ 100000 ∧ q.stage.target.length = dimension q.header.profile ∧
  q.cursor.point.length < dimension q.header.profile ∧
  (q.terms.length = 0 ∨ q.terms.length = q.stage.phase.degree) ∧ q.nonce.size = 4

instance (q : Query) : Decidable q.live := by unfold Query.live;infer_instance

def ask (V : Query → Digest64) (q : Query) :=
  if q.live then QuadDraw.draw? (V q) else none

def mkQuery (h : Header) (raw : ByteArray) (off : Nat) (s : Stage)
    (b : E) (c : Cursor) (terms : List E) : Query :=
  let stop := off + 32*terms.length
  ⟨h,raw.extract 0 off,s,b,c,terms,raw.extract stop (stop+4)⟩

def initialQ (h : Header) (raw : ByteArray) (off : Nat) (s : Stage) :=
  mkQuery h raw off s 0 ⟨[],0⟩ []

def advance (c : Cursor) (c₀ : E) (hi : List E) (r : E) : Cursor :=
  ⟨c.point ++ [r],update c.claim c₀ hi r⟩

def stride (p : Phase) := 32*p.degree + 4

def span (p : Phase) (n : Nat) := 4 + n*stride p + 160

def proofSize (a : QuadRoot.Profile) := span .range (dimension a) + span .square (dimension a)

def rounds (V : Query → Digest64) (h : Header) (raw : ByteArray) (s : Stage) (b : E) :
    Nat → Nat → Cursor → Option Cursor
  | 0, _, c => some c
  | n+1, off, c => do
    let c₀ ← QuadField.read? raw off
    let hi ← readN raw (s.phase.degree-1) (off+32)
    let r ← ask V (mkQuery h raw off s b c (c₀ :: hi))
    rounds V h raw s b n (off+stride s.phase) (advance c c₀ hi r)

structure Claims where
  point : List E
  values : Values

def Claims.bytes (c : Claims) := coordinates c.point ++ coordinates (asList c.values)

def stage? (V : Query → Digest64) (h : Header) (raw : ByteArray) (off : Nat) (s : Stage) :
    Option Claims := do
  let b ← ask V (initialQ h raw off s)
  let n := dimension h.profile
  let c ← rounds V h raw s b n (off+4) ⟨[],mix b s.initial⟩
  let v ← values? raw (off+4+n*stride s.phase)
  guard (c.claim = weight s.target c.point * mix b (applyGate s.phase v))
  return ⟨c.point,v⟩

def reduce (V : Query → Digest64) (r : Request) (raw : ByteArray) : Option Claims := do
  let h := r.header
  guard (raw.size = proofSize h.profile ∧ h.packet.size + extra h.profile + raw.size < 100000)
  let s ← stage? V h raw 0 ⟨.range,r.point,fun _ => 0⟩
  stage? V h raw (span .range (dimension h.profile)) ⟨.square,s.point,s.values⟩

def evaluate? (x : WideAir.Public) (b : QuadRoot.Packet) (extension raw : ByteArray) :
    Option Claims := do
  let r ← request? x b extension
  reduce concrete r raw

end Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum
