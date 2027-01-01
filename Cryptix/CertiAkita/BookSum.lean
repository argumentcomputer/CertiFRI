import Cryptix.CertiAkita.Fp128

/-!
# Akita v8 compact sumcheck replay for fp128_dense

At revision 3bb2915 each body has exactly d base-field elements
for the degree bound d selected by the schedule. Standard rounds
omit the linear coefficient. Equality-factored rounds omit the
constant of the normalized inner polynomial. The caller checks
canonical decoding, absorbs the input claim and each body, verifies
the scheduled work and supplies the resulting challenges in order.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.BookSum

open Fp128 (F)

/-- Coefficients in ascending power order. -/
def eval (x : F) : List F → F
  | [] => 0
  | c :: cs => c + x * eval x cs

/-- For [c0, c2, ..., cd], subtract c0 twice, then subtract the tail.
The empty body is rejected by the round decoder. -/
def standard (claim c0 : F) (tail : List F) : List F :=
  c0 :: tail.foldl (· - ·) (claim - c0 - c0) :: tail

/-- For [c1, ..., cd] recover c0 so that (1−τ)q(0) + τq(1) = claim. -/
def factored (claim tau : F) (body : List F) : List F :=
  (claim - tau * body.foldl (· + ·) 0) :: body

/-- Expose the full polynomial for the algebraic and wire refinements. -/
def expand? (degree : Nat) (claim : F) (tau : Option F) (body : Array F) : Option (List F) :=
  if body.size = degree then
    match body.toList with
    | [] => none
    | c :: cs =>
      some (match tau with
        | none => standard claim c cs
        | some y => factored claim y (c :: cs))
  else none

def round? (degree : Nat) (claim : F) (tau : Option F) (body : Array F) (r : F) : Option F :=
  (expand? degree claim tau body).map (eval r)

def standard? (degree : Nat) (claim : F) (body : Array F) (r : F) :=
  round? degree claim none body r

def factored? (degree : Nat) (claim tau : F) (body : Array F) (r : F) :=
  round? degree claim (some tau) body r

/-- Check the public shape for the pinned 64-bit host before replay.
A standard sumcheck may have zero rounds. The equality-factored
driver must consume at least one equality coordinate. -/
def shapeOK (rounds degree : Nat) (tau : Option (Array F)) : Bool :=
  decide (0 < degree ∧ rounds < 2^32 ∧ rounds * degree < 2^64) &&
    match tau with
    | none => true
    | some xs => decide (0 < rounds ∧ xs.size = rounds)

def coordinates (rounds : Nat) : Option (Array F) → List (Option F)
  | none => List.replicate rounds none
  | some xs => xs.toList.map some

/-- Reject early termination and every unconsumed body or challenge. -/
def replayList? (degree : Nat) :
    F → List (Option F) → List (Array F) → List F → Option F
  | claim, [], [], [] => some claim
  | claim, t :: ts, b :: bs, r :: rs => do
    let next ← round? degree claim t b r
    replayList? degree next ts bs rs
  | _, _, _, _ => none

def replay? (rounds degree : Nat) (claim : F) (tau : Option (Array F))
    (bodies : Array (Array F)) (challenges : Array F) : Option F :=
  if shapeOK rounds degree tau && bodies.size == rounds && challenges.size == rounds then
    replayList? degree claim (coordinates rounds tau) bodies.toList challenges.toList
  else none

/-- A late terminal check receives the final claim and precisely the
challenge vector used to derive it. Failure passes no continuation. -/
def continue? {A : Type} (rounds degree : Nat) (claim : F) (tau : Option (Array F))
    (bodies : Array (Array F)) (challenges : Array F)
    (finish : F → Array F → Option A) : Option A := do
  let last ← replay? rounds degree claim tau bodies challenges
  finish last challenges

def verify (rounds degree : Nat) (claim : F) (tau : Option (Array F))
    (bodies : Array (Array F)) (challenges : Array F) (expected : F) : Bool :=
  replay? rounds degree claim tau bodies challenges == some expected

end Cryptix.CertiAkita.BookSum
