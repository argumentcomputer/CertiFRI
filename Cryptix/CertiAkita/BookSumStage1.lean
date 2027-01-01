import Cryptix.CertiAkita.BookSumRange

/-!
# Pinned fp128_dense range-check trees

The direct 28-, 30- and 32-variable rows have bases 8, 32 and 64.
Intermediate products use normalized equality-factored sumchecks.
The direct physical L2 route replaces the last equality-factored
leaf by an ordinary degree-five sumcheck. Counts, capacities and
point rotations are public schedule inputs.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.BookSum

open Fp128 (F)

structure Pass where
  bodies : Array (Array F)
  challenges : Array F
  deriving DecidableEq

structure Product where
  pass : Pass
  children : Array F
  gamma : F
  deriving DecidableEq

structure Direct where
  square : Nat
  subclaims : Array F
  virtuals : Array F
  merge : F
  eta : F
  deriving DecidableEq

structure Level where
  rounds : Nat
  lowBits : Nat
  basis : Nat
  cap : Option Nat
  packing : Bool
  deriving DecidableEq

/-- The nonterminal levels of the two direct singleton schedules.
The terminal ring response has no further sumcheck. -/
def levels : Nat → Array Level
  | 28 => #[⟨26,6,8,none,true⟩,⟨23,6,8,none,true⟩,⟨21,6,8,none,false⟩,
    ⟨19,6,32,some 426755939,false⟩,⟨17,6,64,some 1516200567,false⟩,
    ⟨17,6,64,some 2572867742,false⟩]
  | 32 => #[⟨28,7,8,none,true⟩,⟨24,6,8,none,true⟩,⟨21,6,8,none,false⟩,
    ⟨20,6,8,none,false⟩,⟨19,6,32,none,false⟩,⟨17,6,64,some 1253656419,false⟩,
    ⟨17,6,64,some 2562482807,false⟩]
  | 30 => #[⟨27,7,8,none,true⟩,⟨23,6,8,none,true⟩,⟨21,6,8,none,false⟩,
    ⟨20,6,8,none,false⟩,⟨19,6,32,none,false⟩,⟨17,6,64,some 1186154339,false⟩,
    ⟨17,6,64,some 2562482807,false⟩]
  | _ => #[]

def arities? : Nat → Option (List Nat)
  | 8 => some []
  | 32 => some [4]
  | 64 => some [2,4]
  | _ => none

structure State where
  tau : Array F
  claim : F
  weights : List F
  deriving DecidableEq

def powers (gamma : F) : Nat → F → List F
  | 0, _ => []
  | n+1, w => w :: powers gamma n (w*gamma)

def products (arity : Nat) : List F → List F → F
  | [], _ => 0
  | w :: ws, children =>
    w * (children.take arity).foldl (· * ·) 1 + products arity ws (children.drop arity)

/-- Each prior lane owns one complete block of child evaluations. -/
def advance? (rounds arity : Nat) (st : State) (p : Product) : Option State :=
  if p.children.size = arity * st.weights.length ∧
      verify rounds arity st.claim (some st.tau) p.pass.bodies p.pass.challenges
        (products arity st.weights p.children.toList) = true then
    some ⟨p.pass.challenges,eval p.gamma p.children.toList,powers p.gamma p.children.size 1⟩
  else none

def walk? (rounds : Nat) : List Nat → List Product → State → Option State
  | [], [], st => some st
  | a :: as', p :: ps, st => do
    let next ← advance? rounds a st p
    walk? rounds as' ps next
  | _, _, _ => none

def initial? (level : Level) (tau0 : Array F) (nodes : Array Product) : Option State := do
  guard (tau0.size == level.rounds)
  let arities ← arities? level.basis
  let tau ← point? level.lowBits tau0
  walk? level.rounds arities nodes.toList ⟨tau,0,[1]⟩

def digitRoot (k : Nat) : F := Fin.ofNat Fp128.q (k*(k+1))

def limb (i : Nat) (x : F) : F :=
  let k := 4*i
  (x-digitRoot k) * (x-digitRoot (k+1)) * (x-digitRoot (k+2)) * (x-digitRoot (k+3))

def leaf (x : F) : Nat → List F → F
  | _, [] => 0
  | i, w :: ws => w * limb i x + leaf x (i+1) ws

/-- All callers check the coordinate lengths before using this product. -/
def equality : List F → List F → F
  | x :: xs, y :: ys => (x*y + (1-x)*(1-y)) * equality xs ys
  | _, _ => 1

structure Endpoint where
  point : Array F
  image : F
  physical : Option F
  deriving DecidableEq

def Direct.valid (norm : Direct) (cap : Nat) : Bool :=
  decide (norm.square ≤ cap ∧ norm.square < Fp128.q ∧
    norm.subclaims.size = 0 ∧ norm.virtuals.size = 1)

/-- Terminal scalar equations of the ordinary or L2 leaf. The
singleton direct L2 coefficient starts at eta. -/
def finish? (level : Level) (st : State) (p : Pass) (image : F)
    (norm : Option Direct) : Option Endpoint :=
  let y := leaf image 0 st.weights
  match level.cap, norm with
  | none, none =>
    if verify level.rounds 4 st.claim (some st.tau) p.bodies p.challenges y then
      some ⟨p.challenges,image,none⟩
    else none
  | some cap, some b =>
    let v := b.virtuals.getD 0 0
    let initial := st.claim + b.merge * Fin.ofNat Fp128.q b.square
    let expected := equality st.tau.toList p.challenges.toList * y + b.merge * (v*v)
    if b.valid cap && st.tau.size == level.rounds &&
        verify level.rounds 5 initial none p.bodies p.challenges expected then
      some ⟨p.challenges,image,some (v*b.eta)⟩
    else none
  | _, _ => none

/-- Use the selected level from the approved direct schedule. -/
def stage1? (nv index : Nat) (tau0 : Array F) (nodes : Array Product)
    (p : Pass) (image : F) (norm : Option Direct) : Option Endpoint := do
  let level ← (levels nv)[index]?
  let st ← initial? level tau0 nodes
  finish? level st p image norm

end Cryptix.CertiAkita.BookSum
