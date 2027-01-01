import Cryptix.CertiAkita.BookPacking

/-!
# Structured and quotient terms for lifted Stage 2 relation rows

The direct packing levels have one witness unit. The consistency
row belongs to the separate packing oracle, including E and Z.
The non-setup structured term therefore contains only T. The
ordinary quotient rows start after the packing quotient and end
before the first compression span. The setup term is separate.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.BookLift

open Fp128 (F q)
open BookWire (Profile)
open BookSparse (Challenge)
open BookOracle (Plan plan? sum high digits alphaWindow)


/-- All offsets are in lanes of one common coefficient block.
For these levels B and D have one lane per ring and A has
`ratio` lanes per ring. -/
structure Volumes where
  ratio : Nat
  z : Nat
  e : Nat
  t : Nat
  aStart : Nat
  bStart : Nat
  dStart : Nat
  deriving Repr, DecidableEq

def volumes (l : Plan) : Volumes :=
  let ratio := l.shape.dimension / l.width
  let z := l.zLen / l.width
  let e := l.eLen / l.width
  let t := l.tLen / l.width
  let a := z + e + t + l.quotientDepth
  let b := a + l.innerRows * l.quotientDepth * ratio
  let d := b + l.slices * l.quotientDepth
  ⟨ratio,z,e,t,a,b,d⟩

/-- One T subcolumn uses the full gadget. The A row is outside
the subcolumn and digit axes, but inside the block axis. -/
def tRow (l : Plan) (v : Volumes) (point : Array F) (stride : F) (b row : Nat) : F :=
  let first := (b*l.innerRows + row)*v.ratio
  sum v.ratio (fun j =>
    stride^j * digits point (v.z+v.e+(first+j)*l.shape.openDigits)
      l.shape.openDigits l.level.basis)

/-- The canonical challenge is embedded into A before evaluation.
Its ambient polynomial is χ(X^ratio). -/
def structured (l : Plan) (v : Volumes) (alpha : F) (point tau : Array F)
    (cs : Array Challenge) : F :=
  let ambient := alpha^v.ratio
  let stride := alpha^l.width
  sum l.shape.blocks (fun b =>
    BookPacking.challengeAt ambient cs b *
      sum l.innerRows (fun i => BookRhs.weight tau (1+i) * tRow l v point stride b i))

/-- One quotient digit of an A ring spans all its lanes.
These lanes are contiguous, unlike the projected T subcolumns. -/
def aRow (l : Plan) (v : Volumes) (point : Array F) (stride : F) (row : Nat) : F :=
  sum l.quotientDepth (fun digit =>
    let start := v.aStart + (row*l.quotientDepth + digit)*v.ratio
    (Fin.ofNat q l.level.basis)^digit *
      sum v.ratio (fun j => stride^j * BookRhs.weight point (start+j)))

def inner (l : Plan) (v : Volumes) (alpha : F) (point tau : Array F) : F :=
  -((alpha^l.shape.dimension + 1) *
    sum l.innerRows (fun i =>
      BookRhs.weight tau (1+i) * aRow l v point (alpha^l.width) i))

def outer (l : Plan) (v : Volumes) (alpha : F) (point tau : Array F) : F :=
  -((alpha^l.width + 1) * sum l.slices (fun i =>
    BookRhs.weight tau (1+l.innerRows+i) *
      digits point (v.bStart+i*l.quotientDepth) l.quotientDepth l.level.basis))

def opening (l : Plan) (v : Volumes) (alpha : F) (point tau : Array F) : F :=
  -((alpha^l.width + 1) * BookRhs.weight tau (1+l.innerRows+l.slices) *
    digits point v.dStart l.quotientDepth l.level.basis)

structure Components where
  commonAlpha : F
  structured : F
  inner : F
  outer : F
  opening : F
  deriving Repr, DecidableEq

def Components.quotient (v : Components) : F := v.inner + v.outer + v.opening

def Components.total (v : Components) : F :=
  v.commonAlpha * v.structured + v.commonAlpha * v.quotient

def components (l : Plan) (r tau : Array F) (alpha : F)
    (cs : Array Challenge) : Components :=
  let v := volumes l
  let point := high r l.level.lowBits
  ⟨alphaWindow alpha r l.level.lowBits,
   structured l v alpha point tau cs, inner l v alpha point tau,
   outer l v alpha point tau, opening l v alpha point tau⟩

def components? (p : Profile) (e : Book.Equation) (cs : Array Challenge) : Option Components := do
  let l ← plan? p e.index
  let r := e.body.challenges
  let tau := e.stage.prepared.tau1
  if BookPacking.fits l e.input.point r tau cs then
    some (components l r tau e.stage.prepared.alpha cs)
  else none

/-- Add the independently evaluated setup term, with its own
common-alpha scaling, to obtain the full lifted relation weight. -/
def weight? (p : Profile) (e : Book.Equation) (cs : Array Challenge) : Option F :=
  (components? p e cs).map Components.total

end Cryptix.CertiAkita.BookLift
