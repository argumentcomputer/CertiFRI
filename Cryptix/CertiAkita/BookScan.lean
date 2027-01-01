import Cryptix.CertiAkita.BookSetup
import Cryptix.CertiAkita.BookLift
import Cryptix.CertiAkita.BookReduced

/-!
# Direct public setup contraction

There is a single claim. A, B and D are differently shaped prefix
views of the same pinned matrix. The minimum coefficient ring is 64
or 128 lanes. Its low coordinates act on every matrix column. A
projects the higher lanes of its larger rings with powers of alpha.
B contracts the logical slice rows onto one shared physical matrix.
All offsets below are counted in the common coefficient rings.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.BookScan
open Fp128 (q F)
open BookSetup
open BookOracle (Plan)
open BookWire (Profile)

/-- Boolean equality table with bit zero varying fastest. -/
def expand (v : Array F) (x : F) :=
  (v.map fun a => a * (1-x)) ++ (v.map fun a => a*x)

def eqs (xs : Array F) := xs.foldl expand #[1]

def cell (xs : Array F) (idx : Nat) := xs.getD idx 0

def sum (n : Nat) (f : Nat → F) :=
  (List.range n).foldl (fun a i => a + f i) 0

structure Tables where
  address : Array F
  rows : Array F
  projection : Array F
  gadget : Array F
  kernel : Array F

def prepare (p : Plan) (e : Book.Equation) : Tables :=
  let r := e.body.challenges
  let alpha := e.stage.prepared.alpha
  let width := p.width
  let stride := alpha ^ width
  let proj := Array.ofFn (n := ratio p) fun j => stride ^ j.val
  let gadget := Array.ofFn (n := p.shape.depth) fun j => Fin.ofNat q p.level.basis ^ j.val
  let k := if p.level.packing then
      let common := BookOracle.alphaWindow alpha r p.level.lowBits
      Array.ofFn (n := width) fun j => alpha ^ j.val * common
    else BookReduced.functional e
  ⟨eqs (BookOracle.high r p.level.lowBits),eqs e.stage.prepared.tau1,proj,gadget,k⟩

/-- Negative folded Z digit weights grouped by (position, inner digit).
Each physical A ring spans ratio common rings. -/
def zColumn (p : Plan) (t : Tables) (column : Nat) : F :=
  -(sum p.shape.depth fun digit =>
    let start := (column * p.shape.depth + digit) * ratio p
    cell t.gadget digit *
      sum (ratio p) (fun j => cell t.projection j * cell t.address (start + j)))

def aWeight (p : Plan) (t : Tables) (z : Array F) (i : Nat) : F :=
  let row := i / (ratio p * aColumns p)
  if row < p.innerRows then
    let col := i / ratio p % aColumns p
    cell t.rows (1+row) * cell z col * cell t.projection (i % ratio p)
  else 0

def startBlock (p : Plan) (slice : Nat) := p.shape.blocks * slice / nSlices p

def sliceTerm (p : Plan) (t : Tables) (row col slice : Nat) : F :=
  let lo := startBlock p slice
  let hi := startBlock p (slice+1)
  if col < (hi-lo) * bStride p then
    let source := (p.zLen+p.eLen)/p.width + lo * bStride p + col
    cell t.rows (1+p.innerRows + slice*p.rhs.cmRows + row) * cell t.address source
  else 0

def bWeight (p : Plan) (t : Tables) (i : Nat) : F :=
  let row := i / bColumns p
  if row < p.rhs.cmRows then
    sum (nSlices p) (sliceTerm p t row (i % bColumns p))
  else 0

def dWeight (p : Plan) (t : Tables) (i : Nat) : F :=
  if i < dColumns p then
    cell t.rows (1 + p.innerRows + nSlices p * p.rhs.cmRows) *
      cell t.address (p.zLen/p.width + i)
  else 0

def dot (xs ys : Array F) (start n : Nat) :=
  sum n fun j => cell xs (start+j) * cell ys j

structure Contributions where
  a : F
  b : F
  d : F
  deriving DecidableEq, Repr

def Contributions.total (v : Contributions) := v.a + v.b + v.d

def zero : Contributions := ⟨0,0,0⟩

def add (x y : Contributions) : Contributions := ⟨x.a+y.a,x.b+y.b,x.d+y.d⟩

def contribution (p : Plan) (t : Tables) (z setup : Array F) (i : Nat) : Contributions :=
  let v := dot setup t.kernel (i*p.width) p.width
  ⟨aWeight p t z i * v,bWeight p t i * v,dWeight p t i * v⟩

def scan (p : Plan) (t : Tables) (setup : Array F) : Contributions :=
  let z := Array.ofFn (n := aColumns p) fun j => zColumn p t j.val
  (List.range (need p / p.width)).foldl (fun acc i =>
    add acc (contribution p t z setup i)) zero

def fits (p : Plan) (t : Tables) (setup : Array F) :=
  decide (need p ≤ setup.size ∧ need p % p.width = 0 ∧
    t.kernel.size = p.width ∧ t.projection.size = ratio p ∧
    t.gadget.size = p.shape.depth ∧ p.body ≤ t.address.size * p.width ∧
    1 + p.innerRows + nSlices p * p.rhs.cmRows < t.rows.size)

def scan? (setup : Array F) (p : Plan) (e : Book.Equation) : Option Contributions := do
  let t := prepare p e
  guard (fits p t setup)
  return scan p t setup

def structured? (p : Profile) (e : Book.Equation) (cs : Array BookSparse.Challenge) :=
  if e.index < 2 then BookLift.weight? p e cs else BookReduced.weight? p e cs

/-- Direct levels with no inherited setup or additional claim group. -/
def weights? (p : Profile) (setup : Array F) : BookOracle.Resolve := fun e cs => do
  let plan ← BookOracle.plan? p e.index
  let fixed ← scan? setup plan e
  let structured ← structured? p e cs
  let packing ← if e.index < 2 then (BookPacking.weight? p e cs).map some else some none
  return ⟨fixed.total + structured,packing⟩

end Cryptix.CertiAkita.BookScan
