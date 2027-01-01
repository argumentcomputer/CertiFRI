import Cryptix.CertiAkita.BookOracleTensor

/-!
# Pinned Stage 2 layouts

In the singleton profiles each nonterminal level has one contiguous
Z/E/T segment. The first two levels add ordinary quotient digits,
then F/H compression. Later compressed levels use reduced evaluation.
The last levels use raw payloads with a direct physical L2 check.
The segment sizes below are scalar counts, including any final alignment.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.BookOracle

open BookWire (Profile)

structure Shape where
  inputBits : Nat
  positionBits : Nat
  blocks : Nat
  dimension : Nat
  innerDigits : Nat
  depth : Nat
  openDigits : Nat
  fields : Nat
  deriving DecidableEq, Repr

def shapes : Profile → Array Shape
  | .nv32 => #[
    ⟨32,11,2048,1024,8,9,43,252616064⟩,
    ⟨28,11,241,512,1,4,43,10299008⟩,
    ⟨24,12,40,64,1,4,43,1843712⟩,
    ⟨21,10,29,64,1,4,43,765568⟩,
    ⟨20,10,12,64,1,2,26,275456⟩,
    ⟨19,9,9,64,1,2,22,128896⟩,
    ⟨17,9,4,64,1,2,22,93696⟩]
  | .nv30 => #[
    ⟨30,10,1024,1024,8,9,43,126393728⟩,
    ⟨27,12,242,128,1,4,43,6845376⟩,
    ⟨23,11,53,64,1,4,43,1569856⟩,
    ⟨21,10,24,64,1,4,43,683008⟩,
    ⟨20,10,11,64,1,2,26,265472⟩,
    ⟨19,9,9,64,1,2,22,128896⟩,
    ⟨17,9,4,64,1,2,22,93696⟩]
  | .nv28 => #[
    ⟨28,9,512,1024,8,9,43,61859776⟩,
    ⟨26,12,118,128,1,4,43,4434752⟩,
    ⟨23,11,34,64,1,4,43,1203840⟩,
    ⟨21,10,19,64,1,2,26,289152⟩,
    ⟨19,9,9,64,1,2,22,128896⟩,
    ⟨17,9,4,64,1,2,22,93696⟩]

structure Plan where
  shape : Shape
  level : BookSum.Level
  rhs : BookRhs.Layout
  deriving DecidableEq

def plan? (p : Profile) (i : Nat) : Option Plan := do
  let s ← (shapes p)[i]?
  let l ← (BookSum.levels p.nv)[i]?
  let r ← (BookRhs.layouts p)[i]?
  return ⟨s,l,r⟩

def Plan.innerRows (p : Plan) : Nat :=
  match p.rhs with
  | .compressed rows _ => rows
  | _ => 4

def Plan.slices (p : Plan) : Nat :=
  match p.rhs with
  | .compressed _ slices => slices
  | _ => 0

def Plan.width (p : Plan) := 2^p.level.lowBits

def Plan.zLen (p : Plan) :=
  (2^p.shape.positionBits) * p.shape.innerDigits * p.shape.depth * p.shape.dimension

def Plan.eLen (p : Plan) := p.shape.blocks * p.shape.openDigits * p.width

def Plan.tLen (p : Plan) :=
  p.shape.blocks * p.innerRows * p.shape.openDigits * p.shape.dimension

def Plan.body (p : Plan) := p.zLen + p.eLen + p.tLen

/-- Only the two packing levels use the quotient mode. Their basis is
eight, with ceil(128/3) = 43 digits. -/
def Plan.quotientDepth (p : Plan) := if p.level.packing then 43 else 0

def Plan.firstStart (p : Plan) :=
  p.body + p.quotientDepth * (p.innerRows * p.shape.dimension + (p.slices+2)*p.width)

def Plan.firstLen (p : Plan) := (p.slices+1)*p.width*128

def Plan.secondStart (p : Plan) :=
  p.firstStart + p.firstLen + 2*32*p.quotientDepth

def Plan.live (p : Plan) :=
  if p.slices = 0 then p.body
  else
    let last := p.secondStart + 2*32*128 + 2*16*p.quotientDepth
    ((last+p.width-1)/p.width)*p.width

/-- The source rows produce the negative-binary digits, beginning
with bit zero. The map row reads these digits. Its quotient digits,
if any, follow the layer's pair of F and H spans. -/
structure Span where
  start : Nat
  bits : Nat
  row : Nat
  sourceBits : Nat
  sourceRows : Nat
  sourceRow : Nat
  quotient : Nat
  deriving Repr, DecidableEq

def Span.len (s : Span) : Nat := s.sourceRows * 2^s.sourceBits * 128

def Plan.spans (p : Plan) : List Span :=
  match p.rhs with
  | .compressed a slices =>
    let b := 1+a
    let d := b+slices
    let f := d+1
    let h := f+1
    let q₁ := p.firstStart+p.firstLen
    let q₂ := p.secondStart+2*32*128
    [⟨p.firstStart,5,f,p.level.lowBits,slices,b,q₁⟩,
     ⟨p.firstStart+slices*p.width*128,5,h,p.level.lowBits,1,d,q₁+32*p.quotientDepth⟩,
     ⟨p.secondStart,4,f+2,5,1,f,q₂⟩,
     ⟨p.secondStart+32*128,4,h+2,5,1,h,q₂+16*p.quotientDepth⟩]
  | _ => []

def Span.fits (p : Plan) (s : Span) : Bool := decide (
  s.start % 2^s.sourceBits = 0 ∧ s.bits ≤ s.sourceBits ∧
  s.len ≤ 65536 ∧ s.start + s.len ≤ p.shape.fields ∧
  s.quotient % 2^s.bits = 0 ∧ s.quotient + p.quotientDepth * 2^s.bits ≤ p.shape.fields ∧
  s.row < p.rhs.scalarRow ∧ s.sourceRow + s.sourceRows ≤ s.row)

def Plan.valid (p : Plan) : Bool :=
  decide (p.live = p.shape.fields ∧ p.live ≤ 2^p.level.rounds ∧
    2^(p.level.rounds-1) < p.live ∧
    (p.level.packing = false → p.shape.dimension = 64 ∧ p.shape.innerDigits = 1 ∧
      p.level.lowBits = 6 ∧ 6+p.shape.positionBits ≤ p.shape.inputBits ∧
      p.shape.blocks ≤ 2^(p.shape.inputBits-(6+p.shape.positionBits)))) &&
    p.spans.all (Span.fits p)

theorem shape_count (p : Profile) :
    (shapes p).size = (BookSum.levels p.nv).size ∧
      (shapes p).size = (BookRhs.layouts p).size := by
  cases p <;> decide +kernel

theorem shapes_valid (p : Profile) :
    (List.range (shapes p).size).all (fun i =>
      match plan? p i with
      | none => false
      | some v => v.valid) = true := by
  cases p <;> decide +kernel

end Cryptix.CertiAkita.BookOracle
