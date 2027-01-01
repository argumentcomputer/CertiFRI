import Cryptix.CertiAkita.BookOracleCompression

/-!
# Coefficient-packing weights for the direct fp128_dense profiles

One group, one claim, one chunk and one extension plane give four
terms. The E and quotient terms use the consistency row. The direct
opening uses the scalar row, with the single claim coefficient one.
The Z term contracts all positions in the physical block. Every
computed address is in field elements before removing the low bits.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.BookPacking

open Fp128 (F q)
open BookWire (Profile)
open BookSparse (Challenge)
open BookOracle (Plan plan? sum eq low high digits alphaWindow)


structure Components where
  affine : F
  quotient : F
  direct : F
  z : F
  deriving Repr, DecidableEq

def Components.total (v : Components) := (v.affine + v.quotient) + (v.direct + v.z)

def ringBits (l : Plan) := Nat.log2 l.shape.dimension
def packingBits (l : Plan) := ringBits l - l.level.lowBits
def innerBase (l : Plan) := if l.shape.innerDigits = 8 then 65536 else 8

/-- Each row of E has one opening gadget and one subring coefficient. -/
def eRows (l : Plan) (r : Array F) : Array F :=
  let point := high r l.level.lowBits
  let start := l.zLen / l.width
  Array.ofFn (n := l.shape.blocks) fun b =>
    digits point (start + b.val * l.shape.openDigits) l.shape.openDigits l.level.basis

def challengeAt (alpha : F) (cs : Array Challenge) (i : Nat) : F :=
  match cs[i]? with
  | none => 0
  | some c => BookSum.eval alpha c.row.toList

/-- Affine consistency E. Challenges are in live-block order. -/
def affine (l : Plan) (alpha consistency : F) (r : Array F)
    (cs : Array Challenge) (rows : Array F) : F :=
  consistency * alphaWindow alpha r l.level.lowBits *
    sum l.shape.blocks (fun i => challengeAt alpha cs i * rows.getD i 0)

/-- The quotient for the consistency row is first in the tail. -/
def quotient (l : Plan) (alpha consistency : F) (r : Array F) : F :=
  -(consistency * (alpha^l.width + 1) * alphaWindow alpha r l.level.lowBits *
    digits (high r l.level.lowBits) (l.body/l.width) l.quotientDepth l.level.basis)

/-- Public point order is packing, tail, position, block.
The direct term pairs the tail coordinates with the E coefficients. -/
def direct (l : Plan) (scalarRow : F) (input r rows : Array F) : F :=
  let tail := input.extract (packingBits l) (ringBits l)
  let blocks := high input (ringBits l + l.shape.positionBits)
  scalarRow * eq tail (low r l.level.lowBits) *
    sum l.shape.blocks (fun i => BookRhs.weight blocks i * rows.getD i 0)

/-- One Z row per (position, inner digit, fold digit). -/
def zRows (l : Plan) (input r : Array F) : F :=
  let positions := input.extract (ringBits l) (ringBits l + l.shape.positionBits)
  let point := high r (ringBits l)
  sum (2^l.shape.positionBits) (fun i =>
    BookRhs.weight positions i * sum l.shape.innerDigits (fun j =>
      (Fin.ofNat q (innerBase l))^j *
        digits point ((i*l.shape.innerDigits+j)*l.shape.depth) l.shape.depth l.level.basis))

/-- Unlike E, Z pairs the packing coordinates and applies the
alpha powers to the subring axis above them. -/
def packingZ (l : Plan) (alpha consistency : F) (input r : Array F) : F :=
  let k := packingBits l
  (-(consistency * eq (low input k) (low r k) *
    alphaWindow alpha (high r k) l.level.lowBits * zRows l input r))

def components (l : Plan) (input r tau : Array F) (alpha : F)
    (cs : Array Challenge) : Components :=
  let rows := eRows l r
  let consistency := BookRhs.weight tau 0
  let opening := BookRhs.weight tau l.rhs.scalarRow
  ⟨affine l alpha consistency r cs rows, quotient l alpha consistency r,
   direct l opening input r rows, packingZ l alpha consistency input r⟩

def fits (l : Plan) (input r tau : Array F) (cs : Array Challenge) : Bool :=
  l.level.packing && input.size == l.shape.inputBits && r.size == l.level.rounds &&
  tau.size == l.rhs.rowBits && cs.size == l.shape.blocks &&
  cs.all (fun c => c.row.size == l.width)

def components? (p : Profile) (e : Book.Equation) (cs : Array Challenge) : Option Components := do
  let l ← plan? p e.index
  let input := e.input.point
  let r := e.body.challenges
  let tau := e.stage.prepared.tau1
  if fits l input r tau cs then
    some (components l input r tau e.stage.prepared.alpha cs)
  else none

/-- The two packing levels only. The caller supplies the challenges
decoded from the response tape of this equation. -/
def weight? (p : Profile) (e : Book.Equation) (cs : Array Challenge) : Option F :=
  (components? p e cs).map Components.total

end Cryptix.CertiAkita.BookPacking
