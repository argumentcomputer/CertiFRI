import Cryptix.CertiAkita.BookOracle

/-!
# Reduced Stage 2 structured weights

For a singleton recursive opening at extension degree one, the
three roles share D = 64. There is one subcolumn per native role
and one inner digit per position. Each folded challenge multiplies
the E cell and each of its T rows. Z uses the base opening point
and the negative fold gadget. This is the structured contribution
only. The public setup scan contributes a separate additive term.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.BookReduced

open BookWire (Profile)
open Fp128 (F)
open BookOracle (Plan sum high digits)

def functional (e : Book.Equation) : Array F :=
  BookOracle.kernel false e.stage.prepared.alpha 6 e.body.challenges

theorem functional_size (e : Book.Equation) : (functional e).size = 64 := by
  simp [functional,BookOracle.kernel]

def multiplier (ks : Array F) (c : BookSparse.Challenge) : F :=
  sum 64 (fun i => ks.getD i 0 * c.row.getD i 0)

/-- The E and T digit planes use the same digit count and basis.
The consistency row is zero and the A row addresses begin at one. -/
def cell (p : Plan) (tau lanes : Array F) (block : Nat) : F :=
  let depth := p.shape.openDigits
  let basis := p.level.basis
  let eStart := p.zLen/64
  let tStart := (p.zLen+p.eLen)/64
  BookRhs.weight tau 0 * digits lanes (eStart+block*depth) depth basis +
    sum p.innerRows (fun row => BookRhs.weight tau (1+row) *
      digits lanes (tStart+(block*p.innerRows+row)*depth) depth basis)

/-- Z has negative digit weights because it appears on the other
side of both the consistency and A equations. -/
def response (p : Plan) (input lanes : Array F) : F :=
  let point := input.extract 6 (6+p.shape.positionBits)
  sum (2^p.shape.positionBits) fun i =>
    BookRhs.weight point i * digits lanes (i*p.shape.depth) p.shape.depth p.level.basis

def evaluate (p : Plan) (e : Book.Equation) (cs : Array BookSparse.Challenge) : F :=
  let ks := functional e
  let tau := e.stage.prepared.tau1
  let lanes := high e.body.challenges 6
  let et := (cs.toList.zipIdx.map fun pair =>
    multiplier ks pair.1 * cell p tau lanes pair.2).sum
  et - BookRhs.weight tau 0 * ks.getD 0 0 * response p e.input.point lanes

def weight? (profile : Profile) (e : Book.Equation) (cs : Array BookSparse.Challenge) :
    Option F := do
  let (p,rows) ← BookOracle.context? profile e
  guard (!p.level.packing && rows == cs)
  return evaluate p e rows

end Cryptix.CertiAkita.BookReduced
