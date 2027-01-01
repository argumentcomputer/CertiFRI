import CryptixProofs.CertiAkita.BookPackingShape
import CryptixProofs.CertiAkita.BookOracleCompression

/-!
# The four coefficient-packing terms as field contractions

The E term evaluates each sparse challenge as an entire polynomial.
The Q term uses the same coefficient window with the subring modulus.
The other two terms use disjoint parts of the public point, retaining
the packed low coordinates separately from the tail.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookPacking.Model

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSparse (Challenge)
open BookOracle (Plan low high)
open BookOracle.Model (series powers window overlap scalar_series scalar_eq scalar_neg
  scalar_pow scalar_digits scalar_alphaWindow)
open BookSum (K scalar_nat scalar_zero scalar_one scalar_add scalar_mul)
open BookRhs (basis scalar_weight)


def challenge (a : K) (cs : Array Challenge) (i : ℕ) : K :=
  match cs[i]? with
  | none => 0
  | some c => (BookSum.polynomial c.row.toList).eval a

theorem scalar_challenge (alpha : F) (cs : Array Challenge) (i : ℕ) :
    scalar (challengeAt alpha cs i) = challenge (scalar alpha) cs i := by
  unfold challengeAt challenge
  cases cs[i]?
  · exact scalar_zero
  · exact BookSum.evaluate ..

def row (l : Plan) (r : Array F) (i : ℕ) : K :=
  powers (high r l.level.lowBits) (l.zLen/l.width + i*l.shape.openDigits)
    l.shape.openDigits l.level.basis

theorem scalar_row (l : Plan) (r : Array F) (i : ℕ) (hi : i < l.shape.blocks) :
    scalar ((eRows l r).getD i 0) = row l r i := by
  simp only [eRows,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,
    Option.getD_some,row,scalar_digits]

def eTerm (l : Plan) (a consistency : K) (r : Array F) (cs : Array Challenge) : K :=
  consistency * window a r l.level.lowBits *
    series l.shape.blocks (fun i => challenge a cs i * row l r i)

theorem scalar_affine (l : Plan) (alpha consistency : F) (r : Array F)
    (cs : Array Challenge) :
    scalar (affine l alpha consistency r cs (eRows l r)) =
      eTerm l (scalar alpha) (scalar consistency) r cs := by
  simp only [affine,eTerm,scalar_mul,scalar_alphaWindow]
  apply congrArg (scalar consistency * window (scalar alpha) r l.level.lowBits * ·)
  apply scalar_series
  intro i hi
  rw [scalar_mul,scalar_challenge,scalar_row _ _ _ hi]

def qTerm (l : Plan) (a consistency : K) (r : Array F) : K :=
  -(consistency * (a^l.width + 1) * window a r l.level.lowBits *
    powers (high r l.level.lowBits) (l.body/l.width) l.quotientDepth l.level.basis)

theorem scalar_quotient (l : Plan) (alpha consistency : F) (r : Array F) :
    scalar (quotient l alpha consistency r) =
      qTerm l (scalar alpha) (scalar consistency) r := by
  simp only [quotient,qTerm,scalar_neg,scalar_mul,scalar_add,scalar_pow,
    scalar_one,scalar_alphaWindow,scalar_digits]

def openingTerm (l : Plan) (opening : K) (input r : Array F) : K :=
  opening * overlap (input.extract (packingBits l) (ringBits l)) (low r l.level.lowBits) *
    series l.shape.blocks (fun i =>
      basis (high input (ringBits l + l.shape.positionBits)) i * row l r i)

theorem scalar_direct (l : Plan) (opening : F) (input r : Array F) :
    scalar (direct l opening input r (eRows l r)) =
      openingTerm l (scalar opening) input r := by
  simp only [direct,openingTerm,scalar_mul,scalar_eq]
  apply congrArg (scalar opening * overlap (input.extract (packingBits l) (ringBits l))
    (low r l.level.lowBits) * ·)
  apply scalar_series
  intro i hi
  rw [scalar_mul,scalar_weight,scalar_row _ _ _ hi]

def zBlock (l : Plan) (input r : Array F) : K :=
  series (2^l.shape.positionBits) (fun i =>
    basis (input.extract (ringBits l) (ringBits l + l.shape.positionBits)) i *
    series l.shape.innerDigits (fun j => (innerBase l : K)^j *
      powers (high r (ringBits l)) ((i*l.shape.innerDigits+j)*l.shape.depth)
        l.shape.depth l.level.basis))

theorem scalar_zRows (l : Plan) (input r : Array F) :
    scalar (zRows l input r) = zBlock l input r := by
  simp only [zRows,zBlock]
  apply scalar_series
  intro i _
  rw [scalar_mul,scalar_weight]
  apply congrArg (basis (input.extract (ringBits l) (ringBits l + l.shape.positionBits)) i * ·)
  apply scalar_series
  intro j _
  rw [scalar_mul,scalar_pow,scalar_nat,scalar_digits]

def zTerm (l : Plan) (a consistency : K) (input r : Array F) : K :=
  -(consistency * overlap (low input (packingBits l)) (low r (packingBits l)) *
    window a (high r (packingBits l)) l.level.lowBits * zBlock l input r)

theorem scalar_z (l : Plan) (alpha consistency : F) (input r : Array F) :
    scalar (packingZ l alpha consistency input r) =
      zTerm l (scalar alpha) (scalar consistency) input r := by
  simp only [packingZ,zTerm,scalar_neg,scalar_mul,scalar_eq,scalar_alphaWindow,scalar_zRows]

def total (l : Plan) (input r tau : Array F) (a : K) (cs : Array Challenge) : K :=
  (eTerm l a (basis tau 0) r cs + qTerm l a (basis tau 0) r) +
    (openingTerm l (basis tau l.rhs.scalarRow) input r + zTerm l a (basis tau 0) input r)

theorem scalar_total (l : Plan) (input r tau : Array F) (alpha : F) (cs : Array Challenge) :
    scalar (components l input r tau alpha cs).total =
      total l input r tau (scalar alpha) cs := by
  simp only [Components.total,components,total,scalar_add,scalar_affine,scalar_quotient,
    scalar_direct,scalar_z,scalar_weight]

end Cryptix.CertiAkita.BookPacking.Model
