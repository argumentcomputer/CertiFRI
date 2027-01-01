import CryptixProofs.CertiAkita.BookLiftShape
import CryptixProofs.CertiAkita.BookPackingModel

/-!
# Lifted T and quotient weights over the verified base field

The ambient challenge is a polynomial composition with X^ratio.
The A-row quotient places the subcolumn inside the digit loop.
The projected commitment instead places it outside that loop.
The remaining B and D rows need a single coefficient lane.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookLift.Model

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSparse (Challenge)
open BookOracle (Plan low high)
open BookOracle.Model (series powers window scalar_series scalar_neg
  scalar_pow scalar_digits scalar_alphaWindow)
open BookSum (K scalar_nat scalar_zero scalar_one scalar_add scalar_mul)
open BookRhs (basis scalar_weight)


def ambient (ratio : ℕ) (a : K) (cs : Array Challenge) (b : ℕ) : K :=
  match cs[b]? with
  | none => 0
  | some c =>
    ((BookSum.polynomial c.row.toList).comp (Polynomial.X^ratio)).eval a

theorem scalar_ambient (ratio : ℕ) (alpha : F) (cs : Array Challenge) (b : ℕ) :
    scalar (BookPacking.challengeAt (alpha^ratio) cs b) = ambient ratio (scalar alpha) cs b := by
  rw [BookPacking.Model.scalar_challenge,scalar_pow]
  unfold BookPacking.Model.challenge ambient
  cases cs[b]? with
  | none => rfl
  | some c => simp only [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]

def tLane (l : Plan) (v : Volumes) (point : Array F) (a : K) (b row : ℕ) : K :=
  series v.ratio (fun j =>
    a^(l.width*j) * powers point
      (v.z+v.e+((b*l.innerRows+row)*v.ratio+j)*l.shape.openDigits)
      l.shape.openDigits l.level.basis)

theorem scalar_tRow (l : Plan) (v : Volumes) (point : Array F) (alpha : F) (b row : ℕ) :
    scalar (tRow l v point (alpha^l.width) b row) = tLane l v point (scalar alpha) b row := by
  simp only [tRow,tLane]
  apply scalar_series
  intro j _
  rw [scalar_mul,scalar_pow,scalar_pow,pow_mul,scalar_digits]

def tTerm (l : Plan) (v : Volumes) (a : K) (point tau : Array F)
    (cs : Array Challenge) : K :=
  series l.shape.blocks (fun b =>
    ambient v.ratio a cs b *
      series l.innerRows (fun i => basis tau (1+i) * tLane l v point a b i))

theorem scalar_structured (l : Plan) (v : Volumes) (alpha : F) (point tau : Array F)
    (cs : Array Challenge) :
    scalar (structured l v alpha point tau cs) = tTerm l v (scalar alpha) point tau cs := by
  simp only [structured,tTerm]
  apply scalar_series
  intro b _
  rw [scalar_mul,scalar_ambient]
  apply congrArg (ambient v.ratio (scalar alpha) cs b * ·)
  apply scalar_series
  intro i _
  rw [scalar_mul,scalar_weight,scalar_tRow]

def aLane (l : Plan) (v : Volumes) (point : Array F) (a : K) (row : ℕ) : K :=
  series l.quotientDepth (fun digit =>
    (l.level.basis : K)^digit *
      series v.ratio (fun j =>
        a^(l.width*j) * basis point (v.aStart + (row*l.quotientDepth+digit)*v.ratio+j)))

theorem scalar_aRow (l : Plan) (v : Volumes) (point : Array F) (alpha : F) (row : ℕ) :
    scalar (aRow l v point (alpha^l.width) row) = aLane l v point (scalar alpha) row := by
  simp only [aRow,aLane]
  apply scalar_series
  intro d _
  rw [scalar_mul,scalar_pow,scalar_nat]
  apply congrArg ((l.level.basis : K)^d * ·)
  apply scalar_series
  intro j _
  rw [scalar_mul,scalar_pow,scalar_pow,pow_mul,scalar_weight]

def aTerm (l : Plan) (v : Volumes) (a : K) (point tau : Array F) : K :=
  -((a^l.shape.dimension+1) *
    series l.innerRows (fun i => basis tau (1+i) * aLane l v point a i))

theorem scalar_inner (l : Plan) (v : Volumes) (alpha : F) (point tau : Array F) :
    scalar (inner l v alpha point tau) = aTerm l v (scalar alpha) point tau := by
  simp only [inner,aTerm,scalar_neg,scalar_mul,scalar_add,scalar_pow,scalar_one]
  apply congrArg (fun x : K => -((scalar alpha^l.shape.dimension+1) * x))
  apply scalar_series
  intro i _
  rw [scalar_mul,scalar_weight,scalar_aRow]

def bTerm (l : Plan) (v : Volumes) (a : K) (point tau : Array F) : K :=
  -((a^l.width+1) * series l.slices (fun i =>
    basis tau (1+l.innerRows+i) *
      powers point (v.bStart+i*l.quotientDepth) l.quotientDepth l.level.basis))

theorem scalar_outer (l : Plan) (v : Volumes) (alpha : F) (point tau : Array F) :
    scalar (outer l v alpha point tau) = bTerm l v (scalar alpha) point tau := by
  simp only [outer,bTerm,scalar_neg,scalar_mul,scalar_add,scalar_pow,scalar_one]
  apply congrArg (fun x : K => -((scalar alpha^l.width+1) * x))
  apply scalar_series
  intro i _
  rw [scalar_mul,scalar_weight,scalar_digits]

def dTerm (l : Plan) (v : Volumes) (a : K) (point tau : Array F) : K :=
  -((a^l.width+1) * basis tau (1+l.innerRows+l.slices) *
    powers point v.dStart l.quotientDepth l.level.basis)

theorem scalar_opening (l : Plan) (v : Volumes) (alpha : F) (point tau : Array F) :
    scalar (opening l v alpha point tau) = dTerm l v (scalar alpha) point tau := by
  simp only [opening,dTerm,scalar_neg,scalar_mul,scalar_add,scalar_pow,scalar_one,
    scalar_weight,scalar_digits]

def total (l : Plan) (r tau : Array F) (a : K) (cs : Array Challenge) : K :=
  let v := volumes l
  let point := high r l.level.lowBits
  window a r l.level.lowBits *
    (tTerm l v a point tau cs +
      (aTerm l v a point tau + bTerm l v a point tau + dTerm l v a point tau))

theorem scalar_total (l : Plan) (r tau : Array F) (alpha : F) (cs : Array Challenge) :
    scalar (components l r tau alpha cs).total = total l r tau (scalar alpha) cs := by
  simp only [Components.total,Components.quotient,components,total,scalar_add,scalar_mul,
    scalar_alphaWindow,scalar_structured,scalar_inner,scalar_outer,scalar_opening]
  rw [← mul_add]

end Cryptix.CertiAkita.BookLift.Model
