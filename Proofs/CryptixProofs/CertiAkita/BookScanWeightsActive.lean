import CryptixProofs.CertiAkita.BookScanWeights
import CryptixProofs.CertiAkita.BookScanWeightsCoverage

/-!
# Equality-polynomial formulas for active setup columns

The selected plan and successful size check suffice to remove all
out-of-range defaults. The only remaining zero terms are inactive
matrix rows or the explicit padding of a logical B slice.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookScan.Model

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_mul scalar_zero scalar_add scalar_one scalar_sub)
open BookRhs (basis)
open BookSetup (ratio aColumns bColumns bStride dColumns nSlices)
open BookOracle (Plan high)
open BookOracle.Model (series window scalar_alphaWindow scalar_pow scalar_neg)


private theorem terms {n : ℕ} {f g : ℕ → K} (h : ∀ i, i < n → f i = g i) :
    series n f = series n g :=
  congrArg List.sum (List.map_congr_left fun i hi => h i (List.mem_range.mp hi))

def zBasis (p : Plan) (e : Book.Equation) (column : ℕ) : K :=
  -(series p.shape.depth fun digit =>
    (p.level.basis : K)^digit *
      series (ratio p) (fun j => power p e j *
        basis (high e.body.challenges p.level.lowBits)
          ((column * p.shape.depth + digit) * ratio p + j)))

def sliceBasis (p : Plan) (e : Book.Equation) (r col s : ℕ) : K :=
  if col < (startBlock p (s+1)-startBlock p s) * bStride p then
    basis e.stage.prepared.tau1 (1+p.innerRows+s*p.rhs.cmRows+r) *
      basis (high e.body.challenges p.level.lowBits)
        ((p.zLen+p.eLen)/p.width + startBlock p s*bStride p + col)
  else 0

variable {p : Plan} {e : Book.Equation} {setup : Array F} {i j col : ℕ}

theorem Covered.kernel_basis (h : Covered p e setup) (hj : j < p.width) :
    kernel p e j =
      if p.level.packing then
        scalar e.stage.prepared.alpha ^ j *
          window (scalar e.stage.prepared.alpha) e.body.challenges p.level.lowBits
      else BookReduced.Model.lane e j := by
  unfold kernel
  split
  · rfl
  · rename_i reduced
    have size := h.kernel_size
    simp only [prepare,ite_eq_right reduced,BookReduced.functional_size] at size
    rw [ite_eq_left (hj.trans_eq size.symm)]

theorem Covered.z_basis (h : Covered p e setup) (hc : col < aColumns p) :
    z p e col = zBasis p e col := by
  unfold z zBasis
  apply congrArg Neg.neg
  apply terms
  intro digit hd
  apply congrArg ((p.level.basis : K)^digit * ·)
  apply terms
  intro lane hl
  rw [address,table,ite_eq_left (h.z_bound hc hd hl).2]

theorem Covered.a_basis (h : Covered p e setup) (hi : i / (ratio p * aColumns p) < p.innerRows) :
    a p e i = basis e.stage.prepared.tau1 (1+i/(ratio p * aColumns p)) *
      zBasis p e (i / ratio p % aColumns p) * power p e (i % ratio p) := by
  obtain ⟨colBound,_,rowBound⟩ := h.a_bound hi
  rw [a_active _ _ h.shape.1.1 h.shape.1.2.1 hi,row,table,ite_eq_left rowBound,
    h.z_basis colBound]

theorem Covered.b_basis (h : Covered p e setup) (hi : i / bColumns p < p.rhs.cmRows) :
    b p e i = series (nSlices p) (sliceBasis p e (i / bColumns p) (i % bColumns p)) := by
  simp only [b,ite_eq_left hi]
  apply terms
  intro s hs
  simp only [part,sliceBasis]
  split
  · rename_i live
    rw [row,table,ite_eq_left (h.b_bound hi hs),address,table,
      ite_eq_left (h.t_bound hs live).2.2]
  · rfl

theorem Covered.d_basis (h : Covered p e setup) (hi : i < dColumns p) :
    d p e i =
      basis e.stage.prepared.tau1 (1+p.innerRows+nSlices p*p.rhs.cmRows) *
      basis (high e.body.challenges p.level.lowBits) (p.zLen/p.width+i) := by
  rw [d,ite_eq_left hi,row,table,ite_eq_left h.rows,address,table,ite_eq_left (h.e_bound hi).2]

end Cryptix.CertiAkita.BookScan.Model
