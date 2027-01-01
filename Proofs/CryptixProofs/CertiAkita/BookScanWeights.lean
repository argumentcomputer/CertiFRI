import CryptixProofs.CertiAkita.BookScanWeightsPrepare

/-!
# Direct setup scan coefficients over fp128

The A coefficient contracts negative Z digits with powers at the
native A-ring stride. B contracts every active slice against its
logical row. D uses the address immediately above the Z segment.
The formulas retain zero padding on every inactive row and column.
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


def z (p : Plan) (e : Book.Equation) (column : ℕ) : K :=
  -(series p.shape.depth fun digit =>
    (p.level.basis : K)^digit *
      series (ratio p) (fun j =>
        power p e j * address p e ((column * p.shape.depth + digit) * ratio p + j)))

theorem scalar_zColumn (p : Plan) (e : Book.Equation) (column : ℕ) :
    scalar (zColumn p (prepare p e) column) = z p e column := by
  rw [zColumn,scalar_neg,z]
  apply congrArg Neg.neg
  apply scalar_scanSum
  intro digit hd
  dsimp only
  rw [scalar_mul,scalar_gadget _ _ _ hd]
  apply congrArg ((p.level.basis : K)^digit * ·)
  apply scalar_scanSum
  intro j hj
  rw [scalar_mul,scalar_projection _ _ _ hj,scalar_address]

theorem scalar_zCell (p : Plan) (e : Book.Equation) (i : ℕ) :
    scalar (cell (Array.ofFn (n := aColumns p) fun j =>
      zColumn p (prepare p e) j.val) i) =
      if i < aColumns p then z p e i else 0 := by
  split
  · rename_i hi
    rw [cell_ofFn _ _ hi,scalar_zColumn]
  · rename_i late
    rw [cell_out,scalar_zero]
    rw [Array.size_ofFn]
    exact Nat.le_of_not_gt late

theorem scalar_projectionCell (p : Plan) (e : Book.Equation) (i : ℕ) :
    scalar (cell (prepare p e).projection i) =
      if i < ratio p then power p e i else 0 := by
  split
  · exact scalar_projection _ _ _ (by assumption)
  · rename_i late
    rw [cell_out,scalar_zero]
    simp only [prepare,Array.size_ofFn]
    exact Nat.le_of_not_gt late

def a (p : Plan) (e : Book.Equation) (i : ℕ) : K :=
  let r := i / (ratio p * aColumns p)
  if r < p.innerRows then
    let col := i / ratio p % aColumns p
    row e (1+r) * (if col < aColumns p then z p e col else 0) *
      (if i % ratio p < ratio p then power p e (i % ratio p) else 0)
  else 0

theorem scalar_aWeight (p : Plan) (e : Book.Equation) (i : ℕ) :
    scalar (aWeight p (prepare p e)
      (Array.ofFn (n := aColumns p) fun j => zColumn p (prepare p e) j.val) i) = a p e i := by
  unfold aWeight a
  dsimp only
  split
  · rw [scalar_mul,scalar_mul,scalar_rows,scalar_zCell,scalar_projectionCell]
  · exact scalar_zero

theorem a_active {p : Plan} (e : Book.Equation) (i : ℕ) (positive : 0 < ratio p)
    (cols : 0 < aColumns p) (inside : i / (ratio p * aColumns p) < p.innerRows) :
    a p e i = row e (1 + i / (ratio p * aColumns p)) *
      z p e (i / ratio p % aColumns p) * power p e (i % ratio p) := by
  simp only [a,ite_eq_left inside,ite_eq_left (Nat.mod_lt _ cols),
    ite_eq_left (Nat.mod_lt _ positive)]

def part (p : Plan) (e : Book.Equation) (r col slice : ℕ) : K :=
  let lo := startBlock p slice
  let hi := startBlock p (slice+1)
  if col < (hi-lo) * bStride p then
    row e (1+p.innerRows+slice*p.rhs.cmRows+r) *
      address p e ((p.zLen+p.eLen)/p.width + lo*bStride p + col)
  else 0

theorem scalar_sliceTerm (p : Plan) (e : Book.Equation) (r col slice : ℕ) :
    scalar (sliceTerm p (prepare p e) r col slice) = part p e r col slice := by
  unfold sliceTerm part
  dsimp only
  split
  · rw [scalar_mul,scalar_rows,scalar_address]
  · exact scalar_zero

def b (p : Plan) (e : Book.Equation) (i : ℕ) : K :=
  let r := i / bColumns p
  if r < p.rhs.cmRows then series (nSlices p) (part p e r (i % bColumns p)) else 0

theorem scalar_bWeight (p : Plan) (e : Book.Equation) (i : ℕ) :
    scalar (bWeight p (prepare p e) i) = b p e i := by
  unfold bWeight b
  dsimp only
  split
  · apply scalar_scanSum
    intro slice _
    exact scalar_sliceTerm ..
  · exact scalar_zero

def d (p : Plan) (e : Book.Equation) (i : ℕ) : K :=
  if i < dColumns p then
    row e (1+p.innerRows+nSlices p*p.rhs.cmRows) * address p e (p.zLen/p.width+i)
  else 0

theorem scalar_dWeight (p : Plan) (e : Book.Equation) (i : ℕ) :
    scalar (dWeight p (prepare p e) i) = d p e i := by
  unfold dWeight d
  split
  · rw [scalar_mul,scalar_rows,scalar_address]
  · exact scalar_zero

end Cryptix.CertiAkita.BookScan.Model
