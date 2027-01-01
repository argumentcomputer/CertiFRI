import CryptixProofs.CertiAkita.BookScanWeightsTable
import CryptixProofs.CertiAkita.BookReduced

/-!
# Prepared setup tables over fp128

The low-coordinate functional is a lifted power window at packing
levels, and the negacyclic coefficient functional at trace levels.
The high-coordinate address and row tables are Boolean equality
weights, extended by zero to all natural indices.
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


theorem scalar_scanSum (n : ℕ) (f : ℕ → F) (g : ℕ → K)
    (h : ∀ i, i < n → scalar (f i) = g i) : scalar (sum n f) = series n g := by
  have same : sum n f = BookOracle.sum n f := by
    rw [sum,BookOracle.sum,List.sum_eq_foldl,List.foldl_map]
  rw [same]
  exact BookOracle.Model.scalar_series n f g h

theorem cell_ofFn {n : ℕ} (f : Fin n → F) (i : ℕ) (hi : i < n) :
    cell (Array.ofFn f) i = f ⟨i,hi⟩ := by
  simp only [cell,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,Option.getD_some]

theorem cell_out {xs : Array F} {i : ℕ} (h : xs.size ≤ i) : cell xs i = 0 := by
  rw [cell,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none h,Option.getD_none]

def address (p : Plan) (e : Book.Equation) (i : ℕ) :=
  table (high e.body.challenges p.level.lowBits) i

def row (e : Book.Equation) (i : ℕ) := table e.stage.prepared.tau1 i

def power (p : Plan) (e : Book.Equation) (i : ℕ) : K :=
  scalar e.stage.prepared.alpha ^ (p.width * i)

def kernel (p : Plan) (e : Book.Equation) (i : ℕ) : K :=
  if p.level.packing then
    if i < p.width then
      scalar e.stage.prepared.alpha ^ i *
        window (scalar e.stage.prepared.alpha) e.body.challenges p.level.lowBits
    else 0
  else if i < 64 then BookReduced.Model.lane e i else 0

theorem scalar_address (p : Plan) (e : Book.Equation) (i : ℕ) :
    scalar (cell (prepare p e).address i) = address p e i :=
  scalar_table (high e.body.challenges p.level.lowBits) i

theorem scalar_rows (p : Plan) (e : Book.Equation) (i : ℕ) :
    scalar (cell (prepare p e).rows i) = row e i :=
  scalar_table e.stage.prepared.tau1 i

theorem scalar_projection (p : Plan) (e : Book.Equation) (i : ℕ) (hi : i < ratio p) :
    scalar (cell (prepare p e).projection i) = power p e i := by
  simp only [prepare,power]
  rw [cell_ofFn _ _ hi,scalar_pow,scalar_pow,pow_mul]

theorem scalar_gadget (p : Plan) (e : Book.Equation) (i : ℕ) (hi : i < p.shape.depth) :
    scalar (cell (prepare p e).gadget i) = (p.level.basis : K)^i := by
  simp only [prepare]
  rw [cell_ofFn _ _ hi,scalar_pow,BookSum.scalar_nat]

theorem scalar_kernel (p : Plan) (e : Book.Equation) (i : ℕ) :
    scalar (cell (prepare p e).kernel i) = kernel p e i := by
  by_cases packing : p.level.packing = true
  · simp only [prepare,kernel,packing,↓reduceIte]
    split
    · rename_i hi
      rw [cell_ofFn _ _ hi,scalar_mul,scalar_pow,scalar_alphaWindow]
    · rename_i outside
      rw [cell_out,scalar_zero]
      rw [Array.size_ofFn]
      exact Nat.le_of_not_gt outside
  · simp only [prepare,kernel,ite_eq_right packing]
    split
    · rename_i hi
      exact BookReduced.Model.scalar_functional e i hi
    · rename_i outside
      rw [cell_out,scalar_zero]
      rw [BookReduced.functional_size]
      exact Nat.le_of_not_gt outside

end Cryptix.CertiAkita.BookScan.Model
