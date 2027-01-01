import CryptixProofs.CertiAkita.DirectProductAgree

/-!
# The four signed lanes of the registered column

The dot product is over the full padded product cube, partitioned
here into quadruples in the same order as the public digit proof.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product

open QuadField (E F K L model)
open QuadCube (basis)
open Reduction (Claims)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot)
open Polynomial (C X)

open DigitCheck (Shape lanes Opened)
open QuadSuccessor.Radix16.RangeSum (bits bits_size basis_bits chi chi_bits)
open QuadSuccessor.Nibble (value)
open QuadField (scalar)

def cell (u : Array F) (i : ℕ) : L := algebraMap K L (scalar (u.getD i 0))

def weighted (s : Shape) (u : Array F) (f : List E → E) : L :=
  ∑ i : Fin (2^(s.n+2)), model (f (corner (s.n+2) i.val)) * cell u i.val

def readout (s : Shape) (u : Array F) (c : Claims) (j : Fin 5) :=
  value (lanes s u) j (c.point.map model)

theorem main_at (s : Shape) (u : Array F) (c : Claims) (j : Fin 4) :
    readout s u c j.succ =
      ∑ i : Fin (2^s.n), (if i.val < s.rows then basis (c.point.map model) i.val else 0) *
        cell u (4*i.val+j.val) := by
  unfold readout value
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val < s.rows
  · simp only [lanes,h,ite_true,Fin.cases_succ,cell]
  · simp [lanes,h]

def rows (s : Shape) : Fin (2^s.n) × Fin 4 ≃ Fin (2^(s.n+2)) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 s.n 2).symm)

theorem rows_at (s : Shape) (i : Fin (2^s.n)) (j : Fin 4) :
    (rows s (i,j)).val = 4*i.val + j.val := Nat.add_comm _ _

def mainWeight (count : ℕ) (a : E) (c : Claims) (xs : List E) :=
  laneWeight (bank a) xs * agree xs c.point count

theorem main_eq (s : Shape) (u : Array F) (c : Claims) (hc : c.point.length = s.n) (a : E) :
    weighted s u (mainWeight s.rows a c) =
      ∑ j : Fin 4, model a ^ (1890+j.val) * readout s u c j.succ := by
  unfold weighted
  rw [← Equiv.sum_comp (rows s),Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [main_at,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have lt := (rows s (i,j)).isLt
  have room := s.fits.1
  obtain ⟨wide,full⟩ := shape_facts s
  have div : (rows s (i,j)).val / 4 = i.val := by rw [rows_at];omega
  have rem : (rows s (i,j)).val % 4 = j.val := by rw [rows_at];omega
  rw [mainWeight,QuadField.model_mul,lane_at,
    agree_at wide (by omega : s.rows ≤ 2^s.n) full c.point hc _ lt,div,rem,rows_at,mul_assoc]

theorem binary_at (s : Shape) (u : Array F) (len : u.size = s.active) (c : Claims) :
    readout s u c 0 = ∑ i : Fin 73728, basis (c.point.map model) (s.rows+i.val) *
      cell u (4*s.rows+i.val) := by
  let f : ℕ → L := fun i => if i < s.rows then 0 else
    basis (c.point.map model) i * cell u (3*s.rows+i)
  have expand : readout s u c 0 = ∑ i ∈ Finset.range (2^s.n), f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    unfold readout value
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val < s.rows
    · simp [lanes,h,f]
    · simp only [lanes,h,ite_false,Fin.cases_zero,cell,f]
  let k := 2^s.n-(s.rows+73728)
  have room := s.fits.1
  have before : (∑ i ∈ Finset.range s.rows, f i) = 0 :=
    Finset.sum_eq_zero fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  have after : (∑ i ∈ Finset.range k, f (s.rows+73728+i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold f cell
    unfold Shape.active at len
    rw [ite_eq_right (by omega),Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega),
      Option.getD_none,QuadField.scalar_zero,map_zero,mul_zero]
  rw [expand,show 2^s.n=s.rows+73728+k by unfold k;omega,
    Finset.sum_range_add,after,add_zero,Finset.sum_range_add,before,zero_add,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  rw [ite_eq_right (by omega),show 3*s.rows+(s.rows+i.val)=4*s.rows+i.val by omega]

end Cryptix.CertiAkita.Direct.Product
