import CryptixProofs.CertiAkita.DirectFoldPanel

/-!
# Reading registered cells from 1,024-coefficient columns

At a Boolean corner, the low ten coordinates determine the
coefficient and the remaining coordinates the column. Only the
first tape drops two nibble coordinates before this split.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)
open Reduction (Claims Header)

open DigitCheck (Shape shape Ranged)
open QuadField (scalar p)
open QuadSuccessor (balanced sum3 span)

open QuadSuccessor.Radix16.RangeSum (basis_bits)

def limbWeight (xs : List E) (r : ℕ) (k : Fin 1024) :=
  model (eqTable (xs.take 10))[k.val]! * model (eqTable (xs.drop 10))[r]!

theorem limbWeight_at (xs : List E) (r : ℕ) (k : Fin 1024) (len : 10 ≤ xs.length)
    (fit : r*1024+k.val < 2^xs.length) :
    limbWeight xs r k = QuadCube.basis (xs.map model) (r*1024+k.val) := by
  let i := r*1024+k.val
  have cut := QuadCube.basis_append ((xs.take 10).map model) ((xs.drop 10).map model) i
  rw [← List.map_append,List.take_append_drop,List.length_map,List.length_take,
      Nat.min_eq_left len,show 2^10=1024 by rfl,show i/1024=r by dsimp only [i];omega] at cut
  have small : k.val < 2^(xs.take 10).length := by
    rw [List.length_take,Nat.min_eq_left len]
    exact k.isLt
  have large : r < 2^(xs.drop 10).length := by
    rw [← show i/1024=r by dsimp only [i];omega,Nat.div_lt_iff_lt_mul (by decide),
      List.length_drop,show 1024 = 2^10 by rfl,← pow_add,Nat.sub_add_cancel len]
    exact fit
  have low := QuadCube.basis_mod ((xs.take 10).map model) i
  rw [List.length_map,List.length_take,Nat.min_eq_left len,show 2^10=1024 by rfl,
    show i%1024=k.val by dsimp only [i];omega] at low
  rw [limbWeight,table_at _ small,table_at _ large,cut,low]

theorem limbWeight_corner {n i r : ℕ} (wide : 10 ≤ n) (hi : i < 2^n) (k : Fin 1024)
    (fit : r*1024+k.val < 2^n) :
    limbWeight (corner n i) r k = if i = r*1024+k.val then 1 else 0 := by
  rw [limbWeight_at _ _ _ (by rwa [corner_size]) (by rwa [corner_size]),corner_model,
    basis_bits n _ _ hi fit]

def sourceLimb (s : Shape) (u : Array F) (r : ℕ) (k : Fin 1024) :=
  (∑ i : Fin (2^(s.n+2)),
    let xs := corner (s.n+2) i.val
    cell u i.val * model (nibble xs) * limbWeight (xs.drop 2) r k) +
    model (Reduction.Projection.scalar 2184)

def carriedLimb (s : Shape) (u : Array F) (r : ℕ) (k : Fin 1024) :=
  ∑ i : Fin (2^(s.n+2)), cell u i.val * limbWeight (corner (s.n+2) i.val) r k

theorem carriedLimb_at (s : Shape) (u : Array F) (r : ℕ) (k : Fin 1024)
    (fit : r*1024+k.val < 2^(s.n+2)) :
    carriedLimb s u r k = cell u (r*1024+k.val) := by
  have wide : 10 ≤ s.n+2 := by have := (shape_facts s).1;omega
  let t : Fin (2^(s.n+2)) := ⟨r*1024+k.val,fit⟩
  unfold carriedLimb
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · rw [limbWeight_corner wide t.isLt k fit,ite_eq_left rfl,mul_one]
  · intro i _ ne
    rw [limbWeight_corner wide i.isLt k fit,ite_eq_right (fun eq => ne (Fin.ext eq)),mul_zero]

theorem sourceLimb_at (s : Shape) (u : Array F) (r : ℕ) (k : Fin 1024)
    (fit : r*1024+k.val < 2^s.n) : sourceLimb s u r k = signed u (r*1024+k.val) := by
  have wide : 10 ≤ s.n := by
    obtain ⟨e,b⟩ := s
    cases e <;> cases b <;> decide +kernel
  unfold sourceLimb signed
  dsimp only
  congr 1
  rw [← Equiv.sum_comp (Product.rows s),Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let t : Fin (2^s.n) := ⟨r*1024+k.val,fit⟩
  have eq (i : Fin (2^s.n)) :
      limbWeight ((corner (s.n+2) (Product.rows s (i,j)).val).drop 2) r k =
        if i = t then 1 else 0 := by
    rw [corner_drop _ (by omega : 2 ≤ s.n+2),Nat.add_sub_cancel,show 2^2=4 by rfl,
      rows_at,show (4*i.val+j.val)/4=i.val by omega,limbWeight_corner wide i.isLt k fit]
    simp only [t,Fin.ext_iff]
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · rw [eq,ite_eq_left rfl,mul_one,nibble_at,rows_at,show (4*t.val+j.val)%4=j.val by omega,mul_comm]
  · intro i _ ne
    rw [eq,ite_eq_right ne,mul_zero]

end Cryptix.CertiAkita.Direct.Product.Fold
