import CryptixProofs.CertiAkita.DirectFoldEquations

/-!
# Reading the image planes at the evaluation row

A panel is indexed by the high row and the coordinate within a
256-element block. The first projection combines four consecutive
nibbles and translates the result. The second reads one digit per
cell. On each live entry the equations below reduce these sums over
the entire cube to exactly those physical addresses.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open DigitCheck (Shape)
open QuadSuccessor.Radix16.RangeSum (basis_bits)
open Reduction.Projection (scalar ones)

abbrev Panel := ℕ → Fin 256 → L

def panel (g : Grid) : Panel := fun i j => model g.lo[j.val]! * model g.hi[i]!

def compactPanel (s : Shape) (a : Profile) (u : Array F) : Panel :=
  (∑ i : Fin (2^(s.n+2)),
    let xs := corner (s.n+2) i.val
    (model (nibble xs) * cell u i.val) • panel (grid (xs.drop 2))) +
    model (scalar 2184) • panel (ones a)

def plainPanel (s : Shape) (u : Array F) : Panel :=
  ∑ i : Fin (2^(s.n+2)), cell u i.val • panel (grid (corner (s.n+2) i.val))

def signed (u : Array F) (addr : ℕ) :=
  (∑ k : Fin 4, model (scalar (16^k.val)) * cell u (4*addr+k.val)) + model (scalar 2184)

theorem nibble_at (n i : ℕ) :
    model (nibble (corner (n+2) i)) = model (scalar (16^(i%4))) := by
  rw [nibble,sum_model,corner_take i (by omega : 2 ≤ n+2),show 2^2=4 by rfl]
  let j : Fin 4 := ⟨i%4,by omega⟩
  have low (k : Fin 4) :
      model (eqTable (corner 2 (i%4)))[k.val]! = if j = k then 1 else 0 := by
    rw [table_at _ (by rw [corner_size];exact k.isLt),corner_model,basis_bits 2 _ _
      j.isLt k.isLt]
    simp only [j,Fin.ext_iff]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [QuadField.model_mul,low,ite_eq_left rfl,one_mul]
  · intro k _ ne
    rw [QuadField.model_mul,low,ite_eq_right (Ne.symm ne),zero_mul]

theorem panel_corner {n i r : ℕ} (wide : 8 ≤ n) (hi : i < 2^n) (j : Fin 256)
    (fit : r*256+j.val < 2^n) :
    panel (grid (corner n i)) r j = if i = r*256+j.val then 1 else 0 := by
  have eq : panel (grid (corner n i)) r j = model ((grid (corner n i)).get (r*256+j.val)) := by
    rw [Grid.get,QuadField.model_mul,show (r*256+j.val)%256=j.val by omega,
      show (r*256+j.val)/256=r by omega,panel]
  rw [eq,grid_at _ (by rwa [corner_size]) (by rwa [corner_size]),corner_model,
    basis_bits n _ _ hi fit]

theorem panel_ones (a : Profile) (r : ℕ) (j : Fin 256)
    (fit : r < 2^(Reduction.dimension a-8)) : panel (ones a) r j = 1 := by
  simp only [panel,ones]
  rw [getElem!_pos _ _ (by simp),getElem!_pos _ _ (by simpa using fit),
    Array.getElem_replicate,Array.getElem_replicate,QuadField.model_one,one_mul]

theorem plain_at (s : Shape) (u : Array F) (r : ℕ) (j : Fin 256)
    (fit : r*256+j.val < 2^(s.n+2)) :
    plainPanel s u r j = cell u (r*256+j.val) := by
  have wide : 8 ≤ s.n+2 := by have := (shape_facts s).1;omega
  let k : Fin (2^(s.n+2)) := ⟨r*256+j.val,fit⟩
  simp only [plainPanel,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [panel_corner wide k.isLt j fit,ite_eq_left rfl,mul_one]
  · intro i _ ne
    rw [panel_corner wide i.isLt j fit,ite_eq_right (fun eq => ne (Fin.ext eq)),mul_zero]

theorem compact_at (s : Shape) (a : Profile) (u : Array F) (r : ℕ) (j : Fin 256)
    (dims : s.n = Reduction.dimension a) (fit : r*256+j.val < 2^s.n) :
    compactPanel s a u r j = signed u (r*256+j.val) := by
  have wide := (shape_facts s).1
  have short := high_bound wide fit
  rw [show (r*256+j.val)/256=r by omega,dims] at short
  simp only [compactPanel,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    panel_ones _ _ _ short,mul_one,signed]
  congr 1
  rw [← Equiv.sum_comp (Product.rows s),Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  let t : Fin (2^s.n) := ⟨r*256+j.val,fit⟩
  have eq (i : Fin (2^s.n)) :
      panel (grid ((corner (s.n+2) (Product.rows s (i,k)).val).drop 2)) r j =
        if i = t then 1 else 0 := by
    rw [corner_drop _ (by omega : 2 ≤ s.n+2),Nat.add_sub_cancel,show 2^2=4 by rfl,
      rows_at,show (4*i.val+k.val)/4=i.val by omega,panel_corner wide i.isLt j fit]
    simp only [t,Fin.ext_iff]
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · rw [eq,ite_eq_left rfl,mul_one,nibble_at,rows_at,show (4*t.val+k.val)%4=k.val by omega]
  · intro i _ ne
    rw [eq,ite_eq_right ne,mul_zero]

end Cryptix.CertiAkita.Direct.Product.Fold
