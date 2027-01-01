import CryptixProofs.CertiAkita.DirectTailCheckWeak

/-!
# Evaluating the observed tail column by 256-cell rows

The low equality table is shared by all rows. Each cell is
multiplied by its low weight in the base field, then each row
uses one extension multiplication by its high weight. Omitting
the zero suffix leaves the full multilinear evaluation unchanged.
-/

namespace Cryptix.CertiAkita.Direct.Tail.Check

open QuadField (E F p model)
open Reduction (Pending)
open Reduction.Projection (grid sum scale)

open QuadField (L embed)
open Reduction.Projection (Grid)

def rows (a : Profile) := active a / 256

theorem dimensions (a : Profile) :
    8 ≤ Tail.variables a ∧ rows a * 256 = active a ∧ rows a ≤ 2^(Tail.variables a - 8) := by
  cases a <;> decide +kernel

def rowSum (a : Profile) (u : Array F) (g : Grid) : E :=
  sum (rows a) fun i =>
    (sum 256 fun j => scale (u.getD (i*256+j) 0) g.lo[j]!) * g.hi[i]!

theorem live_indices (a : Profile) (u : Array F) (xs : List E)
    (len : xs.length = Tail.variables a) (size : u.size = active a)
    (i : Fin (rows a)) (j : Fin 256) :
    i.val*256+j.val < u.size ∧ j.val < (grid xs).lo.size ∧ i.val < (grid xs).hi.size := by
  obtain ⟨wide,volume,fit⟩ := dimensions a
  simp only [grid,Product.table_size,List.length_take,List.length_drop,len,Nat.min_eq_left wide]
  exact ⟨by omega,j.isLt,i.isLt.trans_le fit⟩

private theorem trim (u : Array F) (xs : List E) (room : u.size ≤ 2^xs.length) :
    TraceLine.flat u xs =
      ∑ i : Fin u.size, QuadCube.basis (xs.map model) i.val * model (embed (u.getD i.val 0)) := by
  let term := fun i => QuadCube.basis (xs.map model) i * model (embed (u.getD i 0))
  let padding := 2^xs.length - u.size
  have absent : (∑ i ∈ Finset.range padding, term (u.size+i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [term,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega
      : u.size ≤ u.size+i),Option.getD_none,QuadField.model_embed,QuadField.scalar_zero,
      map_zero,mul_zero]
  rw [TraceLine.flat,Fin.sum_univ_eq_sum_range term,Fin.sum_univ_eq_sum_range term,
    show 2^xs.length = u.size + padding from (Nat.add_sub_of_le room).symm,
    Finset.sum_range_add,absent,add_zero]

private theorem index_rows {n m : ℕ} (volume : m*256 = n) (f : ℕ → L) :
    (∑ i : Fin n, f i.val) =
      ∑ i : Fin m, ∑ j : Fin 256, f (i.val*256+j.val) := by
  subst n
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin m × Fin 256 ≃ Fin (m*256)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change f (j.val+256*i.val) = _
  rw [Nat.mul_comm 256,Nat.add_comm]

theorem rowSum_eq (a : Profile) (u : Array F) (xs : List E)
    (len : xs.length = Tail.variables a) (size : u.size = active a) :
    model (rowSum a u (grid xs)) = TraceLine.flat u xs := by
  have room : u.size ≤ 2^xs.length := by rw [size,len]; exact (commit_shape a).2.2.1
  have wide : 8 ≤ xs.length := by rw [len]; exact (dimensions a).1
  rw [trim u xs room,index_rows ((dimensions a).2.1.trans size.symm)
    (fun i => QuadCube.basis (xs.map model) i * model (embed (u.getD i 0))),rowSum,Product.sum_model]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [QuadField.model_mul,Product.sum_model,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have valid := (live_indices a u xs len size i j).1.trans_le room
  rw [← Product.grid_at xs wide valid,Grid.get,show (i.val*256+j.val)%256=j.val by omega,
    show (i.val*256+j.val)/256=i.val by omega,QuadField.model_mul,Product.scale_model]
  exact mul_right_comm _ _ _

end Cryptix.CertiAkita.Direct.Tail.Check
