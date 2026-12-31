import Cryptix.CertiAkita.ShellRow
import CryptixProofs.CertiAkita.ShellFold

/-!
# Packed shell rows and the linear equation at a shallow site

The executable packed convolution and the mathematical fold agree
coefficientwise at the profile's actual dimension. Subtracting
two packed rows that use the same digests yields the homogeneous
equation for their input difference.
-/

noncomputable section
namespace Cryptix.CertiAkita.ShellRow

open Fp128 Fp128.UnitShell
open Cryptix.CertiBlake2b (Digest64)
open Separation
open Separation.Shell (Blocks)

variable {n d : ℕ}

private theorem scalar_sum (k : ℕ) (f : ℕ → F) :
    Ext.scalar (Poly.sum k f) = ∑ i : Fin k, Ext.scalar (f i.val) := by
  induction k with
  | zero => rw [Poly.sum,Finset.univ_eq_empty,Finset.sum_empty];rfl
  | succ k ih =>
    rw [Poly.sum,Fin.sum_univ_castSucc]
    change Ext.scalar (Poly.sum k f) + Ext.scalar (f k) = _
    rw [ih];rfl

theorem pack_vec (c x : Fin n → Poly q d) :
    Shell.vec (pack c x).get = ∑ i, Shell.vec (Poly.mul (c i) (x i)) := by
  funext k
  rw [Shell.vec,pack_correct,Poly.action,Poly.addRows,scalar_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Poly.column,i.isLt,↓reduceDIte,Shell.vec]

theorem diff_nonzero (x y : Fin n → Poly q d) :
    (∃ i, diff x y i ≠ fun _ => 0) ↔ x ≠ y := by
  constructor
  · rintro ⟨i,h⟩ rfl
    exact h (funext fun _ => sub_self _)
  · intro ne
    by_contra! all
    apply ne
    exact funext fun i => funext fun k => sub_eq_zero.mp (congrFun (all i) k)

private theorem vec_injective {a b : Vector F d} :
    Shell.vec a.get = Shell.vec b.get ↔ a = b :=
  ⟨fun eq => Vector.ext fun k hk => congrFun eq ⟨k,hk⟩,fun eq => by rw [eq]⟩

variable (p : Profile) (x y : Blocks p n) (ds : Fin n → Digest64)

theorem fold_vec : Shell.vec (fold p ds x).get = Shell.fold p x ds := by
  rw [fold_eq]
  exact pack_vec _ _

theorem difference :
    Shell.fold p (diff x y) ds =
      Shell.vec (fold p ds x).get - Shell.vec (fold p ds y).get := by
  rw [fold_vec,fold_vec,Shell.fold,Shell.fold,Shell.fold,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : Shell.vec (diff x y i) = Shell.vec (x i) - Shell.vec (y i) := rfl
  rw [Shell.mul,Shell.mul,Shell.mul,eq,Matrix.mulVec_sub]

theorem equation_iff :
    Shell.equation p (diff x y) (fun _ => 0) ds ↔
      fold p ds x = fold p ds y ∧ x ≠ y := by
  have z : Shell.vec (fun _ : Fin p.d => (0 : F)) = 0 := rfl
  rw [Shell.equation,diff_nonzero,difference,z,sub_eq_zero,vec_injective,and_comm]

theorem equation (same : pack (coefficients p ds) x = pack (coefficients p ds) y)
    (ne : x ≠ y) : Shell.equation p (diff x y) (fun _ => 0) ds :=
  (equation_iff p x y ds).mpr ⟨by rw [fold_eq,fold_eq,same],ne⟩

def test (p : Profile) (fits : n ≤ 2^64) (x y : Blocks p n) : Shallow.Test p :=
  ⟨n,fits,diff x y,fun _ => 0⟩

theorem holds_iff (p : Profile) (fits : n ≤ 2^64) (x y : Blocks p n)
    (lanes : Fin (2^64) → Digest64) :
    (test p fits x y).holds lanes ↔
      fold p (lanes ∘ Fin.castLE fits) x = fold p (lanes ∘ Fin.castLE fits) y ∧ x ≠ y :=
  equation_iff p x y _

end Cryptix.CertiAkita.ShellRow
