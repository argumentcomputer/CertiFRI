import Cryptix.CertiAkita.ShellProfile
import CryptixProofs.CertiAkita.SeparationNative

/-!
# Signed integer lifts of the executable unit shells

A coefficient in the support lifts to exactly 1 or −1. The sum of
absolute values is the profile weight. Two distinct decoded slots
therefore give a nonzero integer difference with total absolute
value at most twice that weight. This is a statement about the
verifier's actual challenge sampler.
-/

noncomputable section
namespace Cryptix.CertiAkita.Separation

open Fp128 Fp128.UnitShell
open Cryptix.CertiBlake2b (Digest64)

theorem signed_unit {a : F} (valid : UnitShell.allowed a = true) :
    (signed a : ZMod q) = Ext.scalar a ∧
      |signed a| = (if Sparse.isUnit a then 1 else 0) := by
  simp only [UnitShell.allowed,Sparse.isUnit,Bool.or_eq_true,beq_iff_eq] at valid
  rcases valid with rfl | rfl | rfl <;> decide +kernel

private theorem sum_units (xs : List F) (valid : xs.all UnitShell.allowed = true) :
    (xs.map fun a => |signed a|).sum = ((xs.filter Sparse.isUnit).length : ℤ) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at valid
    rw [List.map_cons,List.sum_cons,ih valid.2,(signed_unit valid.1).2]
    cases h : Sparse.isUnit a <;> simp [h,add_comm]

theorem lift_weight {d w : ℕ} {v : Vector F d} (valid : Valid w v) :
    (∑ i : Fin d, |signed (v.get i)|) = (w : ℤ) := by
  have list : List.ofFn v.get = v.toList := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_ofFn,Vector.getElem_toList]
    rfl
  rw [←List.sum_ofFn]
  change (List.ofFn ((fun a => |signed a|) ∘ v.get)).sum = _
  rw [←List.map_ofFn,list,sum_units v.toList valid.2,valid.1]

def lifted (p : Profile) (d : Digest64) : Fin p.d → ℤ :=
  fun i => signed ((draw p d).get i)

theorem lifted_value (p : Profile) (d : Digest64) (i : Fin p.d) :
    (lifted p d i : ZMod q) = Ext.scalar ((draw p d).get i) := by
  apply (signed_unit _).1
  exact List.all_eq_true.mp (draw_valid p d).2 _ (by
    change (draw p d)[i.val] ∈ (draw p d).toList
    rw [←Vector.getElem_toList (xs := draw p d) (i := i.val) (by simp)]
    exact List.getElem_mem ..)

theorem lifted_weight (p : Profile) (d : Digest64) :
    (∑ i, |lifted p d i|) = (p.w : ℤ) := lift_weight (draw_valid p d)

theorem lifted_ne (p : Profile) (d e : Digest64) (different : slot p d ≠ slot p e) :
    lifted p d ≠ lifted p e := by
  intro same
  have vectors : draw p d = draw p e := by
    apply Vector.ext
    intro i hi
    have h := congrArg (fun z : ℤ => (z : ZMod q)) (congrFun same ⟨i,hi⟩)
    rw [lifted_value,lifted_value] at h
    exact h
  apply different
  apply Fin.ext
  rw [←encode_draw,←encode_draw,vectors]

theorem shell_difference_weight (p : Profile) (d e : Digest64)
    (different : slot p d ≠ slot p e) :
    ∃ a : Fin p.d → ℤ, a ≠ 0 ∧ (∑ i, |a i|) ≤ 2 * (p.w : ℤ) ∧
      ∀ i, (a i : ZMod q) = Ext.scalar ((draw p d).get i) - Ext.scalar ((draw p e).get i) := by
  refine ⟨lifted p d - lifted p e,sub_ne_zero.mpr (lifted_ne p d e different),?_,?_⟩
  · refine (Finset.sum_le_sum fun i _ => abs_sub (lifted p d i) (lifted p e i)).trans_eq ?_
    rw [Finset.sum_add_distrib,lifted_weight,lifted_weight,two_mul]
  · intro i
    rw [Pi.sub_apply,Int.cast_sub,lifted_value,lifted_value]

theorem shell_difference (p : Profile) (d e : Digest64)
    (different : slot p d ≠ slot p e) :
    ∃ a : Fin p.d → ℤ, a ≠ 0 ∧ (∑ i, |a i|) ≤ 128 ∧
      ∀ i, (a i : ZMod q) = Ext.scalar ((draw p d).get i) - Ext.scalar ((draw p e).get i) := by
  obtain ⟨a,ne,bound,values⟩ := shell_difference_weight p d e different
  exact ⟨a,ne,bound.trans (by cases p <;> decide),values⟩

end Cryptix.CertiAkita.Separation
