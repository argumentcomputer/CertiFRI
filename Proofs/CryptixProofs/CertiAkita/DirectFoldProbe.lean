import CryptixProofs.CertiAkita.DirectFoldPick

/-!
# Existence of unbatching maps on the actual quadratic field

A polynomial of degree at most 1,888 is determined by its values
on the physical field. A linear left inverse to this evaluation
map reads the coefficient at each of the 1,889 response positions.
Only the values on this subspace are used.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Polynomial (C X)

abbrev Index := Fin 1889

def monomials : (Index → L) →ₗ[L] (E → L) where
  toFun c a := ∑ i, c i * model a ^ i.val
  map_add' c d := by
    funext a
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' r c := by
    funext a
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,RingHom.id_apply,Finset.mul_sum]

def polynomial (c : Index → L) : Polynomial L :=
  ∑ i, C (c i) * X^i.val

theorem coeff (c : Index → L) (i : Index) : (polynomial c).coeff i.val = c i := by
  simp [polynomial,Fin.val_inj]

theorem degree (c : Index → L) : (polynomial c).natDegree ≤ 1888 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem eval (c : Index → L) (a : E) :
    (polynomial c).eval (model a) = monomials c a := by
  simp only [polynomial,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,monomials,LinearMap.coe_mk,AddHom.coe_mk]

theorem faithful : LinearMap.ker monomials = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro c zero
  have size : 1888 < Fintype.card E := by
    rw [Fintype.card_congr QuadField.equiv,QuadField.card]
    decide
  have h := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (polynomial c) QuadField.model_injective (fun a => by rw [eval,zero];rfl)
    ((degree c).trans_lt size)
  funext i
  rw [← coeff c i,h,Polynomial.coeff_zero]
  rfl

def combine (w : ℕ → L) : (Index → L) →ₗ[L] L where
  toFun c := ∑ i, c i * w i.val
  map_add' c d := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,RingHom.id_apply,Finset.mul_sum]

def spike (i : ℕ) (k : ℕ) : L := if k = i then 1 else 0

theorem available (w : ℕ → L) : Nonempty (Probe w) := by
  obtain ⟨inv,left⟩ := monomials.exists_leftInverse_of_injective faithful
  refine ⟨⟨(combine w).comp inv,?_⟩⟩
  intro j hj
  let i : Index := ⟨j,hj⟩
  let c : Index → L := fun k => spike i.val k.val
  have e : (fun a => model a ^ j) = monomials c := by
    funext a
    simp [monomials,c,spike,Fin.val_inj]
    rfl
  have retract : inv (monomials c) = c := by
    rw [← LinearMap.comp_apply,left,LinearMap.id_apply]
  rw [e,LinearMap.comp_apply,retract]
  simp [combine,c,spike,Fin.val_inj]
  rfl

end Cryptix.CertiAkita.Direct.Product.Fold
