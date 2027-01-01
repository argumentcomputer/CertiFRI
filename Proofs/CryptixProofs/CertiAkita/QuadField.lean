import CryptixProofs.CertiAkita.QuadPrime
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Model of the 32-byte extension coordinates used in the ring bridge

Both operations and conversion are specialized to the modulus and
polynomial selected by Jolt's Ext2<Prime128Offset275> implementation.
-/

namespace Cryptix.CertiAkita.QuadField

abbrev L := QuadraticAlgebra K 2 0

theorem field : IsField L := Field.toIsField L
theorem rank : Module.finrank K L = 2 := QuadraticAlgebra.finrank_eq_two _ _

def scalar (x : F) : K := x
def model (x : E) : L := ⟨scalar x.re,scalar x.im⟩

def equiv : E ≃ L where
  toFun := model
  invFun z := ⟨z.re,z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem model_injective : Function.Injective model := equiv.injective
theorem model_surjective : Function.Surjective model := equiv.surjective
theorem scalar_injective : Function.Injective scalar := fun _ _ h => h

noncomputable instance finiteL : Fintype L :=
  Fintype.ofEquiv (K × K) (QuadraticAlgebra.equivProd 2 0).symm

noncomputable instance finiteE : Fintype E := Fintype.ofEquiv L equiv.symm

private theorem size_of {U V : Type} [Fintype U] [Fintype V] {n : ℕ}
    (e : U ≃ V × V) (h : Fintype.card V = n) : Fintype.card U = n^2 := by
  rw [Fintype.card_congr e,Fintype.card_prod,h,sq]

theorem card : Fintype.card L = p^2 :=
  size_of (U := L) (V := K) (n := p) (QuadraticAlgebra.equivProd 2 0) (ZMod.card p)

@[simp] theorem scalar_zero : scalar 0 = 0 := rfl
@[simp] theorem scalar_one : scalar 1 = 1 := rfl
@[simp] theorem scalar_two : scalar 2 = 2 := rfl
@[simp] theorem scalar_add (x y : F) : scalar (x+y) = scalar x + scalar y := rfl
@[simp] theorem scalar_mul (x y : F) : scalar (x*y) = scalar x * scalar y := rfl
@[simp] theorem scalar_sub (x y : F) : scalar (x-y) = scalar x - scalar y := rfl
@[simp] theorem scalar_neg (x : F) : scalar (-x) = -scalar x := rfl
@[simp] theorem scalar_nat (n : ℕ) : scalar (Fin.ofNat p n) = (n : K) := rfl

@[simp] theorem scalar_half : scalar half = (2 : K)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← scalar_two,← scalar_mul,twice_half,scalar_one]

@[simp] theorem model_zero : model 0 = 0 := rfl
@[simp] theorem model_one : model 1 = 1 := rfl
@[simp] theorem model_u : model u = QuadraticAlgebra.omega := rfl
@[simp] theorem model_embed (x : F) : model (embed x) = algebraMap K L (scalar x) := rfl
@[simp] theorem model_add (x y : E) : model (x+y) = model x + model y := rfl
@[simp] theorem model_neg (x : E) : model (-x) = -model x := rfl
@[simp] theorem model_sub (x y : E) : model (x-y) = model x - model y := rfl
@[simp] theorem model_mul (x y : E) : model (x*y) = model x * model y := by
  apply QuadraticAlgebra.ext
  · rfl
  · rw [QuadraticAlgebra.im_mul,zero_mul,zero_mul,add_zero]
    rfl

@[simp] theorem model_conj (x : E) : model x.conj = star (model x) := by
  apply QuadraticAlgebra.ext
  · rw [QuadraticAlgebra.re_star,zero_mul,add_zero]
    rfl
  · rfl

@[simp] theorem model_norm (x : E) :
    scalar x.norm = QuadraticAlgebra.norm (model x) := by
  rw [QuadraticAlgebra.norm_def,zero_mul,zero_mul,add_zero]
  rfl

private theorem inv_base (a : K) : a^(p-2) = a⁻¹ := by
  by_cases h : a = 0
  · rw [h,zero_pow (by decide : p-2 ≠ 0),inv_zero]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ,show p-2+1 = p-1 by decide]
  exact ZMod.pow_card_sub_one_eq_one h

@[simp] theorem model_inv (x : E) : model (x⁻¹) = (model x)⁻¹ := by
  rw [QuadraticAlgebra.inv_def,← model_norm,← model_conj,← inv_base]
  rfl

theorem nonzero_inv (x : E) (live : x ≠ 0) : x * x⁻¹ = 1 := by
  have ok : model x ≠ 0 := fun h => live (model_injective (h.trans model_zero.symm))
  exact model_injective (by rw [model_mul,model_inv,model_one,mul_inv_cancel₀ ok])

end Cryptix.CertiAkita.QuadField
