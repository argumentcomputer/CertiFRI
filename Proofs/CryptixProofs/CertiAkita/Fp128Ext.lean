import Cryptix.CertiAkita.Fp128Ext
import CryptixProofs.CertiAkita.Fp128Prime
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# The fp128 quadratic challenge field

Euler's criterion and the pinned prime certificate establish the
field structure on the quadratic algebra with relation `u² = 7`.
The equivalence below uses precisely the two canonical coordinates
of the executable arithmetic.
-/

namespace Cryptix.CertiAkita.Fp128.Ext

instance primeFact : Fact (Nat.Prime q) := ⟨q_prime⟩

/-- The same public generator used in the Lucas certificate has
nontrivial Euler character. The modular power is kernel-reduced. -/
theorem seven_not_square : ¬ IsSquare (7 : ZMod q) := by
  have h : ((7 : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    decide +kernel
  have hs : ¬ IsSquare ((7 : ℕ) : ZMod q) := by
    rw [ZMod.euler_criterion q h, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod q),
      ZMod.natCast_eq_natCast_iff', ← Mathlib.Tactic.Primality.powMod_def]
    decide +kernel
  exact_mod_cast hs

instance nonsquareFact : Fact (¬ IsSquare (7 : ZMod q)) := ⟨seven_not_square⟩

abbrev K := QuadraticAlgebra (ZMod q) 7 0

theorem isField : IsField K := Field.toIsField K

theorem finrank : Module.finrank (ZMod q) K = 2 := QuadraticAlgebra.finrank_eq_two _ _

/-- The fp128 residue is already the canonical representative in `ZMod q`. -/
def scalar (a : F) : ZMod q := a

def toK (x : Ext) : K := ⟨x.re, x.im⟩

def equiv : Ext ≃ K where
  toFun := toK
  invFun x := ⟨x.re, x.im⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem toK_injective : Function.Injective toK := equiv.injective
theorem toK_surjective : Function.Surjective toK := equiv.surjective

noncomputable instance modelFintype : Fintype K :=
  Fintype.ofEquiv (ZMod q × ZMod q) (QuadraticAlgebra.equivProd 7 0).symm

noncomputable instance : Fintype Ext := Fintype.ofEquiv K equiv.symm

theorem card_K : Fintype.card K = q^2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd 7 0), Fintype.card_prod, ZMod.card, sq]

theorem card : Fintype.card Ext = q^2 := (Fintype.card_congr equiv).trans card_K

@[simp] theorem toK_zero : toK 0 = 0 := rfl
@[simp] theorem toK_one : toK 1 = 1 := rfl
@[simp] theorem toK_u : toK u = QuadraticAlgebra.omega := rfl
@[simp] theorem toK_embed (a : F) : toK (embed a) = algebraMap (ZMod q) K (scalar a) := rfl
@[simp] theorem toK_add (x y : Ext) : toK (x + y) = toK x + toK y := rfl
@[simp] theorem toK_sub (x y : Ext) : toK (x - y) = toK x - toK y := rfl
@[simp] theorem toK_neg (x : Ext) : toK (-x) = -toK x := rfl

@[simp] theorem toK_mul (x y : Ext) : toK (x * y) = toK x * toK y := by
  apply QuadraticAlgebra.ext
  · rfl
  · rw [QuadraticAlgebra.im_mul, zero_mul, zero_mul, add_zero]
    rfl

@[simp] theorem toK_conj (x : Ext) : toK x.conj = star (toK x) := by
  apply QuadraticAlgebra.ext
  · rw [QuadraticAlgebra.re_star, zero_mul, add_zero]
    rfl
  · rfl

@[simp] theorem scalar_norm (x : Ext) : scalar x.norm = QuadraticAlgebra.norm (toK x) := by
  rw [QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero]
  rfl

private theorem fermat_inv (a : ZMod q) : a^(q-2) = a⁻¹ := by
  by_cases h : a = 0
  · rw [h, zero_pow (by decide : q-2 ≠ 0), inv_zero]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, show q - 2 + 1 = q - 1 by decide]
  exact ZMod.pow_card_sub_one_eq_one h

/-- The modular-power inverse agrees with the quadratic field inverse,
including the zero case. -/
@[simp] theorem toK_inv (x : Ext) : toK (x⁻¹) = (toK x)⁻¹ := by
  rw [QuadraticAlgebra.inv_def, ← scalar_norm, ← toK_conj, ← fermat_inv]
  rfl

@[simp] theorem toK_div (x y : Ext) : toK (x / y) = toK x / toK y := by
  change toK (x * y⁻¹) = _
  rw [toK_mul, toK_inv, div_eq_mul_inv]

open scoped NNRat

/-- Keep the executable operations for the field laws. Only the
additional casts, scalar actions and powers use the model directly. -/
noncomputable instance fieldExt : Field Ext :=
  letI : SMul ℕ Ext := ⟨fun n x => equiv.symm (n • toK x)⟩
  letI : SMul ℤ Ext := ⟨fun n x => equiv.symm (n • toK x)⟩
  letI : SMul ℚ≥0 Ext := ⟨fun n x => equiv.symm (n • toK x)⟩
  letI : SMul ℚ Ext := ⟨fun n x => equiv.symm (n • toK x)⟩
  letI : Pow Ext ℕ := ⟨fun x n => equiv.symm (toK x ^ n)⟩
  letI : Pow Ext ℤ := ⟨fun x n => equiv.symm (toK x ^ n)⟩
  letI : NatCast Ext := ⟨fun n => equiv.symm (n : K)⟩
  letI : IntCast Ext := ⟨fun n => equiv.symm (n : K)⟩
  letI : NNRatCast Ext := ⟨fun n => equiv.symm (n : K)⟩
  letI : RatCast Ext := ⟨fun n => equiv.symm (n : K)⟩
  Function.Injective.field toK toK_injective toK_zero toK_one toK_add toK_mul toK_neg toK_sub
    toK_inv toK_div (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

def ringEquiv : Ext ≃+* K where
  toEquiv := equiv
  map_mul' := toK_mul
  map_add' := toK_add

/-- The executable embedding coincides with the base-field map of
the degree-two model. -/
noncomputable def embedHom : ZMod q →+* Ext :=
  ringEquiv.symm.toRingHom.comp (algebraMap (ZMod q) K)

theorem embedHom_scalar (a : F) : embedHom (scalar a) = embed a := rfl
theorem embed_add (a b : F) : embed (a+b) = embed a + embed b :=
  embedHom.map_add (scalar a) (scalar b)
theorem embed_mul (a b : F) : embed (a*b) = embed a * embed b :=
  embedHom.map_mul (scalar a) (scalar b)

@[simp] theorem toK_eq_iff {x y : Ext} : toK x = toK y ↔ x = y := toK_injective.eq_iff
@[simp] theorem toK_eq_zero_iff (x : Ext) : toK x = 0 ↔ x = 0 := by
  rw [← toK_zero, toK_eq_iff]

theorem beq_true (x y : Ext) : (x == y) = true ↔ toK x = toK y := by
  rw [beq_iff_eq, toK_eq_iff]

theorem norm_eq_zero_iff (x : Ext) : x.norm = 0 ↔ x = 0 := by
  change scalar x.norm = 0 ↔ _
  rw [scalar_norm, QuadraticAlgebra.norm_eq_zero_iff_eq_zero, toK_eq_zero_iff]

theorem mul_conj (x : Ext) : x * x.conj = embed x.norm := by
  apply toK_injective
  rw [toK_mul, toK_conj, toK_embed, scalar_norm, QuadraticAlgebra.algebraMap_norm_eq_mul_star]

@[simp] theorem inv?_none_iff (x : Ext) : x.inv? = none ↔ x = 0 := by simp [inv?]

/-- Checked inversion returns exactly the elements whose product with the input is one. -/
theorem inv?_some_iff (x y : Ext) : x.inv? = some y ↔ x * y = 1 := by
  by_cases h : x = 0
  · simp [h, inv?]
  · simp only [inv?, h, ↓reduceIte, Option.some.injEq]
    exact ⟨fun he => he ▸ mul_inv_cancel₀ h, fun eq => inv_eq_of_mul_eq_one_right eq⟩

end Cryptix.CertiAkita.Fp128.Ext
