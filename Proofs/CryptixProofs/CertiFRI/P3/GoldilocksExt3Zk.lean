import CryptixProofs.CertiFRI.P3.GoldilocksExt3
import CryptixProofs.CertiFRI.Theory.Zk.BaseFieldEval

/-!
# `Fp3Model` as a degree-3 algebra over the Goldilocks field

This file equips the cubic extension `Fp3Model = GF(p)[X] / (X^3 - X - 1)` with its
`GoldilocksField`-algebra structure, so that the generic results of
`Cryptix.CertiFRI.Zk` (`BaseFieldEval.lean`) apply to the Goldilocks cubic extension.

## Results

* `Fp3Model.instAlgebraGoldilocksField`: the `Algebra GoldilocksField Fp3Model` instance with
  `algebraMap = Fp3Model.embedHom` (`algebraMap_fp3Model_apply : algebraMap _ _ a = embed a`),
  so `a • x` multiplies every coordinate of `x` by `a` (`smul_c0`, `smul_c1`, `smul_c2`).
* `fp3Basis : Basis (Fin 3) GoldilocksField Fp3Model`: the coordinate basis `(1, X, X^2)`.
* `finrank_fp3Model : finrank GoldilocksField Fp3Model = 3`, the `FiniteDimensional` instance
  and `finrank_fp3Model_prime : (finrank GoldilocksField Fp3Model).Prime`.
* `card_range_algebraMap_fp3Model` and `fp3_baseField_prob_eq`: exactly `p` of the `p^3`
  elements of `Fp3Model` lie in the image of the base field, so a uniform `ζ` lands there with
  probability `p / p^3 = 1 / p^2`.
* `twoAdic_pow_ne_one`, `twoAdic_ne_zero`: a base-field element of multiplicative order
  `2 ^ k` with `k ≥ 2` has no power `g ^ j = 1` for `1 ≤ j ≤ 3` and is nonzero;
  `twoAdic_pow_ne_one_finrank` restates the first in the form required by
  `Cryptix.CertiFRI.Zk.aeval_mul_minpoly_ne_zero`.
* `aeval_ne_zero_of_splits`: a nonzero base-field polynomial that splits over the base field
  (such as `(X ^ N - 1)` times linear selector denominators) does not vanish at any `ζ`
  outside the image of the base field.
* `natDegree_minpoly_fp3Model`, `aeval_mul_minpoly_fp3Model_ne_zero`: the specializations of
  `Cryptix.CertiFRI.Zk.natDegree_minpoly_of_prime` and `Cryptix.CertiFRI.Zk.aeval_mul_minpoly_ne_zero`.
-/

namespace Cryptix.CertiFRI.P3

open Polynomial Module

namespace Fp3Model

/-- `Fp3Model` is an algebra over `GoldilocksField` through the coordinate embedding
`a ↦ a + 0·X + 0·X^2`. -/
noncomputable instance instAlgebraGoldilocksField : Algebra GoldilocksField Fp3Model :=
  embedHom.toAlgebra

@[simp] theorem algebraMap_fp3Model_apply (a : GoldilocksField) :
    algebraMap GoldilocksField Fp3Model a = embed a := rfl

theorem algebraMap_fp3Model_eq : algebraMap GoldilocksField Fp3Model = embedHom := rfl

theorem smul_def' (a : GoldilocksField) (x : Fp3Model) : a • x = embed a * x :=
  Algebra.smul_def a x

@[simp] theorem smul_c0 (a : GoldilocksField) (x : Fp3Model) : (a • x).c0 = a * x.c0 := by
  rw [smul_def', mul_c0]; simp

@[simp] theorem smul_c1 (a : GoldilocksField) (x : Fp3Model) : (a • x).c1 = a * x.c1 := by
  rw [smul_def', mul_c1]; simp

@[simp] theorem smul_c2 (a : GoldilocksField) (x : Fp3Model) : (a • x).c2 = a * x.c2 := by
  rw [smul_def', mul_c2]; simp

end Fp3Model

open Fp3Model

/-- Coordinates of `Fp3Model` in the basis `(1, X, X^2)`, as a `GoldilocksField`-linear
equivalence. -/
noncomputable def fp3CoordEquiv : Fp3Model ≃ₗ[GoldilocksField] (Fin 3 → GoldilocksField) where
  toFun x := ![x.c0, x.c1, x.c2]
  invFun v := ⟨v 0, v 1, v 2⟩
  map_add' x y := by
    funext i
    fin_cases i <;> simp
  map_smul' a x := by
    funext i
    fin_cases i <;> simp
  left_inv x := by simp
  right_inv v := by
    funext i
    fin_cases i <;> simp

/-- The coordinate basis `(1, X, X^2)` of `Fp3Model` over `GoldilocksField`. -/
noncomputable def fp3Basis : Basis (Fin 3) GoldilocksField Fp3Model :=
  Basis.ofEquivFun fp3CoordEquiv

instance : FiniteDimensional GoldilocksField Fp3Model :=
  Module.Finite.of_basis fp3Basis

theorem finrank_fp3Model : finrank GoldilocksField Fp3Model = 3 := by
  rw [Module.finrank_eq_card_basis fp3Basis, Fintype.card_fin]

theorem finrank_fp3Model_prime : (finrank GoldilocksField Fp3Model).Prime := by
  rw [finrank_fp3Model]
  decide

/-- Exactly `p` elements of `Fp3Model` lie in the image of the base field. -/
theorem card_range_algebraMap_fp3Model :
    (Finset.univ.image (algebraMap GoldilocksField Fp3Model)).card = Goldilocks.order := by
  rw [Cryptix.CertiFRI.Zk.card_range_algebraMap, ZMod.card]

/-- A uniform `ζ ∈ Fp3Model` lies in the image of the base field with probability
`p / p^3 = 1 / p^2`. -/
theorem fp3_baseField_prob_eq :
    ((Finset.univ.image (algebraMap GoldilocksField Fp3Model)).card : ℝ) /
        Fintype.card Fp3Model = 1 / (Goldilocks.order : ℝ) ^ 2 := by
  rw [card_range_algebraMap_fp3Model, card_fp3Model]
  have hp : (Goldilocks.order : ℝ) ≠ 0 := by
    exact_mod_cast (Fact.out : Nat.Prime Goldilocks.order).ne_zero
  push_cast
  field_simp

/-- A base-field element of multiplicative order `2 ^ k` with `k ≥ 2` has no power
`g ^ j = 1` with `1 ≤ j ≤ 3`: such a `j` would be a multiple of `2 ^ k ≥ 4`. -/
theorem twoAdic_pow_ne_one {g : GoldilocksField} {k : ℕ} (hk : 2 ≤ k)
    (hord : orderOf g = 2 ^ k) : ∀ j, 1 ≤ j → j ≤ 3 → g ^ j ≠ 1 := by
  intro j hj1 hj3 hgj
  have hdvd : 2 ^ k ∣ j := hord ▸ orderOf_dvd_of_pow_eq_one hgj
  have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hle : 2 ^ k ≤ j := Nat.le_of_dvd (by omega) hdvd
  omega

/-- The same statement with the bound `finrank GoldilocksField Fp3Model` used by
`Cryptix.CertiFRI.Zk.aeval_mul_minpoly_ne_zero`. -/
theorem twoAdic_pow_ne_one_finrank {g : GoldilocksField} {k : ℕ} (hk : 2 ≤ k)
    (hord : orderOf g = 2 ^ k) :
    ∀ j, 1 ≤ j → j ≤ finrank GoldilocksField Fp3Model → g ^ j ≠ 1 := by
  rw [finrank_fp3Model]
  exact twoAdic_pow_ne_one hk hord

/-- An element with `g ^ N = 1` for some `N ≥ 1` is nonzero. -/
theorem twoAdic_ne_zero {g : GoldilocksField} {N : ℕ} (hN : 1 ≤ N) (hgN : g ^ N = 1) :
    g ≠ 0 := by
  rintro rfl
  rw [zero_pow (by omega)] at hgN
  exact zero_ne_one hgN

/-- A nonzero base-field polynomial that splits over the base field has all its roots in
`Fp3Model` in the image of the base field; so it does not vanish at `ζ` outside that image. -/
theorem aeval_ne_zero_of_splits {Den : GoldilocksField[X]} (hsplit : Den.Splits)
    (hDen : Den ≠ 0) {ζ : Fp3Model} (hζ : ζ ∉ (algebraMap GoldilocksField Fp3Model).range) :
    aeval ζ Den ≠ 0 := by
  intro h0
  apply hζ
  refine hsplit.mem_range_of_isRoot hDen ?_
  rwa [IsRoot.def, eval_map_algebraMap]

/-- Every `ζ ∈ Fp3Model` outside the base field generates `Fp3Model`. -/
theorem natDegree_minpoly_fp3Model {ζ : Fp3Model}
    (hζ : ζ ∉ (algebraMap GoldilocksField Fp3Model).range) :
    (minpoly GoldilocksField ζ).natDegree = 3 := by
  rw [Cryptix.CertiFRI.Zk.natDegree_minpoly_of_prime finrank_fp3Model_prime hζ, finrank_fp3Model]

/-- For `g` of order `2 ^ k` with `k ≥ 2` and `ζ ≠ 0`, `g * ζ` is not a root of the minimal
polynomial of `ζ`; so the out-of-domain point and its successor have distinct minimal
polynomials. -/
theorem aeval_mul_minpoly_fp3Model_ne_zero {g : GoldilocksField} {k : ℕ} (hk : 2 ≤ k)
    (hord : orderOf g = 2 ^ k) {ζ : Fp3Model} (hζ : ζ ≠ 0) :
    aeval (algebraMap GoldilocksField Fp3Model g * ζ) (minpoly GoldilocksField ζ) ≠ 0 := by
  have hg0 : g ≠ 0 :=
    twoAdic_ne_zero (N := 2 ^ k) (Nat.one_le_two_pow) (hord ▸ pow_orderOf_eq_one g)
  exact Cryptix.CertiFRI.Zk.aeval_mul_minpoly_ne_zero hζ hg0 (twoAdic_pow_ne_one_finrank hk hord)

end Cryptix.CertiFRI.P3
