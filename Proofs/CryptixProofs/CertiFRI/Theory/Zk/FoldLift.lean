import Mathlib
import CryptixProofs.CertiFRI.Theory.Zk.RandomizerMask

/-!
# Lifting roll-in corrections through multi-arity FRI folds

With circuits of different trace heights, the FRI commit phase of the hiding prover (Plonky3
multi-arity FRI) folds the top polynomial `G` with arities `A₀, A₁, …` and challenges
`β₀, β₁, …`, and after the fold that reaches a smaller height it rolls in that height's
reduced opening polynomial `W`: the next layer is `fold(layer) + c · W` with `c = β^a`. The
randomizer lives only at the top height, so `W` itself is not masked. This file shows that
`W` can be replaced by any `W'` agreeing with it at the queried points of the roll-in layer
without changing the FRI view, at the price of shifting `G` by a lift `L` which lies in the
masked direction of `G`.

## Folding

* `foldPoly A β : K[X] →ₗ[K] K[X]` sends `X ^ n` to `β ^ (n % A) • Y ^ (n / A)`; writing
  `P = Σ_{k<A} X ^ k · P_k(X ^ A)` this is `Σ_{k<A} β ^ k · P_k`. It is `K`-linear.
* `foldIter rs` folds successively with the `(arity, challenge)` pairs of `rs`.
* `foldPoly_mul_comp_pow`: `fold(M · D(X ^ A)) = fold(M) · D` for `0 < A`;
  `foldIter_mul_comp_pow`: `foldIter rs (M · D(X ^ Π A_i)) = foldIter rs M · D`;
  `foldIter_take_liftPoly`: after only the first `j` folds the lift is still
  `(partial fold of M) · D(X ^ Π_{i ≥ j} A_i)`.
* `eval_foldPoly_self`: `fold_{A,y}(P)(y ^ A) = P(y)`, the coset relation of folding.
* `foldPoly_of_natDegree_lt`: `fold_{A,β}(P) = C (P(β))` when `deg P < A`;
  `foldIter_C`: constants are fixed by folding.

## The lift multiplier

* `exists_foldIter_eq_one`: if `deg q < A₀` and `q(β₀) ≠ 0` then `M = q(β₀)⁻¹ · q` satisfies
  `foldIter ((A₀, β₀) :: rs) M = 1`, `q ∣ M` and `deg M < A₀`.
* `conjQuot F ζ = minpoly_F(ζ) / (X - ζ)` vanishes at the roots of `minpoly ζ` other than `ζ`;
  `exists_conjQuot_lift` is the previous statement for `q = conjQuot F ζ`, needing
  `[F(ζ) : F] ≤ A₀` and `β₀` not a root of `conjQuot F ζ`.
* `maskQuot_eq_conjQuot_mul`: `maskQuot ζ xs = conjQuot F ζ · Π_i (X - xs i)`, and
  `maskQuot_dvd_liftPoly`: the lift `liftPoly rs M D = M · D(X ^ Π A_i)` is divisible by
  `maskQuot ζ xs` when `conjQuot F ζ ∣ M`, `D` vanishes at the descendants `xs i ^ Π A_i`,
  and `conjQuot F ζ` is coprime to `Π_i (X - xs i)`.

## One roll-in round

`rollInView rs ss c Q Q' G W` is the FRI view of the model: the layers
`foldIter (rs.take j) G` for `j < |rs|` evaluated on the query sets `Q j`, the layers
`foldIter (ss.take j) H` of `H = foldIter rs G + c · W` on `Q' j`, and the final polynomial
`foldIter ss H`.

* `rollInView_add_lift`: if `foldIter rs M = 1` and `D` vanishes at `y ^ Π_{i ≥ j} A_i` for every
  queried `y ∈ Q j`, then `(G + liftPoly rs M (c · D), W - D)` has the same view as `(G, W)`.
* `rollInView_coupling`: hence `(G + liftPoly rs M (c · (W₁ - W₂)), W₂)` has the view of
  `(G, W₁)` whenever `W₁ = W₂` on the layer-`|rs|` query set `S` containing those descendants.
* `MultiHeightHvzk`: for every `v`, the number of `G` in a finite support `Supp` with view `v`
  does not depend on `W` beyond its values on `S` (for uniform `G ∈ Supp` the view law depends
  only on `W|_S`). `multiHeightHvzk_of_lift` proves it when `Supp` is closed under adding
  multiples `L` of `T` with `deg L < (Π A_i) · n` and every lift of a polynomial vanishing on
  `S` is a multiple of `T`.

The remaining obstruction to the full multi-height statement is the instantiation with the
hiding prover: `Supp` must be the affine support `ρ + maskQuot ζ xs · K[X]_{<e}` of the top
polynomial given the openings (`randomizer_mask_simulation`, for the top height), which needs
`(Π A_i) · n ≤ deg maskQuot + e`, and `T = maskQuot ζ xs` needs `maskQuot_dvd_liftPoly`, whose
coprimality hypothesis says no query point `xs i` is a conjugate of `ζ`.
-/

namespace Cryptix.CertiFRI.Zk

open Polynomial
open scoped BigOperators

section Fold

variable {K : Type*} [Field K]

/-! ### The fold of arity `A` -/

/-- The fold of arity `A` with challenge `β`: `X ^ n ↦ β ^ (n % A) • Y ^ (n / A)`, i.e.
`Σ_{k<A} X ^ k · P_k(X ^ A) ↦ Σ_{k<A} β ^ k · P_k`. -/
noncomputable def foldPoly (A : ℕ) (β : K) : K[X] →ₗ[K] K[X] :=
  Polynomial.lsum fun n => β ^ (n % A) • (monomial (n / A) : K →ₗ[K] K[X])

theorem foldPoly_monomial (A : ℕ) (β : K) (n : ℕ) (a : K) :
    foldPoly A β (monomial n a) = monomial (n / A) (β ^ (n % A) * a) := by
  show (monomial n a).sum (fun m b => (β ^ (m % A) • monomial (m / A) : K →ₗ[K] K[X]) b) = _
  rw [sum_monomial_index]
  · simp only [LinearMap.smul_apply, smul_monomial, smul_eq_mul]
  · simp

theorem foldPoly_add (A : ℕ) (β : K) (P Q : K[X]) :
    foldPoly A β (P + Q) = foldPoly A β P + foldPoly A β Q :=
  map_add _ P Q

theorem foldPoly_C_mul (A : ℕ) (β a : K) (P : K[X]) :
    foldPoly A β (C a * P) = C a * foldPoly A β P := by
  rw [C_mul', map_smul, C_mul']

/-- Folding is the identity on the coset relation: `fold_{A,y}(P)(y ^ A) = P(y)`. -/
theorem eval_foldPoly_self (A : ℕ) (y : K) (P : K[X]) :
    (foldPoly A y P).eval (y ^ A) = P.eval y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, eval_add, hp, hq]
  | monomial n a =>
    rw [foldPoly_monomial, eval_monomial, eval_monomial, ← pow_mul]
    conv_rhs => rw [← Nat.mod_add_div n A, pow_add]
    ring

/-- `fold(M · D(X ^ A)) = fold(M) · D`. -/
theorem foldPoly_mul_comp_pow {A : ℕ} (hA : 0 < A) (β : K) (M D : K[X]) :
    foldPoly A β (M * D.comp (X ^ A)) = foldPoly A β M * D := by
  induction M using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]
  | monomial m a =>
    induction D using Polynomial.induction_on' with
    | add p q hp hq => rw [add_comp, mul_add (monomial m a), map_add, hp, hq, mul_add]
    | monomial n b =>
      rw [monomial_comp, ← pow_mul, C_mul_X_pow_eq_monomial, monomial_mul_monomial,
        foldPoly_monomial, foldPoly_monomial, monomial_mul_monomial,
        Nat.add_mul_div_left _ _ hA, Nat.add_mul_mod_self_left, mul_assoc]

/-- For `deg P < A` the fold is the constant `P(β)`. -/
theorem foldPoly_of_natDegree_lt {A : ℕ} (β : K) {P : K[X]} (h : P.natDegree < A) :
    foldPoly A β P = C (P.eval β) := by
  conv_lhs => rw [P.as_sum_range' A h]
  rw [map_sum, eval_eq_sum_range' h, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < A := Finset.mem_range.mp hi
  rw [foldPoly_monomial, Nat.div_eq_of_lt hi', Nat.mod_eq_of_lt hi', monomial_zero_left]
  congr 1
  exact mul_comm _ _

/-! ### Iterated folds -/

/-- Successive folds with the `(arity, challenge)` pairs of `rs`, first pair first. -/
noncomputable def foldIter : List (ℕ × K) → K[X] →ₗ[K] K[X]
  | [] => LinearMap.id
  | (A, β) :: rs => (foldIter rs).comp (foldPoly A β)

theorem foldIter_nil (P : K[X]) : foldIter ([] : List (ℕ × K)) P = P :=
  rfl

theorem foldIter_cons (A : ℕ) (β : K) (rs : List (ℕ × K)) (P : K[X]) :
    foldIter ((A, β) :: rs) P = foldIter rs (foldPoly A β P) :=
  rfl

/-- `foldIter rs (M · D(X ^ Π A_i)) = foldIter rs M · D`. -/
theorem foldIter_mul_comp_pow : ∀ (rs : List (ℕ × K)), (∀ p ∈ rs, 0 < p.1) → ∀ M D : K[X],
    foldIter rs (M * D.comp (X ^ (rs.map Prod.fst).prod)) = foldIter rs M * D
  | [], _, M, D => by
    simp only [List.map_nil, List.prod_nil, pow_one, comp_X, foldIter_nil]
  | (A, β) :: rs, hrs, M, D => by
    have hA : 0 < A := hrs (A, β) (by simp)
    have hrs' : ∀ q ∈ rs, 0 < q.1 := fun q hq => hrs q (by simp [hq])
    have hc : D.comp (X ^ (A * (rs.map Prod.fst).prod)) =
        (D.comp (X ^ (rs.map Prod.fst).prod)).comp (X ^ A) := by
      rw [comp_assoc, X_pow_comp, ← pow_mul]
    have hprod : (((A, β) :: rs).map Prod.fst).prod = A * (rs.map Prod.fst).prod := by
      simp only [List.map_cons, List.prod_cons]
    rw [hprod, hc, foldIter_cons, foldIter_cons, foldPoly_mul_comp_pow hA,
      foldIter_mul_comp_pow rs hrs' (foldPoly A β M) D]

theorem foldIter_mul_comp_pow_mul (rs : List (ℕ × K)) (hrs : ∀ p ∈ rs, 0 < p.1) (M D : K[X])
    (n : ℕ) :
    foldIter rs (M * D.comp (X ^ ((rs.map Prod.fst).prod * n))) =
      foldIter rs M * D.comp (X ^ n) := by
  have hc : D.comp (X ^ ((rs.map Prod.fst).prod * n)) =
      (D.comp (X ^ n)).comp (X ^ (rs.map Prod.fst).prod) := by
    rw [comp_assoc, X_pow_comp, ← pow_mul]
  rw [hc, foldIter_mul_comp_pow rs hrs]

/-- Constants are fixed by folds of positive arity. -/
theorem foldIter_C : ∀ (rs : List (ℕ × K)), (∀ p ∈ rs, 0 < p.1) → ∀ a : K,
    foldIter rs (C a) = C a
  | [], _, a => foldIter_nil _
  | (A, β) :: rs, hrs, a => by
    have hA : 0 < A := hrs (A, β) (by simp)
    have hdeg : (C a).natDegree < A := by
      rw [natDegree_C]
      exact hA
    rw [foldIter_cons, foldPoly_of_natDegree_lt β hdeg, eval_C]
    exact foldIter_C rs (fun q hq => hrs q (by simp [hq])) a

/-! ### The lift `M · D(X ^ Π A_i)` -/

/-- The lift of a correction `D` of the roll-in layer to the top: `M · D(X ^ Π A_i)`. -/
noncomputable def liftPoly (rs : List (ℕ × K)) (M D : K[X]) : K[X] :=
  M * D.comp (X ^ (rs.map Prod.fst).prod)

theorem foldIter_liftPoly (rs : List (ℕ × K)) (hrs : ∀ p ∈ rs, 0 < p.1) (M D : K[X]) :
    foldIter rs (liftPoly rs M D) = foldIter rs M * D :=
  foldIter_mul_comp_pow rs hrs M D

/-- After the first `j` folds the lift is `(partial fold of M) · D(X ^ Π_{i ≥ j} A_i)`. -/
theorem foldIter_take_liftPoly (rs : List (ℕ × K)) (hrs : ∀ p ∈ rs, 0 < p.1) (M D : K[X])
    (j : ℕ) :
    foldIter (rs.take j) (liftPoly rs M D) =
      foldIter (rs.take j) M * D.comp (X ^ ((rs.drop j).map Prod.fst).prod) := by
  have hsplit : (rs.map Prod.fst).prod =
      ((rs.take j).map Prod.fst).prod * ((rs.drop j).map Prod.fst).prod := by
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  rw [liftPoly, hsplit]
  exact foldIter_mul_comp_pow_mul (rs.take j)
    (fun q hq => hrs q ((List.take_sublist _ _).subset hq)) M D _

theorem eval_liftPoly (rs : List (ℕ × K)) (M D : K[X]) (y : K) :
    (liftPoly rs M D).eval y = M.eval y * D.eval (y ^ (rs.map Prod.fst).prod) := by
  rw [liftPoly, eval_mul, eval_comp, eval_pow, eval_X]

/-- The partial folds of the lift vanish at every point whose descendant is a zero of `D`. -/
theorem eval_foldIter_take_liftPoly_eq_zero (rs : List (ℕ × K)) (hrs : ∀ p ∈ rs, 0 < p.1)
    (M D : K[X]) (j : ℕ) {y : K} (hy : D.eval (y ^ ((rs.drop j).map Prod.fst).prod) = 0) :
    (foldIter (rs.take j) (liftPoly rs M D)).eval y = 0 := by
  rw [foldIter_take_liftPoly rs hrs, eval_mul, eval_comp, eval_pow, eval_X, hy, mul_zero]

theorem natDegree_liftPoly_lt (rs : List (ℕ × K)) {M D : K[X]} {n : ℕ}
    (hM : M.natDegree < (rs.map Prod.fst).prod) (hD : D.natDegree < n) :
    (liftPoly rs M D).natDegree < (rs.map Prod.fst).prod * n := by
  have h1 : (liftPoly rs M D).natDegree ≤
      M.natDegree + D.natDegree * (rs.map Prod.fst).prod := by
    rw [liftPoly]
    refine natDegree_mul_le.trans (Nat.add_le_add_left ?_ _)
    exact natDegree_comp_le.trans_eq (by rw [natDegree_X_pow])
  calc (liftPoly rs M D).natDegree
      ≤ M.natDegree + D.natDegree * (rs.map Prod.fst).prod := h1
    _ < (rs.map Prod.fst).prod + D.natDegree * (rs.map Prod.fst).prod :=
        Nat.add_lt_add_right hM _
    _ = (D.natDegree + 1) * (rs.map Prod.fst).prod := by rw [add_one_mul, add_comm]
    _ ≤ n * (rs.map Prod.fst).prod := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hD)
    _ = (rs.map Prod.fst).prod * n := mul_comm _ _

/-! ### The lift multiplier -/

/-- If `deg q < A₀` and `q(β₀) ≠ 0`, then `M = q(β₀)⁻¹ · q` folds to `1` and is a multiple
of `q` of degree `< A₀`. -/
theorem exists_foldIter_eq_one {q : K[X]} {A : ℕ} {β : K} (rs : List (ℕ × K))
    (hrs : ∀ p ∈ rs, 0 < p.1) (hq : q.natDegree < A) (hβ : q.eval β ≠ 0) :
    ∃ M : K[X], foldIter ((A, β) :: rs) M = 1 ∧ q ∣ M ∧ M.natDegree < A := by
  have hM : (C (q.eval β)⁻¹ * q).natDegree < A := (natDegree_C_mul_le _ _).trans_lt hq
  refine ⟨C (q.eval β)⁻¹ * q, ?_, dvd_mul_left q _, hM⟩
  rw [foldIter_cons, foldPoly_of_natDegree_lt β hM, eval_mul, eval_C, inv_mul_cancel₀ hβ,
    foldIter_C rs hrs, map_one]

end Fold

section Conj

variable (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]

/-- `minpoly_F(ζ) / (X - ζ)` over `K`: it vanishes at the roots of `minpoly ζ` other than `ζ`. -/
noncomputable def conjQuot (ζ : K) : K[X] :=
  (minpoly F ζ).map (algebraMap F K) /ₘ (X - C ζ)

theorem map_minpoly_eq_mul_conjQuot (ζ : K) :
    (minpoly F ζ).map (algebraMap F K) = (X - C ζ) * conjQuot F ζ := by
  refine (mul_divByMonic_eq_iff_isRoot.mpr ?_).symm
  rw [IsRoot.def, eval_map_algebraMap, minpoly.aeval]

theorem natDegree_conjQuot (ζ : K) :
    (conjQuot F ζ).natDegree = (minpoly F ζ).natDegree - 1 := by
  rw [conjQuot, natDegree_divByMonic _ (monic_X_sub_C ζ), natDegree_map, natDegree_X_sub_C]

/-- The lift multiplier for the DEEP mask: one fold of arity `A₀ ≥ [F(ζ) : F]` whose
challenge `β₀` is not a root of `conjQuot F ζ`. -/
theorem exists_conjQuot_lift {ζ : K} {A : ℕ} {β : K} (rs : List (ℕ × K))
    (hrs : ∀ p ∈ rs, 0 < p.1) (hA : 0 < A) (hd : (minpoly F ζ).natDegree ≤ A)
    (hβ : (conjQuot F ζ).eval β ≠ 0) :
    ∃ M : K[X], foldIter ((A, β) :: rs) M = 1 ∧ conjQuot F ζ ∣ M ∧ M.natDegree < A := by
  have hq : (conjQuot F ζ).natDegree < A := by
    rw [natDegree_conjQuot]
    omega
  exact exists_foldIter_eq_one rs hrs hq hβ

variable {F}

theorem maskQuot_eq_conjQuot_mul (ζ : K) {m : ℕ} (xs : Fin m → F) :
    maskQuot ζ xs = conjQuot F ζ * (∏ i, (X - C (xs i))).map (algebraMap F K) := by
  have h := map_maskModulus_eq ζ xs
  rw [maskModulus, Polynomial.map_mul, map_minpoly_eq_mul_conjQuot F ζ, mul_assoc] at h
  exact (mul_left_cancel₀ (X_sub_C_ne_zero ζ) h).symm

theorem map_prod_X_sub_C_dvd {m : ℕ} {xs : Fin m → F} (hxs : Function.Injective xs)
    {L : K[X]} (hL : ∀ i, L.eval (algebraMap F K (xs i)) = 0) :
    (∏ i, (X - C (xs i))).map (algebraMap F K) ∣ L := by
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  exact Fintype.prod_dvd_of_coprime
    (pairwise_coprime_X_sub_C ((algebraMap F K).injective.comp hxs))
    fun i => dvd_iff_isRoot.mpr (hL i)

/-- The lift lies in the masked direction `maskQuot ζ xs · K[X]` of the top polynomial. -/
theorem maskQuot_dvd_liftPoly {ζ : K} {m : ℕ} {xs : Fin m → F} (hxs : Function.Injective xs)
    (hcop : IsCoprime (conjQuot F ζ) ((∏ i, (X - C (xs i))).map (algebraMap F K)))
    (rs : List (ℕ × K)) {M D : K[X]} (hM : conjQuot F ζ ∣ M)
    (hD : ∀ i, D.eval (algebraMap F K (xs i) ^ (rs.map Prod.fst).prod) = 0) :
    maskQuot ζ xs ∣ liftPoly rs M D := by
  rw [maskQuot_eq_conjQuot_mul]
  refine hcop.mul_dvd (dvd_mul_of_dvd_left hM _) (map_prod_X_sub_C_dvd hxs fun i => ?_)
  rw [eval_liftPoly, hD i, mul_zero]

end Conj

section RollIn

variable {K : Type*} [Field K]

/-! ### One roll-in round -/

/-- The roll-in layer: `foldIter rs G + c · W`. -/
noncomputable def rollLayer (rs : List (ℕ × K)) (c : K) (G W : K[X]) : K[X] :=
  foldIter rs G + C c * W

/-- The FRI view: the layers before the roll-in on the query sets `Q j`, the layers from the
roll-in on the query sets `Q' j`, and the final polynomial. -/
noncomputable def rollInView (rs ss : List (ℕ × K)) (c : K) (Q Q' : ℕ → Set K) (G W : K[X]) :
    ((j : Fin rs.length) → Q j → K) × ((j : Fin ss.length) → Q' j → K) × K[X] :=
  (fun j y => (foldIter (rs.take j) G).eval y.1,
    fun j y => (foldIter (ss.take j) (rollLayer rs c G W)).eval y.1,
    foldIter ss (rollLayer rs c G W))

/-- Shifting `G` by the lift of `c · D` and `W` by `-D` does not change the view when
`foldIter rs M = 1` and `D` vanishes at the descendants of all queried points. -/
theorem rollInView_add_lift {rs : List (ℕ × K)} (ss : List (ℕ × K)) (hrs : ∀ p ∈ rs, 0 < p.1)
    (c : K) (Q Q' : ℕ → Set K) (G W M D : K[X]) (hM : foldIter rs M = 1)
    (hD : ∀ j : Fin rs.length, ∀ y ∈ Q j, D.eval (y ^ ((rs.drop j).map Prod.fst).prod) = 0) :
    rollInView rs ss c Q Q' (G + liftPoly rs M (C c * D)) (W - D) =
      rollInView rs ss c Q Q' G W := by
  have h1 : rollLayer rs c (G + liftPoly rs M (C c * D)) (W - D) = rollLayer rs c G W := by
    unfold rollLayer
    rw [map_add, foldIter_liftPoly rs hrs, hM, one_mul]
    ring
  have h2 : ∀ (j : Fin rs.length) (y : Q j),
      (foldIter (rs.take j) (G + liftPoly rs M (C c * D))).eval y.1 =
        (foldIter (rs.take j) G).eval y.1 := by
    intro j y
    rw [map_add, eval_add, eval_foldIter_take_liftPoly_eq_zero rs hrs M (C c * D) j (y := y.1)
      (by rw [eval_mul, hD j y.1 y.2, mul_zero]), add_zero]
  simp only [rollInView, h1]
  congr 1
  funext j y
  exact h2 j y

/-- The coupling: `(G + liftPoly rs M (c · (W₁ - W₂)), W₂)` has the view of `(G, W₁)`. -/
theorem rollInView_coupling {rs : List (ℕ × K)} (ss : List (ℕ × K)) (hrs : ∀ p ∈ rs, 0 < p.1)
    (c : K) (Q Q' : ℕ → Set K) (S : Set K)
    (hQS : ∀ j : Fin rs.length, ∀ y ∈ Q j, y ^ ((rs.drop j).map Prod.fst).prod ∈ S)
    {M : K[X]} (hM : foldIter rs M = 1) (G W₁ W₂ : K[X])
    (hW : ∀ s ∈ S, W₁.eval s = W₂.eval s) :
    rollInView rs ss c Q Q' (G + liftPoly rs M (C c * (W₁ - W₂))) W₂ =
      rollInView rs ss c Q Q' G W₁ := by
  have h := rollInView_add_lift ss hrs c Q Q' G W₁ M (W₁ - W₂) hM fun j y hy => by
    rw [eval_sub, hW _ (hQS j y hy), sub_self]
  rwa [sub_sub_cancel] at h

open Classical in
/-- Multi-height HVZK for one roll-in round: for uniform `G ∈ Supp`, the law of the view
depends on the roll-in polynomial `W` (of degree `< n`) only through its values on the
roll-in query set `S`. -/
def MultiHeightHvzk (rs ss : List (ℕ × K)) (c : K) (Q Q' : ℕ → Set K) (S : Set K)
    (Supp : Finset K[X]) (n : ℕ) : Prop :=
  ∀ W₁ W₂ : K[X], W₁.natDegree < n → W₂.natDegree < n → (∀ s ∈ S, W₁.eval s = W₂.eval s) →
    ∀ v, (Supp.filter fun G => rollInView rs ss c Q Q' G W₁ = v).card =
      (Supp.filter fun G => rollInView rs ss c Q Q' G W₂ = v).card

open Classical in
theorem multiHeightHvzk_of_lift {rs : List (ℕ × K)} (ss : List (ℕ × K))
    (hrs : ∀ p ∈ rs, 0 < p.1) (c : K) (Q Q' : ℕ → Set K) (S : Set K) (Supp : Finset K[X])
    (n : ℕ) (T : K[X])
    (hQS : ∀ j : Fin rs.length, ∀ y ∈ Q j, y ^ ((rs.drop j).map Prod.fst).prod ∈ S)
    {M : K[X]} (hM : foldIter rs M = 1) (hMdeg : M.natDegree < (rs.map Prod.fst).prod)
    (hT : ∀ D : K[X], (∀ s ∈ S, D.eval s = 0) → T ∣ liftPoly rs M D)
    (hSupp : ∀ G ∈ Supp, ∀ L : K[X], T ∣ L → L.natDegree < (rs.map Prod.fst).prod * n →
      G + L ∈ Supp) :
    MultiHeightHvzk rs ss c Q Q' S Supp n := by
  unfold MultiHeightHvzk
  intro W₁ W₂ h₁ h₂ hW v
  have hvan : ∀ s ∈ S, (C c * (W₁ - W₂)).eval s = 0 := fun s hs => by
    rw [eval_mul, eval_sub, hW s hs, sub_self, mul_zero]
  have hdeg : (C c * (W₁ - W₂)).natDegree < n :=
    (natDegree_C_mul_le _ _).trans_lt ((natDegree_sub_le _ _).trans_lt (max_lt h₁ h₂))
  obtain ⟨L, hTL, hLdeg, hcpl⟩ : ∃ L : K[X], T ∣ L ∧
      L.natDegree < (rs.map Prod.fst).prod * n ∧
      ∀ G, rollInView rs ss c Q Q' (G + L) W₂ = rollInView rs ss c Q Q' G W₁ :=
    ⟨_, hT _ hvan, natDegree_liftPoly_lt rs hMdeg hdeg,
      fun G => rollInView_coupling ss hrs c Q Q' S hQS hM G W₁ W₂ hW⟩
  refine Finset.card_nbij' (· + L) (· - L) ?_ ?_ ?_ ?_
  · intro G hG
    rw [Finset.mem_coe, Finset.mem_filter] at hG ⊢
    exact ⟨hSupp G hG.1 L hTL hLdeg, (hcpl G).trans hG.2⟩
  · intro G hG
    rw [Finset.mem_coe, Finset.mem_filter] at hG ⊢
    refine ⟨?_, ?_⟩
    · have hmem := hSupp G hG.1 (-L) (dvd_neg.mpr hTL) (by rwa [natDegree_neg])
      rwa [← sub_eq_add_neg] at hmem
    · have h := hcpl (G - L)
      rw [sub_add_cancel] at h
      exact h.symm.trans hG.2
  · intro G _
    exact add_sub_cancel_right G L
  · intro G _
    exact sub_add_cancel G L

end RollIn

end Cryptix.CertiFRI.Zk
