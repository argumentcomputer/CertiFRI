import CryptixProofs.CertiFRI.P3.GoldilocksExt3Zk
import CryptixProofs.CertiFRI.Theory.Zk.MultiRollIn

/-!
# Powers of the conjugates of the out-of-domain point in a cubic extension

`hiding_hvzk_heights_fri` (multi-arity FRI view) assumes three conditions on the conjugates of
the out-of-domain point `ζ`, i.e. on the roots of `conjQuot F ζ = minpoly_F(ζ) / (X - ζ)`:

* `hβ`: the first folding challenge `β₀` is not a root of `conjQuot F ζ`;
* `hinj`: `ρ ↦ ρ ^ A₀` is injective on the roots of `conjQuot F ζ`;
* `hdisj`: no `ρ ^ A₀` lies in the layer-1 position set `Pq 1`.

For a cubic extension `K / F` of finite fields and `A₀ = 2 ^ j` the last two hold for every
`ζ ∉ F` (when the layer-1 positions are base-field points), and the first fails for at most
`2` values of `β₀`.

## Results (generic, `[K : F] = 3`)

* `mem_range_of_pow_card_eq_self`: the roots of `X ^ q - X` in `K` are the points of `F`
  (`q = |F|`; the `q` points of `F` are roots and there are at most `q` roots).
* `mem_range_of_pow_two_pow_mem_range`: if `ρ ≠ 0` and `ρ ^ (2 ^ j) ∈ F` then `ρ ∈ F`. With
  `c = ρ ^ q / ρ`: `c ^ (2 ^ j) = 1` (the `q`-th power fixes `ρ ^ (2 ^ j) ∈ F`) and
  `c ^ (q² + q + 1) = ρ ^ (q³ - 1) = 1`; `q² + q + 1 = q (q + 1) + 1` is odd, so `c = 1`.
* `pow_natDegree_minpoly_eq_one`: if `γ ∈ F` and `γ ρ` is a root of the minimal polynomial
  `m` of `ρ ≠ 0`, then `γ ^ deg m = 1`: `m` divides `m(γ X)`, of the same degree, so
  `m(γ X) = γ ^ deg m · m(X)`; compare the (nonzero) constant coefficients.
* `injOn_pow_two_pow_conjQuot`: for `ζ ∉ F`, `ρ ↦ ρ ^ (2 ^ j)` is injective on the roots of
  `conjQuot F ζ`: `ρ₁ ^ (2 ^ j) = ρ₂ ^ (2 ^ j)` gives `c = ρ₁ / ρ₂ ∈ F` with `c ^ (2 ^ j) = 1`,
  and `c ρ₂ = ρ₁` is a root of `minpoly ρ₂ = minpoly ζ` (a cubic), so `c ^ 3 = 1`; hence
  `c = 1`.
* `pow_two_pow_conjQuot_not_mem`: for `ζ ∉ F` the roots of `conjQuot F ζ` are conjugates of
  `ζ`, hence outside `F`, and so are their `2 ^ j`-th powers.
* `card_conjQuot_eval_eq_zero_le`: `conjQuot F ζ` (degree `≤ 2`) has at most `2` roots in `K`.

## Results for `Fp3Model / GoldilocksField`

* `hinj_of_not_mem_range`, `hdisj_of_not_mem_range`: the hypotheses `hinj`, `hdisj` of
  `hiding_hvzk_heights_fri` for `mrArity rs 0 = 2 ^ j` and `ζ` outside the base field.
* `card_conjQuot_eval_eq_zero_le_fp3`, `fp3_conjQuot_root_prob_le`: a uniform
  `β₀ ∈ Fp3Model` is a root of `conjQuot` with probability at most `2 / p ^ 3`.
-/

namespace Cryptix.CertiFRI.P3

open Polynomial Module Cryptix.CertiFRI.Zk

section Generic

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]

omit [Fintype K] in
/-- The fixed points of `x ↦ x ^ |F|` in `K` are the points of `F`. -/
theorem mem_range_of_pow_card_eq_self {ρ : K} (h : ρ ^ Fintype.card F = ρ) :
    ρ ∈ (algebraMap F K).range := by
  classical
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hne := Polynomial.X_pow_sub_X_ne_zero (R := K) hq1
  set S := (X ^ Fintype.card F - X : K[X]).roots.toFinset with hS
  have himg : Finset.univ.image (algebraMap F K) ⊆ S := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    rw [hS, Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    simp [← map_pow, FiniteField.pow_card]
  have hcard : S.card ≤ (Finset.univ.image (algebraMap F K)).card := by
    rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ]
    calc S.card ≤ Multiset.card (X ^ Fintype.card F - X : K[X]).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (X ^ Fintype.card F - X : K[X]).natDegree := card_roots' _
      _ = Fintype.card F := Polynomial.natDegree_X_pow_sub_X (R := K) hq1
  have heq := Finset.eq_of_subset_of_card_le himg hcard
  have hρS : ρ ∈ S := by
    rw [hS, Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    simp [h]
  rw [← heq] at hρS
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hρS
  exact ⟨a, ha⟩

/-- `2 ^ j` is coprime to `q ^ 2 + q + 1`, which is odd. -/
theorem coprime_two_pow_sq_add (q j : ℕ) : Nat.Coprime (2 ^ j) (q ^ 2 + q + 1) := by
  refine Nat.Coprime.pow_left j (Nat.coprime_two_left.mpr ?_)
  have h : q ^ 2 + q = q * (q + 1) := by ring
  rw [h]
  exact (Nat.even_mul_succ_self q).add_one

/-- In a cubic extension, a nonzero `ρ` with `ρ ^ (2 ^ j)` in the base field lies in the base
field. -/
theorem mem_range_of_pow_two_pow_mem_range (hfin : finrank F K = 3) {ρ : K} (hρ : ρ ≠ 0)
    {j : ℕ} (h : ρ ^ 2 ^ j ∈ (algebraMap F K).range) : ρ ∈ (algebraMap F K).range := by
  obtain ⟨a, ha⟩ := h
  set q := Fintype.card F with hq
  have hK : Fintype.card K = q ^ 3 := by rw [Module.card_eq_pow_finrank (K := F), hfin]
  set c := ρ ^ q / ρ with hc
  have hA0 : ρ ^ 2 ^ j ≠ 0 := pow_ne_zero _ hρ
  have hcA : c ^ 2 ^ j = 1 := by
    rw [hc, div_pow, ← pow_mul, mul_comm, pow_mul, ← ha, ← map_pow, FiniteField.pow_card, ha,
      div_self hA0]
  have hcN : c ^ (q ^ 2 + q + 1) = 1 := by
    have hρK : ρ ^ q ^ 3 = ρ := by rw [← hK]; exact FiniteField.pow_card ρ
    have hexp : q * (q ^ 2 + q + 1) = q ^ 3 + (q ^ 2 + q) := by ring
    have hnum : (ρ ^ q) ^ (q ^ 2 + q + 1) = ρ ^ (q ^ 2 + q + 1) := by
      rw [← pow_mul, hexp, pow_add, hρK, ← pow_succ']
    rw [hc, div_pow, hnum, div_self (pow_ne_zero _ hρ)]
  have hc1 : c = 1 := by
    have := pow_gcd_eq_one.mpr ⟨hcA, hcN⟩
    rwa [Nat.Coprime.gcd_eq_one (coprime_two_pow_sq_add q j), pow_one] at this
  exact mem_range_of_pow_card_eq_self ((div_eq_one_iff_eq hρ).mp hc1)

variable [FiniteDimensional F K]

omit [Fintype F] [FiniteDimensional F K] in
/-- If `γ ∈ F` maps `ρ ≠ 0` to a root `γ ρ` of its minimal polynomial `m`, then
`γ ^ deg m = 1`. -/
theorem pow_natDegree_minpoly_eq_one {ρ : K} (hρ : ρ ≠ 0) {γ : F} (hγ : γ ≠ 0)
    (hroot : aeval (algebraMap F K γ * ρ) (minpoly F ρ) = 0) :
    γ ^ (minpoly F ρ).natDegree = 1 := by
  set m := minpoly F ρ with hm
  have hint : IsIntegral F ρ := Algebra.IsIntegral.isIntegral ρ
  have hmon : m.Monic := minpoly.monic hint
  have hm0 : m ≠ 0 := hmon.ne_zero
  have hpos : 0 < m.natDegree := minpoly.natDegree_pos hint
  set q := m.comp (C γ * X) with hq
  have hqρ : aeval ρ q = 0 := by
    rw [hq, aeval_comp]
    simpa using hroot
  obtain ⟨c, hc⟩ := minpoly.dvd F ρ hqρ
  have hdegq : q.natDegree = m.natDegree := by
    rw [hq, natDegree_comp, natDegree_C_mul_X γ hγ, mul_one]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    rw [hc, natDegree_zero] at hdegq
    omega
  have hcdeg : c.natDegree = 0 := by
    have := natDegree_mul hm0 hc0
    rw [← hc, hdegq] at this
    omega
  have hcC : c = C (c.coeff 0) := eq_C_of_natDegree_eq_zero hcdeg
  have hlead : q.leadingCoeff = γ ^ m.natDegree := by
    rw [hq, leadingCoeff_comp (by rw [natDegree_C_mul_X γ hγ]; exact one_ne_zero),
      leadingCoeff_C_mul_X, hmon.leadingCoeff, one_mul]
  have hlead' : q.leadingCoeff = c.coeff 0 := by
    rw [hc, hcC, leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, one_mul, coeff_C_zero]
  have hconst : q.coeff 0 = m.coeff 0 := by
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, hq, eval_comp]
    simp
  have hconst' : q.coeff 0 = m.coeff 0 * c.coeff 0 := by
    rw [hc, hcC, coeff_mul_C, coeff_C_zero]
  have hm00 : m.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hρ
  rw [← hlead, hlead']
  apply mul_left_cancel₀ hm00
  rw [← hconst', hconst, mul_one]

omit [Fintype F] [Fintype K] in
/-- A root of `conjQuot F ζ` is a root of the minimal polynomial of `ζ`. -/
theorem aeval_minpoly_of_mem_roots_conjQuot {ζ ρ : K} (hρ : ρ ∈ (conjQuot F ζ).roots) :
    aeval ρ (minpoly F ζ) = 0 := by
  have h := congrArg (eval ρ) (map_minpoly_eq_mul_conjQuot F ζ)
  rw [eval_map_algebraMap, eval_mul, (mem_roots (conjQuot_ne_zero ζ)).mp hρ, mul_zero] at h
  exact h

omit [Fintype F] in
/-- The roots of `conjQuot F ζ` are conjugates of `ζ`. -/
theorem minpoly_eq_of_mem_roots_conjQuot {ζ ρ : K} (hρ : ρ ∈ (conjQuot F ζ).roots) :
    minpoly F ρ = minpoly F ζ := by
  have hint : IsIntegral F ζ := Algebra.IsIntegral.isIntegral ζ
  exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint)
    (aeval_minpoly_of_mem_roots_conjQuot hρ) (minpoly.monic hint)).symm

omit [Fintype F] in
/-- For `ζ` outside `F`, the roots of `conjQuot F ζ` are outside `F`. -/
theorem not_mem_range_of_mem_roots_conjQuot {ζ ρ : K} (hζ : ζ ∉ (algebraMap F K).range)
    (hρ : ρ ∈ (conjQuot F ζ).roots) : ρ ∉ (algebraMap F K).range := by
  intro h
  apply hζ
  rw [← minpoly.natDegree_eq_one_iff, ← minpoly_eq_of_mem_roots_conjQuot hρ]
  exact minpoly.natDegree_eq_one_iff.mpr h

omit [Fintype F] [Fintype K] [FiniteDimensional F K] in
theorem ne_zero_of_not_mem_range {ρ : K} (h : ρ ∉ (algebraMap F K).range) : ρ ≠ 0 := by
  rintro rfl
  exact h ⟨0, map_zero _⟩

/-- In a cubic extension, for `ζ` outside `F`, `ρ ↦ ρ ^ (2 ^ j)` is injective on the roots of
`conjQuot F ζ`. -/
theorem injOn_pow_two_pow_conjQuot (hfin : finrank F K = 3) {ζ : K}
    (hζ : ζ ∉ (algebraMap F K).range) (j : ℕ) :
    Set.InjOn (fun ρ => ρ ^ 2 ^ j) {ρ | ρ ∈ (conjQuot F ζ).roots} := by
  intro ρ₁ h₁ ρ₂ h₂ heq
  change ρ₁ ∈ (conjQuot F ζ).roots at h₁
  change ρ₂ ∈ (conjQuot F ζ).roots at h₂
  change ρ₁ ^ 2 ^ j = ρ₂ ^ 2 ^ j at heq
  have h₁out := not_mem_range_of_mem_roots_conjQuot hζ h₁
  have h₂out := not_mem_range_of_mem_roots_conjQuot hζ h₂
  have h₁0 := ne_zero_of_not_mem_range h₁out
  have h₂0 := ne_zero_of_not_mem_range h₂out
  set c := ρ₁ / ρ₂ with hc
  have hc0 : c ≠ 0 := div_ne_zero h₁0 h₂0
  have hcA : c ^ 2 ^ j = 1 := by
    rw [hc, div_pow, heq, div_self (pow_ne_zero _ h₂0)]
  obtain ⟨γ, hγ⟩ := mem_range_of_pow_two_pow_mem_range hfin hc0 (j := j)
    (by rw [hcA]; exact ⟨1, map_one _⟩)
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hγ
    exact hc0 hγ.symm
  have hmul : algebraMap F K γ * ρ₂ = ρ₁ := by rw [hγ, hc, div_mul_cancel₀ _ h₂0]
  have hroot : aeval (algebraMap F K γ * ρ₂) (minpoly F ρ₂) = 0 := by
    rw [hmul, minpoly_eq_of_mem_roots_conjQuot h₂, ← minpoly_eq_of_mem_roots_conjQuot h₁]
    exact minpoly.aeval F ρ₁
  have hprime : (finrank F K).Prime := by rw [hfin]; norm_num
  have h3 : γ ^ 3 = 1 := by
    have := pow_natDegree_minpoly_eq_one h₂0 hγ0 hroot
    rwa [natDegree_minpoly_of_prime hprime h₂out, hfin] at this
  have hγA : γ ^ 2 ^ j = 1 := by
    apply (algebraMap F K).injective
    rw [map_pow, hγ, hcA, map_one]
  have hγ1 : γ = 1 := by
    have := pow_gcd_eq_one.mpr ⟨hγA, h3⟩
    rwa [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_left j (by norm_num)), pow_one] at this
  rw [← hmul, hγ1, map_one, one_mul]

/-- In a cubic extension, for `ζ` outside `F`, the `2 ^ j`-th powers of the roots of
`conjQuot F ζ` avoid every set of base-field points. -/
theorem pow_two_pow_conjQuot_not_mem (hfin : finrank F K = 3) {ζ : K}
    (hζ : ζ ∉ (algebraMap F K).range) (j : ℕ) (P : Finset K)
    (hP : ∀ y ∈ P, y ∈ (algebraMap F K).range) :
    ∀ ρ ∈ (conjQuot F ζ).roots, ρ ^ 2 ^ j ∉ P := by
  intro ρ hρ hmem
  have hout := not_mem_range_of_mem_roots_conjQuot hζ hρ
  exact hout (mem_range_of_pow_two_pow_mem_range hfin (ne_zero_of_not_mem_range hout)
    (hP _ hmem))

omit [Fintype F] in
/-- `conjQuot F ζ` has at most `[K : F] - 1` roots in `K`. -/
theorem card_conjQuot_eval_eq_zero_le [DecidableEq K] (ζ : K) :
    (Finset.univ.filter fun β : K => (conjQuot F ζ).eval β = 0).card ≤ finrank F K - 1 := by
  have hsub : (Finset.univ.filter fun β : K => (conjQuot F ζ).eval β = 0) ⊆
      (conjQuot F ζ).roots.toFinset := by
    intro β hβ
    rw [Finset.mem_filter] at hβ
    rw [Multiset.mem_toFinset, mem_roots (conjQuot_ne_zero ζ)]
    exact hβ.2
  calc _ ≤ (conjQuot F ζ).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (conjQuot F ζ).roots := Multiset.toFinset_card_le _
    _ ≤ (conjQuot F ζ).natDegree := card_roots' _
    _ = (minpoly F ζ).natDegree - 1 := natDegree_conjQuot F ζ
    _ ≤ finrank F K - 1 := Nat.sub_le_sub_right (minpoly.natDegree_le ζ) 1

end Generic

/-! ## The Goldilocks cubic extension -/

/-- `hinj` of `hiding_hvzk_heights_fri` for `Fp3Model / GoldilocksField`, a first arity that
is a power of two, and `ζ` outside the base field. -/
theorem hinj_of_not_mem_range {ζ : Fp3Model}
    (hζ : ζ ∉ (algebraMap GoldilocksField Fp3Model).range) {rs : List (ℕ × Fp3Model)}
    {j : ℕ} (hA : mrArity rs 0 = 2 ^ j) :
    Set.InjOn (fun ρ => ρ ^ mrArity rs 0) {ρ | ρ ∈ (conjQuot GoldilocksField ζ).roots} := by
  rw [hA]
  exact injOn_pow_two_pow_conjQuot finrank_fp3Model hζ j

/-- `hdisj` of `hiding_hvzk_heights_fri` for `Fp3Model / GoldilocksField`, a first arity that
is a power of two, `ζ` outside the base field and layer-1 positions in the base field. -/
theorem hdisj_of_not_mem_range {ζ : Fp3Model}
    (hζ : ζ ∉ (algebraMap GoldilocksField Fp3Model).range) {rs : List (ℕ × Fp3Model)}
    {j : ℕ} (hA : mrArity rs 0 = 2 ^ j) (Pq : ℕ → Finset Fp3Model)
    (hP : ∀ y ∈ Pq 1, y ∈ (algebraMap GoldilocksField Fp3Model).range) :
    ∀ ρ ∈ (conjQuot GoldilocksField ζ).roots, ρ ^ mrArity rs 0 ∉ Pq 1 := by
  rw [hA]
  exact pow_two_pow_conjQuot_not_mem finrank_fp3Model hζ j (Pq 1) hP

/-- At most `2` folding challenges `β₀ ∈ Fp3Model` are roots of `conjQuot`. -/
theorem card_conjQuot_eval_eq_zero_le_fp3 [DecidableEq Fp3Model] (ζ : Fp3Model) :
    (Finset.univ.filter fun β : Fp3Model =>
      (conjQuot GoldilocksField ζ).eval β = 0).card ≤ 2 := by
  have := card_conjQuot_eval_eq_zero_le (F := GoldilocksField) ζ
  rwa [finrank_fp3Model] at this

/-- A uniform `β₀ ∈ Fp3Model` is a root of `conjQuot` with probability at most `2 / p ^ 3`. -/
theorem fp3_conjQuot_root_prob_le [DecidableEq Fp3Model] (ζ : Fp3Model) :
    ((Finset.univ.filter fun β : Fp3Model =>
      (conjQuot GoldilocksField ζ).eval β = 0).card : ℝ) / Fintype.card Fp3Model ≤
      2 / (Goldilocks.order : ℝ) ^ 3 := by
  rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hp : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    have := (Fact.out : Nat.Prime Goldilocks.order).pos
    positivity
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_conjQuot_eval_eq_zero_le_fp3 ζ)
    hp.le

end Cryptix.CertiFRI.P3
