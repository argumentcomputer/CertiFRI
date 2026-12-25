import Cryptix.CertiFRI.P3.FixedKeygen
import CryptixProofs.CertiFRI.Exec.Stark.Arith
import CryptixProofs.CertiFRI.Theory.Ntt

/-!
# The fast low-degree extensions of the key generator compute the Lagrange interpolants

`Cryptix/CertiFRI/P3/FixedKeygen.lean` extends the fixed traces by two algorithms: the Lagrange formula
with precomputed nodes and barycentric weights (`baryMatrix`), and the radix-2 transform on a coset
(`cosetLde`). This file proves, for any executable field refining a field `K`, what their entries
are in `K`.

## Main results

* `toModel_prefixProds`, `toModel_powers`, `toModel_suffix`: the tables of products and powers.
* `toModel_batchInv`: batch inversion inverts every entry.
* `toModel_baryEntry`: an entry of `baryMatrix`'s rows is the Lagrange formula
  `Σ_i v_i Π_{k ≠ i} (x_i - x_k)⁻¹ (z - x_k)` (`lagrangeSum`), and `eval_interpolate_eq_lagrangeSum`
  identifies that with the value of `Lagrange.interpolate`.
* `toModel_nttGo` (**the transform**): `nttGo` computes `Σ_i a_i ρ ^ (i * j)` from a table of the
  powers of `ρ`, for every `ρ` with `ρ ^ (2 ^ (m - 1)) = -1`.
* `toModel_cosetLde` (**the coset extension**): for `G`, `G'` primitive roots of orders `2 ^ k`
  and `2 ^ (k + lb)`, entry `e` of `cosetLde` is the value at `S * G' ^ e` of the interpolant of
  the values `v r` at `G ^ r`.

## Assumptions

`r : Refines F K`. The transform needs the root conditions stated with it; the barycentric
weights need none.
-/

namespace Cryptix.CertiFRI.P3.FixedKeygenFast

open Cryptix.CertiFRI.P3.FixedKeygen Finset Polynomial

variable {F K : Type} [FieldOps F] [Field K] (r : Refines F K)

/-! ## Tables of products -/

theorem prefixProds_go_size (f : ℕ → F) :
    ∀ (k i : ℕ) (acc : F) (arr : Array F), (prefixProds.go f k i acc arr).size = arr.size + k + 1
  | 0, _, _, _ => by simp [prefixProds.go]
  | k + 1, i, acc, arr => by
    rw [prefixProds.go, prefixProds_go_size f k, Array.size_push]
    omega

theorem prefixProds_go_getD_lt (f : ℕ → F) :
    ∀ (k i : ℕ) (acc : F) (arr : Array F) (t : ℕ), t < arr.size →
      (prefixProds.go f k i acc arr).getD t 0 = arr.getD t 0
  | 0, _, acc, arr, t, ht => by
    simp [prefixProds.go, Array.getD_eq_getD_getElem?, Array.getElem?_push, ht.ne]
  | k + 1, i, acc, arr, t, ht => by
    rw [prefixProds.go, prefixProds_go_getD_lt f k _ _ _ t (by simp; omega)]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, ht.ne]

theorem toModel_prefixProds_go (f : ℕ → F) :
    ∀ (k i : ℕ) (acc : F) (arr : Array F) (t : ℕ), t ≤ k →
      r.toModel ((prefixProds.go f k i acc arr).getD (arr.size + t) 0) =
        r.toModel acc * ∏ j ∈ range t, r.toModel (f (i + j))
  | 0, _, acc, arr, t, ht => by
    obtain rfl : t = 0 := by omega
    simp [prefixProds.go, Array.getD_eq_getD_getElem?]
  | k + 1, i, acc, arr, 0, _ => by
    rw [prefixProds.go, prefixProds_go_getD_lt f k _ _ _ _ (by simp)]
    simp [Array.getD_eq_getD_getElem?]
  | k + 1, i, acc, arr, t + 1, ht => by
    rw [prefixProds.go, show arr.size + (t + 1) = (arr.push acc).size + t by simp; omega,
      toModel_prefixProds_go f k (i + 1) _ _ t (by omega), r.map_mul, prod_range_succ', add_zero]
    have h : ∏ j ∈ range t, r.toModel (f (i + 1 + j)) =
        ∏ j ∈ range t, r.toModel (f (i + (j + 1))) :=
      prod_congr rfl fun j _ => by rw [show i + 1 + j = i + (j + 1) by omega]
    rw [h]
    ring

/-- **The prefix products**: entry `i ≤ n` of `prefixProds f n` is `f 0 * ⋯ * f (i - 1)`. -/
theorem toModel_prefixProds (f : ℕ → F) {n i : ℕ} (hi : i ≤ n) :
    r.toModel ((prefixProds f n).getD i 0) = ∏ j ∈ range i, r.toModel (f j) := by
  have h := toModel_prefixProds_go r f n 0 1 (Array.mkEmpty (n + 1)) i hi
  have h0 : (Array.mkEmpty (n + 1) : Array F).size = 0 := rfl
  rw [h0, zero_add, r.map_one, one_mul] at h
  simp only [zero_add] at h
  exact h

/-- **The table of powers**: entry `i ≤ n` of `powers x n` is `x ^ i`. -/
theorem toModel_powers (x : F) {n i : ℕ} (hi : i ≤ n) :
    r.toModel ((powers x n).getD i 0) = r.toModel x ^ i := by
  rw [powers, toModel_prefixProds r _ hi, prod_const, card_range]

/-- **The suffix products**: entry `n - 1 - i` of the prefix products of `f` read backwards is
`f (i + 1) * ⋯ * f (n - 1)`, for `i < n`. -/
theorem toModel_suffix (f : ℕ → F) {n i : ℕ} (hi : i < n) :
    r.toModel ((prefixProds (fun k => f (n - 1 - k)) n).getD (n - 1 - i) 0) =
      ∏ j ∈ Ico (i + 1) n, r.toModel (f j) := by
  rw [toModel_prefixProds r _ (by omega), prod_Ico_eq_prod_range,
    ← prod_range_reflect (fun j => r.toModel (f (i + 1 + j)))]
  refine prod_congr (by congr 1; omega) fun j hj => ?_
  rw [mem_range] at hj
  congr 2
  omega

omit [FieldOps F] in
/-- A product over `k < n` with the factor of `i < n` replaced by one is the product below `i`
times the product above `i`. -/
theorem prod_range_ite_eq (g : ℕ → K) {n i : ℕ} (hi : i < n) :
    ∏ k ∈ range n, (if k = i then 1 else g k) =
      (∏ k ∈ range i, g k) * ∏ k ∈ Ico (i + 1) n, g k := by
  rw [← prod_range_mul_prod_Ico _ (show i + 1 ≤ n by omega), prod_range_succ,
    ite_eq_left_of_eq_true _ _ (eq_self i), mul_one]
  congr 1
  · exact prod_congr rfl fun k hk => ite_eq_right_of_eq_false _ _ (eq_false (by simp at hk; omega))
  · exact prod_congr rfl fun k hk => ite_eq_right_of_eq_false _ _ (eq_false (by simp at hk; omega))

omit [FieldOps F] in
/-- A product over `k < n` is its factor `i < n` times the product of the others. -/
theorem prod_range_eq_mul_ite (g : ℕ → K) {n i : ℕ} (hi : i < n) :
    ∏ k ∈ range n, g k = g i * ∏ k ∈ range n, (if k = i then 1 else g k) := by
  rw [prod_range_ite_eq g hi, ← prod_range_mul_prod_Ico _ (show i + 1 ≤ n by omega),
    prod_range_succ]
  ring

theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) {i : ℕ} (hi : i < n) (d : α) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [Array.getD_eq_getD_getElem?, hi]

/-! ## Batch inversion and barycentric weights -/

/-- **Batch inversion inverts every entry.** -/
theorem toModel_batchInv (a : Array F) {i : ℕ} (hi : i < a.size) :
    r.toModel ((batchInv a).getD i 0) = (r.toModel (a.getD i 0))⁻¹ := by
  unfold batchInv
  simp only
  split
  · simp [Array.getD_eq_getD_getElem?, hi, r.map_inv]
  · rename_i htot
    have hne : r.toModel ((prefixProds (fun k => a.getD k 0) a.size).getD a.size 0) ≠ 0 := by
      intro h0
      exact htot ((r.beq_iff _ _).mpr (by rw [h0, r.map_zero]))
    rw [toModel_prefixProds r _ le_rfl] at hne
    rw [getD_ofFn _ hi, r.map_mul, r.map_inv, r.map_mul, toModel_prefixProds r _ le_rfl,
      toModel_prefixProds r _ hi.le, toModel_suffix r (fun k => a.getD k 0) hi,
      ← prod_range_ite_eq _ hi]
    rw [prod_range_eq_mul_ite (fun k => r.toModel (a.getD k 0)) hi] at hne ⊢
    have h2 := right_ne_zero_of_mul hne
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ h2, mul_one,
      show a.getD i 0 = a.getInternal i hi from dite_eq_left hi]

/-- **The products of the other factors**: entry `i < n` of `othersProds n x z` is
`Π_{k ≠ i} (z - x k)`. -/
theorem toModel_othersProds (n : ℕ) (x : ℕ → F) (z : F) {i : ℕ} (hi : i < n) :
    r.toModel ((othersProds n x z).getD i 0) =
      ∏ k ∈ range n, if k = i then 1 else r.toModel z - r.toModel (x k) := by
  unfold othersProds
  simp only
  rw [getD_ofFn _ hi, r.map_mul, toModel_prefixProds r _ hi.le,
    toModel_suffix r (fun k => z - x k) hi, prod_range_ite_eq _ hi]
  simp only [r.map_sub]

theorem toModel_prodTo (f : ℕ → F) :
    ∀ n, r.toModel (prodTo f n) = ∏ i ∈ range n, r.toModel (f i)
  | 0 => by rw [prodTo, r.map_one, prod_range_zero]
  | n + 1 => by rw [prodTo, r.map_mul, toModel_prodTo f n, prod_range_succ]

theorem toModel_sumTo (f : ℕ → F) :
    ∀ n, r.toModel (sumTo f n) = ∑ i ∈ range n, r.toModel (f i)
  | 0 => by rw [sumTo, r.map_zero, sum_range_zero]
  | n + 1 => by rw [sumTo, r.map_add, toModel_sumTo f n, sum_range_succ]

/-- **The barycentric basis**: entry `i < n` of `baryBasis n x (baryWeights n x) z` is
`(Π_{k ≠ i} (x i - x k))⁻¹ * Π_{k ≠ i} (z - x k)`. -/
theorem toModel_baryBasis (n : ℕ) (x : ℕ → F) (z : F) {i : ℕ} (hi : i < n) :
    r.toModel ((baryBasis n x (baryWeights n x) z).getD i 0) =
      (∏ k ∈ range n, if k = i then 1 else r.toModel (x i) - r.toModel (x k))⁻¹ *
        ∏ k ∈ range n, if k = i then 1 else r.toModel z - r.toModel (x k) := by
  unfold baryBasis baryWeights
  simp only
  rw [getD_ofFn _ hi, r.map_mul, toModel_othersProds r n x z hi,
    toModel_batchInv r _ (by simpa using hi), getD_ofFn _ hi, toModel_prodTo]
  congr 2
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · simp [hk, r.map_one]
  · simp [hk, r.map_sub]

/-! ## The Lagrange formula -/

/-- The Lagrange formula `Σ_i v_i Π_{k ≠ i} (x_i - x_k)⁻¹ (z - x_k)` over `i, k < n`. -/
def lagrangeSum (n : ℕ) (x v : ℕ → K) (z : K) : K :=
  ∑ i ∈ range n, v i * ∏ k ∈ range n, if k = i then 1 else (x i - x k)⁻¹ * (z - x k)

omit [FieldOps F] in
/-- **The Lagrange formula is the value of the Lagrange interpolant.** -/
theorem eval_interpolate_eq_lagrangeSum (n : ℕ) (x v : ℕ → K) (z : K) :
    (Lagrange.interpolate (range n) x v).eval z = lagrangeSum n x v z := by
  rw [Lagrange.interpolate_apply, eval_finsetSum, lagrangeSum]
  refine sum_congr rfl fun i hi => ?_
  rw [eval_mul, eval_C, Lagrange.basis, eval_prod, ← prod_erase_mul _ _ hi]
  simp only [↓reduceIte, mul_one]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  rw [ite_eq_right_of_eq_false _ _ (eq_false (ne_of_mem_erase hk)), Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X,
    eval_C]

omit [FieldOps F] in
/-- The Lagrange formula over the same values on `range n` is the same. -/
theorem lagrangeSum_congr {n : ℕ} {x x' v v' : ℕ → K} {z : K} (hx : ∀ i < n, x i = x' i)
    (hv : ∀ i < n, v i = v' i) : lagrangeSum n x v z = lagrangeSum n x' v' z := by
  unfold lagrangeSum
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [hv i hi]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [hx i hi, hx k hk]

omit [FieldOps F] in
/-- The barycentric form of the Lagrange formula. -/
theorem lagrangeSum_eq_bary (n : ℕ) (x v : ℕ → K) (z : K) :
    lagrangeSum n x v z = ∑ i ∈ range n, v i *
      ((∏ k ∈ range n, if k = i then 1 else x i - x k)⁻¹ *
        ∏ k ∈ range n, if k = i then 1 else z - x k) := by
  unfold lagrangeSum
  refine sum_congr rfl fun i _ => ?_
  rw [← prod_inv_distrib, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- **An entry of the barycentric extension is the Lagrange formula**: the sum over the rows of
the values times the barycentric basis at `z`. -/
theorem toModel_baryEntry (n : ℕ) (x : ℕ → F) (v : ℕ → F) (z : F) :
    r.toModel (sumTo (fun i => v i * (baryBasis n x (baryWeights n x) z).getD i 0) n) =
      lagrangeSum n (fun i => r.toModel (x i)) (fun i => r.toModel (v i)) (r.toModel z) := by
  rw [toModel_sumTo, lagrangeSum_eq_bary]
  refine sum_congr rfl fun i hi => ?_
  rw [r.map_mul, toModel_baryBasis r n x z (mem_range.mp hi)]

/-! ## The transform -/

/-- **The radix-2 transform computes the evaluations at the powers of `ρ`**: with
`tw.getD (j * s) 0` the power `ρ ^ j` for `j < 2 ^ m`, and `ρ ^ (2 ^ (m - 1)) = -1` when
`0 < m`, entry `j < 2 ^ m` of `nttGo tw m s a` is `Σ_{i < 2 ^ m} a i * ρ ^ (i * j)`. -/
theorem toModel_nttGo (tw : Array F) :
    ∀ (m s : ℕ) (ρ : K) (a : Array F),
      (∀ j < 2 ^ m, r.toModel (tw.getD (j * s) 0) = ρ ^ j) →
      (∀ m', m = m' + 1 → ρ ^ 2 ^ m' = -1) →
      ∀ j < 2 ^ m, r.toModel ((nttGo tw m s a).getD j 0) =
        ∑ i ∈ range (2 ^ m), r.toModel (a.getD i 0) * ρ ^ (i * j)
  | 0, s, ρ, a, _, _, j, hj => by
    obtain rfl : j = 0 := by simpa using hj
    simp [nttGo, Array.getD_eq_getD_getElem?]
  | m + 1, s, ρ, a, htw, hneg, j, hj => by
    have htw' : ∀ j < 2 ^ m, r.toModel (tw.getD (j * (2 * s)) 0) = (ρ ^ 2) ^ j := by
      intro j hj
      rw [show j * (2 * s) = 2 * j * s by ring, htw (2 * j) (by rw [pow_succ]; omega),
        ← pow_mul, mul_comm 2 j]
    have hneg' : ∀ m', m = m' + 1 → (ρ ^ 2) ^ 2 ^ m' = -1 := by
      intro m' hm
      rw [← pow_mul, ← pow_succ', ← hm]
      exact hneg m rfl
    have he := toModel_nttGo tw m (2 * s) (ρ ^ 2)
      (Array.ofFn (n := 2 ^ m) fun i => a.getD (2 * i.val) 0) htw' hneg'
    have ho := toModel_nttGo tw m (2 * s) (ρ ^ 2)
      (Array.ofFn (n := 2 ^ m) fun i => a.getD (2 * i.val + 1) 0) htw' hneg'
    have hev : ∀ j, ∑ i ∈ range (2 ^ m),
        r.toModel ((Array.ofFn (n := 2 ^ m) fun i => a.getD (2 * i.val) 0).getD i 0) *
          (ρ ^ 2) ^ (i * j) = ∑ i ∈ range (2 ^ m), r.toModel (a.getD (2 * i) 0) *
          (ρ ^ 2) ^ (i * j) := fun j =>
      sum_congr rfl fun i hi => by rw [getD_ofFn _ (mem_range.mp hi)]
    have hod : ∀ j, ∑ i ∈ range (2 ^ m),
        r.toModel ((Array.ofFn (n := 2 ^ m) fun i => a.getD (2 * i.val + 1) 0).getD i 0) *
          (ρ ^ 2) ^ (i * j) = ∑ i ∈ range (2 ^ m), r.toModel (a.getD (2 * i + 1) 0) *
          (ρ ^ 2) ^ (i * j) := fun j =>
      sum_congr rfl fun i hi => by rw [getD_ofFn _ (mem_range.mp hi)]
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    rw [h2]
    simp only [nttGo]
    by_cases hlo : j < 2 ^ m
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by simpa using hlo),
        ← Array.getD_eq_getD_getElem?, getD_ofFn _ hlo, getD_ofFn _ hlo, r.map_add, r.map_mul,
        he j hlo, ho j hlo, hev, hod, htw j (by omega),
        Ntt.dft_split (fun i => r.toModel (a.getD i 0)) ρ (2 ^ m) j]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 ^ m := ⟨j - 2 ^ m, by omega⟩
      have hj' : j' < 2 ^ m := by omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by simp),
        ← Array.getD_eq_getD_getElem?, Array.size_ofFn, Nat.add_sub_cancel, getD_ofFn _ hj',
        getD_ofFn _ hj', r.map_sub, r.map_mul, he j' hj', ho j' hj', hev, hod,
        htw j' (by omega),
        Ntt.dft_split_high (fun i => r.toModel (a.getD i 0)) (hneg m rfl) j']

/-- **The coset extension computes the values of the interpolant.** With `twInv`, `twFwd` and
`shiftPows` the powers of `g⁻¹`, `g'` and `s`, `nInv` the inverse of `2 ^ k`, and `g`, `g'`
primitive roots of orders `2 ^ k` and `2 ^ (k + lb)` in `K`, entry `e < 2 ^ (k + lb)` of
`cosetLde` is the value at `s * g' ^ e` of the polynomial of degree below `2 ^ k` taking the
value `v r` at `g ^ r` for `r < 2 ^ k`. -/
theorem toModel_cosetLde (k lb : ℕ) (g g' s : F) (v : Array F)
    (hg : IsPrimitiveRoot (r.toModel g) (2 ^ k))
    (hg' : IsPrimitiveRoot (r.toModel g') (2 ^ (k + lb))) {e : ℕ} (he : e < 2 ^ (k + lb)) :
    r.toModel ((cosetLde k lb (powers g⁻¹ (2 ^ k)) (powers g' (2 ^ (k + lb)))
        (powers s (2 ^ k)) (fieldOfNat (2 ^ k))⁻¹ v).getD e 0) =
      (Lagrange.interpolate (range (2 ^ k)) (fun i => r.toModel g ^ i)
        (fun i => r.toModel (v.getD i 0))).eval (r.toModel s * r.toModel g' ^ e) := by
  have hn : 0 < 2 ^ k := by positivity
  have hle : 2 ^ k ≤ 2 ^ (k + lb) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Ntt.interpolate_eq_sum_coeff hg hn, Ntt.eval_sum_coeff_shift _ hle]
  unfold cosetLde
  simp only
  rw [toModel_nttGo r _ (k + lb) 1 (r.toModel g') _
    (fun j hj => by rw [mul_one, toModel_powers r _ hj.le])
    (fun m' hm => Ntt.neg_one_of_primitive (hm ▸ hg')) e he]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [getD_ofFn _ hi, ← pow_mul, mul_comm e i]
  congr 1
  split_ifs with hik
  · rw [r.map_mul, r.map_mul, r.map_inv, Cryptix.CertiFRI.Exec.Stark.toModel_fieldOfNat r,
      toModel_powers r _ hik.le,
      toModel_nttGo r _ k 1 (r.toModel g)⁻¹ v
        (fun j hj => by rw [mul_one, toModel_powers r _ hj.le, r.map_inv])
        (fun m' hm => Ntt.neg_one_of_primitive (hm ▸ hg.inv)) i hik]
  · exact r.map_zero

end Cryptix.CertiFRI.P3.FixedKeygenFast
