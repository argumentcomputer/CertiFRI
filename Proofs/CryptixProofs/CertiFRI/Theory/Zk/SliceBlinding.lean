import Mathlib
import CryptixProofs.CertiFRI.Theory.Zk.PolyBlinding

/-!
# Telescoping blinding of base-field quotient slices

The hiding prover splits each base-field coordinate `Q` of the quotient, of degree `< S * N`,
into `S` slices `Q = Σ_s X ^ (s * N) * c_s` with `deg c_s < N`, and blinds them with
telescoping masks `ρ_0, …, ρ_{S-2}` of degree `< N` with uniform coefficients in the base
field `F`:
`c'_s = c_s - ρ_{s-1} + X ^ N * ρ_s` (`ρ_{-1} = ρ_{S-1} = 0`).
The verifier reads every `c'_s` at an out-of-domain point `ζ` of an extension `K` of `F` and at
base-field query points `xs ℓ`.

## Results

* `sliceOf N S p`: the coefficient blocks of `p`; `degree_sliceOf_lt` and `sum_sliceOf_eq`
  (`Σ_s X ^ (s * N) * sliceOf N S p s = p` when `degree p < S * N`).
* `baseSlice N S c ρ s`: the blinded slice `c'_s`; `baseSlice_sum_eq`: the blinded slices
  recombine to `Σ_s X ^ (s * N) * c_s` exactly.
* `aeval_baseSlice_zero`, `eval_baseSlice_zero`: `c'_0` at a point is the recombined value
  `Σ_s pt ^ (s * N) * c_s(pt)` minus `Σ_{s ≥ 1} pt ^ (s * N) * c'_s(pt)`.
* `baseSliceTail`: the `F`-linear map sending `ρ` to the values of the mask parts
  `-ρ_s + X ^ N * ρ_{s+1}` of the tail slices `s + 1 = 1, …, S - 1` at `ζ` and the `xs ℓ`;
  `baseSliceTail_surjective`: it is surjective once the single evaluation map
  `r ↦ (aeval ζ (polyOfFin r), (eval (xs ℓ) (polyOfFin r))_ℓ)` on `Fin N → F` is surjective.
  The system is triangular: the last tail slice carries `-ρ_{S-2}` alone, and each earlier
  one determines its mask from the next.
* `baseSlice_tail_uniform`: for every `c`, the tail values
  `(c'_s(ζ), (c'_s(xs ℓ))_ℓ)_{s = 1, …, S-1}` are exactly uniform on
  `Fin (S - 1) → K × (Fin m → F)` for uniform `ρ`.
* `baseSlice_tail_uniform_pi`: the same for `d` coordinates blinded with independent masks,
  jointly uniform on `Fin d → Fin (S - 1) → K × (Fin m → F)`.
-/

namespace Cryptix.CertiFRI.Zk

open Polynomial
open scoped BigOperators

section Telescope

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W]

/-- The telescoping tail map `ρ ↦ (-e (ρ j) + T (e (ρ (j + 1))))_j`, with `ρ k = 0`. -/
noncomputable def telescopeTailLin (e : V →ₗ[R] W) (T : W →ₗ[R] W) (k : ℕ) :
    (Fin k → V) →ₗ[R] (Fin k → W) where
  toFun ρ j := -e (ρ j) + if h : j.val + 1 < k then T (e (ρ ⟨j.val + 1, h⟩)) else 0
  map_add' ρ₁ ρ₂ := by
    funext j
    simp only [Pi.add_apply, map_add]
    split_ifs <;> abel
  map_smul' c ρ := by
    funext j
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    split_ifs <;> simp [smul_add]

theorem telescopeTailLin_apply (e : V →ₗ[R] W) (T : W →ₗ[R] W) (k : ℕ) (ρ : Fin k → V)
    (j : Fin k) :
    telescopeTailLin e T k ρ j =
      -e (ρ j) + if h : j.val + 1 < k then T (e (ρ ⟨j.val + 1, h⟩)) else 0 := rfl

/-- Back substitution for `telescopeTailLin`: entry `d` is the mask at index `k - 1 - d`. -/
private noncomputable def telescopeBackSub (e : V →ₗ[R] W) (T : W →ₗ[R] W) (inv : W → V)
    (k : ℕ) (y : Fin k → W) : ℕ → V
  | 0 => inv (-(if h : k - 1 < k then y ⟨k - 1, h⟩ else 0))
  | d + 1 =>
    inv (T (e (telescopeBackSub e T inv k y d)) -
      (if h : k - 2 - d < k then y ⟨k - 2 - d, h⟩ else 0))

/-- The telescoping tail map is surjective whenever `e` is. -/
theorem telescopeTailLin_surjective (e : V →ₗ[R] W) (he : Function.Surjective e)
    (T : W →ₗ[R] W) (k : ℕ) : Function.Surjective (telescopeTailLin e T k) := by
  intro y
  choose inv hinv using he
  let ρ : Fin k → V := fun j => telescopeBackSub e T inv k y (k - 1 - j.val)
  refine ⟨ρ, funext fun j => ?_⟩
  rw [telescopeTailLin_apply]
  by_cases hlast : j.val + 1 < k
  · rw [dite_eq_left hlast]
    have hidx : k - 1 - j.val = (k - 1 - (j.val + 1)) + 1 := by omega
    have hρj : ρ j = inv (T (e (ρ ⟨j.val + 1, hlast⟩)) - y j) := by
      change telescopeBackSub e T inv k y (k - 1 - j.val) = _
      rw [hidx, telescopeBackSub]
      have hj : k - 2 - (k - 1 - (j.val + 1)) = j.val := by omega
      have hlt : k - 2 - (k - 1 - (j.val + 1)) < k := by omega
      rw [dite_eq_left hlt]
      have hy : y ⟨k - 2 - (k - 1 - (j.val + 1)), hlt⟩ = y j := congrArg y (Fin.ext hj)
      rw [hy]
    rw [hρj, hinv]
    abel
  · rw [dite_eq_right hlast, add_zero]
    have hpos : k - 1 < k := by omega
    have hρj : ρ j = inv (-y j) := by
      change telescopeBackSub e T inv k y (k - 1 - j.val) = _
      have h0 : k - 1 - j.val = 0 := by omega
      rw [h0, telescopeBackSub, dite_eq_left hpos]
      have hy : y ⟨k - 1, hpos⟩ = y j := congrArg y (Fin.ext (by simp; omega))
      rw [hy]
    rw [hρj, hinv, neg_neg]

end Telescope

section SliceBlinding

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-! ### Slicing -/

/-- The `S` coefficient blocks of length `N` of `p`: block `s` holds the coefficients of
`X ^ (s * N + i)` for `i < N`. -/
noncomputable def sliceOf (N S : ℕ) (p : F[X]) (s : Fin S) : F[X] :=
  polyOfFin (fun i : Fin N => p.coeff (s.val * N + i.val))

theorem degree_sliceOf_lt (N S : ℕ) (p : F[X]) (s : Fin S) : (sliceOf N S p s).degree < N :=
  degree_polyOfFin_lt _

/-- The coefficient blocks of a polynomial of degree `< S * N` recombine to it. -/
theorem sum_sliceOf_eq (N S : ℕ) {p : F[X]} (hp : p.degree < ((S * N : ℕ) : WithBot ℕ)) :
    ∑ s : Fin S, X ^ (s.val * N) * sliceOf N S p s = p := by
  ext m
  rw [finsetSum_coeff]
  have hterm : ∀ s : Fin S, (X ^ (s.val * N) * sliceOf N S p s).coeff m =
      if s.val * N ≤ m ∧ m < s.val * N + N then p.coeff m else 0 := by
    intro s
    rw [coeff_X_pow_mul', sliceOf, coeff_polyOfFin]
    by_cases h1 : s.val * N ≤ m
    · by_cases h2 : m < s.val * N + N
      · rw [ite_eq_left h1, dite_eq_left (by omega), ite_eq_left ⟨h1, h2⟩]
        congr 1
        change s.val * N + (m - s.val * N) = m
        omega
      · rw [ite_eq_left h1, dite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
  simp_rw [hterm]
  by_cases hm : m < S * N
  · have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · simp [h] at hm
      · exact h
    have hq : m / N < S := by
      rw [Nat.div_lt_iff_lt_mul hN]
      exact hm
    rw [Finset.sum_eq_single ⟨m / N, hq⟩]
    · have h1 : m / N * N ≤ m := Nat.div_mul_le_self m N
      have h2 : m < m / N * N + N := by
        have := Nat.lt_div_mul_add (a := m) hN
        linarith
      simp [h1, h2]
    · intro s _ hs
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      apply hs
      apply Fin.ext
      change s.val = m / N
      exact (Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)).symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hz : p.coeff m = 0 := by
      rw [degree_lt_iff_coeff_zero] at hp
      exact hp m (by exact_mod_cast not_lt.mp hm)
    rw [hz]
    simp

/-! ### Blinded slices -/

/-- The mask `ρ_i` as a polynomial of degree `< N`, and `0` for `i ≥ S - 1`. -/
noncomputable def baseMask (N S : ℕ) (ρ : Fin (S - 1) → Fin N → F) (i : ℕ) : F[X] :=
  if h : i < S - 1 then polyOfFin (ρ ⟨i, h⟩) else 0

/-- The blinded slice `c'_s = c_s - ρ_{s-1} + X ^ N * ρ_s`, with `ρ_{-1} = ρ_{S-1} = 0`. -/
noncomputable def baseSlice (N S : ℕ) (c : Fin S → F[X]) (ρ : Fin (S - 1) → Fin N → F)
    (s : Fin S) : F[X] :=
  c s - (if s.val = 0 then 0 else baseMask N S ρ (s.val - 1)) + X ^ N * baseMask N S ρ s.val

/-- The blinded slices recombine to the unblinded quotient exactly. -/
theorem baseSlice_sum_eq (N S : ℕ) (c : Fin S → F[X]) (ρ : Fin (S - 1) → Fin N → F) :
    ∑ s : Fin S, X ^ (s.val * N) * baseSlice N S c ρ s = ∑ s : Fin S, X ^ (s.val * N) * c s := by
  let g : ℕ → F[X] := fun i => if i = 0 then 0 else X ^ (i * N) * baseMask N S ρ (i - 1)
  have hterm : ∀ s : Fin S, X ^ (s.val * N) * baseSlice N S c ρ s =
      X ^ (s.val * N) * c s + (g (s.val + 1) - g s.val) := by
    intro s
    unfold baseSlice
    have hsucc : g (s.val + 1) = X ^ (s.val * N) * (X ^ N * baseMask N S ρ s.val) := by
      dsimp only [g]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Nat.add_mul, one_mul, pow_add, mul_assoc]
    have hcur : g s.val =
        X ^ (s.val * N) * (if s.val = 0 then 0 else baseMask N S ρ (s.val - 1)) := by
      dsimp only [g]
      split_ifs <;> ring
    rw [hsucc, hcur]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have htele : ∑ s : Fin S, (g (s.val + 1) - g s.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => g (i + 1) - g i) S, Finset.sum_range_sub g S]
    have hg0 : g 0 = 0 := by simp [g]
    have hgtop : g S = 0 := by
      simp only [g, baseMask]
      split_ifs with h1 h2
      · rfl
      · exfalso; omega
      · simp
    rw [hg0, hgtop, sub_zero]
  rw [htele, add_zero]

/-- Slice `0` at any point `x` of an `F`-algebra is the recombined value minus the shifted
values of the tail slices. -/
theorem aeval_baseSlice_zero {A : Type*} [CommRing A] [Algebra F A] (N S : ℕ) (hS : 1 ≤ S)
    (c : Fin S → F[X]) (ρ : Fin (S - 1) → Fin N → F) (x : A) :
    aeval x (baseSlice N S c ρ ⟨0, hS⟩) =
      ∑ s : Fin S, x ^ (s.val * N) * aeval x (c s) -
        ∑ j : Fin (S - 1), x ^ ((j.val + 1) * N) *
          aeval x (baseSlice N S c ρ ⟨j.val + 1, by omega⟩) := by
  have hsum := congrArg (aeval x) (baseSlice_sum_eq N S c ρ)
  simp only [map_sum, map_mul, map_pow, aeval_X] at hsum
  have hS' : S = (S - 1) + 1 := by omega
  let e : Fin ((S - 1) + 1) ≃ Fin S := finCongr hS'.symm
  have hsplit : ∑ s : Fin S, x ^ (s.val * N) * aeval x (baseSlice N S c ρ s) =
      aeval x (baseSlice N S c ρ ⟨0, hS⟩) +
        ∑ j : Fin (S - 1), x ^ ((j.val + 1) * N) *
          aeval x (baseSlice N S c ρ ⟨j.val + 1, by omega⟩) := by
    rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
    have he : e 0 = ⟨0, hS⟩ := Fin.ext rfl
    rw [he]
    simp only [zero_mul, pow_zero, one_mul, add_right_inj]
    rfl
  rw [hsplit] at hsum
  exact eq_sub_of_add_eq hsum

/-- Slice `0` at a base-field point. -/
theorem eval_baseSlice_zero (N S : ℕ) (hS : 1 ≤ S) (c : Fin S → F[X])
    (ρ : Fin (S - 1) → Fin N → F) (x : F) :
    (baseSlice N S c ρ ⟨0, hS⟩).eval x =
      ∑ s : Fin S, x ^ (s.val * N) * (c s).eval x -
        ∑ j : Fin (S - 1), x ^ ((j.val + 1) * N) *
          (baseSlice N S c ρ ⟨j.val + 1, by omega⟩).eval x := by
  have h := aeval_baseSlice_zero (A := F) N S hS c ρ x
  simpa only [coe_aeval_eq_eval] using h

/-! ### Values at `ζ` and the base points -/

variable {m : ℕ}

/-- The values of a base-field polynomial at `ζ ∈ K` and at the base points `xs ℓ`. -/
noncomputable def ptEval (ζ : K) (xs : Fin m → F) : F[X] →ₗ[F] K × (Fin m → F) :=
  (aeval ζ : F[X] →ₐ[F] K).toLinearMap.prod
    (LinearMap.pi fun ℓ => (aeval (xs ℓ) : F[X] →ₐ[F] F).toLinearMap)

theorem ptEval_apply (ζ : K) (xs : Fin m → F) (p : F[X]) :
    ptEval ζ xs p = (aeval ζ p, fun ℓ => p.eval (xs ℓ)) := by
  refine Prod.ext rfl (funext fun ℓ => ?_)
  change aeval (xs ℓ) p = _
  rw [coe_aeval_eq_eval]

/-- Multiplication of the values at `ζ` by `ζ ^ N` and at `xs ℓ` by `xs ℓ ^ N`: the values of
`X ^ N * p` in terms of those of `p`. -/
noncomputable def ptShift (ζ : K) (xs : Fin m → F) (N : ℕ) :
    K × (Fin m → F) →ₗ[F] K × (Fin m → F) where
  toFun w := (ζ ^ N * w.1, fun ℓ => xs ℓ ^ N * w.2 ℓ)
  map_add' a b := by
    refine Prod.ext ?_ (funext fun ℓ => ?_) <;> simp [mul_add]
  map_smul' c w := by
    refine Prod.ext ?_ (funext fun ℓ => ?_)
    · simp
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring

theorem ptEval_X_pow_mul (ζ : K) (xs : Fin m → F) (N : ℕ) (p : F[X]) :
    ptEval ζ xs (X ^ N * p) = ptShift ζ xs N (ptEval ζ xs p) := by
  rw [ptEval_apply, ptEval_apply]
  refine Prod.ext ?_ (funext fun ℓ => ?_) <;> simp [ptShift]

/-- The values at `ζ` and the `xs ℓ` of the polynomial with coefficients `r : Fin N → F`. -/
noncomputable def baseEval (ζ : K) (xs : Fin m → F) (N : ℕ) :
    (Fin N → F) →ₗ[F] K × (Fin m → F) :=
  (ptEval ζ xs).comp (polyOfFinLin N)

theorem baseEval_apply (ζ : K) (xs : Fin m → F) (N : ℕ) (r : Fin N → F) :
    baseEval ζ xs N r = (aeval ζ (polyOfFin r), fun ℓ => (polyOfFin r).eval (xs ℓ)) :=
  ptEval_apply ζ xs (polyOfFin r)

theorem ptEval_baseMask (ζ : K) (xs : Fin m → F) (N S : ℕ) (ρ : Fin (S - 1) → Fin N → F)
    (i : ℕ) :
    ptEval ζ xs (baseMask N S ρ i) =
      if h : i < S - 1 then baseEval ζ xs N (ρ ⟨i, h⟩) else 0 := by
  unfold baseMask
  split_ifs
  · rfl
  · exact map_zero _

/-- The values of the mask parts `-ρ_s + X ^ N * ρ_{s+1}` of the tail slices `s + 1`. -/
noncomputable def baseSliceTail (ζ : K) (xs : Fin m → F) (N S : ℕ) :
    (Fin (S - 1) → Fin N → F) →ₗ[F] (Fin (S - 1) → K × (Fin m → F)) :=
  telescopeTailLin (baseEval ζ xs N) (ptShift ζ xs N) (S - 1)

theorem baseSliceTail_apply (ζ : K) (xs : Fin m → F) (N S : ℕ) (ρ : Fin (S - 1) → Fin N → F)
    (s : Fin (S - 1)) :
    baseSliceTail ζ xs N S ρ s =
      ptEval ζ xs (-baseMask N S ρ s.val + X ^ N * baseMask N S ρ (s.val + 1)) := by
  rw [map_add, map_neg, ptEval_X_pow_mul, ptEval_baseMask, ptEval_baseMask, dite_eq_left s.isLt]
  simp only [baseSliceTail, telescopeTailLin_apply, Fin.eta]
  split_ifs <;> simp

/-- Surjectivity of the tail map, from surjectivity of the single evaluation map. -/
theorem baseSliceTail_surjective {ζ : K} {xs : Fin m → F} {N : ℕ}
    (hev : Function.Surjective (fun r : Fin N → F =>
      (aeval ζ (polyOfFin r), fun ℓ => (polyOfFin r).eval (xs ℓ)))) (S : ℕ) :
    Function.Surjective (baseSliceTail ζ xs N S) := by
  refine telescopeTailLin_surjective _ (fun y => ?_) _ _
  obtain ⟨r, hr⟩ := hev y
  exact ⟨r, (baseEval_apply ζ xs N r).trans hr⟩

/-- The values of a tail slice split into those of the witness slice and of its mask part. -/
theorem ptEval_baseSlice_succ (ζ : K) (xs : Fin m → F) (N S : ℕ) (c : Fin S → F[X])
    (ρ : Fin (S - 1) → Fin N → F) (s : Fin (S - 1)) :
    ptEval ζ xs (baseSlice N S c ρ ⟨s.val + 1, by omega⟩) =
      ptEval ζ xs (c ⟨s.val + 1, by omega⟩) + baseSliceTail ζ xs N S ρ s := by
  rw [baseSliceTail_apply, ← map_add]
  congr 1
  simp only [baseSlice, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  ring

/-- **Tail slices are uniform.** For every choice of witness slices `c`, the values of the
blinded tail slices `1, …, S - 1` at `ζ` and the `xs ℓ` are exactly uniform on
`Fin (S - 1) → K × (Fin m → F)` over uniform base-field masks `ρ`. -/
theorem baseSlice_tail_uniform [Fintype F] [Fintype K] {N S : ℕ} {ζ : K} {xs : Fin m → F}
    (hev : Function.Surjective (fun r : Fin N → F =>
      (aeval ζ (polyOfFin r), fun ℓ => (polyOfFin r).eval (xs ℓ))))
    (c : Fin S → F[X]) :
    IsUniformPushforward (fun ρ : Fin (S - 1) → Fin N → F => fun s : Fin (S - 1) =>
      (aeval ζ (baseSlice N S c ρ ⟨s.val + 1, by omega⟩),
        fun ℓ => (baseSlice N S c ρ ⟨s.val + 1, by omega⟩).eval (xs ℓ))) := by
  have heq : (fun ρ : Fin (S - 1) → Fin N → F => fun s : Fin (S - 1) =>
      (aeval ζ (baseSlice N S c ρ ⟨s.val + 1, by omega⟩),
        fun ℓ => (baseSlice N S c ρ ⟨s.val + 1, by omega⟩).eval (xs ℓ))) =
      fun ρ => (fun s : Fin (S - 1) => ptEval ζ xs (c ⟨s.val + 1, by omega⟩)) +
        baseSliceTail ζ xs N S ρ := by
    funext ρ s
    rw [Pi.add_apply, ← ptEval_baseSlice_succ, ptEval_apply]
  rw [heq]
  exact isUniformPushforward_of_linear_surj _ (baseSliceTail_surjective hev S) _

/-- **Tail slices of `d` coordinates are jointly uniform.** Each base-field coordinate `j` of
the quotient has its own witness slices `c j` and independent masks `ρ j`; the tail values of
all coordinates are exactly uniform on `Fin d → Fin (S - 1) → K × (Fin m → F)`. -/
theorem baseSlice_tail_uniform_pi [Fintype F] [Fintype K] {d N S : ℕ} {ζ : K}
    {xs : Fin m → F}
    (hev : Function.Surjective (fun r : Fin N → F =>
      (aeval ζ (polyOfFin r), fun ℓ => (polyOfFin r).eval (xs ℓ))))
    (c : Fin d → Fin S → F[X]) :
    IsUniformPushforward (fun ρ : Fin d → Fin (S - 1) → Fin N → F =>
      fun j : Fin d => fun s : Fin (S - 1) =>
        (aeval ζ (baseSlice N S (c j) (ρ j) ⟨s.val + 1, by omega⟩),
          fun ℓ => (baseSlice N S (c j) (ρ j) ⟨s.val + 1, by omega⟩).eval (xs ℓ))) :=
  isUniformPushforward_pi (Ω := fun _ => Fin (S - 1) → Fin N → F)
    (α := fun _ => Fin (S - 1) → K × (Fin m → F))
    (fun j (ρj : Fin (S - 1) → Fin N → F) (s : Fin (S - 1)) =>
      (aeval ζ (baseSlice N S (c j) ρj ⟨s.val + 1, by omega⟩),
        fun ℓ => (baseSlice N S (c j) ρj ⟨s.val + 1, by omega⟩).eval (xs ℓ)))
    (fun j => baseSlice_tail_uniform hev (c j))

end SliceBlinding

end Cryptix.CertiFRI.Zk
