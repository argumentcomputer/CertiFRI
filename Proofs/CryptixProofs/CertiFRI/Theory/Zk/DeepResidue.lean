import CryptixProofs.CertiFRI.Theory.Zk.ResidueSim
import CryptixProofs.CertiFRI.Theory.Zk.RandomizerMask

/-!
# Residues of the batched DEEP polynomial

The FRI input of the hiding prover is a `K`-linear combination of DEEP quotients
`(f - f(z)) / (X - z)` of base-field columns `f`, at `z = ζ` and `z = g * ζ`. With
`M = minpoly ζ * ∏ ℓ (X - xs ℓ) ∈ F[X]` and `M = (X - ζ) * M'` in `K[X]`, this file proves that
the residue of the combination modulo `M'` depends only on the values of the columns at `ζ`,
`g * ζ` and the query points `xs ℓ`: replacing every column by any base polynomial with the same
values changes the combination by a multiple of `M'`.

`M` and `M'` are `maskModulus ζ xs` and `maskQuot ζ xs` of `RandomizerMask.lean`.

* `maskModulus_dvd_sub`: equal values at `ζ` and at all `xs ℓ` make `M` divide the difference.
* `eval_maskQuot_ne_zero`: `M'(g * ζ) ≠ 0` when `g * ζ` is not a root of `minpoly ζ` and lies
  outside `F`.
* `maskQuot_dvd_deepBatch_sub`: the residue statement for a batch of columns opened at `ζ` and
  `g * ζ` and a batch of columns opened at `ζ` only.
-/

namespace Cryptix.CertiFRI.Zk

open Polynomial Module
open scoped BigOperators

section DeepResidue

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

theorem maskModulus_dvd_sub {m : ℕ} {ζ : K} {xs : Fin m → F}
    (hd : 2 ≤ finrank F K) (hz : (minpoly F ζ).natDegree = finrank F K)
    (hxs : Function.Injective xs) {f f' : F[X]} (hζ : aeval ζ f = aeval ζ f')
    (hx : ∀ ℓ, f.eval (xs ℓ) = f'.eval (xs ℓ)) :
    maskModulus ζ xs ∣ f - f' :=
  maskModulus_dvd hd hz hxs (by rw [map_sub, hζ, sub_self])
    (fun ℓ => by rw [eval_sub, hx ℓ, sub_self])

omit [FiniteDimensional F K] in
theorem eval_maskQuot_ne_zero {m : ℕ} {ζ z : K} {xs : Fin m → F}
    (hroot : aeval z (minpoly F ζ) ≠ 0) (hz : z ∉ (algebraMap F K).range) :
    (maskQuot ζ xs).eval z ≠ 0 := by
  intro h0
  have h1 := congrArg (eval z) (map_maskModulus_eq ζ xs)
  rw [eval_mul, h0, mul_zero, eval_map_algebraMap, maskModulus, map_mul, map_prod] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hroot h2
  · rw [Finset.prod_eq_zero_iff] at h2
    obtain ⟨ℓ, _, hℓ⟩ := h2
    apply hz
    refine ⟨xs ℓ, ?_⟩
    simp only [map_sub, aeval_X, aeval_C] at hℓ
    exact (sub_eq_zero.mp hℓ).symm

/-- The batched DEEP polynomial of columns `f` opened at `ζ` and `z₂` (weights `w₁`, `w₂`) and of
columns `c` opened at `ζ` only (weights `μ`). -/
noncomputable def deepBatch {ι κ : Type*} [Fintype ι] [Fintype κ] (ζ z₂ : K)
    (w₁ w₂ : ι → K) (μ : κ → K) (f : ι → F[X]) (c : κ → F[X]) : K[X] :=
  ∑ i, (C (w₁ i) * deepQuot (f i) ζ + C (w₂ i) * deepQuot (f i) z₂) +
    ∑ k, C (μ k) * deepQuot (c k) ζ

/-- **Residues of the batched DEEP polynomial.** Columns with the same values at `ζ`, at `z₂`
and at the query points give batched DEEP polynomials congruent modulo `M'`, provided
`M'(z₂) ≠ 0`. -/
theorem maskQuot_dvd_deepBatch_sub {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ} {ζ z₂ : K}
    {xs : Fin m → F} (hd : 2 ≤ finrank F K) (hz : (minpoly F ζ).natDegree = finrank F K)
    (hxs : Function.Injective xs) (hz₂ : (maskQuot ζ xs).eval z₂ ≠ 0)
    (w₁ w₂ : ι → K) (μ : κ → K) {f f' : ι → F[X]} {c c' : κ → F[X]}
    (hfζ : ∀ i, aeval ζ (f i) = aeval ζ (f' i)) (hfz : ∀ i, aeval z₂ (f i) = aeval z₂ (f' i))
    (hfx : ∀ i ℓ, (f i).eval (xs ℓ) = (f' i).eval (xs ℓ))
    (hcζ : ∀ k, aeval ζ (c k) = aeval ζ (c' k))
    (hcx : ∀ k ℓ, (c k).eval (xs ℓ) = (c' k).eval (xs ℓ)) :
    maskQuot ζ xs ∣ deepBatch ζ z₂ w₁ w₂ μ f c - deepBatch ζ z₂ w₁ w₂ μ f' c' := by
  have hM := map_maskModulus_eq ζ xs (F := F)
  have hcop : IsCoprime (maskQuot ζ xs) (X - C z₂) := isCoprime_X_sub_C_of_eval_ne hz₂
  have hf1 : ∀ i, maskQuot ζ xs ∣ deepQuot (f i) ζ - deepQuot (f' i) ζ := fun i =>
    dvd_deepQuot_sub_self hM (maskModulus_dvd_sub hd hz hxs (hfζ i) (hfx i)) (hfζ i)
  have hf2 : ∀ i, maskQuot ζ xs ∣ deepQuot (f i) z₂ - deepQuot (f' i) z₂ := fun i =>
    dvd_deepQuot_sub_of_coprime hM (maskModulus_dvd_sub hd hz hxs (hfζ i) (hfx i)) (hfz i) hcop
  have hc1 : ∀ k, maskQuot ζ xs ∣ deepQuot (c k) ζ - deepQuot (c' k) ζ := fun k =>
    dvd_deepQuot_sub_self hM (maskModulus_dvd_sub hd hz hxs (hcζ k) (hcx k)) (hcζ k)
  unfold deepBatch
  have e1 : (∑ i, (C (w₁ i) * deepQuot (f i) ζ + C (w₂ i) * deepQuot (f i) z₂) +
      ∑ k, C (μ k) * deepQuot (c k) ζ) -
      (∑ i, (C (w₁ i) * deepQuot (f' i) ζ + C (w₂ i) * deepQuot (f' i) z₂) +
      ∑ k, C (μ k) * deepQuot (c' k) ζ) =
      ∑ i, (C (w₁ i) * (deepQuot (f i) ζ - deepQuot (f' i) ζ) +
        C (w₂ i) * (deepQuot (f i) z₂ - deepQuot (f' i) z₂)) +
      ∑ k, C (μ k) * (deepQuot (c k) ζ - deepQuot (c' k) ζ) := by
    simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [e1]
  refine dvd_add (Finset.dvd_sum fun i _ => dvd_add ?_ ?_) (Finset.dvd_sum fun k _ => ?_)
  · exact dvd_mul_of_dvd_right (hf1 i) _
  · exact dvd_mul_of_dvd_right (hf2 i) _
  · exact dvd_mul_of_dvd_right (hc1 k) _

end DeepResidue

end Cryptix.CertiFRI.Zk
