import Mathlib
import CryptixProofs.CertiFRI.Theory.Oracle.BadEvent
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced
import CryptixProofs.CertiFRI.Theory.Stark.Balance

/-!
# The failure events of completeness

An honest proof is rejected only when a random challenge lands in a small bad
set fixed by the statement. This file names these sets and bounds their
fractions of the challenge space.

## Contents

* `PointBad shift gen lb ks x`: `x` is a bad opening point for traces of the
  log heights `ks`: zero, a point of a trace domain (`x ^ 2 ^ k = 1`), or `x`
  or its successor `x * gen k` a point of the coset
  `shift · ⟨gen (k + lb)⟩` of the evaluation domain.
  `fractionLE_pointBad`: at most a fraction `pointBadCount lb ks / |K|` of the
  field is bad, since `(x * c) ^ N = 1` has at most `N` solutions for `c ≠ 0`
  (`fractionLE_mul_pow_eq_one`).
* `LookupBad items β γ`: some message has a vanishing denominator
  `β + ∑_i γ^i * args_i`. `fractionLE_lookupBad`: at most a fraction
  `items.length / |K|` of the pairs `(β, γ)` are bad, since for each `γ` and
  each message one `β` is. `lookupBad_iff_fpPoly`: the same event with the
  fingerprint polynomial `fpPoly`.
* `CompletenessChallenges K S`: the challenges completeness depends on, the
  pinning point `z₀`, the lookup challenges `β`, `γ`, and one out-of-domain
  point `ζ_h` for each of `S` shards. `ChallengesBad`: one of them lands in its
  bad set. `fractionLE_challengesBad`: the fractions of the coordinates add up,
  and `fractionLE_challengesBad_pointBad` is the closed form for the bad
  points above.
* `FractionLE.exists_mem_finset`: a union bound over a finset of indices.

The bound is a count over the tuple of challenges: a property of one
coordinate of a uniform tuple has the fraction of that coordinate. That the
challenges are uniform and independent, that is, a uniform element of
`CompletenessChallenges K S`, is the assumption of the model (the ideal
challenger); it is stated as a property of the tuple of challenges, not of a
hash function.
-/

namespace Cryptix.CertiFRI.Stark.Model

open Polynomial Cryptix.CertiFRI.Oracle

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-! ## A union bound over a finset -/

/-- A property that holds for one of the indices of a finset, each with
fraction at most `ε i`, has fraction at most the sum of the `ε i`. -/
theorem FractionLE.exists_mem_finset {β ι : Type*} [Fintype β] [DecidableEq ι]
    {p : ι → β → Prop} {ε : ι → ℝ} (s : Finset ι) (h : ∀ i ∈ s, FractionLE (p i) (ε i)) :
    FractionLE (fun b => ∃ i ∈ s, p i b) (∑ i ∈ s, ε i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine (FractionLE.false.mono_left fun b hb => ?_).mono_right (by simp)
    simp at hb
  | insert a s ha ih =>
    have hor := (h a (Finset.mem_insert_self a s)).or
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine (hor.mono_left fun b hb => ?_).mono_right (le_of_eq ?_)
    · obtain ⟨i, hi, hb⟩ := hb
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact .inl hb
      · exact .inr ⟨i, hi, hb⟩
    · rw [Finset.sum_insert ha]

/-! ## Bad opening points -/

/-- For `c ≠ 0` and `N > 0`, `(x * c) ^ N = 1` holds for at most `N` elements
`x`, the `N`-th roots of unity divided by `c`. -/
theorem fractionLE_mul_pow_eq_one {c : K} (hc : c ≠ 0) {N : ℕ} (hN : 0 < N) :
    FractionLE (fun x : K => (x * c) ^ N = 1) (N / Fintype.card K) := by
  have hcard : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(nthRoots N (1 : K)).toFinset.image (· * c⁻¹), ?_, fun x hx => ?_⟩
  · rw [div_mul_cancel₀ _ hcard, Nat.cast_le]
    exact Finset.card_image_le.trans
      ((Multiset.toFinset_card_le _).trans (card_nthRoots N (1 : K)))
  · refine Finset.mem_image.mpr ⟨x * c, ?_, by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]⟩
    rw [Multiset.mem_toFinset, mem_nthRoots hN]
    exact hx

/-- `x` is a bad opening point for traces of the log heights `ks`: zero, a point of a trace domain
(`x ^ 2 ^ k = 1`), or `x` or its successor `x * gen k` a point of the coset `shift · ⟨gen (k+lb)⟩`
(`(y * shift⁻¹) ^ 2 ^ (k + lb) = 1`). -/
def PointBad (shift : K) (gen : ℕ → K) (lb : ℕ) (ks : List ℕ) (x : K) : Prop :=
  x = 0 ∨ ∃ k ∈ ks, x ^ 2 ^ k = 1 ∨ (x * shift⁻¹) ^ 2 ^ (k + lb) = 1 ∨
    (x * gen k * shift⁻¹) ^ 2 ^ (k + lb) = 1

/-- The number of bad opening points `fractionLE_pointBad` counts: zero, and
for each log height `k` the `2 ^ k` points of the trace domain and twice the
`2 ^ (k + lb)` points of the coset. -/
def pointBadCount (lb : ℕ) (ks : List ℕ) : ℕ := 1 + (ks.map fun k => 2 ^ k + 2 * 2 ^ (k + lb)).sum

/-- At most a fraction `pointBadCount lb ks / |K|` of the field are bad
opening points. -/
theorem fractionLE_pointBad {shift : K} {gen : ℕ → K} {lb : ℕ} {ks : List ℕ}
    (hshift : shift ≠ 0) (hgen : ∀ k, gen k ≠ 0) :
    FractionLE (PointBad shift gen lb ks) (pointBadCount lb ks / Fintype.card K) := by
  have hone : ∀ k, FractionLE (fun x : K => x ^ 2 ^ k = 1 ∨ (x * shift⁻¹) ^ 2 ^ (k + lb) = 1 ∨
      (x * gen k * shift⁻¹) ^ 2 ^ (k + lb) = 1)
      (((2 ^ k + 2 * 2 ^ (k + lb) : ℕ) : ℝ) / Fintype.card K) := by
    intro k
    have h1 := (fractionLE_mul_pow_eq_one (K := K) one_ne_zero (Nat.two_pow_pos k)).mono_left
      fun x (hx : x ^ 2 ^ k = 1) => by rw [mul_one]; exact hx
    have h2 := fractionLE_mul_pow_eq_one (K := K) (inv_ne_zero hshift) (Nat.two_pow_pos (k + lb))
    have h3 := (fractionLE_mul_pow_eq_one (K := K) (mul_ne_zero (hgen k) (inv_ne_zero hshift))
      (Nat.two_pow_pos (k + lb))).mono_left
      fun x (hx : (x * gen k * shift⁻¹) ^ 2 ^ (k + lb) = 1) => by rw [← mul_assoc]; exact hx
    refine (h1.or (h2.or h3)).mono_right (le_of_eq ?_)
    push_cast
    ring
  have hall := (FractionLE.eq (0 : K)).or (FractionLE.exists_mem_list_nat ks _ fun k _ => hone k)
  refine hall.mono_right (le_of_eq ?_)
  rw [pointBadCount, Nat.cast_add, Nat.cast_one, add_div]

/-! ## Vanishing lookup denominators -/

/-- Some message has a vanishing denominator: `β + Σ_i γ^i · args_i = 0`. -/
def LookupBad (items : List (List K)) (β γ : K) : Prop :=
  ∃ args ∈ items, β + ∑ i ∈ Finset.range args.length, γ ^ i * args.getD i 0 = 0

omit [Fintype K] [DecidableEq K] in
/-- `LookupBad` with the fingerprint polynomial of each message. -/
theorem lookupBad_iff_fpPoly {items : List (List K)} {β γ : K} :
    LookupBad items β γ ↔ ∃ args ∈ items, β + (fpPoly args).eval γ = 0 := by
  simp only [LookupBad, eval_fpPoly_eq_sum]

/-- For each `γ`, one `β` makes `β + f γ` vanish: at most a fraction `1 / |K|`
of the pairs `(β, γ)`. -/
theorem fractionLE_add_eq_zero (f : K → K) :
    FractionLE (fun bg : K × K => bg.1 + f bg.2 = 0) (1 / Fintype.card K) := by
  have hcard : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨Finset.univ.image fun γ => (-f γ, γ), ?_, fun bg hbg => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc, one_div, inv_mul_cancel₀ hcard, one_mul]
    exact_mod_cast Finset.card_image_le.trans (Finset.card_univ (α := K)).le
  · refine Finset.mem_image.mpr ⟨bg.2, Finset.mem_univ _, Prod.ext ?_ rfl⟩
    exact (eq_neg_of_add_eq_zero_left hbg).symm

/-- At most a fraction `items.length / |K|` of the pairs `(β, γ)` give some
message a vanishing denominator. -/
theorem fractionLE_lookupBad (items : List (List K)) :
    FractionLE (fun bg : K × K => LookupBad items bg.1 bg.2)
      (items.length / Fintype.card K) := by
  refine ((FractionLE.exists_mem_list items fun args _ =>
    fractionLE_add_eq_zero fun γ =>
      ∑ i ∈ Finset.range args.length, γ ^ i * args.getD i 0).mono_left
    fun bg h => h).mono_right (le_of_eq ?_)
  rw [mul_one_div]

/-! ## The ideal challenger -/

/-- The challenges completeness depends on: `z₀`, `β`, `γ`, and `ζ_h` for each of `S` shards. -/
structure CompletenessChallenges (K : Type) (S : ℕ) where
  z0 : K
  beta : K
  gamma : K
  zeta : Fin S → K

namespace CompletenessChallenges

variable {S : ℕ}

/-- The challenges as a tuple. -/
def equivProd (K : Type) (S : ℕ) : CompletenessChallenges K S ≃ K × K × K × (Fin S → K) where
  toFun c := (c.z0, c.beta, c.gamma, c.zeta)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (CompletenessChallenges K S) :=
  Fintype.ofEquiv _ (equivProd K S).symm

end CompletenessChallenges

/-- One of the challenges lands in its bad set: `z₀` in `z0Bad`, the lookup
challenges give a vanishing denominator, or some `ζ_h` lies in `zetaBad h`. -/
def ChallengesBad {S : ℕ} (z0Bad : K → Prop) (items : List (List K))
    (zetaBad : Fin S → K → Prop) (c : CompletenessChallenges K S) : Prop :=
  z0Bad c.z0 ∨ LookupBad items c.beta c.gamma ∨ ∃ h, zetaBad h (c.zeta h)

/-- The fractions of the bad sets of the coordinates add up to a bound on the
fraction of bad tuples of challenges. -/
theorem fractionLE_challengesBad {S : ℕ} {z0Bad : K → Prop} {items : List (List K)}
    {zetaBad : Fin S → K → Prop} {ε0 : ℝ} {εz : Fin S → ℝ}
    (h0 : FractionLE z0Bad ε0) (hz : ∀ h, FractionLE (zetaBad h) (εz h)) :
    FractionLE (ChallengesBad z0Bad items zetaBad)
      (ε0 + items.length / Fintype.card K + ∑ h, εz h) := by
  let e := CompletenessChallenges.equivProd K S
  have bz0 : Cryptix.CertiFRI.Oracle.Balanced (fun c : CompletenessChallenges K S => c.z0) :=
    (Cryptix.CertiFRI.Oracle.Balanced.fst.comp (Cryptix.CertiFRI.Oracle.Balanced.of_equiv e)).congr
      fun _ => rfl
  have bbg : Cryptix.CertiFRI.Oracle.Balanced
      (fun c : CompletenessChallenges K S => (c.beta, c.gamma)) := by
    let e' : CompletenessChallenges K S ≃ (K × K) × (K × (Fin S → K)) :=
      { toFun := fun c => ((c.beta, c.gamma), (c.z0, c.zeta))
        invFun := fun t => ⟨t.2.1, t.1.1, t.1.2, t.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Cryptix.CertiFRI.Oracle.Balanced.fst.comp (Cryptix.CertiFRI.Oracle.Balanced.of_equiv e')).congr
      fun _ => rfl
  have bzeta : ∀ h, Cryptix.CertiFRI.Oracle.Balanced
      (fun c : CompletenessChallenges K S => c.zeta h) := fun h => by
    let e' : CompletenessChallenges K S ≃ (Fin S → K) × (K × K × K) :=
      { toFun := fun c => (c.zeta, (c.z0, c.beta, c.gamma))
        invFun := fun t => ⟨t.2.1, t.2.2.1, t.2.2.2, t.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ((Cryptix.CertiFRI.Oracle.Balanced.eval h).comp
      (Cryptix.CertiFRI.Oracle.Balanced.fst.comp (Cryptix.CertiFRI.Oracle.Balanced.of_equiv e'))).congr
      fun _ => rfl
  have hz0 := FractionLE.comap bz0 h0
  have hlk := FractionLE.comap bbg (fractionLE_lookupBad items)
  have hzeta := FractionLE.exists_mem_finset Finset.univ fun h _ => FractionLE.comap (bzeta h) (hz h)
  refine ((hz0.or (hlk.or hzeta)).mono_left fun c hc => ?_).mono_right (le_of_eq (by ring))
  rcases hc with hc | hc | ⟨h, hc⟩
  · exact .inl hc
  · exact .inr (.inl hc)
  · exact .inr (.inr ⟨h, Finset.mem_univ h, hc⟩)

/-- The bound of `fractionLE_challengesBad` for bad opening points `z₀` and
`ζ_h`, with log heights `ks0` and `ks h`, in closed form. -/
theorem fractionLE_challengesBad_pointBad {S : ℕ} {shift : K} {gen : ℕ → K} {lb : ℕ}
    {ks0 : List ℕ} {ks : Fin S → List ℕ} {items : List (List K)}
    (hshift : shift ≠ 0) (hgen : ∀ k, gen k ≠ 0) :
    FractionLE (ChallengesBad (PointBad shift gen lb ks0) items
        fun h => PointBad shift gen lb (ks h))
      ((pointBadCount lb ks0 + items.length + ∑ h, pointBadCount lb (ks h) : ℕ) /
        Fintype.card K) := by
  refine (fractionLE_challengesBad (fractionLE_pointBad hshift hgen)
    fun h => fractionLE_pointBad hshift hgen).mono_right (le_of_eq ?_)
  push_cast
  rw [add_div, add_div, Finset.sum_div]

end Cryptix.CertiFRI.Stark.Model
