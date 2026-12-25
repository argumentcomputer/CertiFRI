import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzk
import CryptixProofs.CertiFRI.P3.GoldilocksExt3Zk

/-!
# Honest-verifier zero knowledge over Goldilocks and its cubic extension

The instance of `hiding_hvzk` for `F = GoldilocksField`, `K = Fp3Model` and the query count of
`FriParams.ultraCompact400KBZk` (`55` queries) at the verifier's trace-height floor
`log N ≥ 9` (`min_zk_log_degree`).

* `card_ptSet_le`: the simulator's base points `xs ∪ g·xs` number at most `2 m`.
* `shapeOk_goldilocks`: a circuit whose trace generator has order `N = 2 ^ k`, `k ≥ 2`, with a
  monic denominator and at least one slice satisfies `ShapeOk`.
* `count_ultraCompact`: with at most `55` distinct query points and `k ≥ 9`, the opening count
  `2 · 3 + |xs ∪ g·xs| ≤ 6 + 110 = 116 ≤ 2 ^ 9 ≤ N` holds.
* `hiding_hvzk_goldilocks`: honest-verifier zero knowledge for such a circuit, for every
  challenge with `ζ` outside the base field and off the trace domain, distinct query points off
  the trace domain and off the roots of `Den`, and randomizer weights spanning `Fp3Model`;
  `Den(ζ) ≠ 0` follows from `Den` splitting over the base field (in the Rust prover `Den` is
  `X ^ N - 1`, which splits since `N` divides `2 ^ 32`).
* The challenge `ζ` lies in the base field with probability `1 / p²`
  (`fp3_baseField_prob_eq`, `P3/GoldilocksExt3Zk.lean`).
-/

namespace Cryptix.CertiFRI.Zk.Hiding

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk Polynomial Module

theorem card_ptSet_le {F K : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] {d WR m : ℕ}
    {C : Circuit F K d} (ch : Chal C WR m) : (ptSet ch).card ≤ 2 * m := by
  unfold ptSet
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (Finset.univ.image ch.xs).card ≤ m :=
    Finset.card_image_le.trans (by simp)
  have h2 : (Finset.univ.image (fun ℓ => C.g * ch.xs ℓ)).card ≤ m :=
    Finset.card_image_le.trans (by simp)
  omega

theorem shapeOk_goldilocks {d : ℕ} (C : Circuit GoldilocksField Fp3Model d) {k : ℕ} (hk : 2 ≤ k)
    (hN : C.N = 2 ^ k) (hord : orderOf C.g = 2 ^ k) (hDen : C.Den.Monic) (hS : 1 ≤ C.S) :
    ShapeOk C where
  prime := finrank_fp3Model_prime
  denMonic := hDen
  S_pos := hS
  N_pos := by rw [hN]; exact Nat.two_pow_pos k
  g_ne := twoAdic_ne_zero (N := C.N) (by rw [hN]; exact Nat.one_le_two_pow)
    (by rw [hN, ← hord]; exact pow_orderOf_eq_one C.g)
  g_pow := twoAdic_pow_ne_one_finrank hk hord
  g_N := by rw [hN, ← hord]; exact pow_orderOf_eq_one C.g

theorem count_ultraCompact {d WR m : ℕ} {C : Circuit GoldilocksField Fp3Model d}
    (ch : Chal C WR m) (hm : m ≤ 55) {k : ℕ} (hk : 9 ≤ k) (hN : C.N = 2 ^ k) :
    2 * finrank GoldilocksField Fp3Model + (ptSet ch).card ≤ C.N := by
  have h1 := card_ptSet_le ch
  have h2 : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
  rw [finrank_fp3Model, hN]
  omega

/-- **Honest-verifier zero knowledge of a hiding circuit over Goldilocks / `Fp3Model`** at the
query count of `ultraCompact400KBZk` and the verifier's floor `log N ≥ 9`. -/
theorem hiding_hvzk_goldilocks {d WR m : ℕ} (C : Circuit GoldilocksField Fp3Model d) {k : ℕ}
    (hk : 9 ≤ k) (hN : C.N = 2 ^ k) (hord : orderOf C.g = 2 ^ k) (hDen : C.Den.Monic)
    (hDenSplit : C.Den.Splits) (hS : 1 ≤ C.S) (ch : Chal C WR m) (hm : m ≤ 55)
    (hζ : ch.ζ ∉ (algebraMap GoldilocksField Fp3Model).range) (hζN : ch.ζ ^ C.N ≠ 1)
    (hxs : Function.Injective ch.xs) (hxN : ∀ ℓ, ch.xs ℓ ^ C.N ≠ 1)
    (hdenx : ∀ ℓ, C.Den.eval (ch.xs ℓ) ≠ 0)
    (hspan : Submodule.span GoldilocksField (Set.range ch.cR) = ⊤)
    (t : Fin C.w → GoldilocksField[X]) (hon : Honest C t) (y : View C WR m) :
    unifMass (realView C ch t) y = unifMass (assemble ch) y :=
  hiding_hvzk (shapeOk_goldilocks C (by omega) hN hord hDen hS)
    { ζ_out := hζ
      ζ_N := hζN
      xs_inj := hxs
      xs_N := hxN
      den_ζ := aeval_ne_zero_of_splits hDenSplit hDen.ne_zero hζ
      den_x := hdenx
      span := hspan
      count := count_ultraCompact ch hm hk hN } hon y

end Cryptix.CertiFRI.Zk.Hiding
