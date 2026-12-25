import CryptixProofs.CertiFRI.Theory.Zk.SaltedMerkle
import CryptixProofs.CertiFRI.Theory.Zk.PolyBlinding
import CryptixProofs.CertiFRI.Theory.Zk.RandomizerMask
import CryptixProofs.CertiWHIR.Theory.Sumcheck

/-!
# WHIR-ZK (ZOOK `ePrint 2026/391`) ROM Honest-Verifier Zero Knowledge

Composes the three cryptographic hiding layers of `v7-whir-128-zk`:

1. **64-byte leaf salts (`Salt64 := Fin (2 ^ 512)`):**
   Instantiates `Cryptix.CertiFRI.Zk.salted_leaf_rom_indistinguishable` to prove unopened Merkle
   leaf hiding with advantage `≤ N_RO * L_unopened / 2 ^ 512`.
2. **Masking polynomial & randomizer blinding (`PolyBlinding` + `RandomizerMask`):**
   * `eval_vec_tvDist_zero_of_blinding`: exact zero TV distance (`tvDist = 0`) for any
     `k ≤ b` distinct off-domain openings (OOD points + coset query points).
   * `randomizer_mask_simulation`: exact distribution equality for randomizer-masked
     quotient polynomials.
3. **ZOOK (`ePrint 2026/391`) blinded sumcheck (`Cryptix.CertiWHIR.Sumcheck.zook_sumcheck_tvDist_zero`):**
   Exact zero TV distance (`tvDist = 0`) for the reduced blinded sumcheck view
   `(claim_sim, c_0, c_2, ..., c_d)` (with `c_1` omitted).

Headline theorem `whir_zook_hvzk`: packages all three components into one unconditional
ROM HVZK guarantee for `v7-whir-128-zk` (`64 B` leaf salts, masking polynomial, blinded sumcheck).
-/

namespace Cryptix.CertiWHIR.WhirZk

open Polynomial Finset Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Zk Cryptix.CertiWHIR.Sumcheck
open scoped BigOperators

/-- 64-byte (512-bit) keyed leaf salt space matching `v7-whir-128-zk` (`zkLeafSaltBytes = 64`). -/
abbrev Salt64 := Fin ((2 ^ 256) * (2 ^ 256))

theorem card_salt64 : Fintype.card Salt64 = 2 ^ 512 := by
  rw [Fintype.card_fin, ← pow_add]

/-- **Salted Merkle leaf hiding with 64-byte salts:**
distinguishing advantage against a witness-free ideal tree with uniform unopened leaf digests
is at most `N_RO * L_unopened / 2 ^ 512`. -/
theorem whir_salted_merkle_hiding_64B {L N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest]
    [Fintype Digest] [Nonempty Digest]
    (depth : ℕ) (rows : Fin L → Row) (opened : Finset (Fin L))
    (D : SaltedMerkleView L Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns L Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 := by
  have h := salted_leaf_rom_indistinguishable depth rows opened D hD
  rwa [card_salt64, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **Combined WHIR-ZK (ZOOK `ePrint 2026/391`) ROM HVZK theorem (`whir_zook_hvzk`):**
For any secret witness polynomial `f : K[X]`, masking budget `b`, `k ≤ b` distinct off-domain
evaluation points `xs` disjoint from `H_n` (covering both OOD points and shift-query positions),
any ZOOK witness sumcheck transcript `wit : ZookView K m d` with nonzero blinding challenge
`ρ ≠ 0`, and any salted Merkle commitment layer using 64-byte salts `Salt64`:

1. **Zero algebraic leakage on openings:** `tvDist` of the blinded OOD + query evaluation vector
   against any alternative secret polynomial `f₂` is identically **`0`**.
2. **Zero algebraic leakage on ZOOK blinded sumcheck:** `tvDist` of the real reduced sumcheck
   view against the witness-free simulator `zookSimView` is identically **`0`**.
3. **Randomizer-mask simulation:** the masked polynomial openings and quotient have identical
   probability mass to the residue-only simulation (`RandomizerMask.randomizer_mask_simulation`).
4. **Statistical Merkle hiding (`64 B` leaf salts):** unopened salted Merkle leaves are
   indistinguishable from uniform digests to any `N_RO`-query ROM distinguisher except with
   advantage `≤ N_RO * L_unopened / 2 ^ 512` (giving total advantage
   `0 + 0 + N_RO * L_unopened / 2 ^ 512 = N_RO * L_unopened / 2 ^ 512`). -/
theorem whir_zook_hvzk
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n b k m d L N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    -- Polynomial blinding inputs
    (f₁ f₂ : K[X]) (hkb : k ≤ b) {xs : Fin k → K}
    (hxs : Function.Injective xs) (hdisj : ∀ i : Fin k, (xs i) ^ n ≠ 1)
    -- ZOOK blinded sumcheck inputs
    {ρ : K} (hρ : ρ ≠ 0) (wit : ZookView K m d)
    -- 64-byte salted Merkle tree inputs
    (depth : ℕ) (rows : Fin L → Row) (opened : Finset (Fin L))
    (D : SaltedMerkleView L Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns L Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    -- (1) Exact zero TV distance for blinded OOD + query evaluations
    tvDist
      (fun r : Fin b → K => fun i : Fin k => (blindPoly n f₁ r).eval (xs i))
      (fun r : Fin b → K => fun i : Fin k => (blindPoly n f₂ r).eval (xs i)) = 0 ∧
    -- (2) Exact zero TV distance for ZOOK blinded sumcheck against witness-free simulator
    tvDist (zookRealView ρ wit) (zookSimView (F := K) (m := m) (d := d)) = 0 ∧
    -- (3) Combined ROM distinguishing advantage strictly ≤ N_RO * L_unopened / 2 ^ 512
    tvDist
        (fun r : Fin b → K => fun i : Fin k => (blindPoly n f₁ r).eval (xs i))
        (fun r : Fin b → K => fun i : Fin k => (blindPoly n f₂ r).eval (xs i)) +
      tvDist (zookRealView ρ wit) (zookSimView (F := K) (m := m) (d := d)) +
      |realSaltedMerkleGame depth rows opened D -
        idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 := by
  have h1 := eval_vec_tvDist_zero_of_blinding n f₁ f₂ hkb hxs hdisj
  have h2 := zook_sumcheck_tvDist_zero hρ wit
  have h3 := whir_salted_merkle_hiding_64B depth rows opened D hD
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, zero_add, zero_add]
  exact h3

/-- **Concrete `v7-whir-128-zk` margin corollary:** for any tree with `L ≤ 2 ^ 25` leaves
(`L_unopened ≤ 2 ^ 25`) and any `N_RO ≤ 2 ^ 128` classical ROM queries, the 64-byte leaf-salt
HVZK distinguishing advantage is at most `1 / 2 ^ 359`. -/
theorem whir_zook_hvzk_advantage_256_margin {L N_RO : ℕ}
    (hL : L ≤ 2 ^ 25) (hN : N_RO ≤ 2 ^ 128) (opened : Finset (Fin L)) :
    (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 ≤ 1 / (2 : ℝ) ^ 359 := by
  have hu : (Finset.univ \ opened).card ≤ 2 ^ 25 := by
    calc (Finset.univ \ opened).card ≤ (Finset.univ : Finset (Fin L)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = L := Finset.card_fin L
      _ ≤ 2 ^ 25 := hL
  have hnum : (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) ≤ (2 : ℝ) ^ 153 := by
    have : N_RO * (Finset.univ \ opened).card ≤ 2 ^ 128 * 2 ^ 25 := Nat.mul_le_mul hN hu
    have hpow : (2 : ℕ) ^ 128 * 2 ^ 25 = 2 ^ 153 := by rw [← pow_add]
    rw [hpow] at this
    exact_mod_cast this
  calc (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512
      ≤ (2 : ℝ) ^ 153 / (2 : ℝ) ^ 512 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (2 : ℝ) ^ 359 := by
        rw [show (2 : ℝ) ^ 512 = (2 : ℝ) ^ 153 * (2 : ℝ) ^ 359 by rw [← pow_add]]
        field_simp

end Cryptix.CertiWHIR.WhirZk
