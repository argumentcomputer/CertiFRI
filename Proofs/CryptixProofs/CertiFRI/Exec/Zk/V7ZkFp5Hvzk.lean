import Cryptix.Merkle.Blake2b8Way
import CryptixProofs.CertiFRI.Exec.Zk.V6ZkHvzk
import CryptixProofs.CertiFRI.P3.GoldilocksExt5

/-!
# Formal Honest-Verifier Zero-Knowledge (HVZK) for Protocol `v7-zk` over `Fp5Model` + `Salt64` + `Digest64`

Instantiates the Protocol `v6-zk` / `v7-zk` algebraic blinding stack (`Theory/Zk/PolyBlinding.lean`,
`Exec/Zk/V6ZkHvzk.lean`) and ROM salted-Merkle hiding theorem (`Theory/Zk/SaltedMerkle.lean`)
concretely over the genuine Protocol `v7-zk` cryptographic primitives:

* **Quintic Goldilocks extension `Fp5Model`** (`GF(p)[X] / (X^5 - 3)`, `|Fp5Model| = p^5 ≈ 2^320`),
* **64-byte keyed leaf salts `Cryptix.Merkle.Blake2b8Way.Salt64`** (`Fintype.card = 2^512`),
* **64-byte RFC 7693 `BLAKE2b-512` digests `Digest64`** (`Fintype.card = 2^512`).

## Main Theorems

1. **`fp5_coset_disjoint_from_trace`:**
   Using `Fp5Model.embedHom` and `goldilocks_coset_disjoint_from_trace` (`7 ^ (2 ^ 32) ≠ 1`),
   proves that the entire `v7-zk` LDE coset `7 * H_{2^h}` is strictly disjoint from every
   trace subgroup `H_{2^logN}` (`logN, h ≤ 32`) inside `Fp5Model`.
2. **`v7Zk_salt64_card`:**
   Equips the shipped `v7-zk` 64-byte leaf salt type `Cryptix.Merkle.Blake2b8Way.Salt64` with
   `Fintype` and proves `Fintype.card Salt64 = 2 ^ 512`.
3. **`goldilocksExt5_v7Zk_hvzk_salt64`** (and unindexed-leaf twin
   `goldilocksExt5_v7Zk_hvzk_unindexed_salt64`):
   Generic `v7-zk` ROM HVZK over `Fp5Model`, `Salt64`, and `Digest64`, proving:
   * exact zero total-variation distance (`tvDist = 0`) between the real algebraic prover
     and the witness-free algebraic simulator `v6ZkAlgSimulator`, AND
   * full ROM distinguishing advantage `≤ (N_RO : ℝ) * (L_unopened : ℝ) / (2 : ℝ) ^ 512`
     for every adaptive `N_RO`-query ROM distinguisher `D`.
4. **Contractive `CDHZ25` Protocol `v7-zk` Profile Corollaries:**
   * **`goldilocksExt5_v7Zk_lb3_hvzk_salt64`**: `lb = 3, mla = 4, lfp = 8, q = 187, qpow = 28`,
     explicit blinding budget `2 * 187 * 16 + 2 = 5986 ≤ 2 ^ logTraceHeight` for
     `logTraceHeight ≥ 13`, exact algebraic `tvDist = 0`, and `≤ 1 / 2 ^ 355` distinguishing
     advantage for `N_RO ≤ 2 ^ 128` and `L_unopened ≤ 2 ^ 29`.
   * **`goldilocksExt5_v7Zk_lb4_ep1_hvzk_salt64`**: `lb = 4, mla = 3, lfp = 8, q = 136, qpow = 28`,
     explicit blinding budget `2 * 136 * 8 + 2 = 2178 ≤ 2 ^ logTraceHeight` for
     `logTraceHeight ≥ 12`, exact algebraic `tvDist = 0`, and `≤ 1 / 2 ^ 355` distinguishing
     advantage for `N_RO ≤ 2 ^ 128` and `L_unopened ≤ 2 ^ 29`.
-/

set_option autoImplicit false

namespace Cryptix.CertiFRI.P3.Exec

open Polynomial Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.Merkle.Blake2b8Way (Salt64)

/-! ## Section 1: `Fp5Model` Coset Disjointness, `Salt64` Cardinality & `V6ZkAlgView` Finiteness -/

section V7ZkPrimitives

/-- **Quintic Extension (`Fp5Model`) Coset Disjointness Theorem (`fp5_coset_disjoint_from_trace`):**
for ANY trace log-height `logN ≤ 32`, ANY LDE domain log-height `h ≤ 32`, and ANY element
`d` of the Goldilocks two-adic subgroup `H_{2^h}` (`d ^ (2 ^ h) = 1`), the embedded `v7-zk`
LDE coset point `Fp5Model.embedHom 7 * Fp5Model.embedHom d` lies strictly outside every trace
subgroup `H_{2^logN}` inside `Fp5Model`. -/
theorem fp5_coset_disjoint_from_trace {logN h : ℕ} (hlogN : logN ≤ 32) (hh : h ≤ 32)
    {d : GoldilocksField} (hd : d ^ (2 ^ h) = 1) :
    (Fp5Model.embedHom 7 * Fp5Model.embedHom d) ^ (2 ^ logN) ≠ 1 := by
  have hd32 : d ^ (2 ^ 32) = 1 := by
    obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 hh
    rw [hk, pow_mul, hd, one_pow]
  intro h1
  have hem : Fp5Model.embedHom (((7 : GoldilocksField) * d) ^ (2 ^ logN)) =
      Fp5Model.embedHom 1 := by
    rw [map_pow, map_mul, map_one]
    exact h1
  exact goldilocks_coset_disjoint_from_trace hlogN hd32 (Fp5Model.embedHom_injective hem)

/-- Equivalence between the shipped Protocol `v7-zk` 64-byte leaf salt
(`Cryptix.Merkle.Blake2b8Way.Salt64`) and `Digest64` (`8 × UInt64`). -/
def v7ZkSalt64EquivDigest64 : Salt64 ≃ Digest64 where
  toFun s := s.data
  invFun d := ⟨d⟩
  left_inv s := by cases s; rfl
  right_inv _ := rfl

noncomputable instance instFintypeV7ZkSalt64 : Fintype Salt64 :=
  Fintype.ofEquiv Digest64 v7ZkSalt64EquivDigest64.symm

/-- Exact cardinality of the shipped Protocol `v7-zk` 64-byte leaf salt space (`Salt64`):
`2 ^ 512`. -/
theorem v7Zk_salt64_card : Fintype.card Salt64 = 2 ^ 512 := by
  rw [Fintype.card_congr v7ZkSalt64EquivDigest64, card_digest64]

/-- Equivalence between `V6ZkAlgView K P ch` and the nested product of its 14 fields,
synthesizing `Fintype (V6ZkAlgView K P ch)` automatically whenever `[Fintype K]`. -/
def v6ZkAlgViewEquiv {K : Type} [DecidableEq K] (P : V6ZkParams) (ch : V6ZkChallenges K P) :
    V6ZkAlgView K P ch ≃
      (Fin P.numMainCols → K) ×
      (Fin P.numMainCols → K) ×
      (Fin P.numMainCols → Fin ch.numOpenings → K) ×
      (Fin P.numLogupCols → K) ×
      (Fin P.numLogupCols → K) ×
      (Fin P.numLogupCols → Fin ch.numOpenings → K) ×
      (Fin (P.numCircuits - 1) → K) ×
      (Fin (P.numCircuits - 1) → K) ×
      (Fin (P.numCircuits - 1) → Fin ch.numOpenings → K) ×
      (Fin (2 * P.halfQuotientSlices) → K) ×
      (Fin (2 * P.halfQuotientSlices) → Fin ch.numOpenings → K) ×
      K ×
      FriRoundSiblingEvals K P.arities P.numQueries ×
      (Fin P.finalPolyLen → K) where
  toFun v :=
    (v.mainOodCur, v.mainOodNext, v.mainFriOpenings,
     v.logupOodCur, v.logupOodNext, v.logupFriOpenings,
     v.maskedInterAccs, v.maskPolyOod, v.maskPolyFri,
     v.quotientOodSlices, v.quotientFriSlices,
     v.randomizerOod, v.friSiblingOpenings, v.finalPoly)
  invFun t :=
    { mainOodCur := t.1
      mainOodNext := t.2.1
      mainFriOpenings := t.2.2.1
      logupOodCur := t.2.2.2.1
      logupOodNext := t.2.2.2.2.1
      logupFriOpenings := t.2.2.2.2.2.1
      maskedInterAccs := t.2.2.2.2.2.2.1
      maskPolyOod := t.2.2.2.2.2.2.2.1
      maskPolyFri := t.2.2.2.2.2.2.2.2.1
      quotientOodSlices := t.2.2.2.2.2.2.2.2.2.1
      quotientFriSlices := t.2.2.2.2.2.2.2.2.2.2.1
      randomizerOod := t.2.2.2.2.2.2.2.2.2.2.2.1
      friSiblingOpenings := t.2.2.2.2.2.2.2.2.2.2.2.2.1
      finalPoly := t.2.2.2.2.2.2.2.2.2.2.2.2.2 }
  left_inv v := by cases v; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; rfl

noncomputable instance instFintypeV6ZkAlgView {K : Type} [Fintype K] [DecidableEq K]
    {P : V6ZkParams} {ch : V6ZkChallenges K P} :
    Fintype (V6ZkAlgView K P ch) :=
  Fintype.ofEquiv _ (v6ZkAlgViewEquiv P ch).symm

/-- Concrete 512-bit leaf-salt ROM advantage floor: for ANY `N_RO ≤ 2 ^ 128` oracle queries and
ANY `L_unopened ≤ 2 ^ 29` unopened leaves, `N_RO * L_unopened / 2 ^ 512 ≤ 1 / 2 ^ 355`. -/
theorem v7Zk_salt64_advantage_le_two_neg_355 {L_total N_RO : ℕ}
    (hN : N_RO ≤ 2 ^ 128) {opened : Finset (Fin L_total)}
    (hUnopened : (Finset.univ \ opened).card ≤ 2 ^ 29) :
    (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 ≤ 1 / (2 : ℝ) ^ 355 := by
  have hnum : (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) ≤ (2 : ℝ) ^ 157 := by
    have hnat : N_RO * (Finset.univ \ opened).card ≤ 2 ^ 128 * 2 ^ 29 :=
      Nat.mul_le_mul hN hUnopened
    have hpow : (2 : ℕ) ^ 128 * 2 ^ 29 = 2 ^ 157 := by rw [← pow_add]
    rw [hpow] at hnat
    exact_mod_cast hnat
  calc (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512
      ≤ (2 : ℝ) ^ 157 / (2 : ℝ) ^ 512 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (2 : ℝ) ^ 355 := by
        rw [show (2 : ℝ) ^ 512 = (2 : ℝ) ^ 157 * (2 : ℝ) ^ 355 by rw [← pow_add]]
        field_simp

/-- Concrete 512-bit unindexed leaf-salt ROM advantage floor (`RO(payload || salt_64B)`):
for ANY `N_RO ≤ 2 ^ 128` oracle queries and ANY tree with `L_total ≤ 2 ^ 29` leaves (so
`L_unopened ≤ L_total ≤ 2 ^ 29` and `L_total - 1 ≤ 2 ^ 29`), BOTH the oracle-guessing term
`N_RO * L_unopened / 2 ^ 512` and the cross-leaf salt-collision term
`L_unopened * (L_total - 1) / 2 ^ 512` sum to at most `1 / 2 ^ 354`. -/
theorem v7Zk_salt64_unindexed_advantage_le_two_neg_354 {L_total N_RO : ℕ}
    (hN : N_RO ≤ 2 ^ 128) (hL : L_total ≤ 2 ^ 29) {opened : Finset (Fin L_total)} :
    (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
      ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ≤
      1 / (2 : ℝ) ^ 354 := by
  have hu : (Finset.univ \ opened).card ≤ 2 ^ 29 := by
    calc (Finset.univ \ opened).card ≤ (Finset.univ : Finset (Fin L_total)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = L_total := Finset.card_fin L_total
      _ ≤ 2 ^ 29 := hL
  have h1 : N_RO * (Finset.univ \ opened).card ≤ 2 ^ 157 := by
    calc N_RO * (Finset.univ \ opened).card ≤ 2 ^ 128 * 2 ^ 29 := Nat.mul_le_mul hN hu
      _ = 2 ^ 157 := by rw [← pow_add]
  have h2 : (Finset.univ \ opened).card * (L_total - 1) ≤ 2 ^ 157 := by
    have hL1 : L_total - 1 ≤ 2 ^ 128 := by
      have h29 : (2 : ℕ) ^ 29 ≤ 2 ^ 128 := Nat.pow_le_pow_right two_pos (by decide)
      omega
    calc (Finset.univ \ opened).card * (L_total - 1) ≤ 2 ^ 29 * 2 ^ 128 := Nat.mul_le_mul hu hL1
      _ = 2 ^ 157 := by rw [mul_comm, ← pow_add]
  have hnum : (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) +
      ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 158 := by
    have hnat : N_RO * (Finset.univ \ opened).card + (Finset.univ \ opened).card * (L_total - 1) ≤
        2 ^ 158 := by
      have h158 : (2 : ℕ) ^ 157 + 2 ^ 157 = 2 ^ 158 := by
        rw [show (158 : ℕ) = 157 + 1 by decide, pow_succ]; omega
      omega
    exact_mod_cast hnat
  rw [← add_div]
  calc ((N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) +
        ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ 512
      ≤ (2 : ℝ) ^ 158 / (2 : ℝ) ^ 512 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (2 : ℝ) ^ 354 := by
        rw [show (2 : ℝ) ^ 512 = (2 : ℝ) ^ 158 * (2 : ℝ) ^ 354 by rw [← pow_add]]
        field_simp

end V7ZkPrimitives

/-! ## Section 2: Generic Protocol `v7-zk` (`Fp5Model` + `Salt64` + `Digest64`) ROM HVZK -/

section GenericV7ZkFp5

/-- **Generic Protocol `v7-zk` ROM HVZK over `GoldilocksExt5` (`Fp5Model`) + `Salt64` (`2^512`) +
`Digest64` (`goldilocksExt5_v7Zk_hvzk_salt64`):**
for ANY `V6ZkParams` satisfying `BlindingOk`, ANY admissible honest-verifier challenge `ch.Ok`,
ANY valid secret witness `w`, and ANY adaptive `N_RO`-query ROM distinguisher `D`:
1. **Exact perfect algebraic HVZK:** `tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hB.1) = 0`.
2. **Full ROM HVZK with 64-byte leaf salts (`Salt64`, `|Salt64| = 2 ^ 512`) and `BLAKE2b-512`
   (`Digest64`):**
   `|v6ZkRealGame - v6ZkSimulator| ≤ (N_RO : ℝ) * (L_unopened : ℝ) / (2 : ℝ) ^ 512`. -/
theorem goldilocksExt5_v7Zk_hvzk_salt64
    {P : V6ZkParams} {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model P) (ch : V6ZkChallenges Fp5Model P)
    (hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card) (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model P pub ch) (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model P → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model P ch → {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model P) (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model P ch L_total Row Salt64 Digest64 opened →
      OracleComp (SaltedMerkleAns L_total Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hB.1) = 0 ∧
    |v6ZkRealGame pub ch w depth opened leafRows D -
      v6ZkSimulator pub ch hB.1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 := by
  refine ⟨(v6Zk_alg_perfect_hvzk pub ch hB hch w).1, ?_⟩
  have h := v6Zk_hvzk pub ch hB hch w depth opened leafRows openedRowsOf hOpenedMatch D hD
  simpa only [v7Zk_salt64_card, Nat.cast_pow, Nat.cast_ofNat] using h

/-- **Generic Protocol `v7-zk` Unindexed-Leaf (`RO(row || salt)`) ROM HVZK over `Fp5Model` +
`Salt64` + `Digest64`:** matches `v7ZkBaseHasher` / `v7ZkExt5Hasher` (`payload || salt_64B`)
directly with exact algebraic `tvDist = 0` and full ROM advantage
`≤ (N_RO * L_unopened + L_unopened * (L_total - 1)) / 2 ^ 512`. -/
theorem goldilocksExt5_v7Zk_hvzk_unindexed_salt64
    {P : V6ZkParams} {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model P) (ch : V6ZkChallenges Fp5Model P)
    (hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card) (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model P pub ch) (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model P → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model P ch → {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model P) (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model P ch L_total Row Salt64 Digest64 opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hB.1) = 0 ∧
    |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
      v6ZkSimulatorUnindexed pub ch hB.1 depth opened openedRowsOf D| ≤
      ((N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) +
        ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ 512 := by
  refine ⟨(v6Zk_alg_perfect_hvzk pub ch hB hch w).1, ?_⟩
  have h := v6Zk_hvzk_unindexed pub ch hB hch w depth opened leafRows openedRowsOf hOpenedMatch D hD
  simpa only [v7Zk_salt64_card, Nat.cast_pow, Nat.cast_ofNat] using h

/-- **Generic Shipped `v7-zk` Unindexed-Leaf (`UnindexedSaltedAns`, `RO(payload || salt_64B)`)
ROM HVZK over `Fp5Model` + `Salt64` + `Digest64` (`goldilocksExt5_v7Zk_unindexed_hvzk_salt64`):**
matches `Blake2b8Way.v7ZkInputMmcs` (`v7ZkBaseHasher` / `v7ZkExt5Hasher` hash Merkle leaves
WITHOUT a leaf index) with exact algebraic `tvDist = 0` and explicit two-term ROM advantage
`N_RO * L_unopened / 2 ^ 512 + L_unopened * (L_total - 1) / 2 ^ 512` (accounting for both
adaptive oracle guessing and cross-leaf 512-bit salt collisions). -/
theorem goldilocksExt5_v7Zk_unindexed_hvzk_salt64
    {P : V6ZkParams} {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model P) (ch : V6ZkChallenges Fp5Model P)
    (hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card) (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model P pub ch) (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model P → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model P ch → {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model P) (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model P ch L_total Row Salt64 Digest64 opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hB.1) = 0 ∧
    |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
      v6ZkSimulatorUnindexed pub ch hB.1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 := by
  have ⟨htv, hrom⟩ :=
    goldilocksExt5_v7Zk_hvzk_unindexed_salt64 pub ch hB hch w depth opened leafRows openedRowsOf
      hOpenedMatch D hD
  refine ⟨htv, ?_⟩
  rwa [add_div] at hrom

end GenericV7ZkFp5

/-! ## Section 3: Concrete Contractive `v7-zk` Profile Corollaries (`lb=3` & `lb=4` EP-1) -/

section ConcreteV7ZkProfiles

/-- Contractive Protocol `v7-zk` `lb = 3` multi-arity FRI parameters:
blowup `8` (`logBlowup = 3`), up to 16-ary folding (`maxLogArity = 4`), final polynomial
length `256` (`logFinalPolyLen = 8`), `187` queries, `0`-bit commit PoW, `28`-bit query PoW. -/
def v7ZkLb3FriParams : FriParams where
  logBlowup := 3
  logFinalPolyLen := 8
  maxLogArity := 4
  numQueries := 187
  commitPowBits := 0
  queryPowBits := 28

/-- Concrete `V6ZkParams` for contractive Protocol `v7-zk` `lb = 3` (`v7ZkLb3FriParams`) with
`2 ×` odd-coset blinding budget `b = 2 ^ logTraceHeight`. -/
abbrev v7ZkLb3Params (logTraceHeight : ℕ) (arities : List ℕ)
    (numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth : ℕ) :
    V6ZkParams :=
  v6ZkParamsOfFri v7ZkLb3FriParams logTraceHeight arities
    numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth

/-- Contractive Protocol `v7-zk` Endpoint-1 `lb = 4` multi-arity FRI parameters:
blowup `16` (`logBlowup = 4`), up to 8-ary folding (`maxLogArity = 3`), final polynomial
length `256` (`logFinalPolyLen = 8`), `136` queries, `0`-bit commit PoW, `28`-bit query PoW. -/
def v7ZkLb4Ep1FriParams : FriParams where
  logBlowup := 4
  logFinalPolyLen := 8
  maxLogArity := 3
  numQueries := 136
  commitPowBits := 0
  queryPowBits := 28

/-- Concrete `V6ZkParams` for contractive Protocol `v7-zk` Endpoint-1 `lb = 4`
(`v7ZkLb4Ep1FriParams`) with `2 ×` odd-coset blinding budget `b = 2 ^ logTraceHeight`. -/
abbrev v7ZkLb4Ep1Params (logTraceHeight : ℕ) (arities : List ℕ)
    (numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth : ℕ) :
    V6ZkParams :=
  v6ZkParamsOfFri v7ZkLb4Ep1FriParams logTraceHeight arities
    numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth

/-- Explicit blinding-budget arithmetic for contractive `v7-zk` `lb = 3` (`mla = 4`, `q = 187`):
`2 * 187 * 16 + 2 = 5986 ≤ 2 ^ logTraceHeight` for every `logTraceHeight ≥ 13`. -/
theorem v7ZkLb3_blinding_budget_le {logTraceHeight : ℕ} (hlogN : 13 ≤ logTraceHeight) :
    2 * 187 * 2 ^ 4 + 2 ≤ 2 ^ logTraceHeight := by
  have h8192 : 8192 ≤ 2 ^ logTraceHeight :=
    (by decide : 8192 ≤ 2 ^ 13).trans (Nat.pow_le_pow_right two_pos hlogN)
  omega

/-- Explicit blinding-budget arithmetic for contractive `v7-zk` Endpoint-1 `lb = 4`
(`mla = 3`, `q = 136`): `2 * 136 * 8 + 2 = 2178 ≤ 2 ^ logTraceHeight` for every
`logTraceHeight ≥ 12`. -/
theorem v7ZkLb4Ep1_blinding_budget_le {logTraceHeight : ℕ} (hlogN : 12 ≤ logTraceHeight) :
    2 * 136 * 2 ^ 3 + 2 ≤ 2 ^ logTraceHeight := by
  have h4096 : 4096 ≤ 2 ^ logTraceHeight :=
    (by decide : 4096 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right two_pos hlogN)
  omega

/-- **Concrete Contractive Protocol `v7-zk` `lb = 3` (`mla = 4, lfp = 8, q = 187`) ROM HVZK over
`Fp5Model` + `Salt64` (`2^512`) + `Digest64` (`goldilocksExt5_v7Zk_lb3_hvzk_salt64`):**
for every trace log-height `logTraceHeight ≥ 13` (discharging `187 ≤ 256` and
`2 * 187 * 16 + 2 = 5986 ≤ 2 ^ logTraceHeight` automatically):
1. Exact zero algebraic TV distance (`tvDist = 0`),
2. Full ROM distinguishing advantage `≤ (N_RO : ℝ) * (L_unopened : ℝ) / (2 : ℝ) ^ 512`, and
3. Concrete `≤ 1 / (2 : ℝ) ^ 355` distinguishing advantage whenever `N_RO ≤ 2 ^ 128` and
   `L_unopened ≤ 2 ^ 29`. -/
theorem goldilocksExt5_v7Zk_lb3_hvzk_salt64
    (logTraceHeight : ℕ) (hlogN : 13 ≤ logTraceHeight) (arities : List ℕ)
    (numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth : ℕ)
    (hq1 : 1 ≤ halfQuotientSlices)
    {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
    (ch : V6ZkChallenges Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
    (hopen : ch.numOpenings ≤ (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries *
      (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity)
    (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch)
    (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch →
      {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
      (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch
      L_total Row Salt64 Digest64 opened →
      OracleComp (SaltedMerkleAns L_total Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hq1) = 0 ∧
    |v6ZkRealGame pub ch w depth opened leafRows D -
      v6ZkSimulator pub ch hq1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → (Finset.univ \ opened).card ≤ 2 ^ 29 →
      |v6ZkRealGame pub ch w depth opened leafRows D -
        v6ZkSimulator pub ch hq1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 355) := by
  have hqFin : (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries ≤
      (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).finalPolyLen := by
    change 187 ≤ 2 ^ 8
    decide
  have hB : (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).BlindingOk
      ch.traceEvalSet.card ch.quotEvalSet.card :=
    blindingOk_of_query_budget hq1 hqFin hopen (v7ZkLb3_blinding_budget_le hlogN)
  have ⟨htv, hrom⟩ :=
    goldilocksExt5_v7Zk_hvzk_salt64 pub ch hB hch w depth opened leafRows openedRowsOf
      hOpenedMatch D hD
  exact ⟨htv, hrom, fun hN hUn => hrom.trans (v7Zk_salt64_advantage_le_two_neg_355 hN hUn)⟩

/-- **Concrete Contractive Protocol `v7-zk` Endpoint-1 `lb = 4` (`mla = 3, lfp = 8, q = 136`) ROM
HVZK over `Fp5Model` + `Salt64` (`2^512`) + `Digest64` (`goldilocksExt5_v7Zk_lb4_ep1_hvzk_salt64`):**
for every trace log-height `logTraceHeight ≥ 12` (discharging `136 ≤ 256` and
`2 * 136 * 8 + 2 = 2178 ≤ 2 ^ logTraceHeight` automatically):
1. Exact zero algebraic TV distance (`tvDist = 0`),
2. Full ROM distinguishing advantage `≤ (N_RO : ℝ) * (L_unopened : ℝ) / (2 : ℝ) ^ 512`, and
3. Concrete `≤ 1 / (2 : ℝ) ^ 355` distinguishing advantage whenever `N_RO ≤ 2 ^ 128` and
   `L_unopened ≤ 2 ^ 29`. -/
theorem goldilocksExt5_v7Zk_lb4_ep1_hvzk_salt64
    (logTraceHeight : ℕ) (hlogN : 12 ≤ logTraceHeight) (arities : List ℕ)
    (numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth : ℕ)
    (hq1 : 1 ≤ halfQuotientSlices)
    {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
    (ch : V6ZkChallenges Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
    (hopen : ch.numOpenings ≤ (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries *
      (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity)
    (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch)
    (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch →
      {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
      (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch
      L_total Row Salt64 Digest64 opened →
      OracleComp (SaltedMerkleAns L_total Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hq1) = 0 ∧
    |v6ZkRealGame pub ch w depth opened leafRows D -
      v6ZkSimulator pub ch hq1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → (Finset.univ \ opened).card ≤ 2 ^ 29 →
      |v6ZkRealGame pub ch w depth opened leafRows D -
        v6ZkSimulator pub ch hq1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 355) := by
  have hqFin : (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries ≤
      (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).finalPolyLen := by
    change 136 ≤ 2 ^ 8
    decide
  have hB : (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).BlindingOk
      ch.traceEvalSet.card ch.quotEvalSet.card :=
    blindingOk_of_query_budget hq1 hqFin hopen (v7ZkLb4Ep1_blinding_budget_le hlogN)
  have ⟨htv, hrom⟩ :=
    goldilocksExt5_v7Zk_hvzk_salt64 pub ch hB hch w depth opened leafRows openedRowsOf
      hOpenedMatch D hD
  exact ⟨htv, hrom, fun hN hUn => hrom.trans (v7Zk_salt64_advantage_le_two_neg_355 hN hUn)⟩

/-- **Concrete Contractive Protocol `v7-zk` `lb = 3` (`mla = 4, lfp = 8, q = 187`) Shipped
Unindexed-Leaf (`UnindexedSaltedAns`, `RO(payload || salt_64B)`) ROM HVZK over `Fp5Model` +
`Salt64` (`2^512`) + `Digest64` (`goldilocksExt5_v7Zk_lb3_unindexed_hvzk_salt64`):**
matches `Blake2b8Way.v7ZkInputMmcs` for every trace log-height `logTraceHeight ≥ 13`:
1. Exact zero algebraic TV distance (`tvDist = 0`),
2. Full unindexed ROM distinguishing advantage
   `≤ N_RO * L_unopened / 2 ^ 512 + L_unopened * (L_total - 1) / 2 ^ 512`, and
3. Concrete `≤ 1 / (2 : ℝ) ^ 354` distinguishing advantage whenever `N_RO ≤ 2 ^ 128` and
   `L_total ≤ 2 ^ 29`. -/
theorem goldilocksExt5_v7Zk_lb3_unindexed_hvzk_salt64
    (logTraceHeight : ℕ) (hlogN : 13 ≤ logTraceHeight) (arities : List ℕ)
    (numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth : ℕ)
    (hq1 : 1 ≤ halfQuotientSlices)
    {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
    (ch : V6ZkChallenges Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
    (hopen : ch.numOpenings ≤ (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries *
      (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity)
    (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch)
    (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch →
      {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
      (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch
      L_total Row Salt64 Digest64 opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hq1) = 0 ∧
    |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
      v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → L_total ≤ 2 ^ 29 →
      |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
        v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 354) := by
  have hqFin : (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries ≤
      (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).finalPolyLen := by
    change 187 ≤ 2 ^ 8
    decide
  have hB : (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).BlindingOk
      ch.traceEvalSet.card ch.quotEvalSet.card :=
    blindingOk_of_query_budget hq1 hqFin hopen (v7ZkLb3_blinding_budget_le hlogN)
  have ⟨htv, hrom⟩ :=
    goldilocksExt5_v7Zk_unindexed_hvzk_salt64 pub ch hB hch w depth opened leafRows openedRowsOf
      hOpenedMatch D hD
  exact ⟨htv, hrom, fun hN hL =>
    hrom.trans (v7Zk_salt64_unindexed_advantage_le_two_neg_354 hN hL)⟩

/-- **Concrete Contractive Protocol `v7-zk` Endpoint-1 `lb = 4` (`mla = 3, lfp = 8, q = 136`)
Shipped Unindexed-Leaf (`UnindexedSaltedAns`, `RO(payload || salt_64B)`) ROM HVZK over `Fp5Model` +
`Salt64` (`2^512`) + `Digest64` (`goldilocksExt5_v7Zk_lb4_ep1_unindexed_hvzk_salt64`):**
matches `Blake2b8Way.v7ZkInputMmcs` for every trace log-height `logTraceHeight ≥ 12`:
1. Exact zero algebraic TV distance (`tvDist = 0`),
2. Full unindexed ROM distinguishing advantage
   `≤ N_RO * L_unopened / 2 ^ 512 + L_unopened * (L_total - 1) / 2 ^ 512`, and
3. Concrete `≤ 1 / (2 : ℝ) ^ 354` distinguishing advantage whenever `N_RO ≤ 2 ^ 128` and
   `L_total ≤ 2 ^ 29`. -/
theorem goldilocksExt5_v7Zk_lb4_ep1_unindexed_hvzk_salt64
    (logTraceHeight : ℕ) (hlogN : 12 ≤ logTraceHeight) (arities : List ℕ)
    (numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth : ℕ)
    (hq1 : 1 ≤ halfQuotientSlices)
    {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
    (ch : V6ZkChallenges Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
    (hopen : ch.numOpenings ≤ (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries *
      (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).maxArity)
    (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) pub ch)
    (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch →
      {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth))
      (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth) ch
      L_total Row Salt64 Digest64 opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hq1) = 0 ∧
    |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
      v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → L_total ≤ 2 ^ 29 →
      |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
        v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 354) := by
  have hqFin : (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).numQueries ≤
      (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).finalPolyLen := by
    change 136 ≤ 2 ^ 8
    decide
  have hB : (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices randomizerWidth).BlindingOk
      ch.traceEvalSet.card ch.quotEvalSet.card :=
    blindingOk_of_query_budget hq1 hqFin hopen (v7ZkLb4Ep1_blinding_budget_le hlogN)
  have ⟨htv, hrom⟩ :=
    goldilocksExt5_v7Zk_unindexed_hvzk_salt64 pub ch hB hch w depth opened leafRows openedRowsOf
      hOpenedMatch D hD
  exact ⟨htv, hrom, fun hN hL =>
    hrom.trans (v7Zk_salt64_unindexed_advantage_le_two_neg_354 hN hL)⟩

end ConcreteV7ZkProfiles

/-! ## Section 4: Strict Axiom Audit Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiFRI.P3.Exec.fp5_coset_disjoint_from_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fp5_coset_disjoint_from_trace

/--
info: 'Cryptix.CertiFRI.P3.Exec.v7Zk_salt64_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms v7Zk_salt64_card

/--
info: 'Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms goldilocksExt5_v7Zk_hvzk_salt64

/--
info: 'Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_hvzk_unindexed_salt64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms goldilocksExt5_v7Zk_hvzk_unindexed_salt64

/--
info: 'Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_lb3_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms goldilocksExt5_v7Zk_lb3_hvzk_salt64

/--
info: 'Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_lb4_ep1_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms goldilocksExt5_v7Zk_lb4_ep1_hvzk_salt64

/--
info: 'Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_unindexed_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms goldilocksExt5_v7Zk_unindexed_hvzk_salt64

/--
info: 'Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_lb3_unindexed_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms goldilocksExt5_v7Zk_lb3_unindexed_hvzk_salt64

/--
info: 'Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_lb4_ep1_unindexed_hvzk_salt64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms goldilocksExt5_v7Zk_lb4_ep1_unindexed_hvzk_salt64

end Cryptix.CertiFRI.P3.Exec
