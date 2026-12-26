/-
  Formal Verification of `Cryptix.B2M16` (`BLAKE2b-512` 16 KiB Streaming Merkle Tree,
  100% Mathlib-free, `Init`/`Std`-only).

  Delivers full `Blake3/Pure/Proofs.lean`-parity+ formal proofs:
  1. **General Tree Geometry (all `n`, not just finite `decide`):**
     - `chunkCount_pos`, `chunkCount_eq_one_iff`, `chunkCount_le_iff`, `chunkCount_mono`
     - `chunkLen_le_chunkSize`, `chunkLen_pos_iff`, `chunkLen_eq_zero_of_ge`,
       `chunkLen_end_le`, `sum_chunkLen_prefix`, `sum_chunkLen_eq_byteLen`
     - `leftSplit` general theorems for ALL `2 ≤ n ≤ 2^64` (and height-64 cap):
       `leftSplit_pos`, `leftSplit_lt`, `leftSplit_isPow2`, `leftSplit_two_mul_ge`,
       `leftSplit_eq_two_pow_log2`, `leftSplit_unique`, `leftSplit_pow64_add`
  2. **Tree Relational Characterization & Unconditional Streaming Stack Equivalence:**
     - Clean inductive `B2M16Tree` relation (`hashSubtree_fst_tree`, `B2M16Tree.complete`,
       `hashSubtree_fst_iff`, `B2M16Tree.unique`, `root_tree`, `root_iff`)
     - Executable one-pass streaming binary-stack `B2M16` model (`StreamState`, `pushChunk`,
       `finalizeStack`, `streamRoot`) proved unconditionally equal to `Cryptix.B2M16.root`
       (`streamRoot_eq_root`) for ALL `bytes : ByteArray`!
  3. **Salt & Domain Separation Injectivity:**
     - `leafSalt_injective`, `nodeSalt_injective`
     - `leaf_node_initState_ne`, `leaf_initState_injective`, `node_initState_injective`
  4. **Full `E9 08` Outboard Completeness, Soundness & Single-Chunk Streaming Verification:**
     - Exact outboard size: `(hashAndOutboard bytes ver).2.size = expectedOutboardSize bytes.size`
     - **Completeness:** `verifyWithOutboard (hashAndOutboard bytes).1 (hashAndOutboard bytes).2 bytes = .ok ()`
       for ALL `bytes` with `bytes.size < 2^64`
     - **Soundness:** `verifyWithOutboard expectedRoot outboard bytes maxMinor? expectedVersion = .ok () → expectedRoot = root bytes`
       for ALL `expectedRoot, outboard, bytes`
     - **Single-chunk streaming soundness & completeness:** `verifySingleChunk_ok_iff`,
       `verifySingleChunk_sound`, `verifySingleChunk_of_extract`

  Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

module

public import Cryptix.B2M16
public import Cryptix.CertiBlake2b.Proofs

set_option autoImplicit false

@[expose] public section

namespace Cryptix.B2M16

open Cryptix.CertiBlake2b

/-! ## 1. General Tree Geometry (`chunkCount`, `chunkLen`, `leftSplit`) -/

theorem chunkCount_pos (byteLen : Nat) : 0 < chunkCount byteLen := by
  unfold chunkCount chunkSize
  split <;> omega

theorem chunkCount_eq_one_iff (byteLen : Nat) :
    chunkCount byteLen = 1 ↔ byteLen ≤ chunkSize := by
  unfold chunkCount chunkSize
  split <;> omega

theorem chunkCount_le_iff (byteLen m : Nat) (hm : 1 ≤ m) :
    chunkCount byteLen ≤ m ↔ byteLen ≤ m * chunkSize := by
  unfold chunkCount chunkSize
  split
  · omega
  · omega

theorem chunkCount_mono {a b : Nat} (h : a ≤ b) : chunkCount a ≤ chunkCount b := by
  unfold chunkCount chunkSize
  split <;> split <;> omega

theorem chunkLen_le_chunkSize (byteLen idx : Nat) : chunkLen byteLen idx ≤ chunkSize := by
  unfold chunkLen chunkSize
  split
  · omega
  · dsimp only
    split
    · omega
    · split <;> omega

theorem chunkLen_pos_iff (byteLen idx : Nat) :
    0 < chunkLen byteLen idx ↔ idx * chunkSize < byteLen := by
  unfold chunkLen chunkSize
  split
  · omega
  · dsimp only
    split
    · omega
    · split <;> omega

theorem chunkLen_eq_zero_of_ge {byteLen idx : Nat} (h : chunkCount byteLen ≤ idx) :
    chunkLen byteLen idx = 0 := by
  unfold chunkCount chunkLen chunkSize at *
  split at h
  · subst byteLen; simp
  · next hne =>
    simp only [hne, ↓reduceIte]
    have hge : byteLen ≤ idx * 16384 := by omega
    split
    · omega
    · split <;> omega

theorem chunkLen_end_le {byteLen idx : Nat} (h : idx < chunkCount byteLen) :
    idx * chunkSize + chunkLen byteLen idx ≤ byteLen := by
  unfold chunkCount chunkLen chunkSize at *
  split at h
  · next hz =>
    subst hz
    simp only [↓reduceIte, Nat.add_zero]
    have : idx = 0 := by omega
    subst this; omega
  · next hne =>
    simp only [hne, ↓reduceIte]
    split
    · omega
    · split <;> omega

/-- Exact cumulative sum of the first `k` chunk lengths. -/
theorem sum_chunkLen_prefix (byteLen k : Nat) :
    ((List.range k).map (chunkLen byteLen)).sum = min byteLen (k * chunkSize) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
    unfold chunkLen chunkSize
    split
    · omega
    · dsimp only
      split
      · omega
      · split <;> omega

/-- The sum of all `chunkCount byteLen` chunk lengths equals `byteLen` for every `byteLen : Nat`. -/
theorem sum_chunkLen_eq_byteLen (byteLen : Nat) :
    ((List.range (chunkCount byteLen)).map (chunkLen byteLen)).sum = byteLen := by
  rw [sum_chunkLen_prefix]
  have hle : byteLen ≤ chunkCount byteLen * chunkSize :=
    (chunkCount_le_iff byteLen (chunkCount byteLen) (chunkCount_pos byteLen)).mp (Nat.le_refl _)
  omega

private theorem largestPow2LtAux_pos (fuel p n : Nat) (hp : 0 < p) :
    0 < largestPow2LtAux fuel p n := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    unfold largestPow2LtAux
    split
    · exact ih (p * 2) (by omega)
    · exact hp

private theorem largestPow2LtAux_lt (fuel p n : Nat) (hpn : p < n) :
    largestPow2LtAux fuel p n < n := by
  induction fuel generalizing p with
  | zero => exact hpn
  | succ fuel ih =>
    unfold largestPow2LtAux
    split
    · next h => exact ih (p * 2) h
    · exact hpn

private theorem largestPow2LtAux_pow2 (fuel a n : Nat) :
    ∃ k, a ≤ k ∧ k ≤ a + fuel ∧ largestPow2LtAux fuel (2 ^ a) n = 2 ^ k := by
  induction fuel generalizing a with
  | zero => exact ⟨a, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | succ fuel ih =>
    unfold largestPow2LtAux
    split
    · rw [← Nat.pow_succ]
      obtain ⟨k, h1, h2, hk⟩ := ih (a + 1)
      exact ⟨k, by omega, by omega, hk⟩
    · exact ⟨a, Nat.le_refl _, by omega, rfl⟩

private theorem largestPow2LtAux_two_mul_ge (fuel a n : Nat)
    (hle : n ≤ 2 ^ (a + fuel + 1)) :
    n ≤ 2 * largestPow2LtAux fuel (2 ^ a) n := by
  induction fuel generalizing a with
  | zero =>
    unfold largestPow2LtAux
    rw [Nat.add_zero, Nat.pow_succ] at hle
    omega
  | succ fuel ih =>
    unfold largestPow2LtAux
    split
    · rw [← Nat.pow_succ]
      exact ih (a + 1) (by simpa [show a + 1 + fuel + 1 = a + (fuel + 1) + 1 by omega] using hle)
    · next hnot => omega

private theorem largestPow2LtAux_exact :
    ∀ (fuel a k r : Nat), a ≤ k → k < a + fuel → 1 ≤ r → r ≤ 2 ^ k →
      largestPow2LtAux fuel (2 ^ a) (2 ^ k + r) = 2 ^ k
  | 0, a, k, _, hak, hlt, _, _ => by omega
  | fuel + 1, a, k, r, hak, hlt, hr1, hr2 => by
    unfold largestPow2LtAux
    by_cases hEq : a = k
    · subst hEq
      have hnot : ¬ (2 ^ a * 2 < 2 ^ a + r) := by omega
      simp only [hnot, ↓reduceIte]
    · have hpow : 2 ^ (a + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hstep : 2 ^ a * 2 < 2 ^ k + r := by rw [← Nat.pow_succ]; omega
      simp only [hstep, ↓reduceIte]
      rw [← Nat.pow_succ]
      exact largestPow2LtAux_exact fuel (a + 1) k r (by omega) (by omega) hr1 hr2

private theorem largestPow2LtAux_cap :
    ∀ (fuel a r : Nat), 1 ≤ r →
      largestPow2LtAux fuel (2 ^ a) (2 ^ (a + fuel) + r) = 2 ^ (a + fuel)
  | 0, _, _, _ => rfl
  | fuel + 1, a, r, hr => by
    unfold largestPow2LtAux
    have hpow : 2 ^ (a + 1) ≤ 2 ^ (a + (fuel + 1)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hstep : 2 ^ a * 2 < 2 ^ (a + (fuel + 1)) + r := by rw [← Nat.pow_succ]; omega
    simp only [hstep, ↓reduceIte]
    rw [← Nat.pow_succ, show a + (fuel + 1) = (a + 1) + fuel by omega]
    exact largestPow2LtAux_cap fuel (a + 1) r hr

theorem leftSplit_pos {n : Nat} (hn : 2 ≤ n) : 0 < leftSplit n := by
  unfold leftSplit
  simp only [show ¬ n ≤ 1 by omega, ↓reduceIte]
  exact largestPow2LtAux_pos 64 1 n (by omega)

theorem leftSplit_lt {n : Nat} (hn : 2 ≤ n) : leftSplit n < n := by
  unfold leftSplit
  simp only [show ¬ n ≤ 1 by omega, ↓reduceIte]
  exact largestPow2LtAux_lt 64 1 n (by omega)

theorem leftSplit_isPow2 {n : Nat} (hn : 2 ≤ n) :
    ∃ k, k ≤ 64 ∧ leftSplit n = 2 ^ k := by
  unfold leftSplit
  simp only [show ¬ n ≤ 1 by omega, ↓reduceIte]
  obtain ⟨k, _, hk, heq⟩ := largestPow2LtAux_pow2 64 0 n
  exact ⟨k, by omega, by simpa using heq⟩

theorem leftSplit_two_mul_ge_65 {n : Nat} (hn : 2 ≤ n) (hle : n ≤ 2 ^ 65) :
    n ≤ 2 * leftSplit n := by
  unfold leftSplit
  simp only [show ¬ n ≤ 1 by omega, ↓reduceIte]
  simpa using largestPow2LtAux_two_mul_ge 64 0 n (by simpa using hle)

/-- General `leftSplit` upper half bound for ALL `2 ≤ n ≤ 2^64`. -/
theorem leftSplit_two_mul_ge {n : Nat} (hn : 2 ≤ n) (hle : n ≤ 2 ^ 64) :
    n ≤ 2 * leftSplit n :=
  leftSplit_two_mul_ge_65 hn (Nat.le_trans hle (by decide))

/-- Exact `log2` formula: `leftSplit n = 2 ^ (n - 1).log2` for ALL `2 ≤ n ≤ 2^64`. -/
theorem leftSplit_eq_two_pow_log2 {n : Nat} (hn : 2 ≤ n) (hle : n ≤ 2 ^ 64) :
    leftSplit n = 2 ^ (n - 1).log2 := by
  obtain ⟨k, _, hk⟩ := leftSplit_isPow2 hn
  have hlt := leftSplit_lt hn
  have hge := leftSplit_two_mul_ge hn hle
  rw [hk] at hlt hge ⊢
  have hlog : (n - 1).log2 = k :=
    (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by rw [Nat.pow_succ]; omega⟩
  rw [hlog]

/-- Exact `leftSplit` characterization below height 64. -/
theorem leftSplit_pow2_add {k r : Nat} (hk : k < 64) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 ^ k) :
    leftSplit (2 ^ k + r) = 2 ^ k := by
  unfold leftSplit
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  simp only [show ¬ 2 ^ k + r ≤ 1 by omega, ↓reduceIte]
  simpa using largestPow2LtAux_exact 64 0 k r (by omega) (by omega) hr1 hr2

/-- Exact `leftSplit` characterization at the height-64 cap (`n = 2^64 + r`, `r ≥ 1`). -/
theorem leftSplit_pow64_add {r : Nat} (hr : 1 ≤ r) :
    leftSplit (2 ^ 64 + r) = 2 ^ 64 := by
  unfold leftSplit
  simp only [show ¬ 2 ^ 64 + r ≤ 1 by omega, ↓reduceIte]
  simpa using largestPow2LtAux_cap 64 0 r hr

/-- Uniqueness of `leftSplit` (parity with `Blake3.Pure.leftLen_unique`):
whenever `left = 2^k` (`k ≤ 64`) and `0 < right ≤ left`, `leftSplit (left + right) = left`. -/
theorem leftSplit_unique {left right k : Nat} (hk : k ≤ 64) (hpow : left = 2 ^ k)
    (hpos : 0 < right) (hle : right ≤ left) :
    leftSplit (left + right) = left := by
  subst hpow
  by_cases hlt : k < 64
  · exact leftSplit_pow2_add hlt hpos hle
  · have hk64 : k = 64 := by omega
    subst hk64
    exact leftSplit_pow64_add hpos

/-! ## 2. Prefix-Independent Subtree Spec & Relational `B2M16Tree` -/

/-- Pure prefix-independent specification of `hashSubtree`: computes `(cv, outboardBody)`
for chunk slice `[startChunk .. startChunk + count)` without mutable buffer slicing. -/
def subtreeSpec (bytes : ByteArray) (startChunk count : Nat) (isRoot : Bool) :
    Nat → Digest64 × ByteArray
  | 0 => (Digest64.zero, ByteArray.empty)
  | fuel + 1 =>
    if count ≤ 1 then
      let start := startChunk * chunkSize
      let len := chunkLen bytes.size startChunk
      (hashLeaf (bytes.extract start (start + len)) startChunk.toUInt64 isRoot, ByteArray.empty)
    else
      let split := leftSplit count
      let (leftCv, leftOb) := subtreeSpec bytes startChunk split false fuel
      let (rightCv, rightOb) := subtreeSpec bytes (startChunk + split) (count - split) false fuel
      (hashNode leftCv rightCv isRoot, leftCv.toBytes ++ rightCv.toBytes ++ leftOb ++ rightOb)

/-- Exact equivalence: `hashSubtree` leaves the prefix `outboard` untouched and appends
the pure pre-order body `(subtreeSpec ...).2`. -/
theorem hashSubtree_eq_append_subtreeSpec (bytes : ByteArray) :
    ∀ (fuel startChunk count : Nat) (isRoot : Bool) (outboard : ByteArray),
      hashSubtree bytes startChunk count isRoot outboard fuel =
        let res := subtreeSpec bytes startChunk count isRoot fuel
        (res.1, outboard ++ res.2)
  | 0, _, _, _, outboard => by
    simp [hashSubtree, subtreeSpec]
  | fuel + 1, startChunk, count, isRoot, outboard => by
    unfold hashSubtree subtreeSpec
    by_cases hle : count ≤ 1
    · simp only [hle, ↓reduceIte, byteArray_append_empty]
    · simp only [hle, ↓reduceIte]
      let split := leftSplit count
      let zeroPair := ByteArray.mk (Array.replicate nodePairSize 0)
      have hzsz : zeroPair.size = nodePairSize := by simp [zeroPair, ByteArray.size]
      have ihL := hashSubtree_eq_append_subtreeSpec bytes fuel startChunk split false
        (outboard ++ zeroPair)
      let leftRes := subtreeSpec bytes startChunk split false fuel
      have ihR := hashSubtree_eq_append_subtreeSpec bytes fuel (startChunk + split) (count - split)
        false (outboard ++ zeroPair ++ leftRes.2)
      let rightRes := subtreeSpec bytes (startChunk + split) (count - split) false fuel
      rw [ihL]
      dsimp only
      rw [ihR]
      dsimp only
      congr 1
      have hob2 : outboard ++ zeroPair ++ leftRes.2 ++ rightRes.2 =
          outboard ++ (zeroPair ++ leftRes.2 ++ rightRes.2) := by
        simp [byteArray_append_assoc]
      have hex1 : (outboard ++ zeroPair ++ leftRes.2 ++ rightRes.2).extract 0 outboard.size =
          outboard := by
        rw [hob2]
        exact byteArray_extract_append_left outboard _
      have hex2 : (outboard ++ zeroPair ++ leftRes.2 ++ rightRes.2).extract
          (outboard.size + nodePairSize) (outboard ++ zeroPair ++ leftRes.2 ++ rightRes.2).size =
          leftRes.2 ++ rightRes.2 := by
        have h1 : outboard.size + nodePairSize = (outboard ++ zeroPair).size := by
          rw [ByteArray.size_append, hzsz]
        have h2 : outboard ++ zeroPair ++ leftRes.2 ++ rightRes.2 =
            (outboard ++ zeroPair) ++ (leftRes.2 ++ rightRes.2) := by
          simp [byteArray_append_assoc]
        rw [h1, h2]
        exact byteArray_extract_append_right (outboard ++ zeroPair) (leftRes.2 ++ rightRes.2)
      rw [hex1, hex2]
      simp only [byteArray_append_assoc]
      rfl

theorem hashSubtree_fst_eq_subtreeSpec (bytes : ByteArray) (startChunk count : Nat)
    (isRoot : Bool) (outboard : ByteArray) (fuel : Nat) :
    (hashSubtree bytes startChunk count isRoot outboard fuel).1 =
      (subtreeSpec bytes startChunk count isRoot fuel).1 := by
  rw [hashSubtree_eq_append_subtreeSpec]

theorem hashSubtree_fst_indep_outboard (bytes : ByteArray) (startChunk count : Nat)
    (isRoot : Bool) (ob1 ob2 : ByteArray) (fuel : Nat) :
    (hashSubtree bytes startChunk count isRoot ob1 fuel).1 =
      (hashSubtree bytes startChunk count isRoot ob2 fuel).1 := by
  rw [hashSubtree_fst_eq_subtreeSpec, hashSubtree_fst_eq_subtreeSpec]

theorem subtreeSpec_fst_fuel_indep (bytes : ByteArray) :
    ∀ (count fuel1 fuel2 startChunk : Nat) (isRoot : Bool),
      1 ≤ count → count ≤ fuel1 → count ≤ fuel2 →
      (subtreeSpec bytes startChunk count isRoot fuel1).1 =
        (subtreeSpec bytes startChunk count isRoot fuel2).1 := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
    intro fuel1 fuel2 startChunk isRoot h1 hf1 hf2
    cases fuel1 with
    | zero => omega
    | succ f1 =>
      cases fuel2 with
      | zero => omega
      | succ f2 =>
        unfold subtreeSpec
        by_cases hle : count ≤ 1
        · simp only [hle, ↓reduceIte]
        · simp only [hle, ↓reduceIte]
          have hge2 : 2 ≤ count := by omega
          have hsp_pos := leftSplit_pos hge2
          have hsp_lt := leftSplit_lt hge2
          have hL := ih (leftSplit count) hsp_lt f1 f2 startChunk false hsp_pos (by omega) (by omega)
          have hR := ih (count - leftSplit count) (by omega) f1 f2
            (startChunk + leftSplit count) false (by omega) (by omega) (by omega)
          rw [hL, hR]

/-- Canonical `B2M16` subtree digest over `[startChunk .. startChunk + count)`. -/
def treeDigest (bytes : ByteArray) (startChunk count : Nat) (isRoot : Bool) : Digest64 :=
  (subtreeSpec bytes startChunk count isRoot (count + 1)).1

theorem root_eq_treeDigest (bytes : ByteArray) :
    root bytes = treeDigest bytes 0 (chunkCount bytes.size) true := by
  unfold root hashAndOutboard treeDigest
  exact hashSubtree_fst_eq_subtreeSpec bytes 0 (chunkCount bytes.size) true _ _

theorem treeDigest_one (bytes : ByteArray) (startChunk : Nat) (isRoot : Bool) :
    treeDigest bytes startChunk 1 isRoot =
      hashLeaf (bytes.extract (startChunk * chunkSize)
        (startChunk * chunkSize + chunkLen bytes.size startChunk)) startChunk.toUInt64 isRoot := by
  unfold treeDigest subtreeSpec
  simp only [Nat.le_refl, ↓reduceIte]

theorem treeDigest_split (bytes : ByteArray) (s count : Nat) (isRoot : Bool) (hge : 2 ≤ count) :
    treeDigest bytes s count isRoot =
      hashNode (treeDigest bytes s (leftSplit count) false)
               (treeDigest bytes (s + leftSplit count) (count - leftSplit count) false)
               isRoot := by
  have hgt1 : ¬ count ≤ 1 := by omega
  have hsp_pos := leftSplit_pos hge
  have hsp_lt := leftSplit_lt hge
  unfold treeDigest
  rw [subtreeSpec]
  simp only [hgt1, ↓reduceIte]
  rw [subtreeSpec_fst_fuel_indep bytes (leftSplit count) count (leftSplit count + 1) s false
        hsp_pos (by omega) (by omega),
      subtreeSpec_fst_fuel_indep bytes (count - leftSplit count) count
        (count - leftSplit count + 1) (s + leftSplit count) false
        (by omega) (by omega) (by omega)]

/-- Clean inductive relational characterization of `B2M16` trees (mirroring
`Blake3.Pure.TreeHash`): leaves have `count = 1`; internal nodes split
`count = 2^k + rightCount` with `k ≤ 64`, `0 < rightCount`, and `rightCount ≤ 2^k`
for `k < 64`. -/
inductive B2M16Tree (bytes : ByteArray) : Nat → Nat → Bool → Digest64 → Prop where
  | leaf (startChunk : Nat) (isRoot : Bool) :
      B2M16Tree bytes startChunk 1 isRoot
        (hashLeaf (bytes.extract (startChunk * chunkSize)
          (startChunk * chunkSize + chunkLen bytes.size startChunk)) startChunk.toUInt64 isRoot)
  | node (startChunk k rightCount : Nat) (isRoot : Bool) (leftCv rightCv : Digest64)
      (hk : k ≤ 64) (hpos : 0 < rightCount) (hbound : k < 64 → rightCount ≤ 2 ^ k)
      (hLeft : B2M16Tree bytes startChunk (2 ^ k) false leftCv)
      (hRight : B2M16Tree bytes (startChunk + 2 ^ k) rightCount false rightCv) :
      B2M16Tree bytes startChunk (2 ^ k + rightCount) isRoot (hashNode leftCv rightCv isRoot)

theorem treeDigest_tree (bytes : ByteArray) :
    ∀ (count startChunk : Nat) (isRoot : Bool), 1 ≤ count →
      B2M16Tree bytes startChunk count isRoot (treeDigest bytes startChunk count isRoot) := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
    intro startChunk isRoot hpos
    by_cases h1 : count = 1
    · subst h1
      rw [treeDigest_one]
      exact .leaf startChunk isRoot
    · have hge : 2 ≤ count := by omega
      rw [treeDigest_split bytes startChunk count isRoot hge]
      obtain ⟨k, hk, hsp⟩ := leftSplit_isPow2 hge
      have hsp_pos := leftSplit_pos hge
      have hsp_lt := leftSplit_lt hge
      have hcount_eq : 2 ^ k + (count - 2 ^ k) = count := by omega
      have hbound : k < 64 → count - 2 ^ k ≤ 2 ^ k := by
        intro hklt
        have hle65 : count ≤ 2 ^ 65 := by
          by_cases hle : count ≤ 2 ^ 65
          · exact hle
          · have hcap := leftSplit_pow64_add (r := count - 2 ^ 64) (by omega)
            rw [show 2 ^ 64 + (count - 2 ^ 64) = count by omega] at hcap
            rw [hsp] at hcap
            have : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hklt
            omega
        have h2 := leftSplit_two_mul_ge_65 hge hle65
        omega
      rw [hsp]
      have hnode := B2M16Tree.node startChunk k (count - 2 ^ k) isRoot
        (treeDigest bytes startChunk (2 ^ k) false)
        (treeDigest bytes (startChunk + 2 ^ k) (count - 2 ^ k) false)
        hk (by omega) hbound
        (ih (2 ^ k) (by omega) startChunk false (Nat.two_pow_pos k))
        (ih (count - 2 ^ k) (by omega) (startChunk + 2 ^ k) false (by omega))
      simpa [hcount_eq] using hnode

theorem B2M16Tree.complete_treeDigest {bytes : ByteArray} {startChunk count : Nat}
    {isRoot : Bool} {cv : Digest64} (h : B2M16Tree bytes startChunk count isRoot cv) :
    treeDigest bytes startChunk count isRoot = cv := by
  induction h with
  | leaf startChunk isRoot => exact treeDigest_one bytes startChunk isRoot
  | node startChunk k rightCount isRoot leftCv rightCv hk hpos hbound hLeft hRight ihL ihR =>
    have hpowPos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hge : 2 ≤ 2 ^ k + rightCount := by omega
    have hsp : leftSplit (2 ^ k + rightCount) = 2 ^ k := by
      by_cases hklt : k < 64
      · exact leftSplit_pow2_add hklt hpos (hbound hklt)
      · have hk64 : k = 64 := by omega
        subst hk64
        exact leftSplit_pow64_add hpos
    rw [treeDigest_split bytes startChunk (2 ^ k + rightCount) isRoot hge,
        hsp, Nat.add_sub_cancel_left, ihL, ihR]

theorem hashSubtree_fst_tree (bytes : ByteArray) (startChunk count fuel : Nat)
    (isRoot : Bool) (outboard : ByteArray) (hpos : 1 ≤ count) (hfuel : count ≤ fuel) :
    B2M16Tree bytes startChunk count isRoot
      (hashSubtree bytes startChunk count isRoot outboard fuel).1 := by
  rw [hashSubtree_fst_eq_subtreeSpec,
      subtreeSpec_fst_fuel_indep bytes count fuel (count + 1) startChunk isRoot hpos hfuel (by omega)]
  exact treeDigest_tree bytes count startChunk isRoot hpos

theorem B2M16Tree.complete {bytes : ByteArray} {startChunk count : Nat}
    {isRoot : Bool} {cv : Digest64} (h : B2M16Tree bytes startChunk count isRoot cv)
    (outboard : ByteArray) (fuel : Nat) (hfuel : count ≤ fuel) :
    (hashSubtree bytes startChunk count isRoot outboard fuel).1 = cv := by
  have hpos : 1 ≤ count := by
    cases h with
    | leaf => exact Nat.le_refl 1
    | node _ k _ _ _ _ _ hr _ _ _ => have := Nat.two_pow_pos k; omega
  rw [hashSubtree_fst_eq_subtreeSpec,
      subtreeSpec_fst_fuel_indep bytes count fuel (count + 1) startChunk isRoot hpos hfuel (by omega)]
  exact h.complete_treeDigest

theorem hashSubtree_fst_iff (bytes : ByteArray) (startChunk count fuel : Nat)
    (isRoot : Bool) (outboard : ByteArray) (cv : Digest64)
    (hpos : 1 ≤ count) (hfuel : count ≤ fuel) :
    (hashSubtree bytes startChunk count isRoot outboard fuel).1 = cv ↔
      B2M16Tree bytes startChunk count isRoot cv :=
  ⟨fun heq => heq ▸ hashSubtree_fst_tree bytes startChunk count fuel isRoot outboard hpos hfuel,
   fun ht => ht.complete outboard fuel hfuel⟩

theorem B2M16Tree.unique {bytes : ByteArray} {startChunk count : Nat}
    {isRoot : Bool} {cv1 cv2 : Digest64}
    (h1 : B2M16Tree bytes startChunk count isRoot cv1)
    (h2 : B2M16Tree bytes startChunk count isRoot cv2) : cv1 = cv2 :=
  h1.complete_treeDigest.symm.trans h2.complete_treeDigest

theorem root_tree (bytes : ByteArray) :
    B2M16Tree bytes 0 (chunkCount bytes.size) true (root bytes) := by
  rw [root_eq_treeDigest]
  exact treeDigest_tree bytes (chunkCount bytes.size) 0 true (chunkCount_pos bytes.size)

/-- Exact biconditional characterizing `Cryptix.B2M16.root` via `B2M16Tree`. -/
theorem root_iff (bytes : ByteArray) (cv : Digest64) :
    root bytes = cv ↔ B2M16Tree bytes 0 (chunkCount bytes.size) true cv :=
  ⟨fun heq => heq ▸ root_tree bytes,
   fun ht => by rw [root_eq_treeDigest]; exact ht.complete_treeDigest⟩

/-! ## 3. Streaming Binary-Stack `B2M16` Model & Unconditional Root Equivalence -/

/-- One-pass `O(log N)`-RAM streaming state for `B2M16`. -/
structure StreamState where
  chunksCompleted : Nat
  stack : List Digest64
  deriving BEq, DecidableEq, Inhabited

def StreamState.empty : StreamState := ⟨0, []⟩

/-- Merge completed subtree `cv` upward while trailing 1-bits of `t` persist (up to `fuel` levels). -/
def mergeCarry : Nat → Nat → Digest64 → List Digest64 → List Digest64
  | 0, _, cv, stack => cv :: stack
  | fuel + 1, t, cv, stack =>
    if t % 2 == 1 then
      match stack with
      | left :: rest => mergeCarry fuel (t / 2) (hashNode left cv false) rest
      | [] => [cv]
    else
      cv :: stack

/-- Push a non-final chunk digest onto the streaming stack. -/
def pushChunkCv (st : StreamState) (cv : Digest64) : StreamState :=
  ⟨st.chunksCompleted + 1, mergeCarry 64 st.chunksCompleted cv st.stack⟩

/-- Push a non-final raw leaf chunk (`<= 16,384` bytes) onto the streaming stack. -/
def pushChunk (st : StreamState) (chunk : ByteArray) : StreamState :=
  pushChunkCv st (hashLeaf chunk st.chunksCompleted.toUInt64 false)

/-- Fold a non-empty CV stack right-to-left with `rightCv`, setting `isRoot = true` only on the last merge. -/
def finalizeStackAux (rightCv : Digest64) : List Digest64 → Digest64
  | [] => rightCv
  | [left] => hashNode left rightCv true
  | left :: next :: rest => finalizeStackAux (hashNode left rightCv false) (next :: rest)

/-- Finalize the streaming stack with the final chunk `lastChunk`. -/
def finalizeStack (st : StreamState) (lastChunk : ByteArray) : Digest64 :=
  match st.stack with
  | [] => hashLeaf lastChunk st.chunksCompleted.toUInt64 true
  | left :: rest =>
    let lastCv := hashLeaf lastChunk st.chunksCompleted.toUInt64 false
    finalizeStackAux lastCv (left :: rest)

/-- Feed `rem` sequential chunks of `bytes` starting at chunk index `idx` into `st`. -/
def streamFeed (bytes : ByteArray) : Nat → Nat → StreamState → StreamState
  | _, 0, st => st
  | idx, rem + 1, st =>
    let start := idx * chunkSize
    let len := chunkLen bytes.size idx
    streamFeed bytes (idx + 1) rem (pushChunk st (bytes.extract start (start + len)))

/-- One-pass streaming `B2M16` root computation over `bytes`. -/
def streamRoot (bytes : ByteArray) : Digest64 :=
  let n := chunkCount bytes.size
  let st := streamFeed bytes 0 (n - 1) StreamState.empty
  let lastIdx := n - 1
  let lastStart := lastIdx * chunkSize
  let lastLen := chunkLen bytes.size lastIdx
  finalizeStack st (bytes.extract lastStart (lastStart + lastLen))

/-- Bottom stack invariant: `q` full `2^64`-chunk trees for `[0 .. q * 2^64)`. -/
def Full64Rep (bytes : ByteArray) : Nat → List Digest64 → Prop
  | 0, stack => stack = []
  | q + 1, stack =>
    ∃ cv rest, stack = cv :: rest ∧
      cv = treeDigest bytes (q * 2 ^ 64) (2 ^ 64) false ∧
      Full64Rep bytes q rest

/-- Top binary-tree stack invariant over `[base .. base + r * 2^k)` (`k ≤ 64, r < 2^(64 - k)`). -/
def BinStackRep (bytes : ByteArray) (base : Nat) : Nat → Nat → List Digest64 → Prop
  | k, r, stack =>
    if _h0 : r = 0 then
      stack = []
    else if r % 2 = 0 then
      BinStackRep bytes base (k + 1) (r / 2) stack
    else
      ∃ cv rest,
        stack = cv :: rest ∧
        cv = treeDigest bytes (base + (r - 1) * 2 ^ k) (2 ^ k) false ∧
        BinStackRep bytes base (k + 1) (r / 2) rest
termination_by _ r _ => r
decreasing_by all_goals omega

/-- Unconditional streaming stack invariant for `t` completed chunks (`t = q * 2^64 + r`). -/
def StackRep64 (bytes : ByteArray) (t : Nat) (stack : List Digest64) : Prop :=
  ∃ top bot, stack = top ++ bot ∧
    BinStackRep bytes ((t / 2 ^ 64) * 2 ^ 64) 0 (t % 2 ^ 64) top ∧
    Full64Rep bytes (t / 2 ^ 64) bot

theorem StackRep64_zero (bytes : ByteArray) : StackRep64 bytes 0 [] := by
  refine ⟨[], [], rfl, ?_, rfl⟩
  rw [BinStackRep.eq_def]
  simp

private theorem treeDigest_split_lt64 (bytes : ByteArray) (s k r : Nat) (isRoot : Bool)
    (hk : k < 64) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 ^ k) :
    treeDigest bytes s (2 ^ k + r) isRoot =
      hashNode (treeDigest bytes s (2 ^ k) false)
               (treeDigest bytes (s + 2 ^ k) r false) isRoot := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [treeDigest_split bytes s (2 ^ k + r) isRoot (by omega),
      leftSplit_pow2_add hk hr1 hr2, Nat.add_sub_cancel_left]

private theorem treeDigest_split_64 (bytes : ByteArray) (s r : Nat) (isRoot : Bool) (hr1 : 1 ≤ r) :
    treeDigest bytes s (2 ^ 64 + r) isRoot =
      hashNode (treeDigest bytes s (2 ^ 64) false)
               (treeDigest bytes (s + 2 ^ 64) r false) isRoot := by
  rw [treeDigest_split bytes s (2 ^ 64 + r) isRoot (by omega),
      leftSplit_pow64_add hr1, Nat.add_sub_cancel_left]

private theorem mergeCarry_mod (fuel : Nat) (t : Nat) (cv : Digest64) (stack : List Digest64) :
    mergeCarry fuel t cv stack = mergeCarry fuel (t % 2 ^ fuel) cv stack := by
  induction fuel generalizing t cv stack with
  | zero => rfl
  | succ fuel ih =>
    unfold mergeCarry
    have hmod2 : (t % 2 ^ (fuel + 1)) % 2 = t % 2 := by
      rw [Nat.pow_succ, Nat.mod_mul_left_mod]
    have hdiv : (t % 2 ^ (fuel + 1)) / 2 = (t / 2) % 2 ^ fuel := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ fuel) 2, Nat.mod_mul_right_div_self]
    rw [hmod2]
    split
    · cases stack with
      | nil => rfl
      | cons left rest =>
        dsimp only
        rw [hdiv, ← ih (t / 2)]
    · rfl

private theorem mergeCarry_binStack (bytes : ByteArray) (base : Nat) :
    ∀ (rem k r : Nat) (top bot : List Digest64),
      k + rem = 64 → r < 2 ^ rem →
      BinStackRep bytes base k r top →
      (r + 1 < 2 ^ rem →
        ∃ top', mergeCarry rem r (treeDigest bytes (base + r * 2 ^ k) (2 ^ k) false) (top ++ bot) =
          top' ++ bot ∧
        BinStackRep bytes base k (r + 1) top') ∧
      (r + 1 = 2 ^ rem →
        mergeCarry rem r (treeDigest bytes (base + r * 2 ^ k) (2 ^ k) false) (top ++ bot) =
          treeDigest bytes base (2 ^ 64) false :: bot)
  | 0, k, r, top, bot, hkr, hr, hbin => by
    have hk64 : k = 64 := by omega
    have hr0 : r = 0 := by simp at hr; omega
    subst hk64; subst hr0
    rw [BinStackRep.eq_def] at hbin
    simp only [↓reduceDIte] at hbin
    subst hbin
    constructor
    · intro hlt; simp at hlt
    · intro _; simp [mergeCarry]
  | rem + 1, k, r, top, bot, hkr, hr, hbin => by
    have hkLt : k < 64 := by omega
    by_cases heven : r % 2 = 0
    · have hnot1 : (r % 2 == 1) = false := by
        simp [heven]
      have hlt_succ : r + 1 < 2 ^ (rem + 1) := by
        rw [Nat.pow_succ] at hr; omega
      constructor
      · intro _
        refine ⟨treeDigest bytes (base + r * 2 ^ k) (2 ^ k) false :: top, ?_, ?_⟩
        · unfold mergeCarry
          simp [hnot1]
        · rw [BinStackRep.eq_def]
          have hne : r + 1 ≠ 0 := by omega
          have hodd : ¬ (r + 1) % 2 = 0 := by omega
          simp only [hne, ↓reduceDIte, hodd, ↓reduceIte, Nat.add_sub_cancel]
          refine ⟨treeDigest bytes (base + r * 2 ^ k) (2 ^ k) false, top, rfl, rfl, ?_⟩
          have hdiv : (r + 1) / 2 = r / 2 := by omega
          rw [hdiv]
          by_cases hr0 : r = 0
          · subst hr0
            rw [BinStackRep.eq_def] at hbin
            simp only [↓reduceDIte] at hbin
            subst hbin
            rw [BinStackRep.eq_def]
            simp
          · rw [BinStackRep.eq_def] at hbin
            simp only [hr0, ↓reduceDIte, heven, ↓reduceIte] at hbin
            exact hbin
      · intro heq; omega
    · have hodd : r % 2 = 1 := by omega
      have hne0 : r ≠ 0 := by omega
      rw [BinStackRep.eq_def] at hbin
      simp only [hne0, ↓reduceDIte, heven, ↓reduceIte] at hbin
      obtain ⟨cv, rest, rfl, rfl, hrest⟩ := hbin
      have hstep :
          mergeCarry (rem + 1) r (treeDigest bytes (base + r * 2 ^ k) (2 ^ k) false)
            ((treeDigest bytes (base + (r - 1) * 2 ^ k) (2 ^ k) false :: rest) ++ bot) =
          mergeCarry rem (r / 2)
            (treeDigest bytes (base + (r / 2) * 2 ^ (k + 1)) (2 ^ (k + 1)) false)
            (rest ++ bot) := by
        simp only [List.cons_append, mergeCarry, hodd, beq_self_eq_true, ↓reduceIte]
        have hstart1 : base + (r - 1) * 2 ^ k = base + (r / 2) * 2 ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc]; congr 2; omega
        have hstart2 : base + r * 2 ^ k = base + (r / 2) * 2 ^ (k + 1) + 2 ^ k := by
          rw [← hstart1]
          cases r with
          | zero => omega
          | succ r' => simp [Nat.succ_mul]; omega
        rw [hstart1, hstart2]
        have hmerge := treeDigest_split_lt64 bytes (base + (r / 2) * 2 ^ (k + 1)) k (2 ^ k) false
          hkLt (Nat.two_pow_pos k) (Nat.le_refl _)
        rw [show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega] at hmerge
        rw [← hmerge]
      have hrHalf : r / 2 < 2 ^ rem := by rw [Nat.pow_succ] at hr; omega
      have ih := mergeCarry_binStack bytes base rem (k + 1) (r / 2) rest bot
        (by omega) hrHalf hrest
      constructor
      · intro hlt
        have hlt' : r / 2 + 1 < 2 ^ rem := by rw [Nat.pow_succ] at hlt; omega
        obtain ⟨top', hmerge', hbin'⟩ := ih.1 hlt'
        refine ⟨top', hstep.trans hmerge', ?_⟩
        rw [BinStackRep.eq_def]
        have hne1 : r + 1 ≠ 0 := by omega
        have hev1 : (r + 1) % 2 = 0 := by omega
        have hdiv1 : (r + 1) / 2 = r / 2 + 1 := by omega
        simp only [hne1, ↓reduceDIte, hev1, ↓reduceIte, hdiv1]
        exact hbin'
      · intro heq
        have heq' : r / 2 + 1 = 2 ^ rem := by rw [Nat.pow_succ] at heq; omega
        exact hstep.trans (ih.2 heq')

theorem pushChunkCv_preserves_StackRep64 (bytes : ByteArray) (t : Nat) (stack : List Digest64)
    (h : StackRep64 bytes t stack) :
    StackRep64 bytes (t + 1) (mergeCarry 64 t (treeDigest bytes t 1 false) stack) := by
  obtain ⟨top, bot, rfl, hbin, hbot⟩ := h
  have htr : (t / 2 ^ 64) * 2 ^ 64 + (t % 2 ^ 64) = t := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hlt : t % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt t (Nat.two_pow_pos 64)
  rw [mergeCarry_mod 64]
  have hmc := mergeCarry_binStack bytes ((t / 2 ^ 64) * 2 ^ 64) 64 0 (t % 2 ^ 64) top bot
    rfl hlt hbin
  rw [Nat.pow_zero, Nat.mul_one, htr] at hmc
  by_cases hwrap : t % 2 ^ 64 + 1 < 2 ^ 64
  · obtain ⟨top', hmerge, hbin'⟩ := hmc.1 hwrap
    have hq : (t + 1) / 2 ^ 64 = t / 2 ^ 64 := by omega
    have hr : (t + 1) % 2 ^ 64 = t % 2 ^ 64 + 1 := by omega
    exact ⟨top', bot, hmerge, by rw [hq, hr]; exact hbin', by rw [hq]; exact hbot⟩
  · have heq : t % 2 ^ 64 + 1 = 2 ^ 64 := by omega
    have hmerge := hmc.2 heq
    have hq : (t + 1) / 2 ^ 64 = t / 2 ^ 64 + 1 := by omega
    have hr : (t + 1) % 2 ^ 64 = 0 := by omega
    refine ⟨[], treeDigest bytes ((t / 2 ^ 64) * 2 ^ 64) (2 ^ 64) false :: bot,
      by simpa using hmerge, ?_, ?_⟩
    · rw [hr, BinStackRep.eq_def]; simp
    · rw [hq]
      exact ⟨_, bot, rfl, rfl, hbot⟩

private theorem streamFeed_invariant (bytes : ByteArray) :
    ∀ (rem idx : Nat) (st : StreamState),
      st.chunksCompleted = idx → StackRep64 bytes idx st.stack →
      (streamFeed bytes idx rem st).chunksCompleted = idx + rem ∧
      StackRep64 bytes (idx + rem) (streamFeed bytes idx rem st).stack
  | 0, idx, st, hc, hst => ⟨hc, hst⟩
  | rem + 1, idx, st, hc, hst => by
    unfold streamFeed pushChunk pushChunkCv
    dsimp only
    rw [hc]
    have hnext : StackRep64 bytes (idx + 1)
        (mergeCarry 64 idx (hashLeaf (bytes.extract (idx * chunkSize)
          (idx * chunkSize + chunkLen bytes.size idx)) idx.toUInt64 false) st.stack) := by
      rw [← treeDigest_one bytes idx false]
      exact pushChunkCv_preserves_StackRep64 bytes idx st.stack hst
    have ih := streamFeed_invariant bytes rem (idx + 1)
      ⟨idx + 1, mergeCarry 64 idx (hashLeaf (bytes.extract (idx * chunkSize)
        (idx * chunkSize + chunkLen bytes.size idx)) idx.toUInt64 false) st.stack⟩ rfl hnext
    simpa [Nat.add_assoc, Nat.add_comm 1 rem] using ih

private theorem Full64Rep_finalize (bytes : ByteArray) (q : Nat) :
    ∀ (bot : List Digest64) (rightCount : Nat),
      Full64Rep bytes q bot → 1 ≤ rightCount →
      match bot with
      | [] => q = 0
      | left :: rest =>
        finalizeStackAux (treeDigest bytes (q * 2 ^ 64) rightCount false) (left :: rest) =
          treeDigest bytes 0 (q * 2 ^ 64 + rightCount) true := by
  induction q with
  | zero =>
    intro bot rightCount hbot _
    unfold Full64Rep at hbot; subst hbot; rfl
  | succ q ih =>
    intro bot rightCount hbot hr
    obtain ⟨cv, rest, rfl, hcv, hrest⟩ := hbot
    dsimp only
    cases rest with
    | nil =>
      cases q with
      | zero =>
        rw [hcv]
        have h0 : 0 * 2 ^ 64 = 0 := Nat.zero_mul _
        have h1 : (0 + 1) * 2 ^ 64 = 2 ^ 64 := Nat.one_mul _
        rw [h0, h1]
        unfold finalizeStackAux
        have hs := treeDigest_split_64 bytes 0 rightCount true hr
        rw [Nat.zero_add] at hs
        exact hs.symm
      | succ q' =>
        obtain ⟨_, _, hne, _, _⟩ := hrest
        cases hne
    | cons next rest' =>
      rw [hcv]
      unfold finalizeStackAux
      have hq1 : (q + 1) * 2 ^ 64 = q * 2 ^ 64 + 2 ^ 64 := Nat.succ_mul q (2 ^ 64)
      have hmerge :
          hashNode (treeDigest bytes (q * 2 ^ 64) (2 ^ 64) false)
            (treeDigest bytes ((q + 1) * 2 ^ 64) rightCount false) false =
          treeDigest bytes (q * 2 ^ 64) (2 ^ 64 + rightCount) false := by
        rw [hq1]
        exact (treeDigest_split_64 bytes (q * 2 ^ 64) rightCount false hr).symm
      rw [hmerge]
      have hih := ih (next :: rest') (2 ^ 64 + rightCount) hrest
        (Nat.le_trans hr (Nat.le_add_left rightCount (2 ^ 64)))
      dsimp only at hih
      rw [hih, ← Nat.add_assoc, ← hq1]

private theorem BinStackRep_finalize (bytes : ByteArray) (base : Nat) :
    ∀ (k r : Nat) (top bot : List Digest64) (rightCount : Nat),
      k ≤ 64 → r < 2 ^ (64 - k) →
      BinStackRep bytes base k r top →
      1 ≤ rightCount → rightCount ≤ 2 ^ k →
      match top ++ bot with
      | [] => r = 0 ∧ bot = []
      | left :: rest =>
        match bot with
        | [] =>
          finalizeStackAux (treeDigest bytes (base + r * 2 ^ k) rightCount false) (left :: rest) =
            treeDigest bytes base (r * 2 ^ k + rightCount) true
        | bHead :: bTail =>
          finalizeStackAux (treeDigest bytes (base + r * 2 ^ k) rightCount false) (left :: rest) =
            finalizeStackAux (treeDigest bytes base (r * 2 ^ k + rightCount) false) (bHead :: bTail)
  | k, r, top, bot, rightCount, hk, hr, hbin, hr1, hr2 => by
    by_cases h0 : r = 0
    · subst h0
      rw [BinStackRep.eq_def] at hbin
      simp only [↓reduceDIte] at hbin
      subst hbin
      cases bot with
      | nil => exact ⟨rfl, rfl⟩
      | cons bHead bTail => simp
    · have hkLt : k < 64 := by
        by_cases h64 : k = 64
        · subst h64; simp at hr; omega
        · omega
      by_cases he : r % 2 = 0
      · rw [BinStackRep.eq_def] at hbin
        simp only [h0, ↓reduceDIte, he, ↓reduceIte] at hbin
        have hrHalf : r / 2 < 2 ^ (64 - (k + 1)) := by
          have : 64 - k = (64 - (k + 1)) + 1 := by omega
          rw [this, Nat.pow_succ] at hr; omega
        have hrEq : (r / 2) * 2 ^ (k + 1) = r * 2 ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc]; congr 1; omega
        have ih := BinStackRep_finalize bytes base (k + 1) (r / 2) top bot rightCount
          (by omega) hrHalf hbin hr1 (by rw [Nat.pow_succ]; omega)
        rw [hrEq] at ih
        generalize htb : top ++ bot = s at ih ⊢
        cases s with
        | nil => exact absurd ih.1 (by omega)
        | cons left rest => exact ih
      · rw [BinStackRep.eq_def] at hbin
        simp only [h0, ↓reduceDIte, he, ↓reduceIte] at hbin
        obtain ⟨cv, rest, rfl, rfl, hrest⟩ := hbin
        have hstartEq : base + (r - 1) * 2 ^ k + 2 ^ k = base + r * 2 ^ k := by
          cases r with
          | zero => omega
          | succ r' => simp [Nat.succ_mul]; omega
        have hrHalf : r / 2 < 2 ^ (64 - (k + 1)) := by
          have : 64 - k = (64 - (k + 1)) + 1 := by omega
          rw [this, Nat.pow_succ] at hr; omega
        have hrEq : (r / 2) * 2 ^ (k + 1) = (r - 1) * 2 ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc]; congr 1; omega
        simp only [List.cons_append]
        cases hrb : rest ++ bot with
        | nil =>
          have hnil := List.append_eq_nil_iff.mp hrb
          obtain ⟨rfl, rfl⟩ := hnil
          have hr1Eq : r = 1 := by
            by_cases h1 : r = 1
            · exact h1
            · have ih := BinStackRep_finalize bytes base (k + 1) (r / 2) [] [] (2 ^ k + rightCount)
                (by omega) hrHalf hrest (by omega) (by rw [Nat.pow_succ]; omega)
              simp at ih; omega
          subst hr1Eq
          simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul, finalizeStackAux]
          exact (treeDigest_split_lt64 bytes base k rightCount true hkLt hr1 hr2).symm
        | cons next rem =>
          simp only [finalizeStackAux]
          have hmerge :
              hashNode (treeDigest bytes (base + (r - 1) * 2 ^ k) (2 ^ k) false)
                (treeDigest bytes (base + r * 2 ^ k) rightCount false) false =
              treeDigest bytes (base + (r / 2) * 2 ^ (k + 1)) (2 ^ k + rightCount) false := by
            rw [← hstartEq, ← hrEq]
            exact (treeDigest_split_lt64 bytes (base + (r / 2) * 2 ^ (k + 1)) k rightCount false
              hkLt hr1 hr2).symm
          rw [hmerge]
          have ih := BinStackRep_finalize bytes base (k + 1) (r / 2) rest bot (2 ^ k + rightCount)
            (by omega) hrHalf hrest (by omega) (by rw [Nat.pow_succ]; omega)
          rw [hrb] at ih
          have hcnt : (r / 2) * 2 ^ (k + 1) + (2 ^ k + rightCount) = r * 2 ^ k + rightCount := by
            rw [hrEq]
            cases r with
            | zero => omega
            | succ r' => simp [Nat.succ_mul]; omega
          rw [hcnt] at ih
          exact ih
termination_by _ r _ _ _ => r
decreasing_by all_goals omega

theorem StackRep64_finalize (bytes : ByteArray) (t : Nat) :
    ∀ (stack : List Digest64), StackRep64 bytes t stack →
    match stack with
    | [] => t = 0
    | left :: rest =>
      finalizeStackAux (treeDigest bytes t 1 false) (left :: rest) =
        treeDigest bytes 0 (t + 1) true
  | [], h => by
    obtain ⟨top, bot, hst, hbin, hbot⟩ := h
    have htr : (t / 2 ^ 64) * 2 ^ 64 + (t % 2 ^ 64) = t := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hlt64 : t % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt t (Nat.two_pow_pos 64)
    have hb := BinStackRep_finalize bytes ((t / 2 ^ 64) * 2 ^ 64) 0 (t % 2 ^ 64) top bot 1
      (by omega) (by simpa using hlt64) hbin (by omega) (by decide)
    rw [Nat.pow_zero, Nat.mul_one, htr, ← hst] at hb
    obtain ⟨hr0, rfl⟩ := hb
    cases hq : t / 2 ^ 64 with
    | zero => rw [hq, Nat.zero_mul, Nat.zero_add] at htr; omega
    | succ q' => rw [hq] at hbot; obtain ⟨_, _, hne, _, _⟩ := hbot; cases hne
  | left :: rest, h => by
    dsimp only
    obtain ⟨top, bot, hst, hbin, hbot⟩ := h
    have htr : (t / 2 ^ 64) * 2 ^ 64 + (t % 2 ^ 64) = t := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hlt64 : t % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt t (Nat.two_pow_pos 64)
    have hb := BinStackRep_finalize bytes ((t / 2 ^ 64) * 2 ^ 64) 0 (t % 2 ^ 64) top bot 1
      (by omega) (by simpa using hlt64) hbin (by omega) (by decide)
    rw [Nat.pow_zero, Nat.mul_one, htr, ← hst] at hb
    dsimp only at hb
    cases bot with
    | nil =>
      dsimp only at hb
      cases hq : t / 2 ^ 64 with
      | zero => rw [hq, Nat.zero_mul] at hb htr; rw [Nat.zero_add] at htr; rw [hb, htr]
      | succ q' => rw [hq] at hbot; obtain ⟨_, _, hne, _, _⟩ := hbot; cases hne
    | cons bHead bTail =>
      dsimp only at hb
      have hf := Full64Rep_finalize bytes (t / 2 ^ 64) (bHead :: bTail) (t % 2 ^ 64 + 1) hbot (by omega)
      dsimp only at hf
      rw [hb, hf, show (t / 2 ^ 64) * 2 ^ 64 + (t % 2 ^ 64 + 1) = t + 1 by omega]

/-- Unconditional equivalence between the one-pass `O(log N)` streaming binary-stack model
`streamRoot` and `Cryptix.B2M16.root` for ALL `bytes : ByteArray`! -/
theorem streamRoot_eq_root (bytes : ByteArray) : streamRoot bytes = root bytes := by
  unfold streamRoot
  let n := chunkCount bytes.size
  have hnPos : 0 < n := chunkCount_pos bytes.size
  have hinv := streamFeed_invariant bytes (n - 1) 0 StreamState.empty rfl (StackRep64_zero bytes)
  rw [Nat.zero_add] at hinv
  obtain ⟨hc, hrep⟩ := hinv
  have hfin := StackRep64_finalize bytes (n - 1) (streamFeed bytes 0 (n - 1) StreamState.empty).stack hrep
  rw [root_eq_treeDigest]
  unfold finalizeStack
  dsimp only
  rw [hc]
  cases hst : (streamFeed bytes 0 (n - 1) StreamState.empty).stack with
  | nil =>
    rw [hst] at hfin
    have hn1 : chunkCount bytes.size = 1 := by omega
    have hsub : chunkCount bytes.size - 1 = 0 := by omega
    change hashLeaf (bytes.extract ((chunkCount bytes.size - 1) * chunkSize)
      ((chunkCount bytes.size - 1) * chunkSize + chunkLen bytes.size (chunkCount bytes.size - 1)))
      (chunkCount bytes.size - 1).toUInt64 true = treeDigest bytes 0 (chunkCount bytes.size) true
    rw [hsub, hn1]
    exact (treeDigest_one bytes 0 true).symm
  | cons left rest =>
    rw [hst] at hfin
    dsimp only at hfin
    have hnadd : chunkCount bytes.size - 1 + 1 = chunkCount bytes.size := by omega
    change finalizeStackAux
      (hashLeaf (bytes.extract ((chunkCount bytes.size - 1) * chunkSize)
        ((chunkCount bytes.size - 1) * chunkSize + chunkLen bytes.size (chunkCount bytes.size - 1)))
        (chunkCount bytes.size - 1).toUInt64 false) (left :: rest) =
      treeDigest bytes 0 (chunkCount bytes.size) true
    rw [← treeDigest_one bytes (chunkCount bytes.size - 1) false, hfin, hnadd]

/-! ## 4. Salt & Domain Separation Injectivity -/

theorem leafSalt_toList (idx : UInt64) (len : UInt32) (isRoot : Bool) :
    (leafSalt idx len isRoot).data.toList =
      word64Bytes idx ++ word32Bytes len ++ word32Bytes (if isRoot then 1 else 0) := by
  unfold leafSalt
  rw [pushWord32_toList, pushWord32_toList, pushWord64_toList]
  have he : (ByteArray.emptyWithCapacity 16).data.toList = [] := rfl
  rw [he, List.nil_append]

theorem nodeSalt_toList (isRoot : Bool) :
    (nodeSalt isRoot).data.toList =
      word32Bytes (if isRoot then 1 else 0) ++ word32Bytes 0 ++ word64Bytes 0 := by
  unfold nodeSalt
  rw [pushWord64_toList, pushWord32_toList, pushWord32_toList]
  have he : (ByteArray.emptyWithCapacity 16).data.toList = [] := rfl
  rw [he, List.nil_append]

/-- `leafSalt` is injective in `(idx, len, isRoot)`. -/
theorem leafSalt_injective {idx1 idx2 : UInt64} {len1 len2 : UInt32} {r1 r2 : Bool}
    (h : leafSalt idx1 len1 r1 = leafSalt idx2 len2 r2) :
    idx1 = idx2 ∧ len1 = len2 ∧ r1 = r2 := by
  have hl := congrArg (fun b => b.data.toList) h
  rw [leafSalt_toList, leafSalt_toList] at hl
  have h1 := List.append_inj hl (by simp [word64Bytes_length, word32Bytes_length])
  have h2 := List.append_inj h1.1 (by simp [word64Bytes_length])
  have hidx := word64Bytes_injective h2.1
  have hlen := word32Bytes_injective h2.2
  have hrootU32 := word32Bytes_injective h1.2
  have hroot : r1 = r2 := by cases r1 <;> cases r2 <;> simp_all
  exact ⟨hidx, hlen, hroot⟩

/-- `nodeSalt` is injective in `isRoot`. -/
theorem nodeSalt_injective {r1 r2 : Bool} (h : nodeSalt r1 = nodeSalt r2) : r1 = r2 := by
  cases r1 <;> cases r2
  · rfl
  · exfalso; exact (by decide : nodeSalt false ≠ nodeSalt true) h
  · exfalso; exact (by decide : nodeSalt true ≠ nodeSalt false) h
  · rfl

/-- Leaf and internal-node `BLAKE2b-512` initial chaining states are unconditionally disjoint
for EVERY `(idx, len, r1, r2)`. -/
theorem leaf_node_initState_ne (idx : UInt64) (len : UInt32) (r1 r2 : Bool) :
    initState512 (leafSalt idx len r1) DomainTag.ixB2mLeaf.personal ≠
      initState512 (nodeSalt r2) DomainTag.ixB2mNode.personal := by
  intro heq
  have hw6 := congrArg Digest64.w6 heq
  unfold initState512 initState at hw6
  dsimp only at hw6
  exact (by decide :
    iv.w6 ^^^ word64 DomainTag.ixB2mLeaf.personal 0 ≠
    iv.w6 ^^^ word64 DomainTag.ixB2mNode.personal 0) hw6

/-- Distinct `(idx, len, isRoot)` leaf parameters ALWAYS produce distinct `BLAKE2b-512` initial states. -/
theorem leaf_initState_injective {idx1 idx2 : UInt64} {len1 len2 : UInt32} {r1 r2 : Bool}
    (h : initState512 (leafSalt idx1 len1 r1) DomainTag.ixB2mLeaf.personal =
         initState512 (leafSalt idx2 len2 r2) DomainTag.ixB2mLeaf.personal) :
    idx1 = idx2 ∧ len1 = len2 ∧ r1 = r2 := by
  have hs1 : (leafSalt idx1 len1 r1).size = 16 := leafSalt_size idx1 len1 r1
  have hs2 : (leafSalt idx2 len2 r2).size = 16 := leafSalt_size idx2 len2 r2
  have hp : DomainTag.ixB2mLeaf.personal.size = 16 := by decide
  obtain ⟨hsalt, _⟩ := initState512_injective_of_size_eq
    (by omega) (by omega) (by omega) rfl h
  exact leafSalt_injective hsalt

/-- Distinct `isRoot` node flags ALWAYS produce distinct `BLAKE2b-512` initial states. -/
theorem node_initState_injective {r1 r2 : Bool}
    (h : initState512 (nodeSalt r1) DomainTag.ixB2mNode.personal =
         initState512 (nodeSalt r2) DomainTag.ixB2mNode.personal) :
    r1 = r2 := by
  have hs1 : (nodeSalt r1).size = 16 := nodeSalt_size r1
  have hs2 : (nodeSalt r2).size = 16 := nodeSalt_size r2
  have hp : DomainTag.ixB2mNode.personal.size = 16 := by decide
  obtain ⟨hsalt, _⟩ := initState512_injective_of_size_eq
    (by omega) (by omega) (by omega) rfl h
  exact nodeSalt_injective hsalt

/-! ## 5. Full `E9 08` Outboard Size, Completeness, Soundness & Single-Chunk Verification -/

/-- Exact pre-order outboard body size for `count` chunks (`(count - 1) * 128` bytes). -/
theorem subtreeSpec_snd_size (bytes : ByteArray) :
    ∀ (fuel startChunk count : Nat) (isRoot : Bool),
      1 ≤ count → count ≤ fuel →
      (subtreeSpec bytes startChunk count isRoot fuel).2.size = (count - 1) * nodePairSize
  | 0, _, count, _, h1, hfuel => by omega
  | fuel + 1, startChunk, count, isRoot, h1, hfuel => by
    unfold subtreeSpec
    by_cases hle : count ≤ 1
    · have hc1 : count = 1 := by omega
      subst hc1
      simp only [Nat.le_refl, ↓reduceIte, byteArray_size_empty, Nat.sub_self, Nat.zero_mul]
    · simp only [hle, ↓reduceIte]
      have hge2 : 2 ≤ count := by omega
      have hsp_pos := leftSplit_pos hge2
      have hsp_lt := leftSplit_lt hge2
      have ihL := subtreeSpec_snd_size bytes fuel startChunk (leftSplit count) false
        hsp_pos (by omega)
      have ihR := subtreeSpec_snd_size bytes fuel (startChunk + leftSplit count)
        (count - leftSplit count) false (by omega) (by omega)
      simp only [ByteArray.size_append, Digest64.toBytes_size, ihL, ihR, nodePairSize]
      omega

/-- Exact `E9 08` outboard byte length for ALL `bytes` and every 2-byte `ver`. -/
theorem hashAndOutboard_outboard_size (bytes ver : ByteArray) (hver : ver.size = 2) :
    (hashAndOutboard bytes ver).2.size = expectedOutboardSize bytes.size := by
  unfold hashAndOutboard expectedOutboardSize
  rw [hashSubtree_eq_append_subtreeSpec]
  dsimp only
  rw [ByteArray.size_append, pushWord64_size, ByteArray.size_append, hver,
      subtreeSpec_snd_size bytes (chunkCount bytes.size + 1) 0 (chunkCount bytes.size) true
        (chunkCount_pos bytes.size) (by omega)]
  have htag : outboardTag.size = 2 := rfl
  rw [htag]
  rfl

/-- Exact `parseOutboardHeader` acceptance on any `hashAndOutboard` output with `bytes.size < 2^64`. -/
theorem parseOutboardHeader_hashAndOutboard (bytes : ByteArray) (hsz : bytes.size < 2 ^ 64) :
    parseOutboardHeader (hashAndOutboard bytes).2 none defaultVersion =
      .ok (defaultVersion, bytes.size) := by
  have hob_size : (hashAndOutboard bytes).2.size = expectedOutboardSize bytes.size :=
    hashAndOutboard_outboard_size bytes defaultVersion rfl
  have hob_ge : outboardHeaderSize ≤ (hashAndOutboard bytes).2.size := by
    rw [hob_size]; unfold expectedOutboardSize; omega
  have hob_eq : (hashAndOutboard bytes).2 =
      pushWord64 (outboardTag ++ defaultVersion) bytes.size.toUInt64 ++
        (subtreeSpec bytes 0 (chunkCount bytes.size) true (chunkCount bytes.size + 1)).2 := by
    unfold hashAndOutboard
    rw [hashSubtree_eq_append_subtreeSpec]
  have hpre_eq : outboardTag ++ defaultVersion = ⟨#[0xE9, 0x08, 0x00, 0x06]⟩ := by
    apply byteArray_ext_toList
    rw [byteArray_toList_append]
    rfl
  have hpre_sz : (outboardTag ++ defaultVersion).size = 4 := by
    rw [hpre_eq]; rfl
  have hpush_sz : (pushWord64 (outboardTag ++ defaultVersion) bytes.size.toUInt64).size = 12 := by
    rw [pushWord64_size, hpre_sz]
  have hboz : ∀ i < 4, byteOrZero (hashAndOutboard bytes).2 i =
      byteOrZero ⟨#[0xE9, 0x08, 0x00, 0x06]⟩ i := by
    intro i hi
    rw [hob_eq, byteOrZero_append_left (by omega), pushWord64_eq_append,
        byteOrZero_append_left (by omega), hpre_eq]
  have hb0 : byteOrZero (hashAndOutboard bytes).2 0 = 0xE9 := by
    rw [hboz 0 (by omega)]; rfl
  have hb1 : byteOrZero (hashAndOutboard bytes).2 1 = 0x08 := by
    rw [hboz 1 (by omega)]; rfl
  have hb2 : byteOrZero (hashAndOutboard bytes).2 2 = 0x00 := by
    rw [hboz 2 (by omega)]; rfl
  have hb3 : byteOrZero (hashAndOutboard bytes).2 3 = 0x06 := by
    rw [hboz 3 (by omega)]; rfl
  have hword4 : word64 (hashAndOutboard bytes).2 4 = bytes.size.toUInt64 := by
    rw [hob_eq]
    simpa [hpre_sz] using word64_pushWord64_suffix (outboardTag ++ defaultVersion)
      (subtreeSpec bytes 0 (chunkCount bytes.size) true (chunkCount bytes.size + 1)).2
      bytes.size.toUInt64
  have hlen : (word64 (hashAndOutboard bytes).2 4).toNat = bytes.size := by
    rw [hword4]
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hsz
  unfold parseOutboardHeader
  have hnot_lt : ¬ (hashAndOutboard bytes).2.size < outboardHeaderSize := by omega
  have hsz_ver : (defaultVersion.size != 2) = false := by decide
  have hmaj : byteOrZero defaultVersion 0 = 0x00 := rfl
  have hmin : byteOrZero defaultVersion 1 = 0x06 := rfl
  have hob_match : ((hashAndOutboard bytes).2.size != expectedOutboardSize bytes.size) = false := by
    simp [hob_size]
  simp only [hnot_lt, ↓reduceIte, hsz_ver, Bool.false_eq_true, hb0, hb1, hb2, hb3, hmaj, hmin,
    hlen, hob_match, pure, Except.pure]
  rfl

/-- Completeness of `verifySubtreeAt` over any framed pre-order outboard body `pre ++ body ++ post`. -/
theorem verifySubtreeAt_complete (bytes : ByteArray) (fuel : Nat) :
    ∀ (startChunk count : Nat) (isRoot : Bool) (pre post : ByteArray),
      1 ≤ count → count ≤ fuel → startChunk + count ≤ chunkCount bytes.size →
      verifySubtreeAt (subtreeSpec bytes startChunk count isRoot fuel).1
        (pre ++ (subtreeSpec bytes startChunk count isRoot fuel).2 ++ post) pre.size
        bytes bytes.size startChunk count isRoot fuel =
        .ok (pre.size + (subtreeSpec bytes startChunk count isRoot fuel).2.size) := by
  induction fuel with
  | zero =>
    intro _ count _ _ _ h1 hfuel _
    omega
  | succ fuel ih =>
    intro startChunk count isRoot pre post h1 hfuel hbound
    unfold subtreeSpec verifySubtreeAt
    by_cases hle : count ≤ 1
    · simp only [hle, ↓reduceIte]
      have hidx : startChunk < chunkCount bytes.size := by omega
      have hend := chunkLen_end_le hidx
      have hnot_gt : ¬ (startChunk * chunkSize + chunkLen bytes.size startChunk > bytes.size) := by omega
      simp only [hnot_gt, ↓reduceIte, Digest64.beq_self, byteArray_size_empty, Nat.add_zero]
    · simp only [hle, ↓reduceIte]
      have hge2 : 2 ≤ count := by omega
      have hsp_pos := leftSplit_pos hge2
      have hsp_lt := leftSplit_lt hge2
      have ihL := ih startChunk (leftSplit count) false
      have ihR := ih (startChunk + leftSplit count) (count - leftSplit count) false
      cases hL : subtreeSpec bytes startChunk (leftSplit count) false fuel with
      | mk leftCv leftOb =>
        cases hR : subtreeSpec bytes (startChunk + leftSplit count)
            (count - leftSplit count) false fuel with
        | mk rightCv rightOb =>
          dsimp only
          have hpair := Digest64.ofBytesAt?_append_pair pre leftCv rightCv (leftOb ++ rightOb ++ post)
          have hob_pair : pre ++ (leftCv.toBytes ++ rightCv.toBytes ++ leftOb ++ rightOb) ++ post =
              pre ++ (leftCv.toBytes ++ rightCv.toBytes) ++ (leftOb ++ rightOb ++ post) := by
            simp only [byteArray_append_assoc]
          rw [← hob_pair] at hpair
          rw [hpair.1, hpair.2]
          simp only [Digest64.bne_self, Bool.false_eq_true, ↓reduceIte]
          have hpreL_sz : (pre ++ leftCv.toBytes ++ rightCv.toBytes).size = pre.size + nodePairSize := by
            simp only [ByteArray.size_append, Digest64.toBytes_size, nodePairSize]
          have hobL : pre ++ (leftCv.toBytes ++ rightCv.toBytes ++ leftOb ++ rightOb) ++ post =
              (pre ++ leftCv.toBytes ++ rightCv.toBytes) ++ leftOb ++ (rightOb ++ post) := by
            simp only [byteArray_append_assoc]
          have hVL := ihL (pre ++ leftCv.toBytes ++ rightCv.toBytes) (rightOb ++ post)
            hsp_pos (by omega) (by omega)
          rw [hL] at hVL
          dsimp only at hVL
          rw [← hobL, hpreL_sz] at hVL
          rw [hVL]
          dsimp only
          have hpreR_sz : ((pre ++ leftCv.toBytes ++ rightCv.toBytes) ++ leftOb).size =
              pre.size + nodePairSize + leftOb.size := by
            rw [ByteArray.size_append, hpreL_sz]
          have hobR : pre ++ (leftCv.toBytes ++ rightCv.toBytes ++ leftOb ++ rightOb) ++ post =
              ((pre ++ leftCv.toBytes ++ rightCv.toBytes) ++ leftOb) ++ rightOb ++ post := by
            simp only [byteArray_append_assoc]
          have hVR := ihR ((pre ++ leftCv.toBytes ++ rightCv.toBytes) ++ leftOb) post
            (by omega) (by omega) (by omega)
          rw [hR] at hVR
          dsimp only at hVR
          rw [← hobR, hpreR_sz] at hVR
          rw [hVR]
          have hszEq : pre.size + nodePairSize + leftOb.size + rightOb.size =
              pre.size + (leftCv.toBytes ++ rightCv.toBytes ++ leftOb ++ rightOb).size := by
            simp only [ByteArray.size_append, Digest64.toBytes_size, nodePairSize]
            omega
          rw [hszEq]

/-- **Outboard Completeness Capstone:** for ALL `bytes` with `bytes.size < 2^64`,
`verifyWithOutboard` accepts `(hashAndOutboard bytes)` with `.ok ()`! -/
theorem verifyWithOutboard_complete (bytes : ByteArray) (hsz : bytes.size < 2 ^ 64) :
    verifyWithOutboard (hashAndOutboard bytes).1 (hashAndOutboard bytes).2 bytes = .ok () := by
  unfold verifyWithOutboard
  have hhdr := parseOutboardHeader_hashAndOutboard bytes hsz
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  rw [hhdr]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  let header := pushWord64 (outboardTag ++ defaultVersion) bytes.size.toUInt64
  have hhdr_sz : header.size = outboardHeaderSize := by
    change (pushWord64 (outboardTag ++ defaultVersion) bytes.size.toUInt64).size = outboardHeaderSize
    rw [pushWord64_size, ByteArray.size_append]
    rfl
  have hob_eq : (hashAndOutboard bytes).2 =
      header ++ (subtreeSpec bytes 0 (chunkCount bytes.size) true (chunkCount bytes.size + 1)).2 ++
      ByteArray.empty := by
    unfold hashAndOutboard
    rw [hashSubtree_eq_append_subtreeSpec, byteArray_append_empty]
  have hr_eq : (hashAndOutboard bytes).1 =
      (subtreeSpec bytes 0 (chunkCount bytes.size) true (chunkCount bytes.size + 1)).1 := by
    unfold hashAndOutboard
    rw [hashSubtree_eq_append_subtreeSpec]
  have hcomp := verifySubtreeAt_complete bytes (chunkCount bytes.size + 1) 0 (chunkCount bytes.size)
    true header ByteArray.empty (chunkCount_pos bytes.size) (by omega) (by omega)
  rw [← hob_eq, ← hr_eq, hhdr_sz] at hcomp
  rw [hcomp]
  have hob_sz : (hashAndOutboard bytes).2.size =
      outboardHeaderSize +
        (subtreeSpec bytes 0 (chunkCount bytes.size) true (chunkCount bytes.size + 1)).2.size := by
    rw [hob_eq, byteArray_append_empty, ByteArray.size_append, hhdr_sz]
  rw [← hob_sz]
  simp

/-- Soundness of `verifySubtreeAt`: any successful verification implies `expectedRoot` equals
the canonical `hashSubtree` root digest (and exact `consumed = obIdx + (count - 1) * 128`). -/
theorem verifySubtreeAt_sound (outboard bytes : ByteArray) (byteLen : Nat) :
    ∀ (fuel : Nat) (expectedRoot : Digest64) (obIdx startChunk count : Nat)
      (isRoot : Bool) (nextOb : Nat),
      bytes.size = byteLen →
      verifySubtreeAt expectedRoot outboard obIdx bytes byteLen startChunk count isRoot fuel =
        .ok nextOb →
      expectedRoot = (subtreeSpec bytes startChunk count isRoot fuel).1 ∧
      (1 ≤ count → nextOb = obIdx + (count - 1) * nodePairSize)
  | 0, _, _, _, _, _, _, _, h => by
    simp [verifySubtreeAt] at h
  | fuel + 1, expectedRoot, obIdx, startChunk, count, isRoot, nextOb, hlen, h => by
    unfold verifySubtreeAt at h
    unfold subtreeSpec
    by_cases hle : count ≤ 1
    · simp only [hle, ↓reduceIte] at h ⊢
      split at h
      · cases h
      · split at h
        · next heq =>
          injection h with hnext
          have heq' := (Digest64.beq_iff_eq _ _).mp heq
          subst hlen
          refine ⟨heq'.symm, fun h1 => ?_⟩
          have hc1 : count = 1 := by omega
          subst hc1; omega
        · cases h
    · simp only [hle, ↓reduceIte] at h ⊢
      cases hL : Digest64.ofBytesAt? outboard obIdx with
      | none => rw [hL] at h; simp at h
      | some leftCv =>
        cases hR : Digest64.ofBytesAt? outboard (obIdx + 64) with
        | none => rw [hL, hR] at h; simp at h
        | some rightCv =>
          rw [hL, hR] at h
          dsimp only at h
          split at h
          · cases h
          · next hmatch =>
            have hroot : hashNode leftCv rightCv isRoot = expectedRoot :=
              Digest64.eq_of_bne_false (by simpa using hmatch)
            cases hVL : verifySubtreeAt leftCv outboard (obIdx + nodePairSize)
                bytes byteLen startChunk (leftSplit count) false fuel with
            | error e => rw [hVL] at h; cases h
            | ok midOb =>
              rw [hVL] at h
              have hge2 : 2 ≤ count := by omega
              have hsp_pos := leftSplit_pos hge2
              have hsp_lt := leftSplit_lt hge2
              obtain ⟨heqL, hconsL⟩ :=
                verifySubtreeAt_sound outboard bytes byteLen fuel leftCv (obIdx + nodePairSize)
                  startChunk (leftSplit count) false midOb hlen hVL
              obtain ⟨heqR, hconsR⟩ :=
                verifySubtreeAt_sound outboard bytes byteLen fuel rightCv midOb
                  (startChunk + leftSplit count) (count - leftSplit count) false nextOb hlen h
              refine ⟨by rw [← hroot, heqL, heqR], fun _ => ?_⟩
              have h1 := hconsL hsp_pos
              have h2 := hconsR (by omega)
              rw [h2, h1]
              unfold nodePairSize
              omega

/-- **Outboard Soundness Capstone:** for ALL `expectedRoot, outboard, bytes, maxMinor?, expectedVersion`,
if `verifyWithOutboard` returns `.ok ()`, then `expectedRoot = root bytes` (unconditionally!). -/
theorem verifyWithOutboard_sound (expectedRoot : Digest64) (outboard bytes : ByteArray)
    (maxMinor? : Option UInt8 := none) (expectedVersion : ByteArray := defaultVersion)
    (hok : verifyWithOutboard expectedRoot outboard bytes maxMinor? expectedVersion = .ok ()) :
    expectedRoot = root bytes := by
  unfold verifyWithOutboard at hok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
  cases hhdr : parseOutboardHeader outboard maxMinor? expectedVersion with
  | error e => rw [hhdr] at hok; cases hok
  | ok pair =>
    rw [hhdr] at hok
    rcases pair with ⟨ver, declaredLen⟩
    dsimp only at hok
    by_cases hlen : bytes.size != declaredLen
    · simp only [hlen, ↓reduceIte] at hok; cases hok
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hok
      have hsz : bytes.size = declaredLen := by simpa [bne_iff_ne] using hlen
      cases hv : verifySubtreeAt expectedRoot outboard outboardHeaderSize bytes declaredLen
          0 (chunkCount declaredLen) true (chunkCount declaredLen + 1) with
      | error e => rw [hv] at hok; cases hok
      | ok consumed =>
        obtain ⟨heq, _⟩ := verifySubtreeAt_sound outboard bytes declaredLen
          (chunkCount declaredLen + 1) expectedRoot outboardHeaderSize 0
          (chunkCount declaredLen) true consumed hsz hv
        rw [root_eq_treeDigest, treeDigest, hsz]
        exact heq

/-- Exact biconditional specification of single-chunk streaming verification `verifySingleChunk`. -/
theorem verifySingleChunk_ok_iff (expectedCv : Digest64) (declaredLen chunkIdx : Nat)
    (chunk : ByteArray) :
    verifySingleChunk expectedCv declaredLen chunkIdx chunk = .ok () ↔
      chunkIdx < chunkCount declaredLen ∧
      chunk.size = chunkLen declaredLen chunkIdx ∧
      hashLeaf chunk chunkIdx.toUInt64 (chunkCount declaredLen == 1) = expectedCv := by
  unfold verifySingleChunk
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  by_cases hge : chunkIdx ≥ chunkCount declaredLen
  · simp only [hge, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro ⟨hlt, _⟩; omega
  · simp only [hge, ↓reduceIte]
    by_cases hsz : chunk.size != chunkLen declaredLen chunkIdx
    · simp only [hsz, ↓reduceIte]
      have hne : chunk.size ≠ chunkLen declaredLen chunkIdx := bne_iff_ne.mp hsz
      constructor
      · intro h; cases h
      · intro ⟨_, heq, _⟩; exact absurd heq hne
    · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
      have hszEq : chunk.size = chunkLen declaredLen chunkIdx := by
        simpa [bne_iff_ne] using hsz
      by_cases hhash : hashLeaf chunk chunkIdx.toUInt64 (chunkCount declaredLen == 1) != expectedCv
      · simp only [hhash, ↓reduceIte]
        have hne : hashLeaf chunk chunkIdx.toUInt64 (chunkCount declaredLen == 1) ≠ expectedCv :=
          (Digest64.bne_iff_ne _ _).mp hhash
        constructor
        · intro h; cases h
        · intro ⟨_, _, heq⟩; exact absurd heq hne
      · simp only [hhash, Bool.false_eq_true, ↓reduceIte]
        have heq : hashLeaf chunk chunkIdx.toUInt64 (chunkCount declaredLen == 1) = expectedCv :=
          Digest64.eq_of_bne_false (by simpa using hhash)
        constructor
        · intro _; exact ⟨by omega, hszEq, heq⟩
        · intro _; trivial

/-- Single-chunk streaming soundness: checks exact chunk bounds, length (`≤ 16384`),
`hashLeaf` digest, and root-flag binding (`isRoot ↔ chunkCount declaredLen = 1 ↔ declaredLen ≤ 16384`). -/
theorem verifySingleChunk_sound {expectedCv : Digest64} {declaredLen chunkIdx : Nat}
    {chunk : ByteArray}
    (hok : verifySingleChunk expectedCv declaredLen chunkIdx chunk = .ok ()) :
    chunkIdx < chunkCount declaredLen ∧
    chunk.size = chunkLen declaredLen chunkIdx ∧
    chunk.size ≤ chunkSize ∧
    hashLeaf chunk chunkIdx.toUInt64 (decide (chunkCount declaredLen = 1)) = expectedCv ∧
    (chunkCount declaredLen = 1 ↔ declaredLen ≤ chunkSize) := by
  obtain ⟨hidx, hsz, hhash⟩ := (verifySingleChunk_ok_iff expectedCv declaredLen chunkIdx chunk).mp hok
  have hdec : (chunkCount declaredLen == 1) = decide (chunkCount declaredLen = 1) := by
    cases h : decide (chunkCount declaredLen = 1) <;> simp_all
  rw [hdec] at hhash
  exact ⟨hidx, hsz, hsz ▸ chunkLen_le_chunkSize declaredLen chunkIdx, hhash,
    chunkCount_eq_one_iff declaredLen⟩

/-- Completeness of `verifySingleChunk` on every valid chunk slice extracted from `bytes`. -/
theorem verifySingleChunk_of_extract (bytes : ByteArray) (chunkIdx : Nat)
    (hidx : chunkIdx < chunkCount bytes.size) :
    let start := chunkIdx * chunkSize
    let len := chunkLen bytes.size chunkIdx
    let chunk := bytes.extract start (start + len)
    verifySingleChunk (hashLeaf chunk chunkIdx.toUInt64 (chunkCount bytes.size == 1))
      bytes.size chunkIdx chunk = .ok () := by
  rw [verifySingleChunk_ok_iff]
  refine ⟨hidx, ?_, rfl⟩
  rw [ByteArray.size_extract]
  have hend := chunkLen_end_le hidx
  omega

end Cryptix.B2M16
