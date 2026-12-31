import Cryptix.CertiFRI.P3.V7Transcript

/-!
# Protocol `v7` / `v7-zk` `BLAKE2b-512` Domain Separation and Transcript Soundness

Formalizes the domain-separation and byte-encoding injectivity properties of
Protocol `v7` / `v7-zk` (`Cryptix.CertiFRI.P3.V7Transcript` and `Cryptix.CertiFRI.P3.GoldilocksExt5`):

1. **RFC 7693 `BLAKE2b-512` domain separation (`Blake2bDomain`):**
   * `blake2bDomain_personalBytes_size_le_16`: every tag fits in the 16-byte
     RFC 7693 §2.5 `personal` field (no silent truncation).
   * `blake2bDomain_initState_injective`: all 27 `Blake2bDomain` variants
     produce pairwise-distinct `Digest64` initial chaining states (kernel-checked
     with pure `decide`, zero `native_decide`).
   * `blake2bDomain_personalBytes_injective`: all 27 `personal` byte strings
     are pairwise distinct.
   * `v7_absorb_squeeze_domains_disjoint` and `whir_domains_disjoint`: absorb
     domains are disjoint from squeeze, Merkle, and verifying-key domains; `v7`
     domains are disjoint from `v7-zk` domains; single-proof domains are disjoint
     from batch domains; all 10 `ix/whir/*` domains are exact 16-byte tags and
     pairwise disjoint from all `plain`/`v7`/`v7-zk` domains.
2. **Fixed-width little-endian serialization injectivity:**
   * `pushU64LE_size`, `pushU64LE_injective_both`, `pushU64LE_injective`.
   * `pushDigest64_size`, `pushDigest64_injective_both`, `pushDigest64_injective`.
3. **`GoldilocksExt5` canonical 40-byte serialization:**
   * `goldilocksExt5_pushBytes_size`: `(GoldilocksExt5.pushBytes bs a).size = bs.size + 40`.
   * `goldilocksExt5_pushBytes_injective_both`, `goldilocksExt5_pushBytes_injective`.
   * `goldilocksExt5_ofBytesAt_pushBytes_append`, `goldilocksExt5_ofBytesAt_pushBytes`:
     exact canonical round-trip deserialization.
4. **`V7Challenger` chained-absorb and counter-mode-squeeze message injectivity:**
   * `v7_absorbMsg_injective`: distinct `(round, state, pending)` triples hash
     distinct byte arrays in `V7Challenger.flushIfPending` (and `V7Challenger.init`).
   * `v7_squeezeMsg_injective`: distinct `(round, state, ctr)` triples hash
     distinct 80-byte messages in `V7Challenger.squeezeBlock`, with exact length
     `80 ≤ 128` (single `BLAKE2b-512` compression call: `v7_squeeze_single_compress`).
-/

namespace Cryptix.CertiFRI.P3.V7

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b

/-! ## Section 1: RFC 7693 `BLAKE2b-512` domain-separation injectivity -/

/-- Every `Blake2bDomain.personalBytes` tag is at most 16 bytes long, so RFC 7693
§2.5 parameter-block personalization never truncates any tag byte. -/
theorem blake2bDomain_personalBytes_size_le_16 (d : Blake2bDomain) :
    d.personalBytes.size ≤ 16 := by
  cases d <;> decide

/-- Enumeration of all 27 `Blake2bDomain` variants for fast `List.Nodup` checking. -/
def allBlake2bDomains : List Blake2bDomain :=
  [.plain,
   .v7MerkleLeaf, .v7MerkleCompress,
   .v7TranscriptAbsorbSingle, .v7TranscriptSqueezeSingle,
   .v7TranscriptAbsorbBatch, .v7TranscriptSqueezeBatch,
   .v7VerifyingKey, .v7VkAuth, .v7Claim,
   .v7ZkMerkleLeaf, .v7ZkMerkleCompress,
   .v7ZkTranscriptAbsorbSingle, .v7ZkTranscriptSqueezeSingle,
   .v7ZkTranscriptAbsorbBatch, .v7ZkTranscriptSqueezeBatch,
   .v7ZkVerifyingKey,
   .whirTranscriptInit, .whirAbsorb, .whirSqueeze,
   .whirLeaf, .whirZkLeaf, .whirNode,
   .whirPow, .whirOod, .whirSumcheck, .whirShift]

private theorem mem_allBlake2bDomains (d : Blake2bDomain) : d ∈ allBlake2bDomains := by
  cases d <;> decide

private theorem allBlake2bDomains_initState_nodup :
    (allBlake2bDomains.map Blake2bDomain.initState).Nodup := by
  decide

private theorem inj_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | x :: xs, hnd, a, b, ha, hb, heq => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b, hb', heq.symm⟩) hnd.1
    · exact absurd (List.mem_map.mpr ⟨a, ha', heq⟩) hnd.1
    · exact inj_of_nodup_map hnd.2 ha' hb' heq

/-- All 27 `Blake2bDomain` variants produce pairwise-distinct RFC 7693
`BLAKE2b-512` initial chaining states (`Digest64`). -/
theorem blake2bDomain_initState_injective :
    Function.Injective Blake2bDomain.initState := by
  intro d1 d2 h
  exact inj_of_nodup_map allBlake2bDomains_initState_nodup
    (mem_allBlake2bDomains d1) (mem_allBlake2bDomains d2) h

/-- All 27 `Blake2bDomain` variants have pairwise-distinct `personalBytes`. -/
theorem blake2bDomain_personalBytes_injective :
    Function.Injective Blake2bDomain.personalBytes := by
  intro d1 d2 h
  apply blake2bDomain_initState_injective
  simp only [Blake2bDomain.initState, h]

/-- Predicate for unified WHIR / WHIR-ZK `ix/whir/*` domains. -/
def Blake2bDomain.isWhir : Blake2bDomain → Bool
  | .whirTranscriptInit
  | .whirAbsorb
  | .whirSqueeze
  | .whirLeaf
  | .whirZkLeaf
  | .whirNode
  | .whirPow
  | .whirOod
  | .whirSumcheck
  | .whirShift => true
  | _ => false

/-- Every `ix/whir/*` domain tag is exactly 16 ASCII bytes (fills the RFC 7693
§2.5 `personal` field completely with no padding or truncation). -/
theorem whir_personalBytes_size_eq_16 (d : Blake2bDomain) (h : d.isWhir = true) :
    d.personalBytes.size = 16 := by
  cases d <;> simp [Blake2bDomain.isWhir] at h <;> decide

/-- Every `ix/whir/*` domain has a distinct `BLAKE2b-512` initial chaining state
from every non-WHIR domain (`plain`, `v7`, `v7-zk`). -/
theorem whir_domains_disjoint (d1 d2 : Blake2bDomain)
    (h1 : d1.isWhir = true) (h2 : d2.isWhir = false) :
    d1.initState ≠ d2.initState := by
  intro heq
  have hd : d1 = d2 := blake2bDomain_initState_injective heq
  subst hd
  simp [h2] at h1

/-! ### Domain role predicates and disjointness -/

/-- Predicate for transcript-absorb domains (both `v7` and `v7-zk`, single and batch). -/
def Blake2bDomain.isAbsorb : Blake2bDomain → Bool
  | .v7TranscriptAbsorbSingle
  | .v7TranscriptAbsorbBatch
  | .v7ZkTranscriptAbsorbSingle
  | .v7ZkTranscriptAbsorbBatch => true
  | _ => false

/-- Predicate for transcript-squeeze domains (both `v7` and `v7-zk`, single and batch). -/
def Blake2bDomain.isSqueeze : Blake2bDomain → Bool
  | .v7TranscriptSqueezeSingle
  | .v7TranscriptSqueezeBatch
  | .v7ZkTranscriptSqueezeSingle
  | .v7ZkTranscriptSqueezeBatch => true
  | _ => false

/-- Predicate for Merkle leaf and internal-node domains (`v7` and `v7-zk`). -/
def Blake2bDomain.isMerkle : Blake2bDomain → Bool
  | .v7MerkleLeaf
  | .v7MerkleCompress
  | .v7ZkMerkleLeaf
  | .v7ZkMerkleCompress => true
  | _ => false

/-- Predicate for verifying-key digest domains (`v7`, `v7VkAuth`, and `v7-zk`). -/
def Blake2bDomain.isVerifyingKey : Blake2bDomain → Bool
  | .v7VerifyingKey
  | .v7VkAuth
  | .v7ZkVerifyingKey => true
  | _ => false

/-- Predicate for non-ZK Protocol `v7` domains. -/
def Blake2bDomain.isV7 : Blake2bDomain → Bool
  | .v7MerkleLeaf
  | .v7MerkleCompress
  | .v7TranscriptAbsorbSingle
  | .v7TranscriptSqueezeSingle
  | .v7TranscriptAbsorbBatch
  | .v7TranscriptSqueezeBatch
  | .v7VerifyingKey
  | .v7VkAuth
  | .v7Claim => true
  | _ => false

/-- Predicate for ZK Protocol `v7-zk` domains. -/
def Blake2bDomain.isV7Zk : Blake2bDomain → Bool
  | .v7ZkMerkleLeaf
  | .v7ZkMerkleCompress
  | .v7ZkTranscriptAbsorbSingle
  | .v7ZkTranscriptSqueezeSingle
  | .v7ZkTranscriptAbsorbBatch
  | .v7ZkTranscriptSqueezeBatch
  | .v7ZkVerifyingKey => true
  | _ => false

/-- Predicate for single-proof transcript domains (`v7` and `v7-zk`). -/
def Blake2bDomain.isSingle : Blake2bDomain → Bool
  | .v7TranscriptAbsorbSingle
  | .v7TranscriptSqueezeSingle
  | .v7ZkTranscriptAbsorbSingle
  | .v7ZkTranscriptSqueezeSingle => true
  | _ => false

/-- Predicate for batch-proof transcript domains (`v7` and `v7-zk`). -/
def Blake2bDomain.isBatch : Blake2bDomain → Bool
  | .v7TranscriptAbsorbBatch
  | .v7TranscriptSqueezeBatch
  | .v7ZkTranscriptAbsorbBatch
  | .v7ZkTranscriptSqueezeBatch => true
  | _ => false

/-- Every transcript-absorb domain has a distinct `BLAKE2b-512` initial state
from every squeeze, Merkle, and verifying-key domain; every `v7` domain is
disjoint from every `v7-zk` domain; and every single-proof transcript domain is
disjoint from every batch transcript domain. -/
theorem v7_absorb_squeeze_domains_disjoint :
    (∀ d1 d2 : Blake2bDomain, d1.isAbsorb = true →
      (d2.isSqueeze = true ∨ d2.isMerkle = true ∨ d2.isVerifyingKey = true) →
      d1.initState ≠ d2.initState) ∧
    (∀ d1 d2 : Blake2bDomain, d1.isV7 = true → d2.isV7Zk = true →
      d1.initState ≠ d2.initState) ∧
    (∀ d1 d2 : Blake2bDomain, d1.isSingle = true → d2.isBatch = true →
      d1.initState ≠ d2.initState) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d1 d2 h1 h2 heq
    have hd : d1 = d2 := blake2bDomain_initState_injective heq
    subst hd
    cases d1 <;> simp [Blake2bDomain.isAbsorb, Blake2bDomain.isSqueeze,
      Blake2bDomain.isMerkle, Blake2bDomain.isVerifyingKey] at h1 h2
  · intro d1 d2 h1 h2 heq
    have hd : d1 = d2 := blake2bDomain_initState_injective heq
    subst hd
    cases d1 <;> simp [Blake2bDomain.isV7, Blake2bDomain.isV7Zk] at h1 h2
  · intro d1 d2 h1 h2 heq
    have hd : d1 = d2 := blake2bDomain_initState_injective heq
    subst hd
    cases d1 <;> simp [Blake2bDomain.isSingle, Blake2bDomain.isBatch] at h1 h2

/-! ## Section 2: Fixed-width little-endian `UInt64` and `Digest64` serialization -/

private theorem bytes_eq_of_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) :
    a = b :=
  ByteArray.ext (Array.toList_inj.mp h)

private theorem uint64_and_ff_toUInt8 (x : UInt64) : (x &&& 0xFF).toUInt8 = x.toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, UInt64.toNat_and]
  have h255 : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := rfl
  rw [h255, Nat.and_two_pow_sub_one_eq_mod]
  simp

/-- Byte `t` of a 64-bit word, least significant first. -/
def byteAt64 (w : UInt64) (t : Nat) : UInt8 :=
  (w >>> (8 * t).toUInt64).toUInt8

private theorem byteAt64_toNat (w : UInt64) (t : Nat) (ht : t < 8) :
    (byteAt64 w t).toNat = w.toNat / 2 ^ (8 * t) % 2 ^ 8 := by
  unfold byteAt64
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have : (8 * t).toUInt64.toNat % 64 = 8 * t := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    omega
  rw [this]

private theorem testBit_byteAt64 (w : UInt64) (t i : Nat) (ht : t < 8) :
    (byteAt64 w t).toNat.testBit i = (decide (i < 8) && w.toNat.testBit (8 * t + i)) := by
  rw [byteAt64_toNat w t ht, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

/-- Eight consecutive little-endian bytes of a `UInt64` reconstruct the word
exactly. -/
theorem word64_of_bytes64 (w : UInt64) :
    (byteAt64 w 0).toUInt64 ||| ((byteAt64 w 1).toUInt64 <<< 8) |||
      ((byteAt64 w 2).toUInt64 <<< 16) ||| ((byteAt64 w 3).toUInt64 <<< 24) |||
      ((byteAt64 w 4).toUInt64 <<< 32) ||| ((byteAt64 w 5).toUInt64 <<< 40) |||
      ((byteAt64 w 6).toUInt64 <<< 48) ||| ((byteAt64 w 7).toUInt64 <<< 56) = w := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.testBit_or,
    Nat.shiftLeft_eq, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow,
    UInt64.reduceToNat, Nat.reduceMod,
    testBit_byteAt64 w 0 _ (by decide), testBit_byteAt64 w 1 _ (by decide),
    testBit_byteAt64 w 2 _ (by decide), testBit_byteAt64 w 3 _ (by decide),
    testBit_byteAt64 w 4 _ (by decide), testBit_byteAt64 w 5 _ (by decide),
    testBit_byteAt64 w 6 _ (by decide), testBit_byteAt64 w 7 _ (by decide)]
  have hw := w.toNat_lt
  rcases Nat.lt_or_ge i 8 with h0 | h0
  · simp [h0, show i < 64 by omega, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega,
      show ¬ 24 ≤ i by omega, show ¬ 32 ≤ i by omega, show ¬ 40 ≤ i by omega,
      show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
  rcases Nat.lt_or_ge i 16 with h1 | h1
  · simp [h0, show i < 64 by omega, show ¬ i < 8 by omega, show i - 8 < 8 by omega,
      show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega, show ¬ 32 ≤ i by omega,
      show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega,
      show 8 * 1 + (i - 8) = i by omega]
  rcases Nat.lt_or_ge i 24 with h2 | h2
  · simp [h0, h1, show i < 64 by omega, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega,
      show i - 16 < 8 by omega, show ¬ 24 ≤ i by omega, show ¬ 32 ≤ i by omega,
      show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega,
      show 8 * 2 + (i - 16) = i by omega]
  rcases Nat.lt_or_ge i 32 with h3 | h3
  · simp [h0, h1, h2, show i < 64 by omega, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega,
      show ¬ i - 16 < 8 by omega, show i - 24 < 8 by omega, show ¬ 32 ≤ i by omega,
      show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega,
      show 8 * 3 + (i - 24) = i by omega]
  rcases Nat.lt_or_ge i 40 with h4 | h4
  · simp [h0, h1, h2, h3, show i < 64 by omega, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega,
      show ¬ i - 16 < 8 by omega, show ¬ i - 24 < 8 by omega, show i - 32 < 8 by omega,
      show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega,
      show 8 * 4 + (i - 32) = i by omega]
  rcases Nat.lt_or_ge i 48 with h5 | h5
  · simp [h0, h1, h2, h3, h4, show i < 64 by omega, show ¬ i < 8 by omega,
      show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega, show ¬ i - 24 < 8 by omega,
      show ¬ i - 32 < 8 by omega, show i - 40 < 8 by omega, show ¬ 48 ≤ i by omega,
      show ¬ 56 ≤ i by omega, show 8 * 5 + (i - 40) = i by omega]
  rcases Nat.lt_or_ge i 56 with h6 | h6
  · simp [h0, h1, h2, h3, h4, h5, show i < 64 by omega, show ¬ i < 8 by omega,
      show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega, show ¬ i - 24 < 8 by omega,
      show ¬ i - 32 < 8 by omega, show ¬ i - 40 < 8 by omega, show i - 48 < 8 by omega,
      show ¬ 56 ≤ i by omega, show 8 * 6 + (i - 48) = i by omega]
  rcases Nat.lt_or_ge i 64 with h7 | h7
  · simp [h0, h1, h2, h3, h4, h5, h6, h7, show ¬ i < 8 by omega,
      show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega, show ¬ i - 24 < 8 by omega,
      show ¬ i - 32 < 8 by omega, show ¬ i - 40 < 8 by omega, show ¬ i - 48 < 8 by omega,
      show i - 56 < 8 by omega, show 8 * 7 + (i - 56) = i by omega]
  · have : w.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) h7))
    simp [show ¬ i < 64 by omega, show ¬ i < 8 by omega, this]

/-- The eight little-endian bytes of a `UInt64`. -/
def u64LEBytes (v : UInt64) : List UInt8 :=
  [byteAt64 v 0, byteAt64 v 1, byteAt64 v 2, byteAt64 v 3,
    byteAt64 v 4, byteAt64 v 5, byteAt64 v 6, byteAt64 v 7]

theorem u64LEBytes_length (v : UInt64) : (u64LEBytes v).length = 8 := rfl

theorem u64LEBytes_injective : Function.Injective u64LEBytes := by
  intro v1 v2 h
  simp only [u64LEBytes, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [← word64_of_bytes64 v1, ← word64_of_bytes64 v2, h0, h1, h2, h3, h4, h5, h6, h7]

theorem pushU64LE_toList (bs : ByteArray) (v : UInt64) :
    (pushU64LE bs v).data.toList = bs.data.toList ++ u64LEBytes v := by
  simp only [pushU64LE, uint64_and_ff_toUInt8]
  simp [u64LEBytes, byteAt64, ByteArray.push, List.append_assoc]

theorem pushU64LE_size (bs : ByteArray) (v : UInt64) :
    (pushU64LE bs v).size = bs.size + 8 := by
  rw [ByteArray.size, ByteArray.size, ← Array.length_toList, ← Array.length_toList,
    pushU64LE_toList, List.length_append, u64LEBytes_length]

/-- `pushU64LE` is jointly injective in both the prefix buffer and the `UInt64` word. -/
theorem pushU64LE_injective_both {bs1 bs2 : ByteArray} {v1 v2 : UInt64}
    (h : pushU64LE bs1 v1 = pushU64LE bs2 v2) : bs1 = bs2 ∧ v1 = v2 := by
  have hl := congrArg (fun x : ByteArray => x.data.toList) h
  rw [pushU64LE_toList, pushU64LE_toList] at hl
  have hlen : bs1.data.toList.length = bs2.data.toList.length := by
    have := congrArg List.length hl
    simp only [List.length_append, u64LEBytes_length] at this
    omega
  obtain ⟨hbs, hv⟩ := List.append_inj hl hlen
  exact ⟨bytes_eq_of_toList hbs, u64LEBytes_injective hv⟩

/-- Appending a little-endian `UInt64` to a fixed prefix buffer is injective. -/
theorem pushU64LE_injective (bs : ByteArray) : Function.Injective (pushU64LE bs) := by
  intro v1 v2 h
  exact (pushU64LE_injective_both h).2

theorem pushDigest64_size (bs : ByteArray) (d : Digest64) :
    (pushDigest64 bs d).size = bs.size + 64 := by
  simp only [pushDigest64, pushU64LE_size, Nat.add_assoc]

/-- `pushDigest64` is jointly injective in both the prefix buffer and the `Digest64`. -/
theorem pushDigest64_injective_both {bs1 bs2 : ByteArray} {d1 d2 : Digest64}
    (h : pushDigest64 bs1 d1 = pushDigest64 bs2 d2) : bs1 = bs2 ∧ d1 = d2 := by
  unfold pushDigest64 at h
  obtain ⟨h, hw7⟩ := pushU64LE_injective_both h
  obtain ⟨h, hw6⟩ := pushU64LE_injective_both h
  obtain ⟨h, hw5⟩ := pushU64LE_injective_both h
  obtain ⟨h, hw4⟩ := pushU64LE_injective_both h
  obtain ⟨h, hw3⟩ := pushU64LE_injective_both h
  obtain ⟨h, hw2⟩ := pushU64LE_injective_both h
  obtain ⟨h, hw1⟩ := pushU64LE_injective_both h
  obtain ⟨hbs, hw0⟩ := pushU64LE_injective_both h
  cases d1; cases d2
  simp only at hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
  subst hbs hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
  exact ⟨rfl, rfl⟩

/-- Appending a 64-byte `Digest64` to a fixed prefix buffer is injective. -/
theorem pushDigest64_injective (bs : ByteArray) : Function.Injective (pushDigest64 bs) := by
  intro d1 d2 h
  exact (pushDigest64_injective_both h).2

/-! ## Section 3: `GoldilocksExt5` canonical 40-byte serialization and round-trip -/

private theorem goldilocks_ofCanonical?_val (a : Goldilocks) :
    Goldilocks.ofCanonical? a.val = some a := by
  simp only [Goldilocks.ofCanonical?, a.canonical, ↓reduceDIte]

private theorem goldilocks_pushBytes_eq_pushU64LE (bs : ByteArray) (a : Goldilocks) :
    a.pushBytes bs = pushU64LE bs a.val := by
  apply bytes_eq_of_toList
  rw [pushU64LE_toList]
  simp [Goldilocks.pushBytes, u64LEBytes, byteAt64, ByteArray.push, List.append_assoc]

private theorem goldilocks_pushBytes_injective_both {bs1 bs2 : ByteArray} {a1 a2 : Goldilocks}
    (h : a1.pushBytes bs1 = a2.pushBytes bs2) : bs1 = bs2 ∧ a1 = a2 := by
  rw [goldilocks_pushBytes_eq_pushU64LE, goldilocks_pushBytes_eq_pushU64LE] at h
  obtain ⟨hbs, hval⟩ := pushU64LE_injective_both h
  exact ⟨hbs, Goldilocks.ext hval⟩

/-- `GoldilocksExt5.pushBytes` appends exactly 40 canonical little-endian bytes. -/
theorem goldilocksExt5_pushBytes_size (bs : ByteArray) (a : GoldilocksExt5) :
    (GoldilocksExt5.pushBytes bs a).size = bs.size + 40 := by
  simp only [GoldilocksExt5.pushBytes, goldilocks_pushBytes_eq_pushU64LE, pushU64LE_size,
    Nat.add_assoc]

/-- `GoldilocksExt5.pushBytes` is jointly injective in both the prefix buffer
and the `GoldilocksExt5` element. -/
theorem goldilocksExt5_pushBytes_injective_both {bs1 bs2 : ByteArray} {a1 a2 : GoldilocksExt5}
    (h : GoldilocksExt5.pushBytes bs1 a1 = GoldilocksExt5.pushBytes bs2 a2) :
    bs1 = bs2 ∧ a1 = a2 := by
  unfold GoldilocksExt5.pushBytes at h
  obtain ⟨h, hc4⟩ := goldilocks_pushBytes_injective_both h
  obtain ⟨h, hc3⟩ := goldilocks_pushBytes_injective_both h
  obtain ⟨h, hc2⟩ := goldilocks_pushBytes_injective_both h
  obtain ⟨h, hc1⟩ := goldilocks_pushBytes_injective_both h
  obtain ⟨hbs, hc0⟩ := goldilocks_pushBytes_injective_both h
  cases a1; cases a2
  simp only at hc0 hc1 hc2 hc3 hc4
  subst hbs hc0 hc1 hc2 hc3 hc4
  exact ⟨rfl, rfl⟩

/-- Appending a `GoldilocksExt5` element to a fixed prefix buffer is injective. -/
theorem goldilocksExt5_pushBytes_injective (bs : ByteArray) :
    Function.Injective (GoldilocksExt5.pushBytes bs) := by
  intro a1 a2 h
  exact (goldilocksExt5_pushBytes_injective_both h).2

private theorem byteArray_size_append (a b : ByteArray) :
    (a ++ b).size = a.size + b.size := by
  rw [ByteArray.size, ByteArray.size, ByteArray.size, ByteArray.data_append, Array.size_append]

private theorem byteArray_get!_eq_list_getElem? (bs : ByteArray) (i : Nat) :
    bs.get! i = (bs.data.toList[i]?).getD 0 := by
  change bs.data[i]! = (bs.data.toList[i]?).getD 0
  by_cases hi : i < bs.data.size
  · have h1 : bs.data[i]! = bs.data[i] := getElem!_pos bs.data i hi
    have h2 : bs.data.toList[i]? = some bs.data[i] := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hi]
    rw [h1, h2]
    rfl
  · have hle : bs.data.size ≤ i := Nat.le_of_not_lt hi
    have h1 : bs.data[i]! = (0 : UInt8) := getElem!_neg bs.data i hi
    have h2 : bs.data.toList[i]? = none := by
      rw [Array.getElem?_toList, Array.getElem?_eq_none hle]
    rw [h1, h2]
    rfl

private theorem list_getElem?_u64LEBytes_at (pre suf : List UInt8) (w : UInt64) (k : Nat)
    (hk : k < 8) :
    (pre ++ u64LEBytes w ++ suf)[pre.length + k]? = some (byteAt64 w k) := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right pre.length k)]
  rw [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by rw [u64LEBytes_length]; exact hk)]
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | _ + 8, hk => exact absurd hk (by omega)

private theorem byteArray_word64_at (bytes : ByteArray) (pre suf : List UInt8) (w : UInt64)
    (hlist : bytes.data.toList = pre ++ u64LEBytes w ++ suf) :
    let b (k : Nat) : UInt64 := (bytes.get! (pre.length + k)).toUInt64
    b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
      (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56) = w := by
  have hb : ∀ k : Nat, k < 8 → bytes.get! (pre.length + k) = byteAt64 w k := by
    intro k hk
    rw [byteArray_get!_eq_list_getElem?, hlist, list_getElem?_u64LEBytes_at pre suf w k hk]
    rfl
  dsimp only
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
    hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  exact word64_of_bytes64 w

/-- Round-trip canonical deserialization for `GoldilocksExt5` with arbitrary
prefix `bs` and suffix `rest`. -/
theorem goldilocksExt5_ofBytesAt_pushBytes_append (bs rest : ByteArray) (a : GoldilocksExt5) :
    GoldilocksExt5.ofBytesAt? (GoldilocksExt5.pushBytes bs a ++ rest) bs.size = some a := by
  let bytes := GoldilocksExt5.pushBytes bs a ++ rest
  have hsz : bs.size + 40 ≤ bytes.size := by
    change bs.size + 40 ≤ (GoldilocksExt5.pushBytes bs a ++ rest).size
    rw [byteArray_size_append, goldilocksExt5_pushBytes_size]
    omega
  have hlist : bytes.data.toList =
      bs.data.toList ++ u64LEBytes a.c0.val ++ u64LEBytes a.c1.val ++
        u64LEBytes a.c2.val ++ u64LEBytes a.c3.val ++ u64LEBytes a.c4.val ++ rest.data.toList := by
    simp only [bytes, ByteArray.data_append, Array.toList_append, GoldilocksExt5.pushBytes,
      goldilocks_pushBytes_eq_pushU64LE, pushU64LE_toList, List.append_assoc]
  have hw0 := byteArray_word64_at bytes bs.data.toList
    (u64LEBytes a.c1.val ++ u64LEBytes a.c2.val ++ u64LEBytes a.c3.val ++
      u64LEBytes a.c4.val ++ rest.data.toList) a.c0.val (by simpa [List.append_assoc] using hlist)
  have hw1 := byteArray_word64_at bytes (bs.data.toList ++ u64LEBytes a.c0.val)
    (u64LEBytes a.c2.val ++ u64LEBytes a.c3.val ++
      u64LEBytes a.c4.val ++ rest.data.toList) a.c1.val (by simpa [List.append_assoc] using hlist)
  have hw2 := byteArray_word64_at bytes
    (bs.data.toList ++ u64LEBytes a.c0.val ++ u64LEBytes a.c1.val)
    (u64LEBytes a.c3.val ++ u64LEBytes a.c4.val ++ rest.data.toList) a.c2.val
    (by simpa [List.append_assoc] using hlist)
  have hw3 := byteArray_word64_at bytes
    (bs.data.toList ++ u64LEBytes a.c0.val ++ u64LEBytes a.c1.val ++ u64LEBytes a.c2.val)
    (u64LEBytes a.c4.val ++ rest.data.toList) a.c3.val (by simpa [List.append_assoc] using hlist)
  have hw4 := byteArray_word64_at bytes
    (bs.data.toList ++ u64LEBytes a.c0.val ++ u64LEBytes a.c1.val ++
      u64LEBytes a.c2.val ++ u64LEBytes a.c3.val)
    rest.data.toList a.c4.val (by simpa [List.append_assoc] using hlist)
  have hl0 : bs.data.toList.length = bs.size := by
    rw [Array.length_toList, ByteArray.size]
  have hl1 : (bs.data.toList ++ u64LEBytes a.c0.val).length = bs.size + 8 := by
    rw [List.length_append, hl0, u64LEBytes_length]
  have hl2 : (bs.data.toList ++ u64LEBytes a.c0.val ++ u64LEBytes a.c1.val).length =
      bs.size + 16 := by
    rw [List.length_append, hl1, u64LEBytes_length]
  have hl3 : (bs.data.toList ++ u64LEBytes a.c0.val ++ u64LEBytes a.c1.val ++
      u64LEBytes a.c2.val).length = bs.size + 24 := by
    rw [List.length_append, hl2, u64LEBytes_length]
  have hl4 : (bs.data.toList ++ u64LEBytes a.c0.val ++ u64LEBytes a.c1.val ++
      u64LEBytes a.c2.val ++ u64LEBytes a.c3.val).length = bs.size + 32 := by
    rw [List.length_append, hl3, u64LEBytes_length]
  rw [hl0] at hw0
  rw [hl1] at hw1
  rw [hl2] at hw2
  rw [hl3] at hw3
  rw [hl4] at hw4
  show GoldilocksExt5.ofBytesAt? bytes bs.size = some a
  unfold GoldilocksExt5.ofBytesAt?
  simp only [hsz, ↓reduceIte]
  rw [hw0, hw1, hw2, hw3, hw4]
  unfold GoldilocksExt5.ofCanonical?
  rw [goldilocks_ofCanonical?_val, goldilocks_ofCanonical?_val, goldilocks_ofCanonical?_val,
    goldilocks_ofCanonical?_val, goldilocks_ofCanonical?_val]

/-- Canonical round-trip deserialization: reading 40 bytes at `bs.size` from
`GoldilocksExt5.pushBytes bs a` recovers `some a`. -/
theorem goldilocksExt5_ofBytesAt_pushBytes (bs : ByteArray) (a : GoldilocksExt5) :
    GoldilocksExt5.ofBytesAt? (GoldilocksExt5.pushBytes bs a) bs.size = some a := by
  simpa using goldilocksExt5_ofBytesAt_pushBytes_append bs ByteArray.empty a

/-! ## Section 4: `V7Challenger` chained-absorb and counter-mode-squeeze injectivity -/

/-- Exact byte message hashed by `V7Challenger.flushIfPending` (and `V7Challenger.init`
with `round = 0, state = zeroDigest, msg = seed`). -/
def absorbMsg (r : UInt64) (st : Digest64) (msg : ByteArray) : ByteArray :=
  pushDigest64 (pushU64LE ByteArray.empty r) st ++ msg

/-- Exact 80-byte message hashed by `V7Challenger.squeezeBlock`. -/
def squeezeMsg (r : UInt64) (st : Digest64) (ctr : UInt64) : ByteArray :=
  pushU64LE (pushDigest64 (pushU64LE ByteArray.empty r) st) ctr

theorem absorbMsg_size (r : UInt64) (st : Digest64) (msg : ByteArray) :
    (absorbMsg r st msg).size = 72 + msg.size := by
  unfold absorbMsg
  rw [byteArray_size_append, pushDigest64_size, pushU64LE_size]
  rfl

/-- Distinct `(round, state, pending)` triples produce distinct byte strings
hashed by `V7Challenger.flushIfPending`. -/
theorem v7_absorbMsg_injective {r1 r2 : UInt64} {st1 st2 : Digest64} {msg1 msg2 : ByteArray}
    (hne : (r1, st1, msg1) ≠ (r2, st2, msg2)) :
    pushDigest64 (pushU64LE ByteArray.empty r1) st1 ++ msg1 ≠
      pushDigest64 (pushU64LE ByteArray.empty r2) st2 ++ msg2 := by
  intro heq
  apply hne
  have hl := congrArg (fun x : ByteArray => x.data.toList) heq
  simp only [ByteArray.data_append, Array.toList_append] at hl
  have hlen : (pushDigest64 (pushU64LE ByteArray.empty r1) st1).data.toList.length =
      (pushDigest64 (pushU64LE ByteArray.empty r2) st2).data.toList.length := by
    rw [Array.length_toList, Array.length_toList]
    change (pushDigest64 (pushU64LE ByteArray.empty r1) st1).size =
      (pushDigest64 (pushU64LE ByteArray.empty r2) st2).size
    simp only [pushDigest64_size, pushU64LE_size]
  obtain ⟨hp, hmsg⟩ := List.append_inj hl hlen
  have hp' := bytes_eq_of_toList hp
  have hmsg' := bytes_eq_of_toList hmsg
  obtain ⟨hr, hst⟩ := pushDigest64_injective_both hp'
  have hr' := pushU64LE_injective ByteArray.empty hr
  subst hr' hst hmsg'
  rfl

/-- Functional injectivity form of `v7_absorbMsg_injective`. -/
theorem absorbMsg_injective :
    Function.Injective (fun t : UInt64 × Digest64 × ByteArray => absorbMsg t.1 t.2.1 t.2.2) := by
  intro t1 t2 h
  cases t1 with
  | mk r1 rest1 =>
    cases rest1 with
    | mk st1 msg1 =>
      cases t2 with
      | mk r2 rest2 =>
        cases rest2 with
        | mk st2 msg2 =>
          exact Classical.byContradiction fun hne => v7_absorbMsg_injective hne h

theorem squeezeMsg_size (r : UInt64) (st : Digest64) (ctr : UInt64) :
    (squeezeMsg r st ctr).size = 80 := by
  simp only [squeezeMsg, pushU64LE_size, pushDigest64_size]
  rfl

theorem squeezeMsg_size_le_128 (r : UInt64) (st : Digest64) (ctr : UInt64) :
    (squeezeMsg r st ctr).size ≤ 128 := by
  rw [squeezeMsg_size]
  decide

/-- Distinct `(round, state, squeezeCtr)` triples produce distinct 80-byte
messages hashed by `V7Challenger.squeezeBlock`, each of exact length `80 ≤ 128`
(single `BLAKE2b-512` compression block). -/
theorem v7_squeezeMsg_injective {r1 r2 : UInt64} {st1 st2 : Digest64} {ctr1 ctr2 : UInt64}
    (hne : (r1, st1, ctr1) ≠ (r2, st2, ctr2)) :
    pushU64LE (pushDigest64 (pushU64LE ByteArray.empty r1) st1) ctr1 ≠
      pushU64LE (pushDigest64 (pushU64LE ByteArray.empty r2) st2) ctr2 ∧
    (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty r1) st1) ctr1).size = 80 ∧
    (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty r2) st2) ctr2).size = 80 ∧
    (pushU64LE (pushDigest64 (pushU64LE ByteArray.empty r1) st1) ctr1).size ≤ 128 := by
  refine ⟨?_, squeezeMsg_size r1 st1 ctr1, squeezeMsg_size r2 st2 ctr2,
    squeezeMsg_size_le_128 r1 st1 ctr1⟩
  intro heq
  apply hne
  obtain ⟨h, hctr⟩ := pushU64LE_injective_both heq
  obtain ⟨h, hst⟩ := pushDigest64_injective_both h
  have hr := pushU64LE_injective ByteArray.empty h
  subst hr hst hctr
  rfl

/-- Functional injectivity form of `v7_squeezeMsg_injective`. -/
theorem squeezeMsg_injective :
    Function.Injective (fun t : UInt64 × Digest64 × UInt64 => squeezeMsg t.1 t.2.1 t.2.2) := by
  intro t1 t2 h
  cases t1 with
  | mk r1 rest1 =>
    cases rest1 with
    | mk st1 ctr1 =>
      cases t2 with
      | mk r2 rest2 =>
        cases rest2 with
        | mk st2 ctr2 =>
          exact Classical.byContradiction fun hne => (v7_squeezeMsg_injective hne).1 h

/-- Every `V7Challenger.squeezeBlock` hash executes exactly one `BLAKE2b-512`
compression call (`tLo = 80, tHi = 0, isLast = true`). -/
theorem v7_squeeze_single_compress (d : Blake2bDomain) (r : UInt64) (st : Digest64) (ctr : UInt64) :
    d.hashBytes (squeezeMsg r st ctr) =
      Blake2b.compress d.initState (Blake2b.bytesBlock (squeezeMsg r st ctr) 0) 80 0 true := by
  unfold Blake2bDomain.hashBytes Blake2b.hashWithInit Blake2b.hashBlocksFrom
  rw [squeezeMsg_size]
  have h80ne : (80 : Nat) ≠ 0 := by decide
  have hfull : (80 - 1) / 128 = 0 := by decide
  have h0 : (0 : UInt64) + (80 : Nat).toUInt64 = 80 := by decide
  have hlt : ¬ ((80 : UInt64) < 0) := by decide
  simp only [h80ne, ↓reduceIte, hfull, Nat.mul_zero, Nat.sub_zero,
    Blake2b.chainBlocks, Blake2b.addCounter, h0, hlt]

/-- `V7Challenger.init` hashes `absorbMsg 0 V7Challenger.zeroDigest seed` under `absorbDomain`. -/
theorem v7_init_state_eq (seed : ByteArray) (absDom sqzDom : Blake2bDomain) :
    (V7Challenger.init seed absDom sqzDom).state =
      absDom.hashBytes (absorbMsg 0 V7Challenger.zeroDigest seed) := rfl

/-- When `c.pending` is nonempty, `V7Challenger.flushIfPending` hashes
`absorbMsg (c.round + 1) c.state c.pending` under `c.absorbDomain`. -/
theorem v7_flushIfPending_state_eq (c : V7Challenger) (hne : c.pending.size ≠ 0) :
    c.flushIfPending.state =
      c.absorbDomain.hashBytes (absorbMsg (c.round + 1) c.state c.pending) := by
  unfold V7Challenger.flushIfPending
  have hb : (c.pending.size == 0) = false := beq_false_of_ne hne
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- `V7Challenger.squeezeBlock` hashes `squeezeMsg` of the flushed state under
`squeezeDomain` in a single `BLAKE2b-512` compression call. -/
theorem v7_squeezeBlock_words_eq (c : V7Challenger) :
    c.squeezeBlock.2 =
      digest64Words (Blake2b.compress c.flushIfPending.squeezeDomain.initState
        (Blake2b.bytesBlock
          (squeezeMsg c.flushIfPending.round c.flushIfPending.state c.flushIfPending.squeezeCtr) 0)
        80 0 true) := by
  unfold V7Challenger.squeezeBlock
  dsimp only
  rw [← v7_squeeze_single_compress]
  rfl

end Cryptix.CertiFRI.P3.V7
