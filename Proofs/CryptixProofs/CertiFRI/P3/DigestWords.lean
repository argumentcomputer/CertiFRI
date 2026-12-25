import CryptixProofs.CertiFRI.P3.ByteQueries
import CryptixProofs.CertiFRI.P3.DigestCard

/-!
# The four words the byte challenger samples from a digest

When the byte challenger (`Cryptix/CertiFRI/P3/Challenger.lean`, Plonky3's
`HashChallenger` with `SerializingChallenger64`) samples a byte with an empty
output buffer, it hashes its input buffer and hands out the 32 bytes of the
digest `d` last byte first. A word is eight consecutive sampled bytes, the
first least significant. So the 32 bytes of one digest are exactly four words.

* `readWords d j`: word `j` of a fresh digest `d`, the bytes `8 * j` to
  `8 * j + 7` of `d.toBytes` reversed, packed least significant first.
* `wordsState d k`: the state after the hash with answer `d` and `k` of its
  words sampled. Its input buffer is `d.toBytes` and its output buffer the
  `32 - 8 * k` bytes still to be sampled.
* `sampleWord_of_hash`: from an empty output buffer and a hash with answer
  `d`, sampling a word gives `readWords d 0` and `wordsState d 1`.
* `sampleWord_wordsState`: from `wordsState d k`, `k < 4`, sampling a word
  gives `readWords d k` and `wordsState d (k + 1)`, without hashing.
* `digestWords`: the map `readWords` is a bijection `Digest ≃ (Fin 4 → UInt64)`.
  The bytes of the four words are the 32 bytes of the digest, so `readWords` is
  injective, and both sides have `2 ^ 256` elements.
-/

namespace Cryptix.CertiFRI.P3.DigestWords

open Encoding ByteQueries

/-! ## Packing bytes into a word -/

/-- `bytes` packed on top of `acc`, the first at bit `shift`, each next one
eight bits higher: the word `ChallengerState.sampleBytes` assembles from
bytes that are already in the output buffer. -/
def packBytes : UInt64 → UInt64 → List UInt8 → UInt64
  | _, acc, [] => acc
  | shift, acc, b :: l => packBytes (shift + 8) (acc ||| (b.toUInt64 <<< shift)) l

/-- The number with the bytes `l` as base-256 digits, least significant first. -/
def bytesNat : List UInt8 → ℕ
  | [] => 0
  | b :: l => b.toNat + 256 * bytesNat l

theorem packBytes_toNat :
    ∀ (l : List UInt8) (m : ℕ) (shift acc : UInt64), shift.toNat = 8 * m →
      8 * m + 8 * l.length ≤ 64 → acc.toNat < 2 ^ (8 * m) →
        (packBytes shift acc l).toNat = acc.toNat + 2 ^ (8 * m) * bytesNat l
  | [], _, _, _, _, _, _ => by simp [packBytes, bytesNat]
  | b :: l, m, shift, acc, hs, hlen, hacc => by
    simp only [List.length_cons] at hlen
    have hb : b.toNat < 256 := b.toNat_lt
    have hpow : 2 ^ (8 * (m + 1)) = 2 ^ (8 * m) * 256 := by
      rw [show 8 * (m + 1) = 8 * m + 8 by ring, pow_add]; norm_num
    have hle : 2 ^ (8 * (m + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hshift : b.toNat <<< (8 * m) < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]
      calc b.toNat * 2 ^ (8 * m) < 256 * 2 ^ (8 * m) :=
            Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
        _ = 2 ^ (8 * (m + 1)) := by rw [hpow, Nat.mul_comm]
        _ ≤ 2 ^ 64 := hle
    have hor : (acc ||| b.toUInt64 <<< shift).toNat = acc.toNat + 2 ^ (8 * m) * b.toNat := by
      rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, hs,
        Nat.mod_eq_of_lt (show 8 * m < 64 by omega), Nat.mod_eq_of_lt hshift, Nat.or_comm,
        ← Nat.shiftLeft_add_eq_or_of_lt hacc, Nat.shiftLeft_eq]
      ring
    have hs' : (shift + 8).toNat = 8 * (m + 1) := by
      rw [UInt64.toNat_add, hs]
      simp only [UInt64.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      ring
    have hacc' : (acc ||| b.toUInt64 <<< shift).toNat < 2 ^ (8 * (m + 1)) := by
      rw [hor, hpow]
      have : 2 ^ (8 * m) * b.toNat ≤ 2 ^ (8 * m) * 255 := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [packBytes, packBytes_toNat l (m + 1) _ _ hs' (by omega) hacc', hor, bytesNat, hpow]
    ring

theorem bytesNat_injective :
    ∀ (l₁ l₂ : List UInt8), l₁.length = l₂.length → bytesNat l₁ = bytesNat l₂ → l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l₁, b :: l₂, h, he => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [bytesNat] at he
    have ha : a.toNat < 256 := a.toNat_lt
    have hb : b.toNat < 256 := b.toNat_lt
    have hab : a.toNat = b.toNat := by omega
    have hl : bytesNat l₁ = bytesNat l₂ := by omega
    rw [UInt8.toNat_inj.mp hab, bytesNat_injective l₁ l₂ h hl]

/-! ## Sampling from the output buffer -/

/-- Sampling `n` bytes that are all in the output buffer packs the first `n`
of them and drops them from the buffer. -/
theorem sampleBytes_of_le_length (hash : ByteArray → ByteArray) :
    ∀ (n : ℕ) (shift acc : UInt64) (s : ChallengerState), n ≤ s.output.length →
      ChallengerState.sampleBytes hash n shift acc s =
        (packBytes shift acc (s.output.take n), { s with output := s.output.drop n })
  | 0, _, _, _, _ => rfl
  | n + 1, shift, acc, s, h => by
    rcases s with ⟨input, _ | ⟨b, rest⟩, ex⟩
    · simp at h
    · show ChallengerState.sampleBytes hash n (shift + 8) (acc ||| b.toUInt64 <<< shift)
          ⟨input, rest, ex⟩ = _
      rw [sampleBytes_of_le_length hash n _ _ _ (by simp at h ⊢; omega)]
      rfl

/-! ## The four words of a digest -/

/-- The bytes of `d` in the order the challenger samples them: last first. -/
def sampleOrder (d : Digest) : List UInt8 :=
  d.toBytes.toList.reverse

theorem sampleOrder_length (d : Digest) : (sampleOrder d).length = 32 := by
  rw [sampleOrder, List.length_reverse, byteArray_toList_length, digest_toBytes_size]

/-- The state after a hash with answer `d` and `k` of its four words sampled (`1 ≤ k ≤ 4`). -/
def wordsState (d : Digest) (k : ℕ) : ChallengerState :=
  { input := d.toBytes, output := (d.toBytes.toList.reverse).drop (8 * k), exhausted := false }

/-- Word `j` that the challenger samples from a fresh digest `d`: bytes `8 * j`
to `8 * j + 7` in sampling order, the first least significant. -/
def readWords (d : Digest) (j : Fin 4) : UInt64 :=
  packBytes 0 0 (((sampleOrder d).drop (8 * j.val)).take 8)

theorem wordsState_input (d : Digest) (k : ℕ) : (wordsState d k).input = d.toBytes :=
  rfl

theorem wordsState_four_output (d : Digest) : (wordsState d 4).output = [] :=
  List.drop_eq_nil_of_le (by rw [← sampleOrder, sampleOrder_length])

theorem sampleWord_of_hash (hash : ByteArray → ByteArray) (s : ChallengerState) (d : Digest)
    (hs : s.output = []) (hd : hash s.input = d.toBytes) :
    ChallengerState.sampleWord hash s = (readWords d 0, wordsState d 1) := by
  obtain ⟨b, rest, hL⟩ : ∃ b rest, d.toBytes.toList.reverse = b :: rest := by
    match h : d.toBytes.toList.reverse with
    | b :: rest => exact ⟨b, rest, rfl⟩
    | [] =>
      have := sampleOrder_length d
      rw [sampleOrder, h] at this
      simp at this
  have hrest : rest.length = 31 := by
    have := sampleOrder_length d
    rw [sampleOrder, hL, List.length_cons] at this
    omega
  have h1 : ChallengerState.sampleByte hash s = (b, { input := d.toBytes, output := rest }) := by
    unfold ChallengerState.sampleByte
    rw [hs]
    simp only [hd, hL]
  show ChallengerState.sampleBytes hash (7 + 1) 0 0 s = _
  rw [ChallengerState.sampleBytes]
  simp only [h1]
  rw [sampleBytes_of_le_length hash 7 _ _ _ (by simp only [hrest]; omega)]
  unfold readWords wordsState sampleOrder
  rw [hL]
  rfl

theorem sampleWord_wordsState (hash : ByteArray → ByteArray) (d : Digest) (k : Fin 4)
    (_hk : 1 ≤ k.val) :
    ChallengerState.sampleWord hash (wordsState d k.val) = (readWords d k, wordsState d (k.val + 1)) := by
  have hlen : 8 ≤ (wordsState d k.val).output.length := by
    have := sampleOrder_length d
    rw [sampleOrder] at this
    simp only [wordsState, List.length_drop, this]
    omega
  rw [ChallengerState.sampleWord, sampleBytes_of_le_length hash 8 0 0 _ hlen]
  simp only [wordsState, readWords, sampleOrder, List.drop_drop, Prod.mk.injEq, true_and]
  rw [Nat.mul_add, Nat.mul_one]

/-! ## A digest is a bijection onto its words -/

private theorem toList_loop (bs : ByteArray) :
    ∀ (k i : ℕ) (r : List UInt8), bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, h => by
    unfold ByteArray.toList.loop
    rw [ite_eq_right (show ¬ i < bs.size by omega), List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact
      (show bs.size ≤ i by omega)), List.append_nil]
  | k + 1, i, r, h => by
    have hi : i < bs.size := by omega
    unfold ByteArray.toList.loop
    rw [ite_eq_left hi, toList_loop bs k (i + 1) _ (by omega),
      List.drop_eq_getElem_cons (i := i) (by rw [Array.length_toList]; exact hi)]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    congr 2
    simp [ByteArray.get!, getElem!_pos bs.data i hi]

private theorem byteArray_toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [toList_loop bs _ 0 [] rfl]
  simp

theorem readWords_toNat (d : Digest) (j : Fin 4) :
    (readWords d j).toNat = bytesNat (((sampleOrder d).drop (8 * j.val)).take 8) := by
  rw [readWords, packBytes_toNat _ 0 0 0 rfl (by simp only [List.length_take]; omega) (by simp)]
  simp

private theorem split32 (L : List UInt8) (h : L.length = 32) :
    L = (L.drop 0).take 8 ++ ((L.drop 8).take 8 ++ ((L.drop 16).take 8 ++ (L.drop 24).take 8)) := by
  have h24 : (L.drop 24).take 8 = L.drop 24 :=
    List.take_of_length_le (by rw [List.length_drop]; omega)
  rw [h24, List.drop_zero]
  conv_lhs =>
    rw [← List.take_append_drop 8 L, ← List.take_append_drop 8 (L.drop 8), List.drop_drop,
      ← List.take_append_drop 8 (L.drop 16), List.drop_drop]

theorem readWords_injective : Function.Injective readWords := by
  intro d₁ d₂ h
  have hc : ∀ j : Fin 4, ((sampleOrder d₁).drop (8 * j.val)).take 8 =
      ((sampleOrder d₂).drop (8 * j.val)).take 8 := fun j => by
    apply bytesNat_injective
    · simp only [List.length_take, List.length_drop, sampleOrder_length]
    · rw [← readWords_toNat, ← readWords_toNat, h]
  have hL : sampleOrder d₁ = sampleOrder d₂ := by
    rw [split32 _ (sampleOrder_length d₁), split32 _ (sampleOrder_length d₂)]
    have h0 : ((sampleOrder d₁).drop 0).take 8 = ((sampleOrder d₂).drop 0).take 8 := hc 0
    have h1 : ((sampleOrder d₁).drop 8).take 8 = ((sampleOrder d₂).drop 8).take 8 := hc 1
    have h2 : ((sampleOrder d₁).drop 16).take 8 = ((sampleOrder d₂).drop 16).take 8 := hc 2
    have h3 : ((sampleOrder d₁).drop 24).take 8 = ((sampleOrder d₂).drop 24).take 8 := hc 3
    rw [h0, h1, h2, h3]
  have hb : d₁.toBytes.toList = d₂.toBytes.toList := List.reverse_inj.mp hL
  rw [byteArray_toList_eq, byteArray_toList_eq] at hb
  exact DomainSep.digest_toBytes_injective (bytes_eq_of_toList hb)

theorem card_words : Fintype.card (Fin 4 → UInt64) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Cryptix.CertiFRI.P3.card_uint64, ← pow_mul]

/-- **A digest is a bijection onto its four sampled words.** -/
noncomputable def digestWords : Digest ≃ (Fin 4 → UInt64) :=
  Equiv.ofBijective readWords
    ((Fintype.bijective_iff_injective_and_card readWords).mpr
      ⟨readWords_injective, by rw [card_digest, card_words]⟩)

theorem digestWords_apply (d : Digest) : digestWords d = readWords d :=
  rfl

end Cryptix.CertiFRI.P3.DigestWords
