import Cryptix.CertiAkita.Fp128

/-!
# Canonical fp128 scalar encoding

The reader consumes a 16-byte window at a supplied offset. It rejects a
short window and any value at least q. All results below concern the
actual loops used by the setup and commitment codec.
-/

namespace Cryptix.CertiAkita.Fp128

private def octet (x j : Nat) : UInt8 := (x >>> (8*j)).toUInt8

private theorem le_fold (n x : Nat) :
    le n x = (List.range n).foldl (fun bs j => bs.push (octet x j)) ByteArray.empty := by
  simp [le, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    List.range_eq_range', octet]

theorem le_size (n x : Nat) : (le n x).size = n := by
  induction n with
  | zero => simp [le_fold]
  | succ n ih =>
    rw [le_fold, List.range_succ, List.foldl_append]
    change ((_ : ByteArray).push _).size = _
    rw [ByteArray.size_push, ← le_fold, ih]

private theorem le_byte (n x i : Nat) (h : i < n) :
    (le n x)[i]'(by rw [le_size]; exact h) = octet x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have he : le (n+1) x = (le n x).push (octet x n) := by
      rw [le_fold, List.range_succ, List.foldl_append, le_fold]
      rfl
    simp only [he, ByteArray.getElem_eq_getElem_data, ByteArray.data_push]
    by_cases hi : i < n
    · rw [Array.getElem_push_lt (by simpa [le_size] using hi)]
      exact ih hi
    · simp [Array.getElem_push, le_size, show i = n by omega]

private def readLoop (bs : ByteArray) (start n : Nat) : Option Nat :=
  (List.range n).foldlM
    (fun v j => (fun b : UInt8 => v + (b.toNat <<< (8*j))) <$> bs[start+j]?) 0

private theorem read_eq (bs : ByteArray) (start : Nat) (h : start + 16 ≤ bs.size) :
    readScalar? bs start = (do
      let v ← readLoop bs start 16
      if hv : v < q then return ⟨v,hv⟩ else none) := by
  simp only [readScalar?, show ¬ start + 16 > bs.size by omega, ↓reduceIte,
    Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp]
  rw [List.forIn_yield_eq_foldlM
    (fun j (_ : Nat) => bs[start+j]?)
    (fun j v b => v + (b.toNat <<< (8*j))) 0]
  rfl

private theorem readLoop_step (bs : ByteArray) (start n : Nat) (v : Nat) (b : UInt8)
    (hv : readLoop bs start n = some v) (hb : bs[start+n]? = some b) :
    readLoop bs start (n+1) = some (v + (b.toNat <<< (8*n))) := by
  unfold readLoop at *
  rw [List.range_succ, List.foldlM_append, hv]
  simp [hb]

private theorem readLoop_octets (bs : ByteArray) (start n x : Nat)
    (h : ∀ i, i < n → bs[start+i]? = some (octet x i)) :
    readLoop bs start n = some (x % 2^(8*n)) := by
  induction n with
  | zero => simp [readLoop, Nat.mod_one]
  | succ n ih =>
    rw [readLoop_step _ _ _ _ _ (ih (fun i hi => h i (by omega))) (h n (by omega))]
    rw [Nat.shiftLeft_eq, Nat.mul_succ, Nat.pow_add, Nat.mod_mul (a := 2^(8*n))]
    simp [octet, Nat.shiftRight_eq_div_pow, Nat.mul_comm]

theorem readScalar?_short (bs : ByteArray) (start : Nat) (h : bs.size < start + 16) :
    readScalar? bs start = none := by rw [readScalar?, ite_eq_left h]

/-- Even inside a larger buffer the reader compares the full unsigned
word with q, rejecting every noncanonical representative. -/
theorem readScalar?_word (pre post : ByteArray) (x : Nat) (hx : x < 2^128) :
    readScalar? (pre ++ le 16 x ++ post) pre.size =
      if h : x < q then some ⟨x,h⟩ else none := by
  have hl : pre.size + 16 ≤ (pre ++ le 16 x ++ post).size := by simp [le_size]
  have hbytes (i : Nat) (hi : i < 16) :
      (pre ++ le 16 x ++ post)[pre.size+i]? = some (octet x i) := by
    rw [getElem?_pos _ _ (by omega), ByteArray.getElem_append_left (by simp [le_size, hi]),
      ByteArray.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left, le_byte 16 x i hi]
  rw [read_eq _ _ hl, readLoop_octets _ _ _ x hbytes, Nat.mod_eq_of_lt hx]
  rfl

theorem readScalar?_le_at (pre post : ByteArray) (x : F) :
    readScalar? (pre ++ le 16 x.val ++ post) pre.size = some x := by
  rw [readScalar?_word _ _ _ (Nat.lt_of_lt_of_le x.isLt (by decide)), dite_eq_left x.isLt]

theorem readScalar?_le (x : F) : readScalar? (le 16 x.val) 0 = some x := by
  simpa using readScalar?_le_at ByteArray.empty ByteArray.empty x

theorem readScalar?_noncanonical (pre post : ByteArray) (x : Nat)
    (h : q ≤ x) (hx : x < 2^128) :
    readScalar? (pre ++ le 16 x ++ post) pre.size = none := by
  rw [readScalar?_word _ _ _ hx, dite_eq_right (Nat.not_lt.mpr h)]

private theorem octet_lower (x y i n : Nat) (hi : i < n) :
    octet (x + 2^(8*n)*y) i = octet x i := by
  have hd : 2^(8*i) * 2^8 ∣ 2^(8*n) := by
    rw [← Nat.pow_add]
    exact Nat.pow_dvd_pow _ (by omega)
  obtain ⟨z, hz⟩ := hd
  apply UInt8.toNat_inj.mp
  simp only [octet, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat',
    ← Nat.mod_mul_right_div_self, hz, Nat.mul_assoc (2^(8*i) * 2^8),
    Nat.add_mul_mod_self_left]

private theorem octets_of_window (bs : ByteArray) (start n : Nat) (h : start+n ≤ bs.size) :
    ∃ x, x < 2^(8*n) ∧ ∀ i, i < n → bs[start+i]? = some (octet x i) := by
  induction n with
  | zero => exact ⟨0, by decide, by intros; omega⟩
  | succ n ih =>
    obtain ⟨x, hx, bytes⟩ := ih (by omega)
    let b := bs[start+n]'(by omega)
    refine ⟨x + 2^(8*n) * b.toNat, ?_, ?_⟩
    · rw [Nat.mul_succ, Nat.pow_add]
      have hb := Nat.mul_le_mul_left (2^(8*n)) b.toNat_lt
      rw [Nat.mul_succ] at hb
      omega
    · intro i hi
      by_cases hn : i < n
      · rw [octet_lower _ _ _ _ hn, bytes _ hn]
      · obtain rfl : i = n := by omega
        rw [getElem?_pos _ _ (by omega), octet, Nat.shiftRight_eq_div_pow,
          Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hx, Nat.zero_add]
        exact congrArg some UInt8.ofNat_toNat.symm

/-- A fixed-width scalar parser with a caller-specified modulus. The
two field profiles use the same wire order and different upper bounds. -/
def readBounded? (m : Nat) (bs : ByteArray) (start : Nat) : Option (Fin m) := do
  if start + 16 > bs.size then none else
    let v ← readLoop bs start 16
    if h : v < m then return ⟨v,h⟩ else none

/-- Exactly the canonical encoding can be accepted at this offset.
The equality of lengths also excludes truncated windows. -/
theorem readBounded_iff {m : Nat} (hm : m ≤ 2^128) (bs : ByteArray) (start : Nat) (x : Fin m) :
    readBounded? m bs start = some x ↔ bs.extract start (start+16) = le 16 x.val := by
  constructor
  · intro h
    have hs : start+16 ≤ bs.size := by
      apply Nat.le_of_not_lt
      intro hg
      rw [readBounded?,ite_eq_left hg] at h
      contradiction
    obtain ⟨v,hv,hbytes⟩ := octets_of_window bs start 16 hs
    rw [readBounded?,ite_eq_right (Nat.not_lt.mpr hs), readLoop_octets _ _ _ v hbytes, Nat.mod_eq_of_lt hv] at h
    change (if ht : v < m then some ⟨v,ht⟩ else none) = some x at h
    split at h <;> try contradiction
    cases h
    apply ByteArray.ext_getElem (by rw [ByteArray.size_extract, le_size]; omega)
    intro i hi hi'
    have hi16 : i < 16 := by rw [le_size] at hi'; exact hi'
    have he := hbytes i hi16
    rw [getElem?_pos _ _ (by omega)] at he
    rw [ByteArray.getElem_extract, le_byte 16 _ i hi16]
    exact Option.some.inj he
  · intro h
    have hs := congrArg ByteArray.size h
    rw [ByteArray.size_extract, le_size] at hs
    have hbytes (i : Nat) (hi : i < 16) :
        bs[start+i]? = some (octet x.val i) := by
      rw [getElem?_pos _ _ (by omega), ← ByteArray.getElem_extract
        (stop := start+16) (by rw [ByteArray.size_extract]; omega)]
      simp only [h, le_byte 16 x.val i hi]
    rw [readBounded?,ite_eq_right (by omega), readLoop_octets _ _ _ x.val hbytes,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (show m ≤ 2^(8*16) from hm))]
    simp [x.isLt]

private theorem read_pinned (bs : ByteArray) (start : Nat) :
    readScalar? bs start = readBounded? q bs start := by
  by_cases h : bs.size < start + 16
  · rw [readScalar?_short _ _ h, readBounded?, ite_eq_left h]
  · rw [read_eq _ _ (by omega),readBounded?,ite_eq_right h]

theorem readScalar?_iff (bs : ByteArray) (start : Nat) (x : F) :
    readScalar? bs start = some x ↔ bs.extract start (start+16) = le 16 x.val := by
  rw [read_pinned]
  exact readBounded_iff (by decide) bs start x

private def encodeList : List F → ByteArray
  | [] => .empty
  | x :: xs => le 16 x.val ++ encodeList xs

private theorem encode_eq (xs : Vector F 16) : encode xs = encodeList xs.toArray.toList := by
  have fold (ys : List F) (pre : ByteArray) :
      ys.foldl (fun bs x => bs ++ le 16 x.val) pre = pre ++ encodeList ys := by
    induction ys generalizing pre with
    | nil => simp [encodeList]
    | cons x ys ih => rw [List.foldl_cons, ih, ByteArray.append_assoc, encodeList]
  rw [encode, ← Array.foldl_toList, fold, ByteArray.empty_append]

theorem encode_size (xs : Vector F 16) : (encode xs).size = 256 := by
  have len (ys : List F) : (encodeList ys).size = 16 * ys.length := by
    induction ys with
    | nil => simp [encodeList]
    | cons x ys ih => simp [encodeList, le_size, ih]; omega
  rw [encode_eq, len]
  simp

private theorem readList (ys : List F) (pre post : ByteArray) (i : Nat) (hi : i < ys.length) :
    readScalar? (pre ++ encodeList ys ++ post) (pre.size + 16*i) = some ys[i] := by
  induction ys generalizing pre i with
  | nil => simp at hi
  | cons x ys ih =>
    rw [encodeList, ← ByteArray.append_assoc]
    cases i with
    | zero =>
      rw [ByteArray.append_assoc, Nat.mul_zero, Nat.add_zero, readScalar?_le_at]
      rfl
    | succ i =>
      rw [show pre.size + 16*(i+1) = (pre ++ le 16 x.val).size + 16*i by
        simp only [ByteArray.size_append, le_size]; omega]
      exact ih _ _ (by simpa using hi)

/-- The exact ith coefficient is recovered from the serialized ring
payload, including when the payload occurs inside a larger message. -/
theorem readScalar?_encode_at (pre post : ByteArray) (xs : Vector F 16) (i : Fin 16) :
    readScalar? (pre ++ encode xs ++ post) (pre.size + 16*i.val) = some (xs.get i) := by
  rw [encode_eq, readList _ _ _ _ (by simp)]
  simp [Vector.get]

theorem readScalar?_encode (xs : Vector F 16) (i : Fin 16) :
    readScalar? (encode xs) (16*i.val) = some (xs.get i) := by
  simpa using readScalar?_encode_at ByteArray.empty ByteArray.empty xs i

theorem encode_injective (xs ys : Vector F 16) (h : encode xs = encode ys) : xs = ys := by
  apply Vector.ext
  intro i hi
  have he := readScalar?_encode xs ⟨i,hi⟩
  rw [h, readScalar?_encode] at he
  exact (Option.some.inj he).symm

end Cryptix.CertiAkita.Fp128
