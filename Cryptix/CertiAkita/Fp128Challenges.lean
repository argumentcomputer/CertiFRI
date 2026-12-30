import Cryptix.CertiAkita.Fp128

/-!
# Sparse fp128_dense root fold challenges

Decode one unfiltered v8 group message as in Akita's
`akita-challenges/src/sampler/stream.rs`. Eight 128-bit little-endian
slots contain 41 signs followed by 87 bits of subset ranks. The two
subsets identify the 31 unit positions and the 10 double positions
among the remaining 33 slots. Coefficients consume signs in ascending
order within each magnitude.
-/

namespace Cryptix.CertiAkita.Fp128

namespace Sparse

private def row : Nat → Array Nat
  | 0 => #[1]
  | n+1 =>
    let prev := row n
    Array.ofFn (n := n+2) fun i =>
      if i.val = 0 then 1
      else prev[i.val-1]?.getD 0 + prev[i.val]?.getD 0

private theorem row_size (n : Nat) : (row n).size = n+1 := by
  cases n <;> simp [row]

/-- Binomial coefficient computed by Pascal's recurrence. -/
def choose (n k : Nat) : Nat := (row n)[k]?.getD 0

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> simp [choose, row]

theorem choose_succ (n k : Nat) :
    choose (n+1) (k+1) = choose n k + choose n (k+1) := by
  by_cases h : k+1 < n+2
  · simp [choose, row, h]
  · have h0 : (row n)[k]? = none := by rw [Array.getElem?_eq_none (by rw [row_size]; omega)]
    have h1 : (row n)[k+1]? = none := by rw [Array.getElem?_eq_none (by rw [row_size]; omega)]
    simp [choose, row, h, h0, h1]

/-- Colex order, represented as a mask from high to low position. -/
def unrank : Nat → Nat → Nat → List Bool
  | 0, _, _ => []
  | n+1, 0, _ => false :: unrank n 0 0
  | n+1, k+1, r =>
    let threshold := choose n (k+1)
    if r < threshold then false :: unrank n (k+1) r
    else true :: unrank n k (r - threshold)

/-- Sum C(position, ordinal) over selected positions in ascending order. -/
def rank : List Bool → Nat
  | [] => 0
  | false :: xs => rank xs
  | true :: xs => choose xs.length (xs.count true + 1) + rank xs

theorem unrank_length (n k r : Nat) : (unrank n k r).length = n := by
  induction n generalizing k r with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => simp [unrank, ih]
    | succ k => rw [unrank]; dsimp only; split <;> simp [ih]

theorem unrank_spec (n k r : Nat) (hr : r < choose n k) :
    (unrank n k r).count true = k ∧ rank (unrank n k r) = r := by
  induction n generalizing k r with
  | zero =>
    cases k with
    | zero =>
      rw [choose_zero] at hr
      have : r = 0 := by omega
      subst r
      exact ⟨rfl,rfl⟩
    | succ k => simp [choose, row] at hr
  | succ n ih =>
    cases k with
    | zero =>
      rw [choose_zero] at hr
      obtain ⟨ha,hb⟩ := ih 0 0 (by rw [choose_zero]; omega)
      simp [unrank, rank, ha, hb, show r = 0 by omega]
    | succ k =>
      rw [choose_succ] at hr
      rw [unrank]
      dsimp only
      split
      · next h =>
        obtain ⟨ha,hb⟩ := ih (k+1) r h
        simp [rank, ha, hb]
      · next h =>
        obtain ⟨ha,hb⟩ := ih k (r - choose n (k+1)) (by omega)
        simp [rank, ha, hb, unrank_length, Nat.add_sub_of_le (Nat.le_of_not_gt h)]

theorem spaces : choose 64 31 = 1777090076065542336 ∧ choose 33 10 = 92561040 := by
  decide +kernel

/-- A v8 root challenge always has 128 bits. Every slot fits the shell. -/
theorem slot_width :
    2^128 ≤ 2^41 * (choose 64 31 * choose 33 10) ∧
    2^41 * (choose 64 31 * choose 33 10) < 2^129 := by
  rw [spaces.1, spaces.2]
  decide

def word (bs : ByteArray) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (bs[start]?.getD 0).toNat + 256 * word bs (start+1) n

theorem word_bound (bs : ByteArray) (start n : Nat) : word bs start n < 256^n := by
  induction n generalizing start with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [word, Nat.pow_succ']
    have := ih (start+1)
    have hx : (bs[start]?.getD 0).toNat < 256 := (bs[start]?.getD 0).toNat_lt
    omega

theorem word_byte {xs ys : ByteArray} {start n : Nat}
    (h : word xs start n = word ys start n) {i : Nat} (hi : start ≤ i) (hj : i < start+n) :
    xs[i]?.getD 0 = ys[i]?.getD 0 := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    rw [word, word] at h
    have hx : (xs[start]?.getD 0).toNat < 256 := (xs[start]?.getD 0).toNat_lt
    have hy : (ys[start]?.getD 0).toNat < 256 := (ys[start]?.getD 0).toNat_lt
    by_cases he : start = i
    · subst i
      exact UInt8.toNat_inj.mp (by omega)
    exact ih (start := start+1) (by omega) (by omega) (by omega)

def sign (bits : Nat) (x : F) : F := if bits % 2 = 0 then x else -x

/-- Merge the double mask into the complement of the unit mask. Both
masks now run from low to high position. Each has its own sign stream. -/
def expand : List Bool → List Bool → Nat → Nat → List F
  | [], _, _, _ => []
  | true :: xs, ys, a, b => sign a 1 :: expand xs ys (a/2) b
  | false :: xs, true :: ys, a, b => sign b 2 :: expand xs ys a (b/2)
  | false :: xs, false :: ys, a, b => 0 :: expand xs ys a b
  | false :: xs, [], a, b => 0 :: expand xs [] a b

theorem expand_length (xs ys : List Bool) (a b : Nat) :
    (expand xs ys a b).length = xs.length := by
  induction xs generalizing ys a b with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | true => simp [expand, ih]
    | false =>
      cases ys with
      | nil => simp [expand, ih]
      | cons y ys => cases y <;> simp [expand, ih]

def isUnit (x : F) : Bool := x == 1 || x == -1
def isDouble (x : F) : Bool := x == 2 || x == -2
def allowed (x : F) : Bool := x == 0 || isUnit x || isDouble x

private theorem signs (s : Nat) :
    isUnit (sign s 1) = true ∧ isDouble (sign s 1) = false ∧
    isUnit (sign s 2) = false ∧ isDouble (sign s 2) = true ∧
    allowed (sign s 1) = true ∧ allowed (sign s 2) = true := by
  unfold sign
  split <;> decide

theorem expand_spec (xs ys : List Bool) (a b : Nat)
    (h : xs.count true + ys.length = xs.length) :
    ((expand xs ys a b).filter isUnit).length = xs.count true ∧
    ((expand xs ys a b).filter isDouble).length = ys.count true ∧
    (expand xs ys a b).all allowed = true := by
  induction xs generalizing ys a b with
  | nil => cases ys <;> simp_all [expand]
  | cons x xs ih =>
    cases x with
    | true =>
      simp at h
      obtain ⟨hc, hd, he⟩ := ih ys (a/2) b (by omega)
      simp [expand, (signs a).1, (signs a).2.1, (signs a).2.2.2.2.1, hc, hd, he]
    | false =>
      cases ys with
      | nil =>
        simp at h
        have := List.count_le_length (a := true) (l := xs)
        omega
      | cons y ys =>
        cases y with
        | true =>
          simp at h
          obtain ⟨hc, hd, he⟩ := ih ys a (b/2) (by omega)
          simp [expand, (signs b).2.2.1, (signs b).2.2.2.1, (signs b).2.2.2.2.2, hc, hd, he]
        | false =>
          simp at h
          obtain ⟨hc, hd, he⟩ := ih ys a b (by omega)
          simp [expand, show isUnit 0 = false by decide, show isDouble 0 = false by decide,
            show allowed 0 = true by decide, hc, hd, he]

def units (x : Nat) : List Bool := (unrank 64 31 (x / 2^41 % choose 64 31)).reverse
def doubles (x : Nat) : List Bool := (unrank 33 10 (x / 2^41 / choose 64 31)).reverse

def candidate (x : Nat) : Vector F 64 :=
  ⟨(expand (units x) (doubles x) x (x / 2^31)).toArray,
    by simp [expand_length, units, unrank_length]⟩

def Valid (v : Vector F 64) : Prop :=
  (v.toList.filter isUnit).length = 31 ∧
  (v.toList.filter isDouble).length = 10 ∧ v.toList.all allowed = true

theorem rank_bounds (x : Nat) (hx : x < 2^128) :
    x / 2^41 % choose 64 31 < choose 64 31 ∧
    x / 2^41 / choose 64 31 < choose 33 10 := by
  have h : 0 < choose 64 31 := by rw [spaces.1]; decide
  refine ⟨Nat.mod_lt _ h, ?_⟩
  rw [Nat.div_lt_iff_lt_mul h, Nat.div_lt_iff_lt_mul (by decide),
    Nat.mul_comm (choose 33 10), Nat.mul_comm _ (2^41)]
  exact Nat.lt_of_lt_of_le hx slot_width.1

theorem candidate_valid (x : Nat) (hx : x < 2^128) : Valid (candidate x) := by
  obtain ⟨hu,hd⟩ := rank_bounds x hx
  have ha : (units x).count true = 31 := by
    rw [units, List.count_reverse]
    exact (unrank_spec _ _ _ hu).1
  have hb : (doubles x).count true = 10 := by
    rw [doubles, List.count_reverse]
    exact (unrank_spec _ _ _ hd).1
  have h := expand_spec (units x) (doubles x) x (x / 2^31) (by
    rw [ha]
    simp [doubles, units, unrank_length])
  rw [ha, hb] at h
  simpa [Valid, candidate] using h

private structure Fields where
  units : List Bool
  doubles : List Bool
  unitSigns : Nat
  doubleSigns : Nat

private def signBit (x : F) := if x == -1 || x == -2 then 1 else 0

private theorem sign_bit (s : Nat) : signBit (sign s 1) = s % 2 ∧ signBit (sign s 2) = s % 2 := by
  have h : s % 2 = 0 ∨ s % 2 = 1 := by omega
  rcases h with h | h <;> simp only [sign, h] <;> decide

/-- Recover the two masks and their sign words from a dense coefficient
vector. Only positions absent from the first mask enter the second. -/
private def recover : List F → Fields
  | [] => ⟨[], [], 0, 0⟩
  | x :: xs =>
    let t := recover xs
    if isUnit x then
      ⟨true :: t.units, t.doubles, signBit x + 2*t.unitSigns, t.doubleSigns⟩
    else if isDouble x then
      ⟨false :: t.units, true :: t.doubles, t.unitSigns, signBit x + 2*t.doubleSigns⟩
    else
      ⟨false :: t.units, false :: t.doubles, t.unitSigns, t.doubleSigns⟩

private theorem recover_expand (xs ys : List Bool) (a b : Nat)
    (h : xs.count true + ys.length = xs.length) :
    recover (expand xs ys a b) =
      ⟨xs, ys, a % 2^(xs.count true), b % 2^(ys.count true)⟩ := by
  induction xs generalizing ys a b with
  | nil => cases ys <;> simp_all [expand, recover, Nat.mod_one]
  | cons x xs ih =>
    cases x with
    | true =>
      simp at h
      rw [expand, recover, ih ys (a/2) b (by omega)]
      simp [(signs a).1, (sign_bit a).1, Nat.pow_succ', Nat.mod_mul]
    | false =>
      cases ys with
      | nil =>
        simp at h
        have := List.count_le_length (a := true) (l := xs)
        omega
      | cons y ys =>
        simp at h
        cases y with
        | true =>
          rw [expand, recover, ih ys a (b/2) (by omega)]
          simp [(signs b).2.2.1, (signs b).2.2.2.1, (sign_bit b).2, Nat.pow_succ', Nat.mod_mul]
        | false =>
          rw [expand, recover, ih ys a b (by omega)]
          simp [show isUnit 0 = false by decide, show isDouble 0 = false by decide]

/-- Reassemble the v8 candidate word from the signed coefficients. -/
def encodeCandidate (v : Vector F 64) : Nat :=
  let f := recover v.toList
  let r := rank f.units.reverse + choose 64 31 * rank f.doubles.reverse
  (f.unitSigns + 2^31 * f.doubleSigns) + 2^41 * r

theorem encode_candidate (x : Nat) (hx : x < 2^128) :
    encodeCandidate (candidate x) = x := by
  obtain ⟨hu, hd⟩ := rank_bounds x hx
  have ha := unrank_spec _ _ _ hu
  have hb := unrank_spec _ _ _ hd
  have hc : (units x).count true + (doubles x).length = (units x).length := by
    simp [units, doubles, unrank_length, ha.1]
  have he := recover_expand (units x) (doubles x) x (x / 2^31) hc
  have hlist : (candidate x).toList = expand (units x) (doubles x) x (x / 2^31) := by
    simp [candidate]
  simp only [encodeCandidate, hlist, he]
  simp only [units, doubles, List.reverse_reverse,
    List.count_reverse, ha.1, hb.1, ha.2, hb.2]
  rw [Nat.mod_add_div (x/2^41), ← Nat.mod_mul, show 2^31 * 2^10 = 2^41 by decide,
      Nat.mod_add_div]

end Sparse

/-- Decode one entire group squeezed after the fold nonce and proof of
work. Each block gets exactly 16 little-endian bytes, in block order. -/
def challenges? (bytes : ByteArray) : Option (Vector (Vector F 64) 8) :=
  if bytes.size = 128 then
    some (Vector.ofFn fun i => Sparse.candidate (Sparse.word bytes (16*i.val) 16))
  else none

theorem challenges_size (bytes : ByteArray) :
    (challenges? bytes).isSome = true ↔ bytes.size = 128 := by
  unfold challenges?
  split <;> simp_all

theorem challenges_valid {bytes : ByteArray} {cs : Vector (Vector F 64) 8}
    (h : challenges? bytes = some cs) (i : Fin 8) : Sparse.Valid (cs.get i) := by
  unfold challenges? at h
  split at h <;> try contradiction
  cases h
  change Sparse.Valid ((Vector.ofFn _)[i.val])
  rw [Vector.getElem_ofFn]
  apply Sparse.candidate_valid
  exact Sparse.word_bound _ _ 16

/-- Each decoded polynomial uniquely determines the entire input slot. -/
theorem challenges_roundtrip {bytes : ByteArray} {cs : Vector (Vector F 64) 8}
    (h : challenges? bytes = some cs) (i : Fin 8) :
    Sparse.encodeCandidate (cs.get i) = Sparse.word bytes (16*i.val) 16 := by
  unfold challenges? at h
  split at h <;> try contradiction
  cases h
  change Sparse.encodeCandidate ((Vector.ofFn _)[i.val]) = _
  rw [Vector.getElem_ofFn]
  exact Sparse.encode_candidate _ (Sparse.word_bound _ _ 16)

/-- No discarded bytes or padding bits in the root challenge message. -/
theorem challenges_injective {xs ys : ByteArray} {cs : Vector (Vector F 64) 8}
    (hx : challenges? xs = some cs) (hy : challenges? ys = some cs) : xs = ys := by
  have hxs := (challenges_size xs).mp (by rw [hx]; rfl)
  have hys := (challenges_size ys).mp (by rw [hy]; rfl)
  apply ByteArray.ext
  apply Array.ext (hxs.trans hys.symm)
  intro i hi hj
  have hl : i < 128 := Nat.lt_of_lt_of_eq hi hxs
  let k : Fin 8 := ⟨i/16, by omega⟩
  have he := (challenges_roundtrip hx k).symm.trans (challenges_roundtrip hy k)
  have hb := Sparse.word_byte he (i := i) (by dsimp [k]; omega) (by dsimp [k]; omega)
  have hi' : i < xs.size := hi
  have hj' : i < ys.size := hj
  simpa [hi', hj', ByteArray.getElem_eq_getElem_data] using hb

end Cryptix.CertiAkita.Fp128
