/-!
# Bounded Golomb–Rice decoding for the fp128_dense 14-variable terminal

The argument is the Z payload after its four-byte length. The pinned L2
row at Akita revision 3bb2915 has 256 rings of 64 signed coefficients,
eight low bits and no separate infinity bound. In that case
`decode_terminal_z_golomb_payload` uses the 16-bit zigzag width and the
maximum quotient of +32767, namely 255. The signed minimum −32768 also
fits that width. The direct verifier additionally checks the total
squared norm of the decoded coefficients.

The Rust bit order in `akita-params/src/golomb_rice.rs` is low bit first
within each byte. A coordinate consists of unary ones, a zero stop bit
and eight low bits. Only the unused high bits in the last byte may pad
the stream and all such bits must be zero.
-/

namespace Cryptix.CertiAkita.Rice

def coords : Nat := 256 * 64
def maxBytes : Nat := 24576
def maxNormSq : Nat := 1668080247

/-- Inverse zigzag, with odd codes denoting negative integers. -/
def unzig (u : Nat) : Int :=
  if u % 2 = 0 then ↑(u / 2) else -↑(u / 2) - 1

def zig (x : Int) : Nat := if 0 ≤ x then 2 * x.toNat else 2 * x.natAbs - 1

theorem zig_unzig (u : Nat) : zig (unzig u) = u := by
  unfold zig unzig
  split <;> split <;> omega

theorem unzig_zig (x : Int) : unzig (zig x) = x := by
  unfold unzig zig
  split <;> split <;> omega

def quotient (x : Int) := zig x / 256
def width (x : Int) := quotient x + 9

/-- The decoder checks the entire code fits before accepting a bit read. -/
def bit (bs : ByteArray) (i : Nat) : Bool :=
  (bs.data[i / 8]?.getD 0).toNat.testBit (i % 8)

/-- The last call checks the stop bit, even at the maximal quotient. -/
private def unary (bs : ByteArray) (i : Nat) : Nat → Option Nat
  | 0 => if bit bs i then none else some 0
  | k+1 => if bit bs i then (unary bs (i+1) k).map Nat.succ else some 0

def low (bs : ByteArray) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if bit bs i then 1 else 0) + 2 * low bs (i+1) n

private def readOne (bs : ByteArray) (i : Nat) : Option (Int × Nat) :=
  match unary bs i 255 with
  | none => none
  | some hi =>
    if i + hi + 9 ≤ bs.size * 8 then
      some (unzig (hi * 256 + low bs (i + hi + 1) 8), i + hi + 9)
    else none

/-- Consume exactly the scheduled number of coordinates. The only
allocation for coordinates is bounded by that count. -/
private def scan (bs : ByteArray) : Nat → Nat → Array Int → Option (Array Int × Nat)
  | 0, i, acc => some (acc, i)
  | n+1, i, acc =>
    match readOne bs i with
    | none => none
    | some (x, j) => scan bs n j (acc.push x)

def normSq (xs : Array Int) : Nat :=
  xs.foldl (fun s x => s + x.natAbs * x.natAbs) 0

private def padding (bs : ByteArray) (i : Nat) : Bool :=
  decide (i ≤ bs.size * 8 ∧ bs.size * 8 < i + 8) &&
    (List.range (bs.size * 8 - i)).all (fun j => !bit bs (i+j))

/-- Check the size before allocation. Each coordinate needs at least
one stop bit and eight remainder bits. -/
def decode (bs : ByteArray) : Option (Array Int) :=
  if coords * 9 ≤ bs.size * 8 ∧ bs.size ≤ maxBytes then
    match scan bs coords 0 (Array.mkEmpty coords) with
    | some (xs, i) =>
      if padding bs i && decide (normSq xs ≤ maxNormSq) then some xs else none
    | none => none
  else none

/-! ## Structural characterization of accepted payloads -/

structure Code (bs : ByteArray) (i : Nat) (x : Int) : Prop where
  signed : -32768 ≤ x ∧ x ≤ 32767
  bounded : quotient x ≤ 255
  fits : i + width x ≤ bs.size * 8
  ones : ∀ j, j < quotient x → bit bs (i+j) = true
  stop : bit bs (i + quotient x) = false
  remainder : low bs (i + quotient x + 1) 8 = zig x % 256

/-- Consecutive, ordered coordinate codes consuming the interval [i,j). -/
inductive Codes (bs : ByteArray) : Nat → List Int → Nat → Prop
  | nil (i : Nat) : Codes bs i [] i
  | cons {i j : Nat} {x : Int} {xs : List Int} (h : Code bs i x)
      (rest : Codes bs (i + width x) xs j) : Codes bs i (x :: xs) j

structure Padding (bs : ByteArray) (i : Nat) : Prop where
  fits : i ≤ bs.size * 8
  minimal : bs.size * 8 < i + 8
  zero : ∀ j, i ≤ j → j < bs.size * 8 → bit bs j = false

structure Valid (bs : ByteArray) (xs : Array Int) : Prop where
  bytes : bs.size ≤ maxBytes
  count : xs.size = coords
  norm : normSq xs ≤ maxNormSq
  wire : ∃ i, Codes bs 0 xs.toList i ∧ Padding bs i

private theorem low_lt (bs : ByteArray) (i n : Nat) : low bs i n < 2^n := by
  induction n generalizing i with
  | zero => simp [low]
  | succ n ih =>
    have := ih (i+1)
    rw [low, Nat.pow_succ]
    split <;> omega

private theorem unary_spec (bs : ByteArray) (i k q : Nat) (h : unary bs i k = some q) :
    q ≤ k ∧ (∀ j, j < q → bit bs (i+j) = true) ∧ bit bs (i+q) = false := by
  induction k generalizing i q with
  | zero =>
    rw [unary] at h
    split at h
    · contradiction
    · cases h; simp_all
  | succ k ih =>
    rw [unary] at h
    split at h
    · next hb =>
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hk, hp, hs⟩ := ih _ _ hu
      refine ⟨by omega, ?_, ?_⟩
      · rintro (_ | j) hj
        · exact hb
        · rw [show i + j.succ = i + 1 + j by omega]
          exact hp j (by omega)
      · rwa [show i + u.succ = i + 1 + u by omega]
    · cases h; simp_all

private theorem parts (q r : Nat) (hq : q ≤ 255) (hr : r < 256) :
    let x := unzig (q * 256 + r)
    quotient x = q ∧ zig x % 256 = r ∧ -32768 ≤ x ∧ x ≤ 32767 := by
  dsimp only [quotient]
  rw [zig_unzig]
  unfold unzig
  split <;> omega

private theorem readOne_spec (bs : ByteArray) (i : Nat) (x : Int) (j : Nat)
    (h : readOne bs i = some (x, j)) :
    Code bs i x ∧ j = i + width x := by
  unfold readOne at h
  split at h <;> try contradiction
  next q hq =>
    split at h <;> try contradiction
    next hi =>
      obtain ⟨hq', hone, hstop⟩ := unary_spec _ _ _ _ hq
      have hl : low bs (i+q+1) 8 < 256 := low_lt _ _ 8
      generalize hlow : low bs (i+q+1) 8 = rem at h hl
      obtain ⟨hd, hr, hsign⟩ := parts q rem hq' hl
      have hx := Prod.mk.inj (Option.some.inj h)
      rw [← hx.1, ← hx.2]
      refine ⟨⟨hsign, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hd]; exact hq'
      · rw [width, hd, ← Nat.add_assoc]; exact hi
      · rw [hd]; exact hone
      · rw [hd]; exact hstop
      · rw [hd, hr, hlow]
      · rw [width, hd, Nat.add_assoc]

private theorem scan_spec (bs : ByteArray) (n i : Nat) (acc out : Array Int) (j : Nat)
    (h : scan bs n i acc = some (out, j)) :
    ∃ tail, tail.length = n ∧ out.toList = acc.toList ++ tail ∧ Codes bs i tail j := by
  induction n generalizing i acc with
  | zero =>
    rw [scan] at h
    cases h
    exact ⟨[], rfl, by simp, .nil _⟩
  | succ n ih =>
    rw [scan] at h
    split at h <;> try contradiction
    next x k hx =>
      obtain ⟨hc, rfl⟩ := readOne_spec _ _ _ _ hx
      obtain ⟨tail, hn, he, rest⟩ := ih _ _ h
      exact ⟨x :: tail, by simp [hn], by simp [he], .cons hc rest⟩

private theorem padding_spec (bs : ByteArray) (i : Nat) (h : padding bs i = true) :
    Padding bs i := by
  simp only [padding, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true'] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  intro j lo hi
  have := h.2 (j-i) (by omega)
  rwa [Nat.add_sub_of_le lo] at this

/-- Accepted arrays have exactly 16,384 valid, contiguous signed codes,
are within the norm bound and leave strictly less than a byte of zeros. -/
theorem decode_valid {bs : ByteArray} {xs : Array Int} (h : decode bs = some xs) :
    Valid bs xs := by
  unfold decode at h
  split at h <;> try contradiction
  next hb =>
    split at h <;> try contradiction
    next out j hs =>
      split at h <;> try contradiction
      next hg =>
        cases h
        obtain ⟨tail, hn, he, hc⟩ := scan_spec _ _ _ _ _ _ hs
        change _ = tail at he
        obtain ⟨hp, hnorm⟩ := Bool.and_eq_true_iff.mp hg
        exact ⟨hb.2, by simpa [← he] using hn, of_decide_eq_true hnorm,
          j, he.symm ▸ hc, padding_spec bs j hp⟩

theorem normSq_eq (xs : Array Int) :
    normSq xs = (xs.toList.map (fun x => x.natAbs * x.natAbs)).sum := by
  have aux (ys : List Int) (acc : Nat) :
      ys.foldl (fun s x => s + x.natAbs * x.natAbs) acc =
        acc + (ys.map (fun x => x.natAbs * x.natAbs)).sum := by
    induction ys generalizing acc with
    | nil => simp
    | cons x ys ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, Nat.add_assoc]
  rw [normSq, ← Array.foldl_toList, aux, Nat.zero_add]

theorem Codes.bounds {bs : ByteArray} {i j : Nat} {xs : List Int} (h : Codes bs i xs j) :
    ∀ x ∈ xs, (-32768 ≤ x ∧ x ≤ 32767) ∧ quotient x ≤ 255 := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hin
    · exact ⟨h.signed, h.bounded⟩
    · exact ih _ hin

theorem decode_bounds {bs : ByteArray} {xs : Array Int} (h : decode bs = some xs)
    {x : Int} (hx : x ∈ xs) : (-32768 ≤ x ∧ x ≤ 32767) ∧ quotient x ≤ 255 := by
  obtain ⟨_, hc, _⟩ := (decode_valid h).wire
  exact hc.bounds _ (Array.mem_toList_iff.mpr hx)

theorem Codes.end_eq {bs : ByteArray} {i j : Nat} {xs : List Int} (h : Codes bs i xs j) :
    j = i + (xs.map width).sum := by
  induction h with
  | nil => simp
  | cons _ _ ih => simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using ih

theorem decode_padding {bs : ByteArray} {xs : Array Int} (h : decode bs = some xs) :
    Padding bs (xs.toList.map width).sum := by
  obtain ⟨_, hc, hp⟩ := (decode_valid h).wire
  rwa [hc.end_eq, Nat.zero_add] at hp

/-! ## Canonicality -/

private theorem low_eq {a b : ByteArray} {i n : Nat} (h : low a i n = low b i n)
    (k : Nat) (hk : k < n) : bit a (i+k) = bit b (i+k) := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    rw [low, low] at h
    have hbit : bit a i = bit b i := by
      split at h <;> split at h <;> first | omega | simp_all
    cases k with
    | zero => exact hbit
    | succ k =>
      rw [hbit] at h
      rw [show i + k.succ = (i+1)+k by omega]
      exact ih (by omega) k (by omega)

private theorem Code.agree {a b : ByteArray} {i : Nat} {x : Int}
    (ha : Code a i x) (hb : Code b i x) (k : Nat) (hlo : i ≤ k) (hhi : k < i + width x) :
    bit a k = bit b k := by
  unfold width at hhi
  by_cases h : k < i + quotient x
  · have hq : k-i < quotient x := by omega
    have e := (ha.ones _ hq).trans (hb.ones _ hq).symm
    rwa [Nat.add_sub_of_le hlo] at e
  by_cases hs : k = i + quotient x
  · rw [hs, ha.stop, hb.stop]
  have e := low_eq (ha.remainder.trans hb.remainder.symm)
    (k-(i + quotient x + 1)) (by omega)
  rwa [Nat.add_sub_of_le (show i + quotient x + 1 ≤ k by omega)] at e

private theorem Codes.agree {a b : ByteArray} {i j : Nat} {xs : List Int}
    (ha : Codes a i xs j) (hb : Codes b i xs j) :
    ∀ k, i ≤ k → k < j → bit a k = bit b k := by
  induction ha with
  | nil => omega
  | @cons i j x xs h1 _ ih =>
    cases hb with
    | cons h2 t =>
      intro k hlo hhi
      by_cases h : k < i + width x
      · exact h1.agree h2 k hlo h
      · exact ih t k (by omega) hhi

private theorem byte_ext {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ k, k < a.size * 8 → bit a k = bit b k) : a = b := by
  apply ByteArray.ext
  apply Array.ext (by simpa using hs)
  intro i hi hj
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h8 : j < 8
  · have hia : i < a.size := hi
    have e := h (i*8+j) (by omega)
    simpa [bit, show (i*8+j)/8 = i by omega, show (i*8+j)%8 = j by omega,
      hi, hj, hia, show i < b.size by omega] using e
  · have h256 : 256 ≤ 2^j :=
      Nat.pow_le_pow_right (show 0 < 2 by decide) (show 8 ≤ j by omega)
    have hz (x : UInt8) : x.toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt h256)
    rw [hz, hz]

/-- Two accepted encodings of the same response coincide byte for byte. -/
theorem canonical {a b : ByteArray} {xs : Array Int}
    (ha : decode a = some xs) (hb : decode b = some xs) : a = b := by
  obtain ⟨i, hc, hp⟩ := (decode_valid ha).wire
  obtain ⟨j, hc', hp'⟩ := (decode_valid hb).wire
  have h := hc'.end_eq.trans hc.end_eq.symm
  subst j
  have hs : a.size = b.size := by
    have := hp.fits; have := hp.minimal
    have := hp'.fits; have := hp'.minimal
    omega
  apply byte_ext hs
  intro k hk
  by_cases hki : k < i
  · exact hc.agree hc' k (Nat.zero_le k) hki
  · rw [hp.zero _ (by omega) hk, hp'.zero _ (by omega) (by omega)]

end Cryptix.CertiAkita.Rice
