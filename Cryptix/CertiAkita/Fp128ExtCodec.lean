import Cryptix.CertiAkita.Fp128Ext
import Cryptix.CertiAkita.Fp128Codec

/-!
# Canonical 32-byte quadratic scalars

Both coordinates use the fp128 reader. The real coordinate comes first.
Array lengths come from the caller's verifier schedule.
-/

namespace Cryptix.CertiAkita.Fp128.Ext

def encode (a : Ext) := le 16 a.re.val ++ le 16 a.im.val

@[simp] theorem encode_size (a : Ext) : a.encode.size = 32 := by
  simp [encode, le_size]

def read? (b : ByteArray) (i : Nat) : Option Ext := do
  let x ← readScalar? b i
  let y ← readScalar? b (i+16)
  return ⟨x,y⟩

theorem read_iff (b : ByteArray) (i : Nat) (a : Ext) :
    read? b i = some a ↔ b.extract i (i+32) = a.encode := by
  simp only [read?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    readScalar?_iff]
  rw [ByteArray.extract_eq_extract_append_extract (i := i) (k := i+32) (i+16) (by omega) (by omega)]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    rw [hx, hy]
    rfl
  · intro h
    have hs := congrArg ByteArray.size h
    rw [ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract, encode_size] at hs
    have hx := ByteArray.append_inj_left h (by rw [ByteArray.size_extract, le_size]; omega)
    rw [hx, encode, ByteArray.append_right_inj] at h
    exact ⟨a.re, hx, a.im, h, rfl⟩

def encodeList : List Ext → ByteArray
  | [] => .empty
  | x :: xs => x.encode ++ encodeList xs

@[simp] theorem encodeList_size (xs : List Ext) :
    (encodeList xs).size = xs.length * 32 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeList, ih, Nat.succ_mul, Nat.add_comm]

def readList? (b : ByteArray) (i : Nat) : Nat → Option (List Ext)
  | 0 => some []
  | n+1 => do
    let x ← read? b i
    let xs ← readList? b (i+32) n
    return x :: xs

theorem readList_iff (b : ByteArray) (i n : Nat) (xs : List Ext) :
    readList? b i n = some xs ↔ xs.length = n ∧ b.extract i (i+n*32) = encodeList xs := by
  induction n generalizing i xs with
  | zero =>
    cases xs <;> simp [readList?, encodeList]
  | succ n ih =>
    simp only [readList?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      read_iff, ih]
    rw [show i + (n+1)*32 = i+32+n*32 by omega,
      ByteArray.extract_eq_extract_append_extract (i := i) (k := i+32+n*32) (i+32) (by omega) (by omega)]
    constructor
    · rintro ⟨a,ha,as,⟨hlen,hxs⟩,rfl⟩
      rw [ha, hxs]
      exact ⟨by rw [List.length_cons, hlen], rfl⟩
    · rintro ⟨hlen,h⟩
      cases xs with
      | nil => contradiction
      | cons a as =>
        rw [List.length_cons, Nat.succ.injEq] at hlen
        have hs := congrArg ByteArray.size h
        rw [encodeList, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
            ByteArray.size_append, encode_size, encodeList_size, hlen] at hs
        have hx := ByteArray.append_inj_left h (by rw [ByteArray.size_extract, encode_size]; omega)
        rw [hx, encodeList, ByteArray.append_right_inj] at h
        exact ⟨a, hx, as, ⟨hlen,h⟩, rfl⟩

theorem encode_injective {x y : Ext} (h : x.encode = y.encode) : x = y := by
  have r (a : Ext) : read? a.encode 0 = some a := by
    rw [read_iff, Nat.zero_add, ← encode_size a]
    exact ByteArray.extract_zero_size
  exact Option.some.inj ((r x).symm.trans (h ▸ r y))

theorem encodeList_injective {xs ys : List Ext} (h : encodeList xs = encodeList ys) :
    xs = ys := by
  have len := congrArg ByteArray.size h
  rw [encodeList_size, encodeList_size] at len
  have r (l : List Ext) : readList? (encodeList l) 0 l.length = some l := by
    rw [readList_iff, Nat.zero_add, ← encodeList_size l, ByteArray.extract_zero_size]
    exact ⟨rfl,rfl⟩
  have e := r xs
  rw [h, show xs.length = ys.length by omega, r ys] at e
  exact (Option.some.inj e).symm

end Cryptix.CertiAkita.Fp128.Ext
