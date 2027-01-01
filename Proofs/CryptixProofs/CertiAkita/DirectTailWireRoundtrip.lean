import CryptixProofs.CertiAkita.DirectTailWire

/-!
# Completeness of the packed-tail header reader

The last eight bytes hold a little-endian integer. Zero extension
at offset 520 gives exactly the sixteen-byte comparison word used
by the bounded scalar parser. Every allowed energy fits that field.
-/

namespace Cryptix.CertiAkita.Direct.Tail

open TraceLine (Claim Selector points_injective)
open QuadProduct (encodeRow encodeRow_size)
open Cryptix.CertiBlake2b (Digest64)
open DigitCheck (frame_size frame_nil frame_inj)
open Fp128 (le le_size)

private theorem le_loop (n x : ℕ) :
    le n x = (List.range n).foldl
      (fun b j => b.push (x >>> (8*j)).toUInt8) ByteArray.empty := by
  simp [le,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    List.range_eq_range']

private theorem le_push (n x : ℕ) : le (n+1) x = (le n x).push (x >>> (8*n)).toUInt8 := by
  rw [le_loop,List.range_succ,List.foldl_append,le_loop]
  rfl

private theorem le_pad (x : ℕ) (small : x < 2^64) (n : ℕ) :
    le 8 x ++ le n 0 = le (8+n) x := by
  have push (b : ByteArray) (k : UInt8) : (le 8 x ++ b).push k = le 8 x ++ b.push k := by
    apply ByteArray.ext
    simp [ByteArray.data_push]
  induction n with
  | zero => rw [show le 0 0 = .empty by rw [le_loop];rfl,ByteArray.append_empty]
  | succ n ih =>
    have high : x >>> (8*(8+n)) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [Nat.add_succ 8 n,le_push (8+n) x,le_push n 0,← push,ih,high,Nat.zero_shiftRight]

theorem header_opening (h : Header) :
    readImage? (h.bytes.extract 8 264) = some h.opening := by
  apply (image_iff ..).mpr
  rw [Header.bytes,ByteArray.append_assoc]
  exact Direct.middle _ _ _ rfl (by rw [encodeRow_size];rfl)

theorem header_next (h : Header) :
    readImage? (h.bytes.extract 264 520) = some h.next := by
  apply (image_iff ..).mpr
  rw [Header.bytes]
  apply Direct.middle
  · rw [ByteArray.size_append,encodeRow_size];rfl
  · rw [ByteArray.size_append,encodeRow_size,encodeRow_size];rfl

theorem header_energy (h : Header) (small : h.energy < 2^64) :
    Fp128.readBounded? (2^64) (h.bytes ++ le 8 0) 520 = some ⟨h.energy,small⟩ := by
  apply (Fp128.readBounded_iff (by decide +kernel) _ _ _).mpr
  have start : (version ++ encodeRow h.opening ++ encodeRow h.next).size = 520 := by
    rw [ByteArray.size_append,ByteArray.size_append,encodeRow_size,encodeRow_size]
    rfl
  rw [Header.bytes,ByteArray.append_assoc,le_pad h.energy small]
  exact ByteArray.extract_append_eq_right start.symm (by rw [start,le_size])

theorem header_canonical (h : Header) (valid : Valid h.a h.prev)
    (bound : h.energy ≤ maxEnergy h.a) :
    header? h.a h.prev h.bytes = some h := by
  have cap (a : Profile) : maxEnergy a < 2^64 := by cases a <;> decide +kernel
  have yes : Valid h.a h.prev ∧ h.bytes.size = headerBytes := ⟨valid,header_bytes_size h⟩
  have word := header_energy h (bound.trans_lt (cap h.a))
  simp only [header?,guard,ite_eq_left yes,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    header_opening,header_next,word,bound,and_self,ite_true]

theorem header_iff {a : Profile} {prev : Claim} {raw : ByteArray} {h : Header} :
    header? a prev raw = some h ↔
      h.prev = prev ∧ h.a = a ∧ h.energy ≤ maxEnergy a ∧ h.bytes = raw ∧ Valid a prev := by
  refine ⟨header_fields,?_⟩
  rintro ⟨rfl,rfl,bound,rfl,valid⟩
  exact header_canonical h valid bound

end Cryptix.CertiAkita.Direct.Tail
