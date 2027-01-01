import CryptixProofs.CertiAkita.DirectTraceWire

/-!
# Exact length frames in the direct BLAKE2b address space

Recover every framed field within the ambient message bound. This
is byte-level uniqueness. It uses no assumption about hash outputs.
-/
noncomputable section
namespace Cryptix.CertiAkita.Direct.DigitCheck

open QuadField (p F K L E scalar model)
open Cryptix.CertiBlake2b (Digest64)
open Fp128 (le le_size)
open QuadProduct (encodeRow encodeRow_size)
open LinkDigest (Space blake)
open Reduction (RangeContext Stage Cursor Phase Claims)
open scoped Classical

abbrev limit := 2^20 + 380

private theorem le_fold (n x : ℕ) :
    le n x = (List.range n).foldl
      (fun b j => b.push (x >>> (8*j)).toUInt8) ByteArray.empty := by
  simp [le,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    List.range_eq_range']

private theorem byte (n x k : ℕ) (hk : k < n) :
    (le n x)[k]'(by rw [le_size]; exact hk) = (x >>> (8*k)).toUInt8 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have step : le (n+1) x = (le n x).push (x >>> (8*n)).toUInt8 := by
      rw [le_fold,List.range_succ,List.foldl_append,le_fold]
      rfl
    simp only [step,ByteArray.getElem_eq_getElem_data,ByteArray.data_push]
    by_cases before : k < n
    · rw [Array.getElem_push_lt (by simpa [le_size] using before)]
      exact ih before
    · simp [Array.getElem_push,le_size,show k = n by omega]

theorem layout_word {x y : ℕ} (hx : x < 2^32) (hy : y < 2^32)
    (same : le 8 x = le 8 y) : x = y := by
  have eq (k : ℕ) (hk : k < 8) :
      (x >>> (8*k)).toUInt8 = (y >>> (8*k)).toUInt8 := by
    rw [← byte 8 x k hk,← byte 8 y k hk]
    simp only [same]
  have a := congrArg UInt8.toNat (eq 0 (by decide))
  have b := congrArg UInt8.toNat (eq 1 (by decide))
  have c := congrArg UInt8.toNat (eq 2 (by decide))
  have d := congrArg UInt8.toNat (eq 3 (by decide))
  change (x >>> 0)%256 = (y >>> 0)%256 at a
  change (x >>> 8)%256 = (y >>> 8)%256 at b
  change (x >>> 16)%256 = (y >>> 16)%256 at c
  change (x >>> 24)%256 = (y >>> 24)%256 at d
  simp only [Nat.shiftRight_eq_div_pow] at a b c d
  omega

theorem le8_injective {x y : ℕ} (hx : x ≤ limit) (hy : y ≤ limit)
    (same : le 8 x = le 8 y) : x = y :=
  layout_word (hx.trans_lt (by decide)) (hy.trans_lt (by decide)) same

theorem frame_cons (x : ByteArray) (xs : List ByteArray) :
    framed (x::xs) = le 8 x.size ++ (x ++ framed xs) := by
  have shift (a : ByteArray) (ys : List ByteArray) :
      ys.foldl (fun b v => b ++ le 8 v.size ++ v) a = a ++ framed ys := by
    induction ys generalizing a with
    | nil => simp [framed]
    | cons y ys ih =>
      rw [List.foldl_cons,ih,show framed (y::ys) = _ from
        ih (ByteArray.empty ++ le 8 y.size ++ y)]
      simp only [ByteArray.empty_append,ByteArray.append_assoc]
  rw [framed,List.foldl_cons,shift,ByteArray.empty_append,ByteArray.append_assoc]

theorem frame_size (x : ByteArray) (xs : List ByteArray) :
    (framed (x::xs)).size = 8 + (x.size + (framed xs).size) := by
  rw [frame_cons,ByteArray.size_append,le_size,ByteArray.size_append]

theorem frame_nil : (framed []).size = 0 := rfl

theorem frame_inj {xs ys : List ByteArray} (bound : (framed xs).size ≤ limit)
    (eq : framed xs = framed ys) : xs = ys := by
  have size := congrArg ByteArray.size eq
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => rw [frame_nil,frame_size] at size;omega
  | cons x xs ih =>
    rw [frame_size] at bound size
    cases ys with
    | nil => rw [frame_nil] at size;omega
    | cons y ys =>
      rw [frame_size] at size
      rw [frame_cons,frame_cons] at eq
      have len := ByteArray.append_inj_left eq (by rw [le_size,le_size])
      rw [len,ByteArray.append_right_inj] at eq
      have head := ByteArray.append_inj_left eq (le8_injective (by omega) (by omega) len)
      rw [head,ByteArray.append_right_inj] at eq
      exact List.cons.injEq .. |>.mpr ⟨head,ih (by omega) eq (congrArg ByteArray.size eq)⟩

theorem first_part {x : ByteArray} {xs : List ByteArray} (n : x.size = 16) :
    (framed (x::xs)).extract 8 24 = x := by
  rw [frame_cons,← ByteArray.append_assoc]
  exact middle _ _ _ (le_size ..).symm (by rw [le_size,n])

end Cryptix.CertiAkita.Direct.DigitCheck
