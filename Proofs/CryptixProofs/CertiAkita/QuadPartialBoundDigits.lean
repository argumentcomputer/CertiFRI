import CryptixProofs.CertiAkita.QuadPartialBound

/-!
# Three balanced planes for each honest response coefficient

The three-plane gadget covers a strict subset of p275. We check
the shifted integer interval at both signed endpoints and prove
exact integer recomposition before reducing into the field.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPartial

open Cryptix.CertiBlake2b (Digest64)
open QuadRoot (Profile)
open QuadField (p F K scalar)

private abbrev span3 : ℕ := 1 + 65536 + 65536^2
private abbrev offset3 : ℕ := 32768 * span3

private def shift3 (x : K) : ℕ :=
  if x.val ≤ min (32767*span3) (p/2) then x.val+offset3 else x.val+offset3-p

def shortDigit (x : K) (i : Fin 3) : F :=
  Gadget.balanced 32768 3 (show F from x) i.val

def shortInt (x : K) (i : Fin 3) : ℤ :=
  ((shift3 x / 65536^i.val % 65536 : ℕ) : ℤ) - 32768

private theorem digit_formula (x : K) (i : Fin 3) :
    shortDigit x i =
      if i.val < 3 then (1 : F) * Fin.ofNat p (shift3 x / 65536^i.val % 65536) -
        Fin.ofNat p 32768 else 0 := rfl

theorem short_cast (x : K) (i : Fin 3) :
    (shortInt x i : K) = scalar (shortDigit x i) := by
  rw [shortInt,digit_formula,ite_eq_left i.isLt,Fin.one_mul,QuadField.scalar_sub,
    QuadField.scalar_nat,QuadField.scalar_nat,Int.cast_sub,Int.cast_natCast,
    Int.cast_ofNat,Nat.cast_ofNat]

theorem short_bound (x : K) (i : Fin 3) :
    -32768 ≤ shortInt x i ∧ shortInt x i ≤ 32767 := by
  unfold shortInt
  omega

theorem short_centered (x : K) (i : Fin 3) :
    (scalar (shortDigit x i)).valMinAbs = shortInt x i := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  have bounds := short_bound x i
  have wide : (65536 : ℤ) < (p : ℤ) := by decide +kernel
  exact ⟨(short_cast x i).symm,by constructor <;> omega⟩

private theorem shift_spec (x : K) (small : x.valMinAbs.natAbs ≤ 2^32) :
    shift3 x < 65536^3 ∧ (shift3 x : ℤ) = x.valMinAbs + offset3 := by
  have live := x.val_lt
  rw [ZMod.valMinAbs_def_pos] at small ⊢
  unfold shift3
  have lo : 2^32 ≤ offset3 := by decide +kernel
  have hi : 2^32 + offset3 < 65536^3 := by decide +kernel
  have pivot : 2^32 ≤ 32767*span3 ∧ 2^32 < p/2 := by decide +kernel
  split_ifs at * <;> omega

private theorem radix3 (n : ℕ) (fit : n < 65536^3) :
    (∑ i : Fin 3, (65536 : ℤ)^i.val *
      (((n / 65536^i.val % 65536 : ℕ) : ℤ) - 32768)) = (n : ℤ) - offset3 := by
  rw [Fin.sum_univ_three]
  change 1 * (((n / 1 % 65536 : ℕ) : ℤ)-32768) +
    65536 * (((n / 65536 % 65536 : ℕ) : ℤ)-32768) +
    4294967296 * (((n / 4294967296 % 65536 : ℕ) : ℤ)-32768) =
      (n : ℤ) - (32768*(1+65536+4294967296) : ℕ)
  omega

theorem short_integer (x : K) (small : x.valMinAbs.natAbs ≤ 2^32) :
    (∑ i : Fin 3, (65536 : ℤ)^i.val * shortInt x i) = x.valMinAbs := by
  obtain ⟨fit,eq⟩ := shift_spec x small
  exact (radix3 _ fit).trans (by rw [eq,add_sub_cancel_right])

theorem short_recompose (x : K) (small : x.valMinAbs.natAbs ≤ 2^32) :
    (∑ i : Fin 3, (65536 : K)^i.val * scalar (shortDigit x i)) = x := by
  have eq := congrArg (fun z : ℤ => (z : K)) (short_integer x small)
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    short_cast,ZMod.coe_valMinAbs] using eq

theorem draw_recompose (a : Profile) (cells : Array F) (d : Fin a.width → Digest64)
    (j : Fin (8*a.width)) (k : Fin 1024) :
    (∑ i : Fin 3, (65536 : K)^i.val *
      scalar (shortDigit (Z a cells (draws a d) j k) i)) =
    Z a cells (draws a d) j k :=
  short_recompose _ (Z_small a cells _ (draws_valid a d) j k)

end Cryptix.CertiAkita.QuadPartial
