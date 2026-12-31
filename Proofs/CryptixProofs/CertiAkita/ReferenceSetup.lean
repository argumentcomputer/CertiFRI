import CryptixProofs.CertiAkita.TerminalBinding
import Mathlib.Tactic.Primality

/-!
# A separating terminal row for the restricted reference experiment

The fixed row maps a pair of ring elements to the first plus five
times the second. The terminal cap forces each doubled coefficient
into the balanced interval from −2 to 2. On this interval the two
digits are uniquely determined by their base-five combination.
This proof only applies to the explicit reference parameters below.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged.Example

abbrev modulus := 131071

def params : Params modulus :=
  ⟨fun i => if i = 0 then 1 else if i = 2 then 5 else 0, 1, 9, 17, 1⟩

theorem prime : Nat.Prime modulus := by
  unfold modulus
  primality

open FoldExtract (Small Sign)
open Terminal (magnitude)

section Arithmetic

variable {q : ℕ} [NeZero q]

private theorem mag_neg (x : Fin q) : magnitude (-x) = magnitude x := by
  unfold magnitude
  rw [Fin.val_neg]
  split
  · subst x
    simp
  · omega

/-- The four deltas only change order and signs after doubling. -/
private theorem doubled_small (s : Sign) (z : R q) (h : Small 2 (Sign.delta q s * z)) :
    Small 2 (z+z) := by
  have rotate : Sign.delta q s * z =
      match s with
      | .one => ⟨-(z.re+z.re), -(z.im+z.im)⟩
      | .negOne => z+z
      | .x => ⟨z.im+z.im, -(z.re+z.re)⟩
      | .negX => ⟨-(z.im+z.im), z.re+z.re⟩ := by
    cases s <;> apply R.ext <;> simp [Sign.delta, Sign.flip, Sign.val] <;> grind only
  rw [rotate] at h
  cases s <;> simp only [FoldExtract.Small, R.add_re, R.add_im, mag_neg] at h ⊢ <;>
    first | exact h | exact ⟨h.2,h.1⟩

private theorem cancel_double (half x y : Fin q) (hh : half + half = 1)
    (h : x+x = y+y) : x = y := by
  calc
    x = (half+half)*x := by rw [hh]; grind only
    _ = half*(x+x) := by grind only
    _ = half*(y+y) := by rw [h]
    _ = (half+half)*y := by grind only
    _ = y := by rw [hh]; grind only

private theorem shift_eq (x y u v : Fin q) (h : x + 5*y = u + 5*v) :
    (x+x+2) + 5*(y+y+2) = (u+u+2) + 5*(v+v+2) := by
  calc
    _ = (x+5*y) + (x+5*y) + 12 := by grind only
    _ = (u+5*v) + (u+5*v) + 12 := by rw [h]
    _ = _ := by grind only

end Arithmetic

private theorem shifted_digit (x : Fin modulus) (h : magnitude x ≤ 2) :
    (x+2).val ≤ 4 := by
  change min x.val (131071 - x.val) ≤ 2 at h
  change (x.val + 2) % 131071 ≤ 4
  have upper : x.val < 131071 := x.isLt
  by_cases lt : x.val + 2 < 131071
  · rw [Nat.mod_eq_of_lt lt]
    omega
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt lt), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem no_wrap {x y : Fin modulus} (hx : x.val ≤ 4) (hy : y.val ≤ 4) :
    (x + 5*y).val = x.val + 5*y.val := by
  change (x.val + (5*y.val) % 131071) % 131071 = x.val + 5*y.val
  rw [Nat.mod_eq_of_lt (show 5*y.val < 131071 by omega), Nat.mod_eq_of_lt (by omega)]

private theorem cancel_shift {x y : Fin modulus} (h : (x+x+2).val = (y+y+2).val) : x = y := by
  apply cancel_double 65536 x y (by decide)
  have h' := Fin.ext h
  grind only

private theorem base_five {a b c d : ℕ} (ha : a ≤ 4) (hc : c ≤ 4)
    (h : a + 5*b = c + 5*d) : a = c ∧ b = d := by
  omega

private theorem separate_digits {x y u v : Fin modulus}
    (hx : magnitude (x+x) ≤ 2) (hy : magnitude (y+y) ≤ 2)
    (hu : magnitude (u+u) ≤ 2) (hv : magnitude (v+v) ≤ 2)
    (h : x + 5*y = u + 5*v) : x = u ∧ y = v := by
  have ax := shifted_digit _ hx
  have ay := shifted_digit _ hy
  have au := shifted_digit _ hu
  have av := shifted_digit _ hv
  have digits := congrArg Fin.val (shift_eq _ _ _ _ h)
  rw [no_wrap ax ay, no_wrap au av] at digits
  have ⟨lo, hi⟩ := base_five ax au digits
  exact ⟨cancel_shift lo, cancel_shift hi⟩

private theorem small_pair {b : TerminalExtract.Response modulus} (h : scaled params b) :
    Small 2 (b.1+b.1) ∧ Small 2 (b.2+b.2) := by
  obtain ⟨s, _, _, h₁, h₂⟩ := h
  exact ⟨doubled_small s _ h₁, doubled_small s _ h₂⟩

private theorem image_eq (x y : R modulus) :
    Terminal.image params.setup x y = ⟨x.re + 5*y.re, x.im + 5*y.im⟩ := by
  have e₀ : R.pair params.setup 0 = ⟨1,0⟩ := rfl
  have e₁ : R.pair params.setup 1 = ⟨5,0⟩ := rfl
  rw [Terminal.image, e₀, e₁]
  apply R.ext <;> simp only [R.add_re, R.add_im, R.mul_re, R.mul_im] <;> grind only

/-- For the fixed row and cap, no image vector admits two different
terminal tables satisfying the scaled checked opening relation. -/
theorem unique_images (I : Rows params) : ¬ ambiguous params I := by
  intro h
  obtain ⟨_, b, c, ne, eq, _, sb, sc⟩ := ambiguous_blocks params I h
  have ⟨hb, hb'⟩ := small_pair sb
  have ⟨hc, hc'⟩ := small_pair sc
  rw [image_eq, image_eq] at eq
  have ⟨hr, hr'⟩ := separate_digits hb.1 hb'.1 hc.1 hc'.1 (congrArg R.re eq)
  have ⟨hi, hi'⟩ := separate_digits hb.2 hb'.2 hc.2 hc'.2 (congrArg R.im eq)
  exact ne (Prod.ext (R.ext hr hi) (R.ext hr' hi'))

end Cryptix.CertiAkita.OracleReplay.Tagged.Example
