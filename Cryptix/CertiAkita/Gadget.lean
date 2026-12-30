import Cryptix.CertiAkita.Basic

/-!
# Akita coefficient gadgets

For the balanced base-four alphabet in §3.3, shifting every digit up by two
identifies the representable interval with the unsigned interval of the same
length. For compression (§4.5), take the unsigned bits of the canonical
representative of the negated input and negate each bit. Both constructions
emit least significant digits first and return zero beyond the chosen depth.
-/

namespace Cryptix.CertiAkita.Gadget

variable {q : Nat} [NeZero q]

/-- Evaluate the gadget row on exactly the first `n` digits. -/
def decode (b : Fin q) : Nat → (Nat → Fin q) → Fin q
  | 0, _ => 0
  | n+1, d => d 0 + b * decode b n (fun i => d (i+1))

private def geometric (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1 + b * geometric b n

private theorem four_width (n : Nat) : 4^n = 1 + 3 * geometric 4 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, ih, geometric]; omega

/-- Shift the §3.3 signed lift by Mₙ = 2 Tₙ, where Tₙ = (4ⁿ − 1)/3. -/
private def shifted (n : Nat) (x : Fin q) : Nat :=
  let t := geometric 4 n
  if x.val ≤ min t (q / 2) then x.val + 2*t else x.val + 2*t - q

omit [NeZero q] in
private theorem shifted_lt (n : Nat) (x : Fin q) (h : q ≤ 4^n) :
    shifted n x < 4^n := by
  rw [four_width] at h ⊢
  dsimp only [shifted]
  split <;> omega

/-- Apply the affine map `d ↦ a*d - c` to each digit of an unsigned number. -/
private def planes (b : Nat) (a c : Fin q) (n y i : Nat) : Fin q :=
  if i < n then a * Fin.ofNat q (y / b^i % b) - c else 0

/-- The balanced expansion of a canonical coefficient in the alphabet
`{-2, -1, 0, 1}`. Full coverage requires `q ≤ 4^n`. -/
def base4 (n : Nat) (x : Fin q) : Nat → Fin q :=
  planes 4 1 2 n (shifted n x)

/-- Negative binary compression. Full coverage requires `q ≤ 2^n`. -/
def binary (n : Nat) (x : Fin q) : Nat → Fin q :=
  planes 2 (-1) 0 n (-x).val

theorem base4_past (n : Nat) (x : Fin q) (i : Nat) (h : n ≤ i) :
    base4 n x i = 0 := by simp [base4, planes, Nat.not_lt.mpr h]

theorem binary_past (n : Nat) (x : Fin q) (i : Nat) (h : n ≤ i) :
    binary n x i = 0 := by simp [binary, planes, Nat.not_lt.mpr h]

private theorem cast_add (x y : Nat) :
    Fin.ofNat q (x + y) = Fin.ofNat q x + Fin.ofNat q y := by
  apply Fin.ext
  simp [Fin.val_add]

private theorem cast_mul (x y : Nat) :
    Fin.ofNat q (x * y) = Fin.ofNat q x * Fin.ofNat q y := by
  apply Fin.ext
  simp [Fin.val_mul]

private theorem cast_sub_modulus (y : Nat) (h : q ≤ y) :
    Fin.ofNat q (y - q) = Fin.ofNat q y := by
  calc
    _ = Fin.ofNat q (y - q + q) := by rw [cast_add, Fin.ofNat_self]; grind
    _ = Fin.ofNat q y := by rw [Nat.sub_add_cancel h]

private theorem decode_planes (b : Nat) (hb : 0 < b) (a c : Fin q) (n y : Nat)
    (h : y < b^n) :
    decode (Fin.ofNat q b) n (planes b a c n y) =
      a * Fin.ofNat q y - c * Fin.ofNat q (geometric b n) := by
  induction n generalizing y with
  | zero =>
    have hy : y = 0 := by simp at h; exact h
    rw [hy, decode, geometric, Fin.ofNat_zero]
    grind
  | succ n ih =>
    have ht : y / b < b^n := by
      rw [Nat.div_lt_iff_lt_mul hb, ← Nat.pow_succ]
      exact h
    have tail : (fun i => planes b a c (n+1) y (i+1)) = planes b a c n (y/b) := by
      funext i
      simp [planes, Nat.div_div_eq_div_mul, Nat.pow_succ']
    have hd : Fin.ofNat q (y % b) + Fin.ofNat q b * Fin.ofNat q (y/b) =
        Fin.ofNat q y := by rw [← cast_mul, ← cast_add, Nat.mod_add_div]
    rw [decode, tail, ih _ ht, geometric, cast_add, cast_mul]
    simp only [planes, Nat.zero_lt_succ, Nat.pow_zero, Nat.div_one, ite_true]
    change _ = a * Fin.ofNat q y - c * (1 + _)
    rw [← hd]
    grind

/-- Balanced decomposition is a right inverse of the base-four gadget. -/
theorem decode_base4 (n : Nat) (x : Fin q) (h : q ≤ 4^n) :
    decode 4 n (base4 n x) = x := by
  change decode (Fin.ofNat q 4) n (planes 4 1 2 n (shifted n x)) = x
  rw [decode_planes 4 (by decide) _ _ _ _ (shifted_lt n x h)]
  have hs : Fin.ofNat q (shifted n x) = x + 2 * Fin.ofNat q (geometric 4 n) := by
    have w := four_width n
    have hm : Fin.ofNat q (shifted n x) = Fin.ofNat q (x.val + 2 * geometric 4 n) := by
      dsimp only [shifted]
      split
      · rfl
      · exact cast_sub_modulus _ (by omega)
    rw [hm, cast_add, cast_mul, Fin.ofNat_val_eq_self]
    rfl
  rw [hs]
  grind

/-- Negative binary decomposition is a right inverse of the binary gadget. -/
theorem decode_binary (n : Nat) (x : Fin q) (h : q ≤ 2^n) :
    decode 2 n (binary n x) = x := by
  change decode (Fin.ofNat q 2) n (planes 2 (-1) 0 n (-x).val) = x
  rw [decode_planes 2 (by decide) _ _ _ _ (Nat.lt_of_lt_of_le (-x).isLt h),
      Fin.ofNat_val_eq_self]
  grind

theorem base4_mem (n : Nat) (x : Fin q) (i : Nat) :
    base4 n x i = -2 ∨ base4 n x i = -1 ∨ base4 n x i = 0 ∨ base4 n x i = 1 := by
  unfold base4 planes
  split
  · generalize shifted n x / 4^i = y
    have h : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    rcases h with h | h | h | h <;> rw [h] <;>
      simp only [Fin.ofNat_zero, show Fin.ofNat q 1 = 1 from rfl,
        show Fin.ofNat q 2 = 2 from rfl, show Fin.ofNat q 3 = 3 from rfl] <;> grind
  · exact .inr (.inr (.inl rfl))

theorem binary_mem (n : Nat) (x : Fin q) (i : Nat) :
    binary n x i = -1 ∨ binary n x i = 0 := by
  unfold binary planes
  split
  · generalize (-x).val / 2^i = y
    have h : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases h with h | h <;> rw [h] <;>
      simp only [Fin.ofNat_zero, show Fin.ofNat q 1 = 1 from rfl] <;> grind
  · exact .inr rfl

theorem base4_range (n : Nat) (x : Fin q) (i : Nat) :
    mapped (base4 n x i) * (mapped (base4 n x i) - 2) = 0 := by
  unfold mapped
  rcases base4_mem n x i with h | h | h | h <;> rw [h] <;> grind

theorem binary_range (n : Nat) (x : Fin q) (i : Nat) :
    mapped (binary n x i) = 0 := by
  unfold mapped
  rcases binary_mem n x i with h | h <;> rw [h] <;> grind

/-- Over a field the binary range check recovers the exact digit alphabet. -/
theorem binary_iff (noZero : ∀ a b : Fin q, a * b = 0 → a = 0 ∨ b = 0) (x : Fin q) :
    mapped x = 0 ↔ x = -1 ∨ x = 0 := by
  constructor
  · intro h
    rcases noZero x (x+1) h with hx | hx <;> grind
  · unfold mapped
    rintro (rfl | rfl) <;> grind

/-- For the base-four check the second factor pairs the digits −2 and 1. -/
theorem base4_iff (noZero : ∀ a b : Fin q, a * b = 0 → a = 0 ∨ b = 0) (x : Fin q) :
    mapped x * (mapped x - 2) = 0 ↔ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    rcases noZero _ _ h with hzero | htwo
    · have hx := (binary_iff noZero x).mp hzero
      grind
    · have hf : (x+2) * (x-1) = 0 := by unfold mapped at htwo; grind
      rcases noZero _ _ hf with hx | hx <;> grind
  · unfold mapped
    rintro (rfl | rfl | rfl | rfl) <;> grind

end Cryptix.CertiAkita.Gadget
