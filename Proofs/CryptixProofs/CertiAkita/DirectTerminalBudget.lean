import CryptixProofs.CertiAkita.DirectBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Limits of repeating the current dense direct encoding

This byte lower bound is specific to a layout. Each continuation
uses degree 1024, five signed digits per response coefficient, thirty-two
planes per image scalar and both binary paths. The terminal sends the
canonical base-field inner image and partial for every block but one,
and at least one bit per response slot. The calculation assigns no cost
to additional reduction proofs, terminal hashes or any envelope.
-/

namespace Cryptix.CertiAkita.Direct.Budget

def innerImageBytes (a : Profile) :=
  (2^(Second.variables a+2-18)-1)*1024*16

theorem immediate :
    innerImageBytes .a26 = 1032192 ∧ innerImageBytes .a27 = 1032192 ∧
    innerImageBytes .c30 = 2080768 := by decide +kernel

/-- A continuation can change the aspect ratio and insert padding. -/
inductive DenseTail : Nat → Nat → Prop
  | start (live : Nat) : DenseTail live live
  | more {live before : Nat} (prev : DenseTail live before) (m b : Nat)
      (room : before ≤ 1024*m*b) :
      DenseTail live (5*1024*m + 32*1536*b + 73728)

theorem one_step {before m b : Nat} (large : 1000000 ≤ before)
    (room : before ≤ 1024*m*b) :
    1000000 ≤ 5*1024*m + 32*1536*b + 73728 := by
  have prod : 983040 * (1024*m*b) ≤ (5*1024*m + 32*1536*b)^2 := by
    have ident : 983040 * (1024*m*b) = 4*(5*1024*m)*(32*1536*b) := by ring
    rw [ident]
    nlinarith only [sq_nonneg ((5*1024*(m:ℤ)) - (32*1536*(b:ℤ)))]
  by_contra small
  have upper := Nat.pow_le_pow_left (show 5*1024*m + 32*1536*b ≤ 926271 by omega) 2
  omega

theorem DenseTail.large {start last : Nat} (steps : DenseTail start last)
    (lower : 1000000 ≤ start) : 1000000 ≤ last := by
  induction steps with
  | start => exact lower
  | more _ _ _ room ih => exact one_step ih room

/-- The terminal has b blocks, each holding at most slots input digits.
The response uses at least slots bits. Even at degree 256, two canonical
base rings per transmitted block occupy 8192 bytes. -/
theorem terminal_bits {live b slots : Nat} (many : 1000000 ≤ live)
    (pos : 0 < b) (capacity : live ≤ slots*b) :
    8*46946 < 8*8192*(b-1)+slots := by
  by_contra small
  have cases : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  rcases cases with h|h|h|h|h|h <;> subst b <;> omega

/-- Maximum remaining slots even if all bytes after Fold 2 could go to
the terminal. Any additional transcript or encoding cost reduces room. -/
def terminalLimit : Profile → Nat
  | .a26 => 733488
  | .a27 => 731952
  | .c30 => 567912

theorem terminal_limit (a : Profile) {live b slots degree tailBytes : Nat}
    (pos : 0 < b) (capacity : live ≤ slots*b) (degree_min : 256 ≤ degree)
    (encoding : 8*(2*degree*16)*(b-1)+slots ≤ 8*tailBytes)
    (fits : subtotal a + tailBytes < 100000) :
    live ≤ terminalLimit a := by
  have min := Nat.mul_le_mul_right (b-1) (show 8*8192 ≤ 8*(2*degree*16) by omega)
  have size : 53053 ≤ subtotal a := by cases a <;> decide +kernel
  have cases : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  have ha : subtotal .a26 = 53053 := measured.1
  have hb : subtotal .a27 = 53117 := measured.2.1
  have hc : subtotal .c30 = 59952 := measured.2.2.1
  rcases cases with h|h|h|h|h|h <;> subst b <;> cases a <;>
    simp only [terminalLimit] <;> omega

theorem dense_over_cap (a : Profile) {live b slots degree tailBytes : Nat}
    (steps : DenseTail (Second.active a) live)
    (pos : 0 < b) (capacity : live ≤ slots*b) (degree_min : 256 ≤ degree)
    (encoding : 8*(2*degree*16)*(b-1)+slots ≤ 8*tailBytes) :
    100000 ≤ subtotal a + tailBytes := by
  have low : 1000000 ≤ Second.active a := by cases a <;> decide +kernel
  have required := terminal_bits (steps.large low) pos capacity
  have min := Nat.mul_le_mul_right (b-1) (show 8*8192 ≤ 8*(2*degree*16) by omega)
  have size : 53053 ≤ subtotal a := by cases a <;> decide +kernel
  omega

end Cryptix.CertiAkita.Direct.Budget
