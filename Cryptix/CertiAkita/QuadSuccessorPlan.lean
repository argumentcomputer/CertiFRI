import Cryptix.CertiAkita.QuadSuccessorCommit
import Cryptix.CertiAkita.QuadSetup

/-!
# Range schedule admission for an unsliced first successor

Compare §6.1's five common alphabets with the measured i16 candidate.
The original A row keeps its eight source planes (§4.6). Only the
carried z, e and t planes change. These are encoding sizes, without
a security estimate, wire identifier or parser for a new profile.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadSuccessor.Plan

open QuadField (p)
open QuadRoot (Profile)

inductive Alphabet where
  | b4 | b8 | b16 | b32 | b64
  deriving Repr, DecidableEq

def base : Alphabet → Nat
  | .b4 => 4
  | .b8 => 8
  | .b16 => 16
  | .b32 => 32
  | .b64 => 64

def planes : Alphabet → Nat
  | .b4 => 64
  | .b8 => 43
  | .b16 => 32
  | .b32 => 26
  | .b64 => 22

def limbs (a : Profile) : Alphabet → Nat
  | .b4 => 17
  | .b8 => match a with | .nv30 => 11 | .nv32 => 12
  | .b16 => 9
  | .b32 => 7
  | .b64 => 6

def variables (a : Profile) (r : Alphabet) : Nat :=
  dimension a + match r with | .b4 | .b8 => 2 | _ => 1

def length (a : Profile) (z image : Nat) : Nat :=
  8*a.width*z*1024 + (2+4)*a.width*image*256 + 73728

def required (a : Profile) (image : Nat) : Nat :=
  max a.capacity (4*a.width*image*256)

/-- The positive endpoint limits a balanced signed representation. -/
def positive (b n : Nat) : Nat := (b/2-1) * ((b^n-1)/(b-1))

theorem measured (a : Profile) :
    length a 3 8 = active a ∧ required a 8 = a.capacity ∧
    a.width*64*32768 ≤ positive 65536 3 ∧ p ≤ 65536^8 ∧
    (∀ r, base r ≠ 65536) := by
  cases a <;> refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,fun r => ?_⟩ <;> cases r <;> decide +kernel

/-- Both digit counts are tight for the full field and the certified
honest height, even at the positive endpoint. -/
theorem counts (a : Profile) (r : Alphabet) :
    let b := base r
    let z := limbs a r
    let t := planes r
    positive b (z-1) < a.width*64*32768 ∧ a.width*64*32768 ≤ positive b z ∧
    b^(t-1) < p ∧ p ≤ b^t ∧
    2^(variables a r - 1) < length a z t ∧ length a z t ≤ 2^variables a r ∧
    length a (limbs a .b64) (planes .b64) ≤ length a z t ∧
    required a (planes .b64) ≤ required a t := by
  cases a <;> cases r <;> decide +kernel

/-- This holds even when the carried bases are chosen separately.
Only the bound for the B image and full field coverage are needed. -/
theorem too_large (a : Profile) {b t : Nat} (small : b ≤ 64) (covers : p ≤ b^t) :
    QuadSetup.capacity < required a t := by
  have need : 22 ≤ t := by
    apply Nat.le_of_not_lt
    intro h
    have le := Nat.le_trans (Nat.pow_le_pow_left small t)
      (Nat.pow_le_pow_right (by decide : 0 < 64) (show t ≤ 21 by omega))
    exact Nat.not_le_of_gt (show 64^21 < p by decide +kernel) (Nat.le_trans covers le)
  have lower : QuadSetup.capacity < 4*a.width*22*256 := by cases a <;> decide +kernel
  exact Nat.lt_of_lt_of_le lower (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ need)) (Nat.le_max_right _ _))

theorem rejected (a : Profile) (r : Alphabet) :
    QuadSetup.derive? (required a (planes r)) = none := by
  have bad := too_large a (show base r ≤ 64 by cases r <;> decide)
    (counts a r).2.2.2.1
  rw [QuadSetup.derive?,QuadSetup.deriveWith?,ite_eq_right (by omega)]

end Cryptix.CertiAkita.QuadSuccessor.Plan
