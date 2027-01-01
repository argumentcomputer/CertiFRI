import Cryptix.CertiAkita.BookSum

/-!
# Stage 1 at the pinned direct fp128 root

The ring-switch transcript gives the column axes, then the low
coefficient axes. The digit table binds the low axes first. For
basis eight there are no intermediate product stages. The normalized
quartic starts with claim zero and ends at the range image.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.BookSum

open Fp128 (F)

/-- Match DigitRangeEqualityPoint::from_column_then_ring_challenges. -/
def point? (lowBits : Nat) (tau0 : Array F) : Option (Array F) :=
  if lowBits ≤ tau0.size then
    let split := tau0.size - lowBits
    some (tau0.extract split tau0.size ++ tau0.extract 0 split)
  else none

/-- Roots k(k+1) for k = 0,1,2,3. -/
def quartic (x : F) : F := x * (x-2) * (x-6) * (x-12)

/-- Check the equality-factored leaf when the caller already has
the equality coordinates in digit-table order. -/
def leaf8 (rounds : Nat) (tau : Array F) (bodies : Array (Array F))
    (challenges : Array F) (image : F) : Bool :=
  verify rounds 4 0 (some tau) bodies challenges (quartic image)

/-- Check the basis-eight Stage 1 directly from the tau0 vector. -/
def root (rounds lowBits : Nat) (tau0 : Array F) (bodies : Array (Array F))
    (challenges : Array F) (image : F) : Bool :=
  match point? lowBits tau0 with
  | none => false
  | some tau => leaf8 rounds tau bodies challenges image

end Cryptix.CertiAkita.BookSum
