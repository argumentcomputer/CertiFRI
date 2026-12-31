import Cryptix.CertiAkita.AirPublic

/-!
# Exact integer accounting for a composed AIR and opening verifier

All errors are in units of 2⁻⁵¹². The opening's one-answer mark rate is
specified in units of 2⁻²⁶⁸. The AIR part has an already proved numerator
of 31 in the original profile. The variant with extra work uses 5.
The checked inequality includes the final adversary unitary and
all verifier draws on both sides of the request.

This is an arithmetic check. A separate proof must connect the selected
opening program to its query and mark bounds, and bound the remaining
computational events at the stated adversary resources.
-/

namespace Cryptix.CertiAkita.OuterAir

/-- Each security theorem fixes the row arity and AIR rate index.
Only the opening contributes further queries and a separate mark rate. -/
structure AirBudget (n baseRate : Nat) where
  openingQueries : Nat
  openingRate : Nat
  deriving DecidableEq, Repr

namespace AirBudget

variable {n baseRate : Nat} (p : AirBudget n baseRate)

def verifier := queries n + p.openingQueries
def count (q : Nat) := q + 1 + p.verifier
def rate := max baseRate p.openingRate

/-- 16 N² ε + 2 V / 2⁵¹² expressed over the common denominator. -/
def information (q : Nat) :=
  16 * (p.count q)^2 * p.rate * 2^244 + 2 * p.verifier

def target (q : Nat) := (p.count q)^2 * 2^256

def remaining (q : Nat) := p.target q - p.information q

/-- The addition check rejects an overrun even when the caller requests
zero residual allowance. The caller cannot choose the AIR query count. -/
def check (q residual : Nat) : Bool :=
  decide (n ≤ 252) && decide (p.count q ≤ 2^64) &&
    decide (p.information q + residual ≤ p.target q)

theorem check_iff (q residual : Nat) :
    p.check q residual = true ↔ n ≤ 252 ∧ p.count q ≤ 2^64 ∧
      p.information q + residual ≤ p.target q := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem remaining_iff (q residual : Nat) :
    p.check q residual = true ↔ p.check q 0 = true ∧ residual ≤ p.remaining q := by
  rw [check_iff, check_iff, remaining]
  omega

/-- The existing public disclosure makes zero additional oracle queries. -/
def disclosed : AirBudget 9 31 := ⟨0,0⟩

def strengthened : AirBudget 9 5 := ⟨0,0⟩

theorem disclosure_queries : disclosed.verifier = 83 :=
  Disclosure.sizes.2.2.2

def publicLimit : Nat := 2^64 - 84

theorem disclosure_boundary :
    disclosed.count publicLimit = 2^64 ∧
    disclosed.check publicLimit (disclosed.remaining publicLimit) = true ∧
    disclosed.check publicLimit (disclosed.remaining publicLimit + 1) = false ∧
    disclosed.check (publicLimit+1) 0 = false := by decide +kernel

end AirBudget
end Cryptix.CertiAkita.OuterAir
