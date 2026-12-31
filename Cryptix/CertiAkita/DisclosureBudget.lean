import Cryptix.CertiAkita.AirExample
import Cryptix.CertiAkita.AirBudget
import Cryptix.CertiAkita.CommitBindingEvidence

/-!
# Budget and reference pin for the disclosed AIR verifier

The arithmetic check is independent of the evidence checks. In particular,
a proposed zero allowance is not a proof that a layer never fails.
Neither the allowances nor the reference table are read from proof bytes.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128
open Fp128.CommitBinding (Stage)

namespace Disclosure

/-- Absolute probability allowances at the chosen query count, in
units of 2⁻⁵¹². Each slot covers the whole stage under the shared setup. -/
structure Limits where
  a : Nat
  b : Nat
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

def Limits.atStage (l : Limits) : Stage → Nat
  | .a => l.a
  | .b => l.b
  | .first => l.first
  | .last => l.last

def Limits.total (l : Limits) := l.a + l.b + l.first + l.last

def Limits.fits (l : Limits) (Q : Nat) :=
  AirBudget.disclosed.check Q l.total

/-- Explicit, deterministic recovery from the checked disclosure. -/
def recover? (b : ByteArray) : Option Grid :=
  if b.size = frameSize then decode? (openingBytes b) else none

theorem recover_iff (b : ByteArray) (g : Grid) :
    recover? b = some g ↔ b.size = frameSize ∧ Small g ∧ encode g = openingBytes b := by
  rw [recover?, ← decode_iff]
  by_cases h : b.size = frameSize
  · rw [ite_eq_left h, and_iff_right h]
  · rw [ite_eq_right h]
    exact ⟨fun e => (by cases e), fun e => False.elim (h e.1)⟩

end Disclosure

namespace Example

private theorem validated {T : Type} (p : Option T) (f : T → Bool) (s : T) :
    (p.bind fun a => if f a then some a else none) = some s ↔ p = some s ∧ f s = true := by
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨a,ha,h⟩
    split at h
    · cases h
      exact ⟨ha,by assumption⟩
    · contradiction
  · rintro ⟨hs,h⟩
    exact ⟨s,hs,ite_eq_left h⟩

/-- Recompute the reference commitment once under exactly the setup
used in the existing byte verifier. -/
def pin? : Option Disclosure.Setup :=
  (setup? seed).bind fun s =>
    if Disclosure.same (commit s (grid rows)) commitment then some s else none

theorem pin_iff (s : Disclosure.Setup) :
    pin? = some s ↔ setup? seed = some s ∧ commit s (grid rows) = commitment := by
  rw [pin?, validated (setup? seed) (fun t => Disclosure.same (commit t (grid rows)) commitment),
    Disclosure.same_iff]

def budgetOK (Q : Nat) (l : Disclosure.Limits) : Bool :=
  l.fits Q && pin?.isSome

theorem budgetOK_iff (Q : Nat) (l : Disclosure.Limits) :
    budgetOK Q l = true ↔ l.fits Q = true ∧
      ∃ s, setup? seed = some s ∧ commit s (grid rows) = commitment := by
  simp only [budgetOK, Bool.and_eq_true, Option.isSome_iff_exists, pin_iff]

end Example
end Cryptix.CertiAkita.OuterAir
