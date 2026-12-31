import CheckV7KeyTest
import CryptixProofs.CertiAkita.V7Budget

/-!
# Pinned v7 round bounds on the Ix two-circuit fixture

The positive theorem uses Ix's actual key decoder and sample key.
The batch numbers below are supplied to the numerical checker. No
claim about coverage of a batch, production key pins, row schedules
or the PCS soundness conditions is made.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.V7Key

open Ix.Cert.MultiStark Ix.Cert.MultiStark.V7PureVerifier
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiAkita.V7

/-- One shard, one claim, zero messages, maximum item length eighteen,
2^30 total trace rows and 2^29 lookup rows. -/
def fixtureBounds : BatchBounds := ⟨1,1,0,18,2^30,2^29⟩

theorem checked_budget :
    ∃ k, decodeV7Key StarkKey.sampleValidV7FullVk = some k ∧
      Facts StarkKey.sampleValidV7FullVk k ∧
      Budget.check k.sys fixtureBounds = true ∧ Budget.Valid k.sys fixtureBounds.toBounds ∧
      ∀ i, Cryptix.CertiFRI.Exec.Stark.roundErrP GoldilocksExt5.starkModel k.sys
        fixtureBounds.toBounds 10 ((3/4 : ℝ) / 2^261) i ≤ (3/4 : ℝ) / 2^261 := by
  have h : (decodeV7Key StarkKey.sampleValidV7FullVk).any
      (fun k => Budget.check k.sys fixtureBounds) = true := by decide +kernel
  obtain ⟨k,read,yes⟩ := (Option.any_eq_true ..).mp h
  exact ⟨k,read,decoded read,yes,Budget.valid yes,Budget.round yes⟩

private def budget_controls : IO Unit := do
  let vk := StarkKey.sampleValidV7FullVk
  let some k := decodeV7Key vk | throw (IO.userError "fixture key rejected")
  let sys := k.sys
  let B := fixtureBounds
  unless sys.circuits.size == 2 && sys.maxLogDegree == 29 && sys.fri.logBlowup == 3 &&
      Admissible.constraintBound sys 5 == 6 && Admissible.zetaBound sys == 2147483648 &&
      Admissible.cosetBound sys == 68719476736 && Admissible.rowItemBound B == 536870913 &&
      Admissible.lenBound sys B == 18 && Budget.check sys B do
    throw (IO.userError "unexpected two-circuit round budget")
  if Budget.check sys {B with rows := 2^62} ||
      Budget.check sys {B with lookupRows := 2^62} ||
      Budget.check sys {B with len := 2^62} ||
      Budget.check {sys with maxLogDegree := 2^50} B ||
      Budget.check {sys with fri := {sys.fri with logBlowup := 2^50}} B then
    throw (IO.userError "oversized numerical budget accepted")
  let wide := (vk.set! 70 4).set! 78 142
  let ep := (wide.set! 76 3).set! 78 136
  for bytes in [wide,ep] do
    let some other := decodeV7Key bytes | throw (IO.userError "valid wide key rejected")
    unless Budget.check other.sys B do throw (IO.userError "wide fixture round budget")

run_cmd budget_controls

end Ix.Cert.Akita.V7Key
