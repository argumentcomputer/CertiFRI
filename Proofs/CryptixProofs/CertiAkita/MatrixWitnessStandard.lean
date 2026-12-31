import CryptixProofs.CertiAkita.MatrixWitnessReplay

/-!
# The bounded matrix term in the original paired QROM experiment

The reduction is exact at this public pin. The matrix term is the
success probability of the measured prover followed by the given
classical script on the same oracle. No hardness or computational
budget hypothesis follows from the query bound. Applying a time-based
assumption must also charge the work after measurement.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness

open FirstFold (Setup)
open Cryptix.CertiBlake2b (Digest64)

variable {W : Type} (packet : W → ByteArray) {s : Setup}

def event (s : Setup) (z : W) (H : Hash) :=
  Success s ((extract s (packet z)).run H)

theorem event_eq (pin : Example.pin? = some s) :
    binding packet s = event packet s := by
  funext z H
  exact propext (binding_iff packet pin)

open scoped Classical

variable [Fintype W] (A : Qrom.Prover Domain Digest64 W) (Q : ℕ)

theorem probability_eq (pin : Example.pin? = some s) :
    Qrom.probability A Qrom.xor Q (binding packet s) =
      Qrom.probability A Qrom.xor Q (event packet s) := by
  rw [event_eq packet pin]

theorem standard_reduction (pin : Example.pin? = some s) :
    Qrom.probability A Qrom.xor Q (bad packet s) ≤
      Qrom.probability A Qrom.xor Q (event packet s) + 21/256 * target Q := by
  rw [← probability_eq packet A Q pin]
  exact Pinned.standard_reduction packet A Q pin

theorem standard_at_64 (pin : Example.pin? = some s) (limitQ : Q+101 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (bad packet s) ≤
      Qrom.probability A Qrom.xor Q (event packet s) + 21/2^136 := by
  rw [← probability_eq packet A Q pin]
  exact Pinned.standard_at_64 packet A Q pin limitQ

theorem standard_conditional (pin : Example.pin? = some s) (limitQ : Q+101 ≤ 2^64)
    (paid : Qrom.probability A Qrom.xor Q (event packet s) ≤ 235/256 * target Q) :
    Qrom.probability A Qrom.xor Q (bad packet s) ≤ target Q ∧ target Q ≤ 1/2^128 := by
  rw [← probability_eq packet A Q pin] at paid
  exact Pinned.standard_conditional packet A Q pin limitQ paid

end Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness
