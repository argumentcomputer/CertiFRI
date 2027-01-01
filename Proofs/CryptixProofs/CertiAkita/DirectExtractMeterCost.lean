import CryptixProofs.CertiAkita.DirectExtractMeterTrial

/-!
# Instruction-set budgets for a single programmed trial

This meter extends the addressed two-level gate convention of
Meter.Circuit with mixed-polarity Toffoli and bitwise controlled
XOR. All ordinary calls cost one tick. The observed-address fetch
uses a copied classical address, a clear answer word and one query.

The slot and fresh digest are externally sampled. This budget covers
the prover, query measurement, answer replacement and classical
output selection. It does not charge the predicate on the measured
output, challenge generation or the post-trial witness algorithm.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractMeter

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Cost Word)
open LinkDigest (Space)
open TraceLine (Hash)
open scoped Classical

open Qrom.Reprogram (Slot)

variable {W : Type} [Fintype W]

/-- The readout convention is chosen before the adversary. A semantic
function on the measured work word alone is not a cost witness. -/
structure Reader (W : Type) [Fintype W] where
  width : ℕ
  work : W ↪ Word (Meter.bits W)
  input : Fin (Meter.bits W) ↪ Fin width
  output : Fin keyWidth ↪ Fin width
  code : List (Meter.BitOp width)
  key : W → Space
  implemented : ∀ w, Meter.BitOp.run code (Meter.load input (work w) (fun _ => false)) ∘ output =
    encode (key w)

def Reader.read (R : Reader W) (w : W) :=
  Meter.BitOp.run R.code (Meter.load R.input (R.work w) (fun _ => false)) ∘ R.output

theorem Reader.correct (R : Reader W) (w : W) (x : Space) :
    R.read w = encode x ↔ R.key w = x := by
  rw [read,R.implemented]
  exact encode_injective.eq_iff

def Reader.time (R : Reader W) :=
  R.width + Meter.bits W + R.code.length + keyWidth

/-- Input and live widths. During a slot, the quantum key, answer and
work are live alongside the measured key, fetch port, fresh digest and
comparison ladder. The result stage holds the measured key and work,
one copy of the reader's whole memory and a ladder for final equality. -/
def wires (R : Reader W) :=
  max ((keyWidth + 512 + Meter.bits W) + keyWidth + (keyWidth + 512) + 512 + (keyWidth+1))
      (keyWidth + Meter.bits W + R.width + (keyWidth+1))

def setup (R : Reader W) :=
  (keyWidth + 512 + Meter.bits W) + (keyWidth+1) +
    keyWidth + (keyWidth + 512 + 1 + 512) + 512 + Meter.bits W + R.time +
    (keyWidth+1) + (2*keyWidth+1)

variable (R : Reader W) (A : Strategy W) (z : Slot A.calls)

/-- A conservative one-query fetch is reserved even at output. -/
def charged : Cost :=
  let prefixOps := initialTape A z
  let tail := (responseTape A z).forwardCost keyWidth
  ⟨setup R + prefixOps.length + tail.time,wires R,
    1 + Step.calls prefixOps + tail.calls⟩

def reserve : Cost :=
  ⟨setup R + A.tape.length + A.calls * (2*keyWidth + 2*512),wires R,1+A.calls⟩

theorem time_exact :
    (charged R A z).time = setup R + A.tape.length +
      Step.calls (responseTape A z).fresh * (2*keyWidth + 2*512) := by
  simp only [charged,Continuation.forwardCost,timing,← length_split A z, Nat.add_assoc]

theorem query_exact_cost : (charged R A z).calls = 1 + A.calls := by
  simp only [charged,Continuation.forwardCost,← Nat.add_assoc]
  have c := calls_split A z
  omega

theorem fits : (charged R A z).Fits (reserve R A) := by
  have count := calls_split A z
  have small : Step.calls (responseTape A z).fresh ≤ A.calls := by omega
  refine ⟨?_,le_rfl,(query_exact_cost R A z).le⟩
  rw [time_exact]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ small)

/-- Reservation for the prover component of two forward/backward
continuations at the same measured address. No response projector
or verifier tape is hidden in this cost. -/
def both : Cost :=
  let prefixOps := initialTape A z
  let s := responseTape A z
  let twice := (s.forwardCost keyWidth).seq (s.undoCost keyWidth)
  ⟨setup R + prefixOps.length + (twice.seq twice).time,wires R,
    1 + Step.calls prefixOps + (twice.seq twice).calls⟩

theorem both_calls :
    (both R A z).calls + 3 * Step.calls (initialTape A z) = 1 + 4 * A.calls := by
  have c := calls_split A z
  simp only [both,Cost.seq,Continuation.same_cost,Continuation.forwardCost]
  omega

theorem both_time :
    (both R A z).time + 3 * (initialTape A z).length =
      setup R + 4 * (A.tape.length +
        Step.calls (responseTape A z).fresh * (2*keyWidth + 2*512)) := by
  have add (s p r f k : ℕ) :
      s+p+((r+(f+k)+(r+(f+k)))+(r+(f+k)+(r+(f+k))))+3*p = s+4*(p+r+f+k) := by omega
  rw [← length_split A z]
  simp only [both,Cost.seq,Continuation.same_cost,Continuation.forwardCost,timing]
  exact add (setup R) _ _ _ _

end Cryptix.CertiAkita.Direct.ExtractMeter
