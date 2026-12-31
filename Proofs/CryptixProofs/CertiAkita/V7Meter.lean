import CryptixProofs.CertiAkita.V7Tagged
import CryptixProofs.CertiAkita.PairedPublicMeter

/-!
# Metering the signed discrepancy in the combined oracle experiment

The oracle domain in the computational premise is the whole tagged
domain. Both the prover and the matrix postprocessor use that domain.
Only the outer tag occurs on the extractor's own query tape. The
verifier's v7 budget is charged separately in the information term.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Combined

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Qrom
open OuterAir OuterAir.Paired OuterGkr
open FirstFold (Setup)
open Pinned.MatrixWitness (Witness Success)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Word Circuit Cost Format Realization)
open scoped Classical Cryptix.CertiAkita.V7.Sponge

variable (sys : System5) (b : BatchBounds)
  (s : Setup) (ctx : Digest64 → Context) (table : Public.Resolver)

def extractor (bs : ByteArray) : Sequence.Comp (Domain sys b) (Option Witness) :=
  Sequence.move Sum.inl (Public.extract s ctx table bs)

theorem extractor_cost (bs : ByteArray) :
    (extractor sys b s ctx table bs).QueryBound 100 :=
  Sequence.move_cost _ _ (Public.extract_cost ..)

theorem extractor_eq (bs : ByteArray) (H : Hash sys b) :
    (extractor sys b s ctx table bs).run H =
      (Public.extract s ctx table bs).run (H ∘ Sum.inl) := Sequence.move_run ..

variable {sys b s ctx table} {n : ℕ}
  {port : Format (Domain sys b) Digest64 (Word n) (Option Witness)}
  {packet : Word n → ByteArray}
  (M : Realization port packet (extractor sys b s ctx table) 100)
  (A : Circuit (Domain sys b) Digest64 (Word n))

theorem measured :
    A.probability Qrom.xor (M.plan.success (Success s)) =
      A.probability Qrom.xor (witness sys b s ctx table packet) := by
  refine (M.probability_eq A Qrom.xor (Success s)).trans ?_
  simp only [extractor_eq]
  rfl

theorem calls_eq :
    (M.cost A).calls + Checked.usage sys b + 1 = total sys b A.calls := by
  rw [M.cost_calls,total,checks]
  omega

theorem script_limit {cap : Cost} {ε : ℝ} (fits : (M.cost A).Fits cap)
    (paid : Meter.Matrix.Limit port s cap ε) :
    Qrom.probability A.prover Qrom.xor A.calls (witness sys b s ctx table packet) ≤ ε := by
  change A.probability Qrom.xor _ ≤ _
  rw [← measured M A]
  exact paid A M.plan (Meter.Matrix.within M A fits)

variable (init : Cryptix.CertiFRI.P3.Digest64) (permit : Public.Statement → Bool)
  (attempt : Word n → Option Sponge.Attempt)

theorem conditional (assigned : Public.Assigned permit s table)
    (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true)
    {cap : Cost} (fits : (M.cost A).Fits cap)
    (limit : (M.cost A).calls + Checked.usage sys b + 1 ≤ 2^64)
    (paid : Meter.Matrix.Limit port s cap (41/256 * share sys b A.calls)) :
    A.probability Qrom.xor (bad sys b init permit s ctx packet attempt) ≤
      share sys b A.calls ∧ share sys b A.calls ≤ 1/2^128 := by
  rw [calls_eq] at limit
  exact capped sys b init permit s ctx table packet attempt A.prover A.calls
    assigned prepared key limit (script_limit M A fits paid)

end Cryptix.CertiAkita.V7.Combined
