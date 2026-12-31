import CryptixProofs.CertiAkita.V7Meter
import CryptixProofs.CertiAkita.V7PortScript

/-!
# The fixed-key comparison with an APQ2 byte processor

The original APQ2 byte processor suffices for the tagged extractor.
It does not need to materialize the v7 key or the v7 component of the
measured output. Its entire call log is strong enough. An inner
address encoding and the computational assumption on the resulting
full format remain explicit.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Port

open Meter Meter.Compile Meter.Compile.APQ2
open OuterAir OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Qrom
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

variable {sys : System5} {b : BatchBounds} {z : ℕ} (inner : Checked.Index sys b ↪ Word z)
  {s : FirstFold.Setup} {ctx : Digest64 → OuterGkr.Context} {table : Public.Resolver}
  (B : Processor) (body : B.Realizes (Public.extract s ctx table))
  (A : Strategy (Checked.Index sys b) (z+1))

def realized (body : B.Realizes (Public.extract s ctx table)) :
    Realization (format inner) frame (Combined.extractor sys b s ctx table) 100 :=
  lift inner B _ body (Public.extract_cost s ctx table)

include body in
theorem charged_cost :
    (realized inner B body).cost A = cost B A :=
  measured_cost inner B A

include body in
theorem conditional (init : Cryptix.CertiFRI.P3.Digest64)
    (permit : Public.Statement → Bool) (attempt : OutputWord (z+1) → Option Sponge.Attempt)
    (assigned : Public.Assigned permit s table)
    (prepared : Profile.prepared sys b = true) (key : FixedKey.check (Profile.capped sys) b = true)
    {ceiling : Cost} (fits : (cost B A).Fits ceiling)
    (limit : Combined.total sys b A.calls ≤ 2^64)
    (paid : Matrix.Limit (format inner) s ceiling (41/256 * Combined.share sys b A.calls)) :
    A.probability Qrom.xor (Combined.bad sys b init permit s ctx frame attempt) ≤
      Combined.share sys b A.calls ∧ Combined.share sys b A.calls ≤ 1/2^128 := by
  have price : ((realized inner B body).cost A).Fits ceiling := by
    rw [charged_cost]
    exact fits
  exact Combined.conditional (realized inner B body) A init permit attempt assigned prepared key
    price ((Combined.calls_eq (realized inner B body) A).trans_le limit) paid

end Cryptix.CertiAkita.V7.Port
