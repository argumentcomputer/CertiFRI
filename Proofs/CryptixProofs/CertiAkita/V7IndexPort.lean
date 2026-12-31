import CryptixProofs.CertiAkita.V7IndexWidth
import CryptixProofs.CertiAkita.V7PortBound

/-!
# Charging the concrete finite v7 address in the two-domain game

The tagged port fixes all address bits, including the lane and the
extra bit separating APQ2 from the inner domain. Each of the hundred
reserved queries pays the full address width in the ordered log.
The time and width formulas still depend on the actual prover and
processor. The computational bound is an explicit premise.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Index

open Meter (Word Cost logWidth ioTicks)
open Meter.Compile.APQ2 (Processor)
open OuterAir OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Exec.Stark (maxWidthBound)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

variable (sys : System5) (b : BatchBounds)

abbrev format := Port.format (embedding sys b)
abbrev Strategy := Port.Strategy (Checked.Index sys b) (width sys b + 1)

theorem lengths :
    (format sys b).keyWidth = 162333 + (width sys b + 1) ∧
    logWidth (format sys b).keyWidth Digest64 = 162846 + (width sys b + 1) ∧
    ioTicks (format sys b).keyWidth Digest64 = 325691 + 2*(width sys b + 1) ∧
    (format sys b).result.width = 532483 :=
  Port.lengths (embedding sys b)

variable {s : FirstFold.Setup} {ctx : Digest64 → OuterGkr.Context} {table : Public.Resolver}
    (B : Processor) (body : B.Realizes (Public.extract s ctx table)) (A : Strategy sys b)

theorem charged_cost :
    (Port.realized (embedding sys b) B body).cost A = Port.cost B A :=
  Port.charged_cost (embedding sys b) B body A

include body in
theorem conditional (init : Cryptix.CertiFRI.P3.Digest64)
    (permit : Public.Statement → Bool)
    (attempt : Port.OutputWord (width sys b + 1) → Option Sponge.Attempt)
    (assigned : Public.Assigned permit s table)
    (prepared : Profile.prepared sys b = true) (key : FixedKey.check (Profile.capped sys) b = true)
    {ceiling : Cost} (fits : (Port.cost B A).Fits ceiling)
    (limit : Combined.total sys b A.calls ≤ 2^64)
    (paid : Meter.Matrix.Limit (format sys b) s ceiling (41/256 * Combined.share sys b A.calls)) :
    A.probability Qrom.xor (Combined.bad sys b init permit s ctx Port.frame attempt) ≤
      Combined.share sys b A.calls ∧ Combined.share sys b A.calls ≤ 1/2^128 :=
  Port.conditional (embedding sys b) B body A init permit attempt assigned prepared key
    fits limit paid

section Dynamic

variable (nc : sys.circuits.size = 62) (nw : maxWidthBound sys 5 = 1264)
    (nq : sys.fri.numQueries = 187) (arity : sys.fri.maxLogArity ≤ 4)
    (lfp : sys.fri.logFinalPolyLen = 8)

include nc nw nq arity lfp

theorem dynamic_port :
    width sys dynamicBounds + 1 = 443575871 ∧
    (format sys dynamicBounds).keyWidth = 443738204 ∧
    logWidth (format sys dynamicBounds).keyWidth Digest64 = 443738717 ∧
    ioTicks (format sys dynamicBounds).keyWidth Digest64 = 887477433 ∧
    (format sys dynamicBounds).result.width = 532483 ∧
    Meter.bits (Port.OutputWord (width sys dynamicBounds + 1)) = 444475862 := by
  obtain ⟨key,log,io,result⟩ := lengths sys dynamicBounds
  unfold Port.OutputWord
  rw [log,io,key,result,Meter.Matrix.word_width,
    dynamic_width sys nc nw nq arity lfp]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem dynamic_cost (P : Processor) (adv : Strategy sys dynamicBounds) :
    Port.cost P adv =
      ⟨adv.tape.length + P.code.length + 2*P.width + 135789165500,
        2*P.width + 45705294641,adv.calls + 100⟩ := by
  have exactWidth := dynamic_width sys nc nw nq arity lfp
  unfold Port.cost
  apply congrArg₂ (fun time width => Cost.mk time width (adv.calls+100)) <;> omega

end Dynamic

end Cryptix.CertiAkita.V7.Index
