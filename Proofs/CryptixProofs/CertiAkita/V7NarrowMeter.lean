import CryptixProofs.CertiAkita.V7Narrow

/-!
# Matrix script on the restricted-domain prover

The proof of an information bound may use the larger register. The
computational premise uses the original, smaller algorithm and the
actual byte processor. Its tagged address and the complete log are
charged at the smaller width, without exploiting an assumed gate cost
for a change of basis.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Narrow

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open OuterAir.Paired
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined
open OuterAir
open Meter (Cost Word)
open Meter.Compile.APQ2 (Processor)

variable (sys : System5) (b : BatchBounds)
  {s : FirstFold.Setup} {ctx : Checked.D → OuterGkr.Context} {table : Public.Resolver}
  (B : Processor) (body : B.Realizes (Public.extract s ctx table))
  (A : Strategy sys b)

def realization (proof : B.Realizes (Public.extract s ctx table)) :=
  Port.lift (Support.embedding sys b) B (Public.extract s ctx table) proof (Public.extract_cost s ctx table)

include body in
theorem charged : (realization sys b B body).cost A = Port.cost B A :=
  Port.measured_cost (Support.embedding sys b) B A

include body in
theorem witness_bound {cap : Cost} {ε : ℝ} (fit : (Port.cost B A).Fits cap)
    (paid : Meter.Matrix.Limit (format sys b) s cap ε) :
    Qrom.probability A.prover Qrom.xor A.calls
      (fun w H => Public.found s ctx table Port.frame w (H ∘ Sum.inl)) ≤ ε := by
  have price : ((realization sys b B body).cost A).Fits cap := by rw [charged];exact fit
  have h := Meter.Matrix.script_bound (realization sys b B body) A price paid
  simp only [Sequence.move_run] at h
  exact h

variable (init : Digest64) (permit : Public.Statement → Bool)
    (attempt : Output sys b → Option Sponge.Attempt)

theorem stable (prepared : Profile.prepared sys b = true)
    (checked : FixedKey.check (Profile.capped sys) b = true)
    (w : Output sys b) (T : Combined.Hash sys b) :
    Combined.bad sys b init permit s ctx Port.frame attempt w (expand sys b (T ∘ embedding sys b)) ↔
      Combined.bad sys b init permit s ctx Port.frame attempt w T := by
  unfold Combined.bad Combined.fails
  rw [on_outer]
  apply exists_congr
  intro a
  have hit := Support.checked_iff sys b init prepared checked a (T ∘ Sum.inr)
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr hit.symm Iff.rfl))

include body in
theorem conditional (assigned : Public.Assigned permit s table)
    (prepared : Profile.prepared sys b = true)
    (checked : FixedKey.check (Profile.capped sys) b = true)
    {cap : Cost} (fit : (Port.cost B A).Fits cap)
    (limit : Combined.total sys b A.calls ≤ 2^64)
    (paid : Meter.Matrix.Limit (format sys b) s cap (41/256 * Combined.share sys b A.calls)) :
    A.probability Qrom.xor (fun w H =>
      Combined.bad sys b init permit s ctx Port.frame attempt w (expand sys b H)) ≤
      Combined.share sys b A.calls ∧ Combined.share sys b A.calls ≤ 1/2^128 := by
  let M := Qrom.InputEmbed.simulator (embedding sys b) A.prover
  have bound := witness_bound sys b B body A fit paid
  have transported := probability_eq sys b A.prover A.calls (Combined.witness sys b s ctx table Port.frame)
    (fun _ _ => Iff.rfl)
  have small : Qrom.probability M Qrom.xor A.calls
      (Combined.witness sys b s ctx table Port.frame) ≤ 41/256 * Combined.share sys b A.calls :=
    transported.symm.trans_le bound
  have h := Combined.capped sys b init permit s ctx table Port.frame attempt M A.calls
    assigned prepared checked limit small
  exact ⟨(probability_eq sys b A.prover A.calls _
    (stable sys b init permit attempt prepared checked)).trans_le h.1,h.2⟩

theorem dynamic_cost (nc : sys.circuits.size = 62) (nw : maxWidthBound sys 5 = 1264)
    (nq : sys.fri.numQueries = 187) (arity : sys.fri.maxLogArity ≤ 4)
    (lfp : sys.fri.logFinalPolyLen = 8) (adv : Strategy sys Index.dynamicBounds) :
    Port.cost B adv =
      ⟨adv.tape.length + B.code.length + 2*B.width + 84558961904,
       2*B.width + 28461141143,adv.calls + 100⟩ := by
  have width := Support.dynamic_width sys nc nw nq arity lfp
  unfold Port.cost
  apply congrArg₂ (fun t w => Cost.mk t w (adv.calls+100)) <;> omega

end Cryptix.CertiAkita.V7.Narrow
