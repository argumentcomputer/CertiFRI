import CryptixProofs.CertiAkita.DirectForkBudgetCache

/-!
# Reversible correction on the physical XOR tape

The cached old digest and a classical replacement specify the
correction. Each simulated query performs one physical call and
returns the address-comparison scratch to its initial state.
The time bound for the tape excludes classical controller work.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail.Budget

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (xor)
open ExtractMeter (Strategy keyWidth refreshTicks Refresh)
open Meter (Step Cost)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace trace_bind trace_length_le)
open Shallow.ShellAdvantage.Shared (count)
open scoped Classical

open Cryptix.CertiFRI.Qrom (QState IsUnitary)

variable {a : Profile} (H : Hash) (d : Digest64) (i : Index a) (y : Digest64)

theorem clean (x : Space) (z : Digest64) :
    ExtractMeter.query H (correction H d i y) x z =
      (xor (replace H d i y x) z,ExtractMeter.Compare.blank keyWidth) := by
  rw [correction_eq]
  exact ExtractMeter.query_exact ..

theorem refresh_cost :
    keyWidth = 9440748 ∧ keyWidth+1 = 9440749 ∧ refreshTicks keyWidth = 18882521 := by
  rw [ExtractMeter.refresh_cost]
  decide +kernel

variable {W : Type} [Fintype W] (C : Strategy W)

theorem unitary :
    IsUnitary (ExtractMeter.applyQuery (W:=W) H (correction H d i y)) := by
  rw [correction_eq]
  exact ExtractMeter.applyQuery_unitary ..

def corrected :=
  ExtractMeter.run H (correction H d i y) C.tape C.init

theorem corrected_eq :
    corrected H d i y C =
      C.prover.step C.calls (Qrom.Reprogram.before C.prover xor (replace H d i y) C.calls) := by
  rw [corrected,correction_eq,ExtractMeter.run_eq]
  exact Attempts.original_eq C _

omit [Fintype W] in
theorem restore (ops : ExtractMeter.Tape W) (ψ : QState (ExtractMeter.Reg W)) :
    ExtractMeter.run H (correction H d i y) (ExtractMeter.back ops)
      (ExtractMeter.run H (correction H d i y) ops ψ) = ψ := by
  rw [correction_eq,ExtractMeter.run_eq,ExtractMeter.run_eq,ExtractMeter.cancel]

def cost : Cost := ⟨ExtractMeter.ticks keyWidth C.tape,keyWidth+1,Step.calls C.tape⟩

omit [Fintype W] in
theorem cost_eq :
    (cost C).calls = C.calls ∧ (cost C).width = 9440749 ∧
    (cost C).time = C.tape.length + C.calls * 18882520 := by
  simp only [cost,ExtractMeter.timing,C.tape_calls]
  exact ⟨trivial,refresh_cost.2.1,rfl⟩

theorem corrected_mass (w : W) :
    (∑ x : Space, ∑ z : Digest64, ‖corrected H d i y C (x,z,w)‖^2) =
      observed C.prover C.calls (replace H d i y) w := by
  rw [corrected_eq,observed]

end Cryptix.CertiAkita.Direct.Fork.Tail.Budget
