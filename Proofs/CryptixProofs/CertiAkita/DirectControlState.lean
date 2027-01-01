import CryptixProofs.CertiAkita.DirectForkPinned

/-!
# Expectations on the exact metered circuit

A result is read from the work register. The address and answer
registers are summed out after the last gate block. The equations
below keep the initial state and each physical call explicit.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState IsUnitary permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Qrom (xor Prover probability)
open Fork.Tail (observed)
open scoped Classical

variable {W : Type} (C : Strategy W) (H : Hash)

def before (k : ℕ) : QState (Reg W) :=
  Step.exec xor H (C.partialTape k) C.init

def after (k : ℕ) : QState (Reg W) := Meter.Block.run (C.block k) (before C H k)

theorem before_zero : before C H 0 = C.init := rfl

theorem before_succ (k : ℕ) :
    before C H (k+1) = permUnitary (stdOraclePerm xor H) (after C H k) := by
  rw [before,Circuit.partialTape,Step.append,Step.append,Step.exec_gates]
  rfl

theorem after_succ (k : ℕ) : after C H (k+1) =
    Meter.Block.run (C.block (k+1)) (permUnitary (stdOraclePerm xor H) (after C H k)) := by
  rw [after,before_succ]

theorem finish : after C H C.calls = Step.exec xor H C.tape C.init := by
  rw [Circuit.tape,Step.append,Step.exec_gates]
  rfl

variable [Fintype W]

theorem final_state :
    after C H C.calls = C.prover.step C.calls (Qrom.Reprogram.before C.prover xor H C.calls) :=
  (finish C H).trans (C.tape_run xor H)

def expect (f : W → ℝ) : ℝ :=
  ∑ i : Reg W, ‖after C H C.calls i‖^2 * f i.2.2

theorem expect_eq (f : W → ℝ) :
    expect C H f = ∑ w, observed C.prover C.calls H w * f w := by
  rw [expect,final_state,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,observed,Finset.sum_mul]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem expect_const (k : ℝ) : expect C H (fun _ => k) = k := by
  have unit := Qrom.Reprogram.before_unit C.prover xor H C.calls
  rw [expect,← Finset.sum_mul,final_state]
  unfold Cryptix.CertiFRI.Qrom.IsUnitState Cryptix.CertiFRI.Qrom.sqNorm at unit
  rw [unit,one_mul]

theorem expect_flag (w : W) :
    expect C H (fun z => if z = w then 1 else 0) = observed C.prover C.calls H w := by
  rw [expect_eq]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end Cryptix.CertiAkita.Direct.Control
