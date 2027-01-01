import CryptixProofs.CertiAkita.DirectExtractMeterTape

/-!
# Realizing the physical single-address measurement experiment

For a query slot we preserve the state projected at the measured
address. All the remaining operations use the original oracle plus
the compiled repair where required. The Boolean slot chooses exactly
whether to repair the current call. An output slot simply runs the
whole prover.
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

abbrev Strategy (W : Type) := Circuit Space Digest64 W

variable {W : Type} (A : Strategy W)

def remaining (i : ℕ) : ℕ → Tape W
  | 0 => Step.gates (A.block i)
  | r+1 => Step.gates (A.block i) ++ .call :: remaining (i+1) r

def prior (i : ℕ) := A.partialTape i ++ Step.gates (A.block i)

theorem splice (i n : ℕ) :
    A.partialTape i ++ remaining A i n = prior A (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [remaining,show i+(n+1) = i+1+n by omega,←ih, Meter.Circuit.partialTape]
    simp only [List.append_assoc,List.singleton_append]

def resume (j : Fin A.calls) (b : Bool) : Continuation W :=
  let t := remaining A (j.val+1) (A.calls-1-j.val)
  if b then ⟨[],.call :: t⟩ else ⟨[.call],t⟩

def initialTape : Slot A.calls → Tape W
  | none => A.tape
  | some (j,_) => prior A j.val

def responseTape : Slot A.calls → Continuation W
  | none => ⟨[],[]⟩
  | some (j,b) => resume A j b

theorem split_tape (z : Slot A.calls) :
    initialTape A z ++ (responseTape A z).plain ++ (responseTape A z).fresh = A.tape := by
  rcases z with _ | ⟨j,b⟩
  · simp [initialTape,responseTape]
  · have h := splice A j.val (A.calls-j.val)
    rw [Nat.add_sub_of_le j.isLt.le] at h
    rw [show A.calls-j.val = (A.calls-1-j.val)+1 by omega,remaining] at h
    cases b <;> simpa only [initialTape,responseTape,resume,Bool.false_eq_true,ite_false,
      ite_true,prior,Circuit.tape,List.append_nil,List.append_assoc,List.singleton_append] using h

theorem calls_split (z : Slot A.calls) :
    Step.calls (initialTape A z) + Step.calls (responseTape A z).plain +
      Step.calls (responseTape A z).fresh = A.calls := by
  rw [←Step.calls_append,←Step.calls_append,split_tape,A.tape_calls]

theorem length_split (z : Slot A.calls) :
    (initialTape A z).length + (responseTape A z).plain.length +
      (responseTape A z).fresh.length = A.tape.length := by
  rw [←List.length_append,←List.length_append,split_tape]

variable [Fintype W]

def trial (H : Hash) (x : Space) (d : Digest64) : Slot A.calls → QState (Reg W)
  | none => Step.exec Qrom.xor H A.tape A.init
  | some (j,b) =>
    let ψ := Step.exec Qrom.xor H (prior A j.val) A.init
    let measured := proj (fun t : Reg W => t.1 = x) ψ
    (resume A j b).eval H (fetch H x d) measured

theorem remaining_eq (H : Hash) (i n : ℕ) (ψ : QState (Reg W)) :
    Step.exec Qrom.xor H (remaining A i n) ψ =
      Qrom.Reprogram.finish A.prover Qrom.xor H i n ψ := by
  induction n generalizing i ψ with
  | zero =>
    rw [remaining,Step.exec_gates]
    rfl
  | succ n ih =>
    rw [remaining,Step.append,Step.exec_gates]
    exact ih (i+1) _

theorem prior_eq (H : Hash) (j : ℕ) :
    Step.exec Qrom.xor H (prior A j) A.init =
      A.prover.step j (Qrom.Reprogram.before A.prover Qrom.xor H j) := by
  rw [prior,Step.append,Step.exec_gates,Circuit.prefix_run]
  rfl

theorem trial_eq (H : Hash) (x : Space) (d : Digest64) (z : Slot A.calls) :
    trial A H x d z = Qrom.Reprogram.trial A.prover Qrom.xor A.calls H x d z := by
  rcases z with _ | ⟨j,b⟩
  · exact A.tape_run _ _
  · rw [trial,prior_eq,Qrom.Reprogram.trial,Qrom.Reprogram.branch,Continuation.eval,run_eq]
    cases b <;> exact remaining_eq A (Function.update H x d) (j.val+1) _ _

end Cryptix.CertiAkita.Direct.ExtractMeter
