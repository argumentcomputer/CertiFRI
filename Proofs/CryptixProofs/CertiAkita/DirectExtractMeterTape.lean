import CryptixProofs.CertiAkita.DirectExtractMeterOracle

/-!
# A forward and inverse tape under one observed replacement

Each forward or inverse call to the refreshed oracle expands into
one physical query and the reversible comparison circuit. Arbitrary
continuation unitaries are not part of this instruction set. Prefix
gates use the explicit two-level gate convention of Meter.Circuit.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractMeter

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Cost Word)
open LinkDigest (Space)
open TraceLine (Hash)
open scoped Classical

variable {W : Type}

def inverse : Step Space Digest64 W → Step Space Digest64 W
  | .call => .call
  | .gate g => .gate g.inverse

def back (ops : Tape W) := ops.reverse.map inverse

theorem back_calls (ops : Tape W) : Step.calls (back ops) = Step.calls ops := by
  induction ops with
  | nil => rfl
  | cons u ops ih =>
    rw [show back (u :: ops) = back ops ++ [inverse u] by simp [back],Step.calls_append,ih]
    cases u <;> simp [Step.calls,inverse]

theorem back_length (ops : Tape W) : (back ops).length = ops.length := by simp [back]

theorem cancel (H : Hash) (ops : Tape W) (ψ : QState (Reg W)) :
    Step.exec Qrom.xor H (back ops) (Step.exec Qrom.xor H ops ψ) = ψ := by
  induction ops generalizing ψ with
  | nil => rfl
  | cons u ops ih =>
    rw [show back (u :: ops) = back ops ++ [inverse u] by simp [back],Step.append]
    change Step.run Qrom.xor H (inverse u)
        (Step.exec _ _ (back ops) (Step.exec _ _ ops (Step.run _ _ u ψ))) = _
    rw [ih]
    have ok := Step.reversible Qrom.xor H u ψ
    cases u <;> exact ok

def step (H : Hash) (r : Refresh) :
    Step Space Digest64 W → QState (Reg W) → QState (Reg W)
  | .call => applyQuery H r
  | .gate g => g.run

def run (H : Hash) (r : Refresh) (ops : Tape W) (ψ : QState (Reg W)) :=
  ops.foldl (fun v u => step H r u v) ψ

theorem run_eq (H : Hash) (x : Space) (d : Digest64) (ops : Tape W) (ψ : QState (Reg W)) :
    run H (fetch H x d) ops ψ = Step.exec Qrom.xor (Function.update H x d) ops ψ := by
  have eq : step (W := W) H (fetch H x d) = Step.run Qrom.xor (Function.update H x d) := by
    funext g
    cases g with
    | call => exact applyQuery_eq H x d
    | gate g => rfl
  rw [run,eq]
  rfl

def ticks (n : ℕ) : Tape W → ℕ
  | [] => 0
  | .call :: ops => refreshTicks n + ticks n ops
  | .gate _ :: ops => 1 + ticks n ops

theorem timing (n : ℕ) (ops : Tape W) :
    ticks n ops = ops.length + Step.calls ops * (2*n + 2*512) := by
  induction ops with
  | nil => simp [ticks,Step.calls]
  | cons u ops ih =>
    cases u <;> simp only [ticks,ih,refresh_cost,List.length_cons]
    · rename_i g
      rw [show Step.calls (.gate g :: ops) = Step.calls ops by simp [Step.calls]]
      omega
    · rw [show Step.calls (.call :: ops) = Step.calls ops + 1 by simp [Step.calls],Nat.add_mul]
      omega

structure Continuation (W : Type) where
  plain : Tape W
  fresh : Tape W

namespace Continuation

def eval (S : Continuation W) (H : Hash) (r : Refresh) (ψ : QState (Reg W)) :=
  run H r S.fresh (Step.exec Qrom.xor H S.plain ψ)

def undo (S : Continuation W) (H : Hash) (r : Refresh) (ψ : QState (Reg W)) :=
  Step.exec Qrom.xor H (back S.plain) (run H r (back S.fresh) ψ)

theorem restore (S : Continuation W) (H : Hash) (x : Space) (d : Digest64)
    (ψ : QState (Reg W)) :
    S.undo H (fetch H x d) (S.eval H (fetch H x d) ψ) = ψ := by
  rw [undo,eval,run_eq,run_eq,cancel,cancel]

def forwardCost (S : Continuation W) (n : ℕ) : Cost :=
  ⟨S.plain.length + ticks n S.fresh, n + 1, Step.calls S.plain + Step.calls S.fresh⟩

def undoCost (S : Continuation W) (n : ℕ) : Cost :=
  ⟨ticks n (back S.fresh) + (back S.plain).length, n + 1,
    Step.calls (back S.fresh) + Step.calls (back S.plain)⟩

theorem same_cost (S : Continuation W) (n : ℕ) : S.undoCost n = S.forwardCost n := by
  simp only [undoCost,forwardCost,back_calls,timing,back_length]
  congr 1 <;> omega

end Continuation
end Cryptix.CertiAkita.Direct.ExtractMeter
