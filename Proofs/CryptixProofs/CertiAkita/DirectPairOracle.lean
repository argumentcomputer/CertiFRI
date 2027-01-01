import CryptixProofs.CertiAkita.DirectPairOracleTape

/-!
# Exact pair-preparation bills in the extended circuit model

Both passes initialize the full encoded address with a clear control,
a 512-bit answer and their own work word. The second pass retains the
first measured work word. Only the second pass uses selector scratch.
The initial blank scratch allocation costs one tick per bit. Each
selector XOR then restores those bits for reuse. A concrete selector
must justify its own implementation and costs.

The charge stops before classical postprocessing of the two outcomes.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate Cost)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Tape Strategy keyWidth)
open OracleSplit (join)
open scoped Classical

variable {W : Type} {mask : Space → Prop}

open Meter (Word bits)
open ExtractMeter (encode encode_injective)

private def consBit {n : ℕ} (x : Bool × Word n) : Word (n+1) := Fin.cases x.1 x.2

private theorem consBit_injective {n : ℕ} : Function.Injective (consBit (n:=n)) := by
  intro x y same
  apply Prod.ext
  · exact congrFun same 0
  · funext i
    exact congrFun same i.succ

def encodeJoint (x : Bool × Space) : Word (keyWidth+1) := consBit (x.1,encode x.2)

theorem encodeJoint_injective : Function.Injective encodeJoint := by
  intro x y eq
  have e := consBit_injective eq
  exact Prod.ext (Prod.mk.inj e).1 (encode_injective (Prod.mk.inj e).2)

private theorem keyFits {n : ℕ} {X : Type} [Fintype X] (code : X → Word n)
    (unique : Function.Injective code) : bits X ≤ n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  simpa only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    Fintype.card_le_of_injective code unique

theorem joint_key_fits : bits (Bool × Space) ≤ 1+keyWidth := by
  rw [Nat.add_comm]
  exact keyFits encodeJoint encodeJoint_injective

def queries : List (Instruction W) → ℕ
  | [] => 0
  | .query :: tail => 1 + queries tail
  | .gate _ :: tail => queries tail
  | .flag :: tail => queries tail

def toggles : List (Instruction W) → ℕ
  | [] => 0
  | .flag :: tail => 1 + toggles tail
  | .gate _ :: tail => toggles tail
  | .query :: tail => toggles tail

def ticks (control : ℕ) : List (Instruction W) → ℕ
  | [] => 0
  | .flag :: tail => control + ticks control tail
  | .gate _ :: tail => 1 + ticks control tail
  | .query :: tail => 1 + ticks control tail

theorem queries_lower (enabled : Bool) (ops : Tape W) :
    queries (lower enabled ops) = Step.calls ops := by
  induction ops with
  | nil => rfl
  | cons i tail ih =>
    cases i with
    | gate g =>
      rw [lower,queries,ih]
      simp [Step.calls]
    | call =>
      have eq : Step.calls (.call :: tail) = 1 + Step.calls tail := by
        simp [Step.calls,Nat.add_comm]
      cases enabled <;> simp only [lower,ite_true,Bool.false_eq_true,ite_false,queries,ih,eq]

theorem toggles_lower (ops : Tape W) :
    toggles (lower false ops) = 0 ∧ toggles (lower true ops) = 2 * Step.calls ops := by
  induction ops with
  | nil => simp [lower,toggles,Step.calls]
  | cons i tail ih =>
    have left := ih.1
    have right := ih.2
    cases i <;> simp [lower,toggles,left,right,Step.calls]
    omega

theorem ticks_lower (control : ℕ) (enabled : Bool) (ops : Tape W) :
    ticks control (lower enabled ops) =
      ops.length + toggles (lower enabled ops) * control := by
  induction ops with
  | nil => simp [ticks,lower,toggles]
  | cons i tail ih =>
    cases i with
    | gate g => rw [lower,ticks,ih,toggles,List.length_cons];omega
    | call =>
      cases enabled <;>
        simp only [lower,ite_true,Bool.false_eq_true,ite_false,ticks,ih,toggles,List.length_cons,
          Nat.add_mul,one_mul] <;> omega

def portWidth (W : Type) [Fintype W] := 1 + keyWidth + 512 + bits W

variable [Fintype W]

def firstCost (C : Strategy W) : Cost :=
  ⟨portWidth W + ticks 0 (lower false C.tape) + bits W,
   portWidth W,queries (lower false C.tape)⟩

def secondCost (R : Selector mask) (C : Strategy W) : Cost :=
  ⟨portWidth W + R.scratch + ticks R.ticks (lower true C.tape) + bits W,
   portWidth W + R.scratch + bits W,queries (lower true C.tape)⟩

def pairCost (R : Selector mask) (C : Strategy W) := (firstCost C).seq (secondCost R C)

theorem firstCost_eq (C : Strategy W) :
    firstCost C = ⟨portWidth W + C.tape.length + bits W,portWidth W,C.calls⟩ := by
  simp only [firstCost,ticks_lower,Nat.mul_zero,Nat.add_zero,queries_lower,Circuit.tape_calls]

theorem secondCost_eq (R : Selector mask) (C : Strategy W) :
    secondCost R C =
    ⟨portWidth W + R.scratch + (C.tape.length + C.calls*(2*R.ticks)) + bits W,
     portWidth W + R.scratch + bits W,C.calls⟩ := by
  rw [secondCost,ticks_lower,(toggles_lower C.tape).2,queries_lower,Circuit.tape_calls,
    Nat.mul_comm 2 C.calls,Nat.mul_assoc]

theorem pairCost_calls (R : Selector mask) (C : Strategy W) :
    (pairCost R C).calls = 2*C.calls := by
  rw [pairCost,firstCost_eq,secondCost_eq,Cost.seq,two_mul C.calls]

theorem pairCost_time (R : Selector mask) (C : Strategy W) :
    (pairCost R C).time = 2*(portWidth W + C.tape.length + bits W) +
      R.scratch + C.calls*(2*R.ticks) := by
  rw [pairCost,firstCost_eq,secondCost_eq,Cost.seq]
  dsimp only
  omega

theorem pairCost_width (R : Selector mask) (C : Strategy W) :
    (pairCost R C).width = portWidth W + R.scratch + bits W := by
  rw [pairCost,firstCost_eq,secondCost_eq,Cost.seq]
  dsimp only
  exact max_eq_right (by omega)

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
