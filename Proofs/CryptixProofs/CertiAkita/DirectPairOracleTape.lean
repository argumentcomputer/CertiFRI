import CryptixProofs.CertiAkita.DirectPairOraclePort

/-!
# Executing both prover tapes on one ordinary joint XOR oracle

Every gate has its original two-level implementation at control zero.
Each routed query expands into a flag XOR, a joint oracle call, and
the same flag XOR. The control starts clear and ends clear, including
on superpositions of addresses from both halves of the mask.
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

inductive Instruction (W : Type) where
  | gate (g : Gate (Port W))
  | flag
  | query

def perform (f : Space → Bool) (H J : Hash) :
    Instruction W → QState (Port W) → QState (Port W)
  | .gate g => g.run
  | .flag => permUnitary (toggle f)
  | .query => permUnitary (stdOraclePerm Qrom.xor (joint H J))

def dispatch (f : Space → Bool) (H J : Hash) :
    List (Instruction W) → QState (Port W) → QState (Port W)
  | [] => id
  | i :: rest => fun ψ => dispatch f H J rest (perform f H J i ψ)

theorem dispatch_unitary [Fintype W] (f : Space → Bool) (H J : Hash)
    (ops : List (Instruction W)) : IsUnitary (dispatch f H J ops) := by
  induction ops with
  | nil => exact IsUnitary.id
  | cons i rest ih =>
    cases i with
    | gate g => exact ih.comp g.unitary
    | flag => exact ih.comp (isUnitary_permUnitary (toggle f))
    | query => exact ih.comp (isUnitary_permUnitary (stdOraclePerm Qrom.xor (joint H J)))

def lower (enabled : Bool) : Tape W → List (Instruction W)
  | [] => []
  | .gate g :: rest => .gate (wireGate g) :: lower enabled rest
  | .call :: rest =>
    if enabled then .flag :: .query :: .flag :: lower enabled rest
    else .query :: lower enabled rest

theorem dispatch_lower (enabled : Bool) (f : Space → Bool) (H J : Hash)
    (ops : Tape W) (ψ : QState (Reg W)) :
    dispatch f H J (lower enabled ops) (clean ψ) =
      clean (Step.exec Qrom.xor (if enabled then chosen f H J else H) ops ψ) := by
  induction ops generalizing ψ with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | gate g =>
      simp only [lower,dispatch,perform,clean_gate,ih]
      rfl
    | call =>
      cases enabled
      · simp only [lower,Bool.false_eq_true,ite_false,dispatch,perform]
        rw [clean_plain,ih]
        rfl
      · simp only [lower,ite_true,dispatch,perform]
        rw [clean_query,ih]
        rfl

def prepare (C : Strategy W) : QState (Port W) :=
  fun p => if p = attach C.initial then 1 else 0

theorem prepare_clean (C : Strategy W) : prepare C = clean C.init := by
  funext ⟨⟨b,z⟩,d,w⟩
  cases b <;> simp [prepare,attach,clean,Circuit.init,Prod.ext_iff]

def firstRun (C : Strategy W) (H J : Hash) :=
  dispatch (fun _ => false) H J (lower false C.tape) (prepare C)

def secondRun (R : Selector mask) (C : Strategy W) (H J : Hash) :=
  dispatch R.flag H J (lower true C.tape) (prepare C)

def ordinary (C : Strategy W) (H J : Hash) : QState (Reg W) := firstRun C H J ∘ attach

def routed (R : Selector mask) (C : Strategy W) (H J : Hash) : QState (Reg W) :=
  secondRun R C H J ∘ attach

variable [Fintype W]

theorem firstRun_eq (C : Strategy W) (H J : Hash) :
    firstRun C H J = clean (ExtractRegistry.state C.prover C.calls H) := by
  rw [firstRun,prepare_clean,dispatch_lower,Circuit.tape_run]
  rfl

theorem secondRun_eq (R : Selector mask) (C : Strategy W) (H J : Hash) :
    secondRun R C H J =
    clean (ExtractRegistry.state C.prover C.calls (OracleSplit.join mask J H)) := by
  rw [secondRun,prepare_clean,dispatch_lower,chosen_eq,Circuit.tape_run]
  rfl

theorem ordinary_eq (C : Strategy W) (H J : Hash) :
    ordinary C H J = ExtractRegistry.state C.prover C.calls H := by
  rw [ordinary,firstRun_eq]
  rfl

theorem routed_eq (R : Selector mask) (C : Strategy W) (H J : Hash) :
    routed R C H J = ExtractRegistry.state C.prover C.calls (OracleSplit.join mask J H) := by
  rw [routed,secondRun_eq]
  rfl

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
