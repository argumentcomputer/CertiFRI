import CryptixProofs.CertiAkita.MeterGates

/-!
# A metered quantum prefix for the standard oracle experiment

Each instruction is an addressed gate or a standard reversible oracle call.
Time counts these instructions, a bit per basis initialization and a bit
per measured work wire. Width counts the three separately packed registers.
These are costs in this instruction set. A hardware decomposition of a
two-level gate or a realization of the oracle is outside this model.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter

open Cryptix.CertiFRI.Qrom
open scoped Classical

structure Cost where
  time : ℕ
  width : ℕ
  calls : ℕ
  deriving DecidableEq

namespace Cost

/-- Sequential phases may reuse each other's space. Each phase must
include its input, output and all still-live data in its own width. -/
def seq (a b : Cost) : Cost :=
  ⟨a.time + b.time,max a.width b.width,a.calls + b.calls⟩

def Fits (a cap : Cost) : Prop :=
  a.time ≤ cap.time ∧ a.width ≤ cap.width ∧ a.calls ≤ cap.calls

theorem seq_assoc (a b c : Cost) : (a.seq b).seq c = a.seq (b.seq c) := by
  simp only [seq, Nat.add_assoc, max_assoc]

theorem Fits.seq {a b c d : Cost} (ac : Fits a c) (bd : Fits b d) :
    Fits (a.seq b) (c.seq d) :=
  ⟨Nat.add_le_add ac.1 bd.1, max_le_max ac.2.1 bd.2.1, Nat.add_le_add ac.2.2 bd.2.2⟩

theorem Fits.trans {a b c : Cost} (ab : Fits a b) (bc : Fits b c) : Fits a c :=
  ⟨ab.1.trans bc.1, ab.2.1.trans bc.2.1, ab.2.2.trans bc.2.2⟩

end Cost

def bits (S : Type) [Fintype S] := Nat.clog 2 (Fintype.card S)

theorem enough (S : Type) [Fintype S] : Fintype.card S ≤ 2 ^ bits S :=
  Nat.le_pow_clog (by decide) _

inductive Step (X Y W : Type) where
  | gate (g : Gate (X × Y × W))
  | call

variable {X Y W : Type}

namespace Step

def calls (ops : List (Step X Y W)) :=
  ops.countP fun op => match op with | .gate _ => false | .call => true

def gates (gs : List (Gate (X × Y × W))) : List (Step X Y W) := gs.map gate

theorem calls_append (us vs : List (Step X Y W)) :
    calls (us ++ vs) = calls us + calls vs := List.countP_append

theorem calls_gates (gs : List (Gate (X × Y × W))) : calls (gates gs) = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [calls,gates]

variable (op : Y → Equiv.Perm Y) (H : X → Y)

def run : Step X Y W → QState (X × Y × W) → QState (X × Y × W)
  | .gate g => g.run
  | .call => permUnitary (stdOraclePerm op H)

def undo : Step X Y W → QState (X × Y × W) → QState (X × Y × W)
  | .gate g => g.inverse.run
  | .call => permUnitary (stdOraclePerm op H).symm

theorem reversible (s : Step X Y W) (ψ : QState (X × Y × W)) :
    undo op H s (run op H s ψ) = ψ := by
  cases s with
  | gate g => exact g.reversible _
  | call =>
    funext t
    simp only [undo,run,permUnitary,Equiv.symm_symm,Equiv.symm_apply_apply]

def exec (ops : List (Step X Y W)) (ψ : QState (X × Y × W)) :=
  ops.foldl (fun state s => run op H s state) ψ

theorem append (a b : List (Step X Y W)) (ψ : QState (X × Y × W)) :
    exec op H (a ++ b) ψ = exec op H b (exec op H a ψ) := List.foldl_append

theorem exec_gates (gs : List (Gate (X × Y × W))) (ψ : QState (X × Y × W)) :
    exec op H (gates gs) ψ = Block.run gs ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih => exact ih (g.run ψ)

theorem restore (ops : List (Step X Y W)) (ψ : QState (X × Y × W)) :
    ops.foldr (undo op H) (exec op H ops ψ) = ψ := by
  induction ops generalizing ψ with
  | nil => rfl
  | cons s ops ih =>
    change undo op H s (ops.foldr _ (exec op H ops (run op H s ψ))) = _
    rw [ih,reversible]

theorem unitary [Fintype X] [Fintype Y] [Fintype W] (ops : List (Step X Y W)) :
    IsUnitary (exec op H ops) := by
  induction ops with
  | nil => exact IsUnitary.id
  | cons s ops ih =>
    cases s with
    | gate g => exact ih.comp g.unitary
    | call => exact ih.comp (isUnitary_permUnitary (stdOraclePerm op H))

end Step

structure Circuit (X Y W : Type) where
  initial : X × Y × W
  calls : ℕ
  blocks : Fin (calls+1) → List (Gate (X × Y × W))

namespace Circuit

variable (A : Circuit X Y W)

def block (n : ℕ) :=
  if h : n < A.calls+1 then A.blocks ⟨n,h⟩ else []

def partialTape : ℕ → List (Step X Y W)
  | 0 => []
  | n+1 => partialTape n ++ Step.gates (A.block n) ++ [.call]

def tape := A.partialTape A.calls ++ Step.gates (A.block A.calls)

theorem prefix_calls (n : ℕ) : Step.calls (A.partialTape n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialTape,Step.calls_append,Step.calls_append,ih,Step.calls_gates,Nat.add_zero]
    rfl

theorem tape_calls : Step.calls A.tape = A.calls := by
  rw [tape,Step.calls_append,Step.calls_gates,prefix_calls,Nat.add_zero]

theorem prefix_length (n : ℕ) :
    (A.partialTape n).length = n + ∑ i ∈ Finset.range n, (A.block i).length := by
  induction n with
  | zero => simp [partialTape]
  | succ n ih =>
    rw [partialTape,List.length_append,List.length_append,ih,Step.gates,List.length_map,
      Finset.sum_range_succ,List.length_singleton]
    omega

theorem tape_length :
    A.tape.length = A.calls + ∑ i ∈ Finset.range (A.calls+1), (A.block i).length := by
  rw [tape,List.length_append,Step.gates,List.length_map,prefix_length,
    Finset.sum_range_succ,Nat.add_assoc]

def init : QState (X × Y × W) := fun s => if s = A.initial then 1 else 0

variable [Fintype X] [Fintype Y] [Fintype W]

def cost : Cost :=
  let width := bits X + bits Y + bits W
  ⟨width + A.tape.length + bits W, width, A.calls⟩

theorem resources :
    A.cost = ⟨bits X + bits Y + bits W +
      (A.calls + ∑ i ∈ Finset.range (A.calls+1), (A.block i).length) + bits W,
      bits X + bits Y + bits W,Step.calls A.tape⟩ := by
  rw [cost,tape_length,tape_calls]

theorem init_unit : IsUnitState A.init := by
  rw [IsUnitState,sqNorm,Finset.sum_eq_single A.initial]
  · simp [init]
  · intro x _ hx
    simp [init,hx]
  · simp

def prover : Qrom.Prover X Y W where
  init := A.init
  norm := A.init_unit
  step n := Block.run (A.block n)
  unitary n := Block.unitary (A.block n)

variable (op : Y → Equiv.Perm Y)

theorem prefix_run (H : X → Y) (n : ℕ) :
    Step.exec op H (A.partialTape n) A.init =
      runWithOracle H A.prover.step (permOracleV op) A.prover.init n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialTape,Step.append,Step.append,Step.exec_gates,ih]
    rfl

theorem tape_run (H : X → Y) :
    Step.exec op H A.tape A.init =
      A.prover.step A.calls
        (runWithOracle H A.prover.step (permOracleV op) A.prover.init A.calls) := by
  rw [tape,Step.append,Step.exec_gates,prefix_run]
  rfl

variable [DecidableEq X]

def probability (P : W → (X → Y) → Prop) :=
  Qrom.probability A.prover op A.calls P

theorem measured (P : W → (X → Y) → Prop) :
    A.probability op P =
      (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H : X → Y,
        measProb (fun a => P a.2.2 H) (Step.exec op H A.tape A.init) := by
  unfold probability Qrom.probability
  simp only [tape_run]

end Circuit
end Cryptix.CertiAkita.Meter
