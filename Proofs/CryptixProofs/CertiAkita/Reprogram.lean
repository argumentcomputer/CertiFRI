import CryptixProofs.CertiAkita.MarkedQuery

/-!
# A single measured query in the standard quantum oracle experiment

Select an input x by measuring the query register just before an
oracle call, or by reading the final public output. For a query
measurement, use the fresh answer either at this call or starting
with the next call. All remaining calls see the same updated oracle.
The vectors are unnormalized so a branch retains its actual mass.
-/

noncomputable section
namespace Cryptix.CertiAkita.Qrom.Reprogram

open Cryptix.CertiFRI.Qrom
open scoped Classical

abbrev Space (X Y W : Type) := X × Y × W
abbrev Slot (Q : ℕ) := Option (Fin Q × Bool)

variable {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]
  (A : Prover X Y W) (op : Y → Equiv.Perm Y)

def ask (H : X → Y) (ψ : QState (Space X Y W)) : QState (Space X Y W) :=
  fun t => ψ (t.1, (op (H t.1)).symm t.2.1, t.2.2)

theorem ask_unitary (H : X → Y) :
    IsUnitary (ask (W := W) op H) := by
  exact isUnitary_permUnitary (stdOraclePerm op H)

def before (H : X → Y) (j : ℕ) :=
  runWithOracle H A.step (permOracleV op) A.init j

theorem before_step (H : X → Y) (j : ℕ) :
    before A op H (j+1) = ask op H (A.step j (before A op H j)) := rfl

/-- Apply r remaining oracle calls from offset i, followed by the
original final unitary at time i + r. -/
def finish (G : X → Y) (i : ℕ) : ℕ → QState (Space X Y W) → QState (Space X Y W)
  | 0, ψ => A.step i ψ
  | r+1, ψ => finish G (i+1) r (ask op G (A.step i ψ))

theorem finish_unitary (G : X → Y) (i r : ℕ) :
    IsUnitary (finish A op G i r) := by
  induction r generalizing i with
  | zero => exact A.unitary i
  | succ r ih => exact (ih (i+1)).comp ((ask_unitary op G).comp (A.unitary i))

theorem full (G : X → Y) (i r : ℕ) :
    finish A op G i r (before A op G i) =
      A.step (i+r) (before A op G (i+r)) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => rw [finish,←before_step,ih,show i+1+r = i+(r+1) by omega]

variable [DecidableEq X]

def measure (H : X → Y) (j : ℕ) (x : X) :=
  proj (fun t : Space X Y W => t.1 = x) (A.step j (before A op H j))

def branch (H G : X → Y) (x : X) (j r : ℕ) (useFresh : Bool) :=
  finish A op G (j+1) r (ask op (if useFresh then G else H) (measure A op H j x))

def trial (Q : ℕ) (H : X → Y) (x : X) (y : Y) : Slot Q → QState (Space X Y W)
  | none => A.step Q (before A op H Q)
  | some (j,b) => branch A op H (Function.update H x y) x j.val (Q-1-j.val) b

private theorem difference (H : X → Y) (x : X) (y : Y) (j : ℕ) :
    let G := Function.update H x y
    ask op G (A.step j (before A op H j)) - ask op H (A.step j (before A op H j)) =
      ask op G (measure A op H j x) - ask op H (measure A op H j x) := by
  intro G
  funext t
  by_cases h : t.1 = x
  · simp only [ask,measure,proj,Pi.sub_apply,h,ite_true]
  · simp only [ask,measure,proj,Pi.sub_apply,ite_eq_right h,G,
      Function.update_of_ne h,sub_self]

theorem exchange (H : X → Y) (x : X) (y : Y) (j r : ℕ) :
    let G := Function.update H x y
    finish A op G j (r+1) (before A op H j) =
      finish A op G (j+1) r (before A op H (j+1)) +
      (branch A op H G x j r true - branch A op H G x j r false) := by
  intro G
  rw [finish,before_step]
  simp only [branch,ite_true,Bool.false_eq_true,ite_false]
  rw [←(finish_unitary A op G (j+1) r).map_sub,←difference]
  rw [(finish_unitary A op G (j+1) r).map_sub,add_sub_cancel]

end Cryptix.CertiAkita.Qrom.Reprogram
