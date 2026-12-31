import CryptixProofs.CertiAkita.ShellCostScript

/-!
# Two checked shell replies on the same measured branch

The first response, verifier and both inverse circuits run before the
next response. Keeping the final branch in the original workspace
requires the last two inverses too. When the final observation needs
only the outcome probability we can stop at the second projection.
The bounds are for the padded coherent verifier and scalar XOR oracle.
There is no gate-count, width or time estimate for the response maps.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellCost

open ShellTicket
open Cryptix.CertiBlake2b (Digest64)
open Qrom.Reprogram
open Quantum.DistinctProbe (pair)
open scoped Classical

variable {p : Plan} {W B R : Type} [Fintype W]
  (packet : W → B) (choose : B → Lane p) (test : B → ScalarProgram p Bool)
  (answer : Digest64 → B → R) (A : Qrom.Prover (Lane p) Digest64 W)
  (Q Nv : ℕ) (j : Slot Q) (x : Lane p) (d e : Digest64) (a b : R)

def full := prefixCalls Q j + 4 * (responseCalls Q j + Nv)

def terminal := prefixCalls Q j + 3 * (responseCalls Q j + Nv)

theorem full_eq : full Q Nv j + 3 * prefixCalls Q j = 4 * (Q + Nv) := by
  have := split_calls Q j
  unfold full
  omega

theorem terminal_eq : terminal Q Nv j + 2 * prefixCalls Q j = 3 * (Q + Nv) := by
  have := split_calls Q j
  unfold terminal
  omega

theorem full_le : full Q Nv j ≤ 4 * (Q + Nv) := by
  have := full_eq Q Nv j
  omega

theorem terminal_le : terminal Q Nv j ≤ 3 * (Q + Nv) := by
  have := terminal_eq Q Nv j
  omega

theorem final_slot :
    full Q Nv none = Q + 4*Nv ∧ terminal Q Nv none = Q + 3*Nv := by
  simp [full,terminal,prefixCalls,responseCalls]

def runBoth : Script p W W :=
  .seq (beginning packet choose A Q j x)
    (.seq (readOnce packet choose test answer A Q Nv j x d a)
      (readOnce packet choose test answer A Q Nv j x e b))

def runLast : Script p W (W × Scratch p Nv) :=
  .seq (beginning packet choose A Q j x)
    (.seq (readOnce packet choose test answer A Q Nv j x d a)
      (forward packet choose test answer A Q Nv j x e b))

theorem runBoth_calls :
    (runBoth packet choose test answer A Q Nv j x d e a b).calls = full Q Nv j := by
  rw [runBoth,Script.calls,Script.calls,beginning_calls,readOnce_calls,readOnce_calls,full]
  omega

theorem runLast_calls :
    (runLast packet choose test answer A Q Nv j x d e a b).calls = terminal Q Nv j := by
  rw [runLast,Script.calls,Script.calls,beginning_calls,readOnce_calls,forward_calls,terminal]
  omega

variable (H : ShellTicket.Table p) (budget : ∀ t, (test t).QueryBound Nv)
include budget

theorem runBoth_eval :
    (runBoth packet choose test answer A Q Nv j x d e a b).eval H (euclidean A.init) =
      pair (continuation p packet A Q H j x) (pass p choose (predicate test) H x)
        answer d e (state A Qrom.xor Q (choose ∘ packet) H j x) a b := by
  rw [runBoth,Script.seq_apply,Script.seq_apply,beginning_eval,
    readOnce_eval packet choose test answer A Q Nv j x d a H budget,
    readOnce_eval packet choose test answer A Q Nv j x e b H budget]
  rfl

theorem runLast_sq :
    ‖(runLast packet choose test answer A Q Nv j x d e a b).eval H (euclidean A.init)‖^2 =
    ‖(runBoth packet choose test answer A Q Nv j x d e a b).eval H (euclidean A.init)‖^2 := by
  rw [runLast,runBoth,Script.seq_apply,Script.seq_apply,Script.seq_apply,Script.seq_apply,
    forward_sq packet choose test answer A Q Nv j x e b H budget,
    readOnce_eval packet choose test answer A Q Nv j x e b H budget]

theorem weighted_pair :
    ‖(runBoth packet choose test answer A Q Nv j x d e a b).eval H (euclidean A.init)‖^2 =
      ShellTicket.weight p packet choose A Q H j x *
      ‖pair (continuation p packet A Q H j x) (pass p choose (predicate test) H x)
        answer d e (start p packet choose A Q H j x) a b‖^2 := by
  rw [runBoth_eval packet choose test answer A Q Nv j x d e a b H budget,
    state_factor A Qrom.xor Q (choose ∘ packet) H j x]
  unfold Quantum.DistinctProbe.pair Quantum.DistinctProbe.select
  rw [Quantum.Strategy.accept_smul, Quantum.Strategy.accept_smul,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),mul_pow,state_mass]
  rfl

theorem terminal_pair :
    ‖(runLast packet choose test answer A Q Nv j x d e a b).eval H (euclidean A.init)‖^2 =
      ShellTicket.weight p packet choose A Q H j x *
      ‖pair (continuation p packet A Q H j x) (pass p choose (predicate test) H x)
        answer d e (start p packet choose A Q H j x) a b‖^2 :=
  (runLast_sq packet choose test answer A Q Nv j x d e a b H budget).trans
    (weighted_pair packet choose test answer A Q Nv j x d e a b H budget)

end Cryptix.CertiAkita.Shallow.ShellCost
