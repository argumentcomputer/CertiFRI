import CryptixProofs.CertiAkita.ShellCostOracle

/-!
# Exact query split at the measured lane

At a query slot the prefix ends immediately before that query. The
slot's Boolean chooses which answer the first subsequent call uses.
At the final output slot the prefix has all Q calls and the remaining
operation is the identity. Projecting retains the branch probability.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellCost

open ShellTicket
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Qrom
open Qrom.Reprogram
open scoped Classical

variable {p : Plan} {W B : Type} [Fintype W]

def keep {S : Type} (P : S → Prop) (ψ : Quantum.State S) :=
  euclidean (proj P ψ.ofLp)

def prefixCalls (Q : ℕ) : Slot Q → ℕ
  | none => Q
  | some (i,_) => i.val

def responseCalls (Q : ℕ) (j : Slot Q) := Q - prefixCalls Q j

theorem split_calls (Q : ℕ) (j : Slot Q) :
    prefixCalls Q j + responseCalls Q j = Q := by
  rcases j with _|⟨i,b⟩ <;> simp [responseCalls,prefixCalls]

variable (A : Qrom.Prover (Lane p) Digest64 W) (Q : ℕ) (j : Slot Q)
  (x : Lane p) (d : Digest64)

def gate (i : ℕ) := reversible _ (A.unitary i)

def prepare : Circuit p W := Circuit.steps (gate A) none 0 (prefixCalls Q j)

def resume : Circuit p W :=
  match j with
  | none => .fixed (LinearIsometryEquiv.refl ℂ _)
  | some (i,b) =>
    .seq (.call (if b then some (x,d) else none))
      (Circuit.steps (gate A) (some (x,d)) (i.val+1) (Q-1-i.val))

theorem prepare_cost : (prepare A Q j).calls = prefixCalls Q j := Circuit.steps_calls ..

theorem resume_cost : (resume A Q j x d).calls = responseCalls Q j := by
  rcases j with _ | ⟨i,b⟩
  · rw [resume,Circuit.calls,responseCalls,prefixCalls,Nat.sub_self]
  · rw [resume,Circuit.calls,Circuit.calls,Circuit.steps_calls,responseCalls,prefixCalls]
    omega

theorem trial_cost :
    (prepare A Q j).calls + (resume A Q j x d).calls = Qrom.Reprogram.calls Q j := by
  rw [prepare_cost,resume_cost,split_calls,Qrom.Reprogram.calls_exact]

variable (H : ShellTicket.Table p)

theorem steps_eval (change : Change p) (i r : ℕ) (ψ : QState (Register p W)) :
    (Circuit.steps (gate A) change i r).eval H (euclidean ψ) =
      euclidean (finish A Qrom.xor (oracle H change) i r ψ) := by
  induction r generalizing i ψ with
  | zero => rfl
  | succ r ih =>
    rw [Circuit.steps, Circuit.eval, LinearIsometryEquiv.trans_apply, finish]
    exact ih (i+1) _

theorem prepare_eval :
    (prepare A Q j).eval H (euclidean A.init) =
      euclidean (A.step (prefixCalls Q j) (before A Qrom.xor H (prefixCalls Q j))) := by
  rw [prepare, steps_eval]
  have h := full A Qrom.xor H 0 (prefixCalls Q j)
  rw [Nat.zero_add] at h
  exact congrArg euclidean h

theorem resume_eval (ψ : Vec p W) :
    (resume A Q j x d).eval H ψ =
      euclidean (suffix A Qrom.xor Q H j x d ψ.ofLp) := by
  rcases j with _|⟨i,b⟩
  · rfl
  · rw [resume,Circuit.eval,LinearIsometryEquiv.trans_apply]
    cases b <;> exact steps_eval A H (some (x,d)) _ _ _

variable (packet : W → B) (choose : B → Lane p)

def atKey (t : Register p W) :=
  match j with
  | none => choose (packet t.2.2) = x
  | some _ => t.1 = x

def measured : Vec p W :=
  keep (atKey Q j x packet choose) ((prepare A Q j).eval H (euclidean A.init))

theorem measured_eq :
    measured A Q j x H packet choose =
      state A Qrom.xor Q (choose ∘ packet) H j x := by
  rw [measured,prepare_eval]
  rcases j with _|⟨i,b⟩
  all_goals
    ext t
    simp [keep, atKey, state, selected, Qrom.Reprogram.measure, euclidean, proj, prefixCalls]
    split <;> simp_all

theorem continuation_eq :
    (resume A Q j x d).eval H = (continuation p packet A Q H j x).act d :=
  LinearIsometryEquiv.ext (resume_eval A Q j x d H)

theorem post_eq :
    (resume A Q j x d).eval H (measured A Q j x H packet choose) =
      euclidean (post A Qrom.xor Q (choose ∘ packet) H j x d) := by
  rw [continuation_eq A Q j x d H packet, measured_eq]
  exact action A Qrom.xor Q (choose ∘ packet) H j x id (fun _ t => packet t.2.2) d

end Cryptix.CertiAkita.Shallow.ShellCost
