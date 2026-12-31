import CryptixProofs.CertiAkita.ShellCostProjection

/-!
# One shell response, verifier projection and reversal

All oracle access is through the counted circuits. The other script
instructions attach a blank verifier register, project on an outcome
or remove the blank register. The removal step follows the proof that
the inverse verifier has cleaned that register.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellCost

open ShellTicket
open Cryptix.CertiBlake2b (Digest64)
open Qrom.Reprogram
open scoped Classical

inductive Script (p : Plan) : Type → Type → Type 1 where
  | gates {W : Type} [Fintype W] (c : Circuit p W) : Script p W W
  | add {W : Type} (n : ℕ) (x : Lane p) : Script p W (W × Scratch p n)
  | drop {W : Type} (n : ℕ) (x : Lane p) : Script p (W × Scratch p n) W
  | select {W : Type} (P : Register p W → Prop) : Script p W W
  | seq {U V W : Type} (a : Script p U V) (b : Script p V W) : Script p U W

variable {p : Plan} {W B R : Type}

def Script.calls {U V : Type} (s : Script p U V) : ℕ :=
  match U,V,s with
  | _,_,@Script.gates _ _ _ c => c.calls
  | _,_,.add .. | _,_,.drop .. | _,_,.select _ => 0
  | _,_,.seq a b => a.calls + b.calls

def Script.eval (H : ShellTicket.Table p) {U V : Type} (s : Script p U V) : Vec p U → Vec p V :=
  match U,V,s with
  | _,_,@Script.gates _ _ _ c => c.eval H
  | _,_,.add n x => attach n x
  | _,_,.drop n x => detach n x
  | _,_,.select P => keep P
  | _,_,.seq a b => fun ψ => b.eval H (a.eval H ψ)

theorem Script.seq_apply {X Y Z : Type} (H : ShellTicket.Table p)
    (a : Script p X Y) (b : Script p Y Z) (ψ : Vec p X) :
    (a.seq b).eval H ψ = b.eval H (a.eval H ψ) := rfl

variable [Fintype W] (packet : W → B) (choose : B → Lane p)
  (test : B → ScalarProgram p Bool) (answer : Digest64 → B → R)
  (A : Qrom.Prover (Lane p) Digest64 W) (Q Nv : ℕ) (j : Slot Q)
  (x : Lane p) (d : Digest64) (a : R)

def beginning : Script p W W :=
  .seq (.gates (prepare A Q j)) (.select (atKey Q j x packet choose))

def forward : Script p W (W × Scratch p Nv) :=
  .seq (.gates (resume A Q j x d))
    (.seq (.add Nv x) (.seq (.gates (verifier packet test Nv x d))
      (.select (observed packet choose test answer Nv x d a))))

def backward : Script p (W × Scratch p Nv) W :=
  .seq (.gates (verifier packet test Nv x d).reverse)
    (.seq (.drop Nv x) (.gates (resume A Q j x d).reverse))

def readOnce : Script p W W :=
  .seq (forward packet choose test answer A Q Nv j x d a) (backward packet test A Q Nv j x d)

theorem beginning_calls : (beginning packet choose A Q j x).calls = prefixCalls Q j := by
  simp only [beginning,Script.calls,prepare_cost,Nat.add_zero]

theorem forward_calls :
    (forward packet choose test answer A Q Nv j x d a).calls = responseCalls Q j + Nv := by
  simp only [forward,Script.calls,resume_cost,verifier_calls,Nat.add_zero,Nat.zero_add]

theorem backward_calls :
    (backward packet test A Q Nv j x d).calls = responseCalls Q j + Nv := by
  simp only [backward,Script.calls,Circuit.reverse_calls,resume_cost,verifier_calls,Nat.zero_add]
  exact Nat.add_comm ..

theorem readOnce_calls :
    (readOnce packet choose test answer A Q Nv j x d a).calls = 2 * (responseCalls Q j + Nv) := by
  rw [readOnce, Script.calls, forward_calls, backward_calls, two_mul]

variable (H : ShellTicket.Table p)

theorem beginning_eval :
    (beginning packet choose A Q j x).eval H (euclidean A.init) =
      state A Qrom.xor Q (choose ∘ packet) H j x :=
  measured_eq A Q j x H packet choose

theorem forward_eval (ψ : Vec p W) :
    (forward packet choose test answer A Q Nv j x d a).eval H ψ =
      verifyAndKeep packet choose test answer Nv x d a H ((resume A Q j x d).eval H ψ) := rfl

variable (budget : ∀ b, (test b).QueryBound Nv)
include budget

theorem readOnce_eval (ψ : Vec p W) :
    (readOnce packet choose test answer A Q Nv j x d a).eval H ψ =
      Quantum.DistinctProbe.select (continuation p packet A Q H j x)
        (pass p choose (predicate test) H x) answer d a ψ := by
  rw [readOnce, Script.seq_apply, forward_eval]
  change (resume A Q j x d).reverse.eval H (detach Nv x
    ((verifier packet test Nv x d).reverse.eval H
      (verifyAndKeep packet choose test answer Nv x d a H ((resume A Q j x d).eval H ψ)))) = _
  rw [restored packet choose test answer Nv x d a H budget,detach_attach,
    Circuit.reverse_eval,continuation_eq A Q j x d H packet]
  unfold Quantum.DistinctProbe.select Quantum.Strategy.accept
  rfl

/-- The final inverse operations can be omitted when only the
probability of this terminal outcome is needed. -/
theorem forward_sq (ψ : Vec p W) :
    ‖(forward packet choose test answer A Q Nv j x d a).eval H ψ‖^2 =
      ‖Quantum.DistinctProbe.select (continuation p packet A Q H j x)
        (pass p choose (predicate test) H x) answer d a ψ‖^2 := by
  rw [forward_eval, verification_mass packet choose test answer Nv x d a H budget,
    continuation_eq A Q j x d H packet, Quantum.DistinctProbe.select, Quantum.Strategy.accept,
    LinearIsometryEquiv.norm_map]
  rfl

end Cryptix.CertiAkita.Shallow.ShellCost
