import Cryptix.CertiBlake2b
import CryptixProofs.CertiAkita.OracleReplayTrace

/-!
# Ordered digest reads for a finite window

Each declared lane is read once in increasing index order. The exact
trace records even coincident requests and the zero-width case.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellMessageRow

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle
open OracleReplay (trace)

variable {X : Type}

def window : (n : ℕ) → (Fin n → X) → OracleComp (fun _ : X => Digest64) (Fin n → Digest64)
  | 0,_ => .pure Fin.elim0
  | n+1,f => .queryBind (f 0) fun d =>
    (window n (fun i => f i.succ)).bind fun ds => .pure (Fin.cons d ds)

theorem window_run (H : X → Digest64) (n : ℕ) (f : Fin n → X) :
    (window n f).run H = fun i => H (f i) := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [window,OracleComp.run_queryBind,OracleComp.run_bind,ih]
    change Fin.cons _ _ = _
    funext i
    cases i using Fin.cases <;> simp

theorem window_cost (n : ℕ) (f : Fin n → X) : (window n f).QueryBound n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [window]
    intro d
    exact OracleComp.QueryBound.bind (m := 0) (ih _) (fun _ => OracleComp.queryBound_pure ..)

theorem window_trace (H : X → Digest64) (n : ℕ) (f : Fin n → X) :
    trace H (window n f) = List.ofFn (fun i => (f i,H (f i))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [window,trace,OracleReplay.trace_bind,ih,List.ofFn_succ,trace,List.append_nil]

end Cryptix.CertiAkita.Shallow.ShellMessageRow
