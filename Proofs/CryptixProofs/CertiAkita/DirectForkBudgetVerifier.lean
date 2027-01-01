import CryptixProofs.CertiAkita.DirectForkBudgetTape

/-!
# A verifier on the same substituted table as the fresh tape

Each logical read performs exactly one physical read and applies
the cached correction to the returned answer. The next physical
key is selected by the corrected answer. Thus the ordered keys,
return value and number of reads match the verifier on the
one-entry replacement. This is a query statement only.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail.Budget

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (xor)
open ExtractMeter (Strategy keyWidth refreshTicks Refresh)
open Meter (Step Cost)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace trace_bind trace_length_le)
open Shallow.ShellAdvantage.Shared (count)
open scoped Classical

def answer (r : Refresh) (x : Space) (z : Digest64) :=
  (ExtractMeter.banks (ExtractMeter.encode x) (ExtractMeter.encode r.key)
    r.old r.fresh (xor z Digest64.zero)).1

variable {Z : Type}

def redirect (r : Refresh) : Program Z → Program Z
  | .pure v => .pure v
  | .queryBind x k => .queryBind x fun y => redirect r (k (answer r x y))

theorem redirect_bound (r : Refresh) (p : Program Z) {n : ℕ} (ok : p.QueryBound n) :
    (redirect r p).QueryBound n := by
  induction p generalizing n with
  | pure => trivial
  | queryBind x k ih =>
    cases n with
    | zero => exact False.elim ok
    | succ n =>
      rw [redirect,OracleComp.queryBound_queryBind_succ]
      exact fun y => ih _ (ok (answer r x y))

variable {a : Profile} (H : Hash) (d : Digest64) (i : Index a) (y : Digest64)

theorem answer_eq (x : Space) :
    answer (correction H d i y) x (H x) = replace H d i y x := by
  change (ExtractMeter.query H (correction H d i y) x Digest64.zero).1 = _
  rw [clean]
  exact Qrom.xor_blank _

theorem redirect_run (p : Program Z) :
    (redirect (correction H d i y) p).run H = p.run (replace H d i y) := by
  induction p with
  | pure => rfl
  | queryBind x k ih =>
    rw [redirect,OracleComp.run_queryBind,answer_eq,OracleComp.run_queryBind,ih]

theorem redirect_keys (p : Program Z) :
    (trace H (redirect (correction H d i y) p)).map Prod.fst =
      (trace (replace H d i y) p).map Prod.fst := by
  induction p with
  | pure => rfl
  | queryBind x k ih =>
    rw [redirect,trace,answer_eq,trace,List.map_cons,List.map_cons,ih]

theorem redirect_count (p : Program Z) :
    (trace H (redirect (correction H d i y) p)).length =
      (trace (replace H d i y) p).length := by
  have same := congrArg List.length (redirect_keys H d i y p)
  simpa only [List.length_map] using same

end Cryptix.CertiAkita.Direct.Fork.Tail.Budget
