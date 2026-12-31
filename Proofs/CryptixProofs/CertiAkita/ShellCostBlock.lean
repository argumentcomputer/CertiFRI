import CryptixProofs.CertiAkita.ShellCostMean
import CryptixProofs.CertiAkita.ShellExact

/-!
# Scalar programs for the bounded check and returned block

Only the site-specific public limits enter the row checker. After the
two recorded responses the block program reads the original window
once. It substitutes the two challenge digests locally at the measured
coordinate, and feeds both windows to the packed extractor. The fixed
comparison table is used only to score the returned block.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellCost

open ShellTicket Fp128 Fp128.UnitShell
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace)
open scoped Classical

variable {B α : Type} {m : ℕ} (p : Plan)

theorem readAll_calls (G : ShellTicket.Oracle p) (label : Fin m → Key p)
    (finish : (Fin m → Digest64) → α) :
    (trace G (readAll p label finish)).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [readAll, trace, List.length_cons, ih]

variable (rows : ∀ v, Rows (atSite p v)) (src : ∀ v, Supply (rows v))
  (limits : Site p → ℕ) (choose : B → Lane p) (extra : B → ScalarProgram p Bool)
  (value : ∀ x : Lane p, B → (rows x.1).Value)

def heights (v : Site p) := (src v).limit

def rowCheck (b : B) : ScalarProgram p Bool :=
  let x := choose b
  let s := rows x.1
  (extra b).bind fun ok =>
    readAll p (fun j => address p (lane p x.1 s.fit j)) fun ds =>
      ok && Bind.fits (limits x.1) (value x b) && decide (x.2.val < s.m) &&
        Recover.check (atSite p x.1) s.h s.A s.images (Vector.ofFn ds) (value x b)

attribute [local irreducible] Bind.fits Recover.check Recover.extract? Recover.image

theorem rowCheck_eq :
    predicate (rowCheck p rows (heights p rows src) choose extra value) =
      bounded p rows src choose (predicate extra) value := by
  funext b G
  apply propext
  simp only [predicate,rowCheck,OracleComp.run_bind,readAll_run,Bool.and_eq_true,
    decide_eq_true_eq,bounded,checked,cap,checks,window,heights,and_assoc]

theorem rowCheck_calls (b : B) (G : ShellTicket.Oracle p) :
    (trace G (rowCheck p rows limits choose extra value b)).length =
      (trace G (extra b)).length + (rows (choose b).1).m := by
  dsimp only [rowCheck]
  rw [OracleReplay.trace_bind,List.length_append,readAll_calls]

theorem rowCheck_budget {N M : ℕ} (budget : ∀ b, (extra b).QueryBound N)
    (width : ∀ v, (rows v).m ≤ M) (b : B) :
    (rowCheck p rows limits choose extra value b).QueryBound (N + M) :=
  OracleComp.QueryBound.bind (budget b) fun _ =>
    (readAll_cost ..).mono (width (choose b).1)

variable (x : Lane p) (d e : Digest64) (a b : (rows x.1).Value)

def materialize : ScalarProgram p (Option (rows x.1).Value) :=
  let s := rows x.1
  readAll p (fun j => address p (lane p x.1 s.fit j)) fun ds =>
    if live : x.2.val < s.m then
      let i : Fin s.m := ⟨x.2.val,live⟩
      Recover.extract? (atSite p x.1) s.h s.A s.images i
        (Vector.ofFn (Function.update ds i d)) (Vector.ofFn (Function.update ds i e)) a b
    else none

theorem materialize_budget :
    (materialize p rows x d e a b).QueryBound (rows x.1).m := readAll_cost ..

theorem materialize_calls (G : ShellTicket.Oracle p) :
    (trace G (materialize p rows x d e a b)).length = (rows x.1).m := readAll_calls ..

private theorem supplied_window (H : ShellTicket.Table p) (v : Site p)
    (fit : m ≤ 2^64) (i : Fin m) (y : Digest64) :
    Vector.ofFn (Function.update (fun j => keys p H (address p (lane p v fit j))) i y) =
      window p (refresh p H (lane p v fit i) y) v fit := by
  apply Vector.ext
  intro k hk
  let j : Fin m := ⟨k,hk⟩
  change (Vector.ofFn _).get j = (window p _ v fit).get j
  rw [get_ofFn,window_update]
  exact congrArg (fun f => Function.update f i y j) (funext fun _ => (window_get ..).symm)

theorem materialize_run (H : ShellTicket.Table p)
    (i : Fin (rows x.1).m) (live : Fin.castLE (rows x.1).fit i = x.2) :
    (materialize p rows x d e a b).run (keys p H) =
      Recover.extract? (atSite p x.1) (rows x.1).h (rows x.1).A (rows x.1).images i
        (window p (refresh p H x d) x.1 (rows x.1).fit)
        (window p (refresh p H x e) x.1 (rows x.1).fit) a b := by
  rcases x with ⟨v,j⟩
  dsimp only at i a b live ⊢
  change Fin.castLE (rows v).fit i = j at live
  rw [← live]
  dsimp only [materialize]
  rw [readAll_run]
  dsimp only [Fin.val_castLE]
  rw [dite_eq_left i.isLt]
  rw [supplied_window,supplied_window]
  rfl

def scored (H : ShellTicket.Table p) : Prop :=
  ∃ i : Fin (rows x.1).m, Fin.castLE (rows x.1).fit i = x.2 ∧
    (materialize p rows x d e a b).run (keys p H) = some ((src x.1).xs.get i)

theorem scored_iff (H : ShellTicket.Table p) :
    scored p rows src x d e a b H ↔ correct p rows src H x d e a b := by
  refine exists_congr fun i => and_congr_right fun live => ?_
  rw [materialize_run p rows x d e a b H i live]

end Cryptix.CertiAkita.Shallow.ShellCost
