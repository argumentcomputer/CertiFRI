import CryptixProofs.CertiAkita.ShellCostContinuation
import CryptixProofs.CertiAkita.AirSequence

/-!
# Coherent verification on the scalar shell oracle

A reversible verifier saves the query and answer registers before
running the packet's classical program. It records the responses to
all queries, padding to the supplied cap. The final Boolean can be
computed from the saved data alone, including for adaptive programs
that stop early or query a key several times.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellCost

open ShellTicket
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Qrom
open Qrom.Reprogram
open OuterAir.Sequence (Comp move move_run move_cost)
open scoped Classical

abbrev Scratch (p : Plan) (n : ℕ) := VerReg (Lane p) Digest64 n
abbrev Extended (p : Plan) (W : Type) (n : ℕ) := VerState (Lane p) Digest64 W n

variable {p : Plan} {W B : Type}
  (packet : W → B) (test : B → ScalarProgram p Bool)

def predicate (b : B) (G : ShellTicket.Oracle p) := (test b).run G = true

def routed (t : Register p W) : Comp (Lane p) Bool :=
  move (address p).symm (test (packet t.2.2))

theorem routed_cost {Nv : ℕ} (budget : ∀ b, (test b).QueryBound Nv) (t : Register p W) :
    (routed packet test t).QueryBound Nv :=
  move_cost _ _ (budget _)

theorem routed_run (H : ShellTicket.Table p) (x : Lane p) (d : Digest64) (t : Register p W) :
    (routed packet test t).run (Function.update H x d) =
      (test (packet t.2.2)).run (refresh p H x d) := by
  rw [routed,move_run,← keys_update]
  rfl

variable (Nv : ℕ) (x : Lane p)

/-- A total function obtained solely from the recorded query and
answer slots. Its default is never needed on a live verifier path. -/
def recorded (s : Extended p W Nv) : ShellTicket.Table p := fun k =>
  match (List.finRange Nv).find? fun j => decide (verTrX s j = some k) with
  | some j => verTrY s j
  | none => Digest64.zero

def blank (t : Register p W) : Extended p W Nv :=
  (t.1,t.2.1,t.2.2,verRegInit x Digest64.zero Nv)

def permutation (G : ShellTicket.Table p) :=
  verFullPerm (routed packet test) Qrom.xor x Digest64.zero Nv G

theorem saved (G : ShellTicket.Table p) (t : Register p W) :
    verSavedAdv (permutation packet test Nv x G (blank Nv x t)) = t :=
  (verFullPerm_spec (routed packet test) Qrom.xor x Digest64.zero Qrom.xor_blank Nv G t).1

theorem recorded_run (budget : ∀ b, (test b).QueryBound Nv)
    (G : ShellTicket.Table p) (t : Register p W) :
    let s := permutation packet test Nv x G (blank Nv x t)
    (routed packet test t).run (recorded Nv s) = (routed packet test t).run G := by
  intro s
  have spec := verFullPerm_spec (routed packet test) Qrom.xor x Digest64.zero
    Qrom.xor_blank Nv G t
  have step (j : Fin Nv) : verTrX s j =
      nextQueryAt (trYFun Digest64.zero (verTrY s)) j.val (routed packet test t) :=
    spec.2.1 j
  have value (j : Fin Nv) : verTrY s j = G ((verTrX s j).getD x) := spec.2.2 j
  have agree (j : ℕ) (hj : j < Nv) (k : Lane p)
      (ask : nextQueryAt (trYFun Digest64.zero (verTrY s)) j (routed packet test t) = some k) :
      trYFun Digest64.zero (verTrY s) j = G k := by
    rw [trYFun,dite_eq_left hj,value,step,ask,Option.getD_some]
  apply OracleReplay.run_of_trace
  intro k d seen
  obtain ⟨i,hi,hk,hd⟩ := OracleReplay.trace_mem_query G _ _
    (routed_cost packet test budget t) agree seen
  have key : verTrX s ⟨i,hi⟩ = some k := (step _).trans hk
  let hits := fun j => decide (verTrX s j = some k)
  have someHit : ((List.finRange Nv).find? hits).isSome :=
    List.find?_isSome.mpr ⟨⟨i,hi⟩,List.mem_finRange _,decide_eq_true key⟩
  obtain ⟨j,found⟩ := Option.isSome_iff_exists.mp someHit
  have hit : verTrX s j = some k := of_decide_eq_true (show hits j = true from
    List.find?_some found)
  have result := (agree i hi k hk).symm.trans hd
  unfold recorded
  rw [found]
  change verTrY s j = d
  rw [value,hit,Option.getD_some,result]

variable [Fintype W] (d : Digest64)

def queries : ℕ → Circuit p (W × Scratch p Nv)
  | 0 => .fixed (LinearIsometryEquiv.refl ℂ _)
  | i+1 =>
    .seq (.seq (queries i)
      (.fixed (permute (verStepPerm (routed packet test) x Digest64.zero Nv i))))
      (.call (some (x,d)))

def verifier : Circuit p (W × Scratch p Nv) :=
  .seq (queries packet test Nv x d Nv) (.fixed (permute (verFinalPerm x Nv)))

theorem queries_calls (n : ℕ) : (queries packet test Nv x d n).calls = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [queries,Circuit.calls,Circuit.calls,Circuit.calls,Circuit.calls,ih]

theorem verifier_calls : (verifier packet test Nv x d).calls = Nv := by
  rw [verifier,Circuit.calls,queries_calls,Circuit.calls,Nat.add_zero]

variable (H : ShellTicket.Table p)

theorem queries_eval (ψ : QState (Extended p W Nv)) (n : ℕ) :
    (queries packet test Nv x d n).eval H (euclidean ψ) =
      euclidean (runWithOracle (Function.update H x d)
        (verUOfComp (routed packet test) x Digest64.zero Nv)
        (permOracleV Qrom.xor) ψ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [queries,Circuit.eval,LinearIsometryEquiv.trans_apply,Circuit.eval,Circuit.eval,
      LinearIsometryEquiv.trans_apply,ih]
    rfl

theorem verifier_eval (ψ : QState (Extended p W Nv)) :
    (verifier packet test Nv x d).eval H (euclidean ψ) =
      euclidean (permUnitary (permutation packet test Nv x (Function.update H x d)) ψ) := by
  rw [verifier,Circuit.eval,LinearIsometryEquiv.trans_apply,queries_eval]
  exact congrArg euclidean (verFinal_runWithOracle_verUOfComp_eq_perm
    (routed packet test) Qrom.xor x Digest64.zero Nv (Function.update H x d) ψ)

end Cryptix.CertiAkita.Shallow.ShellCost
