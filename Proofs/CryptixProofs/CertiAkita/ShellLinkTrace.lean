import CryptixProofs.CertiAkita.ShellLink

/-!
# Recording a parent message and the child window it selects

The verifier can be any adaptive scalar program. It need not query
the parent before the child. Recording one lane of a child in the
vector simulation reveals the entire corresponding window. No other
child window is placed in the database on that basis.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellLink

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle
open OracleReplay (trace)
open scoped Classical

abbrev Program (p : Plan) (M α : Type) := OracleComp (fun _ : Scalar p M => Digest64) α
abbrev Oracle (p : Plan) (M : Type) := Scalar p M → Digest64
abbrev VectorProgram (p : Plan) (M α : Type) := OracleComp (fun _ : X p M => Stream) α

variable {α M W : Type} (p : Plan)

def seen (H : Oracle p M) (c : Program p M α) (x : Scalar p M) :=
  ∃ d, (x,d) ∈ trace H c

def widen : Program p M α → VectorProgram p M α
  | .pure a => .pure a
  | .queryBind k next => .queryBind k.1 fun u => widen (next (u k.2))

theorem widen_run (c : Program p M α) (G : X p M → Stream) :
    (widen p c).run G = c.run (Function.uncurry G) := by
  induction c with
  | pure => rfl
  | queryBind k next ih => rw [widen,OracleComp.run_queryBind,ih];rfl

theorem widen_cost (c : Program p M α) {n : ℕ} (h : c.QueryBound n) :
    (widen p c).QueryBound n := by
  induction c generalizing n with
  | pure => exact OracleComp.queryBound_pure ..
  | queryBind k next ih =>
    cases n with
    | zero => exact False.elim h
    | succ n => exact fun u => ih _ (h (u k.2))

theorem widen_trace (c : Program p M α) (G : X p M → Stream) :
    trace G (widen p c) =
      (trace (Function.uncurry G) c).map fun t => (t.1.1,G t.1.1) := by
  induction c with
  | pure => rfl
  | queryBind k next ih =>
    simp only [widen,trace,ih,List.map_cons]
    rfl

theorem stored {c : Program p M α} {G : X p M → Stream} {D : DB p M}
    (recorded : ∀ x y, (x,y) ∈ trace G (widen p c) → D x = some y)
    {x : X p M} {i : Fin (2^64)} (hit : seen p (Function.uncurry G) c (x,i)) :
    D x = some (G x) := by
  obtain ⟨d,h⟩ := hit
  apply recorded
  rw [widen_trace]
  exact List.mem_map.mpr ⟨((x,i),d),h,rfl⟩

variable (level : M → Level p) (test : M → Stream → Prop)

def link (H : Oracle p M) (m : M) : Site p := (level m,H (.inl m,0))

def touched (H : Oracle p M) (c : Program p M α) (m : M) :=
  seen p H c (.inl m,0) ∧ ∃ j, seen p H c (.inr (link p level H m),j)

def repeated (H : Oracle p M) (c : Program p M α) :=
  ∃ m n, m ≠ n ∧ seen p H c (.inl m,0) ∧ seen p H c (.inl n,0) ∧
    link p level H m = link p level H n

def hit (H : Oracle p M) (c : Program p M α) :=
  ∃ m, touched p level H c m ∧ test m (fun i => H (.inr (link p level H m),i))

def issue (verifier : W → Program p M α) (w : W) (H : Oracle p M) :=
  repeated p level H (verifier w) ∨ hit p level test H (verifier w)

theorem recorded_bad {c : Program p M α} {G : X p M → Stream} {D : DB p M}
    (seenAll : ∀ x y, (x,y) ∈ trace G (widen p c) → D x = some y)
    (failure : repeated p level (Function.uncurry G) c ∨
      hit p level test (Function.uncurry G) c) : bad p level test D := by
  rcases failure with ⟨m,n,ne,left,right,eq⟩ | ⟨m,⟨par,j,lane⟩,mark⟩
  · exact .inl ⟨m,n,_,_,ne,stored p seenAll left,stored p seenAll right,eq⟩
  · exact .inr ⟨m,_,_,stored p seenAll par,stored p seenAll lane,mark⟩

end Cryptix.CertiAkita.Shallow.ShellLink
