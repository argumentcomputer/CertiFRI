import CryptixProofs.CertiFRI.Qrom.StdEquiv

/-!
# Ordered verifier query traces

Each invocation occupies one position, including repeated keys. Agreement
with the finite answer register of the reversible verifier is pointwise.
-/

namespace Cryptix.CertiAkita.OracleReplay

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom

variable {X Y α β : Type}

/-- All queries in execution order, with the actual answers used. -/
def trace (H : X → Y) : OracleComp (fun _ : X => Y) α → List (X × Y)
  | .pure _ => []
  | .queryBind x k => (x, H x) :: trace H (k (H x))

theorem trace_bind (H : X → Y) (c : OracleComp (fun _ : X => Y) α)
    (g : α → OracleComp (fun _ : X => Y) β) :
    trace H (c.bind g) = trace H c ++ trace H (g (c.run H)) := by
  induction c with
  | pure a => rfl
  | queryBind x k ih =>
    simp only [OracleComp.queryBind_bind, trace, ih, List.cons_append, OracleComp.run_queryBind]

theorem trace_length_le (H : X → Y) (c : OracleComp (fun _ : X => Y) α)
    {Nv : ℕ} (hb : c.QueryBound Nv) : (trace H c).length ≤ Nv := by
  induction c generalizing Nv with
  | pure a => exact Nat.zero_le _
  | queryBind x k ih =>
    cases Nv with
    | zero => exact False.elim hb
    | succ n =>
      simp only [trace, List.length_cons]
      exact Nat.succ_le_succ (ih _ (hb (H x)))

/-- Any completion of the recorded answers yields the identical result. -/
theorem run_of_trace (H G : X → Y) (c : OracleComp (fun _ : X => Y) α)
    (h : ∀ x y, (x, y) ∈ trace H c → G x = y) : c.run G = c.run H := by
  induction c with
  | pure a => rfl
  | queryBind x k ih =>
    rw [OracleComp.run_queryBind, OracleComp.run_queryBind, h x (H x) (by simp [trace])]
    exact ih _ fun z y hz => h z y (List.mem_cons_of_mem _ hz)

private def nextAt (ans : ℕ → Y) (i j : ℕ) (c : OracleComp (fun _ : X => Y) α) :
    Option X :=
  match replayCompAt ans i j c with
  | .pure _ => none
  | .queryBind x _ => some x

private theorem trace_aux (H : X → Y) (ans : ℕ → Y) (idx k : ℕ)
    (c : OracleComp (fun _ : X => Y) α)
    (h : ∀ j ≤ k, ∀ x, nextAt ans idx j c = some x → ans (idx+j) = H x) :
    (trace H c)[k]? = (nextAt ans idx k c).map (fun x => (x, ans (idx+k))) := by
  induction k generalizing idx c with
  | zero =>
    cases c with
    | pure => rfl
    | queryBind x g =>
      have hh := h 0 le_rfl x rfl
      simp only [trace, List.getElem?_cons_zero, nextAt, replayCompAt, Option.map_some, hh]
  | succ k ih =>
    cases c with
    | pure => simp [trace, nextAt, replayCompAt]
    | queryBind x g =>
      have hh : ans idx = H x := h 0 (Nat.zero_le _) x rfl
      have step (j : ℕ) : nextAt ans idx (j+1) (.queryBind x g) =
          nextAt ans (idx+1) j (g (H x)) := by
        simp only [nextAt, replayCompAt, hh]
      rw [trace, List.getElem?_cons_succ, step, show idx+(k+1) = idx+1+k by omega]
      apply ih
      intro j hj y he
      rw [show idx+1+j = idx+(j+1) by omega]
      exact h (j+1) (by omega) y ((step j).trans he)

/-- A trace position agrees with the query and answer read by the
reversible verifier. This also covers positions after early rejection. -/
theorem trace_of_nextQueryAt (H : X → Y) (ans : ℕ → Y)
    (c : OracleComp (fun _ : X => Y) α) {Nv : ℕ}
    (hStep : ∀ k < Nv, ∀ x, nextQueryAt ans k c = some x → ans k = H x)
    (k : ℕ) (hk : k < Nv) :
    (trace H c)[k]? = (nextQueryAt ans k c).map (fun x => (x, ans k)) := by
  have h := trace_aux H ans 0 k c (fun j hj x he => by
    rw [Nat.zero_add]
    exact hStep j (lt_of_le_of_lt hj hk) x he)
  rw [Nat.zero_add] at h
  exact h

theorem trace_mem_query (H : X → Y) (ans : ℕ → Y)
    (c : OracleComp (fun _ : X => Y) α) {Nv : ℕ} (hb : c.QueryBound Nv)
    (hStep : ∀ k < Nv, ∀ x, nextQueryAt ans k c = some x → ans k = H x)
    {x : X} {y : Y} (h : (x,y) ∈ trace H c) :
    ∃ k < Nv, nextQueryAt ans k c = some x ∧ ans k = y := by
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem h
  have hlt := lt_of_lt_of_le hk (trace_length_le H c hb)
  have hslot := trace_of_nextQueryAt H ans c hStep k hlt
  rw [List.getElem?_eq_getElem hk, he] at hslot
  obtain ⟨x', hx', hxy⟩ := Option.map_eq_some_iff.mp hslot.symm
  exact ⟨k, hlt, hx'.trans (congrArg some (Prod.mk.inj hxy).1), (Prod.mk.inj hxy).2⟩

end Cryptix.CertiAkita.OracleReplay
