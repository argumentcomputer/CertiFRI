import CryptixProofs.CertiAkita.LinkedTrace
import CryptixProofs.CertiAkita.LinkDatabase

/-!
# Extract the exact pre-query history from an accepted recording

The initial query has no predecessor. At every later position the
ordinal and incoming link refer to the preceding answer. Reading the
recorded queries suffices to recover the prefix used by the verifier.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

variable {q : ℕ} {p : Params q} {tries : ℕ} {D : DB p tries}
  {log pre tail : List (Key p tries × Word)} {x : Key p tries} {w : Word}

theorem Linked.history (links : Linked p tries log)
    (recorded : ∀ k y, (k,y) ∈ log → D k = some y)
    (split : log = pre ++ (x,w) :: tail) : History p tries D x pre := by
  induction pre using List.reverseRecOn generalizing x w tail with
  | nil => exact history_nil (links _ _ _ _ split).1
  | append_singleton pre e ih =>
    obtain ⟨z,v⟩ := e
    have prev : log = pre ++ (z,v) :: (x,w) :: tail := by
      rw [split,List.append_assoc,List.singleton_append]
    have hentry := recorded z v (by rw [prev]; exact List.mem_append_right _ List.mem_cons_self)
    obtain ⟨hx,link⟩ := links _ _ _ _ split
    have hz := (links _ _ _ _ prev).1
    exact history_snoc (ih prev) hentry (by simp only [hx,hz,List.length_append,List.length_singleton])
      (by simpa only [List.getLast?_concat,Option.map_some,Option.getD_some] using link)

/-- A marked key is tested against the prefix strictly before its answer.
Later entries and the adversary's private registers are excluded. -/
def occurs (test : List (Key p tries × Word) → Key p tries → Word → Prop)
    (entries : List (Key p tries × Word)) : Prop :=
  ∃ before k y after, entries = before ++ (k,y) :: after ∧ test before k y

theorem occurs.record {test : List (Key p tries × Word) → Key p tries → Word → Prop}
    (h : occurs test log) (links : Linked p tries log)
    (recorded : ∀ k y, (k,y) ∈ log → D k = some y) :
    ∃ before k y, History p tries D k before ∧ D k = some y ∧ test before k y := by
  obtain ⟨before,k,y,after,split,hit⟩ := h
  exact ⟨before,k,y,links.history recorded split,
    recorded k y (by rw [split]; exact List.mem_append_right _ List.mem_cons_self),hit⟩

/-- Locate the corresponding cut in the original query stream, even
if multiple messages have the same image under the projection. -/
theorem cut_map {α β : Type} (f : α → β) {xs : List α} {left : List β}
    {y : β} {right : List β} (h : xs.map f = left ++ y :: right) :
    ∃ pre x post, xs = pre ++ x :: post ∧ pre.map f = left ∧ f x = y ∧ post.map f = right := by
  induction left generalizing xs with
  | nil =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have eq := List.cons.inj h
      exact ⟨[],x,xs,rfl,rfl,eq.1,eq.2⟩
  | cons b bs ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      have eq := List.cons.inj h
      obtain ⟨pre,x,post,hxs,hpre,hx,hpost⟩ := ih eq.2
      exact ⟨a::pre,x,post,by rw [hxs, List.cons_append],
        by rw [List.map_cons,eq.1,hpre],hx,hpost⟩

end Cryptix.CertiAkita.OracleReplay.Tagged
