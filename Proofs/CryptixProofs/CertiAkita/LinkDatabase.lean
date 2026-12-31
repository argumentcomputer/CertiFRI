import CryptixProofs.CertiAkita.OracleReplayTagged

/-!
# Histories in the tagged verifier database

The ordinal in a key fixes how many replies preceded it. Each successor
key carries the linking half of the previous reply. A history ends just
before its key, so no lookup at that key is needed to certify the prefix.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

variable {q : ℕ}

abbrev DB (p : Params q) (tries : ℕ) := Key p tries → Option Word

/-- All entries preceding a key in order, starting at ordinal zero. -/
inductive History (p : Params q) (tries : ℕ) (D : DB p tries) :
    Key p tries → List (Key p tries × Word) → Prop where
  | nil {x : Key p tries} (zero : x.1.val = 0) : History p tries D x []
  | snoc {x z : Key p tries} {w : Word} {pre : List (Key p tries × Word)}
      (h : History p tries D z pre) (entry : D z = some w)
      (succ : x.1.val = z.1.val + 1) (link : x.2.1 = w.1) :
      History p tries D x (pre ++ [(z,w)])

variable {p : Params q} {tries : ℕ} {D D' : DB p tries} {x z : Key p tries} {w v : Word}
  {pre pre' : List (Key p tries × Word)}

theorem history_nil (zero : x.1.val = 0) : History p tries D x [] := .nil zero

theorem history_snoc (h : History p tries D z pre) (entry : D z = some w)
    (succ : x.1.val = z.1.val + 1) (link : x.2.1 = w.1) :
    History p tries D x (pre ++ [(z,w)]) := .snoc h entry succ link

theorem history_length (h : History p tries D x pre) : pre.length = x.1.val := by
  induction h with
  | nil zero => exact zero.symm
  | snoc _ _ succ _ ih => rw [List.length_append, List.length_singleton, ih, succ]

/-- Distinct entries cannot both supply a given link when the outgoing
linking halves in the database are injective. -/
theorem history_unique
    (inj : ∀ a b u v, D a = some u → D b = some v → u.1 = v.1 → a = b)
    (h : History p tries D x pre) (h' : History p tries D x pre') : pre = pre' := by
  induction h generalizing pre' with
  | nil zero =>
    cases h' with
    | nil => rfl
    | snoc _ _ succ _ => omega
  | @snoc x z w prev _ entry succ link ih =>
    cases h' with
    | nil zero => omega
    | @snoc _ z' w' prev' before entry' _ link' =>
      obtain rfl := inj z z' w w' entry entry' (link.symm.trans link')
      obtain rfl := Option.some.inj (entry.symm.trans entry')
      rw [ih before]

theorem history_mono (ext : ∀ t a, D t = some a → D' t = some a)
    (h : History p tries D x pre) : History p tries D' x pre := by
  induction h with
  | nil zero => exact .nil zero
  | snoc _ entry succ link ih => exact .snoc ih (ext _ _ entry) succ link

open scoped Classical

private theorem history_remove_later (ord : z.1.val ≤ x.1.val)
    (h : History p tries (Function.update D x (some w)) z pre) :
    History p tries D z pre := by
  induction h with
  | nil zero => exact .nil zero
  | @snoc t r a prev _ entry succ link ih =>
    have lt : r.1.val < x.1.val := by omega
    have ne : r ≠ x := fun e => lt.ne (congrArg (fun k : Key p tries => k.1.val) e)
    rw [Function.update_of_ne ne] at entry
    exact .snoc (ih lt.le) entry succ link

/-- An answer at the key being checked cannot supply its own history. -/
theorem history_remove_self (h : History p tries (Function.update D x (some w)) x pre) :
    History p tries D x pre := history_remove_later le_rfl h

/-- A new reply can complete the history of an old entry only if its
link matches an incoming link already in the database. -/
theorem history_remove_other (entry : D z = some v)
    (fresh : ∀ t a, D t = some a → w.1 ≠ t.2.1)
    (h : History p tries (Function.update D x (some w)) z pre) :
    History p tries D z pre := by
  induction h generalizing v with
  | nil zero => exact .nil zero
  | @snoc t r a prev _ found succ link ih =>
    have ne : r ≠ x := by
      rintro rfl
      rw [Function.update_self, Option.some.injEq] at found
      exact fresh t _ entry (found ▸ link.symm)
    rw [Function.update_of_ne ne] at found
    exact .snoc (ih found) found succ link

end Cryptix.CertiAkita.OracleReplay.Tagged
