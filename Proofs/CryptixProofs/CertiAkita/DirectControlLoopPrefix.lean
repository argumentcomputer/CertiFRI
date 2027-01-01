import CryptixProofs.CertiAkita.DirectControlLoopProgram

/-!
# Invariants of the retained reply prefix

Queries after completion cannot change the output. Before completion
the state only grows by appending a single word. Once a different
word has been retained, no later branch can restore the target list.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Loop

open TraceLine (Hash)
open scoped Classical

variable {I Y : Type} {m q : ℕ}

theorem position_val (acc : List Y) (live : acc.length < m+1) :
    (position m acc).val = acc.length := by
  rw [position,dite_eq_left live]

theorem update_none (m : ℕ) (acc : List Y) : update m acc none = acc := by
  unfold update
  split <;> rfl

theorem update_some (acc : List Y) (y : Y) (live : acc.length < m+1) :
    update m acc (some y) = acc ++ [y] := by
  rw [update,ite_eq_left live]

theorem update_full (acc : List Y) (y : Option Y) (full : m+1 ≤ acc.length) :
    update m acc y = acc := ite_eq_right (not_lt.mpr full)

theorem update_prefix (m : ℕ) (acc : List Y) (y : Option Y) :
    ∃ zs, update m acc y = acc ++ zs := by
  by_cases live : acc.length < m+1
  · cases y with
    | none => exact ⟨[],by rw [update_none,List.append_nil]⟩
    | some y => exact ⟨[y],update_some acc y live⟩
  · exact ⟨[],by rw [update_full _ _ (not_lt.mp live),List.append_nil]⟩

def indicator (target out : List Y) : ℝ := if out = target then 1 else 0

variable (step : Law (I × Fin (m+1)) (Option Y)) (has : Can q step)
    (i : I) (H : Hash)

include has

theorem full_run (R : ℕ) (acc : List Y) (f : List Y → ℝ) (full : m+1 ≤ acc.length) :
    run step R (i,acc) H f = f acc := by
  induction R with
  | zero => rfl
  | succ R ih =>
    simp only [run,update_full acc _ full,ih]
    exact has.constant _ H _

theorem prefix_run (R : ℕ) (acc : List Y) (f : List Y → ℝ) (c : ℝ)
    (same : ∀ zs, f (acc ++ zs) = c) :
    run step R (i,acc) H f = c := by
  induction R generalizing acc with
  | zero =>
    change f acc = c
    simpa only [List.append_nil] using same []
  | succ R ih =>
    have done (reply : Option Y) : run step R (i,update m acc reply) H f = c := by
      apply ih
      intro zs
      obtain ⟨suffix,eq⟩ := update_prefix m acc reply
      rw [eq,List.append_assoc]
      exact same _
    simp only [run,done]
    exact has.constant _ H _

theorem wrong_head (R : ℕ) (acc : List Y) {k : ℕ} (ys : Fin (k+1) → Y) (y : Y)
    (ne : y ≠ ys 0) :
    run step R (i,acc ++ [y]) H (indicator (acc ++ List.ofFn ys)) = 0 := by
  apply prefix_run step has
  intro zs
  apply ite_eq_right
  intro eq
  rw [List.append_assoc,List.singleton_append,List.ofFn_succ] at eq
  exact ne (List.cons.inj (List.append_cancel_left eq)).1

end Cryptix.CertiAkita.Direct.Control.Loop
