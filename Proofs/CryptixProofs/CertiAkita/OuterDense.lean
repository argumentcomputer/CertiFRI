import CryptixProofs.CertiAkita.OuterChain

/-!
# Correctness of dense quadratic-field sum-check messages

The prover interpolates the next Boolean sum using distinct field nodes.
Each recursive call divides only at nodes different from its anchor.
The two endpoint evaluations then determine the omitted linear term
from the incoming claim.
-/

namespace Cryptix.CertiAkita.OuterRound

open Fp128 Polynomial

theorem bump_length (x b : Ext) (cs : List Ext) :
    (bump x b cs).length = cs.length + 1 := by
  induction cs generalizing b with
  | nil => rfl
  | cons a cs ih => rw [bump, List.length_cons, ih, List.length_cons]

/-- The list operation multiplies by the monic factor and adds the
value at the current node. -/
theorem polynomial_bump (x b : Ext) (cs : List Ext) :
    polynomial (bump x b cs) = C b + (X - C x) * polynomial cs := by
  induction cs generalizing b with
  | nil => simp [bump, polynomial]
  | cons a cs ih =>
    rw [bump, polynomial, ih, polynomial, map_sub, map_mul]
    ring

theorem bump_eval (x b : Ext) (cs : List Ext) (r : Ext) :
    horner r (bump x b cs) = b + (r-x) * horner r cs := by
  rw [← polynomial_eval, polynomial_bump, eval_add, eval_C, eval_mul,
    eval_sub, eval_X, eval_C, polynomial_eval]

theorem interpolate_length (xs : List Ext) (f : Ext → Ext) :
    (interpolate xs f).length = xs.length := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => rw [interpolate, bump_length, ih, List.length_cons]

/-- The divided differences on the tail never need the value of the
quotient at the anchor itself. -/
theorem interpolate_node (xs : List Ext) (f : Ext → Ext) (nd : xs.Nodup)
    (r : Ext) (hr : r ∈ xs) : horner r (interpolate xs f) = f r := by
  induction xs generalizing f with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨hx, tail⟩ := List.nodup_cons.mp nd
    rw [interpolate, bump_eval]
    rcases List.mem_cons.mp hr with rfl | mem
    · simp
    · have ne : r ≠ x := fun h => hx (h ▸ mem)
      rw [ih _ tail mem, mul_div_cancel₀ _ (sub_ne_zero.mpr ne)]
      ring

theorem interpolate_degree (x : Ext) (xs : List Ext) (f : Ext → Ext) :
    (polynomial (interpolate (x :: xs) f)).natDegree ≤ xs.length := by
  induction xs generalizing x f with
  | nil => simp [interpolate, bump, polynomial]
  | cons y ys ih =>
    rw [interpolate, polynomial_bump, List.length_cons, Nat.add_comm]
    refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
    exact Nat.add_le_add (natDegree_X_sub_C_le x) (ih y _)

/-- Agreement at the nodes determines the entire interpolated polynomial
under the stated degree bound. -/
theorem interpolate_eq (xs : List Ext) (f : Ext → Ext) (nd : xs.Nodup)
    (p : Polynomial Ext) (hp : p.natDegree < xs.length)
    (evals : ∀ r ∈ xs, p.eval r = f r) : polynomial (interpolate xs f) = p := by
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ xs.toFinset
  · intro r hr
    have h := List.mem_toFinset.mp hr
    rw [polynomial_eval, interpolate_node xs f nd r h, evals r h]
  · rw [List.toFinset_card_of_nodup nd]
    refine max_lt ?_ hp
    cases xs with
    | nil => exact (Nat.not_lt_zero _ hp).elim
    | cons x xs => exact Nat.lt_succ_of_le (interpolate_degree x xs f)

theorem interpolate_eval (xs : List Ext) (f : Ext → Ext) (nd : xs.Nodup)
    (p : Polynomial Ext) (hp : p.natDegree < xs.length)
    (evals : ∀ r, p.eval r = f r) (r : Ext) : horner r (interpolate xs f) = f r := by
  rw [← polynomial_eval, interpolate_eq xs f nd p hp (fun t _ => evals t), evals]

private theorem omit_width (cs : List Ext) (h : 2 ≤ cs.length) :
    (omitLinear cs).higher.length + 2 = cs.length := by
  match cs with
  | [] | [_] => simp at h
  | _ :: _ :: _ => rfl

/-- Restoring the omitted coefficient with the honest sum preserves
every evaluation, even when the polynomial has leading zeroes. -/
theorem omitLinear_next (cs : List Ext) (h : 2 ≤ cs.length) (r : Ext) :
    (omitLinear cs).next (horner 0 cs + horner 1 cs) r = horner r cs := by
  match cs with
  | [] | [_] => simp at h
  | c :: b :: cs =>
    simp only [omitLinear, Message.next, Message.linear, horner, zero_mul, one_mul]
    ring

private theorem enough (s : Stage) (g : Ext → Ext) :
    2 ≤ (interpolate s.nodes g).length := by
  rw [interpolate_length, s.nodes_length]
  cases s <;> decide

variable (s : Stage) (n : ℕ) (f : List Ext → Ext) (past : List Ext)

/-- Every dense message has the precise width required by the codec. -/
theorem denseMessage_width (claim : Ext) :
    (denseMessage s n f past claim).higher.length + 1 = s.degree := by
  let g := fun r => cube f (n-past.length-1) (past ++ [r])
  have h := omit_width _ (enough s g)
  rw [interpolate_length, s.nodes_length] at h
  exact Nat.succ.inj h

/-- At an arbitrary next challenge, an honest message advances the
claim to the sum over the remaining Boolean suffix. -/
theorem denseMessage_next (j : ℕ) (len : past.length + (j+1) = n)
    (hf : LowDegree s n f) (r : Ext) :
    (denseMessage s n f past (cube f (j+1) past)).next (cube f (j+1) past) r =
      cube f j (past ++ [r]) := by
  obtain ⟨p, degree, evals⟩ := hf past j len
  let g := fun t => cube f j (past ++ [t])
  have hp : p.natDegree < s.nodes.length := by
    rw [s.nodes_length]
    exact Nat.lt_succ_of_le degree
  have eval := interpolate_eval s.nodes g s.nodes_nodup p hp evals
  have claim : cube f (j+1) past =
      horner 0 (interpolate s.nodes g) + horner 1 (interpolate s.nodes g) := by
    rw [eval, eval, cube]
  unfold denseMessage
  rw [show n-past.length-1 = j by omega, claim, omitLinear_next _ (enough s g)]
  exact eval r

end Cryptix.CertiAkita.OuterRound
