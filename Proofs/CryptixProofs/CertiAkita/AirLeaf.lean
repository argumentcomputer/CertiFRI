import Cryptix.CertiAkita.AirLeaf
import CryptixProofs.CertiAkita.AirMle
import CryptixProofs.CertiAkita.OuterReference

/-!
# Reconstructing the GKR leaf from row evaluations

The active slot numerator is one and its denominator is affine in one
trace cell. Thus row interpolation commutes with forming a slot. The
six empty columns contribute the fixed pair (0,1) on the whole cube.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGkr OuterLogUp

private theorem components (xs : List Ext) (f : ℕ → Node) :
    evaluate xs f =
      ⟨eval xs (fun i => (f i).num), eval xs (fun i => (f i).den)⟩ := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [evaluate, ih, eval, eval]
    rfl

private theorem evaluate_congr (xs : List Ext) {f g : ℕ → Node}
    (h : ∀ i < 2^xs.length, f i = g i) : evaluate xs f = evaluate xs g := by
  rw [components, components]
  exact congrArg₂ Node.mk (eval_congr xs fun i hi => congrArg Node.num (h i hi))
    (eval_congr xs fun i hi => congrArg Node.den (h i hi))

private theorem evaluate_append (xs ys : List Ext) (f : ℕ → Node) :
    evaluate (xs ++ ys) f =
      evaluate ys (fun j => evaluate xs (fun i => f (2^xs.length*j+i))) := by
  rw [components, eval_append, eval_append, components ys]
  simp only [components]

variable (ctx : Context)

/-- Within a slot the trace enters in exactly one scalar coordinate. -/
theorem slot_eq (j : ℕ) (x : Ext) :
    group ctx.alpha ctx.beta (slot j x) =
      if j < 26 then ⟨1, ctx.alpha - (Ext.embed 16 + ctx.beta*x)⟩ else emptyLeaf := by
  by_cases hj : j < 26
  · simp [slot, hj, group, binary, emptyLeaf, OuterLogUp.leaf, signed, fingerprint]
    rfl
  · simp [slot, hj, group]

theorem slot_linear (j : ℕ) (r a b : Ext) :
    group ctx.alpha ctx.beta (slot j ((1-r)*a+r*b)) =
      foldPair r (group ctx.alpha ctx.beta (slot j a)) (group ctx.alpha ctx.beta (slot j b)) := by
  simp only [slot_eq]
  split <;> simp only [foldPair, emptyLeaf, Node.mk.injEq] <;> constructor <;> ring

private theorem row_slot (j : ℕ) (z : List Ext) (f : Values) :
    evaluate z (fun i => group ctx.alpha ctx.beta (slot j (f i))) =
      group ctx.alpha ctx.beta (slot j (eval z f)) := by
  induction z generalizing f with
  | nil => rfl
  | cons x z ih =>
    rw [evaluate, eval, ← ih]
    exact congrArg (evaluate z) (funext fun _ => (slot_linear ctx _ _ _ _).symm)

/-- The low coordinates address rows within a column. This equation
only accesses elements in the actual array. -/
theorem packed_slot (n : ℕ) (t : Trace) {j i : ℕ} (hj : j < 32) (hi : i < 2^n) :
    V2.leaves ctx (groups n t) (2^n*j+i) =
      group ctx.alpha ctx.beta (slot j (t j i)) := by
  have off : 2^n*j+i < 2^(n+5) := by
    rw [pow_add]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hi _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj)
  rw [V2.leaves, lookup, Array.getD, dite_eq_left (by simpa using off :
    2^n*j+i < ((groups n t).map (group ctx.alpha ctx.beta)).size)]
  change ((groups n t).map (group ctx.alpha ctx.beta))[2^n*j+i]'(by simpa using off) = _
  simp only [Array.getElem_map, groups, Array.getElem_ofFn]
  simp only [packed, Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt hi, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

/-- Direct reduction to row evaluations, for arbitrary off-cube row
and column challenges. -/
theorem leaf_eval (z col : List Ext) (t : Trace) (hc : col.length = 5) :
    evaluate (z ++ col) (V2.leaves ctx (groups z.length t)) = leaf ctx col (row z t) := by
  rw [evaluate_append, leaf]
  apply evaluate_congr
  intro j hj
  rw [hc] at hj
  rw [row, ← row_slot]
  exact evaluate_congr z fun i hi => packed_slot ctx z.length t hj hi

/-- All slots with indices at least 26 are independent of the input values. -/
theorem leaf_congr26 (col : List Ext) (v w : Values) (same : ∀ j < 26, v j = w j) :
    leaf ctx col v = leaf ctx col w := by
  apply congrArg (evaluate col)
  funext j
  by_cases hj : j < 26
  · rw [same j hj]
  · simp [slot, hj]

theorem leaf_congr (col : List Ext) (v w : Values) (hc : col.length = 5)
    (same : ∀ j < 32, v j = w j) : leaf ctx col v = leaf ctx col w := by
  apply evaluate_congr
  intro j hj
  rw [hc] at hj
  rw [same j hj]

/-- Both output columns are affine in each row coordinate independently. -/
theorem leaf_affine (col pre post : List Ext) (t : Trace) (r : Ext) :
    leaf ctx col (row (pre ++ r :: post) t) =
      foldPair r (leaf ctx col (row (pre ++ 0 :: post) t))
        (leaf ctx col (row (pre ++ 1 :: post) t)) := by
  rw [leaf, leaf, leaf, ← evaluate_fold]
  apply congrArg (evaluate col)
  funext j
  simp only [row, eval_affine pre post (t j) r, slot_linear]

end Cryptix.CertiAkita.OuterAir
