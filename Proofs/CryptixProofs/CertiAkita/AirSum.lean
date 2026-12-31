import Cryptix.CertiAkita.AirRelation
import CryptixProofs.CertiAkita.AirMle
import CryptixProofs.CertiAkita.AirLeaf
import CryptixProofs.CertiAkita.AirGates

/-!
# Exact initial sum of the combined AIR reduction

Evaluate the two equality-weighted Boolean sums independently. The
LogUp slot is affine in its cell. For the quadratic gates the residuals
are computed at Boolean rows before interpolating their columns.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128
open OuterLogUp (mix)
open OuterRound (cube horner)
open OuterGkr (equality)

private theorem cube_add (f g : List Ext → Ext) (n : ℕ) (pre : List Ext) :
    cube (fun xs => f xs + g xs) n pre = cube f n pre + cube g n pre := by
  induction n generalizing pre with
  | zero => rfl
  | succ n ih =>
    simp only [cube, ih]
    ring

private theorem cube_head (x c : Ext) (f g : List Ext → Ext)
    (h : ∀ xs, f (x :: xs) = c * g xs) (n : ℕ) (pre : List Ext) :
    cube f n (x :: pre) = c * cube g n pre := by
  induction n generalizing pre with
  | zero => exact h pre
  | succ n ih => simp only [cube, List.cons_append, ih, mul_add]

private def weighted (xs : List Ext) (t : Trace) (f : Values → Ext) (p : List Ext) :=
  equality xs p * f (row p t)

/-- On Boolean points each column evaluation selects the same row.
No linearity of the row function is needed for this step. -/
private theorem weighted_sum (xs : List Ext) (t : Trace) (f : Values → Ext) :
    cube (weighted xs t f) xs.length [] = eval xs (fun i => f (fun j => t j i)) := by
  induction xs generalizing t with
  | nil =>
    simp [cube, weighted, equality, eval]
    rfl
  | cons x xs ih =>
    have low (p : List Ext) : weighted (x :: xs) t f (0 :: p) =
        (1-x) * weighted xs (fun j i => t j (2*i)) f p := by
      have pick : row (0 :: p) t = row p (fun j i => t j (2*i)) := by
        funext j
        simp [row, eval]
      simp [weighted, equality, pick, mul_assoc]
    have high (p : List Ext) : weighted (x :: xs) t f (1 :: p) =
        x * weighted xs (fun j i => t j (2*i+1)) f p := by
      have pick : row (1 :: p) t = row p (fun j i => t j (2*i+1)) := by
        funext j
        simp [row, eval]
      simp [weighted, equality, pick, mul_assoc]
    rw [List.length_cons, cube, List.nil_append, List.nil_append,
      cube_head _ _ _ _ low, cube_head _ _ _ _ high, ih, ih, eval]
    exact (eval_linear xs (1-x) x _ _).symm

private theorem mix_affine (ctx : OuterGkr.Context) (col : List Ext)
    (lam r : Ext) (v w : Values) :
    mix lam (leaf ctx col (fun j => (1-r)*v j + r*w j)) =
      (1-r)*mix lam (leaf ctx col v) + r*mix lam (leaf ctx col w) := by
  have pair : leaf ctx col (fun j => (1-r)*v j + r*w j) =
      OuterGkr.foldPair r (leaf ctx col v) (leaf ctx col w) := by
    rw [leaf, leaf, leaf, ← OuterGkr.evaluate_fold]
    exact congrArg (OuterGkr.evaluate col) (funext fun j => slot_linear ctx j r (v j) (w j))
  rw [pair]
  simp only [mix, OuterGkr.foldPair]
  ring

private theorem mix_row (ctx : OuterGkr.Context) (col xs : List Ext) (lam : Ext) (t : Trace) :
    eval xs (fun i => mix lam (leaf ctx col (fun j => t j i))) =
      mix lam (leaf ctx col (row xs t)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [eval]
    refine Eq.trans ?_ (ih (fun j i => (1-x)*t j (2*i) + x*t j (2*i+1)))
    apply congrArg (eval xs)
    funext i
    exact (mix_affine ctx col lam x _ _).symm

private theorem gate_columns (t : Trace) (i : ℕ) :
    (List.range 14).map (fun j => gateColumn t j i) = gates (fun j => t j i) := by
  apply List.ext_getElem (by simp [gates_length])
  intro j _ hj
  rw [List.getElem_map, List.getElem_range, gateColumn, List.getElem?_eq_getElem hj]
  rfl

private theorem horner_columns (ys : List Ext) (lam : Ext) (t : Trace) (js : List ℕ) :
    eval ys (fun i => horner lam (js.map (fun j => gateColumn t j i))) =
      horner lam (js.map (fun j => eval ys (gateColumn t j))) := by
  induction js with
  | nil =>
    simpa [horner] using eval_linear ys 0 0 (fun _ => 0) (fun _ => 0)
  | cons j js ih =>
    simp only [List.map_cons, horner]
    rw [← ih]
    simpa only [one_mul] using eval_linear ys 1 lam (gateColumn t j)
      (fun i => horner lam (js.map (fun k => gateColumn t k i)))

private theorem gate_sum (ys : List Ext) (lam : Ext) (t : Trace) :
    eval ys (fun i => lam * lam * horner lam (gates (fun j => t j i))) =
      lam * lam * horner lam (residual ys t) := by
  rw [residual, ← horner_columns]
  simp only [gate_columns]
  simpa only [zero_mul, add_zero] using eval_linear ys (lam*lam) 0
    (fun i => horner lam (gates (fun j => t j i))) (fun _ => 0)

/-- The first two coefficients mix the GKR leaf numerator and denominator.
The next fourteen coefficients are the multilinear gate residuals. -/
theorem summand_sum (ctx : OuterGkr.Context) {n : ℕ} (h : Head n) (ys : List Ext)
    (size : ys.length = n) (lam : Ext) (t : Trace) :
    cube (summand ctx h ys lam t) n [] =
      mix lam (OuterGkr.evaluate h.state.point (OuterGkr.V2.leaves ctx (groups n t))) +
      lam * lam * horner lam (residual ys t) := by
  let f := fun v => mix lam (leaf ctx h.col v)
  let g := fun v => lam * lam * horner lam (gates v)
  have left := weighted_sum h.z t f
  have right := weighted_sum ys t g
  rw [h.z_length] at left
  rw [size] at right
  change cube (fun p => weighted h.z t f p + weighted ys t g p) n [] = _
  rw [cube_add, left, right]
  dsimp only [f,g]
  rw [mix_row, gate_sum, ← leaf_eval ctx h.z h.col t h.col_length, h.point, h.z_length]

end Cryptix.CertiAkita.OuterAir
