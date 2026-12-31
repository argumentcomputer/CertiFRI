import Cryptix.CertiAkita.AirGates
import CryptixProofs.CertiAkita.AirMle
import CryptixProofs.CertiAkita.OuterGoldilocks

/-!
# Native validity and degree of the quadratic AIR gates

A native row supplies 26 lookup cells, four Boolean flags and two
padding cells. Evaluating the gates on its embedded cells preserves the
equations exactly. Restricting a trace to one varying coordinate gives
an affine polynomial per column, so even a linear combination of all
fourteen gate values has degree at most two.
-/

namespace Cryptix.CertiAkita.OuterAir

open Fp128 OuterGoldilocks

private def Gate.base (v : ℕ → F) : Gate → F
  | .cell j => v j
  | .const c => c
  | .add a b => a.base v + b.base v
  | .sub a b => a.base v - b.base v
  | .mul a b => a.base v * b.base v

private theorem run_embed (v : ℕ → F) (e : Gate) :
    e.run (fun i => Ext.embed (v i)) = Ext.embed (e.base v) := by
  have embed_sub (x y : F) : Ext.embed (x-y) = Ext.embed x - Ext.embed y :=
    Ext.embedHom.map_sub (Ext.scalar x) (Ext.scalar y)
  induction e <;> simp only [Gate.run, Gate.base, Ext.embed_add, Ext.embed_mul, *]

private theorem raw (r : Row) :
    Gate.expressions.map (Gate.base (fun j => (cells r)[j]?.getD 0)) = r.gates := by
  rfl

/-- Every gate is the embedded native residual, in its original order. -/
theorem gates_values (r : Row) : gates (values r) = r.gates.map Ext.embed := by
  unfold gates values
  refine Eq.trans ?_ (congrArg (List.map Ext.embed) (raw r))
  rw [List.map_map]
  exact List.map_congr_left fun e _ => run_embed (fun j => (cells r)[j]?.getD 0) e

/-- This is the range membership obligation at one Boolean trace row.
Only the first 26 cells are included in the tag-16 bus. -/
def ranges (v : Values) : Prop :=
  ∀ j < 26, ∃ a : F, v j = Ext.embed a ∧ inRange a = true

theorem ranges_values (r : Row) : ranges (values r) ↔ r.cells.all inRange = true := by
  rw [List.all_eq_true, List.forall_mem_iff_getElem]
  have read (i : ℕ) (hi : i < r.cells.length) :
      values r i = Ext.embed r.cells[i] := by
    rw [values, cells, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    rfl
  constructor
  · intro ok i hi
    obtain ⟨a, h, ha⟩ := ok i (hi.trans_eq r.shape.1)
    rw [Ext.embed_injective ((read i hi).symm.trans h)]
    exact ha
  · intro ok i hi
    have lt : i < r.cells.length := hi.trans_eq r.shape.1.symm
    exact ⟨_, read i lt, ok i lt⟩

theorem gates_zero_iff (r : Row) :
    (∀ g ∈ gates (values r), g = 0) ↔ r.gates.all (· == 0) = true := by
  rw [gates_values, List.all_eq_true]
  have zero (x : F) : Ext.embed x = 0 ↔ x = 0 :=
    ⟨fun h => Ext.embed_injective h, fun h => h ▸ rfl⟩
  simp only [List.forall_mem_map, zero, beq_iff_eq]

/-- Equivalence to the actual Goldilocks multiplication witness includes
all quotient, carry and range columns. -/
theorem native_iff (r : Row) :
    ranges (values r) ∧ (∀ g ∈ gates (values r), g = 0) ↔
      ∃ x y, r = witness x y := by
  rw [ranges_values, gates_zero_iff, ← OuterGoldilocks.native_iff, Row.check, Bool.and_eq_true]

section Degree

open Polynomial

private noncomputable def Gate.poly (v : ℕ → Polynomial Ext) : Gate → Polynomial Ext
  | .cell j => v j
  | .const c => C (Ext.embed c)
  | .add a b => a.poly v + b.poly v
  | .sub a b => a.poly v - b.poly v
  | .mul a b => a.poly v * b.poly v

private theorem Gate.poly_run (v : ℕ → Polynomial Ext) (r : Ext) (e : Gate) :
    (e.poly v).eval r = e.run (fun i => (v i).eval r) := by
  induction e <;> simp only [poly, run, eval_C, eval_add, eval_sub, eval_mul, *]

private theorem Gate.poly_degree (v : ℕ → Polynomial Ext) (hv : ∀ i, (v i).natDegree ≤ 1)
    (e : Gate) : (e.poly v).natDegree ≤ e.degree := by
  induction e with
  | cell j => exact hv j
  | const c => exact (natDegree_C _).le
  | add a b ha hb => exact (natDegree_add_le ..).trans (max_le_max ha hb)
  | sub a b ha hb => exact (natDegree_sub_le ..).trans (max_le_max ha hb)
  | mul a b ha hb => exact natDegree_mul_le.trans (Nat.add_le_add ha hb)

private theorem combine_degree (lam : Ext) (v : ℕ → Polynomial Ext)
    (hv : ∀ j, (v j).natDegree ≤ 1) (es : List Gate) (degree : ∀ e ∈ es, e.degree ≤ 2) :
    ∃ p : Polynomial Ext, p.natDegree ≤ 2 ∧
      ∀ r, p.eval r = OuterRound.horner lam (es.map (Gate.run fun j => (v j).eval r)) := by
  induction es with
  | nil => exact ⟨0, by simp, fun _ => eval_zero⟩
  | cons e es ih =>
    obtain ⟨p, hp, evals⟩ := ih fun g h => degree _ (List.mem_cons_of_mem _ h)
    refine ⟨e.poly v + C lam * p, ?_, ?_⟩
    · refine (natDegree_add_le ..).trans (max_le
        ((Gate.poly_degree v hv e).trans (degree e List.mem_cons_self)) ?_)
      exact (natDegree_C_mul_le _ _).trans hp
    · intro r
      rw [eval_add, Gate.poly_run, eval_mul, eval_C, evals, List.map_cons, OuterRound.horner]

/-- The gate combination is quadratic in an arbitrary row variable.
The other coordinates may be extension-field challenges. -/
theorem gates_degree (lam : Ext) (t : Trace) (pre post : List Ext) :
    ∃ p : Polynomial Ext, p.natDegree ≤ 2 ∧
      ∀ r, p.eval r = OuterRound.horner lam (gates (row (pre ++ r :: post) t)) := by
  let col (i : ℕ) := C (eval (pre ++ 0 :: post) (t i)) +
    X * C (eval (pre ++ 1 :: post) (t i) - eval (pre ++ 0 :: post) (t i))
  have degree (i : ℕ) : (col i).natDegree ≤ 1 := by
    exact (natDegree_add_le ..).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  have restrict (r : Ext) : (fun i => (col i).eval r) = row (pre ++ r :: post) t := by
    funext i
    simp only [row, col, eval_add, eval_mul, eval_C, eval_X]
    rw [eval_affine pre post (t i) r]
    ring
  obtain ⟨p, hp, run⟩ := combine_degree lam col degree Gate.expressions
    (fun e he => (Gate.shape.2 e he).1)
  refine ⟨p, hp, fun r => ?_⟩
  rw [run, restrict]
  rfl

end Degree

end Cryptix.CertiAkita.OuterAir
