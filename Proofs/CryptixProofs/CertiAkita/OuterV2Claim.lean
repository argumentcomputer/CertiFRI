import Cryptix.CertiAkita.OuterV2Pinned
import CryptixProofs.CertiAkita.OuterLogUp
import Mathlib.Tactic.Abel

/-!
# The public value of the pinned 32-group LogUp table

Each signed auxiliary term has an opposite copy in the other half.
The remaining public term with multiplicity −2 determines its
denominator, hence its single field coordinate. This argument concerns
the exact rational identity computed from the whole fixed table.
-/

namespace Cryptix.CertiAkita.OuterGkr.V2.Pinned

open Fp128 Fp128.Ext OuterLogUp

private theorem layout :
    groups.toList.flatten =
      a :: ((List.range 15).map (entry 1) ++ [entry 1 15] ++
        (List.range 15).map (entry (-1)) ++ [b,entry (-1) 15]) := rfl

private theorem opposite (alpha beta : Ext) (j : ℕ) :
    (↑(entry (-1) j).mult : K) / denominator alpha beta (entry (-1) j) =
      -((↑(entry 1 j).mult : K) / denominator alpha beta (entry 1 j)) := by
  change ((↑(-(1 : ℤ)) : K) / denominator alpha beta (entry 1 j)) = _
  rw [Int.cast_neg, neg_div]
  rfl

private theorem sum_opposite (alpha beta : Ext) (js : List ℕ) :
    total alpha beta (js.map (entry (-1))) = -total alpha beta (js.map (entry 1)) := by
  unfold total
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, opposite, ih]
    abel

/-- Pair cancellation holds at arbitrary common challenges. Rejection
of poles is imposed separately by the root checker. -/
theorem paired_total (alpha beta : Ext) :
    total alpha beta groups.toList.flatten = total alpha beta [a,b] := by
  have pairs := sum_opposite alpha beta (List.range 15)
  unfold total at pairs ⊢
  rw [layout]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, pairs, opposite]
  abel

private theorem value_denom (v : Ext) :
    denominator (Ext.embed 12) Ext.u {b with vals := [v]} =
      toK (Ext.embed 12) - ((b.tag : K) + toK Ext.u * toK v) := by
  simp only [denominator, List.foldr_cons, List.foldr_nil, mul_zero, add_zero]

/-- The exact LogUp equation pins the full extension-field value, with
no restriction to inputs in the embedded base field. -/
theorem value_unique (v den : Ext)
    (h : OuterLogUp.verify (ctx v).alpha (ctx v).beta 5 groups
      (ctx v).publicEntries den = true) : v = Ext.embed 6 := by
  have eq := ((OuterLogUp.verify_iff ..).mp h).2.2.2.2
  change total (Ext.embed 12) Ext.u groups.toList.flatten =
    total (Ext.embed 12) Ext.u [a,{b with vals := [v]}] at eq
  rw [paired_total] at eq
  simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, add_right_inj, div_eq_mul_inv] at eq
  have weight : (b.mult : K) ≠ 0 := by
    rw [← signed_eq, toK_nonzero]
    decide +kernel
  have hd : denominator (Ext.embed 12) Ext.u {b with vals := [v]} =
      denominator (Ext.embed 12) Ext.u {b with vals := [Ext.embed 6]} :=
    inv_injective (mul_left_cancel₀ weight eq.symm)
  rw [value_denom, value_denom, sub_right_inj, add_right_inj] at hd
  have unit : toK Ext.u ≠ 0 := by rw [toK_nonzero]; decide +kernel
  exact toK_injective (mul_left_cancel₀ unit hd)

/-- Leading denominator of the five-bit fixture. -/
def honestDen : Ext :=
  ⟨184220362144334502357766373044846993523,122225165968228326519096143629701202803⟩

theorem honest_product :
    toK honestDen = product (Ext.embed 12) Ext.u groups.toList.flatten := by
  rw [← group_product]
  exact congrArg toK (by decide +kernel)

/-- A nonzero product checks every trace denominator, including both
terms sent to the public boundary. -/
theorem honest :
    OuterLogUp.verify (ctx (Ext.embed 6)).alpha (ctx (Ext.embed 6)).beta 5 groups
      (ctx (Ext.embed 6)).publicEntries honestDen = true := by
  have clear : Clear (Ext.embed 12) Ext.u groups.toList.flatten := by
    rw [← product_ne_zero, ← honest_product, toK_nonzero]
    decide +kernel
  apply (OuterLogUp.verify_iff ..).mpr
  refine ⟨rfl,clear,?_,honest_product,paired_total _ _⟩
  change PublicClear (Ext.embed 12) Ext.u [a,b]
  intro e he _
  apply clear
  rw [layout]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)

theorem table_iff (v den : Ext) :
    OuterLogUp.verify (ctx v).alpha (ctx v).beta 5 groups (ctx v).publicEntries den = true ↔
      v = Ext.embed 6 ∧ den = honestDen := by
  constructor
  · intro h
    have hd := ((OuterLogUp.verify_iff ..).mp h).2.2.2.1
    exact ⟨value_unique v den h, toK_injective (hd.trans honest_product.symm)⟩
  · rintro ⟨rfl,rfl⟩
    exact honest

end Cryptix.CertiAkita.OuterGkr.V2.Pinned
