import CryptixProofs.CertiAkita.DirectFoldOrder

/-!
# Public right hand sides for the direct fold

Only 33 of the lower positions have a nonzero public target.
The affine offset from signed nibble packing belongs to the
left side of the first fold.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open QuadSuccessor.Radix16.Fusion (PathIndex pathOrder)

def pay (w : ℕ → L) (start : ℕ) (img : Image) : L :=
  ∑ i : Fin 16, w (start+i.val) * model (QuadField.embed img[i.val]!)

def publicValue (w : ℕ → L) (y : E) (cm op : Image) : L :=
  w 608 * model y + (pay w 288 cm + pay w 592 op)

theorem Pick.unshifted {w : ℕ → L} (j : ℕ) (hj : j < 1889) :
    Pick w 0 (fun a => (bank a)[j]!) (w j) := by
  intro p
  have room : 0+j < 1889 := by rwa [Nat.zero_add]
  exact (Pick.slot room p).trans (congrArg w (Nat.zero_add j))

private theorem lead (w : ℕ → L) (y : E) (cm op : Image) (l : E → Array E)
    (read : ∀ k, k < 1889 → Pick w 0 (fun a => (l a)[k]!) (w k)) :
    Pick w 0 (fun a => Product.leading (l a) y cm op) (publicValue w y cm op) := by
  unfold Product.leading publicValue pay
  refine ((read 608 (by decide)).times y).add ?_
  rw [← Finset.sum_add_distrib]
  apply Pick.sum
  intro i
  exact (Pick.scaled _ (read _ (by omega))).add (Pick.scaled _ (read _ (by omega)))

theorem Pick.leading (w : ℕ → L) (y : E) (cm op : Image) :
    Pick w 0 (fun a => Product.leading (bank a) y cm op) (publicValue w y cm op) :=
  lead w y cm op bank Pick.unshifted

theorem pay_at (j : Fin 16) (b : ℕ) (img : Image) :
    pay (spike (b+j.val)) b img = model (QuadField.embed img[j.val]!) := by
  simp [pay,spike,Fin.val_inj]

theorem pay_else (k b : ℕ) (img : Image) (out : k < b ∨ b+16 ≤ k) :
    pay (spike k) b img = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [spike,ite_eq_right (by omega),zero_mul]

def wantPath (img : Image) : PathIndex → L :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun j => model (QuadField.embed img[j.val]!)))

def want (y : E) (cm op : Image) : Row → L :=
  Sum.elim (wantPath cm) (Sum.elim (wantPath op)
    (Sum.elim (fun _ => model y) (fun _ => 0)))

theorem value_empty (y : E) (cm op : Image) (k : ℕ)
    (one : k < 288 ∨ 304 ≤ k) (two : k < 592 ∨ 608 ≤ k) (skip : k ≠ 608) :
    publicValue (spike k) y cm op = 0 := by
  rw [publicValue,pay_else k 288 cm one,pay_else k 592 op two,
    spike,ite_eq_right (Ne.symm skip),zero_mul,zero_add,zero_add]

theorem value_first (y : E) (cm op : Image) (r : PathIndex) :
    publicValue (selectRow (.inl r)) y cm op = wantPath cm r := by
  rw [selectRow,first_order]
  rcases r with j|j|j
  · change publicValue (spike j.val) y cm op = 0
    exact value_empty _ _ _ _ (by omega) (by omega) (by omega)
  · rw [compression_order]
    exact value_empty _ _ _ _ (by omega) (by omega) (by omega)
  · rw [payload_order,publicValue,pay_at,pay_else _ 592 op (by omega),
      spike,ite_eq_right (by omega),zero_mul,zero_add,add_zero]
    rfl

theorem value_second (y : E) (cm op : Image) (r : PathIndex) :
    publicValue (selectRow (.inr (.inl r))) y cm op = wantPath op r := by
  rw [selectRow,second_order]
  rcases r with j|j|j
  · change publicValue (spike (304+j.val)) y cm op = 0
    exact value_empty _ _ _ _ (by omega) (by omega) (by omega)
  · rw [compression_order]
    exact value_empty _ _ _ _ (by omega) (by omega) (by omega)
  · rw [payload_order,show 304+(288+j.val) = 592+j.val by omega,
      publicValue,pay_at,pay_else _ 288 cm (by omega),
      spike,ite_eq_right (by omega),zero_mul,zero_add,zero_add]
    rfl

theorem public_at (y : E) (cm op : Image) (r : Row) :
    publicValue (selectRow r) y cm op = want y cm op r := by
  rcases r with j|j|j|j|j
  · exact value_first _ _ _ _
  · exact value_second _ _ _ _
  · rw [selectRow,evaluation_order,publicValue,pay_else _ _ cm (by omega),
      pay_else _ _ op (by omega),spike,ite_eq_left rfl,one_mul,zero_add,add_zero]
    rfl
  · rw [selectRow,image_order]
    exact value_empty _ _ _ _ (by omega) (by omega) (by omega)
  · rw [selectRow,contraction_order]
    exact value_empty _ _ _ _ (by omega) (by omega) (by omega)

end Cryptix.CertiAkita.Direct.Product.Fold
