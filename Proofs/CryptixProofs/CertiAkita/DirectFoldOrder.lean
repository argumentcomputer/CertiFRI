import CryptixProofs.CertiAkita.DirectFoldProbe

/-!
# The two compression paths and the three response blocks

Use the two physical 256/32/16 paths already used by the Radix16
equations. Their outputs are followed by the requested evaluation,
the 1024 image coefficients and the 256 contraction coefficients.
The five signed lane claims occupy the remaining positions in the
full 1,894-power order.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open QuadSuccessor.Radix16.Fusion (PathIndex both pathOrder)

abbrev Row := PathIndex ⊕ PathIndex ⊕ Fin 1 ⊕ Fin 1024 ⊕ Fin 256

def order : Row ≃ Index :=
  both pathOrder (both pathOrder (both (Equiv.refl (Fin 1))
    (both (Equiv.refl (Fin 1024)) (Equiv.refl (Fin 256)))))

def includeRow : Row → QuadSuccessor.Radix16.Fusion.Index :=
  Sum.elim Sum.inl (fun r => .inr (Sum.elim Sum.inl
    (fun u => .inr (Sum.elim Sum.inl
      (fun v => .inr (Sum.elim Sum.inl (fun i => .inr (.inl i)) v)) u)) r))

theorem order_agrees (r : Row) :
    (QuadSuccessor.Radix16.Fusion.order (includeRow r)).val = (order r).val := by
  rcases r with k|k|k|k|k <;> rfl

theorem first_order (i : PathIndex) : (order (.inl i)).val = (pathOrder i).val := rfl

theorem second_order (i : PathIndex) :
    (order (.inr (.inl i))).val = 304+(pathOrder i).val := rfl

theorem evaluation_order (i : Fin 1) :
    (order (.inr (.inr (.inl i)))).val = 608 := by
  have eq : i = 0 := Subsingleton.elim i 0
  rw [eq]
  rfl

theorem image_order (i : Fin 1024) :
    (order (.inr (.inr (.inr (.inl i))))).val = 609+i.val := by
  change 304+(304+(1+i.val)) = _
  omega

theorem contraction_order (i : Fin 256) :
    (order (.inr (.inr (.inr (.inr i))))).val = 1633+i.val := by
  change 304+(304+(1+(1024+i.val))) = _
  omega

theorem compression_order (i : Fin 32) :
    (pathOrder (.inr (.inl i))).val = 256+i.val := rfl

theorem payload_order (i : Fin 16) :
    (pathOrder (.inr (.inr i))).val = 288+i.val := by
  change 256+(32+i.val) = _
  omega

def selectRow (r : Row) := spike (order r).val

end Cryptix.CertiAkita.Direct.Product.Fold
