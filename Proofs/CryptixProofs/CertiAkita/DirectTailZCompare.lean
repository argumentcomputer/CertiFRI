import CryptixProofs.CertiAkita.DirectTailZImage

/-!
# Comparing the stored tail response with the honest signed fold

The setup reads all 256 by 1,024 entries of the same physical row.
Identical images imply either equality of the response tensors or
an explicit bounded row disagreement. The stored response radius
can come from the integer energy recovered from the weak readout.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (E F K L model)
open Reduction.Projection (eqTable sum)
open Product (bank cell corner)
open Product.Fold (Pick Row selectRow responseRow responseZ responseMap response_at
  ResponseTensor limbWeight)

open QuadField (scalar)
open QuadSuccessor (Columns)
open Product.Fold (responseImage responseImage_base signedColumns signedAction signedColumns_action
  imageLift)
open Product.Physical.Pair (SharedRow)
open ExtractRegistry (Bounded)
open QuadTrace (convolution)

private theorem diff_add {x y : K} {r t : ℕ}
    (left : x.valMinAbs.natAbs ≤ r) (right : y.valMinAbs.natAbs ≤ t) :
    (x-y).valMinAbs.natAbs ≤ r+t := by
  rw [sub_eq_add_neg]
  refine (ZMod.natAbs_valMinAbs_add_le ..).trans ?_
  refine (Int.natAbs_add_le ..).trans ?_
  rw [ZMod.natAbs_valMinAbs_neg]
  exact Nat.add_le_add left right

private theorem matched {m : ℕ} (s : Array F) (x y : Columns 1024 m)
    (f g : ResponseTensor m) (radius : ℕ)
    (left : ∀ i k, f i k = algebraMap K L (scalar (x i k)))
    (right : ∀ i k, g i k = algebraMap K L (scalar (y i k)))
    (room : m*1024 ≤ s.size)
    (small : ∀ i k, (scalar (x i k) - scalar (y i k)).valMinAbs.natAbs ≤ radius)
    (same : responseImage s f = responseImage s g) :
    f = g ∨ SharedRow s x y radius := by
  rcases Classical.em (x = y) with eq|ne
  · left
    funext i k
    rw [left,right,eq]
  · refine .inr ⟨QuadCompress.matrix_read room,ne,?_,small⟩
    funext j
    have l := response_image_action s x f left j
    have r := response_image_action s y g right j
    exact QuadField.scalar_injective ((algebraMap K L).injective
      (l.symm.trans ((congrFun same j).trans r)))

private theorem short_columns (u : Array F) (z : Fin 256 → Fin 1024 → K)
    {r t : ℕ} (small : ∀ i, Sum.magnitude u i ≤ r)
    (short : ∀ i k, (z i k).valMinAbs.natAbs ≤ t) (i : Fin 256) (k : Fin 1024) :
    (scalar (storedZ u i k) - scalar (signedColumns z i k)).valMinAbs.natAbs ≤ r+t := by
  unfold storedZ signedColumns
  unfold Sum.magnitude at small
  exact diff_add (x:=scalar (u.getD (1024*i.val+k.val) 0)) (y:=z i k)
    (r:=r) (t:=t) (small (1024*i.val+k.val)) (short i k)

theorem response_difference (h : Header) (v u : Array F) (ch : ℕ → QuadShell.Challenge)
    {radius : ℕ} (small : ∀ i, Sum.magnitude u i ≤ radius) (short : Bounded 8 v)
    (valid : ∀ b : Fin (blocks h.a), QuadShell.Valid (ch b.val))
    (i : Fin 256) (k : Fin 1024) :
    (scalar (storedZ u i k) - scalar (signedColumns (signedResponse h.a v ch) i k)).valMinAbs.natAbs ≤
      radius + height h.a := by
  exact short_columns u (signedResponse h.a v ch) small
    (signedResponse_bound h.a v ch short valid) i k

private theorem embedded (z : Fin 256 → Fin 1024 → K) (i : Fin 256) (k : Fin 1024) :
    algebraMap K L (z i k) = algebraMap K L (scalar (signedColumns z i k)) := rfl

theorem response_compare (h : Header) (s v u : Array F) (ch : ℕ → QuadShell.Challenge)
    {radius : ℕ} (room : 256*1024 ≤ s.size)
    (small : ∀ i, Sum.magnitude u i ≤ radius) (short : Bounded 8 v)
    (valid : ∀ b : Fin (blocks h.a), QuadShell.Valid (ch b.val))
    (same : responseImage s (rawZ u) = responseImage s (honestZ h.a v ch)) :
    rawZ u = honestZ h.a v ch ∨ ZConflict h s v u ch radius := by
  exact matched s (storedZ u) (signedColumns (signedResponse h.a v ch))
    (rawZ u) (honestZ h.a v ch) (radius + height h.a)
    (fun _ _ => rfl) (embedded (signedResponse h.a v ch)) room
    (response_difference h v u ch small short valid) same

theorem response_compare_weak (h : Header) (s v u : Array F) (ch : ℕ → QuadShell.Challenge)
    (room : 256*1024 ≤ s.size) (len : u.size = active h.a)
    (weak : Sum.Weak u) (cap : h.energy ≤ maxEnergy h.a) (energy : Sum.EnergyHolds h u)
    (short : Bounded 8 v) (valid : ∀ b : Fin (blocks h.a), QuadShell.Valid (ch b.val))
    (same : responseImage s (rawZ u) = responseImage s (honestZ h.a v ch)) :
    rawZ u = honestZ h.a v ch ∨ ZConflict h s v u ch h.energy.sqrt := by
  have size := len.trans_le (Sum.cube_room h.a).1
  have small := (Sum.weak_recovery h u size weak cap energy).2
  exact response_compare h s v u ch room small short valid same

end Cryptix.CertiAkita.Direct.Tail.Rows
