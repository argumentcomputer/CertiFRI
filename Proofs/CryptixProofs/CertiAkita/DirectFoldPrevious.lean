import CryptixProofs.CertiAkita.DirectMLE
import CryptixProofs.CertiAkita.DirectTraceBinding

/-!
# Carrying the first flat evaluation through the second fold

The first pending array uses 1024 positions per block, with one
coefficient at each address. Two low bits and the ten position bits
are contracted before the fold. The high block coordinates start
at bit twenty. Reads outside the live prefix use the same zero
padding as the flat opening.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L scalar model)
open QuadCube (basis)

abbrev Previous (a : Profile) := Fin (Second.blocks a) → Fin 256 → L

def previousAddress (a : Profile) (b : Fin (Second.blocks a)) (j : Fin 256)
    (pos : Fin 1024) (low : Fin 4) : ℕ :=
  (b.val*1024+pos.val)*1024+(4*j.val+low.val)

def previousPlanes (a : Profile) (cells : Array F) (point : List L) : Previous a :=
  fun b j => ∑ pos : Fin 1024, ∑ low : Fin 4,
    basis (point.take 2) low.val * basis ((point.drop 10).take 10) pos.val *
      algebraMap K L (scalar (cells.getD (previousAddress a b j pos low) 0))

def previousRecover (a : Profile) (point : List L) (T : Previous a) : L :=
  ∑ b : Fin (Second.blocks a), ∑ j : Fin 256,
    basis (point.drop 20) b.val * basis ((point.drop 2).take 8) j.val * T b j

theorem previousGeometry (a : Profile) :
    Second.blocks a*1024*1024 = 2^Reduction.axes a ∧ 20 ≤ Reduction.axes a := by
  cases a <;> decide +kernel

abbrev PreviousAxes (a : Profile) := Fin (Second.blocks a) × Fin 256 × Fin 1024 × Fin 4

private def permutation (a : Profile) :
    PreviousAxes a ≃ (Fin (Second.blocks a) × Fin 1024) × (Fin 256 × Fin 4) where
  toFun x := ((x.1,x.2.2.1),(x.2.1,x.2.2.2))
  invFun x := (x.1.1,x.2.1,x.1.2,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def previousLayout (a : Profile) : PreviousAxes a ≃ Fin (Second.blocks a*1024*1024) :=
  ((permutation a).trans (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)).trans finProdFinEquiv

theorem previousLayout_val (a : Profile) (b : Fin (Second.blocks a)) (j : Fin 256)
    (pos : Fin 1024) (low : Fin 4) :
    (previousLayout a (b,j,pos,low)).val = previousAddress a b j pos low := by
  change low.val+4*j.val+1024*(pos.val+1024*b.val) = _
  unfold previousAddress
  omega

theorem previous_sum (a : Profile) (f : ℕ → L) :
    (∑ i : Fin (2^Reduction.axes a), f i.val) =
      ∑ b : Fin (Second.blocks a), ∑ j : Fin 256, ∑ pos : Fin 1024, ∑ low : Fin 4,
        f (previousAddress a b j pos low) := by
  calc
    _ = ∑ u : Fin (Second.blocks a*1024*1024), f u.val := by rw [(previousGeometry a).1]
    _ = ∑ x : PreviousAxes a, f (previousLayout a x).val :=
      (Equiv.sum_comp (previousLayout a) (fun u => f u.val)).symm
    _ = _ := by simp only [Fintype.sum_prod_type,previousLayout_val]

theorem previous_basis (a : Profile) (point : List L) (len : point.length = Reduction.axes a)
    (b : Fin (Second.blocks a)) (j : Fin 256) (pos : Fin 1024) (low : Fin 4) :
    basis point (previousAddress a b j pos low) =
      basis (point.take 2) low.val *
      (basis ((point.drop 2).take 8) j.val *
      (basis ((point.drop 10).take 10) pos.val * basis (point.drop 20) b.val)) := by
  have size := (previousGeometry a).2
  let i := previousAddress a b j pos low
  have bottom : i % 2^2 = low.val := by unfold i previousAddress; omega
  have tail : i / 2^2 % 2^8 = j.val := by unfold i previousAddress; omega
  have block : i / 2^2 / 2^8 = b.val*1024+pos.val := by unfold i previousAddress; omega
  have rem : (b.val*1024+pos.val) % 2^10 = pos.val := by omega
  have div : (b.val*1024+pos.val) / 2^10 = b.val := by omega
  have rest : (point.drop 2).drop 8 = point.drop 10 := List.drop_drop
  have top : (point.drop 10).drop 10 = point.drop 20 := List.drop_drop
  rw [MLE.basis_cut point 2 (by omega),bottom,
    MLE.basis_cut (point.drop 2) 8 (by rw [List.length_drop]; omega),tail,rest,block,
    MLE.basis_cut (point.drop 10) 10 (by rw [List.length_drop]; omega),top,rem,div]

theorem previous_eq (a : Profile) (cells : Array F) (point : List E)
    (len : point.length = Reduction.axes a) :
    previousRecover a (point.map model) (previousPlanes a cells (point.map model)) =
      TraceLine.flat cells point := by
  let f := fun i => basis (point.map model) i * algebraMap K L (scalar (cells.getD i 0))
  unfold TraceLine.flat
  rw [len]
  change _ = ∑ i : Fin (2^Reduction.axes a), f i.val
  rw [previous_sum,previousRecover]
  simp only [previousPlanes,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun pos _ => Finset.sum_congr rfl fun low _ => ?_
  dsimp only [f]
  rw [previous_basis a (point.map model) (by rw [List.length_map,len])]
  ac_rfl

end Cryptix.CertiAkita.Direct.Product.Fold
