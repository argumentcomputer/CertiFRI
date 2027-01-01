import CryptixProofs.CertiAkita.DirectTailScalar
import CryptixProofs.CertiAkita.DirectSignedCarrierMix

/-!
# Honest response contraction at the packed tail

The stride-four action sees only the two residue coordinates and
the eight position coordinates. Filling unused carrier coordinates
with zero gives the same contraction in the existing 1,024-element
ring lemma. The selector weights enter only during reconstruction.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (E F K L model)
open TraceLine (Claim Selector)

open Reduction.Projection (eqTable)
open Product.Fold (carrierContract carrierWeight carrierCells carrierFold responseContract)
open QuadPartial (liftCarrier coefficient)
open QuadTrace (convolution)

def contract (c : Claim) (z : Fin 256 → Fin 1024 → L) (j : Fin 256) :=
  responseContract (fun i => (eqTable ((c.point.drop 8).take 8))[i]!)
    (eqTable (c.point.take 2)) z j

private def extended (c : Claim) := c.point.take 2 ++ List.replicate 8 (0 : E) ++ c.point.drop 8

private theorem cuts (c : Claim) (wide : 16 ≤ c.point.length) :
    (extended c).take 2 = c.point.take 2 ∧ (extended c).drop 10 = c.point.drop 8 ∧
    18 ≤ (extended c).length := by
  have first : (c.point.take 2).length = 2 := by
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have ten : (c.point.take 2 ++ List.replicate 8 (0 : E)).length = 10 := by
    rw [List.length_append,List.length_replicate,first]
  unfold extended
  refine ⟨?_,List.drop_left' ten,?_⟩
  · rw [List.append_assoc,List.take_left' first]
  · rw [List.length_append,ten,List.length_drop]
    omega

private theorem as_contract (v : Array F) (c : Claim) (wide : 16 ≤ c.point.length) (b : ℕ) :
    partials v c b = carrierContract ((extended c).map model) 8 (carrierCells 256 v b) := by
  obtain ⟨first,rest,_⟩ := cuts c wide
  funext j
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [carrierWeight,← List.map_take,← List.map_drop,first,rest,List.map_take,List.map_drop]
  rfl

theorem contract_cells (v : Array F) (c : Claim) (wide : 16 ≤ c.point.length) (b : ℕ) :
    contract c (fun i k => algebraMap K L (carrierCells 256 v b i k)) = partials v c b := by
  obtain ⟨first,rest,room⟩ := cuts c wide
  funext j
  rw [as_contract v c wide b,
    ← Product.Fold.carrierContract_basis (extended c) 8 room (show 2^8=256 by rfl),
    first,rest]
  rfl

theorem honest_contract (a : Profile) (v : Array F) (c : Claim)
    (ch : Fin (blocks a) → Fin 256 → K)
    (len : c.point.length = pointSize a) (j : Fin 256) :
    contract c (fun i k => algebraMap K L (carrierFold 256 v ch i k)) j =
      ∑ b : Fin (blocks a), convolution (liftCarrier (ch b)) (partials v c b.val) j := by
  have wide : 16 ≤ c.point.length := len.symm ▸ (blocks_room a).2.2.1
  obtain ⟨first,rest,room⟩ := cuts c wide
  unfold contract
  rw [← first,← rest,Product.Fold.carrierContract_basis (extended c) 8 room
    (show 2^8=256 by rfl),Product.Fold.carrierContract_fold]
  simp only [as_contract v c wide]

end Cryptix.CertiAkita.Direct.Tail
