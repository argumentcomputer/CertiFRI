import Cryptix.CertiAkita.DirectTailBase
import CryptixProofs.CertiAkita.DirectTailScalarLayout
import CryptixProofs.CertiAkita.DirectProductEquality

/-!
# Selector weights and live geometry of the packed tail

The 45- and 69-block schedules both end after position 71 of the
last retained block. The positions before that endpoint include
the binary path suffix. All subsequent positions are padded.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (E F K L model)
open QuadCube (basis)
open TraceLine (Claim Selector)

open QuadField (half embed u)
open Reduction.Projection (eqTable)

def paddedBlocks (a : Profile) := 2^(pointSize a - 16)

theorem block_counts (a : Profile) :
    (blocks a = 45 ∧ paddedBlocks a = 64 ∧ pointSize a = 22) ∨
    (blocks a = 69 ∧ paddedBlocks a = 128 ∧ pointSize a = 23) := by
  cases a <;> decide +kernel

theorem blocks_room (a : Profile) :
    0 < blocks a ∧ blocks a ≤ paddedBlocks a ∧ 16 ≤ pointSize a ∧
    paddedBlocks a * 65536 = 2^pointSize a ∧
    Second.active a = (blocks a-1)*262144 + 72*1024 := by
  cases a <;> decide +kernel

theorem slot_live (a : Profile) (b : ℕ) (j pos : Fin 256) (low : Fin 4) :
    sourceIndex b j pos low < Second.active a ↔
      b+1 < blocks a ∨ (b+1 = blocks a ∧ pos.val < 72) := by
  have count := blocks_room a
  unfold sourceIndex
  omega

theorem basisWeights_size (c : Claim) : (basisWeights c).size = 256 := by
  simp [basisWeights]

theorem basisWeights_at (c : Claim) (wide : 16 ≤ c.point.length) (j : Fin 256) :
    model (basisWeights c)[j.val]! =
      basis (((c.point.map model).drop 2).take 6) (j.val%64) *
        model (quarter c.sel (piece j).val) := by
  have room : j.val%64 < 2^((c.point.drop 2).take 6).length := by
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
    omega
  unfold basisWeights
  dsimp only
  rw [getElem!_pos _ _ (by simp),Array.getElem_map,Array.getElem_range,
    QuadField.model_mul,Product.table_at _ room,List.map_take,List.map_drop]
  rfl

theorem block_weight (a : Profile) (c : Claim) (len : c.point.length = pointSize a)
    (b : ℕ) (fit : b < paddedBlocks a) :
    model (eqTable (c.point.drop 16))[b]! = basis ((c.point.map model).drop 16) b := by
  rw [Product.table_at _ (by rw [List.length_drop,len];exact fit),List.map_drop]

private theorem combine (x y w m a b c d : L) :
    x * (a + w*((b-d)*m)) + y * (c + w*((b+d)*m)) =
      x*a + (w*m*(x+y))*b + y*c + (w*m*(y-x))*d := by ring

theorem quarter_eq (s : Selector) (v : Array F) (i : ℕ) :
    TraceLine.pair s (TraceLine.slots v i) =
      ∑ q : Fin 4, model (quarter s q.val) * model (embed (TraceLine.raw v i q)) := by
  have sub (a b : F) : model (embed ((a-b)*half)) =
      (model (embed a) - model (embed b))*model (embed half) := by simp
  have add (a b : F) : model (embed ((a+b)*half)) =
      (model (embed a) + model (embed b))*model (embed half) := by simp
  rw [TraceLine.quarters,TraceLine.pair,Fin.sum_univ_four,
    show (0 : Fin 4).val = 0 by rfl,show (1 : Fin 4).val = 1 by rfl,
    show (2 : Fin 4).val = 2 by rfl,show (3 : Fin 4).val = 3 by rfl]
  simp only [TraceLine.scalar_pair,sub,add,quarter,QuadField.model_mul,
    QuadField.model_add,QuadField.model_sub]
  exact combine _ _ _ _ _ _ _ _

end Cryptix.CertiAkita.Direct.Tail
