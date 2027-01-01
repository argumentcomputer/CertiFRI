import CryptixProofs.CertiAkita.QuadWeightBits
import CryptixProofs.CertiAkita.QuadWeightHistogram

/-!
# Limb and sign evaluations for one public axis

The executable updates both kinds of sums at the same axis index.
A field weight for that row appears once per limb and once per
signed probe.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadWeight

open Cryptix.CertiFRI.P3 (Digest64 GoldilocksExt5)
open QuadField (E L model model_mul)
open QuadWire (Channel)
open QuadKernel (bits table marginal)
open QuadCube (Index)

attribute [local irreducible] bits table

theorem limb_model (r : E) (ws : Array E) (axis : Array GoldilocksExt5)
    (n : ℕ) (k : Fin 5) :
    model ((limbs (table r) ws axis n).getD k.val 0) =
      ∑ i : Fin n, model (ws.getD i.val 0) *
        LinkLift.left (axis.getD i.val GoldilocksExt5.zero).toModel (model r) k := by
  rw [limbs,(gather_spec 5 n 5 _ _).2 k.val k.isLt]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [ite_eq_left rfl,model_mul,model_limb r _ k]
  · intro j _ ne
    exact ite_eq_right (show j.val ≠ k.val from fun e => ne (Fin.ext e))

attribute [local irreducible] marginal limbs histogram total readSigns

theorem marginal_model (H : Channel) (seed : Digest64) (side : ℕ) (r : E)
    (ws : Array E) (axis : Array GoldilocksExt5) (n : ℕ) (u : Index n → L)
    (size : axis.size = 2^(n/2)) (weights : ∀ i : Index n, model (ws.getD i.val 0) = u i) :
    Marginal (marginal H seed side (table r) ws axis) u (view n axis)
      (fun i => flag H seed side i.val) (model r) := by
  rw [marginal_eq,size]
  constructor
  · intro k
    dsimp only
    rw [limb_model,linear]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [weights i]
    rfl
  · intro k
    dsimp only
    rw [read_sign,signAxis]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [weights i]

end Cryptix.CertiAkita.QuadWeight
