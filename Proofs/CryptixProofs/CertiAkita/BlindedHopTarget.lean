import CryptixProofs.CertiAkita.BlindedHop
import CryptixProofs.CertiWHIR.Theory.WhirZk

/-!
# The public evaluation target of the M22 algebraic simulator

The MSB is zero in the verifier's extended point. Reindex the
multilinear evaluation over little-endian coefficient indices, and
derive the lower-half weight and batched target used in the simulator
from the verifier's public arrays.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Multilinear
  Cryptix.CertiWHIR.WhirZk

abbrev Columns := Fin 20 → Fin (2 ^ 22) → GoldilocksField

def bits (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  Equiv.ofBijective (fun b => ⟨natOfBits b,natOfBits_lt b⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => natOfBits_injective (congrArg Fin.val h), by
        rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]⟩)

theorem eval_point (point targets : Array GoldilocksExt5) :
    (context point targets).evalPt = Fin.snoc (n := 22) (arrayToFinExt5 22 point) 0 := by
  change (fun i : Fin (22+1) => if i.val < 22 then GoldilocksExt5.toModel point[i.val]! else 0) = _
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    exact ite_eq_right (Nat.lt_irrefl 22)
  · rw [Fin.snoc_castSucc]
    exact ite_eq_left j.isLt

def honest (point targets : Array GoldilocksExt5) (f : Columns) : Prop :=
  point.size = cert.params.logNumRows ∧ targets.size = cert.params.numCols ∧
  ∀ c, (context point targets).targets c =
    mleEval (fun b => Fp5Model.embedHom (f c (bits 22 b))) (arrayToFinExt5 22 point)

/-- Honest targets are preserved for every randomizer and every column
at the exact extended point used by the QROM context. -/
theorem honest_extended {point targets : Array GoldilocksExt5} {f : Columns}
    (h : honest point targets f) (r : Columns) (c : Fin 20) :
    mleEval (fun b => Fp5Model.embedHom
      (msbBlindVec (fun a => f c (bits 22 a)) (fun a => r c (bits 22 a)) b))
      (context point targets).evalPt = (context point targets).targets c := by
  rw [eval_point, msbBlindVecBase_mle_extPoint, h.2.2 c]

def weight (point : Array GoldilocksExt5) (j : Fin (2 * 2 ^ 22)) : Fp5Model :=
  if h : j.val < 2 ^ 22 then
    eqPoly (fun i => bitF ((bits 22).symm ⟨j.val,h⟩ i)) (arrayToFinExt5 22 point)
  else 0

theorem upper_zero (point : Array GoldilocksExt5) (j : Fin (2 * 2 ^ 22))
    (hi : 2 ^ 22 ≤ j.val) : weight point j = 0 := by
  simp only [weight, dite_eq_right (Nat.not_lt.mpr hi)]

def target (point targets : Array GoldilocksExt5) (γ : Fp5Model) : Fp5Model :=
  ∑ c : Fin 20, γ ^ c.val * (context point targets).targets c

theorem honest_batched {point targets : Array GoldilocksExt5} {f : Columns}
    (h : honest point targets f) (γ : Fp5Model) :
    target point targets γ = ∑ c : Fin 20, γ ^ c.val *
      ∑ a : Fin (2 ^ 22), weight point ⟨a.val, by omega⟩ * Fp5Model.embedHom (f c a) := by
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h.2.2 c]
  apply congrArg (fun z => γ ^ c.val * z)
  rw [← Equiv.sum_comp (bits 22)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [weight, (bits 22 b).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  exact mul_comm _ _

end Cryptix.CertiAkita.BlindedHop
