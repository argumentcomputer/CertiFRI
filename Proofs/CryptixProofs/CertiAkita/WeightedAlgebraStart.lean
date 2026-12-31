import CryptixProofs.CertiAkita.WeightedAlgebraDraws

/-!
# Connecting the first executed scalar to the true weighted opening

This file consumes the exact two OOD pairs and the scalar sent to the
first sum-check. Recovery requires a round-zero polynomial agreeing
on enough domain positions and satisfying that initial inner product.
The remaining WHIR rounds have to justify these premises.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Multilinear Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI Cryptix.CertiWHIR.WhirMCA
open Cryptix.CertiFRI.Qrom
open scoped Classical



theorem combined_eq (γ ρ mask : GoldilocksExt5) (t : Array GoldilocksExt5) (ht : t.size = 20) :
    combined γ ρ mask t =
      mix (zkShiftTargets (Qrom.arrayToFinExt5 20 t) mask.toModel ρ.toModel) γ.toModel := by
  unfold combined mix zkShiftTargets
  rw [zkShift_sum_eq, add_comm, ← Equiv.sum_comp (finCongr ht.symm)]
  refine congrArg (· + ρ.toModel * mask.toModel) (Finset.sum_congr rfl fun j _ => ?_)
  simp only [finCongr_apply, Fin.val_cast,Qrom.arrayToFinExt5, getElem!_pos t j.val (by omega)]
  exact mul_comm ..

theorem ood_sum (ξ : GoldilocksExt5) (oods : Array (GoldilocksExt5 × GoldilocksExt5))
    (sz : oods.size = 2) :
    (∑ i : Fin oods.size, ξ.toModel ^ (1+i.val) * oods[i.val].2.toModel) =
      ξ.toModel * (oods[0]!).2.toModel + ξ.toModel^2 * (oods[1]!).2.toModel := by
  rw [← Equiv.sum_comp (finCongr sz.symm),Fin.sum_univ_two]
  simp only [finCongr_apply,Fin.val_cast,Fin.val_zero,Fin.val_one,add_zero,pow_one,
    getElem!_pos oods 0 (by omega),getElem!_pos oods 1 (by omega)]

variable (db : WhirQromX → Option WhirQromY) (root : Digest64)
  (point targets : Array GoldilocksExt5) (em : ExtraMaskOpening) (mask ρ γ β ξ claim : GoldilocksExt5)
  (oods : Array (GoldilocksExt5 × GoldilocksExt5))

attribute [local irreducible] dbExtractZkCols dbExtractZkMaskCol

theorem word_eq (z₀ z₁ : GoldilocksExt5) :
    (fromDb db root point targets em mask).word ρ.toModel γ.toModel =
      dbRound0WordGen (context point targets) db ⟨root,some mask,some ρ,γ,z₀,z₁⟩ := by
  funext z
  simp only [Instance.word, fromDb, dbRound0WordGen, context, geometry.1]

theorem scalar_eq (ht : targets.size = 20) (hd : em.rDots.size = 20) (ho : oods.size = 2)
    (claimEq : claim.toModel = combined γ ρ mask targets + β.toModel * combined γ ρ em.maskEval em.rDots +
      ∑ i : Fin oods.size, ξ.toModel ^ (1+i.val) * oods[i.val].2.toModel) :
    let s := fromDb db root point targets em mask
    claim.toModel = s.ordinaryTarget ρ.toModel γ.toModel + β.toModel*s.highTarget ρ.toModel γ.toModel +
      ξ.toModel * (oods[0]!).2.toModel + ξ.toModel ^ 2 * (oods[1]!).2.toModel := by
  rw [claimEq,combined_eq _ _ _ _ ht,combined_eq _ _ _ _ hd,ood_sum _ _ ho,← add_assoc]
  rfl

theorem recover_values (ht : targets.size = 20) (hd : em.rDots.size = 20)
    (hw : em.msbWeights.size ≤ 2^22) (ho : oods.size = 2)
    (claimEq : claim.toModel = combined γ ρ mask targets + β.toModel * combined γ ρ em.maskEval em.rDots +
      ∑ i : Fin oods.size, ξ.toModel ^ (1+i.val) * oods[i.val].2.toModel)
    {P : Fp5Model[X]} {B : Finset Fp5Model} (hb : B ⊆ dom) (ha : rc.cert.thrLo ≤ B.card)
    (hp : P.degree < rc.cert.d)
    (agree : ∀ z ∈ B,
      (fromDb db root point targets em mask).word ρ.toModel γ.toModel z = P.eval z)
    (trueClaim : whirClaimSum (initialWeight (Qrom.arrayToFinExt5 23 (point.push em.msbCoord))
      em.msbWeights β.toModel ξ.toModel (oods[0]!).1.toModel (oods[1]!).1.toModel)
      (polyTable 23 P) = claim.toModel)
    (hr : ¬(fromDb db root point targets em mask).badRho ρ.toModel)
    (hg : ¬(fromDb db root point targets em mask).badGamma ρ.toModel γ.toModel)
    (hb' : ¬(fromDb db root point targets em mask).badBeta ρ.toModel γ.toModel β.toModel)
    (hx : ¬(fromDb db root point targets em mask).badXi ρ.toModel γ.toModel β.toModel
      (oods[0]!).1.toModel (oods[0]!).2.toModel (oods[1]!).1.toModel (oods[1]!).2.toModel ξ.toModel) :
    (fromDb db root point targets em mask).ValidOn B ∧
      P.eval (oods[0]!).1.toModel = (oods[0]!).2.toModel ∧
      P.eval (oods[1]!).1.toModel = (oods[1]!).2.toModel :=
  (fromDb db root point targets em mask).recover hw hb ha hp agree
    (trueClaim.trans (scalar_eq db root point targets em mask ρ γ β ξ claim oods ht hd ho claimEq))
    hr hg hb' hx

end Cryptix.CertiAkita.BlindedHop.Weighted
