import CryptixProofs.CertiAkita.WeightedRecorderLink
import CryptixProofs.CertiAkita.WeightedAlgebraStart

/-!
# Interface from recorded opening evidence to the weighted algebra

The conditional recovery theorem retains the low-degree agreement and
true initial sum-check claim needed from the remaining WHIR traversal.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.Exec.Refines

attribute [local irreducible] dbExtractZkCols dbExtractZkMaskCol

def Ready (H : Answers) (D : Table) (point targets : Array EF)
    (em : ExtraMaskOpening) (proof : ByteArray) (root : Digest64) (mask : EF) : Prop :=
  let s := fromDb D root point targets em mask
  ∃ (c : TwoCursor) (t : V7Challenger) (ρ γ β ξ claim : EF) (oods : Array (EF × EF)),
    proofRoot0 proof = some root ∧ ChMeta t 2 t.state .empty ∧ FirstRound H D c t claim ∧
    oods.size = 2 ∧
    claim.toModel = combined γ ρ mask targets + β.toModel * combined γ ρ em.maskEval em.rDots +
      ∑ i : Fin oods.size, ξ.toModel ^ (1+i.val) * oods[i.val].2.toModel ∧
    ¬s.badRho ρ.toModel ∧ ¬s.badGamma ρ.toModel γ.toModel ∧
    ¬s.badBeta ρ.toModel γ.toModel β.toModel ∧
    ¬s.badXi ρ.toModel γ.toModel β.toModel (oods[0]!).1.toModel (oods[0]!).2.toModel
      (oods[1]!).1.toModel (oods[1]!).2.toModel ξ.toModel

variable {H : Answers} {D : Table} {point targets : Array EF} {em : ExtraMaskOpening}
  {proof : ByteArray} {root : Digest64} {mask : EF}

theorem Ready.recover (h : Ready H D point targets em proof root mask)
    (ht : targets.size = 20) (hd : em.rDots.size = 20) (hw : em.msbWeights.size ≤ 2^22) :
    let s := fromDb D root point targets em mask
    ∃ (c : TwoCursor) (t : V7Challenger) (ρ γ β ξ claim : EF) (oods : Array (EF × EF)),
      proofRoot0 proof = some root ∧ ChMeta t 2 t.state .empty ∧ FirstRound H D c t claim ∧
      oods.size = 2 ∧
      claim.toModel = combined γ ρ mask targets + β.toModel * combined γ ρ em.maskEval em.rDots +
        ∑ i : Fin oods.size, ξ.toModel ^ (1+i.val) * oods[i.val].2.toModel ∧
      ∀ (P : Fp5Model[X]) (B : Finset Fp5Model), B ⊆ dom → rc.cert.thrLo ≤ B.card →
        P.degree < rc.cert.d → (∀ z ∈ B, s.word ρ.toModel γ.toModel z = P.eval z) →
        whirClaimSum (initialWeight s.x s.w β.toModel ξ.toModel (oods[0]!).1.toModel
          (oods[1]!).1.toModel) (polyTable 23 P) = claim.toModel →
        s.ValidOn B ∧ P.eval (oods[0]!).1.toModel = (oods[0]!).2.toModel ∧
          P.eval (oods[1]!).1.toModel = (oods[1]!).2.toModel := by
  obtain ⟨c,t,ρ,γ,β,ξ,claim,oods,rootEq,metaT,first,sz,eq,hr,hg,hb,hx⟩ := h
  refine ⟨c,t,ρ,γ,β,ξ,claim,oods,rootEq,metaT,first,sz,eq,?_⟩
  intro P B sub large deg agree right
  exact recover_values D root point targets em mask ρ γ β ξ claim oods ht hd hw sz eq
    sub large deg agree right hr hg hb hx

end Cryptix.CertiAkita.BlindedHop.Weighted
