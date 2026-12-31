import CryptixProofs.CertiAkita.WeightedExecutionExtract
import CryptixProofs.CertiAkita.WeightedUpdate

/-!
# The five-round execution at the exact recorded initial scalar

The external identity of the scalar in the extension-field model fixes the
executable scalar by injectivity of the canonical field representation.
The witnesses supplied by `ThroughThree` therefore select the same cursor,
challenger and claim as the executed opening verifier.
-/

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Execution

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
  Cryptix.CertiWHIR.Exec.Hop4AirSound

abbrev M22 (D : Table) (point targets : Array EF) (em : ExtraMaskOpening)
    (c : TwoCursor) (t : V7Challenger) (claim : EF) (root : Digest64)
    (ρ γ β ξ : EF) (oods : Array (EF × EF)) :=
  Full (whirOracleOfDbFor 5 D) (context point targets).pAct c t point claim root γ oods ξ ρ em β
    (fun k => ((context point targets).rcAt k).numQueries)

variable {D : Table} {point targets : Array EF} {em : ExtraMaskOpening}
  {proof : ByteArray} {c : TwoCursor} {t : V7Challenger} {claim : EF} {root : Digest64}
  {mask ρ γ β ξ : EF} {oods : Array (EF × EF)}

attribute [local irreducible] fromDb dbExtractZkCols dbExtractZkMaskCol

theorem complete
    (run : verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params point targets
      (some em) proof = some (root,mask))
    (init : InitialTranscript D point targets em proof root mask c t ρ γ β ξ oods)
    (len : oods.size = 2)
    (scalar : let a := fromDb D root point targets em mask
      claim.toModel = a.ordinaryTarget ρ.toModel γ.toModel +
        β.toModel*a.highTarget ρ.toModel γ.toModel + ξ.toModel*(oods[0]!).2.toModel +
        ξ.toModel^2*(oods[1]!).2.toModel) :
    Nonempty (M22 D point targets em c t claim root ρ γ β ξ oods) := by
  obtain ⟨_,_,_,_,ht,hd,_⟩ := p1_2_verifyWhirZkWithWeight_extraMask_guards _ _ _ _ _ _ _ _ run
  have val := scalar_eq D root point targets em mask ρ γ β ξ _ oods ht hd len
    (initial_eq targets em mask ρ γ β ξ oods (hd.trans ht.symm))
  have eq := goldilocksExt5_toModel_injective (scalar.trans val.symm)
  subst claim
  have ok := context_ok point targets
  exact extract (qAt := fun i => ((context point targets).rcAt i).numQueries)
    ok.numRoundsGe2 ok.qEq run init

/-- The sparse terminal operand is the multilinear extension of the
high half of this same opening. -/
theorem sparse_value (f : M22 D point targets em c t claim root ρ γ β ξ oods)
    (size : point.size = 22) :
    let full := (f.foldsMid ++ f.rdFin.roundAlphas) ++ f.td.tail
    full.size = 23 ∧ f.td.sparseW.toModel =
      ∑ i : Fin em.msbWeights.size,
        em.msbWeights[i].toModel * eqPointBitWeight full (2 ^ 22 + i.val) := by
  intro full
  have hsz : full.size = 23 := f.td.hfullSz.trans (by rw [Array.size_push,size])
  have h := (evalMsbSparseWeight_eq_msb_mle em.msbWeights full (by omega)
    f.td.sparseW f.td.hsparse).2.2
  rw [hsz] at h
  exact ⟨hsz,h⟩

end Cryptix.CertiAkita.BlindedHop.Weighted.Execution
