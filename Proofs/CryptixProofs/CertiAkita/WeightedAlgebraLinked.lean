import CryptixProofs.CertiAkita.WeightedAlgebraStart

/-!
# Matching the M22 challenge transcript and the endpoint weight

The same algebraic weight drives both the first inner product and the
base term of the terminal equation. The result identifies the initial
claim of the actual call. It leaves the existence and agreement of the
candidate polynomial to the subsequent WHIR argument.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Multilinear Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI Cryptix.CertiWHIR.WhirMCA
open Cryptix.CertiFRI.Qrom
open scoped Classical


private theorem product_exec {m : ℕ} (pt : Array GoldilocksExt5) (h : pt.size = m)
    (z : GoldilocksExt5) :
    (univariateWeightEval z pt).toModel = ∏ i : Fin m,
      (1 - Qrom.arrayToFinExt5 m pt i + Qrom.arrayToFinExt5 m pt i * z.toModel ^ (2^i.val)) := by
  subst m
  rw [univariateWeightEval_refines]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Qrom.arrayToFinExt5,getElem!_pos pt i.val i.isLt]

private theorem eq_exec {m : ℕ} {x z : Array GoldilocksExt5} (hx : x.size = m)
    {v : GoldilocksExt5} (run : eqEval x z = some v) :
    v.toModel = eqPoly (Qrom.arrayToFinExt5 m x) (Qrom.arrayToFinExt5 m z) := by
  subst m
  obtain ⟨h,e⟩ := eqEval_refines run
  rw [e,eqPoly,eqPoly]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Qrom.arrayToFinExt5,getElem!_pos x i.val i.isLt,getElem!_pos z i.val (by omega)]

/-- Exact `baseW` fold executed before incorporating glued weights.
The β contribution is inside the initial scalar of this fold. -/
def endpoint (eqVal sparseVal β ξ : GoldilocksExt5)
    (oods : Array (GoldilocksExt5 × GoldilocksExt5)) (pt : Array GoldilocksExt5) :=
  let powers := powersExt5 ξ (oods.size+1)
  (List.range' 0 oods.size).foldl (fun w i =>
    w.add (powers[1+i]!.mul (univariateWeightEval oods[i]!.1 pt)))
    (eqVal.add (β.mul sparseVal))

theorem endpoint_eq (x z w : Array GoldilocksExt5) (hx : x.size = 23) (hz : z.size = 23)
    (eqVal sparseVal β ξ : GoldilocksExt5)
    (oods : Array (GoldilocksExt5 × GoldilocksExt5)) (ho : oods.size = 2)
    (he : eqEval x z = some eqVal) (hs : evalMsbSparseWeight w z = some sparseVal) :
    (endpoint eqVal sparseVal β ξ oods z).toModel =
      Multilinear.mleEval (initialWeight (Qrom.arrayToFinExt5 23 x) w β.toModel ξ.toModel
        (oods[0]!).1.toModel (oods[1]!).1.toModel) (Qrom.arrayToFinExt5 23 z) := by
  rw [initial_endpoint _ _ _ (by decide) hz sparseVal hs]
  unfold endpoint
  rw [ho]
  have h₁ : 1 < (powersExt5 ξ 3).size := by rw [(powersExt5_refines ..).1];decide
  have h₂ : 2 < (powersExt5 ξ 3).size := by rw [(powersExt5_refines ..).1];decide
  change (eqVal + β * sparseVal +
    (powersExt5 ξ 3)[1]! * univariateWeightEval (oods[0]!).1 z +
    (powersExt5 ξ 3)[2]! * univariateWeightEval (oods[1]!).1 z).toModel = _
  simp only [GoldilocksExt5.toModel_add,GoldilocksExt5.toModel_mul,eq_exec hx he,
    getElem!_pos (powersExt5 ξ 3) 1 h₁,getElem!_pos (powersExt5 ξ 3) 2 h₂,(powersExt5_refines ξ 3).2, pow_one,product_exec z hz,Nat.reduceAdd]

def Initial (H : WhirHashOracle) (db : WhirQromX → Option WhirQromY)
    (point targets : Array GoldilocksExt5) (em : ExtraMaskOpening) (proof : ByteArray)
    (root : Digest64) (mask : GoldilocksExt5) : Prop :=
  let s := fromDb db root point targets em mask
  ∃ (c₁ c₂ c₃ : TwoCursor) (t₃ t₄ t₅ t₆ t₇ : V7Challenger)
      (ρ γ β ξ claim : GoldilocksExt5) (oods : Array (GoldilocksExt5 × GoldilocksExt5)),
    (TwoCursor.mk proof 4 proof.size).readFrontDigest64 = some (c₁,root) ∧
    c₁.readFrontExt5 = some (c₂,mask) ∧
    sampleChallengeExt5With H (observe H cert.params point targets em root mask) = some (t₃,ρ) ∧
    sampleChallengeExt5With H t₃ = some (t₄,γ) ∧
    sampleChallengeExt5With H t₄ = some (t₅,β) ∧
    readOodSamplesWith H c₂ t₅ 2 = some (c₃,t₆,oods) ∧ oods.size = 2 ∧
    sampleChallengeExt5With H t₆ = some (t₇,ξ) ∧
    claim.toModel = s.ordinaryTarget ρ.toModel γ.toModel +
      β.toModel*s.highTarget ρ.toModel γ.toModel +
      ξ.toModel*(oods[0]!).2.toModel + ξ.toModel^2*(oods[1]!).2.toModel ∧
    (runSumcheckRoundsWith H c₃ t₇ claim 3).isSome = true ∧
    ∀ (B : Finset Fp5Model) (P : Fp5Model[X]), B ⊆ dom → rc.cert.thrLo ≤ B.card →
      P.degree < rc.cert.d → (∀ z ∈ B, s.word ρ.toModel γ.toModel z = P.eval z) →
      whirClaimSum (initialWeight s.x s.w β.toModel ξ.toModel
        (oods[0]!).1.toModel (oods[1]!).1.toModel) (polyTable 23 P) = claim.toModel →
      (s.ValidOn B ∧ P.eval (oods[0]!).1.toModel = (oods[0]!).2.toModel ∧
        P.eval (oods[1]!).1.toModel = (oods[1]!).2.toModel) ∨
      s.badRho ρ.toModel ∨ s.badGamma ρ.toModel γ.toModel ∨
      s.badBeta ρ.toModel γ.toModel β.toModel ∨
      s.badXi ρ.toModel γ.toModel β.toModel (oods[0]!).1.toModel (oods[0]!).2.toModel
        (oods[1]!).1.toModel (oods[1]!).2.toModel ξ.toModel

theorem started_initial (db : WhirQromX → Option WhirQromY) {H : WhirHashOracle}
    {point targets : Array GoldilocksExt5} {em : ExtraMaskOpening} {proof : ByteArray}
    {root : Digest64} {mask : GoldilocksExt5}
    (ht : targets.size = 20) (hd : em.rDots.size = 20) (hw : em.msbWeights.size ≤ 2^22)
    (run : Started H cert.params point targets em proof root mask) :
    Initial H db point targets em proof root mask := by
  obtain ⟨c₁,c₂,c₃,t₃,t₄,t₅,t₆,t₇,ρ,γ,β,ξ,claim,oods,rd,rm,r,g,b,o,u,e,first⟩ := run
  have ho : oods.size = 2 := (readOodSamplesWith_extract o).choose
  refine ⟨c₁,c₂,c₃,t₃,t₄,t₅,t₆,t₇,ρ,γ,β,ξ,claim,oods,rd,rm,r,g,b,o,ho,u,
    scalar_eq db root point targets em mask ρ γ β ξ claim oods ht hd ho e,first,?_⟩
  intro B P hb ha hp agree claimTrue
  apply or_iff_not_imp_right.mpr
  simp only [not_or]
  rintro ⟨hr,hg,hb',hx⟩
  exact recover_values db root point targets em mask ρ γ β ξ claim oods ht hd hw ho e
    hb ha hp agree claimTrue hr hg hb' hx

theorem linked_initial (db : WhirQromX → Option WhirQromY) {H : WhirHashOracle}
    {air body : ByteArray} {out : OuterAirZkResult} {mask : GoldilocksExt5}
    (run : Linked H air body out mask) :
    Initial H db out.zWhir out.targetsExt out.extraMask body out.root0 mask := by
  obtain ⟨_,_,_,_,_,ht,hd,_,hw,_,start⟩ := run
  exact started_initial db ht hd (by rw [hw];decide) start

end Cryptix.CertiAkita.BlindedHop.Weighted
