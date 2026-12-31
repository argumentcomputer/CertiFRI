import CryptixProofs.CertiAkita.WeightedSteps
import CryptixProofs.CertiAkita.WeightedAlgebraRoundsReady

/-!
# Weighted opening from the actual recorded setup to the third claim

The fixed-scope requirement concerns the point, ordinary targets and
the high-half sparse weights. The other inputs are read from this
database. Every equality and both OOD tests refer to the same candidate
polynomial and to the actual three successive challenges. A subsequent
reduction must still establish degree, agreement and third-claim truth.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Exec.Refines

attribute [local irreducible] AllQueriesInDb dbExtractZkCols dbExtractZkMaskCol fromDb dom rc

/-- Keep the cursor and challenger on the same proof and public inputs.
In particular the challenge tuple in the conclusion is determined by
the real weighted sequence of absorptions and squeezes. -/
def InitialTranscript (D : Table) (point targets : Array EF) (em : ExtraMaskOpening)
    (proof : ByteArray) (root : Digest64) (mask : EF) (c : TwoCursor) (t : V7Challenger)
    (ρ γ β ξ : EF) (oods : Array (EF × EF)) : Prop :=
  let O := whirOracleOfDbFor 5 D
  ∃ (c₁ c₂ : TwoCursor) (t₃ t₄ t₅ t₆ : V7Challenger),
    (TwoCursor.mk proof 4 proof.size).readFrontDigest64 = some (c₁,root) ∧
    c₁.readFrontExt5 = some (c₂,mask) ∧
    sampleChallengeExt5With O (observe O cert.params point targets em root mask) = some (t₃,ρ) ∧
    sampleChallengeExt5With O t₃ = some (t₄,γ) ∧ sampleChallengeExt5With O t₄ = some (t₅,β) ∧
    readOodSamplesWith O c₂ t₅ 2 = some (c,t₆,oods) ∧ sampleChallengeExt5With O t₆ = some (t,ξ)

/-- The actual round-zero setup and three updates. The same recorder
also covers the remaining verifier queries. The implication quantifies
over every polynomial with a sufficiently large agreement set. -/
def ThroughThree (H : Answers) (D : Table) (point targets : Array EF)
    (em : ExtraMaskOpening) (proof : ByteArray) (root : Digest64) (mask : EF) : Prop :=
  let a := fromDb D root point targets em mask
  ∃ (c : TwoCursor) (t : V7Challenger) (ρ γ β ξ claim : EF) (oods : Array (EF × EF)) (u : Updates),
    InitialTranscript D point targets em proof root mask c t ρ γ β ξ oods ∧
    proofRoot0 proof = some root ∧ ChMeta t 2 t.state .empty ∧
    FirstRound H D c t claim ∧ AllQueriesInDb H D (qWhirCoreGen (context point targets) c t 25) ∧
    oods.size = 2 ∧ u.Replay D c t claim ∧
    claim.toModel = a.ordinaryTarget ρ.toModel γ.toModel +
      β.toModel*a.highTarget ρ.toModel γ.toModel + ξ.toModel*(oods[0]!).2.toModel +
        ξ.toModel^2*(oods[1]!).2.toModel ∧
    let w := initialWeight a.x a.w β.toModel ξ.toModel (oods[0]!).1.toModel (oods[1]!).1.toModel
    ∀ (P : Fp5Model[X]) (B : Finset Fp5Model), B ⊆ dom → rc.cert.thrLo ≤ B.card →
      P.degree < rc.cert.d → (∀ z ∈ B, a.word ρ.toModel γ.toModel z = P.eval z) →
      u.finalClaim w P →
      a.ValidOn B ∧ P.eval (oods[0]!).1.toModel = (oods[0]!).2.toModel ∧
        P.eval (oods[1]!).1.toModel = (oods[1]!).2.toModel

variable {scope : Scope} {H : Answers} {D : Table} {point targets : Array EF}
  {em : ExtraMaskOpening} {proof : ByteArray} {root : Digest64} {mask : EF}

/-- Preserve the exact initial state needed for the three successive
sum-check queries, without choosing a second set of setup witnesses. -/
def ReadSetup (scope : Scope) (H : Answers) (D : Table) (point targets : Array EF)
    (em : ExtraMaskOpening) (proof : ByteArray) (root : Digest64) (mask : EF) : Prop :=
  let a := fromDb D root point targets em mask
  ∃ (c : TwoCursor) (t : V7Challenger) (ρ γ β ξ claim : EF) (oods : Array (EF × EF)),
    InitialTranscript D point targets em proof root mask c t ρ γ β ξ oods ∧
    proofRoot0 proof = some root ∧ ChMeta t 2 t.state .empty ∧ FirstRound H D c t claim ∧
    AllQueriesInDb H D (qWhirCoreGen (context point targets) c t 25) ∧
    oods.size = 2 ∧
    claim.toModel = combined γ ρ mask targets + β.toModel * combined γ ρ em.maskEval em.rDots +
      ∑ i : Fin oods.size, ξ.toModel ^ (1+i.val) * oods[i.val].2.toModel ∧
    ¬a.badRho ρ.toModel ∧ ¬a.badGamma ρ.toModel γ.toModel ∧
    ¬a.badBeta ρ.toModel γ.toModel β.toModel ∧
    ¬a.badXi ρ.toModel γ.toModel β.toModel (oods[0]!).1.toModel (oods[0]!).2.toModel
      (oods[1]!).1.toModel (oods[1]!).2.toModel ξ.toModel ∧
    Steps.readStart scope D t.state = some ⟨a,ρ,γ,β,ξ,(oods[0]!).1,(oods[1]!).1,claim⟩

theorem read_setup (nc : ¬ DbHasCollision whirObs D)
    (fixed : Aligned scope D point targets em) (clean : ¬Hit scope D)
    (ht : targets.size = 20) (hd : em.rDots.size = 20)
    (rec : Recorded H D point targets em proof root mask) :
    ReadSetup scope H D point targets em proof root mask := by
  obtain ⟨c₁,c₂,c₃,t₃,t₄,t₅,t₆,t₇,ρ,γ,β,ξ,claim,oods,p,
    _,rd,rm,tags,hr,hg,hb,ho,hc,setup,cl,first,rest⟩ := rec
  obtain ⟨y₁,o₀,o₁,y₂,k₁,k₀a,k₁a,k₂,hm₇⟩ := setup
  obtain ⟨hm,aligned₁⟩ := first_aligned (point := point) (targets := targets) nc tags k₁
  have read₁ := readFirst_eq (scope := scope) (init := (initial D point targets).state)
    nc fixed tags
  have ok₁ := clean_first clean k₁ read₁
  let s := fromDb D root point targets em mask
  obtain ⟨⟨n,scan⟩,rho,gamma,beta⟩ :=
    s.first_clean (ch := observe (whirOracleOfDbFor 5 D) cert.params point targets em root mask)
      (y := y₁) aligned₁ hr hg hb ho ok₁
  have read₂ := readSecond_eq nc k₁ k₀a k₁a read₁ scan
  have ok₂ := clean_second clean k₂ read₂
  have aligned₂ := second_aligned (y₁ := y₁) nc hm hr hg hb ho k₀a k₁a k₂
  have xi := s.second_clean (y := y₂) (r := ρ.toModel) (g := γ.toModel) (b := β.toModel)
    (z₀ := (oods[0]!).1.toModel) (y₀ := (oods[0]!).2.toModel)
    (z₁ := (oods[1]!).1.toModel) (y₁ := (oods[1]!).2.toModel) aligned₂ hc ok₂
  obtain ⟨len,_⟩ := readOodSamplesWith_extract ho
  obtain ⟨_,last⟩ := Steps.scan_second aligned₂ hc ok₂
  have scalar := scalar_eq D root point targets em mask ρ γ β ξ claim oods ht hd len cl
  have st := Steps.readStart_eq nc k₂ read₂ last scalar
  refine ⟨c₃,t₇,ρ,γ,β,ξ,claim,oods,⟨c₁,c₂,t₃,t₄,t₅,t₆,rd,rm,hr,hg,hb,ho,hc⟩,
    by rw [proofRoot0,rd]; rfl,
    by rw [hm₇.2.2.2.1]; exact hm₇,first,rest,len,cl,rho,gamma,beta,xi,?_⟩
  rw [hm₇.2.2.2.1]
  exact st

theorem transfer_three (nc : ¬ DbHasCollision whirObs D)
    (ht : targets.size = 20) (hd : em.rDots.size = 20) (hw : em.msbWeights.size ≤ 2^22)
    (setup : ReadSetup scope H D point targets em proof root mask)
    (safe : ∀ {base : Steps.Start} {u : Updates} {c : TwoCursor} {t : V7Challenger},
      Steps.readStart scope D t.state = some base → ChMeta t 2 t.state .empty →
      u.Replay D c t base.claim →
      ¬u.Hit base.weight base.claim base.active base.rho.toModel base.gamma.toModel D) :
    ThroughThree H D point targets em proof root mask := by
  obtain ⟨c,t,ρ,γ,β,ξ,claim,oods,init,root₀,hm,first,rest,sz,eq,hr,hg,hb,hx,start⟩ := setup
  obtain ⟨u,run⟩ := first_updates nc hm first
  have no := safe start hm run
  refine ⟨c,t,ρ,γ,β,ξ,claim,oods,u,init,root₀,hm,first,rest,sz,run,
    scalar_eq D root point targets em mask ρ γ β ξ claim oods ht hd sz eq,?_⟩
  intro w P B sub large deg agree out
  have mem : P ∈ (fromDb D root point targets em mask).candidates ρ.toModel γ.toModel := by
    rw [Instance.candidates,mem_singleJohnsonList]
    exact ⟨deg,large.trans (Finset.card_le_card fun z hz => Finset.mem_filter.mpr
      ⟨sub hz,agree z hz⟩)⟩
  have initial := (u.backward_or_hit w claim run mem out).resolve_right no
  have size : (fromDb D root point targets em mask).w.size ≤ 2^22 := by
    rw [fromDb]; exact hw
  have total := initial.trans (scalar_eq D root point targets em mask ρ γ β ξ claim oods ht hd sz eq)
  exact (fromDb D root point targets em mask).recover size sub large deg agree total hr hg hb hx

end Cryptix.CertiAkita.BlindedHop.Weighted
