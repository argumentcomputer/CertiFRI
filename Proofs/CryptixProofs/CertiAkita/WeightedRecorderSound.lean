import CryptixProofs.CertiAkita.WeightedRecorderSteps

/-!
# From accepted weighted WHIR bytes to recorded setup and sum-check keys

The database oracle, raw WHIR body, public arrays and extra mask are
identical on both sides. The only recording hypotheses are that the
database has no observation collision and it contains the recorder's
queries. This is a conditional transcript theorem, without a forgery
probability bound.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Exec.Hop4AirSound

attribute [local irreducible] AllQueriesInDb

variable {H : Answers} {D : Table} {point targets : Array EF} {em : ExtraMaskOpening}
  {proof : ByteArray} {root : Digest64} {mask : EF}

private theorem header {O : WhirHashOracle} {p : WhirParams}
    (run : verifyWhirZkWithWeightWith O p point targets (some em) proof = some (root,mask)) :
    TwoCursor.init proof = some (.zk,⟨proof,4,proof.size⟩) := by
  unfold verifyWhirZkWithWeightWith at run
  by_cases hg : (p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid ||
      point.size != p.logNumRows || targets.size != p.numCols) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at run
    cases run
  rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at run
  dsimp only at run
  obtain ⟨⟨mode,c⟩,init,run⟩ := Option.bind_eq_some_iff.mp run
  by_cases hm : (mode != .zk) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)] at run
    cases run
  have m : mode = .zk := by simpa using hm
  subst mode
  rw [init, ((twoCursor_init_zk_iff _ _).mp init).2.2.2.2.2]

def Recorded (H : Answers) (D : Table) (point targets : Array EF) (em : ExtraMaskOpening)
    (proof : ByteArray) (root : Digest64) (mask : EF) : Prop :=
  let O := whirOracleOfDbFor 5 D
  let init := initWhirChallengerMultiWith O cert.params point targets
  ∃ (c₁ c₂ c₃ : TwoCursor) (t₃ t₄ t₅ t₆ t₇ : V7Challenger)
      (ρ γ β ξ claim : EF) (oods : Array (EF × EF)) (pending : Pending),
    AllQueriesInDb H D (qInitChallenger cert.params point targets) ∧
    (TwoCursor.mk proof 4 proof.size).readFrontDigest64 = some (c₁,root) ∧
    c₁.readFrontExt5 = some (c₂,mask) ∧
    Tags D pending root mask em ∧
    sampleChallengeExt5With O (observe O cert.params point targets em root mask) = some (t₃,ρ) ∧
    sampleChallengeExt5With O t₃ = some (t₄,γ) ∧
    sampleChallengeExt5With O t₄ = some (t₅,β) ∧
    readOodSamplesWith O c₂ t₅ 2 = some (c₃,t₆,oods) ∧
    sampleChallengeExt5With O t₆ = some (t₇,ξ) ∧
    SetupKeys D pending init.state oods t₇ ∧
    claim.toModel = combined γ ρ mask targets + β.toModel * combined γ ρ em.maskEval em.rDots +
      ∑ i : Fin oods.size, ξ.toModel ^ (1+i.val) * oods[i.val].2.toModel ∧
    FirstRound H D c₃ t₇ claim ∧
    AllQueriesInDb H D (qWhirCoreGen (context point targets) c₃ t₇ 25)

theorem recorder_sound (nc : ¬ DbHasCollision whirObs D)
    (run : verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params point targets
      (some em) proof = some (root,mask))
    (all : AllQueriesInDb H D (recorder point targets em proof)) :
    Recorded H D point targets em proof root mask := by
  obtain ⟨_,_,_,pt,ts,dots,weights⟩ :=
    p1_2_verifyWhirZkWithWeight_extraMask_guards _ _ _ _ _ _ _ _ run
  obtain ⟨c₁,c₂,c₃,t₃,t₄,t₅,t₆,t₇,ρ,γ,β,ξ,claim,oods,rd,rm,hr,hg,hb,ho,hc,cl,sc⟩ :=
    started (by decide) run
  have args : ¬ (point.size ≠ cert.params.logNumRows ∨ targets.size ≠ cert.params.numCols) :=
    not_or.mpr ⟨not_not.mpr pt,not_not.mpr ts⟩
  have valid : ¬ (em.rDots.size ≠ cert.params.numCols ∨
      em.msbWeights.size > 2 ^ cert.params.logNumRows) := not_or.mpr
    ⟨not_not.mpr dots,not_lt.mpr weights⟩
  unfold recorder at all
  rw [ite_eq_right args,header run] at all
  dsimp only at all
  obtain ⟨init,all⟩ := allQueriesInDb_bind.mp all
  rw [rd] at all
  dsimp only at all
  rw [rm] at all
  dsimp only at all
  rw [ite_eq_right valid,qInitChallenger_allInDb_for (R := 5) init] at all
  obtain ⟨obs,all⟩ := allQueriesInDb_bind.mp all
  have h0 : ChMeta (initWhirChallengerMultiWith (whirOracleOfDbFor 5 D) cert.params point targets) 0
      (initWhirChallengerMultiWith (whirOracleOfDbFor 5 D) cert.params point targets).state .empty :=
    chInitWith_meta _ _
  obtain ⟨agree,p,tags,hm⟩ := observations dots h0 obs
  rw [agree] at all
  obtain ⟨setup,core⟩ := setup_keys nc hm hr hg hb ho hc all
  have first : FirstRound H D c₃ t₇ claim := by
    obtain ⟨_,_,_,_,_,_,_,_,hm₇⟩ := setup
    exact first_keys nc hm₇ sc core
  exact ⟨c₁,c₂,c₃,t₃,t₄,t₅,t₆,t₇,ρ,γ,β,ξ,claim,oods,p,
    init,rd,rm,tags,hr,hg,hb,ho,hc,setup,cl,first,core⟩

theorem recorded_trace (nc : ¬ DbHasCollision whirObs D)
    (run : verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params point targets
      (some em) proof = some (root,mask))
    {Nv : ℕ} (budget : whirVerifierQueryBound ≤ Nv) (ans : ℕ → WhirQromY)
    (trace : ∀ k < Nv, ∀ x, nextQueryAt ans k (recorder point targets em proof) = some x →
      ans k = H x ∧ D x = some (H x)) :
    Recorded H D point targets em proof root mask :=
  recorder_sound nc run (allQueriesInDb_of_verTrace ((recorder_bound ..).mono budget) trace)

end Cryptix.CertiAkita.BlindedHop.Weighted
