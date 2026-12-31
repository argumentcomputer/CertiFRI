import CryptixProofs.CertiAkita.WeightedEntry
import CryptixProofs.CertiAkita.WeightedInterRate
import CryptixProofs.CertiAkita.WeightedQueryGlueTerminal

/-!
# Sum-check transcripts shared by the M22 intermediate and final rounds

A path projects a single executed triple of messages and challenges,
with its database lookups. Its input weight is a parameter. In particular
the round-one seed can carry the weighted round-zero output.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Transition

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

abbrev Round (D : Table) (k : ℕ) (c : TwoCursor) (t : V7Challenger) (v : EF)
    (root : Digest64) (γ ρ : EF) (off : ℕ) :=
  WhirInterRoundData (whirOracleOfDbFor 5 D) Inter.ctx.pAct k c t v root γ (some ρ)
    (Inter.count k) off

abbrev Last (D : Table) (c : TwoCursor) (t : V7Challenger) (v : EF) (root : Digest64) :=
  WhirFinalRoundData (whirOracleOfDbFor 5 D) Inter.ctx.pAct 4 c t v root (Inter.count 4)

structure Path (D : Table) (k : ℕ) (t : V7Challenger) (v : EF)
    (t' : V7Challenger) (v' : EF) (xs : Array EF) where
  ch : Fin 4 → V7Challenger
  val : Fin 4 → EF
  a : Fin 3 → EF
  b : Fin 3 → EF
  first : ch 0 = t
  last : ch 3 = t'
  start : val 0 = v
  finish : val 3 = v'
  run : ∀ j : Fin 3,
    sampleChallengeExt5With (whirOracleOfDbFor 5 D)
      (observeTaggedWith (whirOracleOfDbFor 5 D) (ch j.castSucc) .whirSumcheck
        (encodeSumcheckRound (a j) (b j))) = some (ch j.succ,xs[j.val]!) ∧
    val j.succ = sumcheckEvalDeg2 (a j) (sumcheckRecoverC1 (val j.castSucc) (a j) (b j))
      (b j) xs[j.val]!
  keys : AllScStepsInDb D (6*k+2).toUInt64 3 a b ch

variable {D : Table} {k m off : ℕ} {c : TwoCursor} {t t' : V7Challenger}
  {v v' γ ρ : EF} {root : Digest64} {xs : Array EF}

abbrev Keys (rd : Round D k c t v root γ ρ off) :=
  InterRoundKeysInDbGen 5 D Inter.ctx.pAct k (6*k+2).toUInt64 c t v root γ (some ρ)
    (Inter.count k) off rd

abbrev LastKeys (rd : Last D c t v root) :=
  FinalRoundKeysInDbGen 5 4 D Inter.ctx.pAct c t v root (Inter.count 4) rd

def mid (rd : Round D k c t v root γ ρ off) (keys : Keys rd) :
    Path D k t v rd.t1 rd.claim1 rd.roundAlphas :=
  ⟨keys.chsSc,keys.sigmasSc,keys.c0s,keys.c2s,keys.hSc0.2.1,keys.hSc0.2.2.1,
    keys.hSc0.2.2.2.1,keys.hSc0.2.2.2.2,
    fun j => (keys.hScStep j).choose_spec.2.2,keys.hScDb⟩

def finalPath (rd : Last D c t v root) (keys : LastKeys rd) :
    Path D 4 t v rd.t1 rd.claimOut rd.roundAlphas :=
  ⟨keys.chsSc,keys.sigmasSc,keys.c0s,keys.c2s,keys.hSc0.2.1,keys.hSc0.2.2.1,
    keys.hSc0.2.2.2.1,keys.hSc0.2.2.2.2,
    fun j => (keys.hScStep j).choose_spec.2.2,keys.hScDb⟩

namespace Path

variable (p : Path D k t v t' v' xs)

def out (e : RoundEntryState (m+3)) : InterSc3State m :=
  ⟨⟨⟨e,p.a 0,p.b 0,xs[0]!⟩,p.a 1,p.b 1,xs[1]!⟩,p.a 2,p.b 2,xs[2]!⟩

theorem claim {e : RoundEntryState (m+3)} (start : e.claim = v.toModel) :
    (p.out e).claim3 = v'.toModel := by
  have step (j : Fin 3) := congrArg GoldilocksExt5.toModel (p.run j).2
  simp only [Qrom.sumcheckEvalDeg2_refines] at step
  have h₀ := step 0
  have h₁ := step 1
  have h₂ := step 2
  change (p.val 1).toModel = _ at h₀
  change (p.val 2).toModel = _ at h₁
  change (p.val 3).toModel = _ at h₂
  rw [p.finish] at h₂
  simp only [out,InterSc3State.claim3,InterSc2State.claim2,InterSc1State.claim1,start,← p.start]
  rw [h₂]
  congr 2
  exact (congrArg (fun z => eval xs[1]!.toModel (proverScPoly z (p.a 1).toModel (p.b 1).toModel)) h₀.symm).trans h₁.symm

theorem weight (e : RoundEntryState (m+3)) :
    (p.out e).wt3 = Query.threeFolds xs e.wt := rfl

end Path

end Cryptix.CertiAkita.BlindedHop.Weighted.Transition
