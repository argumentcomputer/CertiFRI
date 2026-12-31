import CryptixProofs.CertiAkita.WeightedAdaptiveSeed
import CryptixProofs.CertiAkita.WeightedRecorderBound

/-!
# Recovering the public arrays on a recorded weighted execution

The verified shape fixes the byte split. The recorded two-query
initialization authenticates both the exact seed preimage and the
zero-round absorption. Under collision freedom the remaining alignment
condition is precisely the supplied policy on sparse weights.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Hop4AirSound

attribute [local irreducible] AllQueriesInDb dbAbsorbInfo dbPreimage decodeDigest64
  verifyWhirZkWithWeightWith recorder fromDb

variable {D : Table} {H : Answers} {point targets : Array EF}

private theorem digest_key {tag : Blake2bDomain} {b : ByteArray}
    (dom : tag ≠ .whirSqueeze) (fit : b.size ≤ whirMaxHashBytes)
    (all : AllQueriesInDb H D (qHashDigest tag b)) :
    ∃ y, D (.hash tag (BoundedBytes.ofByteArray b fit)) = some y ∧
      (qHashDigest tag b).run H = y 0 := by
  have run := qHashDigest_run_eq_for (R := 5) dom all
  unfold qHashDigest at all
  obtain ⟨key,_,hash⟩ := qHash_allInDb_for (R := 5) dom fit (allQueriesInDb_bind.mp all).1
  exact ⟨_,key,run.trans hash⟩

def seedKey (point targets : Array EF) (hp : point.size = 22) (ht : targets.size = 20) :
    WhirQromX :=
  .hash .whirTranscriptInit (BoundedBytes.ofByteArray (whirSeedPreimage cert.params point targets)
    (by rw [seed_size hp ht]; decide))

theorem init_keys (hp : point.size = 22) (ht : targets.size = 20)
    (record : AllQueriesInDb H D (qInitChallenger cert.params point targets)) :
    ∃ seed result, D (seedKey point targets hp ht) = some seed ∧
      D (absorb1Key 0 V7Challenger.zeroDigest (seed 0)) = some result ∧
      (initWhirChallengerMultiWith (whirOracleOfDbFor 5 D) cert.params point targets).state =
        result 0 := by
  rw [←qInitChallenger_allInDb_for (R := 5) record]
  unfold qInitChallenger at record ⊢
  obtain ⟨first,cont⟩ := allQueriesInDb_bind.mp record
  obtain ⟨seed,k₀,h₀⟩ := digest_key (by decide) (by rw [seed_size hp ht];decide) first
  rw [h₀] at cont
  obtain ⟨second,_⟩ := allQueriesInDb_bind.mp cont
  obtain ⟨result,k₁,h₁⟩ := digest_key (by decide)
    (absorbMsg_digest64_size_le 0 V7Challenger.zeroDigest (seed 0)) second
  refine ⟨seed,result,k₀,k₁,?_⟩
  rw [run_bind_whir,h₀,run_bind_whir]
  change (qHashDigest .whirAbsorb
    (absorbMsg 0 V7Challenger.zeroDigest (digest64Bytes (seed 0)))).run H = _
  exact h₁

theorem lookup_init (nc : ¬DbHasCollision whirObs D)
    (hp : point.size = 22) (ht : targets.size = 20)
    (record : AllQueriesInDb H D (qInitChallenger cert.params point targets)) :
    lookup D (initWhirChallengerMultiWith (whirOracleOfDbFor 5 D)
      cert.params point targets).state = some (point,targets) := by
  obtain ⟨seed,result,k₀,k₁,init⟩ := init_keys hp ht record
  unfold absorb1Key at k₁
  rw [lookup,init,dbAbsorbInfo_of_noCol nc k₁,Option.bind_some]
  dsimp only
  rw [ite_eq_left (by decide),decodeDigest64_digest64Bytes,Option.bind_some,
    dbPreimage_of_eq nc k₀,Option.bind_some]
  dsimp only [seedKey,tagged]
  rw [ite_eq_left (by decide),BoundedBytes.toByteArray_ofByteArray]
  exact (decode_iff _ _).mpr ⟨hp,ht,rfl⟩

variable {i : Input} {root : Digest64} {mask : EF}

theorem lookup_accepted (nc : ¬DbHasCollision whirObs D)
    (run : verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params i.point i.targets
      (some i.em) i.proof = some (root,mask))
    (keys : AllQueriesInDb H D (recorder i.point i.targets i.em i.proof)) :
    lookup D (initWhirChallengerMultiWith (whirOracleOfDbFor 5 D)
      cert.params i.point i.targets).state = some (i.point,i.targets) := by
  obtain ⟨_,_,_,hp,ht,_⟩ := p1_2_verifyWhirZkWithWeight_extraMask_guards _ _ _ _ _ _ _ _ run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,record,_⟩ := recorder_sound nc run keys
  exact lookup_init nc hp ht record

theorem aligned_iff (policy : Policy) (nc : ¬DbHasCollision whirObs D)
    (run : verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params i.point i.targets
      (some i.em) i.proof = some (root,mask))
    (keys : AllQueriesInDb H D (recorder i.point i.targets i.em i.proof)) :
    Aligned (scope policy D) D i.point i.targets i.em ↔
      policy i.point i.targets = i.em.msbWeights := by
  unfold Aligned scope
  dsimp only
  rw [lookup_accepted nc run keys]
  simp only [Option.getD_some,Parameters.mk.injEq,true_and]

theorem aligned (policy : Policy) (nc : ¬DbHasCollision whirObs D)
    (agree : policy i.point i.targets = i.em.msbWeights)
    (run : verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params i.point i.targets
      (some i.em) i.proof = some (root,mask))
    (keys : AllQueriesInDb H D (recorder i.point i.targets i.em i.proof)) :
    Aligned (scope policy D) D i.point i.targets i.em :=
  (aligned_iff policy nc run keys).mpr agree

end Cryptix.CertiAkita.BlindedHop.Weighted.Adaptive
