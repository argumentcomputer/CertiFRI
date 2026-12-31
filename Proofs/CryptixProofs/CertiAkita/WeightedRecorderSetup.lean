import CryptixProofs.CertiAkita.WeightedRecorderKeys

/-!
# Exact alignment of the two weighted setup flushes

The extra mask changes the first payload and consumes one additional
extension challenge before the two OOD points. The second flush and
the starting round number of the first sum-check stay unchanged.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom

-- Keep the complete five-round traversal abstract in the setup lemmas.
attribute [local irreducible] AllQueriesInDb

variable {H : Answers} {D : Table} {point targets : Array EF}

private theorem empty_flush {O : WhirHashOracle} {t : V7Challenger}
    (h : t.pending = .empty) : chFlushWith O t = t := by
  unfold chFlushWith
  rw [h]
  rfl

/-- One fresh extension challenge with the same sample cursor and
rejection path under the database oracle and the recorded XOF block. -/
private theorem step {xof : Fin 24 → Digest64} {ch t : V7Challenger}
    {r : UInt64} {s : Digest64} {x : EF}
    (hm : ChMeta ch r s .empty)
    (eq : ∀ i, (whirOracleOfDbFor 5 D).hashBytes .whirSqueeze (squeezeMsg r s i) =
      (xofOnlyOracle xof).hashBytes .whirSqueeze (squeezeMsg r s i))
    (sample : sampleChallengeExt5With (whirOracleOfDbFor 5 D) ch = some (t,x)) :
    sampleChallengeExt5With (xofOnlyOracle xof) ch = some (t,x) ∧ ChMeta t r s .empty := by
  refine ⟨(sampleChallengeExt5With_congr_flushed hm eq).symm.trans sample,?_⟩
  exact sampleChallengeExt5With_meta (by rw [empty_flush hm.2.2.2.2]; exact hm) sample

private theorem second_flush (nc : ¬ DbHasCollision whirObs D)
    {c : TwoCursor} {ch t : V7Challenger} {s d₀ d₁ : Digest64} {ξ : EF}
    (hm : ChMeta ch 1 s (digest64PairBytes d₀ d₁))
    (sample : sampleChallengeExt5With (whirOracleOfDbFor 5 D) ch = some (t,ξ))
    (all : AllQueriesInDb H D (qCombine point targets c ch)) :
    ∃ y, D (absorb2Key 2 s d₀ d₁) = some y ∧ ChMeta t 2 (y 0) .empty ∧
      AllQueriesInDb H D (qWhirCoreGen (context point targets) c t 25) := by
  unfold qCombine at all
  obtain ⟨fl,all⟩ := allQueriesInDb_bind.mp all
  obtain ⟨key,run,hmeta⟩ := qFlush_allInDb_for (R := 5) hm
    (by rw [digest64PairBytes_size]; decide) (absorbMsg_digest64Pair_size_le _ _ _ _) fl
  have eq := xofOnlyOracle_eq_db_abs_for (R := 5) nc (by decide) key
  have yes := (sampleChallengeExt5With_congr_flushed hmeta eq).symm.trans
    ((sampleChallengeExt5With_eq_flush _ _).symm.trans sample)
  rw [run] at all
  dsimp only at all
  rw [yes] at all
  exact ⟨_,key,sampleChallengeExt5With_meta hmeta sample,all⟩

def SetupKeys (D : Table) (p : Pending) (init : Digest64) (oods : Array (EF × EF))
    (t : V7Challenger) : Prop :=
  ∃ y₁ o₀ o₁ y₂ : WhirQromY,
    D (p.key init) = some y₁ ∧
    D (ext5HashKey .whirOod (oods[0]!).2) = some o₀ ∧
    D (ext5HashKey .whirOod (oods[1]!).2) = some o₁ ∧
    D (absorb2Key 2 (y₁ 0) (o₀ 0) (o₁ 0)) = some y₂ ∧
    ChMeta t 2 (y₂ 0) .empty

theorem setup_keys (nc : ¬ DbHasCollision whirObs D)
    {p : Pending} {init : Digest64} {c₂ c₃ : TwoCursor}
    {ch t₃ t₄ t₅ t₆ t₇ : V7Challenger} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
    (hm : ChMeta ch 0 init p.bytes)
    (hr : sampleChallengeExt5With (whirOracleOfDbFor 5 D) ch = some (t₃,ρ))
    (hg : sampleChallengeExt5With (whirOracleOfDbFor 5 D) t₃ = some (t₄,γ))
    (hb : sampleChallengeExt5With (whirOracleOfDbFor 5 D) t₄ = some (t₅,β))
    (ho : readOodSamplesWith (whirOracleOfDbFor 5 D) c₂ t₅ 2 = some (c₃,t₆,oods))
    (hc : sampleChallengeExt5With (whirOracleOfDbFor 5 D) t₆ = some (t₇,ξ))
    (all : AllQueriesInDb H D (qCoins point targets c₂ ch)) :
    SetupKeys D p init oods t₇ ∧
      AllQueriesInDb H D (qWhirCoreGen (context point targets) c₃ t₇ 25) := by
  unfold qCoins at all
  obtain ⟨fl,all⟩ := allQueriesInDb_bind.mp all
  obtain ⟨key,run,hmeta⟩ := qFlush_allInDb_for (R := 5) hm (by rw [p.size]; decide) (p.fits init) fl
  have eq := xofOnlyOracle_eq_db_abs_for (R := 5) nc (by decide) key
  have first := (sampleChallengeExt5With_congr_flushed hmeta eq).symm.trans
    ((sampleChallengeExt5With_eq_flush _ _).symm.trans hr)
  have hm₃ := sampleChallengeExt5With_meta hmeta hr
  obtain ⟨second,hm₄⟩ := step hm₃ eq hg
  obtain ⟨third,hm₅⟩ := step hm₄ eq hb
  rw [run] at all
  dsimp only at all
  rw [first] at all
  dsimp only at all
  rw [second] at all
  dsimp only at all
  rw [third] at all
  dsimp only at all
  obtain ⟨ood,all⟩ := allQueriesInDb_bind.mp all
  obtain ⟨o₀,o₁,k₀,k₁,out,hm₆⟩ := qReadOod2_allInDb_for hm₅ eq ho ood
  rw [out] at all
  dsimp only at all
  obtain ⟨y₂,k₂,hm₇,core⟩ := second_flush nc hm₆ hc all
  exact ⟨⟨_,o₀,o₁,y₂,key,k₀,k₁,k₂,hm₇⟩,core⟩

end Cryptix.CertiAkita.BlindedHop.Weighted
