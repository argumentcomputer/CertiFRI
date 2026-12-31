import CryptixProofs.CertiAkita.WeightedRecorderSound
import CryptixProofs.CertiAkita.WeightedAlgebraDraws

/-!
# The two XOF buffers behind the recorded weighted transcript

The first flush contains exactly the root and the four weighted
observations. The second contains the two OOD digests. Both use the
XOF words physically supplied by the stored answers.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines

variable {D : Table} {point targets : Array EF} {root : Digest64} {em : ExtraMaskOpening}
  {mask ρ γ β : EF} {p : Pending} {y₁ y₂ o₀ o₁ : WhirQromY}

abbrev initial (D : Table) (point targets : Array EF) :=
  initWhirChallengerMultiWith (whirOracleOfDbFor 5 D) cert.params point targets

private theorem more {ch : V7Challenger} {s : Digest64} {b : ByteArray}
    (hm : ChMeta ch 0 s b) (d : Digest64) :
    ChMeta (ch.observeDigest64 d) 0 s (b ++ digest64Bytes d) := by
  refine ⟨hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,?_⟩
  change ch.pending ++ digest64Bytes d = _
  rw [hm.2.2.2.2]

theorem first_aligned (nc : ¬ DbHasCollision whirObs D)
    (tags : Tags D p root mask em)
    (key : D (p.key (initial D point targets).state) = some y₁) :
    let O := whirOracleOfDbFor 5 D
    let c := chFlushWith O (observe O cert.params point targets em root mask)
    ChMeta c 1 (y₁ 0) .empty ∧ XofStreamAligned O (wordsOf y₁) c 0 := by
  have hm : ChMeta (observe (whirOracleOfDbFor 5 D) cert.params point targets em root mask)
      0 (initial D point targets).state p.bytes := by
    obtain ⟨sz,u,v,w,z,h₁,h₂,h₃,h₄,rfl⟩ := tags
    have h₀ : ChMeta (initial D point targets) 0 (initial D point targets).state .empty :=
      chInitWith_meta _ _
    unfold observe observeTaggedWith
    rw [whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) h₁,
      whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) h₂]
    unfold resHashKey at h₃
    unfold encodeExt5Arr at h₃
    rw [whirOracleOfDbFor_hashBytes_ne_sqz (by decide) _ h₃,
      whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) h₄]
    exact more (more (more (observeDigest64_meta_one (observeDigest64_meta_empty h₀ root) _) _) _) _
  exact chFlushWith_aligned_abs_for (R := 5) nc hm
    (by rw [p.size]; decide) (by decide) (p.fits _) key

private theorem advance {O : WhirHashOracle} {t u : V7Challenger}
    {x : EF} {r : UInt64} {s : Digest64} (hm : ChMeta t r s .empty)
    (h : sampleChallengeExt5With O t = some (u,x)) : ChMeta u r s .empty := by
  have e : chFlushWith O t = t := by unfold chFlushWith; rw [hm.2.2.2.2]; rfl
  exact sampleChallengeExt5With_meta (by rw [e]; exact hm) h

attribute [local irreducible] sampleChallengeExt5With readOodSamplesWith chFlushWith xofWords

private theorem align_pair {t : V7Challenger} {s d e : Digest64} (nc : ¬ DbHasCollision whirObs D)
    (hm : ChMeta t 1 s (digest64PairBytes d e))
    (key : D (absorb2Key 2 s d e) = some y₂) :
    XofStreamAligned (whirOracleOfDbFor 5 D) (wordsOf y₂)
      (chFlushWith (whirOracleOfDbFor 5 D) t) 0 := by
  unfold absorb2Key at key
  have h12 : (1:UInt64) + 1 = 2 := rfl
  rw [← h12] at key
  have role : isWhirAbsSqzRoundFor 5 ((1:UInt64)+1) = true := by decide
  have out := chFlushWith_aligned_abs_for nc hm (by rw [digest64PairBytes_size]; decide)
    role (absorbMsg_digest64Pair_size_le _ _ _ _) key
  exact out.2

private theorem observe_pair {s d e : Digest64} {a b : EF} {O : WhirHashOracle}
    {t₀ t₁ t₂ : V7Challenger}
    (m : ChMeta t₀ 1 s .empty)
    (h₀ : t₁ = observeTaggedWith O t₀ .whirOod (GoldilocksExt5.pushBytes .empty a))
    (h₁ : t₂ = observeTaggedWith O t₁ .whirOod (GoldilocksExt5.pushBytes .empty b))
    (k₀ : O.hashBytes .whirOod (GoldilocksExt5.pushBytes .empty a) = d)
    (k₁ : O.hashBytes .whirOod (GoldilocksExt5.pushBytes .empty b) = e) :
    ChMeta t₂ 1 s (digest64PairBytes d e) := by
  rw [h₁,h₀]
  unfold observeTaggedWith
  rw [k₀,k₁]
  exact observeDigest64_meta_one (observeDigest64_meta_empty m _) _

private theorem after_ood {s : Digest64}
    {c c' : TwoCursor} {t t' : V7Challenger} {oods : Array (EF × EF)}
    (hm : ChMeta t 1 s .empty)
    (ho : readOodSamplesWith (whirOracleOfDbFor 5 D) c t 2 = some (c',t',oods))
    (k₀ : D (ext5HashKey .whirOod (oods[0]!).2) = some o₀)
    (k₁ : D (ext5HashKey .whirOod (oods[1]!).2) = some o₁) :
    ChMeta t' 1 s (digest64PairBytes (o₀ 0) (o₁ 0)) := by
  obtain ⟨sz,a,_,b,ha,hb₀,hb₂,_,_,draw,obs⟩ := readOodSamplesWith_extract ho
  have h₀ : 0 < oods.size := by omega
  have h₁ : 1 < oods.size := by omega
  have hm₆ : ChMeta (b 0) 1 s .empty := by
    rw [hb₀]
    rw [← ha] at hm
    exact advance (advance hm (draw 0)) (draw 1)
  rw [getElem!_pos oods 0 h₀] at k₀
  rw [getElem!_pos oods 1 h₁] at k₁
  rw [← hb₂]
  exact observe_pair (O := whirOracleOfDbFor 5 D) (a := (oods[0]'h₀).2)
    (b := (oods[1]'h₁).2) (t₁ := b 1) hm₆ (obs 0).2 (obs 1).2
    (whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) k₀)
    (whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) k₁)

theorem second_aligned (nc : ¬ DbHasCollision whirObs D)
    {c c' : TwoCursor} {t t₃ t₄ t₅ t₆ : V7Challenger} {oods : Array (EF × EF)}
    (hm : ChMeta (chFlushWith (whirOracleOfDbFor 5 D) t) 1 (y₁ 0) .empty)
    (hr : sampleChallengeExt5With (whirOracleOfDbFor 5 D) t = some (t₃,ρ))
    (hg : sampleChallengeExt5With (whirOracleOfDbFor 5 D) t₃ = some (t₄,γ))
    (hb : sampleChallengeExt5With (whirOracleOfDbFor 5 D) t₄ = some (t₅,β))
    (ho : readOodSamplesWith (whirOracleOfDbFor 5 D) c t₅ 2 = some (c',t₆,oods))
    (k₀ : D (ext5HashKey .whirOod (oods[0]!).2) = some o₀)
    (k₁ : D (ext5HashKey .whirOod (oods[1]!).2) = some o₁)
    (key : D (absorb2Key 2 (y₁ 0) (o₀ 0) (o₁ 0)) = some y₂) :
    XofStreamAligned (whirOracleOfDbFor 5 D) (wordsOf y₂)
      (chFlushWith (whirOracleOfDbFor 5 D) t₆) 0 := by
  have hm₅ := advance (advance (sampleChallengeExt5With_meta hm hr) hg) hb
  exact align_pair nc (after_ood hm₅ ho k₀ k₁) key

end Cryptix.CertiAkita.BlindedHop.Weighted
