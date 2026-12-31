import CryptixProofs.CertiAkita.WeightedQueryLeaf

/-!
# Two extension samples at an M22 root absorption

This argument depends only on the round role, with arbitrary query
count and glue offset. Absorption of the two OOD answers follows both
draws, in their original order.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Transition

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

attribute [local irreducible] sampleChallengeExt5With readOodSamplesWith

theorem root_stream {D : Table} {c : TwoCursor} {t : V7Challenger} {v : EF}
    {root : Digest64} {γ ρ : EF} {k q off : ℕ} {r : UInt64} (nc : ¬DbHasCollision whirObs D)
    (rd : WhirInterRoundData (whirOracleOfDbFor 5 D) Query.active k c t v root γ (some ρ) q off)
    (keys : InterRoundKeysInDbGen 5 D Query.active k r c t v root γ (some ρ) q off rd)
    (hm : ChMeta rd.t1 (r+3) rd.t1.state .empty) (role : isWhirAbsSqzRoundFor 5 (r+4) = true) :
    rd.nextOod.size = 2 ∧
    (∀ n x z, xofScanTwoExt5 (wordsOf keys.yRoot) 0 = some (n,x,z) →
      x = (rd.nextOod[0]!).1 ∧ z = (rd.nextOod[1]!).1) ∧
    ChMeta rd.t3 (r+4) (keys.yRoot 0) (digest64PairBytes (keys.yOod0 0) (keys.yOod1 0)) := by
  let O := whirOracleOfDbFor 5 D
  have oods : readOodSamplesWith O rd.c2 (rd.t1.observeDigest64 rd.nextRoot) 2 =
      some (rd.c3,rd.t3,rd.nextOod) := rd.hoods
  obtain ⟨len,ch,_,path,h0,p0,p2,_,_,sample,obs⟩ := readOodSamplesWith_extract oods
  have start : ChMeta (ch 0) (r+3) rd.t1.state (digest64Bytes rd.nextRoot) := by
    rw [h0];exact observeDigest64_meta_empty hm _
  have key : D (absorb1Key (r+4) rd.t1.state rd.nextRoot) = some keys.yRoot := keys.hRootDb
  have add : r+4 = r+3+1 := by rw [add_assoc];rfl
  rw [add] at key role ⊢
  unfold absorb1Key at key
  obtain ⟨metaRoot,alignment⟩ := chFlushWith_aligned_abs_for (R := 5) nc start
    (by rw [digest64Bytes_size]; decide) role
    (absorbMsg_digest64_size_le _ _ _) key
  have first : sampleChallengeExt5With O (ch 0) = some (ch 1,(rd.nextOod[0]!).1) := by
    rw [getElem!_pos _ _ (by omega)]; exact sample 0
  have second : sampleChallengeExt5With O (ch 1) = some (ch 2,(rd.nextOod[1]!).1) := by
    rw [getElem!_pos _ _ (by omega)]; exact sample 1
  have cm : ChMeta (ch 1) (r+3+1) (keys.yRoot 0) .empty := sampleChallengeExt5With_meta metaRoot first
  have empty : chFlushWith O (ch 1) = ch 1 := by unfold chFlushWith; simp [cm.2.2.2.2]
  refine ⟨len,?_,?_⟩
  · intro n x z scan
    unfold xofScanTwoExt5 at scan
    obtain ⟨⟨i,x'⟩,h1,scan⟩ := Option.bind_eq_some_iff.mp scan
    obtain ⟨⟨j,z'⟩,h2,scan⟩ := Option.bind_eq_some_iff.mp scan
    cases scan
    obtain ⟨eq,aligned⟩ := sampleChallengeExt5With_eq_of_aligned_some alignment h1 first
    exact ⟨eq.symm,(sampleChallengeExt5With_eq_of_aligned_some (by rwa [empty]) h2 second).1.symm⟩
  · have startObs : ChMeta (path 0) (r+3+1) (keys.yRoot 0) .empty := by
      rw [p0]
      exact sampleChallengeExt5With_meta (by rw [empty]; exact cm) second
    have obs0 : path 1 = observeTaggedWith O (path 0) .whirOod
        (GoldilocksExt5.pushBytes .empty (rd.nextOod[0]!).2) := by
      rw [getElem!_pos _ _ (by omega)]; exact (obs 0).2
    have obs1 : path (Fin.last 2) = observeTaggedWith O (path 1) .whirOod
        (GoldilocksExt5.pushBytes .empty (rd.nextOod[1]!).2) := by
      rw [getElem!_pos _ _ (by omega)]; exact (obs 1).2
    have digest0 : O.hashBytes .whirOod
        (GoldilocksExt5.pushBytes .empty (rd.nextOod[0]!).2) = keys.yOod0 0 :=
      whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) keys.hOod0Db
    have digest1 : O.hashBytes .whirOod
        (GoldilocksExt5.pushBytes .empty (rd.nextOod[1]!).2) = keys.yOod1 0 :=
      whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (ext5Bytes_size_le _) keys.hOod1Db
    have middle : ChMeta (path 1) (r+3+1) (keys.yRoot 0) (digest64Bytes (keys.yOod0 0)) := by
      rw [obs0]; unfold observeTaggedWith; rw [digest0]
      exact observeDigest64_meta_empty startObs _
    rw [←p2,obs1]; unfold observeTaggedWith; rw [digest1]
    exact observeDigest64_meta_one middle _

/-- Every work round draws consecutive masked words after its PoW flush. -/
theorem work_stream {D : Table} {leaves count : ℕ} {t tPow t₄ t₅ : V7Challenger} {qs : Array ℕ} {r : UInt64}
    {nonce : Goldilocks} {st digest : Digest64} {y z : WhirQromY}
    (nc : ¬DbHasCollision whirObs D) (pos : 0 < count) (space : count ≤ 192)
    (role : isWhirPowRoundFor 5 (r+1) = true)
    (flushed : ChMeta (chFlushWith (whirOracleOfDbFor 5 D) t) r st .empty)
    (hash : D (powKey nonce.val st) = some y)
    (absorb : D (absorb1Key (r+1) st (y 0)) = some z)
    (check : powDigestWith (whirOracleOfDbFor 5 D) t nonce = (tPow,digest) ∧
      checkPowDigest 28 digest = true ∧ t₄ = tPow.observeDigest64 digest)
    (queries : sampleQueryIndicesWith (whirOracleOfDbFor 5 D) t₄ leaves
      count = some (t₅,qs)) :
    checkPowDigest 28 (y 0) = true ∧ qs.size = count ∧
    (∀ j : Fin count, qs[j.val]! = maskQueryWord leaves (wordsOf y ⟨j.val,by omega⟩)) ∧
    XofStreamAligned (whirOracleOfDbFor 5 D) (wordsOf y)
      (chFlushWith (whirOracleOfDbFor 5 D) t₅) count := by
  let O := whirOracleOfDbFor 5 D
  have hashed : O.hashBytes .whirPow (powMsg nonce.val st) = y 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (powMsg_size_le _ _) hash
  have pow := powDigestWith_unp check.1 flushed.2.2.2.1 hashed
  have pending : ChMeta t₄ r st (digest64Bytes (y 0)) := by
    rw [check.2.2,pow.1,pow.2]
    exact observeDigest64_meta_empty flushed _
  obtain ⟨_,aligned⟩ := chFlushWith_aligned_pow_for nc pending role absorb hash rfl
  obtain ⟨afterQ,len,val⟩ := sampleQueryIndicesWith_eq_of_aligned_flush
    aligned pos space queries
  refine ⟨?_,len,?_,?_⟩
  · rw [←pow.2]
    exact check.2.1
  · intro j
    rw [getElem!_pos qs j.val (j.isLt.trans_eq len.symm)]
    exact val j
  · have empty : chFlushWith O t₅ = t₅ := by unfold chFlushWith; simp [afterQ.1]
    rw [show chFlushWith (whirOracleOfDbFor 5 D) t₅ = t₅ from empty]
    exact afterQ

end Cryptix.CertiAkita.BlindedHop.Weighted.Transition
