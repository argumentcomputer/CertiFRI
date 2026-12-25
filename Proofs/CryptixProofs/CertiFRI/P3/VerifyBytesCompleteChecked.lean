import CryptixProofs.CertiFRI.P3.VerifyBytesComplete
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedCompleteChecked

/-!
# Completeness of the unpinned byte-level verifier for decoded keys

`verifyBytesOf_complete` (`P3/VerifyBytesComplete.lean`) with the quotient-fit hypothesis
discharged by `Key.check`, as for the pinned verifier (`P3/VerifyBytesPinnedCompleteChecked.lean`).
-/

namespace Cryptix.CertiFRI.P3.Complete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle GoldilocksExt3

/-- **The quotient-fit check holds for every active circuit of a witness of a decoded key without
pinning.** -/
theorem quotientFitsOk_of_decodeKey_unpinned {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) (bw : BatchWitness Goldilocks)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true) :
    ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) =
        true := by
  intro h hh p hp
  have hb : key.buildSystem (unpinnedMaxLogLdeHeight - key.params.logBlowup) = some sys := by
    unfold Key.toSystem at hs
    split at hs
    · cases hs
    · exact hs
  have hmax : sys.maxLogDegree = unpinnedMaxLogLdeHeight - key.params.logBlowup := by
    unfold Key.buildSystem at hb
    split_ifs at hb
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨_, -, rfl⟩ := hb
    rfl
  have hwh := hw h hh
  obtain ⟨hk', -⟩ := shardWitnessOk_pos sys (bw.shardAt h) hwh hp
  have hci : p.1 < sys.circuits.size := by
    have hmem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
    have hlt := lt_of_mem_activeIndices hmem
    simp only [shardWitnessOk, Bool.and_eq_true, beq_iff_eq] at hwh
    rw [← hwh.1.1.1]
    exact hlt
  exact Key.quotientFitsOk_of_check (Key.check_of_decodeKey hk) hb hci
    (by rw [hmax] at hk'; unfold unpinnedMaxLogLdeHeight at hk'; have h32 : 31 ≤ twoAdicity := by decide
        omega)

/-- **The height cap of the verifier without pinning, on the witness.** For a key without
pinning, a witness that passes `shardWitnessOk` has, for every active circuit, log trace height
`k` with `k + log₂ q ≤ 31 − logBlowup`, `q` the circuit's quotient degree: the largest log trace
height of the system is `unpinnedMaxLogLdeHeight - logBlowup`. -/
theorem shardWitnessOk_unpinnedCap {key : Key} {sys : System Goldilocks Digest}
    (hs : key.toSystem = some sys) {w : ShardWitness Goldilocks}
    (hw : shardWitnessOk sys w = true) {ci pos : ℕ}
    (hp : (ci, pos) ∈ (activeIndices w.active).zipIdx) :
    w.logDegrees.getD pos 0 + Nat.log2 (sys.circuits.getD ci default).quotientDegree ≤
      unpinnedMaxLogLdeHeight - sys.fri.logBlowup := by
  rw [← Key.toSystem_maxLogDegree hs]
  simp only [shardWitnessOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  exact (hw.2 _ hp).1.2

/-- **Completeness of the byte-level verifier without pinning under an oracle `G`, for a decoded
key**: `verifyBytesOf_complete` with the quotient-fit hypothesis discharged by `Key.check`. -/
theorem verifyBytesOf_complete_checked (P : Profile) (G : DomainSep.KeyedInput → Digest)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (hcommit : sys.preprocessedCommit = if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T)))
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * starkModel.extData.d)
    (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Balanced (honestBatchItems starkModel sys T bw))
    (hpre : P.preambleOk sys (honestBytesBatchU P G key sys T bw grind) = true)
    (hadm : P.statementAdmitted sys (batchClaims (honestBytesBatchU P G key sys T bw grind))
      bw.messages = true)
    (hwire : (honestBytesBatchU P G key sys T bw grind).wireOk = true)
    (hcw : ClaimsWireOk (batchClaims (honestBytesBatchU P G key sys T bw grind)))
    (hmw : MessagesWireOk bw.messages)
    (hden : BatchDenominatorsOk starkModel sys T bw
      (starkModel.ext.toModel (honestLookupU starkModel sys
        (Merkle.root (baseHasherOf .v6Batch G)) (challengerOf .v6Batch G) bw
        (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)).1)
      (starkModel.ext.toModel (honestLookupU starkModel sys
        (Merkle.root (baseHasherOf .v6Batch G)) (challengerOf .v6Batch G) bw
        (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key)).2.1))
    (hgood : ∀ h < bw.shards.size, ShardPointsGoodU starkModel sys (bw.shardAt h)
      (starkModel.ext.toModel (honestZetaU starkModel sys T
        (Merkle.root (baseHasherOf .v6Batch G)) (challengerOf .v6Batch G)
        (tensorPcsProve starkModel P.multiArity (HonestMmcs.pruned (baseHasherOf .v6Batch G))
          (HonestMmcs.pruned (ext3HasherOf .v6Batch G)) (challengerOf .v6Batch G) grind)
        bw (fun h => honestShardPolys starkModel sys T (bw.shardAt h)) (v6BatchInit key) h)))
    (hgrind : ∀ s bits, ((challengerOf .v6Batch G).checkWitness s bits (grind s bits)).1 = true) :
    P.verifyBytesOf G vkBytes
      (encodeClaims (batchClaims (honestBytesBatchU P G key sys T bw grind)))
      (encodeMessages bw.messages) (encodeBatch (honestBytesBatchU P G key sys T bw grind)) =
      true := by
  exact verifyBytesOf_complete P G hk hs hfri hzk T bw grind hfixed hrank hT hcommit htwo hplain
    hwidth hS hw hpcs (quotientFitsOk_of_decodeKey_unpinned hk hs bw hw) hzeros hbal hpre hadm
    hwire hcw hmw hden hgood hgrind

end Cryptix.CertiFRI.P3.Complete
