import CryptixProofs.CertiFRI.P3.HonestRunPowIdeal

/-!
# Completeness of the byte-level verifiers, end to end, with the proof of work

The end-to-end completeness theorems of `P3/CompleteEnd.lean` take the proof of work of the honest
run as a hypothesis (`HonestPowOk`, `HonestPowOkU`). Here the witness search is the concrete
search `grindList` over the candidates `0, 1, …, W - 1` (`candsOf W`), and its failure is an
event of the oracle computation, whose probability is bounded:

* `verifyBytesPinned_complete_end_pow`: for every Merkle oracle `GM` with the commitment of the
  key to the fixed traces, the computation `honestRunPowC` over the transcript oracle makes at
  most `runQueries S + powQueries` queries, returns `false` with probability at most
  `idealPinned + powCost + collisionBound (runQueries S + powQueries)`, and for every `GT` on which
  it returns `true`, the pinned verifier under `mix GM GT` accepts the encoded honest proof made
  with that search, given the runnable checks on that proof.
* `verifyBytes_complete_end_pow`: the same without pinning (`idealUnpinned`, `powCostU`,
  `powQueriesU`).

`powCost` is the sum over the shards of `friCost W` of their opening shape: `3 · rejectProb 256` per
extension sample of the opening prover up to its last search, and `(1 - 2 ^ -b) ^ W` per search at
difficulty `b ≠ 0` (`b ≤ 64`; `1` above), that is per folding round at `commitPowBits` and once at
`queryPowBits`.
-/

namespace Cryptix.CertiFRI.P3.HonestRunPow

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.OracleComp Encoding HonestRunOracle OracleSplit HonestRunC HonestRunBound
  GoldilocksExt3 PowSearch PowProgram

/-- The candidates `0, 1, …, W - 1` of the witness search. -/
def candsOf (W : ℕ) : List Goldilocks := (List.range W).map fun i => (fieldOfNat i : Goldilocks)

theorem length_candsOf (W : ℕ) : (candsOf W).length = W := by
  simp [candsOf]

/-- For `W ≤ p` the candidates are distinct. -/
theorem candsOf_nodup {W : ℕ} (hW : W ≤ Goldilocks.order) : (candsOf W).Nodup := by
  refine List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range
  have ha' := List.mem_range.mp ha
  have hb' := List.mem_range.mp hb
  exact PinnedWalk.fieldOfNat_inj_goldilocks (show W - 1 < Goldilocks.order by omega)
    (by omega) (by omega) e

/-- **Completeness of the pinned byte-level verifier, end to end, with the proof of work.** -/
theorem verifyBytesPinned_complete_end_pow (P : Profile)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toPinnedSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false) (hpin : P.stage1Pinning = true)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks) (W : ℕ)
    (hW : W ≤ Goldilocks.order)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * starkModel.extData.d)
    (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOk sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hfit : ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced (honestBatchItems starkModel sys T bw))
    (hmw : MessagesWireOk bw.messages)
    (hcount : shardCountOk bw = true) (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    (honestRunPowC sys T key bw P (candsOf W) GM).QueryBound
        (runQueries bw.shards.size + powQueries sys bw W P.multiArity) ∧
      prob (fun b _ => b = false) (honestRunPowC sys T key bw P (candsOf W) GM) [] ≤
        idealPinned sys T bw + powCost sys bw W P.multiArity +
          collisionBound (runQueries bw.shards.size + powQueries sys bw W P.multiArity) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowC sys T key bw P (candsOf W) GM).run GT = true →
        P.pinnedPreambleChecks sys (honestBytesBatch P (mix GM GT) key sys T bw
          (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b)).batch =
            true →
        P.statementAdmitted sys
          (batchClaims (honestBytesBatch P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b)).batch)
          bw.messages = true →
        (honestBytesBatch P (mix GM GT) key sys T bw
          (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b)).wireOk =
            true →
        ClaimsWireOk (batchClaims (honestBytesBatch P (mix GM GT) key sys T bw
          (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b)).batch) →
        P.verifyBytesPinnedOf (mix GM GT) vkBytes
          (encodeClaims (batchClaims (honestBytesBatch P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b)).batch))
          (encodeMessages bw.messages)
          (encodeBatchPinned (honestBytesBatch P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  have hnd := candsOf_nodup hW
  have hQ := queryBound_honestRunPowC sys T key bw P (candsOf W) GM hfixed hrank hT hcommit hw
  rw [length_candsOf] at hQ
  have hI := honestRunPowC_ideal sys T key bw P (candsOf W) hnd GM hfixed hrank hT hcommit hw hpcs
    hcount
  rw [length_candsOf] at hI
  refine ⟨hQ, prob_false_le hQ hI, fun GT hrun hpre hadm hwire hcw => ?_⟩
  obtain ⟨hgood, hpow⟩ := run_honestRunPowC sys T key bw P (candsOf W) GM GT hrun
  have hcommit' : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch (mix GM GT))
        (fixedMatsF starkModel sys T))) := by
    rw [baseHasherOf_mix]
    exact hcommit
  exact verifyBytesPinnedOf_complete_pow P (mix GM GT) hk hs hfri hzk hpin T bw _ hfixed hrank hT
    hcommit' htwo hplain hwidth hS hw hpcs hfit hzeros hbal hpre hadm hwire hcw hmw hgood.1
    (fun h hh => hgood.2 ⟨h, hh⟩) hpow

/-- **Completeness of the byte-level verifier without pinning, end to end, with the proof of
work**, the counterpart of `verifyBytesPinned_complete_end_pow`. -/
theorem verifyBytes_complete_end_pow (P : Profile)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks) (W : ℕ)
    (hW : W ≤ Goldilocks.order)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * starkModel.extData.d)
    (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hfit : ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced (honestBatchItems starkModel sys T bw))
    (hmw : MessagesWireOk bw.messages)
    (hcount : shardCountOk bw = true) (GM : DomainSep.KeyedInput → Digest)
    (hcommit : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T)))) :
    (honestRunPowUC sys T key bw P (candsOf W) GM).QueryBound
        (runQueries bw.shards.size + powQueriesU sys bw W P.multiArity) ∧
      prob (fun b _ => b = false) (honestRunPowUC sys T key bw P (candsOf W) GM) [] ≤
        idealUnpinned sys T bw + powCostU sys bw W P.multiArity +
          collisionBound (runQueries bw.shards.size + powQueriesU sys bw W P.multiArity) ∧
      ∀ GT : DomainSep.KeyedInput → Digest,
        (honestRunPowUC sys T key bw P (candsOf W) GM).run GT = true →
        P.preambleOk sys (honestBytesBatchU P (mix GM GT) key sys T bw
          (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b)) = true →
        P.statementAdmitted sys (batchClaims (honestBytesBatchU P (mix GM GT) key sys T bw
          (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b)))
          bw.messages = true →
        (honestBytesBatchU P (mix GM GT) key sys T bw
          (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b)).wireOk =
            true →
        ClaimsWireOk (batchClaims (honestBytesBatchU P (mix GM GT) key sys T bw
          (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) →
        P.verifyBytesOf (mix GM GT) vkBytes
          (encodeClaims (batchClaims (honestBytesBatchU P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))))
          (encodeMessages bw.messages)
          (encodeBatch (honestBytesBatchU P (mix GM GT) key sys T bw
            (fun s b => grindList (challengerOf .v6Batch (mix GM GT)) (candsOf W) 0 s b))) =
            true := by
  have hnd := candsOf_nodup hW
  have hQ := queryBound_honestRunPowUC sys T key bw P (candsOf W) GM hrank hT hcommit hw
  rw [length_candsOf] at hQ
  have hI := honestRunPowUC_ideal sys T key bw P (candsOf W) hnd GM hrank hT hcommit hw hpcs hcount
  rw [length_candsOf] at hI
  refine ⟨hQ, prob_false_le hQ hI, fun GT hrun hpre hadm hwire hcw => ?_⟩
  obtain ⟨hgood, hpow⟩ := run_honestRunPowUC sys T key bw P (candsOf W) GM GT hrun
  have hcommit' : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch (mix GM GT))
        (fixedMatsF starkModel sys T))) := by
    rw [baseHasherOf_mix]
    exact hcommit
  exact verifyBytesOf_complete_pow P (mix GM GT) hk hs hfri hzk T bw _ hfixed hrank hT
    hcommit' htwo hplain hwidth hS hw hpcs hfit hzeros hbal hpre hadm hwire hcw hmw hgood.1
    (fun h hh => hgood.2 ⟨h, hh⟩) hpow

end Cryptix.CertiFRI.P3.HonestRunPow
