import CertiFriProofs.P3.VerifyBytesPinnedTight
import CertiFriProofs.P3.VerifyBytesPinnedKeyedTight
import CertiFriProofs.P3.ByteLinkHybridLogCost
import CertiFriProofs.P3.ByteLinkUnpinnedCost
import CertiFriProofs.P3.ByteLinkPinnedMultiCost
import CertiFriProofs.P3.UnpinnedTightBound
import CertiFriProofs.P3.VerifyBytesUnpinnedTight
import CertiFriProofs.P3.VerifyBytesUnpinnedMultiTight
import CertiFriProofs.P3.VerifyBytesUnpinnedExtractTight
import CertiFriProofs.P3.VerifyBytesUnpinnedExtractPlainTight
import CertiFriProofs.P3.VerifyBytesPinnedMultiTight
import CertiFriProofs.P3.VerifyBytesPinnedExtractMultiTight
import CertiFriProofs.P3.VerifyBytesPinnedExtractTight

/-!
# Axiom pins for the tight bound (`Theory/Oracle/QueryCost.lean`, `P3/TranscriptSimCost.lean`,
`P3/ByteLinkHybridCost.lean`, `P3/ByteLinkPinnedCost.lean`, `P3/TightBoundDefs.lean`,
`P3/VerifyBytesPinnedTight.lean`, `P3/VerifyBytesPinnedKeyedTight.lean`)

* A simulation spends at most the weighted cost of the simulated computation.
* The transcript simulator answers a byte-level query with at most its transcript load plus nine
  coordinate queries.
* The transcript hybrid and the pinned experiment charge the collision terms at the weighted cost.
* The pinned byte-level theorems at `tightBound`, for keys without fixed traces, generated keys
  and imported keys; the comparison with the earlier bound and the bound below `2 ^ 121`.
-/

namespace CertiFri.Audit128.TightBound

/-- info: 'CertiFri.Oracle.OracleComp.queryBound_simulate_of_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Oracle.OracleComp.queryBound_simulate_of_cost

/-- info: 'CertiFri.P3.TranscriptSim.queryBound_simStep_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.TranscriptSim.queryBound_simStep_load

/-- info: 'CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_cost

/-- info: 'CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost

/-- info: 'CertiFri.P3.ByteLinkPinned.prob_byteExperiment_pinned_le_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteLinkPinned.prob_byteExperiment_pinned_le_cost

/-- info: 'CertiFri.P3.VerifyBytesPinnedSound.pinnedTranscriptSimulationCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedSound.pinnedTranscriptSimulationCost

/-- info: 'CertiFri.P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCost

/-- info: 'CertiFri.P3.TightBound.tightBound_le_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.TightBound.tightBound_le_c

/-- info: 'CertiFri.P3.TightBound.tightBound_le_of_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.TightBound.tightBound_le_of_le_pow

/-- info: 'CertiFri.P3.TightBound.tightBound_le_of_le_pow121' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.TightBound.tightBound_le_of_le_pow121

/-- info: 'CertiFri.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_base_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base_tight

end CertiFri.Audit128.TightBound

/-!
## The tight bound for the unpinned, variable-arity and knowledge theorems

Axiom pins for `P3/ByteLinkHybridLogCost.lean`, `P3/ByteLinkUnpinnedCost.lean`,
`P3/ByteLinkPinnedMultiCost.lean`, `P3/UnpinnedTightBound.lean`, `P3/VerifyBytesUnpinnedTight.lean`,
`P3/VerifyBytesUnpinnedMultiTight.lean`, `P3/VerifyBytesUnpinnedExtractTight.lean`,
`P3/VerifyBytesUnpinnedExtractPlainTight.lean`, `P3/VerifyBytesPinnedMultiTight.lean`,
`P3/VerifyBytesPinnedExtractMultiTight.lean` and `P3/VerifyBytesPinnedExtractTight.lean`, and the
full statement of every `_tight` theorem, checked at top level so that names print in full.
-/

/-- info: 'CertiFri.P3.ByteLinkHybrid.TranscriptSimulator.queryBound_adversaryLog_of_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.ByteLinkHybrid.TranscriptSimulator.queryBound_adversaryLog_of_cost

/-- info: 'CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_log_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_log_cost

/-- info: 'CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost_log

/-- info: 'CertiFri.P3.TranscriptSim.unpinnedGrammarWith_parsesBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TranscriptSim.unpinnedGrammarWith_parsesBytes

/-- info: 'CertiFri.P3.TranscriptSim.unpinnedGrammar_parsesBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TranscriptSim.unpinnedGrammar_parsesBytes

/-- info: 'CertiFri.P3.TranscriptSim.unpinnedGrammarM_parsesBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TranscriptSim.unpinnedGrammarM_parsesBytes

/-- info: 'CertiFri.P3.TranscriptSim.unpinnedGrammarFam_parsesBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TranscriptSim.unpinnedGrammarFam_parsesBytes

/-- info: 'CertiFri.P3.TranscriptSim.unpinnedGrammar_maxDigests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TranscriptSim.unpinnedGrammar_maxDigests

/-- info: 'CertiFri.P3.TranscriptSim.unpinnedGrammarM_maxDigests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TranscriptSim.unpinnedGrammarM_maxDigests

/-- info: 'CertiFri.P3.TranscriptSim.queryBound_simulator_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TranscriptSim.queryBound_simulator_load

/-- info: 'CertiFri.P3.UnpinnedWalk.batchTranscriptSimulationCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.UnpinnedWalk.batchTranscriptSimulationCost

/-- info: 'CertiFri.P3.UnpinnedWalk.batchTranscriptSimulationCostM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.UnpinnedWalk.batchTranscriptSimulationCostM

/-- info: 'CertiFri.P3.UnpinnedWalk.BatchTranscriptSimulationCost.toSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.UnpinnedWalk.BatchTranscriptSimulationCost.toSq

/-- info: 'CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationCost

/-- info: 'CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationCostM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationCostM

/-- info: 'CertiFri.P3.TranscriptSim.pinnedGrammarM_parsesBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TranscriptSim.pinnedGrammarM_parsesBytes

/-- info: 'CertiFri.P3.TranscriptSim.pinnedGrammarFamM_parsesBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TranscriptSim.pinnedGrammarFamM_parsesBytes

/-- info: 'CertiFri.P3.PinnedWalkMulti.pinnedTranscriptSimulationCost_ofM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.PinnedWalkMulti.pinnedTranscriptSimulationCost_ofM

/-- info: 'CertiFri.P3.PinnedWalkMulti.pinnedTranscriptSimulationCostM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.PinnedWalkMulti.pinnedTranscriptSimulationCostM

/-- info: 'CertiFri.P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCostM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCostM

/-- info: 'CertiFri.P3.TightBound.tightBound_noFixed_le_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TightBound.tightBound_noFixed_le_c

/-- info: 'CertiFri.P3.TightBound.tightBoundE_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TightBound.tightBoundE_nonneg

/-- info: 'CertiFri.P3.TightBound.tightBoundE_le_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TightBound.tightBoundE_le_c

/-- info: 'CertiFri.P3.TightBound.tightBound_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TightBound.tightBound_one_le

/-- info: 'CertiFri.P3.TightBound.tightBound_noFixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TightBound.tightBound_noFixed_le

/-- info: 'CertiFri.P3.TightBound.tightBoundE_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TightBound.tightBoundE_one_le

/-- info: 'CertiFri.P3.TightBound.tightBoundE_noFixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TightBound.tightBoundE_noFixed_le

/-- info: 'CertiFri.P3.TightBound.le_tightBound_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TightBound.le_tightBound_of_le

/-- info: 'CertiFri.P3.TightBound.le_tightBound_zero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TightBound.le_tightBound_zero_of_le

/-- info: 'CertiFri.P3.TightBound.le_tightBoundE_zero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TightBound.le_tightBoundE_zero_of_le

/-- info: 'CertiFri.P3.TightBound.queryCost_keyedAdversaryU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.TightBound.queryCost_keyedAdversaryU

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                  (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        CertiFri.Oracle.OracleComp.QueryCost
                                          (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        CertiFri.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G
                                                        (CertiFri.P3.Wire.encodeKey
                                                          (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬CertiFri.Exec.Stark.OneShardStatementHoldsField
                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                    (CertiFri.P3.ByteLinkSoundness.batchOf
                                                        (output out.1.2).2.2).preamble)
                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                              (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                            [] ≤
                                          CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_tight : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            CertiFri.Oracle.OracleComp.QueryCost
                                              (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                          (y : CertiFri.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G
                                                            (CertiFri.P3.Wire.encodeKey
                                                              (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬CertiFri.Exec.Stark.OneShardStatementHolds
                                                        CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                        (CertiFri.P3.ByteLinkSoundness.batchOf
                                                            (output out.1.2).2.2).preamble)
                                                (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                [] ≤
                                              CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : CertiFri.P3.Digest),
                              have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                              have SQ :=
                                P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                    (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                    (Q W : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      (∀ (vk : ByteArray),
                                          CertiFri.Oracle.OracleComp.QueryCost
                                            (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                            (adv vk) W) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G
                                                          (CertiFri.P3.Wire.encodeKey
                                                            (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlain
                                                      CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                      (CertiFri.P3.ByteLinkSoundness.batchOf
                                                          (output out.1.2).2.2).preamble)
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                              [] ≤
                                            CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : CertiFri.P3.Digest),
                                  have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT :=
                                    CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards *
                                      CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    CertiFri.P3.ByteLink.ComputesByteVerifier
                                        (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                        verifyM ∧
                                      ∀ (A : Type)
                                        (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          (∀ (vk : ByteArray),
                                              CertiFri.Oracle.OracleComp.QueryCost
                                                (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                                  2)
                                                (adv vk) W) →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              CertiFri.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                            (y : CertiFri.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesOf G
                                                              (CertiFri.P3.Wire.encodeKey
                                                                (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                              (output out.1.2).1 (output out.1.2).2.1
                                                              (output out.1.2).2.2 =
                                                            true) ∧
                                                      ¬CertiFri.Exec.Stark.OneShardStatementHoldsPlain
                                                          CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                          (CertiFri.P3.ByteLinkSoundness.batchOf
                                                              (output out.1.2).2.2).preamble)
                                                  (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv)
                                                    fun p =>
                                                    (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                  [] ≤
                                                CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_tight

/-- info: 'CertiFri.P3.UnpinnedWalk.verifyBytes_oneShard_soundness_v6_569_sq_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.UnpinnedWalk.verifyBytes_oneShard_soundness_v6_569_sq_tight

/-- info: @CertiFri.P3.UnpinnedWalk.verifyBytes_oneShard_soundness_v6_569_sq_tight : ∀ {P : CertiFri.Stark.Profile}
  {vkBytes : ByteArray} {key : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      P.multiArity = false →
        P.fri.logBlowup = 2 →
          128 ≤ P.fri.numQueries →
            P.fri.queryPowBits = 20 →
              P.fri.commitPowBits ≤ 64 →
                sys.admissible = true →
                  CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                    P.bounds.shards = 1 →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have fslots := max 32 (CertiFri.Exec.Stark.fslotsBound sys 3);
                        have slots := max P.fri.numQueries sys.fri.numQueries + 1;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
                            ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              adv.QueryBound Q →
                                CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) adv W →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1
                                                    (output out.1).2.2 =
                                                  true) ∧
                                            ∀
                                              (l' :
                                                CertiFri.Oracle.Log
                                                  (CertiFri.P3.ByteLinkSoundness.IAns fslots slots 64))
                                              (f :
                                                (x :
                                                    CertiFri.Oracle.SpongeQuery
                                                      (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                        CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                      CertiFri.P3.Digest
                                                      (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model
                                                        CertiFri.P3.Digest)) →
                                                  CertiFri.P3.ByteLinkSoundness.IAns fslots slots 64 x),
                                              CertiFri.Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀
                                                CertiFri.P3.GoldilocksExt3.starkModel sys (569 / 1024) l' f
                                                (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                          CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.UnpinnedWalk.verifyBytes_oneShard_soundness_v6_569_sq_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N
                                  verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        CertiFri.Oracle.OracleComp.QueryCost
                                          (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        CertiFri.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬CertiFri.Exec.Stark.OneShardStatementHoldsField
                                                    CertiFri.P3.GoldilocksExt3.starkModel sys
                                                    (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                    (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                              (adv (CertiFri.P3.Wire.encodeKey k)) fun a =>
                                              CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                            [] ≤
                                          CertiFri.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            CertiFri.Oracle.OracleComp.QueryCost
                                              (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                          (y : CertiFri.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k)
                                                            (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                                          true) ∧
                                                    ¬CertiFri.Exec.Stark.OneShardStatementHolds
                                                        CertiFri.P3.GoldilocksExt3.starkModel sys
                                                        (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                        (CertiFri.P3.ByteLinkSoundness.batchOf
                                                            (output out.1).2.2).preamble)
                                                (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                  (adv (CertiFri.P3.Wire.encodeKey k)) fun a =>
                                                  CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                                [] ≤
                                              CertiFri.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : CertiFri.P3.Digest),
                              have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ :=
                                P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N
                                    verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                    (Q W : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      (∀ (vk : ByteArray),
                                          CertiFri.Oracle.OracleComp.QueryCost
                                            (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                            (adv vk) W) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                          (output out.1).2.1 (output out.1).2.2 =
                                                        true) ∧
                                                  ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlain
                                                      CertiFri.P3.GoldilocksExt3.starkModel sys
                                                      (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                      (CertiFri.P3.ByteLinkSoundness.batchOf
                                                          (output out.1).2.2).preamble)
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                (adv (CertiFri.P3.Wire.encodeKey k)) fun a =>
                                                CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                              [] ≤
                                            CertiFri.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : CertiFri.P3.Digest),
                                  have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have SQ :=
                                    P.bounds.shards *
                                      CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N
                                        verifyM ∧
                                      ∀ (A : Type)
                                        (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          (∀ (vk : ByteArray),
                                              CertiFri.Oracle.OracleComp.QueryCost
                                                (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                                  2)
                                                (adv vk) W) →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              CertiFri.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                            (y : CertiFri.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k)
                                                              (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                                            true) ∧
                                                      ¬CertiFri.Exec.Stark.OneShardStatementHoldsPlain
                                                          CertiFri.P3.GoldilocksExt3.starkModel sys
                                                          (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                          (CertiFri.P3.ByteLinkSoundness.batchOf
                                                              (output out.1).2.2).preamble)
                                                  (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                    (adv (CertiFri.P3.Wire.encodeKey k)) fun a =>
                                                    CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                                  [] ≤
                                                CertiFri.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_of_ideal_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_of_ideal_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {L : ℕ},
  k₀.WireOk →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        P.bounds.shards = 1 →
          P.multiArity = true →
            ∀ (hcapP : 0 < P.fri.maxLogArity),
              CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 L P.bounds sys = true →
                P.statementChecks = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    (∀ (hf : sys.fri = P.fri) {A : Type}
                        {adv :
                          CertiFri.Oracle.OracleComp
                            (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                              CertiFri.P3.Digest CertiFri.P3.Fp3Model (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3))
                              (sys.fri.numQueries + 1) 64)
                            A}
                        {Q Qs : ℕ},
                        adv.QueryBound Q →
                          CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                            ∀ (attempt : A → CertiFri.P3.Digest × CertiFri.P3.Wire.Batch),
                              CertiFri.Oracle.OracleComp.prob
                                  (fun out l =>
                                    ∃ f,
                                      (∀
                                          (x :
                                            CertiFri.Oracle.SpongeQuery
                                              (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                              CertiFri.P3.Digest
                                              (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                          (y :
                                            CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                              CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest CertiFri.P3.Fp3Model
                                              (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3)) (sys.fri.numQueries + 1)
                                              64 x),
                                          List.dlookup x l = some y → f x = y) ∧
                                        CertiFri.Exec.Stark.tensorFixedMultiAccepts s₀
                                              CertiFri.P3.GoldilocksExt3.starkModel sys T f (attempt out.1) =
                                            true ∧
                                          CertiFri.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                                            CertiFri.Stark.Model.statementOk sys
                                                  (CertiFri.Stark.Model.preambleClaims (attempt out.1).2.preamble)
                                                  (attempt out.1).2.preamble.messages =
                                                true ∧
                                              ¬CertiFri.Exec.Stark.OneShardStatementHolds
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                  (attempt out.1).2.preamble)
                                  (CertiFri.Exec.Stark.batchExperimentTensorMultiFixed s₀
                                    CertiFri.P3.GoldilocksExt3.starkModel sys T ⋯ P.bounds.toBounds adv attempt)
                                  [] ≤
                                ↑(Qs +
                                        P.bounds.shards *
                                          CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                    (3 / 4 / 2 ^ 128) +
                                  3 *
                                      ↑(Q +
                                              P.bounds.shards *
                                                CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
                                            CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T) ^
                                        2 /
                                    (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.OneShardStatementHolds
                                              CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_of_ideal_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_field_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_field_of_ideal_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_field_of_ideal_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {L : ℕ},
  k₀.WireOk →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        P.bounds.shards = 1 →
          P.multiArity = true →
            ∀ (hcapP : 0 < P.fri.maxLogArity),
              CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 L P.bounds sys = true →
                ∀ (s₀ : CertiFri.P3.Digest),
                  (∀ (hf : sys.fri = P.fri) {A : Type}
                      {adv :
                        CertiFri.Oracle.OracleComp
                          (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                            CertiFri.P3.Digest CertiFri.P3.Fp3Model (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3))
                            (sys.fri.numQueries + 1) 64)
                          A}
                      {Q Qs : ℕ},
                      adv.QueryBound Q →
                        CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                          ∀ (attempt : A → CertiFri.P3.Digest × CertiFri.P3.Wire.Batch),
                            CertiFri.Oracle.OracleComp.prob
                                (fun out l =>
                                  ∃ f,
                                    (∀
                                        (x :
                                          CertiFri.Oracle.SpongeQuery
                                            (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                              CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                            CertiFri.P3.Digest
                                            (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                        (y :
                                          CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                            CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest CertiFri.P3.Fp3Model
                                            (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3)) (sys.fri.numQueries + 1) 64
                                            x),
                                        List.dlookup x l = some y → f x = y) ∧
                                      CertiFri.Exec.Stark.tensorFixedMultiAccepts s₀
                                            CertiFri.P3.GoldilocksExt3.starkModel sys T f (attempt out.1) =
                                          true ∧
                                        CertiFri.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                                          ¬CertiFri.Exec.Stark.OneShardStatementHoldsField
                                              CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (attempt out.1).2.preamble)
                                (CertiFri.Exec.Stark.batchExperimentTensorMultiFixed s₀
                                  CertiFri.P3.GoldilocksExt3.starkModel sys T ⋯ P.bounds.toBounds adv attempt)
                                [] ≤
                              ↑(Qs +
                                      P.bounds.shards *
                                        CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                  (3 / 4 / 2 ^ 128) +
                                3 *
                                    ↑(Q +
                                            P.bounds.shards *
                                              CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
                                          CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys
                                            T) ^
                                      2 /
                                  (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬CertiFri.Exec.Stark.OneShardStatementHoldsField
                                            CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                            (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_field_of_ideal_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_oneShard_sq_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_oneShard_sq_of_ideal_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_oneShard_sq_of_ideal_tight : ∀
  {P : CertiFri.Stark.Profile} {vkBytes : ByteArray} {key : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {θ : ℝ} {L : ℕ},
  CertiFri.P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      P.bounds.shards = 1 →
        P.multiArity = true →
          ∀ (hcapP : 0 < P.fri.maxLogArity),
            CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 L P.bounds sys = true →
              ∀ (s₀ : CertiFri.P3.Digest),
                (∀ (hf : sys.fri = P.fri) {A : Type}
                    {adv :
                      CertiFri.Oracle.OracleComp
                        (CertiFri.P3.ByteLinkSoundness.IAns (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3))
                          (sys.fri.numQueries + 1) 64)
                        A}
                    {Q Qs : ℕ},
                    adv.QueryBound Q →
                      CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                        ∀ (attempt : A → CertiFri.P3.Wire.Batch),
                          CertiFri.Oracle.OracleComp.prob
                              (fun out l =>
                                ∃ f,
                                  (∀
                                      (x :
                                        CertiFri.Oracle.SpongeQuery
                                          (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                            CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                          CertiFri.P3.Digest
                                          (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                      (y :
                                        CertiFri.P3.ByteLinkSoundness.IAns
                                          (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3)) (sys.fri.numQueries + 1) 64
                                          x),
                                      List.dlookup x l = some y → f x = y) ∧
                                    CertiFri.Exec.Stark.batchTensorMultiArityPrunedSpongeAccepts s₀
                                          CertiFri.P3.GoldilocksExt3.starkModel sys f (attempt out.1) =
                                        true ∧
                                      CertiFri.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
                                        CertiFri.Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀
                                          CertiFri.P3.GoldilocksExt3.starkModel sys θ l f (attempt out.1))
                              (CertiFri.Exec.Stark.batchExperimentTensorMultiStarkPrunedSponge s₀
                                CertiFri.P3.GoldilocksExt3.starkModel sys ⋯ P.bounds.toBounds adv attempt)
                              [] ≤
                            ↑(Qs +
                                    P.bounds.shards *
                                      CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                (3 / 4 / 2 ^ 128) +
                              3 *
                                  ↑(Q +
                                        P.bounds.shards *
                                          CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) ^
                                    2 /
                                (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                  have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                  have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                  have fslots := max 32 (CertiFri.Exec.Stark.fslotsBound sys 3);
                  have slots := sys.fri.numQueries + 1;
                  ∃ verifyM,
                    CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
                      ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) (Q W : ℕ),
                        adv.QueryBound Q →
                          CertiFri.Oracle.OracleComp.QueryCost
                              (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) adv W →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              CertiFri.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1
                                              (output out.1).2.2 =
                                            true) ∧
                                      ∀ (l' : CertiFri.Oracle.Log (CertiFri.P3.ByteLinkSoundness.IAns fslots slots 64))
                                        (f :
                                          (x :
                                              CertiFri.Oracle.SpongeQuery
                                                (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                  CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                CertiFri.P3.Digest
                                                (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest)) →
                                            CertiFri.P3.ByteLinkSoundness.IAns fslots slots 64 x),
                                        CertiFri.Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀
                                          CertiFri.P3.GoldilocksExt3.starkModel sys θ l' f
                                          (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                  (CertiFri.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                    CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                  [] ≤
                                CertiFri.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_oneShard_sq_of_ideal_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_noFixed_field_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_noFixed_field_of_ideal_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_noFixed_field_of_ideal_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {θ : ℝ} {L : ℕ},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = true →
              ∀ (hcapP : 0 < P.fri.maxLogArity),
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 L P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    (∀ (hf : sys.fri = P.fri) {A : Type}
                        {adv :
                          CertiFri.Oracle.OracleComp
                            (CertiFri.P3.ByteLinkSoundness.IAns (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3))
                              (sys.fri.numQueries + 1) 64)
                            A}
                        {Q Qs : ℕ},
                        adv.QueryBound Q →
                          CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                            ∀ (attempt : A → CertiFri.P3.Wire.Batch),
                              CertiFri.Oracle.OracleComp.prob
                                  (fun out l =>
                                    ∃ f,
                                      (∀
                                          (x :
                                            CertiFri.Oracle.SpongeQuery
                                              (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                              CertiFri.P3.Digest
                                              (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                          (y :
                                            CertiFri.P3.ByteLinkSoundness.IAns
                                              (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3)) (sys.fri.numQueries + 1)
                                              64 x),
                                          List.dlookup x l = some y → f x = y) ∧
                                        CertiFri.Exec.Stark.batchTensorMultiArityPrunedSpongeAccepts s₀
                                              CertiFri.P3.GoldilocksExt3.starkModel sys f (attempt out.1) =
                                            true ∧
                                          CertiFri.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
                                            CertiFri.Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀
                                              CertiFri.P3.GoldilocksExt3.starkModel sys θ l f (attempt out.1))
                                  (CertiFri.Exec.Stark.batchExperimentTensorMultiStarkPrunedSponge s₀
                                    CertiFri.P3.GoldilocksExt3.starkModel sys ⋯ P.bounds.toBounds adv attempt)
                                  [] ≤
                                ↑(Qs +
                                        P.bounds.shards *
                                          CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                    (3 / 4 / 2 ^ 128) +
                                  3 *
                                      ↑(Q +
                                            P.bounds.shards *
                                              CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) ^
                                        2 /
                                    (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.OneShardStatementHoldsField
                                              CertiFri.P3.GoldilocksExt3.starkModel sys
                                              (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                        fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_noFixed_field_of_ideal_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBBalanced →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.Exec.Stark.OneShardStatementHolds
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBBalanced →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬CertiFri.Exec.Stark.OneShardStatementHoldsField
                                            CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                            (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBBalanced →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : CertiFri.P3.Digest),
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlain
                                              CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBBalanced →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬CertiFri.Exec.Stark.OneShardStatementHoldsField
                                            CertiFri.P3.GoldilocksExt3.starkModel sys
                                            (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                      fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBBalanced →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : CertiFri.P3.Digest),
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlain
                                              CertiFri.P3.GoldilocksExt3.starkModel sys
                                              (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                        fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.Exec.Stark.OneShardStatementHolds
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬CertiFri.Exec.Stark.OneShardStatementHoldsField
                                            CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                            (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : CertiFri.P3.Digest),
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlain
                                              CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬CertiFri.Exec.Stark.OneShardStatementHoldsField
                                            CertiFri.P3.GoldilocksExt3.starkModel sys
                                            (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                      fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : CertiFri.P3.Digest),
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlain
                                              CertiFri.P3.GoldilocksExt3.starkModel sys
                                              (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                        fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBFast →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.Exec.Stark.OneShardStatementHolds
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBFast →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬CertiFri.Exec.Stark.OneShardStatementHoldsField
                                            CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                            (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBFast →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : CertiFri.P3.Digest),
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlain
                                              CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBFast →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬CertiFri.Exec.Stark.OneShardStatementHoldsField
                                            CertiFri.P3.GoldilocksExt3.starkModel sys
                                            (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                      fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBFast →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : CertiFri.P3.Digest),
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.OneShardStatementHoldsFieldPlain
                                              CertiFri.P3.GoldilocksExt3.starkModel sys
                                              (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                        fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                  (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        CertiFri.Oracle.OracleComp.QueryCost
                                          (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        CertiFri.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G
                                                        (CertiFri.P3.Wire.encodeKey
                                                          (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys
                                                    T P.bounds (569 / 1024) l out.1.1
                                                    (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                              (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                            [] ≤
                                          CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q
                                            W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            CertiFri.Oracle.OracleComp.QueryCost
                                              (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                          (y : CertiFri.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G
                                                            (CertiFri.P3.Wire.encodeKey
                                                              (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys
                                                        T P.bounds (569 / 1024) l out.1.1
                                                        (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                                (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                [] ≤
                                              CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N
                                                SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            CertiFri.Oracle.OracleComp.QueryCost
                                              (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                          (y : CertiFri.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G
                                                            (CertiFri.P3.Wire.encodeKey
                                                              (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬CertiFri.Exec.Stark.StatementWitness
                                                        CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                        (CertiFri.Exec.Stark.oneShardBounds sys P.bounds)
                                                        (CertiFri.P3.ByteLinkSoundness.batchOf
                                                            (output out.1.2).2.2).preamble
                                                        (CertiFri.P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys
                                                          (569 / 1024) l out.1.1 (output out.1.2).2.2))
                                                (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                [] ≤
                                              CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N
                                                SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {L : ℕ} {θ : ℝ},
  k₀.WireOk →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        P.bounds.shards = 1 →
          P.multiArity = true →
            ∀ (hcapP : 0 < P.fri.maxLogArity),
              0 < P.fri.numQueries →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 L P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    (∀ (hf : sys.fri = P.fri) {A : Type}
                        {adv :
                          CertiFri.Oracle.OracleComp
                            (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                              CertiFri.P3.Digest CertiFri.P3.Fp3Model (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3))
                              (sys.fri.numQueries + 1) 64)
                            A}
                        {Q Qs : ℕ},
                        adv.QueryBound Q →
                          CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                            ∀ (attempt : A → CertiFri.P3.Digest × CertiFri.P3.Wire.Batch),
                              CertiFri.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ f,
                                        (∀
                                            (x :
                                              CertiFri.Oracle.SpongeQuery
                                                (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                  CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                CertiFri.P3.Digest
                                                (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                            (y :
                                              CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest CertiFri.P3.Fp3Model
                                                (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3))
                                                (sys.fri.numQueries + 1) 64 x),
                                            List.dlookup x l = some y → f x = y) ∧
                                          CertiFri.Exec.Stark.tensorFixedMultiAccepts s₀
                                              CertiFri.P3.GoldilocksExt3.starkModel sys T f (attempt out.1) =
                                            true) ∧
                                      CertiFri.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                                        ¬CertiFri.Exec.Stark.GoodValidUMulti s₀ CertiFri.P3.GoldilocksExt3.starkModel
                                            sys T θ P.bounds.toBounds l (attempt out.1))
                                  (CertiFri.Exec.Stark.batchExperimentTensorMultiFixed s₀
                                    CertiFri.P3.GoldilocksExt3.starkModel sys T ⋯ P.bounds.toBounds adv attempt)
                                  [] ≤
                                ↑(Qs +
                                        P.bounds.shards *
                                          CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                    (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                  3 *
                                      ↑(Q +
                                              P.bounds.shards *
                                                CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
                                            CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T) ^
                                        2 /
                                    (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T
                                              P.bounds θ l out.1.1
                                              (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {L : ℕ} {θ : ℝ},
  k₀.WireOk →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        P.bounds.shards = 1 →
          P.multiArity = true →
            ∀ (hcapP : 0 < P.fri.maxLogArity),
              0 < P.fri.numQueries →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 L P.bounds sys = true →
                  CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        (∀ (hf : sys.fri = P.fri) {A : Type}
                            {adv :
                              CertiFri.Oracle.OracleComp
                                (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                                  CertiFri.P3.Digest CertiFri.P3.Fp3Model
                                  (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)
                                A}
                            {Q Qs : ℕ},
                            adv.QueryBound Q →
                              CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                                ∀ (attempt : A → CertiFri.P3.Digest × CertiFri.P3.Wire.Batch),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ f,
                                            (∀
                                                (x :
                                                  CertiFri.Oracle.SpongeQuery
                                                    (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                      CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                    CertiFri.P3.Digest
                                                    (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                                (y :
                                                  CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                    CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest CertiFri.P3.Fp3Model
                                                    (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3))
                                                    (sys.fri.numQueries + 1) 64 x),
                                                List.dlookup x l = some y → f x = y) ∧
                                              CertiFri.Exec.Stark.tensorFixedMultiAccepts s₀
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T f (attempt out.1) =
                                                true) ∧
                                          CertiFri.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                                            ¬CertiFri.Exec.Stark.GoodValidUMulti s₀
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T θ P.bounds.toBounds l
                                                (attempt out.1))
                                      (CertiFri.Exec.Stark.batchExperimentTensorMultiFixed s₀
                                        CertiFri.P3.GoldilocksExt3.starkModel sys T ⋯ P.bounds.toBounds adv attempt)
                                      [] ≤
                                    ↑(Qs +
                                            P.bounds.shards *
                                              CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                        (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                      3 *
                                          ↑(Q +
                                                  P.bounds.shards *
                                                    CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                                      32 +
                                                CertiFri.Exec.Stark.fixedRootQueries
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T) ^
                                            2 /
                                        (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                          have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                          have SQ :=
                            P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          ∃ verifyM,
                            CertiFri.P3.ByteLink.ComputesByteVerifier
                                (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                              ∀ (A : Type)
                                (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                (Q W : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  (∀ (vk : ByteArray),
                                      CertiFri.Oracle.OracleComp.QueryCost
                                        (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                        (adv vk) W) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      CertiFri.Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesOf G
                                                      (CertiFri.P3.Wire.encodeKey
                                                        (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T
                                                  P.bounds θ l out.1.1
                                                  (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                          (CertiFri.P3.ByteLink.byteExperiment verifyM
                                            (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                          [] ≤
                                        CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinned_knowledge_noFixed_field_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinned_knowledge_noFixed_field_of_ideal_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinned_knowledge_noFixed_field_of_ideal_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {θ : ℝ} {L : ℕ},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        P.bounds.shards = 1 →
          P.multiArity = false →
            0 < P.fri.numQueries →
              CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 L P.bounds sys = true →
                ∀ (s₀ : CertiFri.P3.Digest),
                  (sys.fri = P.fri →
                      ∀ {A : Type}
                        {adv :
                          CertiFri.Oracle.OracleComp
                            (CertiFri.P3.ByteLinkSoundness.IAns (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3))
                              (sys.fri.numQueries + 1) 64)
                            A}
                        {Q Qs : ℕ},
                        adv.QueryBound Q →
                          CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                            ∀ (attempt : A → CertiFri.P3.Wire.Batch),
                              CertiFri.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ f,
                                        (∀
                                            (x :
                                              CertiFri.Oracle.SpongeQuery
                                                (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                  CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                CertiFri.P3.Digest
                                                (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                            (y :
                                              CertiFri.P3.ByteLinkSoundness.IAns
                                                (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3))
                                                (sys.fri.numQueries + 1) 64 x),
                                            List.dlookup x l = some y → f x = y) ∧
                                          CertiFri.Exec.Stark.batchTensorPrunedSpongeAccepts s₀
                                              CertiFri.P3.GoldilocksExt3.starkModel sys f (attempt out.1) =
                                            true) ∧
                                      CertiFri.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
                                        ¬CertiFri.Exec.Stark.GoodValidUSys s₀ CertiFri.P3.GoldilocksExt3.starkModel sys
                                            (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) θ P.bounds.toBounds l
                                            (attempt out.1))
                                  (CertiFri.Exec.Stark.batchExperimentTensorStarkPrunedSponge s₀
                                    CertiFri.P3.GoldilocksExt3.starkModel sys P.bounds.toBounds adv attempt)
                                  [] ≤
                                ↑(Qs +
                                        P.bounds.shards *
                                          CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                    (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                  3 *
                                      ↑(Q +
                                            P.bounds.shards *
                                              CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) ^
                                        2 /
                                    (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                            (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds θ l
                                            (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                      fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinned_knowledge_noFixed_field_of_ideal_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {θ : ℝ} {L : ℕ},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        P.bounds.shards = 1 →
          P.multiArity = true →
            ∀ (hcapP : 0 < P.fri.maxLogArity),
              0 < P.fri.numQueries →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 L P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    (∀ (hf : sys.fri = P.fri) {A : Type}
                        {adv :
                          CertiFri.Oracle.OracleComp
                            (CertiFri.P3.ByteLinkSoundness.IAns (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3))
                              (sys.fri.numQueries + 1) 64)
                            A}
                        {Q Qs : ℕ},
                        adv.QueryBound Q →
                          CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                            ∀ (attempt : A → CertiFri.P3.Wire.Batch),
                              CertiFri.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ f,
                                        (∀
                                            (x :
                                              CertiFri.Oracle.SpongeQuery
                                                (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                  CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                CertiFri.P3.Digest
                                                (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                            (y :
                                              CertiFri.P3.ByteLinkSoundness.IAns
                                                (max 32 (CertiFri.Exec.Stark.fslotsBound sys 3))
                                                (sys.fri.numQueries + 1) 64 x),
                                            List.dlookup x l = some y → f x = y) ∧
                                          CertiFri.Exec.Stark.batchTensorMultiArityPrunedSpongeAccepts s₀
                                              CertiFri.P3.GoldilocksExt3.starkModel sys f (attempt out.1) =
                                            true) ∧
                                      CertiFri.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
                                        ¬CertiFri.Exec.Stark.GoodValidUSysMulti s₀ CertiFri.P3.GoldilocksExt3.starkModel
                                            sys (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) θ
                                            P.bounds.toBounds l (attempt out.1))
                                  (CertiFri.Exec.Stark.batchExperimentTensorMultiStarkPrunedSponge s₀
                                    CertiFri.P3.GoldilocksExt3.starkModel sys ⋯ P.bounds.toBounds adv attempt)
                                  [] ≤
                                ↑(Qs +
                                        P.bounds.shards *
                                          CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                    (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                  3 *
                                      ↑(Q +
                                            P.bounds.shards *
                                              CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) ^
                                        2 /
                                    (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                              (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds θ l
                                              (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                        fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBBalanced →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T
                                            P.bounds (77 / 256) l out.1.1
                                            (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBBalanced →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T
                                                P.bounds (77 / 256) l out.1.1
                                                (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBBalanced →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.Exec.Stark.StatementWitness CertiFri.P3.GoldilocksExt3.starkModel
                                                sys T (CertiFri.Exec.Stark.oneShardBounds sys P.bounds)
                                                (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                (CertiFri.P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (77 / 256)
                                                  l out.1.1 (output out.1.2).2.2))
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T
                                            P.bounds (37 / 128) l out.1.1
                                            (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T
                                                P.bounds (37 / 128) l out.1.1
                                                (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.Exec.Stark.StatementWitness CertiFri.P3.GoldilocksExt3.starkModel
                                                sys T (CertiFri.Exec.Stark.oneShardBounds sys P.bounds)
                                                (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                (CertiFri.P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (37 / 128)
                                                  l out.1.1 (output out.1.2).2.2))
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBFast →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T
                                            P.bounds (79 / 256) l out.1.1
                                            (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBFast →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T
                                                P.bounds (79 / 256) l out.1.1
                                                (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBFast →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  CertiFri.Exec.Stark.oneShardBalanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.Exec.Stark.StatementWitness CertiFri.P3.GoldilocksExt3.starkModel
                                                sys T (CertiFri.Exec.Stark.oneShardBounds sys P.bounds)
                                                (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                (CertiFri.P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (79 / 256)
                                                  l out.1.1 (output out.1.2).2.2))
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N
                                  verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        CertiFri.Oracle.OracleComp.QueryCost
                                          (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        CertiFri.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                                    (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                    (569 / 1024) l
                                                    (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                              (adv (CertiFri.P3.Wire.encodeKey k)) fun a =>
                                              CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                            [] ≤
                                          CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q
                                            W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBBalanced →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                            (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (77 / 256) l
                                            (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                      fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                            (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (37 / 128) l
                                            (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                      fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBFast →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                            (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (79 / 256) l
                                            (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                      fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : CertiFri.P3.Digest),
                              have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                              have SQ :=
                                P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                    (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                    (Q W : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      (∀ (vk : ByteArray),
                                          CertiFri.Oracle.OracleComp.QueryCost
                                            (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                            (adv vk) W) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G
                                                          (CertiFri.P3.Wire.encodeKey
                                                            (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesU
                                                      k₀ sys T P.bounds (569 / 1024) l out.1.1
                                                      (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                              [] ≤
                                            CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ
                                              Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : CertiFri.P3.Digest),
                              have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ :=
                                P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N
                                    verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                    (Q W : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      (∀ (vk : ByteArray),
                                          CertiFri.Oracle.OracleComp.QueryCost
                                            (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2)
                                            (adv vk) W) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                          (output out.1).2.1 (output out.1).2.2 =
                                                        true) ∧
                                                  ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesK
                                                      k sys (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys)
                                                      P.bounds (569 / 1024) l
                                                      (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                (adv (CertiFri.P3.Wire.encodeKey k)) fun a =>
                                                CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                              [] ≤
                                            CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ
                                              Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBBalanced →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : CertiFri.P3.Digest),
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesU k₀ sys
                                              T P.bounds (77 / 256) l out.1.1
                                              (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : CertiFri.P3.Digest),
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesU k₀ sys
                                              T P.bounds (37 / 128) l out.1.1
                                              (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBFast →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : CertiFri.P3.Digest),
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesU k₀ sys
                                              T P.bounds (79 / 256) l out.1.1
                                              (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBBalanced →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : CertiFri.P3.Digest),
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesK k sys
                                              (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (77 / 256)
                                              l (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                        fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : CertiFri.P3.Digest),
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesK k sys
                                              (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (37 / 128)
                                              l (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                        fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_tight

/-- info: @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = CertiFri.FriParams.compact400KBFast →
              sys.admissible = true →
                CertiFri.Stark.Admissible.numericOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : CertiFri.P3.Digest),
                      have N := CertiFri.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬CertiFri.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesK k sys
                                              (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (79 / 256)
                                              l (CertiFri.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                        fun a => CertiFri.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinnedMulti_keyed_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinnedMulti_keyed_of_ideal_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinnedMulti_keyed_of_ideal_tight : ∀ {P : CertiFri.Stark.Profile}
  {k₀ : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {L : ℕ},
  k₀.WireOk →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 L P.bounds sys = true →
              CertiFri.Stark.Admissible.mainWidthOk sys = true →
                P.statementChecks = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    (sys.fri = P.fri →
                        ∀ {A : Type}
                          {adv :
                            CertiFri.Oracle.OracleComp
                              (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                                CertiFri.P3.Digest CertiFri.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                              A}
                          {Q Qs : ℕ},
                          adv.QueryBound Q →
                            CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                              ∀
                                (attempt :
                                  A →
                                    CertiFri.P3.Digest ×
                                      CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks
                                        CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      ∃ f,
                                        (∀
                                            (x :
                                              CertiFri.Oracle.SpongeQuery
                                                (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                  CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                CertiFri.P3.Digest
                                                (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                            (y :
                                              CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest CertiFri.P3.Fp3Model 32
                                                (sys.fri.numQueries + 1) 64 x),
                                            List.dlookup x l = some y → f x = y) ∧
                                          CertiFri.Exec.Stark.pinnedFixedAccepts s₀
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                              true ∧
                                            CertiFri.Exec.Stark.BatchCoveredPinned
                                                (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                                                (attempt out.1).2 ∧
                                              CertiFri.Stark.Model.statementOk sys
                                                    (CertiFri.Stark.Model.preambleClaims
                                                      (attempt out.1).2.batch.preamble)
                                                    (attempt out.1).2.batch.preamble.messages =
                                                  true ∧
                                                ¬CertiFri.Exec.Stark.BatchStatementHolds
                                                    CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                    (attempt out.1).2.batch.preamble)
                                    (CertiFri.Exec.Stark.batchExperimentPinnedFixed s₀
                                      CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                    [] ≤
                                  ↑(Qs +
                                          P.bounds.shards *
                                            CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                      (3 / 4 / 2 ^ 128) +
                                    3 *
                                        ↑(Q +
                                                P.bounds.shards *
                                                  CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                    32 +
                                              CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel
                                                sys T) ^
                                          2 /
                                      (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                      have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                      (P.bounds.shards + 1))
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.BatchStatementHolds CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T P.bounds
                                              (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1.2).2.2).batch.preamble)
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinnedMulti_keyed_of_ideal_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                        (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.Exec.Stark.BatchStatementHolds
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                      (output out.1.2).2.2).batch.preamble)
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                        (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.Exec.Stark.BatchStatementHolds
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                      (output out.1.2).2.2).batch.preamble)
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {L₀ : ℕ} {θ : ℝ},
  k₀.WireOk →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 L₀ P.bounds sys = true →
              CertiFri.Stark.Admissible.mainWidthOk sys = true →
                P.statementChecks = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    (sys.fri = P.fri →
                        0 < sys.fri.numQueries ∧
                          ∀ {A : Type}
                            {adv :
                              CertiFri.Oracle.OracleComp
                                (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                                  CertiFri.P3.Digest CertiFri.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                                A}
                            {Q Qs : ℕ},
                            adv.QueryBound Q →
                              CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                                ∀
                                  (attempt :
                                    A →
                                      CertiFri.P3.Digest ×
                                        CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks
                                          CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ f,
                                            (∀
                                                (x :
                                                  CertiFri.Oracle.SpongeQuery
                                                    (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                      CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                    CertiFri.P3.Digest
                                                    (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                                (y :
                                                  CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                    CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest CertiFri.P3.Fp3Model
                                                    32 (sys.fri.numQueries + 1) 64 x),
                                                List.dlookup x l = some y → f x = y) ∧
                                              CertiFri.Exec.Stark.pinnedFixedAccepts s₀
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                                true) ∧
                                          CertiFri.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1)
                                              P.bounds.toBounds (attempt out.1).2 ∧
                                            CertiFri.Stark.Model.statementOk sys
                                                  (CertiFri.Stark.Model.preambleClaims (attempt out.1).2.batch.preamble)
                                                  (attempt out.1).2.batch.preamble.messages =
                                                true ∧
                                              ¬CertiFri.Exec.Stark.GoodValid s₀ CertiFri.P3.GoldilocksExt3.starkModel
                                                  sys T θ P.bounds true l (attempt out.1))
                                      (CertiFri.Exec.Stark.batchExperimentPinnedFixed s₀
                                        CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                      [] ≤
                                    ↑(Qs +
                                            P.bounds.shards *
                                              CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                        (3 / 4 / 2 ^ 128) +
                                      3 *
                                          ↑(Q +
                                                  P.bounds.shards *
                                                    CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                      32 +
                                                CertiFri.Exec.Stark.fixedRootQueries
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T) ^
                                            2 /
                                        (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                      have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                      (P.bounds.shards + 1))
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (CertiFri.P3.Wire.encodeKey
                                                    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬CertiFri.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds θ
                                              l out.1.1 (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM
                                        (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {L₀ : ℕ} {θ : ℝ},
  k₀.WireOk →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 L₀ P.bounds sys = true →
              CertiFri.Stark.Admissible.mainWidthOk sys = true →
                ∀ (s₀ : CertiFri.P3.Digest),
                  (sys.fri = P.fri →
                      0 < sys.fri.numQueries ∧
                        ∀ {A : Type}
                          {adv :
                            CertiFri.Oracle.OracleComp
                              (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                                CertiFri.P3.Digest CertiFri.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                              A}
                          {Q Qs : ℕ},
                          adv.QueryBound Q →
                            CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                              ∀
                                (attempt :
                                  A →
                                    CertiFri.P3.Digest ×
                                      CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks
                                        CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ f,
                                          (∀
                                              (x :
                                                CertiFri.Oracle.SpongeQuery
                                                  (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                    CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                  CertiFri.P3.Digest
                                                  (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                              (y :
                                                CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                  CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest CertiFri.P3.Fp3Model 32
                                                  (sys.fri.numQueries + 1) 64 x),
                                              List.dlookup x l = some y → f x = y) ∧
                                            CertiFri.Exec.Stark.pinnedFixedAccepts s₀
                                                CertiFri.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                              true) ∧
                                        CertiFri.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1)
                                            P.bounds.toBounds (attempt out.1).2 ∧
                                          ¬CertiFri.Exec.Stark.GoodValidField s₀ CertiFri.P3.GoldilocksExt3.starkModel
                                              sys T θ P.bounds true l (attempt out.1))
                                    (CertiFri.Exec.Stark.batchExperimentPinnedFixed s₀
                                      CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                    [] ≤
                                  ↑(Qs +
                                          P.bounds.shards *
                                            CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                      (3 / 4 / 2 ^ 128) +
                                    3 *
                                        ↑(Q +
                                                P.bounds.shards *
                                                  CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                    32 +
                                              CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel
                                                sys T) ^
                                          2 /
                                      (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬CertiFri.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                            P.bounds θ l out.1.1
                                            (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                        (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds
                                                (77 / 256) l out.1.1
                                                (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                        (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.Exec.Stark.StatementWitness CertiFri.P3.GoldilocksExt3.starkModel
                                                sys T P.bounds
                                                (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                      (output out.1.2).2.2).batch.preamble
                                                (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l
                                                  out.1.1 (output out.1.2).2.2))
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                        (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds
                                                (37 / 128) l out.1.1
                                                (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : CertiFri.P3.Digest),
                        have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    CertiFri.Oracle.OracleComp.QueryCost
                                      (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                        (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (CertiFri.P3.Wire.encodeKey
                                                      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬CertiFri.Exec.Stark.StatementWitness CertiFri.P3.GoldilocksExt3.starkModel
                                                sys T P.bounds
                                                (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                      (output out.1.2).2.2).batch.preamble
                                                (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l
                                                  out.1.1 (output out.1.2).2.2))
                                        (CertiFri.P3.ByteLink.byteExperiment verifyM
                                          (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬CertiFri.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                            P.bounds (77 / 256) l out.1.1
                                            (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬CertiFri.Exec.Stark.FieldWitness CertiFri.P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                  (output out.1.2).2.2).batch.preamble
                                            (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l
                                              out.1.1 (output out.1.2).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬CertiFri.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                            P.bounds (37 / 128) l out.1.1
                                            (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                          (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (CertiFri.P3.Wire.encodeKey
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬CertiFri.Exec.Stark.FieldWitness CertiFri.P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                  (output out.1.2).2.2).batch.preamble
                                            (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l
                                              out.1.1 (output out.1.2).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM
                                      (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinnedKey_knowledgeField_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinnedKey_knowledgeField_of_ideal_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinnedKey_knowledgeField_of_ideal_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {θ : ℝ}
  {Gr : CertiFri.P3.TranscriptSim.Grammar},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        CertiFri.P3.TranscriptSim.ParsesBytes Gr →
          Gr.maxDigests = P.bounds.shards + 1 →
            ∀ (s₀ : CertiFri.P3.Digest),
              (∀ (l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                  (st : CertiFri.P3.TranscriptSim.St 32 (sys.fri.numQueries + 1))
                  (l' : CertiFri.P3.TranscriptSim.CLog 32 (sys.fri.numQueries + 1))
                  (L : CertiFri.Oracle.Log (CertiFri.P3.IdealCoords.IdealAns 32 (sys.fri.numQueries + 1) 64))
                  (pb : CertiFri.P3.Wire.PinnedBatch),
                  CertiFri.P3.TranscriptSim.Reach CertiFri.P3.DigestWords.digestWords CertiFri.P3.DomainSep.v6Batch Gr
                      s₀ l st l' →
                    CertiFri.Oracle.OracleComp.CoordsOf
                        (CertiFri.P3.IdealCoords.idealCoords 32 (sys.fri.numQueries + 1) 64) L l' →
                      ¬CertiFri.P3.ByteLinkHybrid.HybridBad (CertiFri.P3.ChainCoupling.prefixDigest Gr.initBytes) l →
                        ¬CertiFri.P3.ByteLinkHybrid.SpongeBad s₀ L →
                          CertiFri.P3.ByteFaithful.StrictAccepts P k sys l pb →
                            ∀
                              (f :
                                (x :
                                    CertiFri.Oracle.SpongeQuery
                                      (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                        CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                      CertiFri.P3.Digest
                                      (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest)) →
                                  CertiFri.P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                              (∀ (x : CertiFri.P3.IdealCoords.IdealQ)
                                  (y : CertiFri.P3.IdealCoords.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                  List.dlookup x L = some y → f x = y) →
                                CertiFri.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀
                                      CertiFri.P3.GoldilocksExt3.starkModel sys P.multiArity f pb =
                                    true ∧
                                  CertiFri.P3.VerifyBytesPinnedExtractNoFixed.byteChalsKey k sys l pb =
                                    CertiFri.Exec.Stark.pinnedChalsOf s₀ CertiFri.P3.GoldilocksExt3.starkModel sys f
                                      pb) →
                (sys.fri = P.fri →
                    0 < sys.fri.numQueries ∧
                      ∀ {A : Type}
                        {adv :
                          CertiFri.Oracle.OracleComp
                            (CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                              CertiFri.P3.Digest CertiFri.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                            A}
                        {Q Qs : ℕ},
                        adv.QueryBound Q →
                          CertiFri.Oracle.OracleComp.QueryBoundOn CertiFri.Exec.Stark.IsSqueezeQ adv Qs →
                            ∀
                              (attempt :
                                A →
                                  CertiFri.Exec.Stark.PAttemptPruned CertiFri.P3.Goldilocks CertiFri.P3.GoldilocksExt3
                                    CertiFri.P3.Digest),
                              CertiFri.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ f,
                                        (∀
                                            (x :
                                              CertiFri.Oracle.SpongeQuery
                                                (CertiFri.Exec.Stark.SpongeStarkMsg CertiFri.P3.Goldilocks
                                                  CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest)
                                                CertiFri.P3.Digest
                                                (CertiFri.Oracle.HashQuery CertiFri.P3.Fp3Model CertiFri.P3.Digest))
                                            (y :
                                              CertiFri.Exec.Stark.STAnsSponge CertiFri.P3.Goldilocks
                                                CertiFri.P3.GoldilocksExt3 CertiFri.P3.Digest CertiFri.P3.Fp3Model 32
                                                (sys.fri.numQueries + 1) 64 x),
                                            List.dlookup x l = some y → f x = y) ∧
                                          CertiFri.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀
                                              CertiFri.P3.GoldilocksExt3.starkModel sys P.multiArity f (attempt out.1) =
                                            true) ∧
                                      CertiFri.Exec.Stark.BatchCoveredPinned sys P.bounds.toBounds (attempt out.1) ∧
                                        ¬CertiFri.Exec.Stark.GoodValidFieldNF s₀ CertiFri.P3.GoldilocksExt3.starkModel
                                            sys (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) θ P.bounds
                                            P.multiArity l (attempt out.1))
                                  (CertiFri.Exec.Stark.batchExperimentPinnedSponge s₀
                                    CertiFri.P3.GoldilocksExt3.starkModel sys P.bounds.toBounds P.multiArity adv
                                    attempt)
                                  [] ≤
                                ↑(Qs +
                                        P.bounds.shards *
                                          CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                    (3 / 4 / 2 ^ 128) +
                                  3 *
                                      ↑(Q +
                                            P.bounds.shards *
                                              CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) ^
                                        2 /
                                    (2 * ↑(Fintype.card CertiFri.P3.Digest))) →
                  have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                  have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                  ∃ verifyM,
                    CertiFri.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                      ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                        (Q W : ℕ),
                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                          (∀ (vk : ByteArray),
                              CertiFri.Oracle.OracleComp.QueryCost
                                (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                  (P.bounds.shards + 1))
                                (adv vk) W) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              CertiFri.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2.1 (output out.1).2.2 =
                                            true) ∧
                                      ¬CertiFri.P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField k sys
                                          P.bounds θ l (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                  (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                    fun a => CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                  [] ≤
                                CertiFri.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinnedKey_knowledgeField_of_ideal_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                  verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        CertiFri.Oracle.OracleComp.QueryCost
                                          (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                            (P.bounds.shards + 1))
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        CertiFri.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G (CertiFri.P3.Wire.encodeKey k)
                                                        (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬CertiFri.P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField
                                                    k sys P.bounds (569 / 1024) l
                                                    (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                              (adv (CertiFri.P3.Wire.encodeKey k)) fun a =>
                                              CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                            [] ≤
                                          CertiFri.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                  verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        CertiFri.Oracle.OracleComp.QueryCost
                                          (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                            (P.bounds.shards + 1))
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        CertiFri.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G (CertiFri.P3.Wire.encodeKey k)
                                                        (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬CertiFri.Exec.Stark.FieldWitness CertiFri.P3.GoldilocksExt3.starkModel
                                                    sys (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                    (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                          (output out.1).2.2).batch.preamble
                                                    (CertiFri.P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys
                                                      (569 / 1024) l (output out.1).2.2))
                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                              (adv (CertiFri.P3.Wire.encodeKey k)) fun a =>
                                              CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                            [] ≤
                                          CertiFri.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                              have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ :=
                                P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                CertiFri.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb)
                                    N verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                    (Q W : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      (∀ (vk : ByteArray),
                                          CertiFri.Oracle.OracleComp.QueryCost
                                            (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                              (P.bounds.shards + 1))
                                            (adv vk) W) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          CertiFri.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G (CertiFri.P3.Wire.encodeKey k)
                                                          (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                                        true) ∧
                                                  ¬CertiFri.Exec.Stark.FieldWitnessPlain
                                                      CertiFri.P3.GoldilocksExt3.starkModel sys
                                                      (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                      (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1).2.2).batch.preamble
                                                      fun h p =>
                                                      CertiFri.Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                        (CertiFri.P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k
                                                          sys (569 / 1024) l (output out.1).2.2 h p))
                                              (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                (adv (CertiFri.P3.Wire.encodeKey k)) fun a =>
                                                CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                              [] ≤
                                            CertiFri.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬CertiFri.P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField k sys
                                            P.bounds (77 / 256) l
                                            (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                      fun a => CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬CertiFri.Exec.Stark.FieldWitness CertiFri.P3.GoldilocksExt3.starkModel sys
                                            (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                            (CertiFri.P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys
                                              (77 / 256) l (output out.1).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                      fun a => CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = CertiFri.FriParams.compact400KBBalanced →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 8 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                      have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                      (P.bounds.shards + 1))
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.FieldWitnessPlain CertiFri.P3.GoldilocksExt3.starkModel
                                              sys (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1).2.2).batch.preamble
                                              fun h p =>
                                              CertiFri.Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                (CertiFri.P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys
                                                  (77 / 256) l (output out.1).2.2 h p))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                        fun a => CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬CertiFri.P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField k sys
                                            P.bounds (37 / 128) l
                                            (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                      fun a => CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      CertiFri.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                CertiFri.Oracle.OracleComp.QueryCost
                                  (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                CertiFri.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬CertiFri.Exec.Stark.FieldWitness CertiFri.P3.GoldilocksExt3.starkModel sys
                                            (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                            (CertiFri.P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys
                                              (37 / 128) l (output out.1).2.2))
                                    (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                      fun a => CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  CertiFri.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_tight : ∀
  {P : CertiFri.Stark.Profile} {k : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = CertiFri.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 10 P.bounds sys = true →
                CertiFri.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : CertiFri.P3.Digest),
                    CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                      have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        CertiFri.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  CertiFri.Oracle.OracleComp.QueryCost
                                    (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                      (P.bounds.shards + 1))
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  CertiFri.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G (CertiFri.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬CertiFri.Exec.Stark.FieldWitnessPlain CertiFri.P3.GoldilocksExt3.starkModel
                                              sys (CertiFri.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1).2.2).batch.preamble
                                              fun h p =>
                                              CertiFri.Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                (CertiFri.P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys
                                                  (37 / 128) l (output out.1).2.2 h p))
                                      (CertiFri.P3.ByteLink.byteExperiment verifyM (adv (CertiFri.P3.Wire.encodeKey k))
                                        fun a => CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                      [] ≤
                                    CertiFri.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            CertiFri.Oracle.OracleComp.QueryCost
                                              (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                          (y : CertiFri.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G
                                                            (CertiFri.P3.Wire.encodeKey
                                                              (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬CertiFri.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T
                                                        P.bounds (569 / 1024) l out.1.1
                                                        (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                                (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          CertiFri.Stark.Model.balanceKeyOk CertiFri.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : CertiFri.P3.Digest),
                                have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            CertiFri.Oracle.OracleComp.QueryCost
                                              (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                                          (y : CertiFri.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G
                                                            (CertiFri.P3.Wire.encodeKey
                                                              (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬CertiFri.Exec.Stark.StatementWitness
                                                        CertiFri.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                        (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1.2).2.2).batch.preamble
                                                        (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys
                                                          (569 / 1024) l out.1.1 (output out.1.2).2.2))
                                                (CertiFri.P3.ByteLink.byteExperiment verifyM
                                                  (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                  (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        CertiFri.Oracle.OracleComp.QueryCost
                                          (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                            (P.bounds.shards + 1))
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        CertiFri.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G
                                                        (CertiFri.P3.Wire.encodeKey
                                                          (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬CertiFri.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀
                                                    sys T P.bounds (569 / 1024) l out.1.1
                                                    (CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                              (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                            [] ≤
                                          CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_tight

/-- info: @CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_tight : ∀
  {P : CertiFri.Stark.Profile} {k₀ : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  k₀.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        CertiFri.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                  (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        CertiFri.Oracle.OracleComp.QueryCost
                                          (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                            (P.bounds.shards + 1))
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        CertiFri.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : CertiFri.P3.DomainSep.KeyedInput) (y : CertiFri.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G
                                                        (CertiFri.P3.Wire.encodeKey
                                                          (CertiFri.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬CertiFri.Exec.Stark.FieldWitness CertiFri.P3.GoldilocksExt3.starkModel
                                                    sys T P.bounds
                                                    (CertiFri.P3.ByteLinkPinned.pinnedBatchOf
                                                          (output out.1.2).2.2).batch.preamble
                                                    (CertiFri.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys
                                                      (569 / 1024) l out.1.1 (output out.1.2).2.2))
                                            (CertiFri.P3.ByteLink.byteExperiment verifyM
                                              (CertiFri.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, CertiFri.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                            [] ≤
                                          CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_tight

/-- info: 'CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_tight
