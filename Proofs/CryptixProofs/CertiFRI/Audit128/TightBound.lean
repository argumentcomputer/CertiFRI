import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedTight
import CryptixProofs.CertiFRI.P3.ByteLinkHybridLogCost
import CryptixProofs.CertiFRI.P3.ByteLinkUnpinnedCost
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedMultiCost
import CryptixProofs.CertiFRI.P3.UnpinnedTightBound
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedTight
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiTight
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractTight
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractPlainTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMultiTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractTight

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

namespace Cryptix.CertiFRI.Audit128.TightBound

/--
info: 'Cryptix.CertiFRI.Oracle.OracleComp.queryBound_simulate_of_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.Oracle.OracleComp.queryBound_simulate_of_cost

/-- info: 'Cryptix.CertiFRI.P3.TranscriptSim.queryBound_simStep_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.TranscriptSim.queryBound_simStep_load

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_cost

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkPinned.prob_byteExperiment_pinned_le_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkPinned.prob_byteExperiment_pinned_le_cost

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedSound.pinnedTranscriptSimulationCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedSound.pinnedTranscriptSimulationCost

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCost

/-- info: 'Cryptix.CertiFRI.P3.TightBound.tightBound_le_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBound_le_c

/-- info: 'Cryptix.CertiFRI.P3.TightBound.tightBound_le_of_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBound_le_of_le_pow

/-- info: 'Cryptix.CertiFRI.P3.TightBound.tightBound_le_of_le_pow121' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBound_le_of_le_pow121

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field_base_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_base_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field_base_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field_base_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_base_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_base_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_base_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base_tight

end Cryptix.CertiFRI.Audit128.TightBound

/-!
## The tight bound for the unpinned, variable-arity and knowledge theorems

Axiom pins for `P3/ByteLinkHybridLogCost.lean`, `P3/ByteLinkUnpinnedCost.lean`,
`P3/ByteLinkPinnedMultiCost.lean`, `P3/UnpinnedTightBound.lean`, `P3/VerifyBytesUnpinnedTight.lean`,
`P3/VerifyBytesUnpinnedMultiTight.lean`, `P3/VerifyBytesUnpinnedExtractTight.lean`,
`P3/VerifyBytesUnpinnedExtractPlainTight.lean`, `P3/VerifyBytesPinnedMultiTight.lean`,
`P3/VerifyBytesPinnedExtractMultiTight.lean` and `P3/VerifyBytesPinnedExtractTight.lean`, and the
full statement of every `_tight` theorem, checked at top level so that names print in full.
-/

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.TranscriptSimulator.queryBound_adversaryLog_of_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.TranscriptSimulator.queryBound_adversaryLog_of_cost

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_log_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_byteExperiment_le_of_simulator_log_cost

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkHybrid.prob_byteExperiment_le_hybridLossCost_log

/-- info: 'Cryptix.CertiFRI.P3.TranscriptSim.unpinnedGrammarWith_parsesBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TranscriptSim.unpinnedGrammarWith_parsesBytes

/-- info: 'Cryptix.CertiFRI.P3.TranscriptSim.unpinnedGrammar_parsesBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TranscriptSim.unpinnedGrammar_parsesBytes

/-- info: 'Cryptix.CertiFRI.P3.TranscriptSim.unpinnedGrammarM_parsesBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TranscriptSim.unpinnedGrammarM_parsesBytes

/-- info: 'Cryptix.CertiFRI.P3.TranscriptSim.unpinnedGrammarFam_parsesBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TranscriptSim.unpinnedGrammarFam_parsesBytes

/-- info: 'Cryptix.CertiFRI.P3.TranscriptSim.unpinnedGrammar_maxDigests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TranscriptSim.unpinnedGrammar_maxDigests

/-- info: 'Cryptix.CertiFRI.P3.TranscriptSim.unpinnedGrammarM_maxDigests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TranscriptSim.unpinnedGrammarM_maxDigests

/-- info: 'Cryptix.CertiFRI.P3.TranscriptSim.queryBound_simulator_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TranscriptSim.queryBound_simulator_load

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.batchTranscriptSimulationCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.batchTranscriptSimulationCost

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.batchTranscriptSimulationCostM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.batchTranscriptSimulationCostM

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.BatchTranscriptSimulationCost.toSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.BatchTranscriptSimulationCost.toSq

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationCost

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationCostM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchTranscriptSimulationCostM

/-- info: 'Cryptix.CertiFRI.P3.TranscriptSim.pinnedGrammarM_parsesBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TranscriptSim.pinnedGrammarM_parsesBytes

/-- info: 'Cryptix.CertiFRI.P3.TranscriptSim.pinnedGrammarFamM_parsesBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TranscriptSim.pinnedGrammarFamM_parsesBytes

/-- info: 'Cryptix.CertiFRI.P3.PinnedWalkMulti.pinnedTranscriptSimulationCost_ofM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedWalkMulti.pinnedTranscriptSimulationCost_ofM

/-- info: 'Cryptix.CertiFRI.P3.PinnedWalkMulti.pinnedTranscriptSimulationCostM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedWalkMulti.pinnedTranscriptSimulationCostM

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCostM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.pinnedFixedTranscriptSimulationCostM

/-- info: 'Cryptix.CertiFRI.P3.TightBound.tightBound_noFixed_le_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBound_noFixed_le_c

/-- info: 'Cryptix.CertiFRI.P3.TightBound.tightBoundE_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBoundE_nonneg

/-- info: 'Cryptix.CertiFRI.P3.TightBound.tightBoundE_le_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBoundE_le_c

/-- info: 'Cryptix.CertiFRI.P3.TightBound.tightBound_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBound_one_le

/-- info: 'Cryptix.CertiFRI.P3.TightBound.tightBound_noFixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBound_noFixed_le

/-- info: 'Cryptix.CertiFRI.P3.TightBound.tightBoundE_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBoundE_one_le

/-- info: 'Cryptix.CertiFRI.P3.TightBound.tightBoundE_noFixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.tightBoundE_noFixed_le

/-- info: 'Cryptix.CertiFRI.P3.TightBound.le_tightBound_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.le_tightBound_of_le

/-- info: 'Cryptix.CertiFRI.P3.TightBound.le_tightBound_zero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.le_tightBound_zero_of_le

/-- info: 'Cryptix.CertiFRI.P3.TightBound.le_tightBoundE_zero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.le_tightBoundE_zero_of_le

/-- info: 'Cryptix.CertiFRI.P3.TightBound.queryCost_keyedAdversaryU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.queryCost_keyedAdversaryU

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                  (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                          (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G
                                                        (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                    (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf
                                                        (output out.1.2).2.2).preamble)
                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                            [] ≤
                                          Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_tight : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                              (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G
                                                            (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHolds
                                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                        (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf
                                                            (output out.1.2).2.2).preamble)
                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                [] ≤
                                              Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                              have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                              have SQ :=
                                P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                    (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                    (Q W : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      (∀ (vk : ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                            (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                            (adv vk) W) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G
                                                          (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlain
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                      (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf
                                                          (output out.1.2).2.2).preamble)
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                              [] ≤
                                            Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                  have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT :=
                                    Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards *
                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                        (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                        verifyM ∧
                                      ∀ (A : Type)
                                        (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          (∀ (vk : ByteArray),
                                              Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                                (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                                  2)
                                                (adv vk) W) →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                            (y : Cryptix.CertiFRI.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesOf G
                                                              (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                              (output out.1.2).1 (output out.1.2).2.1
                                                              (output out.1.2).2.2 =
                                                            true) ∧
                                                      ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsPlain
                                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                          (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf
                                                              (output out.1.2).2.2).preamble)
                                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv)
                                                    fun p =>
                                                    (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                  [] ≤
                                                Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_tight

/-- info: 'Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_oneShard_soundness_v6_569_sq_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_oneShard_soundness_v6_569_sq_tight

/-- info: @Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_oneShard_soundness_v6_569_sq_tight : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      P.multiArity = false →
        P.fri.logBlowup = 2 →
          128 ≤ P.fri.numQueries →
            P.fri.queryPowBits = 20 →
              P.fri.commitPowBits ≤ 64 →
                sys.admissible = true →
                  Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                    P.bounds.shards = 1 →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have fslots := max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3);
                        have slots := max P.fri.numQueries sys.fri.numQueries + 1;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
                            ∀ (A : Type) (adv : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              adv.QueryBound Q →
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) adv W →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1
                                                    (output out.1).2.2 =
                                                  true) ∧
                                            ∀
                                              (l' :
                                                Cryptix.CertiFRI.Oracle.Log
                                                  (Cryptix.CertiFRI.P3.ByteLinkSoundness.IAns fslots slots 64))
                                              (f :
                                                (x :
                                                    Cryptix.CertiFRI.Oracle.SpongeQuery
                                                      (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                        Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                      Cryptix.CertiFRI.P3.Digest
                                                      (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model
                                                        Cryptix.CertiFRI.P3.Digest)) →
                                                  Cryptix.CertiFRI.P3.ByteLinkSoundness.IAns fslots slots 64 x),
                                              Cryptix.CertiFRI.Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys (569 / 1024) l' f
                                                (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                          Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_oneShard_soundness_v6_569_sq_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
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
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N
                                  verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                          (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                    (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                    (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                              (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k)) fun a =>
                                              Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                            [] ≤
                                          Cryptix.CertiFRI.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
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
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                              (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k)
                                                            (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                                          true) ∧
                                                    ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHolds
                                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                        (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                        (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf
                                                            (output out.1).2.2).preamble)
                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                  (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k)) fun a =>
                                                  Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                                [] ≤
                                              Cryptix.CertiFRI.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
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
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                              have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ :=
                                P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N
                                    verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                    (Q W : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      (∀ (vk : ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                            (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                            (adv vk) W) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                          (output out.1).2.1 (output out.1).2.2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlain
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                      (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                      (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf
                                                          (output out.1).2.2).preamble)
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k)) fun a =>
                                                Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                              [] ≤
                                            Cryptix.CertiFRI.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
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
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                  have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have SQ :=
                                    P.bounds.shards *
                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N
                                        verifyM ∧
                                      ∀ (A : Type)
                                        (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          (∀ (vk : ByteArray),
                                              Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                                (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                                  2)
                                                (adv vk) W) →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                            (y : Cryptix.CertiFRI.P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k)
                                                              (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                                            true) ∧
                                                      ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsPlain
                                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                          (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                          (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf
                                                              (output out.1).2.2).preamble)
                                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                    (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k)) fun a =>
                                                    Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                                  [] ≤
                                                Cryptix.CertiFRI.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_of_ideal_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_of_ideal_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {L : ℕ},
  k₀.WireOk →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        P.bounds.shards = 1 →
          P.multiArity = true →
            ∀ (hcapP : 0 < P.fri.maxLogArity),
              Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L P.bounds sys = true →
                P.statementChecks = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    (∀ (hf : sys.fri = P.fri) {A : Type}
                        {adv :
                          Cryptix.CertiFRI.Oracle.OracleComp
                            (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                              Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3))
                              (sys.fri.numQueries + 1) 64)
                            A}
                        {Q Qs : ℕ},
                        adv.QueryBound Q →
                          Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                            ∀ (attempt : A → Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.Batch),
                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                  (fun out l =>
                                    ∃ f,
                                      (∀
                                          (x :
                                            Cryptix.CertiFRI.Oracle.SpongeQuery
                                              (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                              Cryptix.CertiFRI.P3.Digest
                                              (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                          (y :
                                            Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                              Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model
                                              (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3)) (sys.fri.numQueries + 1)
                                              64 x),
                                          List.dlookup x l = some y → f x = y) ∧
                                        Cryptix.CertiFRI.Exec.Stark.tensorFixedMultiAccepts s₀
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T f (attempt out.1) =
                                            true ∧
                                          Cryptix.CertiFRI.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                                            Cryptix.CertiFRI.Stark.Model.statementOk sys
                                                  (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt out.1).2.preamble)
                                                  (attempt out.1).2.preamble.messages =
                                                true ∧
                                              ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHolds
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                  (attempt out.1).2.preamble)
                                  (Cryptix.CertiFRI.Exec.Stark.batchExperimentTensorMultiFixed s₀
                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ⋯ P.bounds.toBounds adv attempt)
                                  [] ≤
                                ↑(Qs +
                                        P.bounds.shards *
                                          Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                    (3 / 4 / 2 ^ 128) +
                                  3 *
                                      ↑(Q +
                                              P.bounds.shards *
                                                Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys T) ^
                                        2 /
                                    (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHolds
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_of_ideal_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_field_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_field_of_ideal_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_field_of_ideal_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {L : ℕ},
  k₀.WireOk →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        P.bounds.shards = 1 →
          P.multiArity = true →
            ∀ (hcapP : 0 < P.fri.maxLogArity),
              Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L P.bounds sys = true →
                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                  (∀ (hf : sys.fri = P.fri) {A : Type}
                      {adv :
                        Cryptix.CertiFRI.Oracle.OracleComp
                          (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                            Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3))
                            (sys.fri.numQueries + 1) 64)
                          A}
                      {Q Qs : ℕ},
                      adv.QueryBound Q →
                        Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                          ∀ (attempt : A → Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.Batch),
                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                (fun out l =>
                                  ∃ f,
                                    (∀
                                        (x :
                                          Cryptix.CertiFRI.Oracle.SpongeQuery
                                            (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                              Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                            Cryptix.CertiFRI.P3.Digest
                                            (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                        (y :
                                          Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                            Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model
                                            (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3)) (sys.fri.numQueries + 1) 64
                                            x),
                                        List.dlookup x l = some y → f x = y) ∧
                                      Cryptix.CertiFRI.Exec.Stark.tensorFixedMultiAccepts s₀
                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T f (attempt out.1) =
                                          true ∧
                                        Cryptix.CertiFRI.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (attempt out.1).2.preamble)
                                (Cryptix.CertiFRI.Exec.Stark.batchExperimentTensorMultiFixed s₀
                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ⋯ P.bounds.toBounds adv attempt)
                                [] ≤
                              ↑(Qs +
                                      P.bounds.shards *
                                        Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                  (3 / 4 / 2 ^ 128) +
                                3 *
                                    ↑(Q +
                                            P.bounds.shards *
                                              Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
                                          Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                            T) ^
                                      2 /
                                  (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField
                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_keyed_field_of_ideal_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_oneShard_sq_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_oneShard_sq_of_ideal_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_oneShard_sq_of_ideal_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {θ : ℝ} {L : ℕ},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      P.bounds.shards = 1 →
        P.multiArity = true →
          ∀ (hcapP : 0 < P.fri.maxLogArity),
            Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L P.bounds sys = true →
              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                (∀ (hf : sys.fri = P.fri) {A : Type}
                    {adv :
                      Cryptix.CertiFRI.Oracle.OracleComp
                        (Cryptix.CertiFRI.P3.ByteLinkSoundness.IAns (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3))
                          (sys.fri.numQueries + 1) 64)
                        A}
                    {Q Qs : ℕ},
                    adv.QueryBound Q →
                      Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                        ∀ (attempt : A → Cryptix.CertiFRI.P3.Wire.Batch),
                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                              (fun out l =>
                                ∃ f,
                                  (∀
                                      (x :
                                        Cryptix.CertiFRI.Oracle.SpongeQuery
                                          (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                            Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                          Cryptix.CertiFRI.P3.Digest
                                          (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                      (y :
                                        Cryptix.CertiFRI.P3.ByteLinkSoundness.IAns
                                          (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3)) (sys.fri.numQueries + 1) 64
                                          x),
                                      List.dlookup x l = some y → f x = y) ∧
                                    Cryptix.CertiFRI.Exec.Stark.batchTensorMultiArityPrunedSpongeAccepts s₀
                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys f (attempt out.1) =
                                        true ∧
                                      Cryptix.CertiFRI.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
                                        Cryptix.CertiFRI.Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀
                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys θ l f (attempt out.1))
                              (Cryptix.CertiFRI.Exec.Stark.batchExperimentTensorMultiStarkPrunedSponge s₀
                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys ⋯ P.bounds.toBounds adv attempt)
                              [] ≤
                            ↑(Qs +
                                    P.bounds.shards *
                                      Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                (3 / 4 / 2 ^ 128) +
                              3 *
                                  ↑(Q +
                                        P.bounds.shards *
                                          Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) ^
                                    2 /
                                (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                  have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                  have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                  have fslots := max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3);
                  have slots := sys.fri.numQueries + 1;
                  ∃ verifyM,
                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
                      ∀ (A : Type) (adv : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) (Q W : ℕ),
                        adv.QueryBound Q →
                          Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                              (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) adv W →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1
                                              (output out.1).2.2 =
                                            true) ∧
                                      ∀ (l' : Cryptix.CertiFRI.Oracle.Log (Cryptix.CertiFRI.P3.ByteLinkSoundness.IAns fslots slots 64))
                                        (f :
                                          (x :
                                              Cryptix.CertiFRI.Oracle.SpongeQuery
                                                (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                Cryptix.CertiFRI.P3.Digest
                                                (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest)) →
                                            Cryptix.CertiFRI.P3.ByteLinkSoundness.IAns fslots slots 64 x),
                                        Cryptix.CertiFRI.Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀
                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys θ l' f
                                          (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM adv fun a =>
                                    Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                  [] ≤
                                Cryptix.CertiFRI.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_oneShard_sq_of_ideal_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_noFixed_field_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_noFixed_field_of_ideal_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_noFixed_field_of_ideal_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {θ : ℝ} {L : ℕ},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = true →
              ∀ (hcapP : 0 < P.fri.maxLogArity),
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    (∀ (hf : sys.fri = P.fri) {A : Type}
                        {adv :
                          Cryptix.CertiFRI.Oracle.OracleComp
                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.IAns (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3))
                              (sys.fri.numQueries + 1) 64)
                            A}
                        {Q Qs : ℕ},
                        adv.QueryBound Q →
                          Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                            ∀ (attempt : A → Cryptix.CertiFRI.P3.Wire.Batch),
                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                  (fun out l =>
                                    ∃ f,
                                      (∀
                                          (x :
                                            Cryptix.CertiFRI.Oracle.SpongeQuery
                                              (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                              Cryptix.CertiFRI.P3.Digest
                                              (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                          (y :
                                            Cryptix.CertiFRI.P3.ByteLinkSoundness.IAns
                                              (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3)) (sys.fri.numQueries + 1)
                                              64 x),
                                          List.dlookup x l = some y → f x = y) ∧
                                        Cryptix.CertiFRI.Exec.Stark.batchTensorMultiArityPrunedSpongeAccepts s₀
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys f (attempt out.1) =
                                            true ∧
                                          Cryptix.CertiFRI.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
                                            Cryptix.CertiFRI.Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys θ l f (attempt out.1))
                                  (Cryptix.CertiFRI.Exec.Stark.batchExperimentTensorMultiStarkPrunedSponge s₀
                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys ⋯ P.bounds.toBounds adv attempt)
                                  [] ≤
                                ↑(Qs +
                                        P.bounds.shards *
                                          Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                    (3 / 4 / 2 ^ 128) +
                                  3 *
                                      ↑(Q +
                                            P.bounds.shards *
                                              Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) ^
                                        2 /
                                    (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                              (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                        fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytesUnpinnedMulti_noFixed_field_of_ideal_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHolds
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField
                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlain
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField
                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                            (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                      fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlain
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                              (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                        fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHolds
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField
                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlain
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField
                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                            (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                      fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlain
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                              (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                        fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBFast →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHolds
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBFast →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField
                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBFast →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlain
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBound 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBFast →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsField
                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                            (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                      fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBFast →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlain
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                              (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                        fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBound 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                  (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                          (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G
                                                        (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys
                                                    T P.bounds (569 / 1024) l out.1.1
                                                    (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                            [] ≤
                                          Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q
                                            W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                              (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G
                                                            (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys
                                                        T P.bounds (569 / 1024) l out.1.1
                                                        (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                [] ≤
                                              Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N
                                                SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_unique_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                                      verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                              (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G
                                                            (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness
                                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                        (Cryptix.CertiFRI.Exec.Stark.oneShardBounds sys P.bounds)
                                                        (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf
                                                            (output out.1.2).2.2).preamble
                                                        (Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys
                                                          (569 / 1024) l out.1.1 (output out.1.2).2.2))
                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                [] ≤
                                              Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N
                                                SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {L : ℕ} {θ : ℝ},
  k₀.WireOk →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        P.bounds.shards = 1 →
          P.multiArity = true →
            ∀ (hcapP : 0 < P.fri.maxLogArity),
              0 < P.fri.numQueries →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    (∀ (hf : sys.fri = P.fri) {A : Type}
                        {adv :
                          Cryptix.CertiFRI.Oracle.OracleComp
                            (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                              Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3))
                              (sys.fri.numQueries + 1) 64)
                            A}
                        {Q Qs : ℕ},
                        adv.QueryBound Q →
                          Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                            ∀ (attempt : A → Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.Batch),
                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ f,
                                        (∀
                                            (x :
                                              Cryptix.CertiFRI.Oracle.SpongeQuery
                                                (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                Cryptix.CertiFRI.P3.Digest
                                                (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                            (y :
                                              Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                                Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model
                                                (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3))
                                                (sys.fri.numQueries + 1) 64 x),
                                            List.dlookup x l = some y → f x = y) ∧
                                          Cryptix.CertiFRI.Exec.Stark.tensorFixedMultiAccepts s₀
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T f (attempt out.1) =
                                            true) ∧
                                      Cryptix.CertiFRI.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.GoodValidUMulti s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                            sys T θ P.bounds.toBounds l (attempt out.1))
                                  (Cryptix.CertiFRI.Exec.Stark.batchExperimentTensorMultiFixed s₀
                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ⋯ P.bounds.toBounds adv attempt)
                                  [] ≤
                                ↑(Qs +
                                        P.bounds.shards *
                                          Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                    (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                  3 *
                                      ↑(Q +
                                              P.bounds.shards *
                                                Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys T) ^
                                        2 /
                                    (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T
                                              P.bounds θ l out.1.1
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {L : ℕ} {θ : ℝ},
  k₀.WireOk →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        P.bounds.shards = 1 →
          P.multiArity = true →
            ∀ (hcapP : 0 < P.fri.maxLogArity),
              0 < P.fri.numQueries →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L P.bounds sys = true →
                  Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        (∀ (hf : sys.fri = P.fri) {A : Type}
                            {adv :
                              Cryptix.CertiFRI.Oracle.OracleComp
                                (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                                  Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model
                                  (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)
                                A}
                            {Q Qs : ℕ},
                            adv.QueryBound Q →
                              Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                                ∀ (attempt : A → Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.Batch),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ f,
                                            (∀
                                                (x :
                                                  Cryptix.CertiFRI.Oracle.SpongeQuery
                                                    (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                    Cryptix.CertiFRI.P3.Digest
                                                    (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                                (y :
                                                  Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model
                                                    (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3))
                                                    (sys.fri.numQueries + 1) 64 x),
                                                List.dlookup x l = some y → f x = y) ∧
                                              Cryptix.CertiFRI.Exec.Stark.tensorFixedMultiAccepts s₀
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T f (attempt out.1) =
                                                true) ∧
                                          Cryptix.CertiFRI.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                                            ¬Cryptix.CertiFRI.Exec.Stark.GoodValidUMulti s₀
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T θ P.bounds.toBounds l
                                                (attempt out.1))
                                      (Cryptix.CertiFRI.Exec.Stark.batchExperimentTensorMultiFixed s₀
                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ⋯ P.bounds.toBounds adv attempt)
                                      [] ≤
                                    ↑(Qs +
                                            P.bounds.shards *
                                              Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                        (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                      3 *
                                          ↑(Q +
                                                  P.bounds.shards *
                                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds
                                                      32 +
                                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) ^
                                            2 /
                                        (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                          have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                          have SQ :=
                            P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          ∃ verifyM,
                            Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                              ∀ (A : Type)
                                (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                (Q W : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  (∀ (vk : ByteArray),
                                      Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                        (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                        (adv vk) W) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      Cryptix.CertiFRI.Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesOf G
                                                      (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T
                                                  P.bounds θ l out.1.1
                                                  (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                          (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                          [] ≤
                                        Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinned_knowledge_noFixed_field_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinned_knowledge_noFixed_field_of_ideal_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinned_knowledge_noFixed_field_of_ideal_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {θ : ℝ} {L : ℕ},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        P.bounds.shards = 1 →
          P.multiArity = false →
            0 < P.fri.numQueries →
              Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L P.bounds sys = true →
                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                  (sys.fri = P.fri →
                      ∀ {A : Type}
                        {adv :
                          Cryptix.CertiFRI.Oracle.OracleComp
                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.IAns (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3))
                              (sys.fri.numQueries + 1) 64)
                            A}
                        {Q Qs : ℕ},
                        adv.QueryBound Q →
                          Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                            ∀ (attempt : A → Cryptix.CertiFRI.P3.Wire.Batch),
                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ f,
                                        (∀
                                            (x :
                                              Cryptix.CertiFRI.Oracle.SpongeQuery
                                                (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                Cryptix.CertiFRI.P3.Digest
                                                (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                            (y :
                                              Cryptix.CertiFRI.P3.ByteLinkSoundness.IAns
                                                (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3))
                                                (sys.fri.numQueries + 1) 64 x),
                                            List.dlookup x l = some y → f x = y) ∧
                                          Cryptix.CertiFRI.Exec.Stark.batchTensorPrunedSpongeAccepts s₀
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys f (attempt out.1) =
                                            true) ∧
                                      Cryptix.CertiFRI.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.GoodValidUSys s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                            (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) θ P.bounds.toBounds l
                                            (attempt out.1))
                                  (Cryptix.CertiFRI.Exec.Stark.batchExperimentTensorStarkPrunedSponge s₀
                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.bounds.toBounds adv attempt)
                                  [] ≤
                                ↑(Qs +
                                        P.bounds.shards *
                                          Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                    (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                  3 *
                                      ↑(Q +
                                            P.bounds.shards *
                                              Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) ^
                                        2 /
                                    (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                            (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds θ l
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                      fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinned_knowledge_noFixed_field_of_ideal_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {θ : ℝ} {L : ℕ},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        P.bounds.shards = 1 →
          P.multiArity = true →
            ∀ (hcapP : 0 < P.fri.maxLogArity),
              0 < P.fri.numQueries →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    (∀ (hf : sys.fri = P.fri) {A : Type}
                        {adv :
                          Cryptix.CertiFRI.Oracle.OracleComp
                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.IAns (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3))
                              (sys.fri.numQueries + 1) 64)
                            A}
                        {Q Qs : ℕ},
                        adv.QueryBound Q →
                          Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                            ∀ (attempt : A → Cryptix.CertiFRI.P3.Wire.Batch),
                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ f,
                                        (∀
                                            (x :
                                              Cryptix.CertiFRI.Oracle.SpongeQuery
                                                (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                Cryptix.CertiFRI.P3.Digest
                                                (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                            (y :
                                              Cryptix.CertiFRI.P3.ByteLinkSoundness.IAns
                                                (max 32 (Cryptix.CertiFRI.Exec.Stark.fslotsBound sys 3))
                                                (sys.fri.numQueries + 1) 64 x),
                                            List.dlookup x l = some y → f x = y) ∧
                                          Cryptix.CertiFRI.Exec.Stark.batchTensorMultiArityPrunedSpongeAccepts s₀
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys f (attempt out.1) =
                                            true) ∧
                                      Cryptix.CertiFRI.Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.GoodValidUSysMulti s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                            sys (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) θ
                                            P.bounds.toBounds l (attempt out.1))
                                  (Cryptix.CertiFRI.Exec.Stark.batchExperimentTensorMultiStarkPrunedSponge s₀
                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys ⋯ P.bounds.toBounds adv attempt)
                                  [] ≤
                                ↑(Qs +
                                        P.bounds.shards *
                                          Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                    (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                  3 *
                                      ↑(Q +
                                            P.bounds.shards *
                                              Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) ^
                                        2 /
                                    (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                              (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds θ l
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                        fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytesUnpinnedMulti_knowledge_noFixed_field_of_ideal_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T
                                            P.bounds (77 / 256) l out.1.1
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T
                                                P.bounds (77 / 256) l out.1.1
                                                (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                sys T (Cryptix.CertiFRI.Exec.Stark.oneShardBounds sys P.bounds)
                                                (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                (Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (77 / 256)
                                                  l out.1.1 (output out.1.2).2.2))
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T
                                            P.bounds (37 / 128) l out.1.1
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T
                                                P.bounds (37 / 128) l out.1.1
                                                (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                sys T (Cryptix.CertiFRI.Exec.Stark.oneShardBounds sys P.bounds)
                                                (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                (Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (37 / 128)
                                                  l out.1.1 (output out.1.2).2.2))
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBFast →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T
                                            P.bounds (79 / 256) l out.1.1
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBFast →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T
                                                P.bounds (79 / 256) l out.1.1
                                                (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBFast →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Cryptix.CertiFRI.Exec.Stark.oneShardBalanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                sys T (Cryptix.CertiFRI.Exec.Stark.oneShardBounds sys P.bounds)
                                                (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                (Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (79 / 256)
                                                  l out.1.1 (output out.1.2).2.2))
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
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
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N
                                  verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                          (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                                    (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                    (569 / 1024) l
                                                    (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                              (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k)) fun a =>
                                              Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                            [] ≤
                                          Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q
                                            W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                            (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (77 / 256) l
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                      fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                            (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (37 / 128) l
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                      fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBFast →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                            (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (79 / 256) l
                                            (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                      fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                              have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT :=
                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                              have SQ :=
                                P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                    (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                    (Q W : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      (∀ (vk : ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                            (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                            (adv vk) W) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G
                                                          (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesU
                                                      k₀ sys T P.bounds (569 / 1024) l out.1.1
                                                      (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                              [] ≤
                                            Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ
                                              Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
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
                        Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                              have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ :=
                                P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N
                                    verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                    (Q W : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      (∀ (vk : ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                            (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2)
                                            (adv vk) W) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                          (output out.1).2.1 (output out.1).2.2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesK
                                                      k sys (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys)
                                                      P.bounds (569 / 1024) l
                                                      (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k)) fun a =>
                                                Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                              [] ≤
                                            Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ
                                              Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesU k₀ sys
                                              T P.bounds (77 / 256) l out.1.1
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesU k₀ sys
                                              T P.bounds (37 / 128) l out.1.1
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBFast →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesU k₀ sys
                                              T P.bounds (79 / 256) l out.1.1
                                              (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesK k sys
                                              (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (77 / 256)
                                              l (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                        fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesK k sys
                                              (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (37 / 128)
                                              l (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                        fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = Cryptix.CertiFRI.FriParams.compact400KBFast →
              sys.admissible = true →
                Cryptix.CertiFRI.Stark.Admissible.numericOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                      have N := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch 2) (adv vk)
                                    W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesK k sys
                                              (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (79 / 256)
                                              l (Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                        fun a => Cryptix.CertiFRI.P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinnedMulti_keyed_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinnedMulti_keyed_of_ideal_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinnedMulti_keyed_of_ideal_tight : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {k₀ : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {L : ℕ},
  k₀.WireOk →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L P.bounds sys = true →
              Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                P.statementChecks = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    (sys.fri = P.fri →
                        ∀ {A : Type}
                          {adv :
                            Cryptix.CertiFRI.Oracle.OracleComp
                              (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                                Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                              A}
                          {Q Qs : ℕ},
                          adv.QueryBound Q →
                            Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                              ∀
                                (attempt :
                                  A →
                                    Cryptix.CertiFRI.P3.Digest ×
                                      Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks
                                        Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      ∃ f,
                                        (∀
                                            (x :
                                              Cryptix.CertiFRI.Oracle.SpongeQuery
                                                (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                Cryptix.CertiFRI.P3.Digest
                                                (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                            (y :
                                              Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                                Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32
                                                (sys.fri.numQueries + 1) 64 x),
                                            List.dlookup x l = some y → f x = y) ∧
                                          Cryptix.CertiFRI.Exec.Stark.pinnedFixedAccepts s₀
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                              true ∧
                                            Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned
                                                (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                                                (attempt out.1).2 ∧
                                              Cryptix.CertiFRI.Stark.Model.statementOk sys
                                                    (Cryptix.CertiFRI.Stark.Model.preambleClaims
                                                      (attempt out.1).2.batch.preamble)
                                                    (attempt out.1).2.batch.preamble.messages =
                                                  true ∧
                                                ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                    (attempt out.1).2.batch.preamble)
                                    (Cryptix.CertiFRI.Exec.Stark.batchExperimentPinnedFixed s₀
                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                    [] ≤
                                  ↑(Qs +
                                          P.bounds.shards *
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                      (3 / 4 / 2 ^ 128) +
                                    3 *
                                        ↑(Q +
                                                P.bounds.shards *
                                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                    32 +
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                sys T) ^
                                          2 /
                                      (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                      have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                      (P.bounds.shards + 1))
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys T P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1.2).2.2).batch.preamble)
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinnedMulti_keyed_of_ideal_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                        (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                      (output out.1.2).2.2).batch.preamble)
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                        (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.Exec.Stark.BatchStatementHolds
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                      (output out.1.2).2.2).batch.preamble)
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {L₀ : ℕ} {θ : ℝ},
  k₀.WireOk →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L₀ P.bounds sys = true →
              Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                P.statementChecks = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    (sys.fri = P.fri →
                        0 < sys.fri.numQueries ∧
                          ∀ {A : Type}
                            {adv :
                              Cryptix.CertiFRI.Oracle.OracleComp
                                (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                                  Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                                A}
                            {Q Qs : ℕ},
                            adv.QueryBound Q →
                              Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                                ∀
                                  (attempt :
                                    A →
                                      Cryptix.CertiFRI.P3.Digest ×
                                        Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks
                                          Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ f,
                                            (∀
                                                (x :
                                                  Cryptix.CertiFRI.Oracle.SpongeQuery
                                                    (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                    Cryptix.CertiFRI.P3.Digest
                                                    (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                                (y :
                                                  Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model
                                                    32 (sys.fri.numQueries + 1) 64 x),
                                                List.dlookup x l = some y → f x = y) ∧
                                              Cryptix.CertiFRI.Exec.Stark.pinnedFixedAccepts s₀
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                                true) ∧
                                          Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1)
                                              P.bounds.toBounds (attempt out.1).2 ∧
                                            Cryptix.CertiFRI.Stark.Model.statementOk sys
                                                  (Cryptix.CertiFRI.Stark.Model.preambleClaims (attempt out.1).2.batch.preamble)
                                                  (attempt out.1).2.batch.preamble.messages =
                                                true ∧
                                              ¬Cryptix.CertiFRI.Exec.Stark.GoodValid s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                  sys T θ P.bounds true l (attempt out.1))
                                      (Cryptix.CertiFRI.Exec.Stark.batchExperimentPinnedFixed s₀
                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                      [] ≤
                                    ↑(Qs +
                                            P.bounds.shards *
                                              Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                        (3 / 4 / 2 ^ 128) +
                                      3 *
                                          ↑(Q +
                                                  P.bounds.shards *
                                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                      32 +
                                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) ^
                                            2 /
                                        (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                      have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                      (P.bounds.shards + 1))
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds θ
                                              l out.1.1 (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledge_keyed_of_ideal_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {L₀ : ℕ} {θ : ℝ},
  k₀.WireOk →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 L₀ P.bounds sys = true →
              Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                  (sys.fri = P.fri →
                      0 < sys.fri.numQueries ∧
                        ∀ {A : Type}
                          {adv :
                            Cryptix.CertiFRI.Oracle.OracleComp
                              (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                                Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                              A}
                          {Q Qs : ℕ},
                          adv.QueryBound Q →
                            Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                              ∀
                                (attempt :
                                  A →
                                    Cryptix.CertiFRI.P3.Digest ×
                                      Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks
                                        Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ f,
                                          (∀
                                              (x :
                                                Cryptix.CertiFRI.Oracle.SpongeQuery
                                                  (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                  Cryptix.CertiFRI.P3.Digest
                                                  (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                              (y :
                                                Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32
                                                  (sys.fri.numQueries + 1) 64 x),
                                              List.dlookup x l = some y → f x = y) ∧
                                            Cryptix.CertiFRI.Exec.Stark.pinnedFixedAccepts s₀
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T true f (attempt out.1) =
                                              true) ∧
                                        Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1)
                                            P.bounds.toBounds (attempt out.1).2 ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.GoodValidField s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys T θ P.bounds true l (attempt out.1))
                                    (Cryptix.CertiFRI.Exec.Stark.batchExperimentPinnedFixed s₀
                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds.toBounds true adv attempt)
                                    [] ≤
                                  ↑(Qs +
                                          P.bounds.shards *
                                            Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                      (3 / 4 / 2 ^ 128) +
                                    3 *
                                        ↑(Q +
                                                P.bounds.shards *
                                                  Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                    32 +
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                sys T) ^
                                          2 /
                                      (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                            P.bounds θ l out.1.1
                                            (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinnedMulti_knowledgeField_keyed_of_ideal_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                        (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds
                                                (77 / 256) l out.1.1
                                                (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                        (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                sys T P.bounds
                                                (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                      (output out.1.2).2.2).batch.preamble
                                                (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l
                                                  out.1.1 (output out.1.2).2.2))
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                        (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds
                                                (37 / 128) l out.1.1
                                                (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                        have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                        have SQ :=
                          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                              (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                      (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                        (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                sys T P.bounds
                                                (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                      (output out.1.2).2.2).batch.preamble
                                                (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l
                                                  out.1.1 (output out.1.2).2.2))
                                        (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                            P.bounds (77 / 256) l out.1.1
                                            (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.FieldWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                  (output out.1.2).2.2).batch.preamble
                                            (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l
                                              out.1.1 (output out.1.2).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                            P.bounds (37 / 128) l out.1.1
                                            (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.FieldWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                  (output out.1.2).2.2).batch.preamble
                                            (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l
                                              out.1.1 (output out.1.2).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinnedKey_knowledgeField_of_ideal_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinnedKey_knowledgeField_of_ideal_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinnedKey_knowledgeField_of_ideal_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {θ : ℝ}
  {Gr : Cryptix.CertiFRI.P3.TranscriptSim.Grammar},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        Cryptix.CertiFRI.P3.TranscriptSim.ParsesBytes Gr →
          Gr.maxDigests = P.bounds.shards + 1 →
            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
              (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns)
                  (st : Cryptix.CertiFRI.P3.TranscriptSim.St 32 (sys.fri.numQueries + 1))
                  (l' : Cryptix.CertiFRI.P3.TranscriptSim.CLog 32 (sys.fri.numQueries + 1))
                  (L : Cryptix.CertiFRI.Oracle.Log (Cryptix.CertiFRI.P3.IdealCoords.IdealAns 32 (sys.fri.numQueries + 1) 64))
                  (pb : Cryptix.CertiFRI.P3.Wire.PinnedBatch),
                  Cryptix.CertiFRI.P3.TranscriptSim.Reach Cryptix.CertiFRI.P3.DigestWords.digestWords Cryptix.CertiFRI.P3.DomainSep.v6Batch Gr
                      s₀ l st l' →
                    Cryptix.CertiFRI.Oracle.OracleComp.CoordsOf
                        (Cryptix.CertiFRI.P3.IdealCoords.idealCoords 32 (sys.fri.numQueries + 1) 64) L l' →
                      ¬Cryptix.CertiFRI.P3.ByteLinkHybrid.HybridBad (Cryptix.CertiFRI.P3.ChainCoupling.prefixDigest Gr.initBytes) l →
                        ¬Cryptix.CertiFRI.P3.ByteLinkHybrid.SpongeBad s₀ L →
                          Cryptix.CertiFRI.P3.ByteFaithful.StrictAccepts P k sys l pb →
                            ∀
                              (f :
                                (x :
                                    Cryptix.CertiFRI.Oracle.SpongeQuery
                                      (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                        Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                      Cryptix.CertiFRI.P3.Digest
                                      (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest)) →
                                  Cryptix.CertiFRI.P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                              (∀ (x : Cryptix.CertiFRI.P3.IdealCoords.IdealQ)
                                  (y : Cryptix.CertiFRI.P3.IdealCoords.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                  List.dlookup x L = some y → f x = y) →
                                Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀
                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.multiArity f pb =
                                    true ∧
                                  Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.byteChalsKey k sys l pb =
                                    Cryptix.CertiFRI.Exec.Stark.pinnedChalsOf s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys f
                                      pb) →
                (sys.fri = P.fri →
                    0 < sys.fri.numQueries ∧
                      ∀ {A : Type}
                        {adv :
                          Cryptix.CertiFRI.Oracle.OracleComp
                            (Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                              Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32 (sys.fri.numQueries + 1) 64)
                            A}
                        {Q Qs : ℕ},
                        adv.QueryBound Q →
                          Cryptix.CertiFRI.Oracle.OracleComp.QueryBoundOn Cryptix.CertiFRI.Exec.Stark.IsSqueezeQ adv Qs →
                            ∀
                              (attempt :
                                A →
                                  Cryptix.CertiFRI.Exec.Stark.PAttemptPruned Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt3
                                    Cryptix.CertiFRI.P3.Digest),
                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ f,
                                        (∀
                                            (x :
                                              Cryptix.CertiFRI.Oracle.SpongeQuery
                                                (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest)
                                                Cryptix.CertiFRI.P3.Digest
                                                (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp3Model Cryptix.CertiFRI.P3.Digest))
                                            (y :
                                              Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks
                                                Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.Digest Cryptix.CertiFRI.P3.Fp3Model 32
                                                (sys.fri.numQueries + 1) 64 x),
                                            List.dlookup x l = some y → f x = y) ∧
                                          Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts s₀
                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.multiArity f (attempt out.1) =
                                            true) ∧
                                      Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys P.bounds.toBounds (attempt out.1) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.GoodValidFieldNF s₀ Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                            sys (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) θ P.bounds
                                            P.multiArity l (attempt out.1))
                                  (Cryptix.CertiFRI.Exec.Stark.batchExperimentPinnedSponge s₀
                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys P.bounds.toBounds P.multiArity adv
                                    attempt)
                                  [] ≤
                                ↑(Qs +
                                        P.bounds.shards *
                                          Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                    (3 / 4 / 2 ^ 128) +
                                  3 *
                                      ↑(Q +
                                            P.bounds.shards *
                                              Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) ^
                                        2 /
                                    (2 * ↑(Fintype.card Cryptix.CertiFRI.P3.Digest))) →
                  have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                  have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                  ∃ verifyM,
                    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                      ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                        (Q W : ℕ),
                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                          (∀ (vk : ByteArray),
                              Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                  (P.bounds.shards + 1))
                                (adv vk) W) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2.1 (output out.1).2.2 =
                                            true) ∧
                                      ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField k sys
                                          P.bounds θ l (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                  (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                    fun a => Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                  [] ≤
                                Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinnedKey_knowledgeField_of_ideal_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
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
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                  verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                          (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                            (P.bounds.shards + 1))
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k)
                                                        (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField
                                                    k sys P.bounds (569 / 1024) l
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                              (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k)) fun a =>
                                              Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                            [] ≤
                                          Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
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
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                  verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                          (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                            (P.bounds.shards + 1))
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k)
                                                        (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬Cryptix.CertiFRI.Exec.Stark.FieldWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                    sys (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                          (output out.1).2.2).batch.preamble
                                                    (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys
                                                      (569 / 1024) l (output out.1).2.2))
                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                              (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k)) fun a =>
                                              Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                            [] ≤
                                          Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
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
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                              have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ :=
                                P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb)
                                    N verifyM ∧
                                  ∀ (A : Type)
                                    (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                    (Q W : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      (∀ (vk : ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                            (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                              (P.bounds.shards + 1))
                                            (adv vk) W) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Cryptix.CertiFRI.Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k)
                                                          (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                                        true) ∧
                                                  ¬Cryptix.CertiFRI.Exec.Stark.FieldWitnessPlain
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                      (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                      (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1).2.2).batch.preamble
                                                      fun h p =>
                                                      Cryptix.CertiFRI.Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                        (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k
                                                          sys (569 / 1024) l (output out.1).2.2 h p))
                                              (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k)) fun a =>
                                                Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                              [] ≤
                                            Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField k sys
                                            P.bounds (77 / 256) l
                                            (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                      fun a => Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.FieldWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                            (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                            (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys
                                              (77 / 256) l (output out.1).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                      fun a => Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 8 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                      have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                      (P.bounds.shards + 1))
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.FieldWitnessPlain Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1).2.2).batch.preamble
                                              fun h p =>
                                              Cryptix.CertiFRI.Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys
                                                  (77 / 256) l (output out.1).2.2 h p))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                        fun a => Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField k sys
                                            P.bounds (37 / 128) l
                                            (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                      fun a => Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                          (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                  (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                    (P.bounds.shards + 1))
                                  (adv vk) W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Cryptix.CertiFRI.Exec.Stark.FieldWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                            (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                            (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys
                                              (37 / 128) l (output out.1).2.2))
                                    (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                      fun a => Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 10 P.bounds sys = true →
                Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                    Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                      have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ :=
                        P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      ∃ verifyM,
                        Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                            (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                    (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                      (P.bounds.shards + 1))
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G (Cryptix.CertiFRI.P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬Cryptix.CertiFRI.Exec.Stark.FieldWitnessPlain Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              sys (Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                    (output out.1).2.2).batch.preamble
                                              fun h p =>
                                              Cryptix.CertiFRI.Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys
                                                  (37 / 128) l (output out.1).2.2 h p))
                                      (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (adv (Cryptix.CertiFRI.P3.Wire.encodeKey k))
                                        fun a => Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                      [] ≤
                                    Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                              (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G
                                                            (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T
                                                        P.bounds (569 / 1024) l out.1.1
                                                        (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          Cryptix.CertiFRI.Stark.Model.balanceKeyOk Cryptix.CertiFRI.P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                                have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                              (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput)
                                                          (y : Cryptix.CertiFRI.P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G
                                                            (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Cryptix.CertiFRI.Exec.Stark.StatementWitness
                                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T P.bounds
                                                        (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1.2).2.2).batch.preamble
                                                        (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys
                                                          (569 / 1024) l out.1.1 (output out.1.2).2.2))
                                                (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                          (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                            (P.bounds.shards + 1))
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G
                                                        (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀
                                                    sys T P.bounds (569 / 1024) l out.1.1
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                            [] ≤
                                          Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_tight

/-- info: @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_tight : ∀
  {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
  k₀.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                            have SQ :=
                              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            ∃ verifyM,
                              Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                ∀ (A : Type)
                                  (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q W : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    (∀ (vk : ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                          (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                            (P.bounds.shards + 1))
                                          (adv vk) W) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) (y : Cryptix.CertiFRI.P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G
                                                        (Cryptix.CertiFRI.P3.Wire.encodeKey
                                                          (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬Cryptix.CertiFRI.Exec.Stark.FieldWitness Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                    sys T P.bounds
                                                    (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf
                                                          (output out.1.2).2.2).batch.preamble
                                                    (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.extractBytes k₀ sys
                                                      (569 / 1024) l out.1.1 (output out.1.2).2.2))
                                            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM
                                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                            [] ≤
                                          Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W -/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_of_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_of_tight
