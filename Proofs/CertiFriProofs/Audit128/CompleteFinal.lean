import CertiFriProofs.P3.CompleteFinalProfiles
import CertiFriProofs.P3.CompleteFinalFast

/-!
# Axiom pins for the final completeness theorems

Mechanically pins (`#guard_msgs` on `#print axioms`) the end-to-end completeness theorems whose
hypotheses are the decoded key, runnable checks, the definition of a satisfying witness, the
commitment of the key to the fixed traces and `1 ≤ W ≤ p` (`P3/CompleteFinal.lean`), and their
instances at the production profiles (`P3/CompleteFinalProfiles.lean`,
`P3/CompleteFinalFast.lean`); and the oracle-free checks on the honest bytes they rest on
(`P3/HonestBytesChecks.lean`, `P3/HonestBytesWireBatch.lean`).
-/

namespace CertiFri.Audit128.CompleteFinal

/-- info: 'CertiFri.P3.CompleteFinal.verifyBytesPinned_complete_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.CompleteFinal.verifyBytesPinned_complete_final

/-- info: 'CertiFri.P3.CompleteFinal.verifyBytes_complete_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.CompleteFinal.verifyBytes_complete_final

/-- info: 'CertiFri.P3.CompleteFinal.verifyBytesPinned_complete_final_v6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.CompleteFinal.verifyBytesPinned_complete_final_v6

/-- info: 'CertiFri.P3.CompleteFinal.verifyBytes_complete_final_oneShard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.CompleteFinal.verifyBytes_complete_final_oneShard

/-- info: 'CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced

/-- info: 'CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk

/-- info: 'CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast

/-- info: 'CertiFri.P3.HonestChecks.verifyBytesPinned_complete_end_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.verifyBytesPinned_complete_end_checked

/-- info: 'CertiFri.P3.HonestChecks.verifyBytes_complete_end_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.verifyBytes_complete_end_checked

/-- info: 'CertiFri.P3.HonestChecks.pinnedPreambleChecks_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.pinnedPreambleChecks_honest

/-- info: 'CertiFri.P3.HonestChecks.preambleOk_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.preambleOk_honest

/-- info: 'CertiFri.P3.HonestChecks.statementAdmitted_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.statementAdmitted_honest

/-- info: 'CertiFri.P3.HonestChecks.statementAdmitted_honestU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.statementAdmitted_honestU

/-- info: 'CertiFri.P3.HonestChecks.claimsWireOk_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.claimsWireOk_honest

/-- info: 'CertiFri.P3.HonestChecks.claimsWireOk_honestU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.claimsWireOk_honestU

/-- info: 'CertiFri.P3.HonestChecks.batchClaims_honestBytesBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.batchClaims_honestBytesBatch

/-- info: 'CertiFri.P3.HonestChecks.batchClaims_honestBytesBatchU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.batchClaims_honestBytesBatchU

/-- info: 'CertiFri.P3.HonestChecks.powWitnessesCanonical_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.powWitnessesCanonical_honest

/-- info: 'CertiFri.P3.HonestChecks.powWitnessesCanonical_honestU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.powWitnessesCanonical_honestU

/-- info: 'CertiFri.P3.HonestChecks.grindList_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestChecks.grindList_zero

/-- info: 'CertiFri.P3.HonestWire.wireOk_honestBytesBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestWire.wireOk_honestBytesBatch

/-- info: 'CertiFri.P3.HonestWire.wireOk_honestBytesBatchU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.HonestWire.wireOk_honestBytesBatchU

end CertiFri.Audit128.CompleteFinal

/-! ## Signature locks

The statements of the final theorems, printed in full: a weakened statement changes the output.
Outside any namespace, so that the printed names are fully qualified. -/

/-- info: CertiFri.P3.CompleteFinal.verifyBytesPinned_complete_final : ∀ (P : CertiFri.Stark.Profile) {vkBytes : ByteArray}
  {key : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      decide (sys.fri = P.fri) = true →
        P.zk = false →
          P.stage1Pinning = true →
            CertiFri.Stark.Admissible.fixedOk sys = true →
              CertiFri.Exec.Stark.rankOk sys = true →
                CertiFri.Stark.Admissible.lookupsPlainOk sys = true →
                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                    CertiFri.Exec.Stark.stage2WidthOk 3 sys = true →
                      ∀ (T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks),
                        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
                          ∀ (bw : CertiFri.Exec.Stark.BatchWitness CertiFri.P3.Goldilocks),
                            (bw.shards.size != 0) = true →
                              CertiFri.P3.CompleteFinal.allShardsOk sys bw = true →
                                CertiFri.P3.CompleteFinal.allPcsShapeOk sys bw = true →
                                  CertiFri.P3.HonestRunBound.shardCountOk bw = true →
                                    CertiFri.P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                      CertiFri.P3.HonestChecks.witnessPinnedPreambleChecks P sys bw = true →
                                        P.statementAdmitted sys (CertiFri.P3.HonestChecks.witnessClaims bw)
                                              bw.messages =
                                            true →
                                          CertiFri.P3.HonestWire.honestWireOk sys bw = true →
                                            CertiFri.P3.HonestChecks.claimsWireOkB
                                                  (CertiFri.P3.HonestChecks.witnessClaims bw) =
                                                true →
                                              (∀ h < bw.shards.size,
                                                  CertiFri.Exec.Stark.ZerosHold CertiFri.P3.GoldilocksExt3.starkModel
                                                    sys T (bw.shardAt h)) →
                                                CertiFri.Stark.Model.Balanced
                                                    (CertiFri.Exec.Stark.honestBatchItems
                                                      CertiFri.P3.GoldilocksExt3.starkModel sys T bw) →
                                                  ∀ (W : ℕ),
                                                    1 ≤ W →
                                                      W ≤ CertiFri.P3.Goldilocks.order →
                                                        ∀ (GM : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest),
                                                          (sys.preprocessedCommit =
                                                              if CertiFri.Exec.Stark.fixedCircuits sys = [] then none
                                                              else
                                                                some
                                                                  (CertiFri.Merkle.root
                                                                    (CertiFri.P3.ByteOracle.baseHasherOf
                                                                      CertiFri.P3.DomainSep.v6Batch GM)
                                                                    (CertiFri.Exec.Stark.fixedMatsF
                                                                      CertiFri.P3.GoldilocksExt3.starkModel sys T))) →
                                                            (CertiFri.P3.HonestRunPow.honestRunPowC sys T key bw P
                                                                    (CertiFri.P3.HonestRunPow.candsOf W) GM).QueryBound
                                                                (CertiFri.P3.HonestRunBound.runQueries bw.shards.size +
                                                                  CertiFri.P3.HonestRunPow.powQueries sys bw W
                                                                    P.multiArity) ∧
                                                              CertiFri.Oracle.OracleComp.prob (fun b x => b = false)
                                                                    (CertiFri.P3.HonestRunPow.honestRunPowC sys T key bw
                                                                      P (CertiFri.P3.HonestRunPow.candsOf W) GM)
                                                                    [] ≤
                                                                  CertiFri.P3.HonestRunBound.idealPinned sys T bw +
                                                                      CertiFri.P3.HonestRunPow.powCost sys bw W
                                                                        P.multiArity +
                                                                    CertiFri.P3.HonestRunBound.collisionBound
                                                                      (CertiFri.P3.HonestRunBound.runQueries
                                                                          bw.shards.size +
                                                                        CertiFri.P3.HonestRunPow.powQueries sys bw W
                                                                          P.multiArity) ∧
                                                                ∀
                                                                  (GT :
                                                                    CertiFri.P3.DomainSep.KeyedInput →
                                                                      CertiFri.P3.Digest),
                                                                  CertiFri.Oracle.OracleComp.run GT
                                                                        (CertiFri.P3.HonestRunPow.honestRunPowC sys T
                                                                          key bw P (CertiFri.P3.HonestRunPow.candsOf W)
                                                                          GM) =
                                                                      true →
                                                                    P.verifyBytesPinnedOf
                                                                        (CertiFri.P3.OracleSplit.mix GM GT) vkBytes
                                                                        (CertiFri.P3.Wire.encodeClaims
                                                                          (CertiFri.P3.HonestChecks.witnessClaims bw))
                                                                        (CertiFri.P3.Wire.encodeMessages bw.messages)
                                                                        (CertiFri.P3.Wire.encodeBatchPinned
                                                                          (CertiFri.P3.Complete.honestBytesBatch P
                                                                            (CertiFri.P3.OracleSplit.mix GM GT) key sys
                                                                            T bw fun s b =>
                                                                            CertiFri.P3.PowSearch.grindList
                                                                              (CertiFri.P3.ByteOracle.challengerOf
                                                                                CertiFri.P3.DomainSep.v6Batch
                                                                                (CertiFri.P3.OracleSplit.mix GM GT))
                                                                              (CertiFri.P3.HonestRunPow.candsOf W) 0 s
                                                                              b)) =
                                                                      true -/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyBytesPinned_complete_final

/-- info: CertiFri.P3.CompleteFinal.verifyBytes_complete_final : ∀ (P : CertiFri.Stark.Profile) {vkBytes : ByteArray}
  {key : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      decide (sys.fri = P.fri) = true →
        P.zk = false →
          P.stage1Pinning = false →
            CertiFri.Stark.Admissible.fixedOk sys = true →
              CertiFri.Exec.Stark.rankOk sys = true →
                CertiFri.Stark.Admissible.lookupsPlainOk sys = true →
                  CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                    CertiFri.Exec.Stark.stage2WidthOk 3 sys = true →
                      ∀ (T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks),
                        CertiFri.Exec.Stark.fixedTraceOk sys T = true →
                          ∀ (bw : CertiFri.Exec.Stark.BatchWitness CertiFri.P3.Goldilocks),
                            (bw.shards.size != 0) = true →
                              CertiFri.P3.CompleteFinal.allShardsOk sys bw = true →
                                CertiFri.P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                                  CertiFri.P3.HonestRunBound.shardCountOk bw = true →
                                    CertiFri.P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                      CertiFri.P3.HonestChecks.witnessPreambleChecks P sys bw = true →
                                        P.statementAdmitted sys (CertiFri.P3.HonestChecks.witnessClaims bw)
                                              bw.messages =
                                            true →
                                          CertiFri.P3.HonestWire.honestWireOk sys bw = true →
                                            CertiFri.P3.HonestChecks.claimsWireOkB
                                                  (CertiFri.P3.HonestChecks.witnessClaims bw) =
                                                true →
                                              (∀ h < bw.shards.size,
                                                  CertiFri.Exec.Stark.ZerosHold CertiFri.P3.GoldilocksExt3.starkModel
                                                    sys T (bw.shardAt h)) →
                                                CertiFri.Stark.Model.Balanced
                                                    (CertiFri.Exec.Stark.honestBatchItems
                                                      CertiFri.P3.GoldilocksExt3.starkModel sys T bw) →
                                                  ∀ (W : ℕ),
                                                    1 ≤ W →
                                                      W ≤ CertiFri.P3.Goldilocks.order →
                                                        ∀ (GM : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest),
                                                          (sys.preprocessedCommit =
                                                              if CertiFri.Exec.Stark.fixedCircuits sys = [] then none
                                                              else
                                                                some
                                                                  (CertiFri.Merkle.root
                                                                    (CertiFri.P3.ByteOracle.baseHasherOf
                                                                      CertiFri.P3.DomainSep.v6Batch GM)
                                                                    (CertiFri.Exec.Stark.fixedMatsF
                                                                      CertiFri.P3.GoldilocksExt3.starkModel sys T))) →
                                                            (CertiFri.P3.HonestRunPow.honestRunPowUC sys T key bw P
                                                                    (CertiFri.P3.HonestRunPow.candsOf W) GM).QueryBound
                                                                (CertiFri.P3.HonestRunBound.runQueries bw.shards.size +
                                                                  CertiFri.P3.HonestRunPow.powQueriesU sys bw W
                                                                    P.multiArity) ∧
                                                              CertiFri.Oracle.OracleComp.prob (fun b x => b = false)
                                                                    (CertiFri.P3.HonestRunPow.honestRunPowUC sys T key
                                                                      bw P (CertiFri.P3.HonestRunPow.candsOf W) GM)
                                                                    [] ≤
                                                                  CertiFri.P3.HonestRunBound.idealUnpinned sys T bw +
                                                                      CertiFri.P3.HonestRunPow.powCostU sys bw W
                                                                        P.multiArity +
                                                                    CertiFri.P3.HonestRunBound.collisionBound
                                                                      (CertiFri.P3.HonestRunBound.runQueries
                                                                          bw.shards.size +
                                                                        CertiFri.P3.HonestRunPow.powQueriesU sys bw W
                                                                          P.multiArity) ∧
                                                                ∀
                                                                  (GT :
                                                                    CertiFri.P3.DomainSep.KeyedInput →
                                                                      CertiFri.P3.Digest),
                                                                  CertiFri.Oracle.OracleComp.run GT
                                                                        (CertiFri.P3.HonestRunPow.honestRunPowUC sys T
                                                                          key bw P (CertiFri.P3.HonestRunPow.candsOf W)
                                                                          GM) =
                                                                      true →
                                                                    P.verifyBytesOf (CertiFri.P3.OracleSplit.mix GM GT)
                                                                        vkBytes
                                                                        (CertiFri.P3.Wire.encodeClaims
                                                                          (CertiFri.P3.HonestChecks.witnessClaims bw))
                                                                        (CertiFri.P3.Wire.encodeMessages bw.messages)
                                                                        (CertiFri.P3.Wire.encodeBatch
                                                                          (CertiFri.P3.Complete.honestBytesBatchU P
                                                                            (CertiFri.P3.OracleSplit.mix GM GT) key sys
                                                                            T bw fun s b =>
                                                                            CertiFri.P3.PowSearch.grindList
                                                                              (CertiFri.P3.ByteOracle.challengerOf
                                                                                CertiFri.P3.DomainSep.v6Batch
                                                                                (CertiFri.P3.OracleSplit.mix GM GT))
                                                                              (CertiFri.P3.HonestRunPow.candsOf W) 0 s
                                                                              b)) =
                                                                      true -/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyBytes_complete_final

/-- info: CertiFri.P3.CompleteFinal.verifyBytesPinned_complete_final_v6 : ∀ (B : CertiFri.Stark.BatchBounds) (reject : Bool)
  {vkBytes : ByteArray} {key : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      decide (sys.fri = CertiFri.FriParams.v6Binary) = true →
        CertiFri.Stark.Admissible.fixedOk sys = true →
          CertiFri.Exec.Stark.rankOk sys = true →
            CertiFri.Stark.Admissible.lookupsPlainOk sys = true →
              CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                CertiFri.Exec.Stark.stage2WidthOk 3 sys = true →
                  ∀ (T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks),
                    CertiFri.Exec.Stark.fixedTraceOk sys T = true →
                      ∀ (bw : CertiFri.Exec.Stark.BatchWitness CertiFri.P3.Goldilocks),
                        (bw.shards.size != 0) = true →
                          CertiFri.P3.CompleteFinal.allShardsOk sys bw = true →
                            CertiFri.P3.CompleteFinal.allPcsShapeOk sys bw = true →
                              CertiFri.P3.HonestRunBound.shardCountOk bw = true →
                                CertiFri.P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                  CertiFri.P3.HonestChecks.witnessPinnedPreambleChecks
                                        (CertiFri.P3.CompleteFinal.v6PinnedProfile B reject) sys bw =
                                      true →
                                    CertiFri.Stark.Model.statementOk sys (CertiFri.P3.HonestChecks.witnessClaims bw)
                                          bw.messages =
                                        true →
                                      CertiFri.P3.HonestWire.honestWireOk sys bw = true →
                                        CertiFri.P3.HonestChecks.claimsWireOkB
                                              (CertiFri.P3.HonestChecks.witnessClaims bw) =
                                            true →
                                          (∀ h < bw.shards.size,
                                              CertiFri.Exec.Stark.ZerosHold CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                (bw.shardAt h)) →
                                            CertiFri.Stark.Model.Balanced
                                                (CertiFri.Exec.Stark.honestBatchItems
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T bw) →
                                              ∀ (W : ℕ),
                                                1 ≤ W →
                                                  W ≤ CertiFri.P3.Goldilocks.order →
                                                    ∀ (GM : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest),
                                                      (sys.preprocessedCommit =
                                                          if CertiFri.Exec.Stark.fixedCircuits sys = [] then none
                                                          else
                                                            some
                                                              (CertiFri.Merkle.root
                                                                (CertiFri.P3.ByteOracle.baseHasherOf
                                                                  CertiFri.P3.DomainSep.v6Batch GM)
                                                                (CertiFri.Exec.Stark.fixedMatsF
                                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T))) →
                                                        CertiFri.Oracle.OracleComp.prob (fun b x => b = false)
                                                              (CertiFri.P3.HonestRunPow.honestRunPowC sys T key bw
                                                                (CertiFri.P3.CompleteFinal.v6PinnedProfile B reject)
                                                                (CertiFri.P3.HonestRunPow.candsOf W) GM)
                                                              [] ≤
                                                            CertiFri.P3.HonestRunBound.idealPinned sys T bw +
                                                                ∑ h,
                                                                  (↑(CertiFri.P3.PowProgram.friSamples false
                                                                          CertiFri.FriParams.v6Binary
                                                                          (CertiFri.Exec.Stark.starkShapePinned sys 3
                                                                            (bw.shardAt ↑h).active
                                                                            (bw.shardAt ↑h).logDegrees)) *
                                                                      (3 * CertiFri.P3.HonestRunIdeal.rejE) +
                                                                    CertiFri.P3.PowProgram.powFail W 20) +
                                                              CertiFri.P3.HonestRunBound.collisionBound
                                                                (CertiFri.P3.HonestRunBound.runQueries bw.shards.size +
                                                                  CertiFri.P3.HonestRunPow.powQueries sys bw W false) ∧
                                                          ∀
                                                            (GT :
                                                              CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest),
                                                            CertiFri.Oracle.OracleComp.run GT
                                                                  (CertiFri.P3.HonestRunPow.honestRunPowC sys T key bw
                                                                    (CertiFri.P3.CompleteFinal.v6PinnedProfile B reject)
                                                                    (CertiFri.P3.HonestRunPow.candsOf W) GM) =
                                                                true →
                                                              (CertiFri.P3.CompleteFinal.v6PinnedProfile B
                                                                      reject).verifyBytesPinnedOf
                                                                  (CertiFri.P3.OracleSplit.mix GM GT) vkBytes
                                                                  (CertiFri.P3.Wire.encodeClaims
                                                                    (CertiFri.P3.HonestChecks.witnessClaims bw))
                                                                  (CertiFri.P3.Wire.encodeMessages bw.messages)
                                                                  (CertiFri.P3.Wire.encodeBatchPinned
                                                                    (CertiFri.P3.Complete.honestBytesBatch
                                                                      (CertiFri.P3.CompleteFinal.v6PinnedProfile B
                                                                        reject)
                                                                      (CertiFri.P3.OracleSplit.mix GM GT) key sys T bw
                                                                      fun s b =>
                                                                      CertiFri.P3.PowSearch.grindList
                                                                        (CertiFri.P3.ByteOracle.challengerOf
                                                                          CertiFri.P3.DomainSep.v6Batch
                                                                          (CertiFri.P3.OracleSplit.mix GM GT))
                                                                        (CertiFri.P3.HonestRunPow.candsOf W) 0 s b)) =
                                                                true -/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyBytesPinned_complete_final_v6

/-- info: CertiFri.P3.CompleteFinal.verifyBytes_complete_final_oneShard : ∀ (fri : CertiFri.FriParams) (L : ℕ)
  (B : CertiFri.Stark.BatchBounds) (reject : Bool),
  1 < fri.maxLogArity →
    fri.commitPowBits = 0 →
      ∀ {vkBytes : ByteArray} {key : CertiFri.P3.Wire.Key}
        {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
        CertiFri.P3.Wire.decodeKey vkBytes = some key →
          key.toSystem = some sys →
            decide (sys.fri = fri) = true →
              CertiFri.Stark.Admissible.fixedOk sys = true →
                CertiFri.Exec.Stark.rankOk sys = true →
                  CertiFri.Stark.Admissible.lookupsPlainOk sys = true →
                    CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                      CertiFri.Exec.Stark.stage2WidthOk 3 sys = true →
                        ∀ (T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks),
                          CertiFri.Exec.Stark.fixedTraceOk sys T = true →
                            ∀ (bw : CertiFri.Exec.Stark.BatchWitness CertiFri.P3.Goldilocks),
                              (bw.shards.size != 0) = true →
                                CertiFri.P3.CompleteFinal.allShardsOk sys bw = true →
                                  CertiFri.P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                                    CertiFri.P3.HonestRunBound.shardCountOk bw = true →
                                      CertiFri.P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                        CertiFri.P3.HonestChecks.witnessPreambleChecks
                                              (CertiFri.P3.CompleteFinal.oneShardProfile fri L B reject) sys bw =
                                            true →
                                          CertiFri.Stark.Model.statementOk sys
                                                (CertiFri.P3.HonestChecks.witnessClaims bw) bw.messages =
                                              true →
                                            CertiFri.P3.HonestWire.honestWireOk sys bw = true →
                                              CertiFri.P3.HonestChecks.claimsWireOkB
                                                    (CertiFri.P3.HonestChecks.witnessClaims bw) =
                                                  true →
                                                (∀ h < bw.shards.size,
                                                    CertiFri.Exec.Stark.ZerosHold CertiFri.P3.GoldilocksExt3.starkModel
                                                      sys T (bw.shardAt h)) →
                                                  CertiFri.Stark.Model.Balanced
                                                      (CertiFri.Exec.Stark.honestBatchItems
                                                        CertiFri.P3.GoldilocksExt3.starkModel sys T bw) →
                                                    ∀ (W : ℕ),
                                                      1 ≤ W →
                                                        W ≤ CertiFri.P3.Goldilocks.order →
                                                          ∀
                                                            (GM :
                                                              CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest),
                                                            (sys.preprocessedCommit =
                                                                if CertiFri.Exec.Stark.fixedCircuits sys = [] then none
                                                                else
                                                                  some
                                                                    (CertiFri.Merkle.root
                                                                      (CertiFri.P3.ByteOracle.baseHasherOf
                                                                        CertiFri.P3.DomainSep.v6Batch GM)
                                                                      (CertiFri.Exec.Stark.fixedMatsF
                                                                        CertiFri.P3.GoldilocksExt3.starkModel sys T))) →
                                                              bw.shards.size = 1 ∧
                                                                CertiFri.Oracle.OracleComp.prob (fun b x => b = false)
                                                                      (CertiFri.P3.HonestRunPow.honestRunPowUC sys T key
                                                                        bw
                                                                        (CertiFri.P3.CompleteFinal.oneShardProfile fri L
                                                                          B reject)
                                                                        (CertiFri.P3.HonestRunPow.candsOf W) GM)
                                                                      [] ≤
                                                                    CertiFri.P3.HonestRunBound.idealUnpinned sys T bw +
                                                                        (↑(CertiFri.P3.PowProgram.friSamples true fri
                                                                                (CertiFri.Exec.Stark.starkShape sys 3
                                                                                  (bw.shardAt 0).active
                                                                                  (bw.shardAt 0).logDegrees)) *
                                                                            (3 * CertiFri.P3.HonestRunIdeal.rejE) +
                                                                          CertiFri.P3.PowProgram.powFail W
                                                                            fri.queryPowBits) +
                                                                      CertiFri.P3.HonestRunBound.collisionBound
                                                                        (CertiFri.P3.HonestRunBound.runQueries 1 +
                                                                          CertiFri.P3.HonestRunPow.powQueriesU sys bw W
                                                                            true) ∧
                                                                  ∀
                                                                    (GT :
                                                                      CertiFri.P3.DomainSep.KeyedInput →
                                                                        CertiFri.P3.Digest),
                                                                    CertiFri.Oracle.OracleComp.run GT
                                                                          (CertiFri.P3.HonestRunPow.honestRunPowUC sys T
                                                                            key bw
                                                                            (CertiFri.P3.CompleteFinal.oneShardProfile
                                                                              fri L B reject)
                                                                            (CertiFri.P3.HonestRunPow.candsOf W) GM) =
                                                                        true →
                                                                      (CertiFri.P3.CompleteFinal.oneShardProfile fri L B
                                                                              reject).verifyBytesOf
                                                                          (CertiFri.P3.OracleSplit.mix GM GT) vkBytes
                                                                          (CertiFri.P3.Wire.encodeClaims
                                                                            (CertiFri.P3.HonestChecks.witnessClaims bw))
                                                                          (CertiFri.P3.Wire.encodeMessages bw.messages)
                                                                          (CertiFri.P3.Wire.encodeBatch
                                                                            (CertiFri.P3.Complete.honestBytesBatchU
                                                                              (CertiFri.P3.CompleteFinal.oneShardProfile
                                                                                fri L B reject)
                                                                              (CertiFri.P3.OracleSplit.mix GM GT) key
                                                                              sys T bw fun s b =>
                                                                              CertiFri.P3.PowSearch.grindList
                                                                                (CertiFri.P3.ByteOracle.challengerOf
                                                                                  CertiFri.P3.DomainSep.v6Batch
                                                                                  (CertiFri.P3.OracleSplit.mix GM GT))
                                                                                (CertiFri.P3.HonestRunPow.candsOf W) 0 s
                                                                                b)) =
                                                                        true -/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyBytes_complete_final_oneShard

/-- info: CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced : ∀ (B : CertiFri.Stark.BatchBounds) (reject : Bool)
  {vkBytes : ByteArray} {key : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      decide (sys.fri = CertiFri.FriParams.compact400KBBalanced) = true →
        CertiFri.Stark.Admissible.fixedOk sys = true →
          CertiFri.Exec.Stark.rankOk sys = true →
            CertiFri.Stark.Admissible.lookupsPlainOk sys = true →
              CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                CertiFri.Exec.Stark.stage2WidthOk 3 sys = true →
                  ∀ (T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks),
                    CertiFri.Exec.Stark.fixedTraceOk sys T = true →
                      ∀ (bw : CertiFri.Exec.Stark.BatchWitness CertiFri.P3.Goldilocks),
                        (bw.shards.size != 0) = true →
                          CertiFri.P3.CompleteFinal.allShardsOk sys bw = true →
                            CertiFri.P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                              CertiFri.P3.HonestRunBound.shardCountOk bw = true →
                                CertiFri.P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                  CertiFri.P3.HonestChecks.witnessPreambleChecks
                                        (CertiFri.P3.CompleteFinal.ep1BalancedProfile B reject) sys bw =
                                      true →
                                    CertiFri.Stark.Model.statementOk sys (CertiFri.P3.HonestChecks.witnessClaims bw)
                                          bw.messages =
                                        true →
                                      CertiFri.P3.HonestWire.honestWireOk sys bw = true →
                                        CertiFri.P3.HonestChecks.claimsWireOkB
                                              (CertiFri.P3.HonestChecks.witnessClaims bw) =
                                            true →
                                          (∀ h < bw.shards.size,
                                              CertiFri.Exec.Stark.ZerosHold CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                (bw.shardAt h)) →
                                            CertiFri.Stark.Model.Balanced
                                                (CertiFri.Exec.Stark.honestBatchItems
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T bw) →
                                              ∀ (W : ℕ),
                                                1 ≤ W →
                                                  W ≤ CertiFri.P3.Goldilocks.order →
                                                    ∀ (GM : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest),
                                                      (sys.preprocessedCommit =
                                                          if CertiFri.Exec.Stark.fixedCircuits sys = [] then none
                                                          else
                                                            some
                                                              (CertiFri.Merkle.root
                                                                (CertiFri.P3.ByteOracle.baseHasherOf
                                                                  CertiFri.P3.DomainSep.v6Batch GM)
                                                                (CertiFri.Exec.Stark.fixedMatsF
                                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T))) →
                                                        bw.shards.size = 1 ∧
                                                          CertiFri.Oracle.OracleComp.prob (fun b x => b = false)
                                                                (CertiFri.P3.HonestRunPow.honestRunPowUC sys T key bw
                                                                  (CertiFri.P3.CompleteFinal.ep1BalancedProfile B
                                                                    reject)
                                                                  (CertiFri.P3.HonestRunPow.candsOf W) GM)
                                                                [] ≤
                                                              CertiFri.P3.HonestRunBound.idealUnpinned sys T bw +
                                                                  (↑(CertiFri.P3.PowProgram.friSamples true
                                                                          CertiFri.FriParams.compact400KBBalanced
                                                                          (CertiFri.Exec.Stark.starkShape sys 3
                                                                            (bw.shardAt 0).active
                                                                            (bw.shardAt 0).logDegrees)) *
                                                                      (3 * CertiFri.P3.HonestRunIdeal.rejE) +
                                                                    CertiFri.P3.PowProgram.powFail W 28) +
                                                                CertiFri.P3.HonestRunBound.collisionBound
                                                                  (CertiFri.P3.HonestRunBound.runQueries 1 +
                                                                    CertiFri.P3.HonestRunPow.powQueriesU sys bw W
                                                                      true) ∧
                                                            ∀
                                                              (GT :
                                                                CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest),
                                                              CertiFri.Oracle.OracleComp.run GT
                                                                    (CertiFri.P3.HonestRunPow.honestRunPowUC sys T key
                                                                      bw
                                                                      (CertiFri.P3.CompleteFinal.ep1BalancedProfile B
                                                                        reject)
                                                                      (CertiFri.P3.HonestRunPow.candsOf W) GM) =
                                                                  true →
                                                                (CertiFri.P3.CompleteFinal.ep1BalancedProfile B
                                                                        reject).verifyBytesOf
                                                                    (CertiFri.P3.OracleSplit.mix GM GT) vkBytes
                                                                    (CertiFri.P3.Wire.encodeClaims
                                                                      (CertiFri.P3.HonestChecks.witnessClaims bw))
                                                                    (CertiFri.P3.Wire.encodeMessages bw.messages)
                                                                    (CertiFri.P3.Wire.encodeBatch
                                                                      (CertiFri.P3.Complete.honestBytesBatchU
                                                                        (CertiFri.P3.CompleteFinal.ep1BalancedProfile B
                                                                          reject)
                                                                        (CertiFri.P3.OracleSplit.mix GM GT) key sys T bw
                                                                        fun s b =>
                                                                        CertiFri.P3.PowSearch.grindList
                                                                          (CertiFri.P3.ByteOracle.challengerOf
                                                                            CertiFri.P3.DomainSep.v6Batch
                                                                            (CertiFri.P3.OracleSplit.mix GM GT))
                                                                          (CertiFri.P3.HonestRunPow.candsOf W) 0 s b)) =
                                                                  true -/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced

/-- info: CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk : ∀ (B : CertiFri.Stark.BatchBounds) (reject : Bool)
  {vkBytes : ByteArray} {key : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      decide (sys.fri = CertiFri.FriParams.ultraCompact400KBZk) = true →
        CertiFri.Stark.Admissible.fixedOk sys = true →
          CertiFri.Exec.Stark.rankOk sys = true →
            CertiFri.Stark.Admissible.lookupsPlainOk sys = true →
              CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                CertiFri.Exec.Stark.stage2WidthOk 3 sys = true →
                  ∀ (T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks),
                    CertiFri.Exec.Stark.fixedTraceOk sys T = true →
                      ∀ (bw : CertiFri.Exec.Stark.BatchWitness CertiFri.P3.Goldilocks),
                        (bw.shards.size != 0) = true →
                          CertiFri.P3.CompleteFinal.allShardsOk sys bw = true →
                            CertiFri.P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                              CertiFri.P3.HonestRunBound.shardCountOk bw = true →
                                CertiFri.P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                  CertiFri.P3.HonestChecks.witnessPreambleChecks
                                        (CertiFri.P3.CompleteFinal.ep1UltraZkProfile B reject) sys bw =
                                      true →
                                    CertiFri.Stark.Model.statementOk sys (CertiFri.P3.HonestChecks.witnessClaims bw)
                                          bw.messages =
                                        true →
                                      CertiFri.P3.HonestWire.honestWireOk sys bw = true →
                                        CertiFri.P3.HonestChecks.claimsWireOkB
                                              (CertiFri.P3.HonestChecks.witnessClaims bw) =
                                            true →
                                          (∀ h < bw.shards.size,
                                              CertiFri.Exec.Stark.ZerosHold CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                (bw.shardAt h)) →
                                            CertiFri.Stark.Model.Balanced
                                                (CertiFri.Exec.Stark.honestBatchItems
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T bw) →
                                              ∀ (W : ℕ),
                                                1 ≤ W →
                                                  W ≤ CertiFri.P3.Goldilocks.order →
                                                    ∀ (GM : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest),
                                                      (sys.preprocessedCommit =
                                                          if CertiFri.Exec.Stark.fixedCircuits sys = [] then none
                                                          else
                                                            some
                                                              (CertiFri.Merkle.root
                                                                (CertiFri.P3.ByteOracle.baseHasherOf
                                                                  CertiFri.P3.DomainSep.v6Batch GM)
                                                                (CertiFri.Exec.Stark.fixedMatsF
                                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T))) →
                                                        bw.shards.size = 1 ∧
                                                          CertiFri.Oracle.OracleComp.prob (fun b x => b = false)
                                                                (CertiFri.P3.HonestRunPow.honestRunPowUC sys T key bw
                                                                  (CertiFri.P3.CompleteFinal.ep1UltraZkProfile B reject)
                                                                  (CertiFri.P3.HonestRunPow.candsOf W) GM)
                                                                [] ≤
                                                              CertiFri.P3.HonestRunBound.idealUnpinned sys T bw +
                                                                  (↑(CertiFri.P3.PowProgram.friSamples true
                                                                          CertiFri.FriParams.ultraCompact400KBZk
                                                                          (CertiFri.Exec.Stark.starkShape sys 3
                                                                            (bw.shardAt 0).active
                                                                            (bw.shardAt 0).logDegrees)) *
                                                                      (3 * CertiFri.P3.HonestRunIdeal.rejE) +
                                                                    CertiFri.P3.PowProgram.powFail W 30) +
                                                                CertiFri.P3.HonestRunBound.collisionBound
                                                                  (CertiFri.P3.HonestRunBound.runQueries 1 +
                                                                    CertiFri.P3.HonestRunPow.powQueriesU sys bw W
                                                                      true) ∧
                                                            ∀
                                                              (GT :
                                                                CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest),
                                                              CertiFri.Oracle.OracleComp.run GT
                                                                    (CertiFri.P3.HonestRunPow.honestRunPowUC sys T key
                                                                      bw
                                                                      (CertiFri.P3.CompleteFinal.ep1UltraZkProfile B
                                                                        reject)
                                                                      (CertiFri.P3.HonestRunPow.candsOf W) GM) =
                                                                  true →
                                                                (CertiFri.P3.CompleteFinal.ep1UltraZkProfile B
                                                                        reject).verifyBytesOf
                                                                    (CertiFri.P3.OracleSplit.mix GM GT) vkBytes
                                                                    (CertiFri.P3.Wire.encodeClaims
                                                                      (CertiFri.P3.HonestChecks.witnessClaims bw))
                                                                    (CertiFri.P3.Wire.encodeMessages bw.messages)
                                                                    (CertiFri.P3.Wire.encodeBatch
                                                                      (CertiFri.P3.Complete.honestBytesBatchU
                                                                        (CertiFri.P3.CompleteFinal.ep1UltraZkProfile B
                                                                          reject)
                                                                        (CertiFri.P3.OracleSplit.mix GM GT) key sys T bw
                                                                        fun s b =>
                                                                        CertiFri.P3.PowSearch.grindList
                                                                          (CertiFri.P3.ByteOracle.challengerOf
                                                                            CertiFri.P3.DomainSep.v6Batch
                                                                            (CertiFri.P3.OracleSplit.mix GM GT))
                                                                          (CertiFri.P3.HonestRunPow.candsOf W) 0 s b)) =
                                                                  true -/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk

/-- info: CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast : ∀ (B : CertiFri.Stark.BatchBounds) (reject : Bool)
  {vkBytes : ByteArray} {key : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  CertiFri.P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      decide (sys.fri = CertiFri.FriParams.compact400KBFast) = true →
        CertiFri.Stark.Admissible.fixedOk sys = true →
          CertiFri.Exec.Stark.rankOk sys = true →
            CertiFri.Stark.Admissible.lookupsPlainOk sys = true →
              CertiFri.Stark.Admissible.constraintsPlainOk sys = true →
                CertiFri.Exec.Stark.stage2WidthOk 3 sys = true →
                  ∀ (T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks),
                    CertiFri.Exec.Stark.fixedTraceOk sys T = true →
                      ∀ (bw : CertiFri.Exec.Stark.BatchWitness CertiFri.P3.Goldilocks),
                        (bw.shards.size != 0) = true →
                          CertiFri.P3.CompleteFinal.allShardsOk sys bw = true →
                            CertiFri.P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                              CertiFri.P3.HonestRunBound.shardCountOk bw = true →
                                CertiFri.P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                  CertiFri.P3.HonestChecks.witnessPreambleChecks
                                        (CertiFri.P3.CompleteFinal.ep1FastProfile B reject) sys bw =
                                      true →
                                    CertiFri.Stark.Model.statementOk sys (CertiFri.P3.HonestChecks.witnessClaims bw)
                                          bw.messages =
                                        true →
                                      CertiFri.P3.HonestWire.honestWireOk sys bw = true →
                                        CertiFri.P3.HonestChecks.claimsWireOkB
                                              (CertiFri.P3.HonestChecks.witnessClaims bw) =
                                            true →
                                          (∀ h < bw.shards.size,
                                              CertiFri.Exec.Stark.ZerosHold CertiFri.P3.GoldilocksExt3.starkModel sys T
                                                (bw.shardAt h)) →
                                            CertiFri.Stark.Model.Balanced
                                                (CertiFri.Exec.Stark.honestBatchItems
                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T bw) →
                                              ∀ (W : ℕ),
                                                1 ≤ W →
                                                  W ≤ CertiFri.P3.Goldilocks.order →
                                                    ∀ (GM : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest),
                                                      (sys.preprocessedCommit =
                                                          if CertiFri.Exec.Stark.fixedCircuits sys = [] then none
                                                          else
                                                            some
                                                              (CertiFri.Merkle.root
                                                                (CertiFri.P3.ByteOracle.baseHasherOf
                                                                  CertiFri.P3.DomainSep.v6Batch GM)
                                                                (CertiFri.Exec.Stark.fixedMatsF
                                                                  CertiFri.P3.GoldilocksExt3.starkModel sys T))) →
                                                        bw.shards.size = 1 ∧
                                                          CertiFri.Oracle.OracleComp.prob (fun b x => b = false)
                                                                (CertiFri.P3.HonestRunPow.honestRunPowUC sys T key bw
                                                                  (CertiFri.P3.CompleteFinal.ep1FastProfile B reject)
                                                                  (CertiFri.P3.HonestRunPow.candsOf W) GM)
                                                                [] ≤
                                                              CertiFri.P3.HonestRunBound.idealUnpinned sys T bw +
                                                                  (↑(CertiFri.P3.PowProgram.friSamples true
                                                                          CertiFri.FriParams.compact400KBFast
                                                                          (CertiFri.Exec.Stark.starkShape sys 3
                                                                            (bw.shardAt 0).active
                                                                            (bw.shardAt 0).logDegrees)) *
                                                                      (3 * CertiFri.P3.HonestRunIdeal.rejE) +
                                                                    CertiFri.P3.PowProgram.powFail W 24) +
                                                                CertiFri.P3.HonestRunBound.collisionBound
                                                                  (CertiFri.P3.HonestRunBound.runQueries 1 +
                                                                    CertiFri.P3.HonestRunPow.powQueriesU sys bw W
                                                                      true) ∧
                                                            ∀
                                                              (GT :
                                                                CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest),
                                                              CertiFri.Oracle.OracleComp.run GT
                                                                    (CertiFri.P3.HonestRunPow.honestRunPowUC sys T key
                                                                      bw
                                                                      (CertiFri.P3.CompleteFinal.ep1FastProfile B
                                                                        reject)
                                                                      (CertiFri.P3.HonestRunPow.candsOf W) GM) =
                                                                  true →
                                                                (CertiFri.P3.CompleteFinal.ep1FastProfile B
                                                                        reject).verifyBytesOf
                                                                    (CertiFri.P3.OracleSplit.mix GM GT) vkBytes
                                                                    (CertiFri.P3.Wire.encodeClaims
                                                                      (CertiFri.P3.HonestChecks.witnessClaims bw))
                                                                    (CertiFri.P3.Wire.encodeMessages bw.messages)
                                                                    (CertiFri.P3.Wire.encodeBatch
                                                                      (CertiFri.P3.Complete.honestBytesBatchU
                                                                        (CertiFri.P3.CompleteFinal.ep1FastProfile B
                                                                          reject)
                                                                        (CertiFri.P3.OracleSplit.mix GM GT) key sys T bw
                                                                        fun s b =>
                                                                        CertiFri.P3.PowSearch.grindList
                                                                          (CertiFri.P3.ByteOracle.challengerOf
                                                                            CertiFri.P3.DomainSep.v6Batch
                                                                            (CertiFri.P3.OracleSplit.mix GM GT))
                                                                          (CertiFri.P3.HonestRunPow.candsOf W) 0 s b)) =
                                                                  true -/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast
