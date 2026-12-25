import CryptixProofs.CertiFRI.P3.CompleteFinalProfiles
import CryptixProofs.CertiFRI.P3.CompleteFinalFast

/-!
# Axiom pins for the final completeness theorems

Mechanically pins (`#guard_msgs` on `#print axioms`) the end-to-end completeness theorems whose
hypotheses are the decoded key, runnable checks, the definition of a satisfying witness, the
commitment of the key to the fixed traces and `1 ≤ W ≤ p` (`P3/CompleteFinal.lean`), and their
instances at the production profiles (`P3/CompleteFinalProfiles.lean`,
`P3/CompleteFinalFast.lean`); and the oracle-free checks on the honest bytes they rest on
(`P3/HonestBytesChecks.lean`, `P3/HonestBytesWireBatch.lean`).
-/

namespace Cryptix.CertiFRI.Audit128.CompleteFinal

/--
info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyBytesPinned_complete_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyBytesPinned_complete_final

/--
info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final

/-- info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyBytesPinned_complete_final_v6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyBytesPinned_complete_final_v6

/-- info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_oneShard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_oneShard

/-- info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced

/-- info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk

/-- info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast

/-- info: 'Cryptix.CertiFRI.P3.HonestChecks.verifyBytesPinned_complete_end_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestChecks.verifyBytesPinned_complete_end_checked

/--
info: 'Cryptix.CertiFRI.P3.HonestChecks.verifyBytes_complete_end_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestChecks.verifyBytes_complete_end_checked

/--
info: 'Cryptix.CertiFRI.P3.HonestChecks.pinnedPreambleChecks_honest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestChecks.pinnedPreambleChecks_honest

/-- info: 'Cryptix.CertiFRI.P3.HonestChecks.preambleOk_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestChecks.preambleOk_honest

/-- info: 'Cryptix.CertiFRI.P3.HonestChecks.statementAdmitted_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestChecks.statementAdmitted_honest

/-- info: 'Cryptix.CertiFRI.P3.HonestChecks.statementAdmitted_honestU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestChecks.statementAdmitted_honestU

/-- info: 'Cryptix.CertiFRI.P3.HonestChecks.claimsWireOk_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestChecks.claimsWireOk_honest

/-- info: 'Cryptix.CertiFRI.P3.HonestChecks.claimsWireOk_honestU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestChecks.claimsWireOk_honestU

/--
info: 'Cryptix.CertiFRI.P3.HonestChecks.batchClaims_honestBytesBatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestChecks.batchClaims_honestBytesBatch

/--
info: 'Cryptix.CertiFRI.P3.HonestChecks.batchClaims_honestBytesBatchU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestChecks.batchClaims_honestBytesBatchU

/--
info: 'Cryptix.CertiFRI.P3.HonestChecks.powWitnessesCanonical_honest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestChecks.powWitnessesCanonical_honest

/--
info: 'Cryptix.CertiFRI.P3.HonestChecks.powWitnessesCanonical_honestU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestChecks.powWitnessesCanonical_honestU

/-- info: 'Cryptix.CertiFRI.P3.HonestChecks.grindList_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestChecks.grindList_zero

/-- info: 'Cryptix.CertiFRI.P3.HonestWire.wireOk_honestBytesBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestWire.wireOk_honestBytesBatch

/-- info: 'Cryptix.CertiFRI.P3.HonestWire.wireOk_honestBytesBatchU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.HonestWire.wireOk_honestBytesBatchU

end Cryptix.CertiFRI.Audit128.CompleteFinal

/-! ## Signature locks

The statements of the final theorems, printed in full: a weakened statement changes the output.
Outside any namespace, so that the printed names are fully qualified. -/

/--
info: Cryptix.CertiFRI.P3.CompleteFinal.verifyBytesPinned_complete_final : ∀ (P : Cryptix.CertiFRI.Stark.Profile)
  {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      decide (sys.fri = P.fri) = true →
        P.zk = false →
          P.stage1Pinning = true →
            Cryptix.CertiFRI.Stark.Admissible.fixedOk sys = true →
              Cryptix.CertiFRI.Exec.Stark.rankOk sys = true →
                Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                    Cryptix.CertiFRI.Exec.Stark.stage2WidthOk 3 sys = true →
                      ∀ (T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks),
                        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
                          ∀ (bw : Cryptix.CertiFRI.Exec.Stark.BatchWitness Cryptix.CertiFRI.P3.Goldilocks),
                            (bw.shards.size != 0) = true →
                              Cryptix.CertiFRI.P3.CompleteFinal.allShardsOk sys bw = true →
                                Cryptix.CertiFRI.P3.CompleteFinal.allPcsShapeOk sys bw = true →
                                  Cryptix.CertiFRI.P3.HonestRunBound.shardCountOk bw = true →
                                    Cryptix.CertiFRI.P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                      Cryptix.CertiFRI.P3.HonestChecks.witnessPinnedPreambleChecks P sys bw = true →
                                        P.statementAdmitted sys (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw)
                                              bw.messages =
                                            true →
                                          Cryptix.CertiFRI.P3.HonestWire.honestWireOk sys bw = true →
                                            Cryptix.CertiFRI.P3.HonestChecks.claimsWireOkB
                                                  (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw) =
                                                true →
                                              (∀ h < bw.shards.size,
                                                  Cryptix.CertiFRI.Exec.Stark.ZerosHold
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                    (bw.shardAt h)) →
                                                Cryptix.CertiFRI.Stark.Model.Balanced
                                                    (Cryptix.CertiFRI.Exec.Stark.honestBatchItems
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T bw) →
                                                  ∀ (W : ℕ),
                                                    1 ≤ W →
                                                      W ≤ Cryptix.CertiFRI.P3.Goldilocks.order →
                                                        ∀
                                                          (GM :
                                                            Cryptix.CertiFRI.P3.DomainSep.KeyedInput →
                                                              Cryptix.CertiFRI.P3.Digest),
                                                          (sys.preprocessedCommit =
                                                              if Cryptix.CertiFRI.Exec.Stark.fixedCircuits sys = [] then
                                                                none
                                                              else
                                                                some
                                                                  (Cryptix.CertiFRI.Merkle.root
                                                                    (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf
                                                                      Cryptix.CertiFRI.P3.DomainSep.v6Batch GM)
                                                                    (Cryptix.CertiFRI.Exec.Stark.fixedMatsF
                                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                                      T))) →
                                                            (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowC sys T key bw
                                                                    P (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W)
                                                                    GM).QueryBound
                                                                (Cryptix.CertiFRI.P3.HonestRunBound.runQueries
                                                                    bw.shards.size +
                                                                  Cryptix.CertiFRI.P3.HonestRunPow.powQueries sys bw W
                                                                    P.multiArity) ∧
                                                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                                    (fun b x => b = false)
                                                                    (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowC sys
                                                                      T key bw P
                                                                      (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) GM)
                                                                    [] ≤
                                                                  Cryptix.CertiFRI.P3.HonestRunBound.idealPinned sys T
                                                                        bw +
                                                                      Cryptix.CertiFRI.P3.HonestRunPow.powCost sys bw W
                                                                        P.multiArity +
                                                                    Cryptix.CertiFRI.P3.HonestRunBound.collisionBound
                                                                      (Cryptix.CertiFRI.P3.HonestRunBound.runQueries
                                                                          bw.shards.size +
                                                                        Cryptix.CertiFRI.P3.HonestRunPow.powQueries sys
                                                                          bw W P.multiArity) ∧
                                                                ∀
                                                                  (GT :
                                                                    Cryptix.CertiFRI.P3.DomainSep.KeyedInput →
                                                                      Cryptix.CertiFRI.P3.Digest),
                                                                  Cryptix.CertiFRI.Oracle.OracleComp.run GT
                                                                        (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowC
                                                                          sys T key bw P
                                                                          (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W)
                                                                          GM) =
                                                                      true →
                                                                    P.verifyBytesPinnedOf
                                                                        (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT)
                                                                        vkBytes
                                                                        (Cryptix.CertiFRI.P3.Wire.encodeClaims
                                                                          (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims
                                                                            bw))
                                                                        (Cryptix.CertiFRI.P3.Wire.encodeMessages
                                                                          bw.messages)
                                                                        (Cryptix.CertiFRI.P3.Wire.encodeBatchPinned
                                                                          (Cryptix.CertiFRI.P3.Complete.honestBytesBatch
                                                                            P
                                                                            (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT)
                                                                            key sys T bw fun s b =>
                                                                            Cryptix.CertiFRI.P3.PowSearch.grindList
                                                                              (Cryptix.CertiFRI.P3.ByteOracle.challengerOf
                                                                                Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                                                                (Cryptix.CertiFRI.P3.OracleSplit.mix GM
                                                                                  GT))
                                                                              (Cryptix.CertiFRI.P3.HonestRunPow.candsOf
                                                                                W)
                                                                              0 s b)) =
                                                                      true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyBytesPinned_complete_final

/--
info: Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final : ∀ (P : Cryptix.CertiFRI.Stark.Profile)
  {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      decide (sys.fri = P.fri) = true →
        P.zk = false →
          P.stage1Pinning = false →
            Cryptix.CertiFRI.Stark.Admissible.fixedOk sys = true →
              Cryptix.CertiFRI.Exec.Stark.rankOk sys = true →
                Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                    Cryptix.CertiFRI.Exec.Stark.stage2WidthOk 3 sys = true →
                      ∀ (T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks),
                        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
                          ∀ (bw : Cryptix.CertiFRI.Exec.Stark.BatchWitness Cryptix.CertiFRI.P3.Goldilocks),
                            (bw.shards.size != 0) = true →
                              Cryptix.CertiFRI.P3.CompleteFinal.allShardsOk sys bw = true →
                                Cryptix.CertiFRI.P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                                  Cryptix.CertiFRI.P3.HonestRunBound.shardCountOk bw = true →
                                    Cryptix.CertiFRI.P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                      Cryptix.CertiFRI.P3.HonestChecks.witnessPreambleChecks P sys bw = true →
                                        P.statementAdmitted sys (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw)
                                              bw.messages =
                                            true →
                                          Cryptix.CertiFRI.P3.HonestWire.honestWireOk sys bw = true →
                                            Cryptix.CertiFRI.P3.HonestChecks.claimsWireOkB
                                                  (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw) =
                                                true →
                                              (∀ h < bw.shards.size,
                                                  Cryptix.CertiFRI.Exec.Stark.ZerosHold
                                                    Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                    (bw.shardAt h)) →
                                                Cryptix.CertiFRI.Stark.Model.Balanced
                                                    (Cryptix.CertiFRI.Exec.Stark.honestBatchItems
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T bw) →
                                                  ∀ (W : ℕ),
                                                    1 ≤ W →
                                                      W ≤ Cryptix.CertiFRI.P3.Goldilocks.order →
                                                        ∀
                                                          (GM :
                                                            Cryptix.CertiFRI.P3.DomainSep.KeyedInput →
                                                              Cryptix.CertiFRI.P3.Digest),
                                                          (sys.preprocessedCommit =
                                                              if Cryptix.CertiFRI.Exec.Stark.fixedCircuits sys = [] then
                                                                none
                                                              else
                                                                some
                                                                  (Cryptix.CertiFRI.Merkle.root
                                                                    (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf
                                                                      Cryptix.CertiFRI.P3.DomainSep.v6Batch GM)
                                                                    (Cryptix.CertiFRI.Exec.Stark.fixedMatsF
                                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                                      T))) →
                                                            (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowUC sys T key
                                                                    bw P (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W)
                                                                    GM).QueryBound
                                                                (Cryptix.CertiFRI.P3.HonestRunBound.runQueries
                                                                    bw.shards.size +
                                                                  Cryptix.CertiFRI.P3.HonestRunPow.powQueriesU sys bw W
                                                                    P.multiArity) ∧
                                                              Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                                    (fun b x => b = false)
                                                                    (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowUC sys
                                                                      T key bw P
                                                                      (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) GM)
                                                                    [] ≤
                                                                  Cryptix.CertiFRI.P3.HonestRunBound.idealUnpinned sys T
                                                                        bw +
                                                                      Cryptix.CertiFRI.P3.HonestRunPow.powCostU sys bw W
                                                                        P.multiArity +
                                                                    Cryptix.CertiFRI.P3.HonestRunBound.collisionBound
                                                                      (Cryptix.CertiFRI.P3.HonestRunBound.runQueries
                                                                          bw.shards.size +
                                                                        Cryptix.CertiFRI.P3.HonestRunPow.powQueriesU sys
                                                                          bw W P.multiArity) ∧
                                                                ∀
                                                                  (GT :
                                                                    Cryptix.CertiFRI.P3.DomainSep.KeyedInput →
                                                                      Cryptix.CertiFRI.P3.Digest),
                                                                  Cryptix.CertiFRI.Oracle.OracleComp.run GT
                                                                        (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowUC
                                                                          sys T key bw P
                                                                          (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W)
                                                                          GM) =
                                                                      true →
                                                                    P.verifyBytesOf
                                                                        (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT)
                                                                        vkBytes
                                                                        (Cryptix.CertiFRI.P3.Wire.encodeClaims
                                                                          (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims
                                                                            bw))
                                                                        (Cryptix.CertiFRI.P3.Wire.encodeMessages
                                                                          bw.messages)
                                                                        (Cryptix.CertiFRI.P3.Wire.encodeBatch
                                                                          (Cryptix.CertiFRI.P3.Complete.honestBytesBatchU
                                                                            P
                                                                            (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT)
                                                                            key sys T bw fun s b =>
                                                                            Cryptix.CertiFRI.P3.PowSearch.grindList
                                                                              (Cryptix.CertiFRI.P3.ByteOracle.challengerOf
                                                                                Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                                                                (Cryptix.CertiFRI.P3.OracleSplit.mix GM
                                                                                  GT))
                                                                              (Cryptix.CertiFRI.P3.HonestRunPow.candsOf
                                                                                W)
                                                                              0 s b)) =
                                                                      true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final

/--
info: Cryptix.CertiFRI.P3.CompleteFinal.verifyBytesPinned_complete_final_v6 : ∀ (B : Cryptix.CertiFRI.Stark.BatchBounds)
  (reject : Bool) {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      decide (sys.fri = Cryptix.CertiFRI.FriParams.v6Binary) = true →
        Cryptix.CertiFRI.Stark.Admissible.fixedOk sys = true →
          Cryptix.CertiFRI.Exec.Stark.rankOk sys = true →
            Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk sys = true →
              Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                Cryptix.CertiFRI.Exec.Stark.stage2WidthOk 3 sys = true →
                  ∀ (T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks),
                    Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
                      ∀ (bw : Cryptix.CertiFRI.Exec.Stark.BatchWitness Cryptix.CertiFRI.P3.Goldilocks),
                        (bw.shards.size != 0) = true →
                          Cryptix.CertiFRI.P3.CompleteFinal.allShardsOk sys bw = true →
                            Cryptix.CertiFRI.P3.CompleteFinal.allPcsShapeOk sys bw = true →
                              Cryptix.CertiFRI.P3.HonestRunBound.shardCountOk bw = true →
                                Cryptix.CertiFRI.P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                  Cryptix.CertiFRI.P3.HonestChecks.witnessPinnedPreambleChecks
                                        (Cryptix.CertiFRI.P3.CompleteFinal.v6PinnedProfile B reject) sys bw =
                                      true →
                                    Cryptix.CertiFRI.Stark.Model.statementOk sys
                                          (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw) bw.messages =
                                        true →
                                      Cryptix.CertiFRI.P3.HonestWire.honestWireOk sys bw = true →
                                        Cryptix.CertiFRI.P3.HonestChecks.claimsWireOkB
                                              (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw) =
                                            true →
                                          (∀ h < bw.shards.size,
                                              Cryptix.CertiFRI.Exec.Stark.ZerosHold
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                            Cryptix.CertiFRI.Stark.Model.Balanced
                                                (Cryptix.CertiFRI.Exec.Stark.honestBatchItems
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T bw) →
                                              ∀ (W : ℕ),
                                                1 ≤ W →
                                                  W ≤ Cryptix.CertiFRI.P3.Goldilocks.order →
                                                    ∀
                                                      (GM :
                                                        Cryptix.CertiFRI.P3.DomainSep.KeyedInput →
                                                          Cryptix.CertiFRI.P3.Digest),
                                                      (sys.preprocessedCommit =
                                                          if Cryptix.CertiFRI.Exec.Stark.fixedCircuits sys = [] then
                                                            none
                                                          else
                                                            some
                                                              (Cryptix.CertiFRI.Merkle.root
                                                                (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf
                                                                  Cryptix.CertiFRI.P3.DomainSep.v6Batch GM)
                                                                (Cryptix.CertiFRI.Exec.Stark.fixedMatsF
                                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                                  T))) →
                                                        Cryptix.CertiFRI.Oracle.OracleComp.prob (fun b x => b = false)
                                                              (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowC sys T key
                                                                bw
                                                                (Cryptix.CertiFRI.P3.CompleteFinal.v6PinnedProfile B
                                                                  reject)
                                                                (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) GM)
                                                              [] ≤
                                                            Cryptix.CertiFRI.P3.HonestRunBound.idealPinned sys T bw +
                                                                ∑ h,
                                                                  (↑(Cryptix.CertiFRI.P3.PowProgram.friSamples false
                                                                          Cryptix.CertiFRI.FriParams.v6Binary
                                                                          (Cryptix.CertiFRI.Exec.Stark.starkShapePinned
                                                                            sys 3 (bw.shardAt ↑h).active
                                                                            (bw.shardAt ↑h).logDegrees)) *
                                                                      (3 * Cryptix.CertiFRI.P3.HonestRunIdeal.rejE) +
                                                                    Cryptix.CertiFRI.P3.PowProgram.powFail W 20) +
                                                              Cryptix.CertiFRI.P3.HonestRunBound.collisionBound
                                                                (Cryptix.CertiFRI.P3.HonestRunBound.runQueries
                                                                    bw.shards.size +
                                                                  Cryptix.CertiFRI.P3.HonestRunPow.powQueries sys bw W
                                                                    false) ∧
                                                          ∀
                                                            (GT :
                                                              Cryptix.CertiFRI.P3.DomainSep.KeyedInput →
                                                                Cryptix.CertiFRI.P3.Digest),
                                                            Cryptix.CertiFRI.Oracle.OracleComp.run GT
                                                                  (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowC sys T
                                                                    key bw
                                                                    (Cryptix.CertiFRI.P3.CompleteFinal.v6PinnedProfile B
                                                                      reject)
                                                                    (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) GM) =
                                                                true →
                                                              (Cryptix.CertiFRI.P3.CompleteFinal.v6PinnedProfile B
                                                                      reject).verifyBytesPinnedOf
                                                                  (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT) vkBytes
                                                                  (Cryptix.CertiFRI.P3.Wire.encodeClaims
                                                                    (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw))
                                                                  (Cryptix.CertiFRI.P3.Wire.encodeMessages bw.messages)
                                                                  (Cryptix.CertiFRI.P3.Wire.encodeBatchPinned
                                                                    (Cryptix.CertiFRI.P3.Complete.honestBytesBatch
                                                                      (Cryptix.CertiFRI.P3.CompleteFinal.v6PinnedProfile
                                                                        B reject)
                                                                      (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT) key
                                                                      sys T bw fun s b =>
                                                                      Cryptix.CertiFRI.P3.PowSearch.grindList
                                                                        (Cryptix.CertiFRI.P3.ByteOracle.challengerOf
                                                                          Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                                                          (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT))
                                                                        (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) 0 s
                                                                        b)) =
                                                                true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyBytesPinned_complete_final_v6

/--
info: Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_oneShard : ∀ (fri : Cryptix.CertiFRI.FriParams) (L : ℕ)
  (B : Cryptix.CertiFRI.Stark.BatchBounds) (reject : Bool),
  1 < fri.maxLogArity →
    fri.commitPowBits = 0 →
      ∀ {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key}
        {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
        Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
          key.toSystem = some sys →
            decide (sys.fri = fri) = true →
              Cryptix.CertiFRI.Stark.Admissible.fixedOk sys = true →
                Cryptix.CertiFRI.Exec.Stark.rankOk sys = true →
                  Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk sys = true →
                    Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                      Cryptix.CertiFRI.Exec.Stark.stage2WidthOk 3 sys = true →
                        ∀ (T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks),
                          Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
                            ∀ (bw : Cryptix.CertiFRI.Exec.Stark.BatchWitness Cryptix.CertiFRI.P3.Goldilocks),
                              (bw.shards.size != 0) = true →
                                Cryptix.CertiFRI.P3.CompleteFinal.allShardsOk sys bw = true →
                                  Cryptix.CertiFRI.P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                                    Cryptix.CertiFRI.P3.HonestRunBound.shardCountOk bw = true →
                                      Cryptix.CertiFRI.P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                        Cryptix.CertiFRI.P3.HonestChecks.witnessPreambleChecks
                                              (Cryptix.CertiFRI.P3.CompleteFinal.oneShardProfile fri L B reject) sys
                                              bw =
                                            true →
                                          Cryptix.CertiFRI.Stark.Model.statementOk sys
                                                (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw) bw.messages =
                                              true →
                                            Cryptix.CertiFRI.P3.HonestWire.honestWireOk sys bw = true →
                                              Cryptix.CertiFRI.P3.HonestChecks.claimsWireOkB
                                                    (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw) =
                                                  true →
                                                (∀ h < bw.shards.size,
                                                    Cryptix.CertiFRI.Exec.Stark.ZerosHold
                                                      Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
                                                      (bw.shardAt h)) →
                                                  Cryptix.CertiFRI.Stark.Model.Balanced
                                                      (Cryptix.CertiFRI.Exec.Stark.honestBatchItems
                                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T bw) →
                                                    ∀ (W : ℕ),
                                                      1 ≤ W →
                                                        W ≤ Cryptix.CertiFRI.P3.Goldilocks.order →
                                                          ∀
                                                            (GM :
                                                              Cryptix.CertiFRI.P3.DomainSep.KeyedInput →
                                                                Cryptix.CertiFRI.P3.Digest),
                                                            (sys.preprocessedCommit =
                                                                if
                                                                    Cryptix.CertiFRI.Exec.Stark.fixedCircuits sys =
                                                                      [] then
                                                                  none
                                                                else
                                                                  some
                                                                    (Cryptix.CertiFRI.Merkle.root
                                                                      (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf
                                                                        Cryptix.CertiFRI.P3.DomainSep.v6Batch GM)
                                                                      (Cryptix.CertiFRI.Exec.Stark.fixedMatsF
                                                                        Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                                        sys T))) →
                                                              bw.shards.size = 1 ∧
                                                                Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                                      (fun b x => b = false)
                                                                      (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowUC
                                                                        sys T key bw
                                                                        (Cryptix.CertiFRI.P3.CompleteFinal.oneShardProfile
                                                                          fri L B reject)
                                                                        (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) GM)
                                                                      [] ≤
                                                                    Cryptix.CertiFRI.P3.HonestRunBound.idealUnpinned sys
                                                                          T bw +
                                                                        (↑(Cryptix.CertiFRI.P3.PowProgram.friSamples
                                                                                true fri
                                                                                (Cryptix.CertiFRI.Exec.Stark.starkShape
                                                                                  sys 3 (bw.shardAt 0).active
                                                                                  (bw.shardAt 0).logDegrees)) *
                                                                            (3 *
                                                                              Cryptix.CertiFRI.P3.HonestRunIdeal.rejE) +
                                                                          Cryptix.CertiFRI.P3.PowProgram.powFail W
                                                                            fri.queryPowBits) +
                                                                      Cryptix.CertiFRI.P3.HonestRunBound.collisionBound
                                                                        (Cryptix.CertiFRI.P3.HonestRunBound.runQueries
                                                                            1 +
                                                                          Cryptix.CertiFRI.P3.HonestRunPow.powQueriesU
                                                                            sys bw W true) ∧
                                                                  ∀
                                                                    (GT :
                                                                      Cryptix.CertiFRI.P3.DomainSep.KeyedInput →
                                                                        Cryptix.CertiFRI.P3.Digest),
                                                                    Cryptix.CertiFRI.Oracle.OracleComp.run GT
                                                                          (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowUC
                                                                            sys T key bw
                                                                            (Cryptix.CertiFRI.P3.CompleteFinal.oneShardProfile
                                                                              fri L B reject)
                                                                            (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W)
                                                                            GM) =
                                                                        true →
                                                                      (Cryptix.CertiFRI.P3.CompleteFinal.oneShardProfile
                                                                              fri L B reject).verifyBytesOf
                                                                          (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT)
                                                                          vkBytes
                                                                          (Cryptix.CertiFRI.P3.Wire.encodeClaims
                                                                            (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims
                                                                              bw))
                                                                          (Cryptix.CertiFRI.P3.Wire.encodeMessages
                                                                            bw.messages)
                                                                          (Cryptix.CertiFRI.P3.Wire.encodeBatch
                                                                            (Cryptix.CertiFRI.P3.Complete.honestBytesBatchU
                                                                              (Cryptix.CertiFRI.P3.CompleteFinal.oneShardProfile
                                                                                fri L B reject)
                                                                              (Cryptix.CertiFRI.P3.OracleSplit.mix GM
                                                                                GT)
                                                                              key sys T bw fun s b =>
                                                                              Cryptix.CertiFRI.P3.PowSearch.grindList
                                                                                (Cryptix.CertiFRI.P3.ByteOracle.challengerOf
                                                                                  Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                                                                  (Cryptix.CertiFRI.P3.OracleSplit.mix
                                                                                    GM GT))
                                                                                (Cryptix.CertiFRI.P3.HonestRunPow.candsOf
                                                                                  W)
                                                                                0 s b)) =
                                                                        true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_oneShard

/--
info: Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced : ∀ (B : Cryptix.CertiFRI.Stark.BatchBounds)
  (reject : Bool) {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      decide (sys.fri = Cryptix.CertiFRI.FriParams.compact400KBBalanced) = true →
        Cryptix.CertiFRI.Stark.Admissible.fixedOk sys = true →
          Cryptix.CertiFRI.Exec.Stark.rankOk sys = true →
            Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk sys = true →
              Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                Cryptix.CertiFRI.Exec.Stark.stage2WidthOk 3 sys = true →
                  ∀ (T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks),
                    Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
                      ∀ (bw : Cryptix.CertiFRI.Exec.Stark.BatchWitness Cryptix.CertiFRI.P3.Goldilocks),
                        (bw.shards.size != 0) = true →
                          Cryptix.CertiFRI.P3.CompleteFinal.allShardsOk sys bw = true →
                            Cryptix.CertiFRI.P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                              Cryptix.CertiFRI.P3.HonestRunBound.shardCountOk bw = true →
                                Cryptix.CertiFRI.P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                  Cryptix.CertiFRI.P3.HonestChecks.witnessPreambleChecks
                                        (Cryptix.CertiFRI.P3.CompleteFinal.ep1BalancedProfile B reject) sys bw =
                                      true →
                                    Cryptix.CertiFRI.Stark.Model.statementOk sys
                                          (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw) bw.messages =
                                        true →
                                      Cryptix.CertiFRI.P3.HonestWire.honestWireOk sys bw = true →
                                        Cryptix.CertiFRI.P3.HonestChecks.claimsWireOkB
                                              (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw) =
                                            true →
                                          (∀ h < bw.shards.size,
                                              Cryptix.CertiFRI.Exec.Stark.ZerosHold
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                            Cryptix.CertiFRI.Stark.Model.Balanced
                                                (Cryptix.CertiFRI.Exec.Stark.honestBatchItems
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T bw) →
                                              ∀ (W : ℕ),
                                                1 ≤ W →
                                                  W ≤ Cryptix.CertiFRI.P3.Goldilocks.order →
                                                    ∀
                                                      (GM :
                                                        Cryptix.CertiFRI.P3.DomainSep.KeyedInput →
                                                          Cryptix.CertiFRI.P3.Digest),
                                                      (sys.preprocessedCommit =
                                                          if Cryptix.CertiFRI.Exec.Stark.fixedCircuits sys = [] then
                                                            none
                                                          else
                                                            some
                                                              (Cryptix.CertiFRI.Merkle.root
                                                                (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf
                                                                  Cryptix.CertiFRI.P3.DomainSep.v6Batch GM)
                                                                (Cryptix.CertiFRI.Exec.Stark.fixedMatsF
                                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                                  T))) →
                                                        bw.shards.size = 1 ∧
                                                          Cryptix.CertiFRI.Oracle.OracleComp.prob (fun b x => b = false)
                                                                (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowUC sys T
                                                                  key bw
                                                                  (Cryptix.CertiFRI.P3.CompleteFinal.ep1BalancedProfile
                                                                    B reject)
                                                                  (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) GM)
                                                                [] ≤
                                                              Cryptix.CertiFRI.P3.HonestRunBound.idealUnpinned sys T
                                                                    bw +
                                                                  (↑(Cryptix.CertiFRI.P3.PowProgram.friSamples true
                                                                          Cryptix.CertiFRI.FriParams.compact400KBBalanced
                                                                          (Cryptix.CertiFRI.Exec.Stark.starkShape sys 3
                                                                            (bw.shardAt 0).active
                                                                            (bw.shardAt 0).logDegrees)) *
                                                                      (3 * Cryptix.CertiFRI.P3.HonestRunIdeal.rejE) +
                                                                    Cryptix.CertiFRI.P3.PowProgram.powFail W 28) +
                                                                Cryptix.CertiFRI.P3.HonestRunBound.collisionBound
                                                                  (Cryptix.CertiFRI.P3.HonestRunBound.runQueries 1 +
                                                                    Cryptix.CertiFRI.P3.HonestRunPow.powQueriesU sys bw
                                                                      W true) ∧
                                                            ∀
                                                              (GT :
                                                                Cryptix.CertiFRI.P3.DomainSep.KeyedInput →
                                                                  Cryptix.CertiFRI.P3.Digest),
                                                              Cryptix.CertiFRI.Oracle.OracleComp.run GT
                                                                    (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowUC sys
                                                                      T key bw
                                                                      (Cryptix.CertiFRI.P3.CompleteFinal.ep1BalancedProfile
                                                                        B reject)
                                                                      (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) GM) =
                                                                  true →
                                                                (Cryptix.CertiFRI.P3.CompleteFinal.ep1BalancedProfile B
                                                                        reject).verifyBytesOf
                                                                    (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT) vkBytes
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeClaims
                                                                      (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims
                                                                        bw))
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeMessages
                                                                      bw.messages)
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeBatch
                                                                      (Cryptix.CertiFRI.P3.Complete.honestBytesBatchU
                                                                        (Cryptix.CertiFRI.P3.CompleteFinal.ep1BalancedProfile
                                                                          B reject)
                                                                        (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT) key
                                                                        sys T bw fun s b =>
                                                                        Cryptix.CertiFRI.P3.PowSearch.grindList
                                                                          (Cryptix.CertiFRI.P3.ByteOracle.challengerOf
                                                                            Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                                                            (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT))
                                                                          (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) 0
                                                                          s b)) =
                                                                  true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced

/--
info: Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk : ∀ (B : Cryptix.CertiFRI.Stark.BatchBounds)
  (reject : Bool) {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      decide (sys.fri = Cryptix.CertiFRI.FriParams.ultraCompact400KBZk) = true →
        Cryptix.CertiFRI.Stark.Admissible.fixedOk sys = true →
          Cryptix.CertiFRI.Exec.Stark.rankOk sys = true →
            Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk sys = true →
              Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                Cryptix.CertiFRI.Exec.Stark.stage2WidthOk 3 sys = true →
                  ∀ (T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks),
                    Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
                      ∀ (bw : Cryptix.CertiFRI.Exec.Stark.BatchWitness Cryptix.CertiFRI.P3.Goldilocks),
                        (bw.shards.size != 0) = true →
                          Cryptix.CertiFRI.P3.CompleteFinal.allShardsOk sys bw = true →
                            Cryptix.CertiFRI.P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                              Cryptix.CertiFRI.P3.HonestRunBound.shardCountOk bw = true →
                                Cryptix.CertiFRI.P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                  Cryptix.CertiFRI.P3.HonestChecks.witnessPreambleChecks
                                        (Cryptix.CertiFRI.P3.CompleteFinal.ep1UltraZkProfile B reject) sys bw =
                                      true →
                                    Cryptix.CertiFRI.Stark.Model.statementOk sys
                                          (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw) bw.messages =
                                        true →
                                      Cryptix.CertiFRI.P3.HonestWire.honestWireOk sys bw = true →
                                        Cryptix.CertiFRI.P3.HonestChecks.claimsWireOkB
                                              (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw) =
                                            true →
                                          (∀ h < bw.shards.size,
                                              Cryptix.CertiFRI.Exec.Stark.ZerosHold
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                            Cryptix.CertiFRI.Stark.Model.Balanced
                                                (Cryptix.CertiFRI.Exec.Stark.honestBatchItems
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T bw) →
                                              ∀ (W : ℕ),
                                                1 ≤ W →
                                                  W ≤ Cryptix.CertiFRI.P3.Goldilocks.order →
                                                    ∀
                                                      (GM :
                                                        Cryptix.CertiFRI.P3.DomainSep.KeyedInput →
                                                          Cryptix.CertiFRI.P3.Digest),
                                                      (sys.preprocessedCommit =
                                                          if Cryptix.CertiFRI.Exec.Stark.fixedCircuits sys = [] then
                                                            none
                                                          else
                                                            some
                                                              (Cryptix.CertiFRI.Merkle.root
                                                                (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf
                                                                  Cryptix.CertiFRI.P3.DomainSep.v6Batch GM)
                                                                (Cryptix.CertiFRI.Exec.Stark.fixedMatsF
                                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                                  T))) →
                                                        bw.shards.size = 1 ∧
                                                          Cryptix.CertiFRI.Oracle.OracleComp.prob (fun b x => b = false)
                                                                (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowUC sys T
                                                                  key bw
                                                                  (Cryptix.CertiFRI.P3.CompleteFinal.ep1UltraZkProfile B
                                                                    reject)
                                                                  (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) GM)
                                                                [] ≤
                                                              Cryptix.CertiFRI.P3.HonestRunBound.idealUnpinned sys T
                                                                    bw +
                                                                  (↑(Cryptix.CertiFRI.P3.PowProgram.friSamples true
                                                                          Cryptix.CertiFRI.FriParams.ultraCompact400KBZk
                                                                          (Cryptix.CertiFRI.Exec.Stark.starkShape sys 3
                                                                            (bw.shardAt 0).active
                                                                            (bw.shardAt 0).logDegrees)) *
                                                                      (3 * Cryptix.CertiFRI.P3.HonestRunIdeal.rejE) +
                                                                    Cryptix.CertiFRI.P3.PowProgram.powFail W 30) +
                                                                Cryptix.CertiFRI.P3.HonestRunBound.collisionBound
                                                                  (Cryptix.CertiFRI.P3.HonestRunBound.runQueries 1 +
                                                                    Cryptix.CertiFRI.P3.HonestRunPow.powQueriesU sys bw
                                                                      W true) ∧
                                                            ∀
                                                              (GT :
                                                                Cryptix.CertiFRI.P3.DomainSep.KeyedInput →
                                                                  Cryptix.CertiFRI.P3.Digest),
                                                              Cryptix.CertiFRI.Oracle.OracleComp.run GT
                                                                    (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowUC sys
                                                                      T key bw
                                                                      (Cryptix.CertiFRI.P3.CompleteFinal.ep1UltraZkProfile
                                                                        B reject)
                                                                      (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) GM) =
                                                                  true →
                                                                (Cryptix.CertiFRI.P3.CompleteFinal.ep1UltraZkProfile B
                                                                        reject).verifyBytesOf
                                                                    (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT) vkBytes
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeClaims
                                                                      (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims
                                                                        bw))
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeMessages
                                                                      bw.messages)
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeBatch
                                                                      (Cryptix.CertiFRI.P3.Complete.honestBytesBatchU
                                                                        (Cryptix.CertiFRI.P3.CompleteFinal.ep1UltraZkProfile
                                                                          B reject)
                                                                        (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT) key
                                                                        sys T bw fun s b =>
                                                                        Cryptix.CertiFRI.P3.PowSearch.grindList
                                                                          (Cryptix.CertiFRI.P3.ByteOracle.challengerOf
                                                                            Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                                                            (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT))
                                                                          (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) 0
                                                                          s b)) =
                                                                  true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk

/--
info: Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast : ∀ (B : Cryptix.CertiFRI.Stark.BatchBounds)
  (reject : Bool) {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      decide (sys.fri = Cryptix.CertiFRI.FriParams.compact400KBFast) = true →
        Cryptix.CertiFRI.Stark.Admissible.fixedOk sys = true →
          Cryptix.CertiFRI.Exec.Stark.rankOk sys = true →
            Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk sys = true →
              Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true →
                Cryptix.CertiFRI.Exec.Stark.stage2WidthOk 3 sys = true →
                  ∀ (T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks),
                    Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
                      ∀ (bw : Cryptix.CertiFRI.Exec.Stark.BatchWitness Cryptix.CertiFRI.P3.Goldilocks),
                        (bw.shards.size != 0) = true →
                          Cryptix.CertiFRI.P3.CompleteFinal.allShardsOk sys bw = true →
                            Cryptix.CertiFRI.P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                              Cryptix.CertiFRI.P3.HonestRunBound.shardCountOk bw = true →
                                Cryptix.CertiFRI.P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                  Cryptix.CertiFRI.P3.HonestChecks.witnessPreambleChecks
                                        (Cryptix.CertiFRI.P3.CompleteFinal.ep1FastProfile B reject) sys bw =
                                      true →
                                    Cryptix.CertiFRI.Stark.Model.statementOk sys
                                          (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw) bw.messages =
                                        true →
                                      Cryptix.CertiFRI.P3.HonestWire.honestWireOk sys bw = true →
                                        Cryptix.CertiFRI.P3.HonestChecks.claimsWireOkB
                                              (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims bw) =
                                            true →
                                          (∀ h < bw.shards.size,
                                              Cryptix.CertiFRI.Exec.Stark.ZerosHold
                                                Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                            Cryptix.CertiFRI.Stark.Model.Balanced
                                                (Cryptix.CertiFRI.Exec.Stark.honestBatchItems
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T bw) →
                                              ∀ (W : ℕ),
                                                1 ≤ W →
                                                  W ≤ Cryptix.CertiFRI.P3.Goldilocks.order →
                                                    ∀
                                                      (GM :
                                                        Cryptix.CertiFRI.P3.DomainSep.KeyedInput →
                                                          Cryptix.CertiFRI.P3.Digest),
                                                      (sys.preprocessedCommit =
                                                          if Cryptix.CertiFRI.Exec.Stark.fixedCircuits sys = [] then
                                                            none
                                                          else
                                                            some
                                                              (Cryptix.CertiFRI.Merkle.root
                                                                (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf
                                                                  Cryptix.CertiFRI.P3.DomainSep.v6Batch GM)
                                                                (Cryptix.CertiFRI.Exec.Stark.fixedMatsF
                                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys
                                                                  T))) →
                                                        bw.shards.size = 1 ∧
                                                          Cryptix.CertiFRI.Oracle.OracleComp.prob (fun b x => b = false)
                                                                (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowUC sys T
                                                                  key bw
                                                                  (Cryptix.CertiFRI.P3.CompleteFinal.ep1FastProfile B
                                                                    reject)
                                                                  (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) GM)
                                                                [] ≤
                                                              Cryptix.CertiFRI.P3.HonestRunBound.idealUnpinned sys T
                                                                    bw +
                                                                  (↑(Cryptix.CertiFRI.P3.PowProgram.friSamples true
                                                                          Cryptix.CertiFRI.FriParams.compact400KBFast
                                                                          (Cryptix.CertiFRI.Exec.Stark.starkShape sys 3
                                                                            (bw.shardAt 0).active
                                                                            (bw.shardAt 0).logDegrees)) *
                                                                      (3 * Cryptix.CertiFRI.P3.HonestRunIdeal.rejE) +
                                                                    Cryptix.CertiFRI.P3.PowProgram.powFail W 24) +
                                                                Cryptix.CertiFRI.P3.HonestRunBound.collisionBound
                                                                  (Cryptix.CertiFRI.P3.HonestRunBound.runQueries 1 +
                                                                    Cryptix.CertiFRI.P3.HonestRunPow.powQueriesU sys bw
                                                                      W true) ∧
                                                            ∀
                                                              (GT :
                                                                Cryptix.CertiFRI.P3.DomainSep.KeyedInput →
                                                                  Cryptix.CertiFRI.P3.Digest),
                                                              Cryptix.CertiFRI.Oracle.OracleComp.run GT
                                                                    (Cryptix.CertiFRI.P3.HonestRunPow.honestRunPowUC sys
                                                                      T key bw
                                                                      (Cryptix.CertiFRI.P3.CompleteFinal.ep1FastProfile
                                                                        B reject)
                                                                      (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) GM) =
                                                                  true →
                                                                (Cryptix.CertiFRI.P3.CompleteFinal.ep1FastProfile B
                                                                        reject).verifyBytesOf
                                                                    (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT) vkBytes
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeClaims
                                                                      (Cryptix.CertiFRI.P3.HonestChecks.witnessClaims
                                                                        bw))
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeMessages
                                                                      bw.messages)
                                                                    (Cryptix.CertiFRI.P3.Wire.encodeBatch
                                                                      (Cryptix.CertiFRI.P3.Complete.honestBytesBatchU
                                                                        (Cryptix.CertiFRI.P3.CompleteFinal.ep1FastProfile
                                                                          B reject)
                                                                        (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT) key
                                                                        sys T bw fun s b =>
                                                                        Cryptix.CertiFRI.P3.PowSearch.grindList
                                                                          (Cryptix.CertiFRI.P3.ByteOracle.challengerOf
                                                                            Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                                                            (Cryptix.CertiFRI.P3.OracleSplit.mix GM GT))
                                                                          (Cryptix.CertiFRI.P3.HonestRunPow.candsOf W) 0
                                                                          s b)) =
                                                                  true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast
