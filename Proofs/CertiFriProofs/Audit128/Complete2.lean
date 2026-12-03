import CertiFriProofs.P3.CompleteFinalOneShard
import CertiFriProofs.P3.CompleteCompact
import CertiFriProofs.P3.PowFailBound
import CertiFriProofs.Audit128.CompleteWitness

/-!
# Axiom pins and statement locks of the completeness extensions

* One-shard completeness at every profile of one shard, with the profile's own message bound
  (`P3/CompleteFinalOneShard.lean`): `verifyBytes_complete_final_{oneShard,ep1Balanced,ep1UltraZk,
  ep1Fast}_profile`.
* Completeness of the compact verifier read as a batch of one shard (`P3/CompleteCompact.lean`):
  `verifyCompactBytes_complete_final_{oneShard,ep1Balanced,ep1UltraZk,ep1Fast}_profile`, with the
  steps `verifyCompactBytesOf_honest`, `honestBytesBatchU_eq_oneShardBatch`,
  `compactFits_honestCompactU`.
* The compact codec: its round trip on proofs with the lengths of the layout
  (`P3/CompactRoundTrip.lean`, `decodeCompactV6_encodeCompactV6`, `CompactFits`, `RoundFits`), the
  layout of a key in terms of its system and the fit of the honest shard proof
  (`P3/HonestCompact.lean`).
* The failure probability of a proof-of-work search (`P3/PowFailBound.lean`).
* The witness of `Audit128/CompleteWitness.lean` with any number of candidates and with `2 ^ 30`
  candidates, failure probability at most `2 ^ -128` (`complete_of`, `complete_budget`).
-/

namespace CertiFri.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000

/--
info: @P3.CompleteFinal.verifyBytes_complete_final_oneShard_profile : ∀ {P : Stark.Profile},
  P.bounds.shards = 1 →
    P.zk = false →
      P.stage1Pinning = false →
        1 < P.fri.maxLogArity →
          P.fri.commitPowBits = 0 →
            ∀ {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
              P3.Wire.decodeKey vkBytes = some key →
                key.toSystem = some sys →
                  decide (sys.fri = P.fri) = true →
                    Stark.Admissible.fixedOk sys = true →
                      Exec.Stark.rankOk sys = true →
                        Stark.Admissible.lookupsPlainOk sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            Exec.Stark.stage2WidthOk 3 sys = true →
                              ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks),
                                Exec.Stark.fixedTraceOk sys T = true →
                                  ∀ (bw : Exec.Stark.BatchWitness P3.Goldilocks),
                                    (bw.shards.size != 0) = true →
                                      P3.CompleteFinal.allShardsOk sys bw = true →
                                        P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                                          P3.HonestRunBound.shardCountOk bw = true →
                                            P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                              P3.HonestChecks.witnessPreambleChecks P sys bw = true →
                                                P.statementAdmitted sys (P3.HonestChecks.witnessClaims bw) bw.messages =
                                                    true →
                                                  P3.HonestWire.honestWireOk sys bw = true →
                                                    P3.HonestChecks.claimsWireOkB (P3.HonestChecks.witnessClaims bw) =
                                                        true →
                                                      (∀ h < bw.shards.size,
                                                          Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T
                                                            (bw.shardAt h)) →
                                                        Stark.Model.Balanced
                                                            (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel
                                                              sys T bw) →
                                                          ∀ (W : ℕ),
                                                            1 ≤ W →
                                                              W ≤ P3.Goldilocks.order →
                                                                ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
                                                                  (sys.preprocessedCommit =
                                                                      if Exec.Stark.fixedCircuits sys = [] then none
                                                                      else
                                                                        some
                                                                          (Merkle.root
                                                                            (P3.ByteOracle.baseHasherOf
                                                                              P3.DomainSep.v6Batch GM)
                                                                            (Exec.Stark.fixedMatsF
                                                                              P3.GoldilocksExt3.starkModel sys T))) →
                                                                    bw.shards.size = 1 ∧
                                                                      Oracle.OracleComp.prob (fun b x => b = false)
                                                                            (P3.HonestRunPow.honestRunPowUC sys T key bw
                                                                              P (P3.HonestRunPow.candsOf W) GM)
                                                                            [] ≤
                                                                          P3.HonestRunBound.idealUnpinned sys T bw +
                                                                              (↑(P3.PowProgram.friSamples true P.fri
                                                                                      (Exec.Stark.starkShape sys 3
                                                                                        (bw.shardAt 0).active
                                                                                        (bw.shardAt 0).logDegrees)) *
                                                                                  (3 * P3.HonestRunIdeal.rejE) +
                                                                                P3.PowProgram.powFail W
                                                                                  P.fri.queryPowBits) +
                                                                            P3.HonestRunBound.collisionBound
                                                                              (P3.HonestRunBound.runQueries 1 +
                                                                                P3.HonestRunPow.powQueriesU sys bw W
                                                                                  true) ∧
                                                                        ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                                          Oracle.OracleComp.run GT
                                                                                (P3.HonestRunPow.honestRunPowUC sys T
                                                                                  key bw P (P3.HonestRunPow.candsOf W)
                                                                                  GM) =
                                                                              true →
                                                                            P.verifyBytesOf (P3.OracleSplit.mix GM GT)
                                                                                vkBytes
                                                                                (P3.Wire.encodeClaims
                                                                                  (P3.HonestChecks.witnessClaims bw))
                                                                                (P3.Wire.encodeMessages bw.messages)
                                                                                (P3.Wire.encodeBatch
                                                                                  (P3.Complete.honestBytesBatchU P
                                                                                    (P3.OracleSplit.mix GM GT) key sys T
                                                                                    bw fun s b =>
                                                                                    P3.PowSearch.grindList
                                                                                      (P3.ByteOracle.challengerOf
                                                                                        P3.DomainSep.v6Batch
                                                                                        (P3.OracleSplit.mix GM GT))
                                                                                      (P3.HonestRunPow.candsOf W) 0 s
                                                                                      b)) =
                                                                              true
-/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyBytes_complete_final_oneShard_profile

/--
info: 'CertiFri.P3.CompleteFinal.verifyBytes_complete_final_oneShard_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.CompleteFinal.verifyBytes_complete_final_oneShard_profile

/--
info: @P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced_profile : ∀ {P : Stark.Profile},
  P.bounds.shards = 1 →
    P.fri = FriParams.compact400KBBalanced →
      P.zk = false →
        P.stage1Pinning = false →
          ∀ {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
            P3.Wire.decodeKey vkBytes = some key →
              key.toSystem = some sys →
                decide (sys.fri = FriParams.compact400KBBalanced) = true →
                  Stark.Admissible.fixedOk sys = true →
                    Exec.Stark.rankOk sys = true →
                      Stark.Admissible.lookupsPlainOk sys = true →
                        Stark.Admissible.constraintsPlainOk sys = true →
                          Exec.Stark.stage2WidthOk 3 sys = true →
                            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks),
                              Exec.Stark.fixedTraceOk sys T = true →
                                ∀ (bw : Exec.Stark.BatchWitness P3.Goldilocks),
                                  (bw.shards.size != 0) = true →
                                    P3.CompleteFinal.allShardsOk sys bw = true →
                                      P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                                        P3.HonestRunBound.shardCountOk bw = true →
                                          P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                            P3.HonestChecks.witnessPreambleChecks P sys bw = true →
                                              P.statementAdmitted sys (P3.HonestChecks.witnessClaims bw) bw.messages =
                                                  true →
                                                P3.HonestWire.honestWireOk sys bw = true →
                                                  P3.HonestChecks.claimsWireOkB (P3.HonestChecks.witnessClaims bw) =
                                                      true →
                                                    (∀ h < bw.shards.size,
                                                        Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T
                                                          (bw.shardAt h)) →
                                                      Stark.Model.Balanced
                                                          (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys
                                                            T bw) →
                                                        ∀ (W : ℕ),
                                                          1 ≤ W →
                                                            W ≤ P3.Goldilocks.order →
                                                              ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
                                                                (sys.preprocessedCommit =
                                                                    if Exec.Stark.fixedCircuits sys = [] then none
                                                                    else
                                                                      some
                                                                        (Merkle.root
                                                                          (P3.ByteOracle.baseHasherOf
                                                                            P3.DomainSep.v6Batch GM)
                                                                          (Exec.Stark.fixedMatsF
                                                                            P3.GoldilocksExt3.starkModel sys T))) →
                                                                  bw.shards.size = 1 ∧
                                                                    Oracle.OracleComp.prob (fun b x => b = false)
                                                                          (P3.HonestRunPow.honestRunPowUC sys T key bw P
                                                                            (P3.HonestRunPow.candsOf W) GM)
                                                                          [] ≤
                                                                        P3.HonestRunBound.idealUnpinned sys T bw +
                                                                            (↑(P3.PowProgram.friSamples true
                                                                                    FriParams.compact400KBBalanced
                                                                                    (Exec.Stark.starkShape sys 3
                                                                                      (bw.shardAt 0).active
                                                                                      (bw.shardAt 0).logDegrees)) *
                                                                                (3 * P3.HonestRunIdeal.rejE) +
                                                                              P3.PowProgram.powFail W 28) +
                                                                          P3.HonestRunBound.collisionBound
                                                                            (P3.HonestRunBound.runQueries 1 +
                                                                              P3.HonestRunPow.powQueriesU sys bw W
                                                                                true) ∧
                                                                      ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                                        Oracle.OracleComp.run GT
                                                                              (P3.HonestRunPow.honestRunPowUC sys T key
                                                                                bw P (P3.HonestRunPow.candsOf W) GM) =
                                                                            true →
                                                                          P.verifyBytesOf (P3.OracleSplit.mix GM GT)
                                                                              vkBytes
                                                                              (P3.Wire.encodeClaims
                                                                                (P3.HonestChecks.witnessClaims bw))
                                                                              (P3.Wire.encodeMessages bw.messages)
                                                                              (P3.Wire.encodeBatch
                                                                                (P3.Complete.honestBytesBatchU P
                                                                                  (P3.OracleSplit.mix GM GT) key sys T
                                                                                  bw fun s b =>
                                                                                  P3.PowSearch.grindList
                                                                                    (P3.ByteOracle.challengerOf
                                                                                      P3.DomainSep.v6Batch
                                                                                      (P3.OracleSplit.mix GM GT))
                                                                                    (P3.HonestRunPow.candsOf W) 0 s
                                                                                    b)) =
                                                                            true
-/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced_profile

/--
info: 'CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced_profile

/--
info: @P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk_profile : ∀ {P : Stark.Profile},
  P.bounds.shards = 1 →
    P.fri = FriParams.ultraCompact400KBZk →
      P.zk = false →
        P.stage1Pinning = false →
          ∀ {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
            P3.Wire.decodeKey vkBytes = some key →
              key.toSystem = some sys →
                decide (sys.fri = FriParams.ultraCompact400KBZk) = true →
                  Stark.Admissible.fixedOk sys = true →
                    Exec.Stark.rankOk sys = true →
                      Stark.Admissible.lookupsPlainOk sys = true →
                        Stark.Admissible.constraintsPlainOk sys = true →
                          Exec.Stark.stage2WidthOk 3 sys = true →
                            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks),
                              Exec.Stark.fixedTraceOk sys T = true →
                                ∀ (bw : Exec.Stark.BatchWitness P3.Goldilocks),
                                  (bw.shards.size != 0) = true →
                                    P3.CompleteFinal.allShardsOk sys bw = true →
                                      P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                                        P3.HonestRunBound.shardCountOk bw = true →
                                          P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                            P3.HonestChecks.witnessPreambleChecks P sys bw = true →
                                              P.statementAdmitted sys (P3.HonestChecks.witnessClaims bw) bw.messages =
                                                  true →
                                                P3.HonestWire.honestWireOk sys bw = true →
                                                  P3.HonestChecks.claimsWireOkB (P3.HonestChecks.witnessClaims bw) =
                                                      true →
                                                    (∀ h < bw.shards.size,
                                                        Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T
                                                          (bw.shardAt h)) →
                                                      Stark.Model.Balanced
                                                          (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys
                                                            T bw) →
                                                        ∀ (W : ℕ),
                                                          1 ≤ W →
                                                            W ≤ P3.Goldilocks.order →
                                                              ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
                                                                (sys.preprocessedCommit =
                                                                    if Exec.Stark.fixedCircuits sys = [] then none
                                                                    else
                                                                      some
                                                                        (Merkle.root
                                                                          (P3.ByteOracle.baseHasherOf
                                                                            P3.DomainSep.v6Batch GM)
                                                                          (Exec.Stark.fixedMatsF
                                                                            P3.GoldilocksExt3.starkModel sys T))) →
                                                                  bw.shards.size = 1 ∧
                                                                    Oracle.OracleComp.prob (fun b x => b = false)
                                                                          (P3.HonestRunPow.honestRunPowUC sys T key bw P
                                                                            (P3.HonestRunPow.candsOf W) GM)
                                                                          [] ≤
                                                                        P3.HonestRunBound.idealUnpinned sys T bw +
                                                                            (↑(P3.PowProgram.friSamples true
                                                                                    FriParams.ultraCompact400KBZk
                                                                                    (Exec.Stark.starkShape sys 3
                                                                                      (bw.shardAt 0).active
                                                                                      (bw.shardAt 0).logDegrees)) *
                                                                                (3 * P3.HonestRunIdeal.rejE) +
                                                                              P3.PowProgram.powFail W 30) +
                                                                          P3.HonestRunBound.collisionBound
                                                                            (P3.HonestRunBound.runQueries 1 +
                                                                              P3.HonestRunPow.powQueriesU sys bw W
                                                                                true) ∧
                                                                      ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                                        Oracle.OracleComp.run GT
                                                                              (P3.HonestRunPow.honestRunPowUC sys T key
                                                                                bw P (P3.HonestRunPow.candsOf W) GM) =
                                                                            true →
                                                                          P.verifyBytesOf (P3.OracleSplit.mix GM GT)
                                                                              vkBytes
                                                                              (P3.Wire.encodeClaims
                                                                                (P3.HonestChecks.witnessClaims bw))
                                                                              (P3.Wire.encodeMessages bw.messages)
                                                                              (P3.Wire.encodeBatch
                                                                                (P3.Complete.honestBytesBatchU P
                                                                                  (P3.OracleSplit.mix GM GT) key sys T
                                                                                  bw fun s b =>
                                                                                  P3.PowSearch.grindList
                                                                                    (P3.ByteOracle.challengerOf
                                                                                      P3.DomainSep.v6Batch
                                                                                      (P3.OracleSplit.mix GM GT))
                                                                                    (P3.HonestRunPow.candsOf W) 0 s
                                                                                    b)) =
                                                                            true
-/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk_profile

/--
info: 'CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk_profile

/--
info: @P3.CompleteFinal.verifyBytes_complete_final_ep1Fast_profile : ∀ {P : Stark.Profile},
  P.bounds.shards = 1 →
    P.fri = FriParams.compact400KBFast →
      P.zk = false →
        P.stage1Pinning = false →
          ∀ {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
            P3.Wire.decodeKey vkBytes = some key →
              key.toSystem = some sys →
                decide (sys.fri = FriParams.compact400KBFast) = true →
                  Stark.Admissible.fixedOk sys = true →
                    Exec.Stark.rankOk sys = true →
                      Stark.Admissible.lookupsPlainOk sys = true →
                        Stark.Admissible.constraintsPlainOk sys = true →
                          Exec.Stark.stage2WidthOk 3 sys = true →
                            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks),
                              Exec.Stark.fixedTraceOk sys T = true →
                                ∀ (bw : Exec.Stark.BatchWitness P3.Goldilocks),
                                  (bw.shards.size != 0) = true →
                                    P3.CompleteFinal.allShardsOk sys bw = true →
                                      P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                                        P3.HonestRunBound.shardCountOk bw = true →
                                          P3.CompleteFinal.messagesWireOkB bw.messages = true →
                                            P3.HonestChecks.witnessPreambleChecks P sys bw = true →
                                              P.statementAdmitted sys (P3.HonestChecks.witnessClaims bw) bw.messages =
                                                  true →
                                                P3.HonestWire.honestWireOk sys bw = true →
                                                  P3.HonestChecks.claimsWireOkB (P3.HonestChecks.witnessClaims bw) =
                                                      true →
                                                    (∀ h < bw.shards.size,
                                                        Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T
                                                          (bw.shardAt h)) →
                                                      Stark.Model.Balanced
                                                          (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys
                                                            T bw) →
                                                        ∀ (W : ℕ),
                                                          1 ≤ W →
                                                            W ≤ P3.Goldilocks.order →
                                                              ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
                                                                (sys.preprocessedCommit =
                                                                    if Exec.Stark.fixedCircuits sys = [] then none
                                                                    else
                                                                      some
                                                                        (Merkle.root
                                                                          (P3.ByteOracle.baseHasherOf
                                                                            P3.DomainSep.v6Batch GM)
                                                                          (Exec.Stark.fixedMatsF
                                                                            P3.GoldilocksExt3.starkModel sys T))) →
                                                                  bw.shards.size = 1 ∧
                                                                    Oracle.OracleComp.prob (fun b x => b = false)
                                                                          (P3.HonestRunPow.honestRunPowUC sys T key bw P
                                                                            (P3.HonestRunPow.candsOf W) GM)
                                                                          [] ≤
                                                                        P3.HonestRunBound.idealUnpinned sys T bw +
                                                                            (↑(P3.PowProgram.friSamples true
                                                                                    FriParams.compact400KBFast
                                                                                    (Exec.Stark.starkShape sys 3
                                                                                      (bw.shardAt 0).active
                                                                                      (bw.shardAt 0).logDegrees)) *
                                                                                (3 * P3.HonestRunIdeal.rejE) +
                                                                              P3.PowProgram.powFail W 24) +
                                                                          P3.HonestRunBound.collisionBound
                                                                            (P3.HonestRunBound.runQueries 1 +
                                                                              P3.HonestRunPow.powQueriesU sys bw W
                                                                                true) ∧
                                                                      ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                                        Oracle.OracleComp.run GT
                                                                              (P3.HonestRunPow.honestRunPowUC sys T key
                                                                                bw P (P3.HonestRunPow.candsOf W) GM) =
                                                                            true →
                                                                          P.verifyBytesOf (P3.OracleSplit.mix GM GT)
                                                                              vkBytes
                                                                              (P3.Wire.encodeClaims
                                                                                (P3.HonestChecks.witnessClaims bw))
                                                                              (P3.Wire.encodeMessages bw.messages)
                                                                              (P3.Wire.encodeBatch
                                                                                (P3.Complete.honestBytesBatchU P
                                                                                  (P3.OracleSplit.mix GM GT) key sys T
                                                                                  bw fun s b =>
                                                                                  P3.PowSearch.grindList
                                                                                    (P3.ByteOracle.challengerOf
                                                                                      P3.DomainSep.v6Batch
                                                                                      (P3.OracleSplit.mix GM GT))
                                                                                    (P3.HonestRunPow.candsOf W) 0 s
                                                                                    b)) =
                                                                            true
-/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast_profile

/--
info: 'CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast_profile

/--
info: @P3.CompleteFinal.verifyCompactBytes_complete_final_oneShard_profile : ∀ {P : Stark.Profile},
  P.bounds.shards = 1 →
    P.zk = false →
      P.stage1Pinning = false →
        1 < P.fri.maxLogArity →
          P.fri.commitPowBits = 0 →
            ∀ {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
              P3.Wire.decodeKey vkBytes = some key →
                key.toSystem = some sys →
                  decide (sys.fri = P.fri) = true →
                    Stark.Admissible.fixedOk sys = true →
                      Exec.Stark.rankOk sys = true →
                        Stark.Admissible.lookupsPlainOk sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            Exec.Stark.stage2WidthOk 3 sys = true →
                              ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks),
                                Exec.Stark.fixedTraceOk sys T = true →
                                  ∀ (bw : Exec.Stark.BatchWitness P3.Goldilocks),
                                    (bw.shards.size != 0) = true →
                                      P3.CompleteFinal.allShardsOk sys bw = true →
                                        P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                                          P3.CompleteFinal.allCompactOk sys bw = true →
                                            P3.HonestRunBound.shardCountOk bw = true →
                                              bw.messages.isEmpty = true →
                                                P3.HonestChecks.witnessPreambleChecks P sys bw = true →
                                                  P.statementAdmitted sys (P3.HonestChecks.witnessClaims bw)
                                                        bw.messages =
                                                      true →
                                                    P3.HonestWire.honestWireOk sys bw = true →
                                                      P3.HonestChecks.claimsWireOkB (P3.HonestChecks.witnessClaims bw) =
                                                          true →
                                                        (∀ h < bw.shards.size,
                                                            Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T
                                                              (bw.shardAt h)) →
                                                          Stark.Model.Balanced
                                                              (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel
                                                                sys T bw) →
                                                            ∀ (W : ℕ),
                                                              1 ≤ W →
                                                                W ≤ P3.Goldilocks.order →
                                                                  ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
                                                                    (sys.preprocessedCommit =
                                                                        if Exec.Stark.fixedCircuits sys = [] then none
                                                                        else
                                                                          some
                                                                            (Merkle.root
                                                                              (P3.ByteOracle.baseHasherOf
                                                                                P3.DomainSep.v6Batch GM)
                                                                              (Exec.Stark.fixedMatsF
                                                                                P3.GoldilocksExt3.starkModel sys T))) →
                                                                      bw.shards.size = 1 ∧
                                                                        Oracle.OracleComp.prob (fun b x => b = false)
                                                                              (P3.HonestRunPow.honestRunPowUC sys T key
                                                                                bw P (P3.HonestRunPow.candsOf W) GM)
                                                                              [] ≤
                                                                            P3.HonestRunBound.idealUnpinned sys T bw +
                                                                                (↑(P3.PowProgram.friSamples true P.fri
                                                                                        (Exec.Stark.starkShape sys 3
                                                                                          (bw.shardAt 0).active
                                                                                          (bw.shardAt 0).logDegrees)) *
                                                                                    (3 * P3.HonestRunIdeal.rejE) +
                                                                                  P3.PowProgram.powFail W
                                                                                    P.fri.queryPowBits) +
                                                                              P3.HonestRunBound.collisionBound
                                                                                (P3.HonestRunBound.runQueries 1 +
                                                                                  P3.HonestRunPow.powQueriesU sys bw W
                                                                                    true) ∧
                                                                          ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                                            Oracle.OracleComp.run GT
                                                                                  (P3.HonestRunPow.honestRunPowUC sys T
                                                                                    key bw P (P3.HonestRunPow.candsOf W)
                                                                                    GM) =
                                                                                true →
                                                                              P.verifyCompactBytesOf
                                                                                  (P3.OracleSplit.mix GM GT) vkBytes
                                                                                  (P3.Wire.encodeClaims
                                                                                    (P3.HonestChecks.witnessClaims bw))
                                                                                  (P3.Wire.encodeCompactV6
                                                                                    (P3.CompleteFinal.honestCompactU P
                                                                                      (P3.OracleSplit.mix GM GT) key sys
                                                                                      T bw fun s b =>
                                                                                      P3.PowSearch.grindList
                                                                                        (P3.ByteOracle.challengerOf
                                                                                          P3.DomainSep.v6Batch
                                                                                          (P3.OracleSplit.mix GM GT))
                                                                                        (P3.HonestRunPow.candsOf W) 0 s
                                                                                        b)) =
                                                                                true
-/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyCompactBytes_complete_final_oneShard_profile

/--
info: 'CertiFri.P3.CompleteFinal.verifyCompactBytes_complete_final_oneShard_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.CompleteFinal.verifyCompactBytes_complete_final_oneShard_profile

/--
info: @P3.CompleteFinal.verifyCompactBytes_complete_final_ep1Balanced_profile : ∀ {P : Stark.Profile},
  P.bounds.shards = 1 →
    P.fri = FriParams.compact400KBBalanced →
      P.zk = false →
        P.stage1Pinning = false →
          ∀ {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
            P3.Wire.decodeKey vkBytes = some key →
              key.toSystem = some sys →
                decide (sys.fri = FriParams.compact400KBBalanced) = true →
                  Stark.Admissible.fixedOk sys = true →
                    Exec.Stark.rankOk sys = true →
                      Stark.Admissible.lookupsPlainOk sys = true →
                        Stark.Admissible.constraintsPlainOk sys = true →
                          Exec.Stark.stage2WidthOk 3 sys = true →
                            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks),
                              Exec.Stark.fixedTraceOk sys T = true →
                                ∀ (bw : Exec.Stark.BatchWitness P3.Goldilocks),
                                  (bw.shards.size != 0) = true →
                                    P3.CompleteFinal.allShardsOk sys bw = true →
                                      P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                                        P3.CompleteFinal.allCompactOk sys bw = true →
                                          P3.HonestRunBound.shardCountOk bw = true →
                                            bw.messages.isEmpty = true →
                                              P3.HonestChecks.witnessPreambleChecks P sys bw = true →
                                                P.statementAdmitted sys (P3.HonestChecks.witnessClaims bw) bw.messages =
                                                    true →
                                                  P3.HonestWire.honestWireOk sys bw = true →
                                                    P3.HonestChecks.claimsWireOkB (P3.HonestChecks.witnessClaims bw) =
                                                        true →
                                                      (∀ h < bw.shards.size,
                                                          Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T
                                                            (bw.shardAt h)) →
                                                        Stark.Model.Balanced
                                                            (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel
                                                              sys T bw) →
                                                          ∀ (W : ℕ),
                                                            1 ≤ W →
                                                              W ≤ P3.Goldilocks.order →
                                                                ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
                                                                  (sys.preprocessedCommit =
                                                                      if Exec.Stark.fixedCircuits sys = [] then none
                                                                      else
                                                                        some
                                                                          (Merkle.root
                                                                            (P3.ByteOracle.baseHasherOf
                                                                              P3.DomainSep.v6Batch GM)
                                                                            (Exec.Stark.fixedMatsF
                                                                              P3.GoldilocksExt3.starkModel sys T))) →
                                                                    bw.shards.size = 1 ∧
                                                                      Oracle.OracleComp.prob (fun b x => b = false)
                                                                            (P3.HonestRunPow.honestRunPowUC sys T key bw
                                                                              P (P3.HonestRunPow.candsOf W) GM)
                                                                            [] ≤
                                                                          P3.HonestRunBound.idealUnpinned sys T bw +
                                                                              (↑(P3.PowProgram.friSamples true
                                                                                      FriParams.compact400KBBalanced
                                                                                      (Exec.Stark.starkShape sys 3
                                                                                        (bw.shardAt 0).active
                                                                                        (bw.shardAt 0).logDegrees)) *
                                                                                  (3 * P3.HonestRunIdeal.rejE) +
                                                                                P3.PowProgram.powFail W 28) +
                                                                            P3.HonestRunBound.collisionBound
                                                                              (P3.HonestRunBound.runQueries 1 +
                                                                                P3.HonestRunPow.powQueriesU sys bw W
                                                                                  true) ∧
                                                                        ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                                          Oracle.OracleComp.run GT
                                                                                (P3.HonestRunPow.honestRunPowUC sys T
                                                                                  key bw P (P3.HonestRunPow.candsOf W)
                                                                                  GM) =
                                                                              true →
                                                                            P.verifyCompactBytesOf
                                                                                (P3.OracleSplit.mix GM GT) vkBytes
                                                                                (P3.Wire.encodeClaims
                                                                                  (P3.HonestChecks.witnessClaims bw))
                                                                                (P3.Wire.encodeCompactV6
                                                                                  (P3.CompleteFinal.honestCompactU P
                                                                                    (P3.OracleSplit.mix GM GT) key sys T
                                                                                    bw fun s b =>
                                                                                    P3.PowSearch.grindList
                                                                                      (P3.ByteOracle.challengerOf
                                                                                        P3.DomainSep.v6Batch
                                                                                        (P3.OracleSplit.mix GM GT))
                                                                                      (P3.HonestRunPow.candsOf W) 0 s
                                                                                      b)) =
                                                                              true
-/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1Balanced_profile

/--
info: 'CertiFri.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1Balanced_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1Balanced_profile

/--
info: @P3.CompleteFinal.verifyCompactBytes_complete_final_ep1UltraZk_profile : ∀ {P : Stark.Profile},
  P.bounds.shards = 1 →
    P.fri = FriParams.ultraCompact400KBZk →
      P.zk = false →
        P.stage1Pinning = false →
          ∀ {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
            P3.Wire.decodeKey vkBytes = some key →
              key.toSystem = some sys →
                decide (sys.fri = FriParams.ultraCompact400KBZk) = true →
                  Stark.Admissible.fixedOk sys = true →
                    Exec.Stark.rankOk sys = true →
                      Stark.Admissible.lookupsPlainOk sys = true →
                        Stark.Admissible.constraintsPlainOk sys = true →
                          Exec.Stark.stage2WidthOk 3 sys = true →
                            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks),
                              Exec.Stark.fixedTraceOk sys T = true →
                                ∀ (bw : Exec.Stark.BatchWitness P3.Goldilocks),
                                  (bw.shards.size != 0) = true →
                                    P3.CompleteFinal.allShardsOk sys bw = true →
                                      P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                                        P3.CompleteFinal.allCompactOk sys bw = true →
                                          P3.HonestRunBound.shardCountOk bw = true →
                                            bw.messages.isEmpty = true →
                                              P3.HonestChecks.witnessPreambleChecks P sys bw = true →
                                                P.statementAdmitted sys (P3.HonestChecks.witnessClaims bw) bw.messages =
                                                    true →
                                                  P3.HonestWire.honestWireOk sys bw = true →
                                                    P3.HonestChecks.claimsWireOkB (P3.HonestChecks.witnessClaims bw) =
                                                        true →
                                                      (∀ h < bw.shards.size,
                                                          Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T
                                                            (bw.shardAt h)) →
                                                        Stark.Model.Balanced
                                                            (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel
                                                              sys T bw) →
                                                          ∀ (W : ℕ),
                                                            1 ≤ W →
                                                              W ≤ P3.Goldilocks.order →
                                                                ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
                                                                  (sys.preprocessedCommit =
                                                                      if Exec.Stark.fixedCircuits sys = [] then none
                                                                      else
                                                                        some
                                                                          (Merkle.root
                                                                            (P3.ByteOracle.baseHasherOf
                                                                              P3.DomainSep.v6Batch GM)
                                                                            (Exec.Stark.fixedMatsF
                                                                              P3.GoldilocksExt3.starkModel sys T))) →
                                                                    bw.shards.size = 1 ∧
                                                                      Oracle.OracleComp.prob (fun b x => b = false)
                                                                            (P3.HonestRunPow.honestRunPowUC sys T key bw
                                                                              P (P3.HonestRunPow.candsOf W) GM)
                                                                            [] ≤
                                                                          P3.HonestRunBound.idealUnpinned sys T bw +
                                                                              (↑(P3.PowProgram.friSamples true
                                                                                      FriParams.ultraCompact400KBZk
                                                                                      (Exec.Stark.starkShape sys 3
                                                                                        (bw.shardAt 0).active
                                                                                        (bw.shardAt 0).logDegrees)) *
                                                                                  (3 * P3.HonestRunIdeal.rejE) +
                                                                                P3.PowProgram.powFail W 30) +
                                                                            P3.HonestRunBound.collisionBound
                                                                              (P3.HonestRunBound.runQueries 1 +
                                                                                P3.HonestRunPow.powQueriesU sys bw W
                                                                                  true) ∧
                                                                        ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                                          Oracle.OracleComp.run GT
                                                                                (P3.HonestRunPow.honestRunPowUC sys T
                                                                                  key bw P (P3.HonestRunPow.candsOf W)
                                                                                  GM) =
                                                                              true →
                                                                            P.verifyCompactBytesOf
                                                                                (P3.OracleSplit.mix GM GT) vkBytes
                                                                                (P3.Wire.encodeClaims
                                                                                  (P3.HonestChecks.witnessClaims bw))
                                                                                (P3.Wire.encodeCompactV6
                                                                                  (P3.CompleteFinal.honestCompactU P
                                                                                    (P3.OracleSplit.mix GM GT) key sys T
                                                                                    bw fun s b =>
                                                                                    P3.PowSearch.grindList
                                                                                      (P3.ByteOracle.challengerOf
                                                                                        P3.DomainSep.v6Batch
                                                                                        (P3.OracleSplit.mix GM GT))
                                                                                      (P3.HonestRunPow.candsOf W) 0 s
                                                                                      b)) =
                                                                              true
-/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1UltraZk_profile

/--
info: 'CertiFri.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1UltraZk_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1UltraZk_profile

/--
info: @P3.CompleteFinal.verifyCompactBytes_complete_final_ep1Fast_profile : ∀ {P : Stark.Profile},
  P.bounds.shards = 1 →
    P.fri = FriParams.compact400KBFast →
      P.zk = false →
        P.stage1Pinning = false →
          ∀ {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
            P3.Wire.decodeKey vkBytes = some key →
              key.toSystem = some sys →
                decide (sys.fri = FriParams.compact400KBFast) = true →
                  Stark.Admissible.fixedOk sys = true →
                    Exec.Stark.rankOk sys = true →
                      Stark.Admissible.lookupsPlainOk sys = true →
                        Stark.Admissible.constraintsPlainOk sys = true →
                          Exec.Stark.stage2WidthOk 3 sys = true →
                            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks),
                              Exec.Stark.fixedTraceOk sys T = true →
                                ∀ (bw : Exec.Stark.BatchWitness P3.Goldilocks),
                                  (bw.shards.size != 0) = true →
                                    P3.CompleteFinal.allShardsOk sys bw = true →
                                      P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                                        P3.CompleteFinal.allCompactOk sys bw = true →
                                          P3.HonestRunBound.shardCountOk bw = true →
                                            bw.messages.isEmpty = true →
                                              P3.HonestChecks.witnessPreambleChecks P sys bw = true →
                                                P.statementAdmitted sys (P3.HonestChecks.witnessClaims bw) bw.messages =
                                                    true →
                                                  P3.HonestWire.honestWireOk sys bw = true →
                                                    P3.HonestChecks.claimsWireOkB (P3.HonestChecks.witnessClaims bw) =
                                                        true →
                                                      (∀ h < bw.shards.size,
                                                          Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T
                                                            (bw.shardAt h)) →
                                                        Stark.Model.Balanced
                                                            (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel
                                                              sys T bw) →
                                                          ∀ (W : ℕ),
                                                            1 ≤ W →
                                                              W ≤ P3.Goldilocks.order →
                                                                ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
                                                                  (sys.preprocessedCommit =
                                                                      if Exec.Stark.fixedCircuits sys = [] then none
                                                                      else
                                                                        some
                                                                          (Merkle.root
                                                                            (P3.ByteOracle.baseHasherOf
                                                                              P3.DomainSep.v6Batch GM)
                                                                            (Exec.Stark.fixedMatsF
                                                                              P3.GoldilocksExt3.starkModel sys T))) →
                                                                    bw.shards.size = 1 ∧
                                                                      Oracle.OracleComp.prob (fun b x => b = false)
                                                                            (P3.HonestRunPow.honestRunPowUC sys T key bw
                                                                              P (P3.HonestRunPow.candsOf W) GM)
                                                                            [] ≤
                                                                          P3.HonestRunBound.idealUnpinned sys T bw +
                                                                              (↑(P3.PowProgram.friSamples true
                                                                                      FriParams.compact400KBFast
                                                                                      (Exec.Stark.starkShape sys 3
                                                                                        (bw.shardAt 0).active
                                                                                        (bw.shardAt 0).logDegrees)) *
                                                                                  (3 * P3.HonestRunIdeal.rejE) +
                                                                                P3.PowProgram.powFail W 24) +
                                                                            P3.HonestRunBound.collisionBound
                                                                              (P3.HonestRunBound.runQueries 1 +
                                                                                P3.HonestRunPow.powQueriesU sys bw W
                                                                                  true) ∧
                                                                        ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                                          Oracle.OracleComp.run GT
                                                                                (P3.HonestRunPow.honestRunPowUC sys T
                                                                                  key bw P (P3.HonestRunPow.candsOf W)
                                                                                  GM) =
                                                                              true →
                                                                            P.verifyCompactBytesOf
                                                                                (P3.OracleSplit.mix GM GT) vkBytes
                                                                                (P3.Wire.encodeClaims
                                                                                  (P3.HonestChecks.witnessClaims bw))
                                                                                (P3.Wire.encodeCompactV6
                                                                                  (P3.CompleteFinal.honestCompactU P
                                                                                    (P3.OracleSplit.mix GM GT) key sys T
                                                                                    bw fun s b =>
                                                                                    P3.PowSearch.grindList
                                                                                      (P3.ByteOracle.challengerOf
                                                                                        P3.DomainSep.v6Batch
                                                                                        (P3.OracleSplit.mix GM GT))
                                                                                      (P3.HonestRunPow.candsOf W) 0 s
                                                                                      b)) =
                                                                              true
-/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1Fast_profile

/--
info: 'CertiFri.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1Fast_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1Fast_profile

/--
info: P3.CompleteFinal.verifyCompactBytesOf_honest : ∀ (P : Stark.Profile),
  P.multiArity = true →
    ∀ (G : P3.DomainSep.KeyedInput → P3.Digest) {vkBytes : ByteArray} {key : P3.Wire.Key}
      {sys : Stark.System P3.Goldilocks P3.Digest},
      P3.Wire.decodeKey vkBytes = some key →
        key.toSystem = some sys →
          Exec.Stark.rankOk sys = true →
            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks),
              Exec.Stark.fixedTraceOk sys T = true →
                (sys.preprocessedCommit.isNone = true ↔ Exec.Stark.fixedCircuits sys = []) →
                  ∀ (bw : Exec.Stark.BatchWitness P3.Goldilocks),
                    bw.shards.size = 1 →
                      bw.messages = #[] →
                        P3.CompleteFinal.allShardsOk sys bw = true →
                          P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                            P3.CompleteFinal.allCompactOk sys bw = true →
                              P3.HonestWire.honestWireOk sys bw = true →
                                P3.HonestChecks.claimsWireOkB (P3.HonestChecks.witnessClaims bw) = true →
                                  ∀ (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
                                    P.verifyBytesOf G vkBytes (P3.Wire.encodeClaims (P3.HonestChecks.witnessClaims bw))
                                          (P3.Wire.encodeMessages bw.messages)
                                          (P3.Wire.encodeBatch (P3.Complete.honestBytesBatchU P G key sys T bw grind)) =
                                        true →
                                      P.verifyCompactBytesOf G vkBytes
                                          (P3.Wire.encodeClaims (P3.HonestChecks.witnessClaims bw))
                                          (P3.Wire.encodeCompactV6
                                            (P3.CompleteFinal.honestCompactU P G key sys T bw grind)) =
                                        true
-/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.verifyCompactBytesOf_honest

/--
info: 'CertiFri.P3.CompleteFinal.verifyCompactBytesOf_honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.CompleteFinal.verifyCompactBytesOf_honest

/--
info: P3.CompleteFinal.honestBytesBatchU_eq_oneShardBatch : ∀ (P : Stark.Profile) (G : P3.DomainSep.KeyedInput → P3.Digest)
  (key : P3.Wire.Key) (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (bw : Exec.Stark.BatchWitness P3.Goldilocks) (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
  bw.shards.size = 1 →
    bw.messages = #[] →
      P3.Complete.honestBytesBatchU P G key sys T bw grind =
        P3.Wire.oneShardBatch (P3.HonestChecks.witnessClaims bw)
          (P3.CompleteFinal.honestCompactU P G key sys T bw grind)
-/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.honestBytesBatchU_eq_oneShardBatch

/--
info: 'CertiFri.P3.CompleteFinal.honestBytesBatchU_eq_oneShardBatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.CompleteFinal.honestBytesBatchU_eq_oneShardBatch

/--
info: P3.CompleteFinal.compactFits_honestCompactU : ∀ (P : Stark.Profile),
  P.multiArity = true →
    ∀ (G : P3.DomainSep.KeyedInput → P3.Digest) {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
      key.toSystem = some sys →
        Exec.Stark.rankOk sys = true →
          ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks),
            Exec.Stark.fixedTraceOk sys T = true →
              (sys.preprocessedCommit.isNone = true ↔ Exec.Stark.fixedCircuits sys = []) →
                ∀ (bw : Exec.Stark.BatchWitness P3.Goldilocks),
                  bw.shards.size = 1 →
                    P3.CompleteFinal.allShardsOk sys bw = true →
                      P3.CompleteFinal.allPcsShapeOkU sys bw = true →
                        P3.CompleteFinal.allCompactOk sys bw = true →
                          P3.HonestWire.honestWireOk sys bw = true →
                            ∀ (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
                              P3.Wire.CompactFits key.compactShape
                                (P3.CompleteFinal.honestCompactU P G key sys T bw grind)
-/
#guard_msgs in
#check @CertiFri.P3.CompleteFinal.compactFits_honestCompactU

/--
info: 'CertiFri.P3.CompleteFinal.compactFits_honestCompactU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.CompleteFinal.compactFits_honestCompactU

/--
info: @P3.HonestCompact.compactFits_honestShardProofUnpinned : ∀ {sys : Stark.System P3.Goldilocks P3.Digest}
  {w : Exec.Stark.ShardWitness P3.Goldilocks} {key : P3.Wire.Key},
  key.toSystem = some sys →
    Exec.Stark.rankOk sys = true →
      ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks),
        Exec.Stark.fixedTraceOk sys T = true →
          (sys.preprocessedCommit.isNone = true ↔ Exec.Stark.fixedCircuits sys = []) →
            Exec.Stark.shardWitnessOk sys w = true →
              Exec.Stark.pcsShapeOkU sys 3 w = true →
                P3.HonestCompact.compactWitnessOk sys w = true →
                  P3.HonestWire.shardWitnessWireOk w = true →
                    ∀ (commitIn : List (Merkle.Matrix P3.Goldilocks) → P3.Digest)
                      (H1 : MerkleHasher P3.Goldilocks P3.Digest) (H2 : MerkleHasher P3.GoldilocksExt3 P3.Digest)
                      (chal : Challenger P3.ChallengerState P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                      (grind : P3.ChallengerState → ℕ → P3.Goldilocks) (P : Exec.Stark.ShardPolys P3.Fp3Model)
                      (s : P3.ChallengerState) (β γ : P3.GoldilocksExt3),
                      P3.Wire.CompactFits key.compactShape
                        (Exec.Stark.honestShardProofUnpinned P3.GoldilocksExt3.starkModel sys T commitIn chal
                          (Exec.Stark.tensorPcsProve P3.GoldilocksExt3.starkModel true (Exec.HonestMmcs.pruned H1)
                            (Exec.HonestMmcs.pruned H2) chal grind)
                          w P s β γ)
-/
#guard_msgs in
#check @CertiFri.P3.HonestCompact.compactFits_honestShardProofUnpinned

/--
info: 'CertiFri.P3.HonestCompact.compactFits_honestShardProofUnpinned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.HonestCompact.compactFits_honestShardProofUnpinned

/--
info: @P3.HonestCompact.compactShape_eq : ∀ {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  key.toSystem = some sys → key.compactShape = P3.HonestCompact.sysCompactShape sys
-/
#guard_msgs in
#check @CertiFri.P3.HonestCompact.compactShape_eq

/--
info: 'CertiFri.P3.HonestCompact.compactShape_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.HonestCompact.compactShape_eq

/--
info: @P3.Wire.decodeCompactV6_encodeCompactV6 : ∀ {sh : P3.Wire.CompactShape} {p : P3.Wire.ShardProof},
  P3.Wire.CompactFits sh p → P3.Wire.decodeCompactV6 sh (P3.Wire.encodeCompactV6 p) = some p
-/
#guard_msgs in
#check @CertiFri.P3.Wire.decodeCompactV6_encodeCompactV6

/--
info: 'CertiFri.P3.Wire.decodeCompactV6_encodeCompactV6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.Wire.decodeCompactV6_encodeCompactV6

/--
info: structure CertiFri.P3.Wire.CompactFits (sh : P3.Wire.CompactShape) (p : P3.Wire.ShardProof) : Prop
number of parameters: 2
fields:
  CertiFri.P3.Wire.CompactFits.cap : sh.capHeight = 0
  CertiFri.P3.Wire.CompactFits.active : p.active.size = sh.circuits.size
  CertiFri.P3.Wire.CompactFits.act : (Stark.activeIndices p.active).isEmpty = false
  CertiFri.P3.Wire.CompactFits.logDegrees_size : p.logDegrees.size = (Stark.activeIndices p.active).length
  CertiFri.P3.Wire.CompactFits.logDegrees_lt : ∀ k ∈ p.logDegrees, k < 256
  CertiFri.P3.Wire.CompactFits.accs : p.intermediateAccumulators.size = (Stark.activeIndices p.active).length
  CertiFri.P3.Wire.CompactFits.stage1 : P3.Wire.RoundFits (sh.stage1Shapes (Stark.activeIndices p.active))
      p.stage1Opened
  CertiFri.P3.Wire.CompactFits.stage2 : P3.Wire.RoundFits (sh.stage2Shapes (Stark.activeIndices p.active))
      p.stage2Opened
  CertiFri.P3.Wire.CompactFits.quotient : P3.Wire.RoundFits (sh.quotientShapes (Stark.activeIndices p.active))
      p.quotientOpened
  CertiFri.P3.Wire.CompactFits.preprocessed : if sh.hasPreprocessedCommit = true then
      P3.Wire.RoundFits (sh.preprocessedShapes p.active) p.preprocessedOpened
    else p.preprocessedOpened = #[]
  CertiFri.P3.Wire.CompactFits.rounds : p.openingProof.commitPhaseOpenings.size < 256
  CertiFri.P3.Wire.CompactFits.arity_lt : ∀ s ∈ p.openingProof.commitPhaseOpenings, s.logArity < 256
  CertiFri.P3.Wire.CompactFits.arities : sh.aritiesOk (Array.foldl max 0 p.logDegrees + sh.ldeShift + sh.logBlowup)
        (List.map (fun x => x.logArity) p.openingProof.commitPhaseOpenings.toList) =
      true
  CertiFri.P3.Wire.CompactFits.commits : p.openingProof.commitPhaseCommits.size =
      p.openingProof.commitPhaseOpenings.size
  CertiFri.P3.Wire.CompactFits.pows : p.openingProof.commitPowWitnesses.size = p.openingProof.commitPhaseOpenings.size
  CertiFri.P3.Wire.CompactFits.finalPoly : p.openingProof.finalPoly.size = 2 ^ sh.logFinalPolyLen
  CertiFri.P3.Wire.CompactFits.inputs_size : (sh.batchWidths p.active).length = p.openingProof.inputOpenings.size
  CertiFri.P3.Wire.CompactFits.inputs : ∀ q ∈ (sh.batchWidths p.active).zip p.openingProof.inputOpenings.toList,
      q.2.openedValues.size = sh.numQueries ∧
        (∀ rows ∈ q.2.openedValues, q.1.length = rows.size ∧ ∀ wr ∈ q.1.zip rows.toList, wr.2.size = wr.1) ∧
          q.2.openingProof.siblingHashes.size < 4294967296
  CertiFri.P3.Wire.CompactFits.steps : ∀ s ∈ p.openingProof.commitPhaseOpenings,
      s.siblingValues.size = sh.numQueries ∧
        (∀ v ∈ s.siblingValues, v.size = 2 ^ s.logArity - 1) ∧ s.openingProof.siblingHashes.size < 4294967296
constructor:
  CertiFri.P3.Wire.CompactFits.mk {sh : P3.Wire.CompactShape} {p : P3.Wire.ShardProof} (cap : sh.capHeight = 0)
    (active : p.active.size = sh.circuits.size) (act : (Stark.activeIndices p.active).isEmpty = false)
    (logDegrees_size : p.logDegrees.size = (Stark.activeIndices p.active).length)
    (logDegrees_lt : ∀ k ∈ p.logDegrees, k < 256)
    (accs : p.intermediateAccumulators.size = (Stark.activeIndices p.active).length)
    (stage1 : P3.Wire.RoundFits (sh.stage1Shapes (Stark.activeIndices p.active)) p.stage1Opened)
    (stage2 : P3.Wire.RoundFits (sh.stage2Shapes (Stark.activeIndices p.active)) p.stage2Opened)
    (quotient : P3.Wire.RoundFits (sh.quotientShapes (Stark.activeIndices p.active)) p.quotientOpened)
    (preprocessed :
      if sh.hasPreprocessedCommit = true then P3.Wire.RoundFits (sh.preprocessedShapes p.active) p.preprocessedOpened
      else p.preprocessedOpened = #[])
    (rounds : p.openingProof.commitPhaseOpenings.size < 256)
    (arity_lt : ∀ s ∈ p.openingProof.commitPhaseOpenings, s.logArity < 256)
    (arities :
      sh.aritiesOk (Array.foldl max 0 p.logDegrees + sh.ldeShift + sh.logBlowup)
          (List.map (fun x => x.logArity) p.openingProof.commitPhaseOpenings.toList) =
        true)
    (commits : p.openingProof.commitPhaseCommits.size = p.openingProof.commitPhaseOpenings.size)
    (pows : p.openingProof.commitPowWitnesses.size = p.openingProof.commitPhaseOpenings.size)
    (finalPoly : p.openingProof.finalPoly.size = 2 ^ sh.logFinalPolyLen)
    (inputs_size : (sh.batchWidths p.active).length = p.openingProof.inputOpenings.size)
    (inputs :
      ∀ q ∈ (sh.batchWidths p.active).zip p.openingProof.inputOpenings.toList,
        q.2.openedValues.size = sh.numQueries ∧
          (∀ rows ∈ q.2.openedValues, q.1.length = rows.size ∧ ∀ wr ∈ q.1.zip rows.toList, wr.2.size = wr.1) ∧
            q.2.openingProof.siblingHashes.size < 4294967296)
    (steps :
      ∀ s ∈ p.openingProof.commitPhaseOpenings,
        s.siblingValues.size = sh.numQueries ∧
          (∀ v ∈ s.siblingValues, v.size = 2 ^ s.logArity - 1) ∧ s.openingProof.siblingHashes.size < 4294967296) :
    P3.Wire.CompactFits sh p
-/
#guard_msgs in
#print CertiFri.P3.Wire.CompactFits

/--
info: 'CertiFri.P3.Wire.CompactFits' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.Wire.CompactFits

/--
info: def CertiFri.P3.Wire.RoundFits : List (ℕ × ℕ) → Array (Array (Array P3.GoldilocksExt3)) → Prop :=
fun shapes r => shapes.length = r.size ∧ ∀ p ∈ shapes.zip r.toList, p.2.size = p.1.1 ∧ ∀ row ∈ p.2, row.size = p.1.2
-/
#guard_msgs in
#print CertiFri.P3.Wire.RoundFits

/--
info: 'CertiFri.P3.Wire.RoundFits' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.Wire.RoundFits

/--
info: P3.PowProgram.powFail_le_exp : ∀ (W b : ℕ), b ≤ 64 → P3.PowProgram.powFail W b ≤ Real.exp (-(↑W / 2 ^ b))
-/
#guard_msgs in
#check @CertiFri.P3.PowProgram.powFail_le_exp

/--
info: 'CertiFri.P3.PowProgram.powFail_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.PowProgram.powFail_le_exp

/--
info: P3.PowProgram.powFail_two_pow_le : ∀ (b k : ℕ), b ≤ 64 → P3.PowProgram.powFail (2 ^ (b + k)) b ≤ 1 / 2 ^ 2 ^ k
-/
#guard_msgs in
#check @CertiFri.P3.PowProgram.powFail_two_pow_le

/--
info: 'CertiFri.P3.PowProgram.powFail_two_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.PowProgram.powFail_two_pow_le

/--
info: CompleteWitness.complete_of : ∀ (W : ℕ),
  1 ≤ W →
    W ≤ P3.Goldilocks.order →
      ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
        have d := CompleteWitness.rootOf GM;
        (P3.HonestRunPow.honestRunPowC (CompleteWitness.sysOf d) CompleteWitness.table (CompleteWitness.keyOf d)
                CompleteWitness.bw CompleteWitness.P (P3.HonestRunPow.candsOf W) GM).QueryBound
            (P3.HonestRunBound.runQueries CompleteWitness.bw.shards.size +
              P3.HonestRunPow.powQueries (CompleteWitness.sysOf d) CompleteWitness.bw W CompleteWitness.P.multiArity) ∧
          Oracle.OracleComp.prob (fun b x => b = false)
                (P3.HonestRunPow.honestRunPowC (CompleteWitness.sysOf d) CompleteWitness.table (CompleteWitness.keyOf d)
                  CompleteWitness.bw CompleteWitness.P (P3.HonestRunPow.candsOf W) GM)
                [] ≤
              P3.HonestRunBound.idealPinned (CompleteWitness.sysOf d) CompleteWitness.table CompleteWitness.bw +
                  P3.HonestRunPow.powCost (CompleteWitness.sysOf d) CompleteWitness.bw W CompleteWitness.P.multiArity +
                P3.HonestRunBound.collisionBound
                  (P3.HonestRunBound.runQueries CompleteWitness.bw.shards.size +
                    P3.HonestRunPow.powQueries (CompleteWitness.sysOf d) CompleteWitness.bw W
                      CompleteWitness.P.multiArity) ∧
            ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
              Oracle.OracleComp.run GT
                    (P3.HonestRunPow.honestRunPowC (CompleteWitness.sysOf d) CompleteWitness.table
                      (CompleteWitness.keyOf d) CompleteWitness.bw CompleteWitness.P (P3.HonestRunPow.candsOf W) GM) =
                  true →
                CompleteWitness.P.verifyBytesPinnedOf (P3.OracleSplit.mix GM GT)
                    (P3.Wire.encodeKey (CompleteWitness.keyOf d))
                    (P3.Wire.encodeClaims (P3.HonestChecks.witnessClaims CompleteWitness.bw))
                    (P3.Wire.encodeMessages CompleteWitness.bw.messages)
                    (P3.Wire.encodeBatchPinned
                      (P3.Complete.honestBytesBatch CompleteWitness.P (P3.OracleSplit.mix GM GT)
                        (CompleteWitness.keyOf d) (CompleteWitness.sysOf d) CompleteWitness.table CompleteWitness.bw
                        fun s b =>
                        P3.PowSearch.grindList
                          (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch (P3.OracleSplit.mix GM GT))
                          (P3.HonestRunPow.candsOf W) 0 s b)) =
                  true
-/
#guard_msgs in
#check @CertiFri.Audit128.CompleteWitness.complete_of

/--
info: 'CertiFri.Audit128.CompleteWitness.complete_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Audit128.CompleteWitness.complete_of

/--
info: CompleteWitness.complete_budget : ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
  have d := CompleteWitness.rootOf GM;
  Oracle.OracleComp.prob (fun b x => b = false)
        (P3.HonestRunPow.honestRunPowC (CompleteWitness.sysOf d) CompleteWitness.table (CompleteWitness.keyOf d)
          CompleteWitness.bw CompleteWitness.P (P3.HonestRunPow.candsOf CompleteWitness.budget) GM)
        [] ≤
      1 / 2 ^ 128 ∧
    ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
      Oracle.OracleComp.run GT
            (P3.HonestRunPow.honestRunPowC (CompleteWitness.sysOf d) CompleteWitness.table (CompleteWitness.keyOf d)
              CompleteWitness.bw CompleteWitness.P (P3.HonestRunPow.candsOf CompleteWitness.budget) GM) =
          true →
        CompleteWitness.P.verifyBytesPinnedOf (P3.OracleSplit.mix GM GT) (P3.Wire.encodeKey (CompleteWitness.keyOf d))
            (P3.Wire.encodeClaims (P3.HonestChecks.witnessClaims CompleteWitness.bw))
            (P3.Wire.encodeMessages CompleteWitness.bw.messages)
            (P3.Wire.encodeBatchPinned
              (P3.Complete.honestBytesBatch CompleteWitness.P (P3.OracleSplit.mix GM GT) (CompleteWitness.keyOf d)
                (CompleteWitness.sysOf d) CompleteWitness.table CompleteWitness.bw fun s b =>
                P3.PowSearch.grindList (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch (P3.OracleSplit.mix GM GT))
                  (P3.HonestRunPow.candsOf CompleteWitness.budget) 0 s b)) =
          true
-/
#guard_msgs in
#check @CertiFri.Audit128.CompleteWitness.complete_budget

/--
info: 'CertiFri.Audit128.CompleteWitness.complete_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.Audit128.CompleteWitness.complete_budget

end CertiFri.Audit128
