import CryptixProofs.CertiFRI.P3.CompleteFinalOneShard
import CryptixProofs.CertiFRI.P3.CompleteCompact
import CryptixProofs.CertiFRI.P3.PowFailBound
import CryptixProofs.CertiFRI.Audit128.CompleteWitness
import CryptixProofs.CertiFRI.Exec.Stark.CompletenessSingle
import CryptixProofs.CertiFRI.P3.VerifyCompactSingleComplete
import CryptixProofs.CertiFRI.P3.CompleteSingleFinal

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
* Completeness of compact single proofs under multi-stark's single-proof transcript, the protocol
  of the proofs Ix ships (`Profile.verifyCompactSingleBytes`): the single-proof verifier accepts
  the honest single proof (`Exec/Stark/CompletenessSingle.lean`, `verifyTensorOf_honest`,
  `verifyTensorOf_complete`); the byte-level verifier under an oracle accepts its compact encoding
  given the failure events (`P3/VerifyCompactSingleComplete.lean`,
  `verifyCompactSingleBytesOf_complete`, `verifyCompactSingleBytes_complete`, `_except`); end to
  end, with the proof-of-work search and the honest single run renamed into the single domain
  (`P3/CompleteSingleFinal.lean`,
  `verifyCompactSingleBytes_complete_final{,_ep1Balanced,_ep1UltraZk,_ep1Fast}`).
* The failure probability of a proof-of-work search (`P3/PowFailBound.lean`).
* The witness of `Audit128/CompleteWitness.lean` with any number of candidates and with `2 ^ 30`
  candidates, failure probability at most `2 ^ -128` (`complete_of`, `complete_budget`).
-/

namespace Cryptix.CertiFRI.Audit128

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
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_oneShard_profile

/--
info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_oneShard_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_oneShard_profile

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
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced_profile

/--
info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1Balanced_profile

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
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk_profile

/--
info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1UltraZk_profile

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
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast_profile

/--
info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyBytes_complete_final_ep1Fast_profile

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
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytes_complete_final_oneShard_profile

/--
info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytes_complete_final_oneShard_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytes_complete_final_oneShard_profile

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
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1Balanced_profile

/--
info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1Balanced_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1Balanced_profile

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
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1UltraZk_profile

/--
info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1UltraZk_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1UltraZk_profile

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
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1Fast_profile

/--
info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1Fast_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytes_complete_final_ep1Fast_profile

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
#check @Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytesOf_honest

/--
info: 'Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytesOf_honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.verifyCompactBytesOf_honest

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
#check @Cryptix.CertiFRI.P3.CompleteFinal.honestBytesBatchU_eq_oneShardBatch

/--
info: 'Cryptix.CertiFRI.P3.CompleteFinal.honestBytesBatchU_eq_oneShardBatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.honestBytesBatchU_eq_oneShardBatch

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
#check @Cryptix.CertiFRI.P3.CompleteFinal.compactFits_honestCompactU

/--
info: 'Cryptix.CertiFRI.P3.CompleteFinal.compactFits_honestCompactU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteFinal.compactFits_honestCompactU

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
#check @Cryptix.CertiFRI.P3.HonestCompact.compactFits_honestShardProofUnpinned

/--
info: 'Cryptix.CertiFRI.P3.HonestCompact.compactFits_honestShardProofUnpinned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.HonestCompact.compactFits_honestShardProofUnpinned

/--
info: @P3.HonestCompact.compactShape_eq : ∀ {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  key.toSystem = some sys → key.compactShape = P3.HonestCompact.sysCompactShape sys
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestCompact.compactShape_eq

/--
info: 'Cryptix.CertiFRI.P3.HonestCompact.compactShape_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.HonestCompact.compactShape_eq

/--
info: @P3.Wire.decodeCompactV6_encodeCompactV6 : ∀ {sh : P3.Wire.CompactShape} {p : P3.Wire.ShardProof},
  P3.Wire.CompactFits sh p → P3.Wire.decodeCompactV6 sh (P3.Wire.encodeCompactV6 p) = some p
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Wire.decodeCompactV6_encodeCompactV6

/--
info: 'Cryptix.CertiFRI.P3.Wire.decodeCompactV6_encodeCompactV6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.Wire.decodeCompactV6_encodeCompactV6

/--
info: structure Cryptix.CertiFRI.P3.Wire.CompactFits (sh : P3.Wire.CompactShape) (p : P3.Wire.ShardProof) : Prop
number of parameters: 2
fields:
  Cryptix.CertiFRI.P3.Wire.CompactFits.cap : sh.capHeight = 0
  Cryptix.CertiFRI.P3.Wire.CompactFits.active : p.active.size = sh.circuits.size
  Cryptix.CertiFRI.P3.Wire.CompactFits.act : (Stark.activeIndices p.active).isEmpty = false
  Cryptix.CertiFRI.P3.Wire.CompactFits.logDegrees_size : p.logDegrees.size = (Stark.activeIndices p.active).length
  Cryptix.CertiFRI.P3.Wire.CompactFits.logDegrees_lt : ∀ k ∈ p.logDegrees, k < 256
  Cryptix.CertiFRI.P3.Wire.CompactFits.accs : p.intermediateAccumulators.size = (Stark.activeIndices p.active).length
  Cryptix.CertiFRI.P3.Wire.CompactFits.stage1 : P3.Wire.RoundFits (sh.stage1Shapes (Stark.activeIndices p.active))
      p.stage1Opened
  Cryptix.CertiFRI.P3.Wire.CompactFits.stage2 : P3.Wire.RoundFits (sh.stage2Shapes (Stark.activeIndices p.active))
      p.stage2Opened
  Cryptix.CertiFRI.P3.Wire.CompactFits.quotient : P3.Wire.RoundFits (sh.quotientShapes (Stark.activeIndices p.active))
      p.quotientOpened
  Cryptix.CertiFRI.P3.Wire.CompactFits.preprocessed : if sh.hasPreprocessedCommit = true then
      P3.Wire.RoundFits (sh.preprocessedShapes p.active) p.preprocessedOpened
    else p.preprocessedOpened = #[]
  Cryptix.CertiFRI.P3.Wire.CompactFits.rounds : p.openingProof.commitPhaseOpenings.size < 256
  Cryptix.CertiFRI.P3.Wire.CompactFits.arity_lt : ∀ s ∈ p.openingProof.commitPhaseOpenings, s.logArity < 256
  Cryptix.CertiFRI.P3.Wire.CompactFits.arities : sh.aritiesOk
        (Array.foldl max 0 p.logDegrees + sh.ldeShift + sh.logBlowup)
        (List.map (fun x => x.logArity) p.openingProof.commitPhaseOpenings.toList) =
      true
  Cryptix.CertiFRI.P3.Wire.CompactFits.commits : p.openingProof.commitPhaseCommits.size =
      p.openingProof.commitPhaseOpenings.size
  Cryptix.CertiFRI.P3.Wire.CompactFits.pows : p.openingProof.commitPowWitnesses.size =
      p.openingProof.commitPhaseOpenings.size
  Cryptix.CertiFRI.P3.Wire.CompactFits.finalPoly : p.openingProof.finalPoly.size = 2 ^ sh.logFinalPolyLen
  Cryptix.CertiFRI.P3.Wire.CompactFits.inputs_size : (sh.batchWidths p.active).length =
      p.openingProof.inputOpenings.size
  Cryptix.CertiFRI.P3.Wire.CompactFits.inputs : ∀ q ∈ (sh.batchWidths p.active).zip p.openingProof.inputOpenings.toList,
      q.2.openedValues.size = sh.numQueries ∧
        (∀ rows ∈ q.2.openedValues, q.1.length = rows.size ∧ ∀ wr ∈ q.1.zip rows.toList, wr.2.size = wr.1) ∧
          q.2.openingProof.siblingHashes.size < 4294967296
  Cryptix.CertiFRI.P3.Wire.CompactFits.steps : ∀ s ∈ p.openingProof.commitPhaseOpenings,
      s.siblingValues.size = sh.numQueries ∧
        (∀ v ∈ s.siblingValues, v.size = 2 ^ s.logArity - 1) ∧ s.openingProof.siblingHashes.size < 4294967296
constructor:
  Cryptix.CertiFRI.P3.Wire.CompactFits.mk {sh : P3.Wire.CompactShape} {p : P3.Wire.ShardProof} (cap : sh.capHeight = 0)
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
#print Cryptix.CertiFRI.P3.Wire.CompactFits

/--
info: 'Cryptix.CertiFRI.P3.Wire.CompactFits' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.Wire.CompactFits

/--
info: def Cryptix.CertiFRI.P3.Wire.RoundFits : List (ℕ × ℕ) → Array (Array (Array P3.GoldilocksExt3)) → Prop :=
fun shapes r => shapes.length = r.size ∧ ∀ p ∈ shapes.zip r.toList, p.2.size = p.1.1 ∧ ∀ row ∈ p.2, row.size = p.1.2
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.Wire.RoundFits

/--
info: 'Cryptix.CertiFRI.P3.Wire.RoundFits' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.Wire.RoundFits

/--
info: P3.PowProgram.powFail_le_exp : ∀ (W b : ℕ), b ≤ 64 → P3.PowProgram.powFail W b ≤ Real.exp (-(↑W / 2 ^ b))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PowProgram.powFail_le_exp

/--
info: 'Cryptix.CertiFRI.P3.PowProgram.powFail_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PowProgram.powFail_le_exp

/--
info: P3.PowProgram.powFail_two_pow_le : ∀ (b k : ℕ), b ≤ 64 → P3.PowProgram.powFail (2 ^ (b + k)) b ≤ 1 / 2 ^ 2 ^ k
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PowProgram.powFail_two_pow_le

/--
info: 'Cryptix.CertiFRI.P3.PowProgram.powFail_two_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PowProgram.powFail_two_pow_le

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
#check @Cryptix.CertiFRI.Audit128.CompleteWitness.complete_of

/--
info: 'Cryptix.CertiFRI.Audit128.CompleteWitness.complete_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Audit128.CompleteWitness.complete_of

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
#check @Cryptix.CertiFRI.Audit128.CompleteWitness.complete_budget

/--
info: 'Cryptix.CertiFRI.Audit128.CompleteWitness.complete_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Audit128.CompleteWitness.complete_budget

/--
info: @Exec.Stark.verifyTensorOf_honest : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) [inst_6 : Inhabited D]
  (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D)
  (commitIn : List (Merkle.Matrix F) → D)
  (prover : Exec.Stark.PcsProver M commitIn (Exec.Stark.pinnedPcsCheck multiArity inputMmcs friMmcs chal)),
  sys.FixedOk →
    Exec.Stark.rankOk sys = true →
      Exec.Stark.fixedTraceOk sys T = true →
        (sys.preprocessedCommit =
            if Exec.Stark.fixedCircuits sys = [] then none else some (commitIn (Exec.Stark.fixedMatsF M sys T))) →
          ∀ (w : Exec.Stark.ShardWitness F) (P : Exec.Stark.ShardPolys K) (init : σ),
            Exec.Stark.shardWitnessOk sys w = true →
              Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree F EF) w = true →
                (Stark.claimsAccumulator (Exec.Stark.honestSingleLookup M sys commitIn chal w P init).1
                        (Exec.Stark.honestSingleLookup M sys commitIn chal w P init).2.1 w.claims).1 =
                    true →
                  Exec.Stark.ShardPolys.Honest M sys T w P
                      (M.ext.toModel (Exec.Stark.honestSingleLookup M sys commitIn chal w P init).1)
                      (M.ext.toModel (Exec.Stark.honestSingleLookup M sys commitIn chal w P init).2.1)
                      (M.ext.toModel
                        (Stark.claimsAccumulator (Exec.Stark.honestSingleLookup M sys commitIn chal w P init).1
                            (Exec.Stark.honestSingleLookup M sys commitIn chal w P init).2.1 w.claims).2) →
                    Exec.Stark.ShardPointsGoodU M sys w
                        (M.ext.toModel (Exec.Stark.honestSingleZeta M sys T commitIn chal prover.prove w P init)) →
                      P.accOut (M.ext.toModel (Exec.Stark.honestSingleLookup M sys commitIn chal w P init).1)
                            (M.ext.toModel (Exec.Stark.honestSingleLookup M sys commitIn chal w P init).2.1)
                            (M.ext.toModel
                              (Stark.claimsAccumulator (Exec.Stark.honestSingleLookup M sys commitIn chal w P init).1
                                  (Exec.Stark.honestSingleLookup M sys commitIn chal w P init).2.1 w.claims).2)
                            ((Stark.activeIndices w.active).length - 1) =
                          0 →
                        autoParam
                            (Exec.Stark.ShardPreAt M sys T commitIn chal prover w P
                              (Exec.Stark.honestSingleLookup M sys commitIn chal w P init).2.2
                              (Exec.Stark.honestSingleLookup M sys commitIn chal w P init).1
                              (Exec.Stark.honestSingleLookup M sys commitIn chal w P init).2.1)
                            Exec.Stark.verifyTensorOf_honest._auto_1 →
                          Exec.Stark.verifyTensorOf multiArity inputMmcs friMmcs chal init sys w.claims
                              (Exec.Stark.honestSingleProof M sys T commitIn chal prover.prove w P init) =
                            true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.verifyTensorOf_honest

/--
info: 'Cryptix.CertiFRI.Exec.Stark.verifyTensorOf_honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyTensorOf_honest

/--
info: @Exec.Stark.verifyTensorOf_complete : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) [inst_6 : Inhabited D]
  (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D)
  (commitIn : List (Merkle.Matrix F) → D)
  (prover : Exec.Stark.PcsProver M commitIn (Exec.Stark.pinnedPcsCheck multiArity inputMmcs friMmcs chal)),
  M.extData.IndepOver (Exec.Stark.baseField M) →
    sys.FixedOk →
      Exec.Stark.rankOk sys = true →
        Exec.Stark.fixedTraceOk sys T = true →
          (sys.preprocessedCommit =
              if Exec.Stark.fixedCircuits sys = [] then none else some (commitIn (Exec.Stark.fixedMatsF M sys T))) →
            sys.maxLogDegree ≤ TwoAdicOps.twoAdicity F →
              (∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain) →
                (∀ c ∈ sys.circuits.toList,
                    c.stage2Width = Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize * M.extData.d) →
                  ∀ (w : Exec.Stark.ShardWitness F) (init : σ),
                    Exec.Stark.shardWitnessOk sys w = true →
                      Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree F EF) w = true →
                        (∀ p ∈ (Stark.activeIndices w.active).zipIdx,
                            (sys.circuits.getD p.1 default).quotientFitsOk (w.logDegrees.getD p.2 0) = true) →
                          Exec.Stark.ZerosHold M sys T w →
                            Stark.Model.Balanced
                                (Exec.Stark.honestBatchItems M sys T { shards := #[w], messages := #[] }) →
                              Exec.Stark.BatchDenominatorsOk M sys T { shards := #[w], messages := #[] }
                                  (M.ext.toModel
                                    (Exec.Stark.honestSingleLookup M sys commitIn chal w
                                        (Exec.Stark.honestShardPolys M sys T w) init).1)
                                  (M.ext.toModel
                                    (Exec.Stark.honestSingleLookup M sys commitIn chal w
                                          (Exec.Stark.honestShardPolys M sys T w) init).2.1) →
                                Exec.Stark.ShardPointsGoodU M sys w
                                    (M.ext.toModel
                                      (Exec.Stark.honestSingleZeta M sys T commitIn chal prover.prove w
                                        (Exec.Stark.honestShardPolys M sys T w) init)) →
                                  autoParam
                                      (Exec.Stark.ShardPreAt M sys T commitIn chal prover w
                                        (Exec.Stark.honestShardPolys M sys T w)
                                        (Exec.Stark.honestSingleLookup M sys commitIn chal w
                                              (Exec.Stark.honestShardPolys M sys T w) init).2.2
                                        (Exec.Stark.honestSingleLookup M sys commitIn chal w
                                            (Exec.Stark.honestShardPolys M sys T w) init).1
                                        (Exec.Stark.honestSingleLookup M sys commitIn chal w
                                              (Exec.Stark.honestShardPolys M sys T w) init).2.1)
                                      Exec.Stark.verifyTensorOf_complete._auto_1 →
                                    Exec.Stark.verifyTensorOf multiArity inputMmcs friMmcs chal init sys w.claims
                                        (Exec.Stark.honestSingleProof M sys T commitIn chal prover.prove w
                                          (Exec.Stark.honestShardPolys M sys T w) init) =
                                      true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.verifyTensorOf_complete

/--
info: 'Cryptix.CertiFRI.Exec.Stark.verifyTensorOf_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.verifyTensorOf_complete

/--
info: @Exec.Stark.checkAfterChallengesTensorOf_honest : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) [inst_6 : Inhabited D]
  (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D)
  (commitIn : List (Merkle.Matrix F) → D)
  (prover : Exec.Stark.PcsProver M commitIn (Exec.Stark.pinnedPcsCheck multiArity inputMmcs friMmcs chal)),
  sys.FixedOk →
    Exec.Stark.rankOk sys = true →
      Exec.Stark.fixedTraceOk sys T = true →
        (sys.preprocessedCommit =
            if Exec.Stark.fixedCircuits sys = [] then none else some (commitIn (Exec.Stark.fixedMatsF M sys T))) →
          ∀ (w : Exec.Stark.ShardWitness F) (P : Exec.Stark.ShardPolys K),
            Exec.Stark.shardWitnessOk sys w = true →
              Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree F EF) w = true →
                ∀ (s : σ) (β γ : EF),
                  Exec.Stark.ShardPolys.Honest M sys T w P (M.ext.toModel β) (M.ext.toModel γ)
                      (M.ext.toModel (Stark.claimsAccumulator β γ w.claims).2) →
                    Exec.Stark.ShardPointsGoodU M sys w
                        (M.ext.toModel
                          (Stark.mainChallenges chal s
                              (Exec.Stark.honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β
                                γ)).zeta) →
                      autoParam (Exec.Stark.ShardPreAt M sys T commitIn chal prover w P s β γ)
                          Exec.Stark.checkAfterChallengesTensorOf_honest._auto_1 →
                        Stark.shapeOk sys
                              (Exec.Stark.honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β γ) =
                            true ∧
                          Exec.Stark.checkAfterChallengesTensorOf multiArity inputMmcs friMmcs chal sys
                              (Exec.Stark.honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β γ) s β γ
                              (Stark.claimsAccumulator β γ w.claims).2 =
                            true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.checkAfterChallengesTensorOf_honest

/--
info: 'Cryptix.CertiFRI.Exec.Stark.checkAfterChallengesTensorOf_honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.checkAfterChallengesTensorOf_honest

/--
info: def Cryptix.CertiFRI.Exec.Stark.ShardPreAt : {σ F EF D K : Type} →
  [inst : FieldOps F] →
    [inst_1 : FieldOps EF] →
      [inst_2 : TwoAdicOps F] →
        [inst_3 : ExtensionOps F EF] →
          [inst_4 : Field K] →
            (M : Exec.Stark.StarkModel F EF K) →
              Stark.System F D →
                Exec.Stark.FixedTrace F →
                  {IP CP : Type} →
                    {check : σ → FriParams → Array (CommitmentOpening EF D) → FriProof F EF D IP CP → Bool} →
                      (commitIn : List (Merkle.Matrix F) → D) →
                        Challenger σ F EF D →
                          Exec.Stark.PcsProver M commitIn check →
                            Exec.Stark.ShardWitness F → Exec.Stark.ShardPolys K → σ → EF → EF → Prop :=
fun {σ F EF D K} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] M sys T {IP CP} {check}
    commitIn chal prover w P s β γ =>
  prover.pre
    (Stark.mainChallenges chal s
        (Exec.Stark.honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β γ)).state
    sys.fri
    (Exec.Stark.shardCommitted M sys T w P (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (Stark.claimsAccumulator β γ w.claims).2)
      (M.ext.toModel
        (Stark.mainChallenges chal s
            (Exec.Stark.honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β γ)).alpha))
    (Stark.openingClaims sys (Exec.Stark.honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β γ)
      (Stark.mainChallenges chal s
          (Exec.Stark.honestShardProofUnpinned M sys T commitIn chal prover.prove w P s β γ)).zeta)
-/
#guard_msgs in
#print Cryptix.CertiFRI.Exec.Stark.ShardPreAt

/--
info: 'Cryptix.CertiFRI.Exec.Stark.ShardPreAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.ShardPreAt

/--
info: @Exec.Stark.honestSingleProof : {σ F EF D K : Type} →
  [inst : FieldOps F] →
    [inst_1 : FieldOps EF] →
      [inst_2 : TwoAdicOps F] →
        [inst_3 : ExtensionOps F EF] →
          [inst_4 : Field K] →
            Exec.Stark.StarkModel F EF K →
              Stark.System F D →
                Exec.Stark.FixedTrace F →
                  (List (Merkle.Matrix F) → D) →
                    Challenger σ F EF D →
                      {IP CP : Type} →
                        (σ → FriParams → Exec.Committed F K → Array (CommitmentOpening EF D) → FriProof F EF D IP CP) →
                          Exec.Stark.ShardWitness F → Exec.Stark.ShardPolys K → σ → Stark.Proof F EF D IP CP
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.honestSingleProof

/--
info: 'Cryptix.CertiFRI.Exec.Stark.honestSingleProof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.honestSingleProof

/--
info: P3.CompleteSingle.honestCompactSingle : Stark.Profile →
  (P3.DomainSep.KeyedInput → P3.Digest) →
    P3.Wire.Key →
      Stark.System P3.Goldilocks P3.Digest →
        Exec.Stark.FixedTrace P3.Goldilocks →
          Exec.Stark.ShardWitness P3.Goldilocks → (P3.ChallengerState → ℕ → P3.Goldilocks) → P3.Wire.ShardProof
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteSingle.honestCompactSingle

/--
info: 'Cryptix.CertiFRI.P3.CompleteSingle.honestCompactSingle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteSingle.honestCompactSingle

/--
info: P3.CompleteSingle.compactFits_honestCompactSingle : ∀ (P : Stark.Profile),
  P.multiArity = true →
    ∀ (G : P3.DomainSep.KeyedInput → P3.Digest) {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
      key.toSystem = some sys →
        Exec.Stark.rankOk sys = true →
          ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks),
            Exec.Stark.fixedTraceOk sys T = true →
              (sys.preprocessedCommit.isNone = true ↔ Exec.Stark.fixedCircuits sys = []) →
                ∀ (w : Exec.Stark.ShardWitness P3.Goldilocks),
                  Exec.Stark.shardWitnessOk sys w = true →
                    Exec.Stark.pcsShapeOkU sys 3 w = true →
                      P3.HonestCompact.compactWitnessOk sys w = true →
                        P3.HonestWire.shardWitnessWireOk w = true →
                          ∀ (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
                            P3.Wire.CompactFits key.compactShape
                              (P3.CompleteSingle.honestCompactSingle P G key sys T w grind)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteSingle.compactFits_honestCompactSingle

/--
info: 'Cryptix.CertiFRI.P3.CompleteSingle.compactFits_honestCompactSingle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteSingle.compactFits_honestCompactSingle

/--
info: P3.CompleteSingle.decodeCompactV6_honestCompactSingle : ∀ (P : Stark.Profile),
  P.multiArity = true →
    ∀ (G : P3.DomainSep.KeyedInput → P3.Digest) {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
      key.toSystem = some sys →
        Exec.Stark.rankOk sys = true →
          ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks),
            Exec.Stark.fixedTraceOk sys T = true →
              (sys.preprocessedCommit.isNone = true ↔ Exec.Stark.fixedCircuits sys = []) →
                ∀ (w : Exec.Stark.ShardWitness P3.Goldilocks),
                  Exec.Stark.shardWitnessOk sys w = true →
                    Exec.Stark.pcsShapeOkU sys 3 w = true →
                      P3.HonestCompact.compactWitnessOk sys w = true →
                        P3.HonestWire.shardWitnessWireOk w = true →
                          ∀ (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
                            P3.Wire.decodeCompactV6 key.compactShape
                                (P3.Wire.encodeCompactV6
                                  (P3.CompleteSingle.honestCompactSingle P G key sys T w grind)) =
                              some (P3.CompleteSingle.honestCompactSingle P G key sys T w grind)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteSingle.decodeCompactV6_honestCompactSingle

/--
info: 'Cryptix.CertiFRI.P3.CompleteSingle.decodeCompactV6_honestCompactSingle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteSingle.decodeCompactV6_honestCompactSingle

/--
info: P3.CompleteSingle.verifyCompactSingleBytesOf_complete : ∀ (P : Stark.Profile) (G : P3.DomainSep.KeyedInput → P3.Digest)
  {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          P.stage1Pinning = false →
            P.multiArity = true →
              ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (w : Exec.Stark.ShardWitness P3.Goldilocks)
                (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
                sys.FixedOk →
                  Exec.Stark.rankOk sys = true →
                    Exec.Stark.fixedTraceOk sys T = true →
                      (sys.preprocessedCommit =
                          if Exec.Stark.fixedCircuits sys = [] then none
                          else
                            some
                              (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Single G)
                                (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                        sys.maxLogDegree ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
                          (∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain) →
                            (∀ c ∈ sys.circuits.toList,
                                c.stage2Width =
                                  Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize *
                                    P3.GoldilocksExt3.starkModel.extData.d) →
                              Exec.Stark.shardWitnessOk sys w = true →
                                Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3) w =
                                    true →
                                  (∀ p ∈ (Stark.activeIndices w.active).zipIdx,
                                      (sys.circuits.getD p.1 default).quotientFitsOk (w.logDegrees.getD p.2 0) = true) →
                                    Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T w →
                                      Stark.Model.Balanced
                                          (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T
                                            { shards := #[w], messages := #[] }) →
                                        P3.HonestCompact.compactWitnessOk sys w = true →
                                          P3.HonestWire.shardWitnessWireOk w = true →
                                            P3.HonestChecks.claimsWireOkB w.claims = true →
                                              P3.HonestChecks.witnessPreambleChecks P sys
                                                    { shards := #[w], messages := #[] } =
                                                  true →
                                                (∀ (s : P3.ChallengerState), grind s 0 = 0) →
                                                  P.statementAdmitted sys w.claims #[] = true →
                                                    Exec.Stark.BatchDenominatorsOk P3.GoldilocksExt3.starkModel sys T
                                                        { shards := #[w], messages := #[] }
                                                        (P3.GoldilocksExt3.starkModel.ext.toModel
                                                          (P3.CompleteSingle.honestSingleLookupG G key sys T w).1)
                                                        (P3.GoldilocksExt3.starkModel.ext.toModel
                                                          (P3.CompleteSingle.honestSingleLookupG G key sys T w).2.1) →
                                                      Exec.Stark.ShardPointsGoodU P3.GoldilocksExt3.starkModel sys w
                                                          (P3.GoldilocksExt3.starkModel.ext.toModel
                                                            (P3.CompleteSingle.honestSingleZetaG P G key sys T w
                                                              grind)) →
                                                        (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                            ((P3.ByteOracle.challengerOf P3.DomainSep.v6Single
                                                                      G).checkWitness
                                                                  s bits (grind s bits)).1 =
                                                              true) →
                                                          P.verifyCompactSingleBytesOf G vkBytes
                                                              (P3.Wire.encodeClaims w.claims)
                                                              (P3.Wire.encodeCompactV6
                                                                (P3.CompleteSingle.honestCompactSingle P G key sys T w
                                                                  grind)) =
                                                            true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytesOf_complete

/--
info: 'Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytesOf_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytesOf_complete

/--
info: P3.CompleteSingle.verifyCompactSingleBytes_complete : ∀ (P : Stark.Profile) {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          P.stage1Pinning = false →
            P.multiArity = true →
              ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (w : Exec.Stark.ShardWitness P3.Goldilocks)
                (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
                sys.FixedOk →
                  Exec.Stark.rankOk sys = true →
                    Exec.Stark.fixedTraceOk sys T = true →
                      (sys.preprocessedCommit =
                          if Exec.Stark.fixedCircuits sys = [] then none
                          else
                            some
                              (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Single P3.Encoding.keyedDigest)
                                (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                        sys.maxLogDegree ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
                          (∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain) →
                            (∀ c ∈ sys.circuits.toList,
                                c.stage2Width =
                                  Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize *
                                    P3.GoldilocksExt3.starkModel.extData.d) →
                              Exec.Stark.shardWitnessOk sys w = true →
                                Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3) w =
                                    true →
                                  (∀ p ∈ (Stark.activeIndices w.active).zipIdx,
                                      (sys.circuits.getD p.1 default).quotientFitsOk (w.logDegrees.getD p.2 0) = true) →
                                    Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T w →
                                      Stark.Model.Balanced
                                          (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T
                                            { shards := #[w], messages := #[] }) →
                                        P3.HonestCompact.compactWitnessOk sys w = true →
                                          P3.HonestWire.shardWitnessWireOk w = true →
                                            P3.HonestChecks.claimsWireOkB w.claims = true →
                                              P3.HonestChecks.witnessPreambleChecks P sys
                                                    { shards := #[w], messages := #[] } =
                                                  true →
                                                (∀ (s : P3.ChallengerState), grind s 0 = 0) →
                                                  P.statementAdmitted sys w.claims #[] = true →
                                                    Exec.Stark.BatchDenominatorsOk P3.GoldilocksExt3.starkModel sys T
                                                        { shards := #[w], messages := #[] }
                                                        (P3.GoldilocksExt3.starkModel.ext.toModel
                                                          (P3.CompleteSingle.honestSingleLookupG P3.Encoding.keyedDigest
                                                              key sys T w).1)
                                                        (P3.GoldilocksExt3.starkModel.ext.toModel
                                                          (P3.CompleteSingle.honestSingleLookupG P3.Encoding.keyedDigest
                                                                key sys T w).2.1) →
                                                      Exec.Stark.ShardPointsGoodU P3.GoldilocksExt3.starkModel sys w
                                                          (P3.GoldilocksExt3.starkModel.ext.toModel
                                                            (P3.CompleteSingle.honestSingleZetaG P
                                                              P3.Encoding.keyedDigest key sys T w grind)) →
                                                        (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                            ((P3.ByteOracle.challengerOf P3.DomainSep.v6Single
                                                                      P3.Encoding.keyedDigest).checkWitness
                                                                  s bits (grind s bits)).1 =
                                                              true) →
                                                          P.verifyCompactSingleBytes vkBytes
                                                              (P3.Wire.encodeClaims w.claims)
                                                              (P3.Wire.encodeCompactV6
                                                                (P3.CompleteSingle.honestCompactSingle P
                                                                  P3.Encoding.keyedDigest key sys T w grind)) =
                                                            true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete

/--
info: 'Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete

/--
info: P3.CompleteSingle.verifyCompactSingleBytesOf_complete_except : ∀ (P : Stark.Profile) {vkBytes : ByteArray}
  {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          P.stage1Pinning = false →
            P.multiArity = true →
              ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (w : Exec.Stark.ShardWitness P3.Goldilocks)
                (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
                sys.FixedOk →
                  Exec.Stark.rankOk sys = true →
                    Exec.Stark.fixedTraceOk sys T = true →
                      sys.maxLogDegree ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
                        (∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain) →
                          (∀ c ∈ sys.circuits.toList,
                              c.stage2Width =
                                Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize *
                                  P3.GoldilocksExt3.starkModel.extData.d) →
                            Exec.Stark.shardWitnessOk sys w = true →
                              Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3) w =
                                  true →
                                (∀ p ∈ (Stark.activeIndices w.active).zipIdx,
                                    (sys.circuits.getD p.1 default).quotientFitsOk (w.logDegrees.getD p.2 0) = true) →
                                  Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T w →
                                    Stark.Model.Balanced
                                        (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T
                                          { shards := #[w], messages := #[] }) →
                                      P3.HonestCompact.compactWitnessOk sys w = true →
                                        P3.HonestWire.shardWitnessWireOk w = true →
                                          P3.HonestChecks.claimsWireOkB w.claims = true →
                                            P3.HonestChecks.witnessPreambleChecks P sys
                                                  { shards := #[w], messages := #[] } =
                                                true →
                                              (∀ (s : P3.ChallengerState), grind s 0 = 0) →
                                                P.statementAdmitted sys w.claims #[] = true →
                                                  (∀ (G : P3.DomainSep.KeyedInput → P3.Digest),
                                                      (sys.preprocessedCommit =
                                                          if Exec.Stark.fixedCircuits sys = [] then none
                                                          else
                                                            some
                                                              (Merkle.root
                                                                (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Single G)
                                                                (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys
                                                                  T))) →
                                                        (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                            ((P3.ByteOracle.challengerOf P3.DomainSep.v6Single
                                                                      G).checkWitness
                                                                  s bits (grind s bits)).1 =
                                                              true) →
                                                          Exec.Stark.ChallengesGoodU P3.GoldilocksExt3.starkModel sys T
                                                              { shards := #[w], messages := #[] }
                                                              (P3.CompleteSingle.honestChallengeTupleSingle P G key sys
                                                                T w grind) →
                                                            P.verifyCompactSingleBytesOf G vkBytes
                                                                (P3.Wire.encodeClaims w.claims)
                                                                (P3.Wire.encodeCompactV6
                                                                  (P3.CompleteSingle.honestCompactSingle P G key sys T w
                                                                    grind)) =
                                                              true) ∧
                                                    Oracle.FractionLE
                                                      (fun c =>
                                                        ¬Exec.Stark.ChallengesGoodU P3.GoldilocksExt3.starkModel sys T
                                                            { shards := #[w], messages := #[] } c)
                                                      (↑((List.map Prod.snd
                                                                (Exec.Stark.honestBatchItems
                                                                  P3.GoldilocksExt3.starkModel sys T
                                                                  { shards := #[w], messages := #[] })).length +
                                                            ∑ h,
                                                              Stark.Model.pointBadCount sys.fri.logBlowup
                                                                (Exec.Stark.shardKsU sys
                                                                  ({ shards := #[w], messages := #[] }.shardAt ↑h)
                                                                  P3.GoldilocksExt3.starkModel.extData.d)) /
                                                        ↑(Fintype.card P3.Fp3Model))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytesOf_complete_except

/--
info: 'Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytesOf_complete_except' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytesOf_complete_except

/--
info: P3.CompleteSingle.verifyCompactSingleBytesOf_complete_pow : ∀ (P : Stark.Profile)
  {G Gb : P3.DomainSep.KeyedInput → P3.Digest},
  P3.ByteOracle.baseHasherOf P3.DomainSep.v6Single G = P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch Gb →
    P3.ByteOracle.ext3HasherOf P3.DomainSep.v6Single G = P3.ByteOracle.ext3HasherOf P3.DomainSep.v6Batch Gb →
      P3.ByteOracle.challengerOf P3.DomainSep.v6Single G = P3.ByteOracle.challengerOf P3.DomainSep.v6Batch Gb →
        ∀ {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
          P3.Wire.decodeKey vkBytes = some key →
            key.toSystem = some sys →
              sys.fri = P.fri →
                P.zk = false →
                  P.stage1Pinning = false →
                    P.multiArity = true →
                      ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (w : Exec.Stark.ShardWitness P3.Goldilocks)
                        (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
                        sys.FixedOk →
                          Exec.Stark.rankOk sys = true →
                            Exec.Stark.fixedTraceOk sys T = true →
                              (sys.preprocessedCommit =
                                  if Exec.Stark.fixedCircuits sys = [] then none
                                  else
                                    some
                                      (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch Gb)
                                        (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                                sys.maxLogDegree ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
                                  (∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain) →
                                    (∀ c ∈ sys.circuits.toList,
                                        c.stage2Width =
                                          Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize *
                                            P3.GoldilocksExt3.starkModel.extData.d) →
                                      Exec.Stark.shardWitnessOk sys w = true →
                                        Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                              w =
                                            true →
                                          (∀ p ∈ (Stark.activeIndices w.active).zipIdx,
                                              (sys.circuits.getD p.1 default).quotientFitsOk (w.logDegrees.getD p.2 0) =
                                                true) →
                                            Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T w →
                                              Stark.Model.Balanced
                                                  (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T
                                                    { shards := #[w], messages := #[] }) →
                                                P3.HonestCompact.compactWitnessOk sys w = true →
                                                  P3.HonestWire.shardWitnessWireOk w = true →
                                                    P3.HonestChecks.claimsWireOkB w.claims = true →
                                                      P3.HonestChecks.witnessPreambleChecks P sys
                                                            { shards := #[w], messages := #[] } =
                                                          true →
                                                        (∀ (s : P3.ChallengerState), grind s 0 = 0) →
                                                          P.statementAdmitted sys w.claims #[] = true →
                                                            Exec.Stark.BatchDenominatorsOk P3.GoldilocksExt3.starkModel
                                                                sys T { shards := #[w], messages := #[] }
                                                                (P3.GoldilocksExt3.starkModel.ext.toModel
                                                                  (Exec.Stark.honestSingleLookup
                                                                      P3.GoldilocksExt3.starkModel sys
                                                                      (Merkle.root
                                                                        (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                          Gb))
                                                                      (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                        Gb)
                                                                      w
                                                                      (Exec.Stark.honestShardPolys
                                                                        P3.GoldilocksExt3.starkModel sys T w)
                                                                      (P3.v6SingleInit key)).1)
                                                                (P3.GoldilocksExt3.starkModel.ext.toModel
                                                                  (Exec.Stark.honestSingleLookup
                                                                        P3.GoldilocksExt3.starkModel sys
                                                                        (Merkle.root
                                                                          (P3.ByteOracle.baseHasherOf
                                                                            P3.DomainSep.v6Batch Gb))
                                                                        (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                          Gb)
                                                                        w
                                                                        (Exec.Stark.honestShardPolys
                                                                          P3.GoldilocksExt3.starkModel sys T w)
                                                                        (P3.v6SingleInit key)).2.1) →
                                                              Exec.Stark.ShardPointsGoodU P3.GoldilocksExt3.starkModel
                                                                  sys w
                                                                  (P3.GoldilocksExt3.starkModel.ext.toModel
                                                                    (Exec.Stark.honestSingleZeta
                                                                      P3.GoldilocksExt3.starkModel sys T
                                                                      (Merkle.root
                                                                        (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                          Gb))
                                                                      (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                        Gb)
                                                                      (Exec.Stark.tensorPcsProve
                                                                        P3.GoldilocksExt3.starkModel P.multiArity
                                                                        (Exec.HonestMmcs.pruned
                                                                          (P3.ByteOracle.baseHasherOf
                                                                            P3.DomainSep.v6Batch Gb))
                                                                        (Exec.HonestMmcs.pruned
                                                                          (P3.ByteOracle.ext3HasherOf
                                                                            P3.DomainSep.v6Batch Gb))
                                                                        (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                          Gb)
                                                                        grind)
                                                                      w
                                                                      (Exec.Stark.honestShardPolys
                                                                        P3.GoldilocksExt3.starkModel sys T w)
                                                                      (P3.v6SingleInit key))) →
                                                                Exec.Stark.ShardPreAt P3.GoldilocksExt3.starkModel sys T
                                                                    (Exec.HonestMmcs.pruned
                                                                        (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                          Gb)).commit
                                                                    (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch Gb)
                                                                    (P3.Complete.powProver P Gb grind) w
                                                                    (Exec.Stark.honestShardPolys
                                                                      P3.GoldilocksExt3.starkModel sys T w)
                                                                    (Exec.Stark.honestSingleLookup
                                                                          P3.GoldilocksExt3.starkModel sys
                                                                          (Merkle.root
                                                                            (P3.ByteOracle.baseHasherOf
                                                                              P3.DomainSep.v6Batch Gb))
                                                                          (P3.ByteOracle.challengerOf
                                                                            P3.DomainSep.v6Batch Gb)
                                                                          w
                                                                          (Exec.Stark.honestShardPolys
                                                                            P3.GoldilocksExt3.starkModel sys T w)
                                                                          (P3.v6SingleInit key)).2.2
                                                                    (Exec.Stark.honestSingleLookup
                                                                        P3.GoldilocksExt3.starkModel sys
                                                                        (Merkle.root
                                                                          (P3.ByteOracle.baseHasherOf
                                                                            P3.DomainSep.v6Batch Gb))
                                                                        (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                          Gb)
                                                                        w
                                                                        (Exec.Stark.honestShardPolys
                                                                          P3.GoldilocksExt3.starkModel sys T w)
                                                                        (P3.v6SingleInit key)).1
                                                                    (Exec.Stark.honestSingleLookup
                                                                          P3.GoldilocksExt3.starkModel sys
                                                                          (Merkle.root
                                                                            (P3.ByteOracle.baseHasherOf
                                                                              P3.DomainSep.v6Batch Gb))
                                                                          (P3.ByteOracle.challengerOf
                                                                            P3.DomainSep.v6Batch Gb)
                                                                          w
                                                                          (Exec.Stark.honestShardPolys
                                                                            P3.GoldilocksExt3.starkModel sys T w)
                                                                          (P3.v6SingleInit key)).2.1 →
                                                                  P.verifyCompactSingleBytesOf G vkBytes
                                                                      (P3.Wire.encodeClaims w.claims)
                                                                      (P3.Wire.encodeCompactV6
                                                                        (P3.CompleteSingle.honestSingleBatch P Gb key
                                                                          sys T w grind)) =
                                                                    true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytesOf_complete_pow

/--
info: 'Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytesOf_complete_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytesOf_complete_pow

/--
info: P3.CompleteSingle.honestCompactSingle_eq_batch : ∀ (P : Stark.Profile) {G Gb : P3.DomainSep.KeyedInput → P3.Digest},
  P3.ByteOracle.baseHasherOf P3.DomainSep.v6Single G = P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch Gb →
    P3.ByteOracle.ext3HasherOf P3.DomainSep.v6Single G = P3.ByteOracle.ext3HasherOf P3.DomainSep.v6Batch Gb →
      P3.ByteOracle.challengerOf P3.DomainSep.v6Single G = P3.ByteOracle.challengerOf P3.DomainSep.v6Batch Gb →
        ∀ (key : P3.Wire.Key) (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks)
          (w : Exec.Stark.ShardWitness P3.Goldilocks) (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
          P3.CompleteSingle.honestCompactSingle P G key sys T w grind =
            P3.CompleteSingle.honestSingleBatch P Gb key sys T w grind
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteSingle.honestCompactSingle_eq_batch

/--
info: 'Cryptix.CertiFRI.P3.CompleteSingle.honestCompactSingle_eq_batch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteSingle.honestCompactSingle_eq_batch

/--
info: P3.CompleteSingle.singleStartState : Stark.System P3.Goldilocks P3.Digest →
  Exec.Stark.FixedTrace P3.Goldilocks →
    P3.Wire.Key → Exec.Stark.ShardWitness P3.Goldilocks → (P3.DomainSep.KeyedInput → P3.Digest) → P3.ChallengerState
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteSingle.singleStartState

/--
info: 'Cryptix.CertiFRI.P3.CompleteSingle.singleStartState' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteSingle.singleStartState

/--
info: P3.CompleteSingle.honestRunSingle : Stark.System P3.Goldilocks P3.Digest →
  Exec.Stark.FixedTrace P3.Goldilocks →
    P3.Wire.Key →
      Exec.Stark.ShardWitness P3.Goldilocks →
        Stark.Profile → ℕ → (P3.DomainSep.KeyedInput → P3.Digest) → Oracle.OracleComp P3.ByteOracle.ByteAns Bool
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteSingle.honestRunSingle

/--
info: 'Cryptix.CertiFRI.P3.CompleteSingle.honestRunSingle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteSingle.honestRunSingle

/--
info: @P3.CompleteSingle.verifyCompactSingleBytes_complete_final : ∀ {P : Stark.Profile},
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
                                ∀ (w : Exec.Stark.ShardWitness P3.Goldilocks),
                                  Exec.Stark.shardWitnessOk sys w = true →
                                    Exec.Stark.pcsShapeOkU sys 3 w = true →
                                      P3.HonestCompact.compactWitnessOk sys w = true →
                                        P3.HonestChecks.witnessPreambleChecks P sys
                                              { shards := #[w], messages := #[] } =
                                            true →
                                          P.statementAdmitted sys w.claims #[] = true →
                                            P3.HonestWire.shardWitnessWireOk w = true →
                                              P3.HonestChecks.claimsWireOkB w.claims = true →
                                                Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T w →
                                                  Stark.Model.Balanced
                                                      (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T
                                                        { shards := #[w], messages := #[] }) →
                                                    ∀ (W : ℕ),
                                                      1 ≤ W →
                                                        W ≤ P3.Goldilocks.order →
                                                          ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
                                                            (sys.preprocessedCommit =
                                                                if Exec.Stark.fixedCircuits sys = [] then none
                                                                else
                                                                  some
                                                                    (Merkle.root
                                                                      (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                        GM)
                                                                      (Exec.Stark.fixedMatsF
                                                                        P3.GoldilocksExt3.starkModel sys T))) →
                                                              (P3.CompleteSingle.honestRunSingle sys T key w P W
                                                                      GM).QueryBound
                                                                  (P3.HonestRunBound.runQueries 1 +
                                                                    P3.HonestRunPow.powQueriesU sys
                                                                      { shards := #[w], messages := #[] } W true) ∧
                                                                Oracle.OracleComp.prob (fun b x => b = false)
                                                                      (P3.CompleteSingle.honestRunSingle sys T key w P W
                                                                        GM)
                                                                      [] ≤
                                                                    P3.HonestRunBound.idealUnpinned sys T
                                                                          { shards := #[w], messages := #[] } +
                                                                        (↑(P3.PowProgram.friSamples true P.fri
                                                                                (Exec.Stark.starkShape sys 3 w.active
                                                                                  w.logDegrees)) *
                                                                            (3 * P3.HonestRunIdeal.rejE) +
                                                                          P3.PowProgram.powFail W P.fri.queryPowBits) +
                                                                      P3.HonestRunBound.collisionBound
                                                                        (P3.HonestRunBound.runQueries 1 +
                                                                          P3.HonestRunPow.powQueriesU sys
                                                                            { shards := #[w], messages := #[] } W
                                                                            true) ∧
                                                                  ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                                    Oracle.OracleComp.run (P3.OracleRename.mixS GM GT)
                                                                          (P3.CompleteSingle.honestRunSingle sys T key w
                                                                            P W GM) =
                                                                        true →
                                                                      P.verifyCompactSingleBytesOf
                                                                          (P3.OracleRename.mixS GM GT) vkBytes
                                                                          (P3.Wire.encodeClaims w.claims)
                                                                          (P3.Wire.encodeCompactV6
                                                                            (P3.CompleteSingle.honestCompactSingle P
                                                                              (P3.OracleRename.mixS GM GT) key sys T w
                                                                              fun s b =>
                                                                              P3.PowSearch.grindList
                                                                                (P3.ByteOracle.challengerOf
                                                                                  P3.DomainSep.v6Single
                                                                                  (P3.OracleRename.mixS GM GT))
                                                                                (P3.HonestRunPow.candsOf W) 0 s b)) =
                                                                        true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete_final

/--
info: 'Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete_final

/--
info: @P3.CompleteSingle.verifyCompactSingleBytes_complete_final_ep1Balanced : ∀ {P : Stark.Profile},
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
                              ∀ (w : Exec.Stark.ShardWitness P3.Goldilocks),
                                Exec.Stark.shardWitnessOk sys w = true →
                                  Exec.Stark.pcsShapeOkU sys 3 w = true →
                                    P3.HonestCompact.compactWitnessOk sys w = true →
                                      P3.HonestChecks.witnessPreambleChecks P sys { shards := #[w], messages := #[] } =
                                          true →
                                        P.statementAdmitted sys w.claims #[] = true →
                                          P3.HonestWire.shardWitnessWireOk w = true →
                                            P3.HonestChecks.claimsWireOkB w.claims = true →
                                              Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T w →
                                                Stark.Model.Balanced
                                                    (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T
                                                      { shards := #[w], messages := #[] }) →
                                                  ∀ (W : ℕ),
                                                    1 ≤ W →
                                                      W ≤ P3.Goldilocks.order →
                                                        ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
                                                          (sys.preprocessedCommit =
                                                              if Exec.Stark.fixedCircuits sys = [] then none
                                                              else
                                                                some
                                                                  (Merkle.root
                                                                    (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch GM)
                                                                    (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel
                                                                      sys T))) →
                                                            (P3.CompleteSingle.honestRunSingle sys T key w P W
                                                                    GM).QueryBound
                                                                (P3.HonestRunBound.runQueries 1 +
                                                                  P3.HonestRunPow.powQueriesU sys
                                                                    { shards := #[w], messages := #[] } W true) ∧
                                                              Oracle.OracleComp.prob (fun b x => b = false)
                                                                    (P3.CompleteSingle.honestRunSingle sys T key w P W
                                                                      GM)
                                                                    [] ≤
                                                                  P3.HonestRunBound.idealUnpinned sys T
                                                                        { shards := #[w], messages := #[] } +
                                                                      (↑(P3.PowProgram.friSamples true
                                                                              FriParams.compact400KBBalanced
                                                                              (Exec.Stark.starkShape sys 3 w.active
                                                                                w.logDegrees)) *
                                                                          (3 * P3.HonestRunIdeal.rejE) +
                                                                        P3.PowProgram.powFail W 28) +
                                                                    P3.HonestRunBound.collisionBound
                                                                      (P3.HonestRunBound.runQueries 1 +
                                                                        P3.HonestRunPow.powQueriesU sys
                                                                          { shards := #[w], messages := #[] } W true) ∧
                                                                ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                                  Oracle.OracleComp.run (P3.OracleRename.mixS GM GT)
                                                                        (P3.CompleteSingle.honestRunSingle sys T key w P
                                                                          W GM) =
                                                                      true →
                                                                    P.verifyCompactSingleBytesOf
                                                                        (P3.OracleRename.mixS GM GT) vkBytes
                                                                        (P3.Wire.encodeClaims w.claims)
                                                                        (P3.Wire.encodeCompactV6
                                                                          (P3.CompleteSingle.honestCompactSingle P
                                                                            (P3.OracleRename.mixS GM GT) key sys T w
                                                                            fun s b =>
                                                                            P3.PowSearch.grindList
                                                                              (P3.ByteOracle.challengerOf
                                                                                P3.DomainSep.v6Single
                                                                                (P3.OracleRename.mixS GM GT))
                                                                              (P3.HonestRunPow.candsOf W) 0 s b)) =
                                                                      true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete_final_ep1Balanced

/--
info: 'Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete_final_ep1Balanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete_final_ep1Balanced

/--
info: @P3.CompleteSingle.verifyCompactSingleBytes_complete_final_ep1UltraZk : ∀ {P : Stark.Profile},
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
                              ∀ (w : Exec.Stark.ShardWitness P3.Goldilocks),
                                Exec.Stark.shardWitnessOk sys w = true →
                                  Exec.Stark.pcsShapeOkU sys 3 w = true →
                                    P3.HonestCompact.compactWitnessOk sys w = true →
                                      P3.HonestChecks.witnessPreambleChecks P sys { shards := #[w], messages := #[] } =
                                          true →
                                        P.statementAdmitted sys w.claims #[] = true →
                                          P3.HonestWire.shardWitnessWireOk w = true →
                                            P3.HonestChecks.claimsWireOkB w.claims = true →
                                              Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T w →
                                                Stark.Model.Balanced
                                                    (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T
                                                      { shards := #[w], messages := #[] }) →
                                                  ∀ (W : ℕ),
                                                    1 ≤ W →
                                                      W ≤ P3.Goldilocks.order →
                                                        ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
                                                          (sys.preprocessedCommit =
                                                              if Exec.Stark.fixedCircuits sys = [] then none
                                                              else
                                                                some
                                                                  (Merkle.root
                                                                    (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch GM)
                                                                    (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel
                                                                      sys T))) →
                                                            (P3.CompleteSingle.honestRunSingle sys T key w P W
                                                                    GM).QueryBound
                                                                (P3.HonestRunBound.runQueries 1 +
                                                                  P3.HonestRunPow.powQueriesU sys
                                                                    { shards := #[w], messages := #[] } W true) ∧
                                                              Oracle.OracleComp.prob (fun b x => b = false)
                                                                    (P3.CompleteSingle.honestRunSingle sys T key w P W
                                                                      GM)
                                                                    [] ≤
                                                                  P3.HonestRunBound.idealUnpinned sys T
                                                                        { shards := #[w], messages := #[] } +
                                                                      (↑(P3.PowProgram.friSamples true
                                                                              FriParams.ultraCompact400KBZk
                                                                              (Exec.Stark.starkShape sys 3 w.active
                                                                                w.logDegrees)) *
                                                                          (3 * P3.HonestRunIdeal.rejE) +
                                                                        P3.PowProgram.powFail W 30) +
                                                                    P3.HonestRunBound.collisionBound
                                                                      (P3.HonestRunBound.runQueries 1 +
                                                                        P3.HonestRunPow.powQueriesU sys
                                                                          { shards := #[w], messages := #[] } W true) ∧
                                                                ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                                  Oracle.OracleComp.run (P3.OracleRename.mixS GM GT)
                                                                        (P3.CompleteSingle.honestRunSingle sys T key w P
                                                                          W GM) =
                                                                      true →
                                                                    P.verifyCompactSingleBytesOf
                                                                        (P3.OracleRename.mixS GM GT) vkBytes
                                                                        (P3.Wire.encodeClaims w.claims)
                                                                        (P3.Wire.encodeCompactV6
                                                                          (P3.CompleteSingle.honestCompactSingle P
                                                                            (P3.OracleRename.mixS GM GT) key sys T w
                                                                            fun s b =>
                                                                            P3.PowSearch.grindList
                                                                              (P3.ByteOracle.challengerOf
                                                                                P3.DomainSep.v6Single
                                                                                (P3.OracleRename.mixS GM GT))
                                                                              (P3.HonestRunPow.candsOf W) 0 s b)) =
                                                                      true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete_final_ep1UltraZk

/--
info: 'Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete_final_ep1UltraZk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete_final_ep1UltraZk

/--
info: @P3.CompleteSingle.verifyCompactSingleBytes_complete_final_ep1Fast : ∀ {P : Stark.Profile},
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
                              ∀ (w : Exec.Stark.ShardWitness P3.Goldilocks),
                                Exec.Stark.shardWitnessOk sys w = true →
                                  Exec.Stark.pcsShapeOkU sys 3 w = true →
                                    P3.HonestCompact.compactWitnessOk sys w = true →
                                      P3.HonestChecks.witnessPreambleChecks P sys { shards := #[w], messages := #[] } =
                                          true →
                                        P.statementAdmitted sys w.claims #[] = true →
                                          P3.HonestWire.shardWitnessWireOk w = true →
                                            P3.HonestChecks.claimsWireOkB w.claims = true →
                                              Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T w →
                                                Stark.Model.Balanced
                                                    (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T
                                                      { shards := #[w], messages := #[] }) →
                                                  ∀ (W : ℕ),
                                                    1 ≤ W →
                                                      W ≤ P3.Goldilocks.order →
                                                        ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
                                                          (sys.preprocessedCommit =
                                                              if Exec.Stark.fixedCircuits sys = [] then none
                                                              else
                                                                some
                                                                  (Merkle.root
                                                                    (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch GM)
                                                                    (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel
                                                                      sys T))) →
                                                            (P3.CompleteSingle.honestRunSingle sys T key w P W
                                                                    GM).QueryBound
                                                                (P3.HonestRunBound.runQueries 1 +
                                                                  P3.HonestRunPow.powQueriesU sys
                                                                    { shards := #[w], messages := #[] } W true) ∧
                                                              Oracle.OracleComp.prob (fun b x => b = false)
                                                                    (P3.CompleteSingle.honestRunSingle sys T key w P W
                                                                      GM)
                                                                    [] ≤
                                                                  P3.HonestRunBound.idealUnpinned sys T
                                                                        { shards := #[w], messages := #[] } +
                                                                      (↑(P3.PowProgram.friSamples true
                                                                              FriParams.compact400KBFast
                                                                              (Exec.Stark.starkShape sys 3 w.active
                                                                                w.logDegrees)) *
                                                                          (3 * P3.HonestRunIdeal.rejE) +
                                                                        P3.PowProgram.powFail W 24) +
                                                                    P3.HonestRunBound.collisionBound
                                                                      (P3.HonestRunBound.runQueries 1 +
                                                                        P3.HonestRunPow.powQueriesU sys
                                                                          { shards := #[w], messages := #[] } W true) ∧
                                                                ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                                  Oracle.OracleComp.run (P3.OracleRename.mixS GM GT)
                                                                        (P3.CompleteSingle.honestRunSingle sys T key w P
                                                                          W GM) =
                                                                      true →
                                                                    P.verifyCompactSingleBytesOf
                                                                        (P3.OracleRename.mixS GM GT) vkBytes
                                                                        (P3.Wire.encodeClaims w.claims)
                                                                        (P3.Wire.encodeCompactV6
                                                                          (P3.CompleteSingle.honestCompactSingle P
                                                                            (P3.OracleRename.mixS GM GT) key sys T w
                                                                            fun s b =>
                                                                            P3.PowSearch.grindList
                                                                              (P3.ByteOracle.challengerOf
                                                                                P3.DomainSep.v6Single
                                                                                (P3.OracleRename.mixS GM GT))
                                                                              (P3.HonestRunPow.candsOf W) 0 s b)) =
                                                                      true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete_final_ep1Fast

/--
info: 'Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete_final_ep1Fast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompleteSingle.verifyCompactSingleBytes_complete_final_ep1Fast

end Cryptix.CertiFRI.Audit128
