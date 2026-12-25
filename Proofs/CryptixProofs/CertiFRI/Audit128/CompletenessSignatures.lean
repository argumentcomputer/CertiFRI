import CryptixProofs.CertiFRI.Audit128.CompleteFinal
import CryptixProofs.CertiFRI.Audit128.Completeness
import CryptixProofs.CertiFRI.Audit128.CompletenessProb
import CryptixProofs.CertiFRI.Audit128.CompletenessUnpinned

/-!
# Signature locks for the completeness theorems

For every constant whose axioms `Audit128/Completeness.lean`, `Audit128/CompletenessUnpinned.lean`,
`Audit128/CompletenessProb.lean` and `Audit128/CompleteFinal.lean` pins, `#check` locks its full
statement; for a predicate or an inductive type, `#print` locks its body. A change that weakens
a statement, adds a hypothesis or changes a predicate breaks this file. The locks are generated
by `scripts/gen-locks.sh`, and `scripts/check-locks.sh` checks that every constant pinned under
`Audit128/` is locked.
-/

namespace Cryptix.CertiFRI.Audit128

/--
info: P3.HonestChecks.verifyBytesPinned_complete_end_checked : ∀ (P : Stark.Profile) {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          P.stage1Pinning = true →
            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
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
                          bw.shards.size ≠ 0 →
                            (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                              (∀ h < bw.shards.size,
                                  Exec.Stark.pcsShapeOk sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                      (bw.shardAt h) =
                                    true) →
                                (∀ h < bw.shards.size,
                                    ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                      (sys.circuits.getD p.1 default).quotientFitsOk
                                          ((bw.shardAt h).logDegrees.getD p.2 0) =
                                        true) →
                                  (∀ h < bw.shards.size,
                                      Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                    Stark.Model.Balanced
                                        (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                      P3.Wire.MessagesWireOk bw.messages →
                                        P3.HonestRunBound.shardCountOk bw = true →
                                          P3.HonestChecks.witnessPinnedPreambleChecks P sys bw = true →
                                            (∀ (s : P3.ChallengerState), grind s 0 = 0) →
                                              P.statementAdmitted sys (P3.HonestChecks.witnessClaims bw) bw.messages =
                                                  true →
                                                P3.HonestWire.honestWireOk sys bw = true →
                                                  P3.HonestChecks.claimsWireOkB (P3.HonestChecks.witnessClaims bw) =
                                                      true →
                                                    ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
                                                      Oracle.OracleComp.prob (fun b x => b = false)
                                                            (P3.HonestRunC.honestRunC sys T key bw GM) [] ≤
                                                          P3.HonestRunBound.idealPinned sys T bw +
                                                            P3.HonestRunBound.collisionBound
                                                              (P3.HonestRunBound.runQueries bw.shards.size) ∧
                                                        ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                          Oracle.OracleComp.run GT
                                                                (P3.HonestRunC.honestRunC sys T key bw GM) =
                                                              true →
                                                            (sys.preprocessedCommit =
                                                                if Exec.Stark.fixedCircuits sys = [] then none
                                                                else
                                                                  some
                                                                    (Merkle.root
                                                                      (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                        GM)
                                                                      (Exec.Stark.fixedMatsF
                                                                        P3.GoldilocksExt3.starkModel sys T))) →
                                                              P3.Complete.HonestPowOk P (P3.OracleSplit.mix GM GT) key
                                                                  sys T bw grind →
                                                                P.verifyBytesPinnedOf (P3.OracleSplit.mix GM GT) vkBytes
                                                                    (P3.Wire.encodeClaims
                                                                      (P3.HonestChecks.witnessClaims bw))
                                                                    (P3.Wire.encodeMessages bw.messages)
                                                                    (P3.Wire.encodeBatchPinned
                                                                      (P3.Complete.honestBytesBatch P
                                                                        (P3.OracleSplit.mix GM GT) key sys T bw
                                                                        grind)) =
                                                                  true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestChecks.verifyBytesPinned_complete_end_checked

/--
info: P3.HonestChecks.verifyBytes_complete_end_checked : ∀ (P : Stark.Profile) {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          P.stage1Pinning = false →
            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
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
                          bw.shards.size ≠ 0 →
                            (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                              (∀ h < bw.shards.size,
                                  Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                      (bw.shardAt h) =
                                    true) →
                                (∀ h < bw.shards.size,
                                    ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                      (sys.circuits.getD p.1 default).quotientFitsOk
                                          ((bw.shardAt h).logDegrees.getD p.2 0) =
                                        true) →
                                  (∀ h < bw.shards.size,
                                      Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                    Stark.Model.Balanced
                                        (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                      P3.Wire.MessagesWireOk bw.messages →
                                        P3.HonestRunBound.shardCountOk bw = true →
                                          P3.HonestChecks.witnessPreambleChecks P sys bw = true →
                                            (∀ (s : P3.ChallengerState), grind s 0 = 0) →
                                              P.statementAdmitted sys (P3.HonestChecks.witnessClaims bw) bw.messages =
                                                  true →
                                                P3.HonestWire.honestWireOk sys bw = true →
                                                  P3.HonestChecks.claimsWireOkB (P3.HonestChecks.witnessClaims bw) =
                                                      true →
                                                    ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest),
                                                      Oracle.OracleComp.prob (fun b x => b = false)
                                                            (P3.HonestRunC.honestRunUC sys T key bw GM) [] ≤
                                                          P3.HonestRunBound.idealUnpinned sys T bw +
                                                            P3.HonestRunBound.collisionBound
                                                              (P3.HonestRunBound.runQueries bw.shards.size) ∧
                                                        ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                          Oracle.OracleComp.run GT
                                                                (P3.HonestRunC.honestRunUC sys T key bw GM) =
                                                              true →
                                                            (sys.preprocessedCommit =
                                                                if Exec.Stark.fixedCircuits sys = [] then none
                                                                else
                                                                  some
                                                                    (Merkle.root
                                                                      (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                        GM)
                                                                      (Exec.Stark.fixedMatsF
                                                                        P3.GoldilocksExt3.starkModel sys T))) →
                                                              P3.Complete.HonestPowOkU P (P3.OracleSplit.mix GM GT) key
                                                                  sys T bw grind →
                                                                P.verifyBytesOf (P3.OracleSplit.mix GM GT) vkBytes
                                                                    (P3.Wire.encodeClaims
                                                                      (P3.HonestChecks.witnessClaims bw))
                                                                    (P3.Wire.encodeMessages bw.messages)
                                                                    (P3.Wire.encodeBatch
                                                                      (P3.Complete.honestBytesBatchU P
                                                                        (P3.OracleSplit.mix GM GT) key sys T bw
                                                                        grind)) =
                                                                  true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestChecks.verifyBytes_complete_end_checked

/--
info: P3.HonestChecks.pinnedPreambleChecks_honest : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (bw : Exec.Stark.BatchWitness P3.Goldilocks) (grind : P3.ChallengerState → ℕ → P3.Goldilocks)
  (G : P3.DomainSep.KeyedInput → P3.Digest),
  sys.fri = P.fri →
    P3.HonestChecks.witnessPinnedPreambleChecks P sys bw = true →
      (∀ (s : P3.ChallengerState), grind s 0 = 0) →
        P.pinnedPreambleChecks sys (P3.Complete.honestBytesBatch P G key sys T bw grind).batch = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestChecks.pinnedPreambleChecks_honest

/--
info: P3.HonestChecks.preambleOk_honest : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (bw : Exec.Stark.BatchWitness P3.Goldilocks) (grind : P3.ChallengerState → ℕ → P3.Goldilocks)
  (G : P3.DomainSep.KeyedInput → P3.Digest),
  sys.fri = P.fri →
    P3.HonestChecks.witnessPreambleChecks P sys bw = true →
      P.stage1Pinning = false →
        (∀ (s : P3.ChallengerState), grind s 0 = 0) →
          P.preambleOk sys (P3.Complete.honestBytesBatchU P G key sys T bw grind) = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestChecks.preambleOk_honest

/--
info: P3.HonestChecks.statementAdmitted_honest : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (bw : Exec.Stark.BatchWitness P3.Goldilocks) (grind : P3.ChallengerState → ℕ → P3.Goldilocks)
  (G : P3.DomainSep.KeyedInput → P3.Digest),
  P.statementAdmitted sys (P3.HonestChecks.witnessClaims bw) bw.messages = true →
    P.statementAdmitted sys (P3.batchClaims (P3.Complete.honestBytesBatch P G key sys T bw grind).batch) bw.messages =
      true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestChecks.statementAdmitted_honest

/--
info: P3.HonestChecks.statementAdmitted_honestU : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (bw : Exec.Stark.BatchWitness P3.Goldilocks) (grind : P3.ChallengerState → ℕ → P3.Goldilocks)
  (G : P3.DomainSep.KeyedInput → P3.Digest),
  P.statementAdmitted sys (P3.HonestChecks.witnessClaims bw) bw.messages = true →
    P.statementAdmitted sys (P3.batchClaims (P3.Complete.honestBytesBatchU P G key sys T bw grind)) bw.messages = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestChecks.statementAdmitted_honestU

/--
info: P3.HonestChecks.claimsWireOk_honest : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (bw : Exec.Stark.BatchWitness P3.Goldilocks) (grind : P3.ChallengerState → ℕ → P3.Goldilocks)
  (G : P3.DomainSep.KeyedInput → P3.Digest),
  P3.HonestChecks.claimsWireOkB (P3.HonestChecks.witnessClaims bw) = true →
    P3.Wire.ClaimsWireOk (P3.batchClaims (P3.Complete.honestBytesBatch P G key sys T bw grind).batch)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestChecks.claimsWireOk_honest

/--
info: P3.HonestChecks.claimsWireOk_honestU : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (bw : Exec.Stark.BatchWitness P3.Goldilocks) (grind : P3.ChallengerState → ℕ → P3.Goldilocks)
  (G : P3.DomainSep.KeyedInput → P3.Digest),
  P3.HonestChecks.claimsWireOkB (P3.HonestChecks.witnessClaims bw) = true →
    P3.Wire.ClaimsWireOk (P3.batchClaims (P3.Complete.honestBytesBatchU P G key sys T bw grind))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestChecks.claimsWireOk_honestU

/--
info: P3.HonestChecks.batchClaims_honestBytesBatch : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (bw : Exec.Stark.BatchWitness P3.Goldilocks) (grind : P3.ChallengerState → ℕ → P3.Goldilocks)
  (G : P3.DomainSep.KeyedInput → P3.Digest),
  P3.batchClaims (P3.Complete.honestBytesBatch P G key sys T bw grind).batch = P3.HonestChecks.witnessClaims bw
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestChecks.batchClaims_honestBytesBatch

/--
info: P3.HonestChecks.batchClaims_honestBytesBatchU : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (bw : Exec.Stark.BatchWitness P3.Goldilocks) (grind : P3.ChallengerState → ℕ → P3.Goldilocks)
  (G : P3.DomainSep.KeyedInput → P3.Digest),
  P3.batchClaims (P3.Complete.honestBytesBatchU P G key sys T bw grind) = P3.HonestChecks.witnessClaims bw
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestChecks.batchClaims_honestBytesBatchU

/--
info: P3.HonestChecks.powWitnessesCanonical_honest : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (bw : Exec.Stark.BatchWitness P3.Goldilocks) (grind : P3.ChallengerState → ℕ → P3.Goldilocks)
  (G : P3.DomainSep.KeyedInput → P3.Digest),
  sys.fri = P.fri →
    (∀ (s : P3.ChallengerState), grind s 0 = 0) →
      P.powWitnessesCanonical (P3.Complete.honestBytesBatch P G key sys T bw grind).batch = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestChecks.powWitnessesCanonical_honest

/--
info: P3.HonestChecks.powWitnessesCanonical_honestU : ∀ (P : Stark.Profile) (key : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (bw : Exec.Stark.BatchWitness P3.Goldilocks) (grind : P3.ChallengerState → ℕ → P3.Goldilocks)
  (G : P3.DomainSep.KeyedInput → P3.Digest),
  sys.fri = P.fri →
    (∀ (s : P3.ChallengerState), grind s 0 = 0) →
      P.powWitnessesCanonical (P3.Complete.honestBytesBatchU P G key sys T bw grind) = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestChecks.powWitnessesCanonical_honestU

/--
info: @P3.HonestChecks.grindList_zero : ∀ {σ F EF D : Type} [inst : Zero F] (chal : Challenger σ F EF D) (cs : List F)
  (s : σ), P3.PowSearch.grindList chal (0 :: cs) 0 s 0 = 0
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestChecks.grindList_zero

/--
info: @P3.HonestWire.wireOk_honestBytesBatch : ∀ {sys : Stark.System P3.Goldilocks P3.Digest} (P : Stark.Profile)
  (G : P3.DomainSep.KeyedInput → P3.Digest) (key : P3.Wire.Key) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (bw : Exec.Stark.BatchWitness P3.Goldilocks) (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
  P3.HonestWire.honestWireOk sys bw = true → (P3.Complete.honestBytesBatch P G key sys T bw grind).wireOk = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestWire.wireOk_honestBytesBatch

/--
info: @P3.HonestWire.wireOk_honestBytesBatchU : ∀ {sys : Stark.System P3.Goldilocks P3.Digest} (P : Stark.Profile)
  (G : P3.DomainSep.KeyedInput → P3.Digest) (key : P3.Wire.Key) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (bw : Exec.Stark.BatchWitness P3.Goldilocks) (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
  P3.HonestWire.honestWireOk sys bw = true → (P3.Complete.honestBytesBatchU P G key sys T bw grind).wireOk = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestWire.wireOk_honestBytesBatchU

/--
info: P3.Complete.verifyBytesPinnedOf_complete : ∀ (P : Stark.Profile) (G : P3.DomainSep.KeyedInput → P3.Digest)
  {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          P.stage1Pinning = true →
            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
              (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
              sys.FixedOk →
                Exec.Stark.rankOk sys = true →
                  Exec.Stark.fixedTraceOk sys T = true →
                    (sys.preprocessedCommit =
                        if Exec.Stark.fixedCircuits sys = [] then none
                        else
                          some
                            (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G)
                              (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                      sys.maxLogDegree ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
                        (∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain) →
                          (∀ c ∈ sys.circuits.toList,
                              c.stage2Width =
                                Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize *
                                  P3.GoldilocksExt3.starkModel.extData.d) →
                            bw.shards.size ≠ 0 →
                              (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                                (∀ h < bw.shards.size,
                                    Exec.Stark.pcsShapeOk sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                        (bw.shardAt h) =
                                      true) →
                                  (∀ h < bw.shards.size,
                                      ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                        (sys.circuits.getD p.1 default).quotientFitsOk
                                            ((bw.shardAt h).logDegrees.getD p.2 0) =
                                          true) →
                                    (∀ h < bw.shards.size,
                                        Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                      Stark.Model.Balanced
                                          (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                        P.pinnedPreambleChecks sys
                                              (P3.Complete.honestBytesBatch P G key sys T bw grind).batch =
                                            true →
                                          P.statementAdmitted sys
                                                (P3.batchClaims
                                                  (P3.Complete.honestBytesBatch P G key sys T bw grind).batch)
                                                bw.messages =
                                              true →
                                            (P3.Complete.honestBytesBatch P G key sys T bw grind).wireOk = true →
                                              P3.Wire.ClaimsWireOk
                                                  (P3.batchClaims
                                                    (P3.Complete.honestBytesBatch P G key sys T bw grind).batch) →
                                                P3.Wire.MessagesWireOk bw.messages →
                                                  Exec.Stark.BatchDenominatorsOk P3.GoldilocksExt3.starkModel sys T bw
                                                      (P3.GoldilocksExt3.starkModel.ext.toModel
                                                        (Exec.Stark.honestLookup P3.GoldilocksExt3.starkModel sys T
                                                            (Merkle.root
                                                              (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                            (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                            (fun h =>
                                                              Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                sys T (bw.shardAt h))
                                                            (P3.v6BatchInit key)).1)
                                                      (P3.GoldilocksExt3.starkModel.ext.toModel
                                                        (Exec.Stark.honestLookup P3.GoldilocksExt3.starkModel sys T
                                                              (Merkle.root
                                                                (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                              (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                              (fun h =>
                                                                Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                  sys T (bw.shardAt h))
                                                              (P3.v6BatchInit key)).2.1) →
                                                    (∀ h < bw.shards.size,
                                                        Exec.Stark.ShardPointsGood P3.GoldilocksExt3.starkModel sys
                                                          (bw.shardAt h)
                                                          (P3.GoldilocksExt3.starkModel.ext.toModel
                                                            (Exec.Stark.honestZeta P3.GoldilocksExt3.starkModel sys T
                                                              (Merkle.root
                                                                (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                              (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G)
                                                              (Exec.Stark.tensorPcsProve P3.GoldilocksExt3.starkModel
                                                                P.multiArity
                                                                (Exec.HonestMmcs.pruned
                                                                  (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                                (Exec.HonestMmcs.pruned
                                                                  (P3.ByteOracle.ext3HasherOf P3.DomainSep.v6Batch G))
                                                                (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G)
                                                                grind)
                                                              bw
                                                              (fun h =>
                                                                Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                  sys T (bw.shardAt h))
                                                              (P3.v6BatchInit key) h))
                                                          (P3.GoldilocksExt3.starkModel.ext.toModel
                                                            (Exec.Stark.honestZ0 P3.GoldilocksExt3.starkModel sys
                                                                (Merkle.root
                                                                  (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                                (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                                (fun h =>
                                                                  Exec.Stark.honestShardPolys
                                                                    P3.GoldilocksExt3.starkModel sys T (bw.shardAt h))
                                                                (P3.v6BatchInit key)).1)) →
                                                      (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                          ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                    G).checkWitness
                                                                s bits (grind s bits)).1 =
                                                            true) →
                                                        P.verifyBytesPinnedOf G vkBytes
                                                            (P3.Wire.encodeClaims
                                                              (P3.batchClaims
                                                                (P3.Complete.honestBytesBatch P G key sys T bw
                                                                    grind).batch))
                                                            (P3.Wire.encodeMessages bw.messages)
                                                            (P3.Wire.encodeBatchPinned
                                                              (P3.Complete.honestBytesBatch P G key sys T bw grind)) =
                                                          true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete

/--
info: P3.Complete.verifyBytesPinned_complete : ∀ (P : Stark.Profile) {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          P.stage1Pinning = true →
            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
              (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
              sys.FixedOk →
                Exec.Stark.rankOk sys = true →
                  Exec.Stark.fixedTraceOk sys T = true →
                    (sys.preprocessedCommit =
                        if Exec.Stark.fixedCircuits sys = [] then none
                        else
                          some
                            (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch P3.Encoding.keyedDigest)
                              (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                      sys.maxLogDegree ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
                        (∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain) →
                          (∀ c ∈ sys.circuits.toList,
                              c.stage2Width =
                                Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize *
                                  P3.GoldilocksExt3.starkModel.extData.d) →
                            bw.shards.size ≠ 0 →
                              (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                                (∀ h < bw.shards.size,
                                    Exec.Stark.pcsShapeOk sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                        (bw.shardAt h) =
                                      true) →
                                  (∀ h < bw.shards.size,
                                      ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                        (sys.circuits.getD p.1 default).quotientFitsOk
                                            ((bw.shardAt h).logDegrees.getD p.2 0) =
                                          true) →
                                    (∀ h < bw.shards.size,
                                        Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                      Stark.Model.Balanced
                                          (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                        P.pinnedPreambleChecks sys
                                              (P3.Complete.honestBytesBatch P P3.Encoding.keyedDigest key sys T bw
                                                  grind).batch =
                                            true →
                                          P.statementAdmitted sys
                                                (P3.batchClaims
                                                  (P3.Complete.honestBytesBatch P P3.Encoding.keyedDigest key sys T bw
                                                      grind).batch)
                                                bw.messages =
                                              true →
                                            (P3.Complete.honestBytesBatch P P3.Encoding.keyedDigest key sys T bw
                                                    grind).wireOk =
                                                true →
                                              P3.Wire.ClaimsWireOk
                                                  (P3.batchClaims
                                                    (P3.Complete.honestBytesBatch P P3.Encoding.keyedDigest key sys T bw
                                                        grind).batch) →
                                                P3.Wire.MessagesWireOk bw.messages →
                                                  Exec.Stark.BatchDenominatorsOk P3.GoldilocksExt3.starkModel sys T bw
                                                      (P3.GoldilocksExt3.starkModel.ext.toModel
                                                        (Exec.Stark.honestLookup P3.GoldilocksExt3.starkModel sys T
                                                            (Merkle.root
                                                              (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                P3.Encoding.keyedDigest))
                                                            (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                              P3.Encoding.keyedDigest)
                                                            bw
                                                            (fun h =>
                                                              Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                sys T (bw.shardAt h))
                                                            (P3.v6BatchInit key)).1)
                                                      (P3.GoldilocksExt3.starkModel.ext.toModel
                                                        (Exec.Stark.honestLookup P3.GoldilocksExt3.starkModel sys T
                                                              (Merkle.root
                                                                (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                  P3.Encoding.keyedDigest))
                                                              (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                P3.Encoding.keyedDigest)
                                                              bw
                                                              (fun h =>
                                                                Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                  sys T (bw.shardAt h))
                                                              (P3.v6BatchInit key)).2.1) →
                                                    (∀ h < bw.shards.size,
                                                        Exec.Stark.ShardPointsGood P3.GoldilocksExt3.starkModel sys
                                                          (bw.shardAt h)
                                                          (P3.GoldilocksExt3.starkModel.ext.toModel
                                                            (Exec.Stark.honestZeta P3.GoldilocksExt3.starkModel sys T
                                                              (Merkle.root
                                                                (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                  P3.Encoding.keyedDigest))
                                                              (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                P3.Encoding.keyedDigest)
                                                              (Exec.Stark.tensorPcsProve P3.GoldilocksExt3.starkModel
                                                                P.multiArity
                                                                (Exec.HonestMmcs.pruned
                                                                  (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                    P3.Encoding.keyedDigest))
                                                                (Exec.HonestMmcs.pruned
                                                                  (P3.ByteOracle.ext3HasherOf P3.DomainSep.v6Batch
                                                                    P3.Encoding.keyedDigest))
                                                                (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                  P3.Encoding.keyedDigest)
                                                                grind)
                                                              bw
                                                              (fun h =>
                                                                Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                  sys T (bw.shardAt h))
                                                              (P3.v6BatchInit key) h))
                                                          (P3.GoldilocksExt3.starkModel.ext.toModel
                                                            (Exec.Stark.honestZ0 P3.GoldilocksExt3.starkModel sys
                                                                (Merkle.root
                                                                  (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                    P3.Encoding.keyedDigest))
                                                                (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                  P3.Encoding.keyedDigest)
                                                                bw
                                                                (fun h =>
                                                                  Exec.Stark.honestShardPolys
                                                                    P3.GoldilocksExt3.starkModel sys T (bw.shardAt h))
                                                                (P3.v6BatchInit key)).1)) →
                                                      (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                          ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                    P3.Encoding.keyedDigest).checkWitness
                                                                s bits (grind s bits)).1 =
                                                            true) →
                                                        P.verifyBytesPinned vkBytes
                                                            (P3.Wire.encodeClaims
                                                              (P3.batchClaims
                                                                (P3.Complete.honestBytesBatch P P3.Encoding.keyedDigest
                                                                    key sys T bw grind).batch))
                                                            (P3.Wire.encodeMessages bw.messages)
                                                            (P3.Wire.encodeBatchPinned
                                                              (P3.Complete.honestBytesBatch P P3.Encoding.keyedDigest
                                                                key sys T bw grind)) =
                                                          true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Complete.verifyBytesPinned_complete

/--
info: P3.Complete.verifyBytesPinnedOf_complete_except : ∀ (P : Stark.Profile) {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          P.stage1Pinning = true →
            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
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
                          bw.shards.size ≠ 0 →
                            (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                              (∀ h < bw.shards.size,
                                  Exec.Stark.pcsShapeOk sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                      (bw.shardAt h) =
                                    true) →
                                (∀ h < bw.shards.size,
                                    ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                      (sys.circuits.getD p.1 default).quotientFitsOk
                                          ((bw.shardAt h).logDegrees.getD p.2 0) =
                                        true) →
                                  (∀ h < bw.shards.size,
                                      Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                    Stark.Model.Balanced
                                        (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                      P3.Wire.MessagesWireOk bw.messages →
                                        (∀ (G : P3.DomainSep.KeyedInput → P3.Digest),
                                            (sys.preprocessedCommit =
                                                if Exec.Stark.fixedCircuits sys = [] then none
                                                else
                                                  some
                                                    (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G)
                                                      (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                                              P.pinnedPreambleChecks sys
                                                    (P3.Complete.honestBytesBatch P G key sys T bw grind).batch =
                                                  true →
                                                P.statementAdmitted sys
                                                      (P3.batchClaims
                                                        (P3.Complete.honestBytesBatch P G key sys T bw grind).batch)
                                                      bw.messages =
                                                    true →
                                                  (P3.Complete.honestBytesBatch P G key sys T bw grind).wireOk = true →
                                                    P3.Wire.ClaimsWireOk
                                                        (P3.batchClaims
                                                          (P3.Complete.honestBytesBatch P G key sys T bw grind).batch) →
                                                      (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                          ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                    G).checkWitness
                                                                s bits (grind s bits)).1 =
                                                            true) →
                                                        Exec.Stark.ChallengesGood P3.GoldilocksExt3.starkModel sys T bw
                                                            (P3.Complete.honestChallengeTuple P G key sys T bw grind) →
                                                          P.verifyBytesPinnedOf G vkBytes
                                                              (P3.Wire.encodeClaims
                                                                (P3.batchClaims
                                                                  (P3.Complete.honestBytesBatch P G key sys T bw
                                                                      grind).batch))
                                                              (P3.Wire.encodeMessages bw.messages)
                                                              (P3.Wire.encodeBatchPinned
                                                                (P3.Complete.honestBytesBatch P G key sys T bw grind)) =
                                                            true) ∧
                                          Oracle.FractionLE
                                            (fun c =>
                                              ¬Exec.Stark.ChallengesGood P3.GoldilocksExt3.starkModel sys T bw c)
                                            (↑(Stark.Model.pointBadCount sys.fri.logBlowup
                                                      (Exec.Stark.batchKs sys bw
                                                        P3.GoldilocksExt3.starkModel.extData.d) +
                                                    (List.map Prod.snd
                                                        (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T
                                                          bw)).length +
                                                  ∑ h,
                                                    Stark.Model.pointBadCount sys.fri.logBlowup
                                                      (Exec.Stark.shardKs sys (bw.shardAt ↑h)
                                                        P3.GoldilocksExt3.starkModel.extData.d)) /
                                              ↑(Fintype.card P3.Fp3Model))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete_except

/--
info: P3.Complete.indepOver_fp3 : P3.GoldilocksExt3.starkModel.extData.IndepOver
  (Exec.Stark.baseField P3.GoldilocksExt3.starkModel)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Complete.indepOver_fp3

/--
info: @Exec.Stark.verifyBatchPinned_complete : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) [inst_6 : BEq D]
  [LawfulBEq D] [inst_8 : Inhabited D] (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
  (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
  (prover : Exec.Stark.PcsProver M commitIn (Exec.Stark.pinnedPcsCheck multiArity inputMmcs friMmcs chal)),
  Function.Injective M.ext.toModel →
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
                    ∀ (bw : Exec.Stark.BatchWitness F) (init : σ),
                      bw.shards.size ≠ 0 →
                        (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                          (∀ h < bw.shards.size,
                              Exec.Stark.pcsShapeOk sys (ExtensionOps.degree F EF) (bw.shardAt h) = true) →
                            (∀ h < bw.shards.size,
                                ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                  (sys.circuits.getD p.1 default).quotientFitsOk
                                      ((bw.shardAt h).logDegrees.getD p.2 0) =
                                    true) →
                              (∀ h < bw.shards.size, Exec.Stark.ZerosHold M sys T (bw.shardAt h)) →
                                Stark.Model.Balanced (Exec.Stark.honestBatchItems M sys T bw) →
                                  Exec.Stark.BatchDenominatorsOk M sys T bw
                                      (M.ext.toModel
                                        (Exec.Stark.honestLookup M sys T commitIn chal bw
                                            (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init).1)
                                      (M.ext.toModel
                                        (Exec.Stark.honestLookup M sys T commitIn chal bw
                                              (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init).2.1) →
                                    (∀ h < bw.shards.size,
                                        Exec.Stark.ShardPointsGood M sys (bw.shardAt h)
                                          (M.ext.toModel
                                            (Exec.Stark.honestZeta M sys T commitIn chal prover.prove bw
                                              (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init h))
                                          (M.ext.toModel
                                            (Exec.Stark.honestZ0 M sys commitIn chal bw
                                                (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h))
                                                init).1)) →
                                      autoParam
                                          (∀ h < bw.shards.size,
                                            Exec.Stark.ShardPre M sys T commitIn chal prover (bw.shardAt h)
                                              (Exec.Stark.honestShardPolys M sys T (bw.shardAt h))
                                              (Exec.Stark.honestLookup M sys T commitIn chal bw
                                                    (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h))
                                                    init).2.2
                                              (Exec.Stark.honestLookup M sys T commitIn chal bw
                                                  (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init).1
                                              (Exec.Stark.honestLookup M sys T commitIn chal bw
                                                    (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h))
                                                    init).2.1
                                              (Exec.Stark.honestZ0 M sys commitIn chal bw
                                                  (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init).1
                                              h)
                                          Exec.Stark.verifyBatchPinned_complete._auto_1 →
                                        Stark.verifyBatchPinned multiArity inputMmcs friMmcs chal init sys
                                            (Exec.Stark.honestPinnedBatch M sys T commitIn chal prover.prove bw
                                              (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init) =
                                          true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.verifyBatchPinned_complete

/--
info: @Exec.Stark.verifyBatchPinned_honest : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) [inst_6 : BEq D]
  [LawfulBEq D] [inst_8 : Inhabited D] (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
  (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
  (prover : Exec.Stark.PcsProver M commitIn (Exec.Stark.pinnedPcsCheck multiArity inputMmcs friMmcs chal)),
  Function.Injective M.ext.toModel →
    sys.FixedOk →
      Exec.Stark.rankOk sys = true →
        Exec.Stark.fixedTraceOk sys T = true →
          (sys.preprocessedCommit =
              if Exec.Stark.fixedCircuits sys = [] then none else some (commitIn (Exec.Stark.fixedMatsF M sys T))) →
            ∀ (bw : Exec.Stark.BatchWitness F) (P : ℕ → Exec.Stark.ShardPolys K) (init : σ),
              bw.shards.size ≠ 0 →
                (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                  (∀ h < bw.shards.size, Exec.Stark.pcsShapeOk sys (ExtensionOps.degree F EF) (bw.shardAt h) = true) →
                    (Stark.messagesAccumulator (Exec.Stark.honestLookup M sys T commitIn chal bw P init).1
                            (Exec.Stark.honestLookup M sys T commitIn chal bw P init).2.1
                            (List.map (fun m => (m.args, m.multiplicity)) bw.messages.toList)).1 =
                        true →
                      (∀ h < bw.shards.size,
                          (Stark.claimsAccumulator (Exec.Stark.honestLookup M sys T commitIn chal bw P init).1
                                (Exec.Stark.honestLookup M sys T commitIn chal bw P init).2.1 (bw.shardAt h).claims).1 =
                            true) →
                        (∀ h < bw.shards.size,
                            Exec.Stark.ShardPolys.Honest M sys T (bw.shardAt h) (P h)
                              (M.ext.toModel (Exec.Stark.honestLookup M sys T commitIn chal bw P init).1)
                              (M.ext.toModel (Exec.Stark.honestLookup M sys T commitIn chal bw P init).2.1)
                              (M.ext.toModel
                                (Stark.claimsAccumulator (Exec.Stark.honestLookup M sys T commitIn chal bw P init).1
                                    (Exec.Stark.honestLookup M sys T commitIn chal bw P init).2.1
                                    (bw.shardAt h).claims).2)) →
                          (∀ h < bw.shards.size,
                              Exec.Stark.ShardPointsGood M sys (bw.shardAt h)
                                (M.ext.toModel (Exec.Stark.honestZeta M sys T commitIn chal prover.prove bw P init h))
                                (M.ext.toModel (Exec.Stark.honestZ0 M sys commitIn chal bw P init).1)) →
                            M.ext.toModel
                                    (Stark.messagesAccumulator
                                        (Exec.Stark.honestLookup M sys T commitIn chal bw P init).1
                                        (Exec.Stark.honestLookup M sys T commitIn chal bw P init).2.1
                                        (List.map (fun m => (m.args, m.multiplicity)) bw.messages.toList)).2 +
                                  ∑ h ∈ Finset.range bw.shards.size,
                                    (P h).accOut
                                      (M.ext.toModel (Exec.Stark.honestLookup M sys T commitIn chal bw P init).1)
                                      (M.ext.toModel (Exec.Stark.honestLookup M sys T commitIn chal bw P init).2.1)
                                      (M.ext.toModel
                                        (Stark.claimsAccumulator
                                            (Exec.Stark.honestLookup M sys T commitIn chal bw P init).1
                                            (Exec.Stark.honestLookup M sys T commitIn chal bw P init).2.1
                                            (bw.shardAt h).claims).2)
                                      ((Stark.activeIndices (bw.shardAt h).active).length - 1) =
                                0 →
                              autoParam
                                  (∀ h < bw.shards.size,
                                    Exec.Stark.ShardPre M sys T commitIn chal prover (bw.shardAt h) (P h)
                                      (Exec.Stark.honestLookup M sys T commitIn chal bw P init).2.2
                                      (Exec.Stark.honestLookup M sys T commitIn chal bw P init).1
                                      (Exec.Stark.honestLookup M sys T commitIn chal bw P init).2.1
                                      (Exec.Stark.honestZ0 M sys commitIn chal bw P init).1 h)
                                  Exec.Stark.verifyBatchPinned_honest._auto_1 →
                                Stark.verifyBatchPinned multiArity inputMmcs friMmcs chal init sys
                                    (Exec.Stark.honestPinnedBatch M sys T commitIn chal prover.prove bw P init) =
                                  true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.verifyBatchPinned_honest

/--
info: @Exec.Stark.shardOkPinned_honest : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) [inst_6 : BEq D]
  [LawfulBEq D] [inst_8 : Inhabited D] (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
  (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
  (prover : Exec.Stark.PcsProver M commitIn (Exec.Stark.pinnedPcsCheck multiArity inputMmcs friMmcs chal)),
  Function.Injective M.ext.toModel →
    sys.FixedOk →
      Exec.Stark.rankOk sys = true →
        Exec.Stark.fixedTraceOk sys T = true →
          (sys.preprocessedCommit =
              if Exec.Stark.fixedCircuits sys = [] then none else some (commitIn (Exec.Stark.fixedMatsF M sys T))) →
            ∀ (w : Exec.Stark.ShardWitness F) (P : Exec.Stark.ShardPolys K),
              Exec.Stark.shardWitnessOk sys w = true →
                Exec.Stark.pcsShapeOk sys (ExtensionOps.degree F EF) w = true →
                  ∀ (s : σ) (β γ z0 : EF) (h : ℕ),
                    (Stark.claimsAccumulator β γ w.claims).1 = true →
                      Exec.Stark.ShardPolys.Honest M sys T w P (M.ext.toModel β) (M.ext.toModel γ)
                          (M.ext.toModel (Stark.claimsAccumulator β γ w.claims).2) →
                        Exec.Stark.ShardPointsGood M sys w
                            (M.ext.toModel
                              (Stark.mainChallenges chal (chal.observe s (Stark.observeNat h))
                                  (Exec.Stark.honestShardProof M sys T commitIn chal prover.prove w P
                                    (chal.observe s (Stark.observeNat h)) β γ z0
                                    (Exec.Stark.honestPins M sys T w P (M.ext.toModel z0)))).zeta)
                            (M.ext.toModel z0) →
                          autoParam (Exec.Stark.ShardPre M sys T commitIn chal prover w P s β γ z0 h)
                              Exec.Stark.shardOkPinned_honest._auto_1 →
                            Stark.shardOkPinned multiArity inputMmcs friMmcs chal sys s β γ z0 h
                                (Exec.Stark.honestHeader M sys commitIn w P)
                                (Exec.Stark.honestPins M sys T w P (M.ext.toModel z0))
                                (Exec.Stark.honestShardProof M sys T commitIn chal prover.prove w P
                                  (chal.observe s (Stark.observeNat h)) β γ z0
                                  (Exec.Stark.honestPins M sys T w P (M.ext.toModel z0))) =
                              true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.shardOkPinned_honest

/--
info: @Exec.Stark.honestShardPolys_honest : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] (M : Exec.Stark.StarkModel F EF K)
  (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) (w : Exec.Stark.ShardWitness F),
  M.extData.IndepOver (Exec.Stark.baseField M) →
    Exec.Stark.fixedTraceOk sys T = true →
      Exec.Stark.shardWitnessOk sys w = true →
        sys.maxLogDegree ≤ TwoAdicOps.twoAdicity F →
          (∀ p ∈ (Stark.activeIndices w.active).zipIdx,
              (sys.circuits.getD p.1 default).LookupsPlain ∧ (sys.circuits.getD p.1 default).ZerosPlain) →
            (∀ p ∈ (Stark.activeIndices w.active).zipIdx,
                (sys.circuits.getD p.1 default).stage2Width =
                  Stark.lookupGroups (sys.circuits.getD p.1 default).graph.lookups.size
                      (sys.circuits.getD p.1 default).lookupGroupSize *
                    M.extData.d) →
              (∀ p ∈ (Stark.activeIndices w.active).zipIdx,
                  (sys.circuits.getD p.1 default).quotientFitsOk (w.logDegrees.getD p.2 0) = true) →
                Exec.Stark.ZerosHold M sys T w →
                  ∀ (β γ acc : K),
                    Exec.Stark.LookupsNonzero M sys T w β γ →
                      Exec.Stark.ShardPolys.Honest M sys T w (Exec.Stark.honestShardPolys M sys T w) β γ acc
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.honestShardPolys_honest

/--
info: @Exec.Stark.fractionLE_not_challengesGood : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) [inst_6 : Fintype K]
  (bw : Exec.Stark.BatchWitness F),
  (∀ h < bw.shards.size,
      Fri.logMaxHeight sys.fri.logBlowup
          (Exec.Stark.starkShapePinned sys M.extData.d (bw.shardAt h).active (bw.shardAt h).logDegrees) ≤
        TwoAdicOps.twoAdicity F) →
    Oracle.FractionLE (fun c => ¬Exec.Stark.ChallengesGood M sys T bw c)
      (↑(Stark.Model.pointBadCount sys.fri.logBlowup (Exec.Stark.batchKs sys bw M.extData.d) +
              (List.map Prod.snd (Exec.Stark.honestBatchItems M sys T bw)).length +
            ∑ h, Stark.Model.pointBadCount sys.fri.logBlowup (Exec.Stark.shardKs sys (bw.shardAt ↑h) M.extData.d)) /
        ↑(Fintype.card K))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.fractionLE_not_challengesGood

/--
info: @Exec.Stark.lookupSum_eq_zero_of_balanced : ∀ {K : Type} [inst : Field K] {items : List (K × List K)},
  Stark.Model.Balanced items → ∀ (β γ : K), Stark.Model.lookupSum β γ items = 0
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.lookupSum_eq_zero_of_balanced

/--
info: @Exec.Stark.tensorPcsProver : {σ F EF D K : Type} →
  [inst : FieldOps F] →
    [inst_1 : FieldOps EF] →
      [inst_2 : TwoAdicOps F] →
        [inst_3 : ExtensionOps F EF] →
          [inst_4 : Field K] →
            [inst_5 : Inhabited D] →
              (M : Exec.Stark.StarkModel F EF K) →
                (multiArity : Bool) →
                  {inputMmcs : Mmcs F D} →
                    {friMmcs : Mmcs EF D} →
                      (inH : Exec.HonestMmcs inputMmcs) →
                        Exec.HonestMmcs friMmcs →
                          (chal : Challenger σ F EF D) →
                            (grind : σ → ℕ → F) →
                              Function.Injective M.ext.toModel →
                                (∀ (s : σ) (bits : ℕ), (chal.sampleBits s bits).1 < 2 ^ bits) →
                                  (∀ (s : σ) (bits : ℕ), (chal.checkWitness s bits (grind s bits)).1 = true) →
                                    Exec.Stark.PcsProver M inH.commit
                                      (Exec.Stark.pinnedPcsCheck multiArity inputMmcs friMmcs chal)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.tensorPcsProver

/--
info: @Exec.completeness_verifyClaimsFromTensor : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : Inhabited D]
  (m : Exec.FieldModel F EF K) (params : FriParams) (claims : Array (CommitmentOpening EF D))
  (wf : Exec.WellFormed m params (Fri.claimShape claims)) {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D}
  (inH : Exec.HonestMmcs inputMmcs) (friH : Exec.HonestMmcs friMmcs) (chal : Challenger σ F EF D) (s : σ)
  (w : Exec.Committed F K) (grind : σ → ℕ → F),
  Fri.widthsUniform claims = true →
    Array.map (fun x => x.commitment) claims = Exec.honestCommitmentsH params (Fri.claimShape claims) inH w →
      Function.Injective m.ext.toModel →
        Exec.HonestStatement m params (Fri.claimShape claims) wf w (Fri.claimPoints claims) (Fri.claimValues claims) →
          Exec.StatementShape F params (Fri.claimShape claims) (Fri.claimPoints claims) (Fri.claimValues claims) →
            (∀ mats ∈ Fri.claimShape claims, mats ≠ []) →
              (∀ (b mi : ℕ) (mats : List Fri.MatrixShape) (ms : Fri.MatrixShape),
                  (Fri.claimShape claims)[b]? = some mats →
                    mats[mi]? = some ms → ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width) →
                (∀ (s : σ) (bits : ℕ), (chal.sampleBits s bits).1 < 2 ^ bits) →
                  (∀ (s : σ) (bits : ℕ), (chal.checkWitness s bits (grind s bits)).1 = true) →
                    Fri.verifyClaimsFromTensor inputMmcs friMmcs chal s params claims
                        (Exec.honestProofTensor m params (Fri.claimShape claims) wf inH friH chal s w
                          (Fri.claimPoints claims) (Fri.claimValues claims) grind) =
                      true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.completeness_verifyClaimsFromTensor

/--
info: @Exec.completeness_verifyClaimsFromTensorMultiArity : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : Inhabited D]
  (m : Exec.FieldModel F EF K) (params : FriParams) (claims : Array (CommitmentOpening EF D))
  (wf : Exec.WellFormed m params (Fri.claimShape claims)) {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D}
  (inH : Exec.HonestMmcs inputMmcs) (friH : Exec.HonestMmcs friMmcs) (chal : Challenger σ F EF D) (s : σ)
  (w : Exec.Committed F K) (grind : σ → ℕ → F),
  Fri.widthsUniform claims = true →
    Array.map (fun x => x.commitment) claims = Exec.honestCommitmentsH params (Fri.claimShape claims) inH w →
      Function.Injective m.ext.toModel →
        Exec.HonestStatement m params (Fri.claimShape claims) wf w (Fri.claimPoints claims) (Fri.claimValues claims) →
          Exec.StatementShape F params (Fri.claimShape claims) (Fri.claimPoints claims) (Fri.claimValues claims) →
            (∀ mats ∈ Fri.claimShape claims, mats ≠ []) →
              (∀ (b mi : ℕ) (mats : List Fri.MatrixShape) (ms : Fri.MatrixShape),
                  (Fri.claimShape claims)[b]? = some mats →
                    mats[mi]? = some ms → ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width) →
                (∀ (s : σ) (bits : ℕ), (chal.sampleBits s bits).1 < 2 ^ bits) →
                  (∀ (s : σ) (bits : ℕ), (chal.checkWitness s bits (grind s bits)).1 = true) →
                    Fri.verifyClaimsFromTensorMultiArity inputMmcs friMmcs chal s params claims
                        (Exec.honestProofTensorMulti m params (Fri.claimShape claims) wf inH friH chal s w
                          (Fri.claimPoints claims) (Fri.claimValues claims) grind) =
                      true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.completeness_verifyClaimsFromTensorMultiArity

/--
info: @Exec.completeness_honestProverTensor_from : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] (m : Exec.FieldModel F EF K)
  (params : FriParams) (shape : Fri.ClaimShape) (wf : Exec.WellFormed m params shape) {inputMmcs : Mmcs F D}
  {friMmcs : Mmcs EF D} (inH : Exec.HonestMmcs inputMmcs) (friH : Exec.HonestMmcs friMmcs) (chal : Challenger σ F EF D)
  (s : σ) (w : Exec.Committed F K) (points values : Array EF) (grind : σ → ℕ → F) [inst_5 : Inhabited D],
  Function.Injective m.ext.toModel →
    Exec.HonestStatement m params shape wf w points values →
      Exec.StatementShape F params shape points values →
        (∀ mats ∈ shape, mats ≠ []) →
          (∀ (b mi : ℕ) (mats : List Fri.MatrixShape) (ms : Fri.MatrixShape),
              shape[b]? = some mats →
                mats[mi]? = some ms → ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width) →
            (∀ (s : σ) (bits : ℕ), (chal.sampleBits s bits).1 < 2 ^ bits) →
              (∀ (s : σ) (bits : ℕ), (chal.checkWitness s bits (grind s bits)).1 = true) →
                Fri.verifyFromTensor inputMmcs friMmcs chal s params shape (Exec.honestCommitmentsH params shape inH w)
                    points values (Exec.honestProofTensor m params shape wf inH friH chal s w points values grind) =
                  true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.completeness_honestProverTensor_from

/--
info: @Exec.completeness_honestProverTensorMulti_from : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] (m : Exec.FieldModel F EF K)
  (params : FriParams) (shape : Fri.ClaimShape) (wf : Exec.WellFormed m params shape) {inputMmcs : Mmcs F D}
  {friMmcs : Mmcs EF D} (inH : Exec.HonestMmcs inputMmcs) (friH : Exec.HonestMmcs friMmcs) (chal : Challenger σ F EF D)
  (s : σ) (w : Exec.Committed F K) (points values : Array EF) (grind : σ → ℕ → F) [inst_5 : Inhabited D],
  Function.Injective m.ext.toModel →
    Exec.HonestStatement m params shape wf w points values →
      Exec.StatementShape F params shape points values →
        (∀ mats ∈ shape, mats ≠ []) →
          (∀ (b mi : ℕ) (mats : List Fri.MatrixShape) (ms : Fri.MatrixShape),
              shape[b]? = some mats →
                mats[mi]? = some ms → ∀ i < 2 ^ (ms.logDegree + params.logBlowup), (w.row b mi i).size = ms.width) →
            (∀ (s : σ) (bits : ℕ), (chal.sampleBits s bits).1 < 2 ^ bits) →
              (∀ (s : σ) (bits : ℕ), (chal.checkWitness s bits (grind s bits)).1 = true) →
                Fri.verifyFromTensorMultiArity inputMmcs friMmcs chal s params shape
                    (Exec.honestCommitmentsH params shape inH w) points values
                    (Exec.honestProofTensorMulti m params shape wf inH friH chal s w points values grind) =
                  true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.completeness_honestProverTensorMulti_from

/--
info: @P3.prunedMmcs_verifyMultiBatch_tree : ∀ {T D : Type} [inst : DecidableEq D] (H : MerkleHasher T D)
  {ms : List (Merkle.Matrix T)},
  ms ≠ [] →
    (∀ M ∈ ms, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width) →
      ∀ (indices : Array ℕ),
        (∀ i ∈ indices, i < 2 ^ Merkle.maxLogHeight (Merkle.dimsOf ms).toList) →
          (P3.prunedMmcs H).verifyMultiBatch (Merkle.root H ms) (Merkle.dimsOf ms) indices
              (Array.map (Merkle.rowsAt ms) indices) (P3.prunedProofOf H ms indices) =
            true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.prunedMmcs_verifyMultiBatch_tree

/--
info: @Exec.HonestMmcs.pruned : {T D : Type} →
  [inst : DecidableEq D] → (H : MerkleHasher T D) → Exec.HonestMmcs (P3.prunedMmcs H)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.HonestMmcs.pruned

/--
info: @Stark.Model.compPoly_eq_vanishing_mul_honestQuotient : ∀ {F K : Type} [inst : Field K] (ι : F → K)
  (E : Stark.Model.ExtData K) (c : Stark.Circuit F) {k : ℕ} {g : K},
  IsPrimitiveRoot g (2 ^ k) →
    ∀ (cols : Stark.Model.Columns K),
      (∀ (j : ℕ), (cols.pre j).natDegree < 2 ^ k) →
        (∀ (j : ℕ), (cols.main j).natDegree < 2 ^ k) →
          (∀ (j : ℕ), (cols.stage2 j).natDegree < 2 ^ k) →
            ∀ (publics deltaScaled : Array K) (α : K),
              (∀ r < 2 ^ k,
                  ∀ (i : ℕ),
                    (Stark.Model.constraintVals ι E.d E.table c (Stark.Model.pointRow c (2 ^ k) g cols publics (g ^ r))
                            deltaScaled).getD
                        i 0 =
                      0) →
                c.quotientFitsOk k = true →
                  Stark.Model.compPoly ι E.d E.table c (2 ^ k) g
                      { pre := cols.pre, main := cols.main, stage2 := cols.stage2,
                        quotient := Stark.Model.honestQuotientCols ι E c (2 ^ k) g cols publics deltaScaled α }
                      publics deltaScaled α =
                    (Polynomial.X ^ 2 ^ k - 1) *
                      Stark.Model.quotientPoly E.basis E.d (2 ^ k) c.quotientDegree
                        { pre := cols.pre, main := cols.main, stage2 := cols.stage2,
                          quotient := Stark.Model.honestQuotientCols ι E c (2 ^ k) g cols publics deltaScaled α }
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Model.compPoly_eq_vanishing_mul_honestQuotient

/--
info: @Stark.Model.honest_constraintVals_logup_eq_zero : ∀ {F K : Type} [inst : Field K] (E : Stark.Model.ExtData K)
  (B : Subfield K),
  E.IndepOver B →
    (∀ (y : K) (k : ℕ), E.coord y k ∈ B) →
      ∀ (ι : F → K),
        (∀ (a : F), ι a ∈ B) →
          ∀ (c : Stark.Circuit F),
            Stark.Model.lookupsPlain c →
              c.stage2Width = Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize * E.d →
                ∀ {n : ℕ} {g : K},
                  IsPrimitiveRoot g n →
                    g ∈ B →
                      ↑n ≠ 0 →
                        ∀ (cols cols' : Stark.Model.Columns K),
                          (∀ (j r : ℕ), r < n → Polynomial.eval (g ^ r) (cols.pre j) ∈ B) →
                            (∀ (j r : ℕ), r < n → Polynomial.eval (g ^ r) (cols.main j) ∈ B) →
                              cols'.pre = cols.pre →
                                cols'.main = cols.main →
                                  ∀ (β γ acc : K),
                                    (∀ (j r : ℕ),
                                        r < n →
                                          Polynomial.eval (g ^ r) (cols'.stage2 j) =
                                            Stark.Model.honestStage2 ι E c n g cols β γ acc r j) →
                                      (∀ r < n,
                                          ∀ l ∈ c.graph.lookups,
                                            Stark.Model.messageVal β γ (Stark.Model.rowBuf ι c n g cols r) l ≠ 0) →
                                        ∀ {r : ℕ},
                                          r < n →
                                            ∀ (i : ℕ),
                                              (Stark.Model.constraintVals ι E.d E.table c
                                                      (Stark.Model.pointRow c n g cols'
                                                        (E.publics β γ acc
                                                          (Stark.Model.honestNext ι c n g cols β γ acc))
                                                        (g ^ r))
                                                      (Stark.Model.deltaScaled E.d n g
                                                        (E.publics β γ acc
                                                          (Stark.Model.honestNext ι c n g cols β γ acc)))).getD
                                                  (c.graph.zeros.size + i) 0 =
                                                0
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Model.honest_constraintVals_logup_eq_zero

/--
info: @Stark.Model.honestNext_sub : ∀ {F K : Type} [inst : Field K] (ι : F → K) {c : Stark.Circuit F},
  Stark.Model.lookupsPlain c →
    ∀ (n : ℕ) (g : K) {cols cols' : Stark.Model.Columns K},
      cols'.pre = cols.pre →
        cols'.main = cols.main →
          ∀ (publics : Array K) (β γ acc : K),
            Stark.Model.honestNext ι c n g cols β γ acc - acc =
              Stark.Model.lookupSum β γ
                (Stark.Model.circuitItems ι c (fun r => Stark.Model.pointRow c n g cols' publics (g ^ r)) n)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Model.honestNext_sub

/--
info: @Stark.Model.fractionLE_challengesBad_pointBad : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] [DecidableEq K]
  {S : ℕ} {shift : K} {gen : ℕ → K} {lb : ℕ} {ks0 : List ℕ} {ks : Fin S → List ℕ} {items : List (List K)},
  shift ≠ 0 →
    (∀ (k : ℕ), gen k ≠ 0) →
      Oracle.FractionLE
        (Stark.Model.ChallengesBad (Stark.Model.PointBad shift gen lb ks0) items fun h =>
          Stark.Model.PointBad shift gen lb (ks h))
        (↑(Stark.Model.pointBadCount lb ks0 + items.length + ∑ h, Stark.Model.pointBadCount lb (ks h)) /
          ↑(Fintype.card K))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Model.fractionLE_challengesBad_pointBad

/--
info: @P3.Wire.decodeBatchPinned_encodeBatchPinned : ∀ {pb : P3.Wire.PinnedBatch},
  pb.wireOk = true → P3.Wire.decodeBatchPinned (P3.Wire.encodeBatchPinned pb) = some pb
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Wire.decodeBatchPinned_encodeBatchPinned

/--
info: P3.Complete.verifyBytesPinnedOf_complete_checked : ∀ (P : Stark.Profile) (G : P3.DomainSep.KeyedInput → P3.Digest)
  {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          P.stage1Pinning = true →
            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
              (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
              sys.FixedOk →
                Exec.Stark.rankOk sys = true →
                  Exec.Stark.fixedTraceOk sys T = true →
                    (sys.preprocessedCommit =
                        if Exec.Stark.fixedCircuits sys = [] then none
                        else
                          some
                            (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G)
                              (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                      sys.maxLogDegree ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
                        (∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain) →
                          (∀ c ∈ sys.circuits.toList,
                              c.stage2Width =
                                Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize *
                                  P3.GoldilocksExt3.starkModel.extData.d) →
                            bw.shards.size ≠ 0 →
                              (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                                (∀ h < bw.shards.size,
                                    Exec.Stark.pcsShapeOk sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                        (bw.shardAt h) =
                                      true) →
                                  (∀ h < bw.shards.size,
                                      Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                    Stark.Model.Balanced
                                        (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                      P.pinnedPreambleChecks sys
                                            (P3.Complete.honestBytesBatch P G key sys T bw grind).batch =
                                          true →
                                        P.statementAdmitted sys
                                              (P3.batchClaims
                                                (P3.Complete.honestBytesBatch P G key sys T bw grind).batch)
                                              bw.messages =
                                            true →
                                          (P3.Complete.honestBytesBatch P G key sys T bw grind).wireOk = true →
                                            P3.Wire.ClaimsWireOk
                                                (P3.batchClaims
                                                  (P3.Complete.honestBytesBatch P G key sys T bw grind).batch) →
                                              P3.Wire.MessagesWireOk bw.messages →
                                                Exec.Stark.BatchDenominatorsOk P3.GoldilocksExt3.starkModel sys T bw
                                                    (P3.GoldilocksExt3.starkModel.ext.toModel
                                                      (Exec.Stark.honestLookup P3.GoldilocksExt3.starkModel sys T
                                                          (Merkle.root
                                                            (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                          (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                          (fun h =>
                                                            Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel sys
                                                              T (bw.shardAt h))
                                                          (P3.v6BatchInit key)).1)
                                                    (P3.GoldilocksExt3.starkModel.ext.toModel
                                                      (Exec.Stark.honestLookup P3.GoldilocksExt3.starkModel sys T
                                                            (Merkle.root
                                                              (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                            (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                            (fun h =>
                                                              Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                sys T (bw.shardAt h))
                                                            (P3.v6BatchInit key)).2.1) →
                                                  (∀ h < bw.shards.size,
                                                      Exec.Stark.ShardPointsGood P3.GoldilocksExt3.starkModel sys
                                                        (bw.shardAt h)
                                                        (P3.GoldilocksExt3.starkModel.ext.toModel
                                                          (Exec.Stark.honestZeta P3.GoldilocksExt3.starkModel sys T
                                                            (Merkle.root
                                                              (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                            (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G)
                                                            (Exec.Stark.tensorPcsProve P3.GoldilocksExt3.starkModel
                                                              P.multiArity
                                                              (Exec.HonestMmcs.pruned
                                                                (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                              (Exec.HonestMmcs.pruned
                                                                (P3.ByteOracle.ext3HasherOf P3.DomainSep.v6Batch G))
                                                              (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) grind)
                                                            bw
                                                            (fun h =>
                                                              Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                sys T (bw.shardAt h))
                                                            (P3.v6BatchInit key) h))
                                                        (P3.GoldilocksExt3.starkModel.ext.toModel
                                                          (Exec.Stark.honestZ0 P3.GoldilocksExt3.starkModel sys
                                                              (Merkle.root
                                                                (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                              (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                              (fun h =>
                                                                Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                  sys T (bw.shardAt h))
                                                              (P3.v6BatchInit key)).1)) →
                                                    (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                        ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                  G).checkWitness
                                                              s bits (grind s bits)).1 =
                                                          true) →
                                                      P.verifyBytesPinnedOf G vkBytes
                                                          (P3.Wire.encodeClaims
                                                            (P3.batchClaims
                                                              (P3.Complete.honestBytesBatch P G key sys T bw
                                                                  grind).batch))
                                                          (P3.Wire.encodeMessages bw.messages)
                                                          (P3.Wire.encodeBatchPinned
                                                            (P3.Complete.honestBytesBatch P G key sys T bw grind)) =
                                                        true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete_checked

/--
info: P3.Complete.verifyBytesPinned_complete_checked : ∀ (P : Stark.Profile) {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          P.stage1Pinning = true →
            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
              (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
              sys.FixedOk →
                Exec.Stark.rankOk sys = true →
                  Exec.Stark.fixedTraceOk sys T = true →
                    (sys.preprocessedCommit =
                        if Exec.Stark.fixedCircuits sys = [] then none
                        else
                          some
                            (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch P3.Encoding.keyedDigest)
                              (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                      sys.maxLogDegree ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
                        (∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain) →
                          (∀ c ∈ sys.circuits.toList,
                              c.stage2Width =
                                Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize *
                                  P3.GoldilocksExt3.starkModel.extData.d) →
                            bw.shards.size ≠ 0 →
                              (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                                (∀ h < bw.shards.size,
                                    Exec.Stark.pcsShapeOk sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                        (bw.shardAt h) =
                                      true) →
                                  (∀ h < bw.shards.size,
                                      Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                    Stark.Model.Balanced
                                        (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                      P.pinnedPreambleChecks sys
                                            (P3.Complete.honestBytesBatch P P3.Encoding.keyedDigest key sys T bw
                                                grind).batch =
                                          true →
                                        P.statementAdmitted sys
                                              (P3.batchClaims
                                                (P3.Complete.honestBytesBatch P P3.Encoding.keyedDigest key sys T bw
                                                    grind).batch)
                                              bw.messages =
                                            true →
                                          (P3.Complete.honestBytesBatch P P3.Encoding.keyedDigest key sys T bw
                                                  grind).wireOk =
                                              true →
                                            P3.Wire.ClaimsWireOk
                                                (P3.batchClaims
                                                  (P3.Complete.honestBytesBatch P P3.Encoding.keyedDigest key sys T bw
                                                      grind).batch) →
                                              P3.Wire.MessagesWireOk bw.messages →
                                                Exec.Stark.BatchDenominatorsOk P3.GoldilocksExt3.starkModel sys T bw
                                                    (P3.GoldilocksExt3.starkModel.ext.toModel
                                                      (Exec.Stark.honestLookup P3.GoldilocksExt3.starkModel sys T
                                                          (Merkle.root
                                                            (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                              P3.Encoding.keyedDigest))
                                                          (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                            P3.Encoding.keyedDigest)
                                                          bw
                                                          (fun h =>
                                                            Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel sys
                                                              T (bw.shardAt h))
                                                          (P3.v6BatchInit key)).1)
                                                    (P3.GoldilocksExt3.starkModel.ext.toModel
                                                      (Exec.Stark.honestLookup P3.GoldilocksExt3.starkModel sys T
                                                            (Merkle.root
                                                              (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                P3.Encoding.keyedDigest))
                                                            (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                              P3.Encoding.keyedDigest)
                                                            bw
                                                            (fun h =>
                                                              Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                sys T (bw.shardAt h))
                                                            (P3.v6BatchInit key)).2.1) →
                                                  (∀ h < bw.shards.size,
                                                      Exec.Stark.ShardPointsGood P3.GoldilocksExt3.starkModel sys
                                                        (bw.shardAt h)
                                                        (P3.GoldilocksExt3.starkModel.ext.toModel
                                                          (Exec.Stark.honestZeta P3.GoldilocksExt3.starkModel sys T
                                                            (Merkle.root
                                                              (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                P3.Encoding.keyedDigest))
                                                            (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                              P3.Encoding.keyedDigest)
                                                            (Exec.Stark.tensorPcsProve P3.GoldilocksExt3.starkModel
                                                              P.multiArity
                                                              (Exec.HonestMmcs.pruned
                                                                (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                  P3.Encoding.keyedDigest))
                                                              (Exec.HonestMmcs.pruned
                                                                (P3.ByteOracle.ext3HasherOf P3.DomainSep.v6Batch
                                                                  P3.Encoding.keyedDigest))
                                                              (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                P3.Encoding.keyedDigest)
                                                              grind)
                                                            bw
                                                            (fun h =>
                                                              Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                sys T (bw.shardAt h))
                                                            (P3.v6BatchInit key) h))
                                                        (P3.GoldilocksExt3.starkModel.ext.toModel
                                                          (Exec.Stark.honestZ0 P3.GoldilocksExt3.starkModel sys
                                                              (Merkle.root
                                                                (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                  P3.Encoding.keyedDigest))
                                                              (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                P3.Encoding.keyedDigest)
                                                              bw
                                                              (fun h =>
                                                                Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                  sys T (bw.shardAt h))
                                                              (P3.v6BatchInit key)).1)) →
                                                    (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                        ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                  P3.Encoding.keyedDigest).checkWitness
                                                              s bits (grind s bits)).1 =
                                                          true) →
                                                      P.verifyBytesPinned vkBytes
                                                          (P3.Wire.encodeClaims
                                                            (P3.batchClaims
                                                              (P3.Complete.honestBytesBatch P P3.Encoding.keyedDigest
                                                                  key sys T bw grind).batch))
                                                          (P3.Wire.encodeMessages bw.messages)
                                                          (P3.Wire.encodeBatchPinned
                                                            (P3.Complete.honestBytesBatch P P3.Encoding.keyedDigest key
                                                              sys T bw grind)) =
                                                        true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Complete.verifyBytesPinned_complete_checked

/--
info: P3.Complete.verifyBytesPinnedOf_complete_bool : ∀ (P : Stark.Profile) (G : P3.DomainSep.KeyedInput → P3.Digest)
  {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          P.stage1Pinning = true →
            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
              (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
              Stark.Admissible.fixedOk sys = true →
                Exec.Stark.rankOk sys = true →
                  Exec.Stark.fixedTraceOk sys T = true →
                    (sys.preprocessedCommit =
                        if Exec.Stark.fixedCircuits sys = [] then none
                        else
                          some
                            (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G)
                              (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                      sys.maxLogDegree ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
                        Stark.Admissible.lookupsPlainOk sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            Exec.Stark.stage2WidthOk 3 sys = true →
                              bw.shards.size ≠ 0 →
                                (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                                  (∀ h < bw.shards.size,
                                      Exec.Stark.pcsShapeOk sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                          (bw.shardAt h) =
                                        true) →
                                    (∀ h < bw.shards.size,
                                        Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                      Stark.Model.Balanced
                                          (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                        P.pinnedPreambleChecks sys
                                              (P3.Complete.honestBytesBatch P G key sys T bw grind).batch =
                                            true →
                                          P.statementAdmitted sys
                                                (P3.batchClaims
                                                  (P3.Complete.honestBytesBatch P G key sys T bw grind).batch)
                                                bw.messages =
                                              true →
                                            (P3.Complete.honestBytesBatch P G key sys T bw grind).wireOk = true →
                                              P3.Wire.ClaimsWireOk
                                                  (P3.batchClaims
                                                    (P3.Complete.honestBytesBatch P G key sys T bw grind).batch) →
                                                P3.Wire.MessagesWireOk bw.messages →
                                                  Exec.Stark.BatchDenominatorsOk P3.GoldilocksExt3.starkModel sys T bw
                                                      (P3.GoldilocksExt3.starkModel.ext.toModel
                                                        (Exec.Stark.honestLookup P3.GoldilocksExt3.starkModel sys T
                                                            (Merkle.root
                                                              (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                            (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                            (fun h =>
                                                              Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                sys T (bw.shardAt h))
                                                            (P3.v6BatchInit key)).1)
                                                      (P3.GoldilocksExt3.starkModel.ext.toModel
                                                        (Exec.Stark.honestLookup P3.GoldilocksExt3.starkModel sys T
                                                              (Merkle.root
                                                                (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                              (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                              (fun h =>
                                                                Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                  sys T (bw.shardAt h))
                                                              (P3.v6BatchInit key)).2.1) →
                                                    (∀ h < bw.shards.size,
                                                        Exec.Stark.ShardPointsGood P3.GoldilocksExt3.starkModel sys
                                                          (bw.shardAt h)
                                                          (P3.GoldilocksExt3.starkModel.ext.toModel
                                                            (Exec.Stark.honestZeta P3.GoldilocksExt3.starkModel sys T
                                                              (Merkle.root
                                                                (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                              (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G)
                                                              (Exec.Stark.tensorPcsProve P3.GoldilocksExt3.starkModel
                                                                P.multiArity
                                                                (Exec.HonestMmcs.pruned
                                                                  (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                                (Exec.HonestMmcs.pruned
                                                                  (P3.ByteOracle.ext3HasherOf P3.DomainSep.v6Batch G))
                                                                (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G)
                                                                grind)
                                                              bw
                                                              (fun h =>
                                                                Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                  sys T (bw.shardAt h))
                                                              (P3.v6BatchInit key) h))
                                                          (P3.GoldilocksExt3.starkModel.ext.toModel
                                                            (Exec.Stark.honestZ0 P3.GoldilocksExt3.starkModel sys
                                                                (Merkle.root
                                                                  (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                                (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                                (fun h =>
                                                                  Exec.Stark.honestShardPolys
                                                                    P3.GoldilocksExt3.starkModel sys T (bw.shardAt h))
                                                                (P3.v6BatchInit key)).1)) →
                                                      (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                          ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                    G).checkWitness
                                                                s bits (grind s bits)).1 =
                                                            true) →
                                                        P.verifyBytesPinnedOf G vkBytes
                                                            (P3.Wire.encodeClaims
                                                              (P3.batchClaims
                                                                (P3.Complete.honestBytesBatch P G key sys T bw
                                                                    grind).batch))
                                                            (P3.Wire.encodeMessages bw.messages)
                                                            (P3.Wire.encodeBatchPinned
                                                              (P3.Complete.honestBytesBatch P G key sys T bw grind)) =
                                                          true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete_bool

/--
info: P3.Complete.verifyBytesOf_complete_checked : ∀ (P : Stark.Profile) (G : P3.DomainSep.KeyedInput → P3.Digest)
  {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
            (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
            sys.FixedOk →
              Exec.Stark.rankOk sys = true →
                Exec.Stark.fixedTraceOk sys T = true →
                  (sys.preprocessedCommit =
                      if Exec.Stark.fixedCircuits sys = [] then none
                      else
                        some
                          (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G)
                            (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                    sys.maxLogDegree ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
                      (∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain) →
                        (∀ c ∈ sys.circuits.toList,
                            c.stage2Width =
                              Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize *
                                P3.GoldilocksExt3.starkModel.extData.d) →
                          bw.shards.size ≠ 0 →
                            (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                              (∀ h < bw.shards.size,
                                  Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                      (bw.shardAt h) =
                                    true) →
                                (∀ h < bw.shards.size,
                                    Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                  Stark.Model.Balanced
                                      (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                    P.preambleOk sys (P3.Complete.honestBytesBatchU P G key sys T bw grind) = true →
                                      P.statementAdmitted sys
                                            (P3.batchClaims (P3.Complete.honestBytesBatchU P G key sys T bw grind))
                                            bw.messages =
                                          true →
                                        (P3.Complete.honestBytesBatchU P G key sys T bw grind).wireOk = true →
                                          P3.Wire.ClaimsWireOk
                                              (P3.batchClaims (P3.Complete.honestBytesBatchU P G key sys T bw grind)) →
                                            P3.Wire.MessagesWireOk bw.messages →
                                              Exec.Stark.BatchDenominatorsOk P3.GoldilocksExt3.starkModel sys T bw
                                                  (P3.GoldilocksExt3.starkModel.ext.toModel
                                                    (Exec.Stark.honestLookupU P3.GoldilocksExt3.starkModel sys
                                                        (Merkle.root
                                                          (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                        (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                        (fun h =>
                                                          Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel sys T
                                                            (bw.shardAt h))
                                                        (P3.v6BatchInit key)).1)
                                                  (P3.GoldilocksExt3.starkModel.ext.toModel
                                                    (Exec.Stark.honestLookupU P3.GoldilocksExt3.starkModel sys
                                                          (Merkle.root
                                                            (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                          (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                          (fun h =>
                                                            Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel sys
                                                              T (bw.shardAt h))
                                                          (P3.v6BatchInit key)).2.1) →
                                                (∀ h < bw.shards.size,
                                                    Exec.Stark.ShardPointsGoodU P3.GoldilocksExt3.starkModel sys
                                                      (bw.shardAt h)
                                                      (P3.GoldilocksExt3.starkModel.ext.toModel
                                                        (Exec.Stark.honestZetaU P3.GoldilocksExt3.starkModel sys T
                                                          (Merkle.root
                                                            (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                          (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G)
                                                          (Exec.Stark.tensorPcsProve P3.GoldilocksExt3.starkModel
                                                            P.multiArity
                                                            (Exec.HonestMmcs.pruned
                                                              (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                            (Exec.HonestMmcs.pruned
                                                              (P3.ByteOracle.ext3HasherOf P3.DomainSep.v6Batch G))
                                                            (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) grind)
                                                          bw
                                                          (fun h =>
                                                            Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel sys
                                                              T (bw.shardAt h))
                                                          (P3.v6BatchInit key) h))) →
                                                  (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                      ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G).checkWitness
                                                            s bits (grind s bits)).1 =
                                                        true) →
                                                    P.verifyBytesOf G vkBytes
                                                        (P3.Wire.encodeClaims
                                                          (P3.batchClaims
                                                            (P3.Complete.honestBytesBatchU P G key sys T bw grind)))
                                                        (P3.Wire.encodeMessages bw.messages)
                                                        (P3.Wire.encodeBatch
                                                          (P3.Complete.honestBytesBatchU P G key sys T bw grind)) =
                                                      true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Complete.verifyBytesOf_complete_checked

/--
info: P3.HonestRunC.run_honestRunC : ∀ (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (key : P3.Wire.Key) (bw : Exec.Stark.BatchWitness P3.Goldilocks) (GM GT : P3.DomainSep.KeyedInput → P3.Digest)
  (P : Stark.Profile) (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
  Oracle.OracleComp.run GT (P3.HonestRunC.honestRunC sys T key bw GM) = true ↔
    Exec.Stark.ChallengesGood P3.GoldilocksExt3.starkModel sys T bw
      (P3.Complete.honestChallengeTuple P (P3.OracleSplit.mix GM GT) key sys T bw grind)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestRunC.run_honestRunC

/--
info: P3.HonestRunC.run_honestRunUC : ∀ (sys : Stark.System P3.Goldilocks P3.Digest) (T : Exec.Stark.FixedTrace P3.Goldilocks)
  (key : P3.Wire.Key) (bw : Exec.Stark.BatchWitness P3.Goldilocks) (GM GT : P3.DomainSep.KeyedInput → P3.Digest)
  (P : Stark.Profile) (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
  Oracle.OracleComp.run GT (P3.HonestRunC.honestRunUC sys T key bw GM) = true ↔
    Exec.Stark.ChallengesGoodU P3.GoldilocksExt3.starkModel sys T bw
      (P3.Complete.honestChallengeTupleU P (P3.OracleSplit.mix GM GT) key sys T bw grind)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestRunC.run_honestRunUC

/--
info: P3.HonestRunBound.badQFraction : P3.HonestRunOracle.BadQFraction
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestRunBound.badQFraction

/--
info: P3.HonestRunBound.verifyBytesPinned_complete_prob : ∀ (P : Stark.Profile) {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          P.stage1Pinning = true →
            ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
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
                          bw.shards.size ≠ 0 →
                            (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                              (∀ h < bw.shards.size,
                                  Exec.Stark.pcsShapeOk sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                      (bw.shardAt h) =
                                    true) →
                                (∀ h < bw.shards.size,
                                    ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                      (sys.circuits.getD p.1 default).quotientFitsOk
                                          ((bw.shardAt h).logDegrees.getD p.2 0) =
                                        true) →
                                  (∀ h < bw.shards.size,
                                      Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                    Stark.Model.Balanced
                                        (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                      P3.Wire.MessagesWireOk bw.messages →
                                        ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest) {ε : ℝ},
                                          P3.HonestRunBound.HonestRunIdealBound
                                              (P3.HonestRunC.honestRunC sys T key bw GM) ε →
                                            Oracle.OracleComp.prob (fun b x => b = false)
                                                  (P3.HonestRunC.honestRunC sys T key bw GM) [] ≤
                                                ε +
                                                  P3.HonestRunBound.collisionBound
                                                    (P3.HonestRunBound.runQueries bw.shards.size) ∧
                                              ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                                Oracle.OracleComp.run GT (P3.HonestRunC.honestRunC sys T key bw GM) =
                                                    true →
                                                  (sys.preprocessedCommit =
                                                      if Exec.Stark.fixedCircuits sys = [] then none
                                                      else
                                                        some
                                                          (Merkle.root
                                                            (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch GM)
                                                            (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys
                                                              T))) →
                                                    P.pinnedPreambleChecks sys
                                                          (P3.Complete.honestBytesBatch P (P3.OracleSplit.mix GM GT) key
                                                              sys T bw grind).batch =
                                                        true →
                                                      P.statementAdmitted sys
                                                            (P3.batchClaims
                                                              (P3.Complete.honestBytesBatch P (P3.OracleSplit.mix GM GT)
                                                                  key sys T bw grind).batch)
                                                            bw.messages =
                                                          true →
                                                        (P3.Complete.honestBytesBatch P (P3.OracleSplit.mix GM GT) key
                                                                sys T bw grind).wireOk =
                                                            true →
                                                          P3.Wire.ClaimsWireOk
                                                              (P3.batchClaims
                                                                (P3.Complete.honestBytesBatch P
                                                                    (P3.OracleSplit.mix GM GT) key sys T bw
                                                                    grind).batch) →
                                                            (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                                ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                          (P3.OracleSplit.mix GM GT)).checkWitness
                                                                      s bits (grind s bits)).1 =
                                                                  true) →
                                                              P.verifyBytesPinnedOf (P3.OracleSplit.mix GM GT) vkBytes
                                                                  (P3.Wire.encodeClaims
                                                                    (P3.batchClaims
                                                                      (P3.Complete.honestBytesBatch P
                                                                          (P3.OracleSplit.mix GM GT) key sys T bw
                                                                          grind).batch))
                                                                  (P3.Wire.encodeMessages bw.messages)
                                                                  (P3.Wire.encodeBatchPinned
                                                                    (P3.Complete.honestBytesBatch P
                                                                      (P3.OracleSplit.mix GM GT) key sys T bw grind)) =
                                                                true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestRunBound.verifyBytesPinned_complete_prob

/--
info: P3.HonestRunBound.verifyBytes_complete_prob : ∀ (P : Stark.Profile) {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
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
                        bw.shards.size ≠ 0 →
                          (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                            (∀ h < bw.shards.size,
                                Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                    (bw.shardAt h) =
                                  true) →
                              (∀ h < bw.shards.size,
                                  ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                    (sys.circuits.getD p.1 default).quotientFitsOk
                                        ((bw.shardAt h).logDegrees.getD p.2 0) =
                                      true) →
                                (∀ h < bw.shards.size,
                                    Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                  Stark.Model.Balanced
                                      (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                    P3.Wire.MessagesWireOk bw.messages →
                                      ∀ (GM : P3.DomainSep.KeyedInput → P3.Digest) {ε : ℝ},
                                        P3.HonestRunBound.HonestRunIdealBound
                                            (P3.HonestRunC.honestRunUC sys T key bw GM) ε →
                                          Oracle.OracleComp.prob (fun b x => b = false)
                                                (P3.HonestRunC.honestRunUC sys T key bw GM) [] ≤
                                              ε +
                                                P3.HonestRunBound.collisionBound
                                                  (P3.HonestRunBound.runQueries bw.shards.size) ∧
                                            ∀ (GT : P3.DomainSep.KeyedInput → P3.Digest),
                                              Oracle.OracleComp.run GT (P3.HonestRunC.honestRunUC sys T key bw GM) =
                                                  true →
                                                (sys.preprocessedCommit =
                                                    if Exec.Stark.fixedCircuits sys = [] then none
                                                    else
                                                      some
                                                        (Merkle.root
                                                          (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch GM)
                                                          (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                                                  P.preambleOk sys
                                                        (P3.Complete.honestBytesBatchU P (P3.OracleSplit.mix GM GT) key
                                                          sys T bw grind) =
                                                      true →
                                                    P.statementAdmitted sys
                                                          (P3.batchClaims
                                                            (P3.Complete.honestBytesBatchU P (P3.OracleSplit.mix GM GT)
                                                              key sys T bw grind))
                                                          bw.messages =
                                                        true →
                                                      (P3.Complete.honestBytesBatchU P (P3.OracleSplit.mix GM GT) key
                                                              sys T bw grind).wireOk =
                                                          true →
                                                        P3.Wire.ClaimsWireOk
                                                            (P3.batchClaims
                                                              (P3.Complete.honestBytesBatchU P
                                                                (P3.OracleSplit.mix GM GT) key sys T bw grind)) →
                                                          (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                              ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                        (P3.OracleSplit.mix GM GT)).checkWitness
                                                                    s bits (grind s bits)).1 =
                                                                true) →
                                                            P.verifyBytesOf (P3.OracleSplit.mix GM GT) vkBytes
                                                                (P3.Wire.encodeClaims
                                                                  (P3.batchClaims
                                                                    (P3.Complete.honestBytesBatchU P
                                                                      (P3.OracleSplit.mix GM GT) key sys T bw grind)))
                                                                (P3.Wire.encodeMessages bw.messages)
                                                                (P3.Wire.encodeBatch
                                                                  (P3.Complete.honestBytesBatchU P
                                                                    (P3.OracleSplit.mix GM GT) key sys T bw grind)) =
                                                              true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.HonestRunBound.verifyBytes_complete_prob

/--
info: P3.PowSearch.grindList_passes_of_searchM : ∀ (G : P3.DomainSep.KeyedInput → P3.Digest) {s : P3.ChallengerState},
  s.exhausted = false →
    ∀ {bits : ℕ},
      bits ≠ 0 →
        ∀ (cands : List P3.Goldilocks) (dflt : P3.Goldilocks),
          Oracle.OracleComp.run G (P3.PowSearch.searchM s bits cands) = true →
            ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G).checkWitness s bits
                  (P3.PowSearch.grindList (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) cands dflt s bits)).1 =
              true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PowSearch.grindList_passes_of_searchM

/--
info: P3.PowSearch.prob_searchM_false_le : ∀ (s : P3.ChallengerState) {bits : ℕ},
  bits ≤ 64 →
    ∀ (ws : List P3.Goldilocks) (l : Oracle.Log P3.ByteOracle.ByteAns),
      (List.map (P3.PowSearch.powQuery s) ws).Nodup →
        (∀ w ∈ ws, List.dlookup (P3.PowSearch.powQuery s w) l = none) →
          Oracle.OracleComp.prob (fun b x => b = false) (P3.PowSearch.searchM s bits ws) l ≤
            (1 - 1 / 2 ^ bits) ^ ws.length
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PowSearch.prob_searchM_false_le

/--
info: P3.Complete.verifyBytesOf_complete : ∀ (P : Stark.Profile) (G : P3.DomainSep.KeyedInput → P3.Digest)
  {vkBytes : ByteArray} {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
            (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
            sys.FixedOk →
              Exec.Stark.rankOk sys = true →
                Exec.Stark.fixedTraceOk sys T = true →
                  (sys.preprocessedCommit =
                      if Exec.Stark.fixedCircuits sys = [] then none
                      else
                        some
                          (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G)
                            (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                    sys.maxLogDegree ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
                      (∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain) →
                        (∀ c ∈ sys.circuits.toList,
                            c.stage2Width =
                              Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize *
                                P3.GoldilocksExt3.starkModel.extData.d) →
                          bw.shards.size ≠ 0 →
                            (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                              (∀ h < bw.shards.size,
                                  Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                      (bw.shardAt h) =
                                    true) →
                                (∀ h < bw.shards.size,
                                    ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                      (sys.circuits.getD p.1 default).quotientFitsOk
                                          ((bw.shardAt h).logDegrees.getD p.2 0) =
                                        true) →
                                  (∀ h < bw.shards.size,
                                      Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                    Stark.Model.Balanced
                                        (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                      P.preambleOk sys (P3.Complete.honestBytesBatchU P G key sys T bw grind) = true →
                                        P.statementAdmitted sys
                                              (P3.batchClaims (P3.Complete.honestBytesBatchU P G key sys T bw grind))
                                              bw.messages =
                                            true →
                                          (P3.Complete.honestBytesBatchU P G key sys T bw grind).wireOk = true →
                                            P3.Wire.ClaimsWireOk
                                                (P3.batchClaims
                                                  (P3.Complete.honestBytesBatchU P G key sys T bw grind)) →
                                              P3.Wire.MessagesWireOk bw.messages →
                                                Exec.Stark.BatchDenominatorsOk P3.GoldilocksExt3.starkModel sys T bw
                                                    (P3.GoldilocksExt3.starkModel.ext.toModel
                                                      (Exec.Stark.honestLookupU P3.GoldilocksExt3.starkModel sys
                                                          (Merkle.root
                                                            (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                          (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                          (fun h =>
                                                            Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel sys
                                                              T (bw.shardAt h))
                                                          (P3.v6BatchInit key)).1)
                                                    (P3.GoldilocksExt3.starkModel.ext.toModel
                                                      (Exec.Stark.honestLookupU P3.GoldilocksExt3.starkModel sys
                                                            (Merkle.root
                                                              (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                            (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                            (fun h =>
                                                              Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                sys T (bw.shardAt h))
                                                            (P3.v6BatchInit key)).2.1) →
                                                  (∀ h < bw.shards.size,
                                                      Exec.Stark.ShardPointsGoodU P3.GoldilocksExt3.starkModel sys
                                                        (bw.shardAt h)
                                                        (P3.GoldilocksExt3.starkModel.ext.toModel
                                                          (Exec.Stark.honestZetaU P3.GoldilocksExt3.starkModel sys T
                                                            (Merkle.root
                                                              (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                            (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G)
                                                            (Exec.Stark.tensorPcsProve P3.GoldilocksExt3.starkModel
                                                              P.multiArity
                                                              (Exec.HonestMmcs.pruned
                                                                (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                              (Exec.HonestMmcs.pruned
                                                                (P3.ByteOracle.ext3HasherOf P3.DomainSep.v6Batch G))
                                                              (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) grind)
                                                            bw
                                                            (fun h =>
                                                              Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                sys T (bw.shardAt h))
                                                            (P3.v6BatchInit key) h))) →
                                                    (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                        ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                  G).checkWitness
                                                              s bits (grind s bits)).1 =
                                                          true) →
                                                      P.verifyBytesOf G vkBytes
                                                          (P3.Wire.encodeClaims
                                                            (P3.batchClaims
                                                              (P3.Complete.honestBytesBatchU P G key sys T bw grind)))
                                                          (P3.Wire.encodeMessages bw.messages)
                                                          (P3.Wire.encodeBatch
                                                            (P3.Complete.honestBytesBatchU P G key sys T bw grind)) =
                                                        true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Complete.verifyBytesOf_complete

/--
info: P3.Complete.verifyBytes_complete : ∀ (P : Stark.Profile) {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
            (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
            sys.FixedOk →
              Exec.Stark.rankOk sys = true →
                Exec.Stark.fixedTraceOk sys T = true →
                  (sys.preprocessedCommit =
                      if Exec.Stark.fixedCircuits sys = [] then none
                      else
                        some
                          (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch P3.Encoding.keyedDigest)
                            (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                    sys.maxLogDegree ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
                      (∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain) →
                        (∀ c ∈ sys.circuits.toList,
                            c.stage2Width =
                              Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize *
                                P3.GoldilocksExt3.starkModel.extData.d) →
                          bw.shards.size ≠ 0 →
                            (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                              (∀ h < bw.shards.size,
                                  Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                      (bw.shardAt h) =
                                    true) →
                                (∀ h < bw.shards.size,
                                    ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                      (sys.circuits.getD p.1 default).quotientFitsOk
                                          ((bw.shardAt h).logDegrees.getD p.2 0) =
                                        true) →
                                  (∀ h < bw.shards.size,
                                      Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                    Stark.Model.Balanced
                                        (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                      P.preambleOk sys
                                            (P3.Complete.honestBytesBatchU P P3.Encoding.keyedDigest key sys T bw
                                              grind) =
                                          true →
                                        P.statementAdmitted sys
                                              (P3.batchClaims
                                                (P3.Complete.honestBytesBatchU P P3.Encoding.keyedDigest key sys T bw
                                                  grind))
                                              bw.messages =
                                            true →
                                          (P3.Complete.honestBytesBatchU P P3.Encoding.keyedDigest key sys T bw
                                                  grind).wireOk =
                                              true →
                                            P3.Wire.ClaimsWireOk
                                                (P3.batchClaims
                                                  (P3.Complete.honestBytesBatchU P P3.Encoding.keyedDigest key sys T bw
                                                    grind)) →
                                              P3.Wire.MessagesWireOk bw.messages →
                                                Exec.Stark.BatchDenominatorsOk P3.GoldilocksExt3.starkModel sys T bw
                                                    (P3.GoldilocksExt3.starkModel.ext.toModel
                                                      (Exec.Stark.honestLookupU P3.GoldilocksExt3.starkModel sys
                                                          (Merkle.root
                                                            (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                              P3.Encoding.keyedDigest))
                                                          (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                            P3.Encoding.keyedDigest)
                                                          bw
                                                          (fun h =>
                                                            Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel sys
                                                              T (bw.shardAt h))
                                                          (P3.v6BatchInit key)).1)
                                                    (P3.GoldilocksExt3.starkModel.ext.toModel
                                                      (Exec.Stark.honestLookupU P3.GoldilocksExt3.starkModel sys
                                                            (Merkle.root
                                                              (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                P3.Encoding.keyedDigest))
                                                            (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                              P3.Encoding.keyedDigest)
                                                            bw
                                                            (fun h =>
                                                              Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                sys T (bw.shardAt h))
                                                            (P3.v6BatchInit key)).2.1) →
                                                  (∀ h < bw.shards.size,
                                                      Exec.Stark.ShardPointsGoodU P3.GoldilocksExt3.starkModel sys
                                                        (bw.shardAt h)
                                                        (P3.GoldilocksExt3.starkModel.ext.toModel
                                                          (Exec.Stark.honestZetaU P3.GoldilocksExt3.starkModel sys T
                                                            (Merkle.root
                                                              (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                P3.Encoding.keyedDigest))
                                                            (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                              P3.Encoding.keyedDigest)
                                                            (Exec.Stark.tensorPcsProve P3.GoldilocksExt3.starkModel
                                                              P.multiArity
                                                              (Exec.HonestMmcs.pruned
                                                                (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                  P3.Encoding.keyedDigest))
                                                              (Exec.HonestMmcs.pruned
                                                                (P3.ByteOracle.ext3HasherOf P3.DomainSep.v6Batch
                                                                  P3.Encoding.keyedDigest))
                                                              (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                P3.Encoding.keyedDigest)
                                                              grind)
                                                            bw
                                                            (fun h =>
                                                              Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                sys T (bw.shardAt h))
                                                            (P3.v6BatchInit key) h))) →
                                                    (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                        ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                  P3.Encoding.keyedDigest).checkWitness
                                                              s bits (grind s bits)).1 =
                                                          true) →
                                                      P.verifyBytes vkBytes
                                                          (P3.Wire.encodeClaims
                                                            (P3.batchClaims
                                                              (P3.Complete.honestBytesBatchU P P3.Encoding.keyedDigest
                                                                key sys T bw grind)))
                                                          (P3.Wire.encodeMessages bw.messages)
                                                          (P3.Wire.encodeBatch
                                                            (P3.Complete.honestBytesBatchU P P3.Encoding.keyedDigest key
                                                              sys T bw grind)) =
                                                        true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Complete.verifyBytes_complete

/--
info: P3.Complete.verifyBytesOf_complete_except : ∀ (P : Stark.Profile) {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      sys.fri = P.fri →
        P.zk = false →
          ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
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
                        bw.shards.size ≠ 0 →
                          (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                            (∀ h < bw.shards.size,
                                Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                    (bw.shardAt h) =
                                  true) →
                              (∀ h < bw.shards.size,
                                  ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                    (sys.circuits.getD p.1 default).quotientFitsOk
                                        ((bw.shardAt h).logDegrees.getD p.2 0) =
                                      true) →
                                (∀ h < bw.shards.size,
                                    Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                  Stark.Model.Balanced
                                      (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                    P3.Wire.MessagesWireOk bw.messages →
                                      (∀ (G : P3.DomainSep.KeyedInput → P3.Digest),
                                          (sys.preprocessedCommit =
                                              if Exec.Stark.fixedCircuits sys = [] then none
                                              else
                                                some
                                                  (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G)
                                                    (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                                            P.preambleOk sys (P3.Complete.honestBytesBatchU P G key sys T bw grind) =
                                                true →
                                              P.statementAdmitted sys
                                                    (P3.batchClaims
                                                      (P3.Complete.honestBytesBatchU P G key sys T bw grind))
                                                    bw.messages =
                                                  true →
                                                (P3.Complete.honestBytesBatchU P G key sys T bw grind).wireOk = true →
                                                  P3.Wire.ClaimsWireOk
                                                      (P3.batchClaims
                                                        (P3.Complete.honestBytesBatchU P G key sys T bw grind)) →
                                                    (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                        ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                  G).checkWitness
                                                              s bits (grind s bits)).1 =
                                                          true) →
                                                      Exec.Stark.ChallengesGoodU P3.GoldilocksExt3.starkModel sys T bw
                                                          (P3.Complete.honestChallengeTupleU P G key sys T bw grind) →
                                                        P.verifyBytesOf G vkBytes
                                                            (P3.Wire.encodeClaims
                                                              (P3.batchClaims
                                                                (P3.Complete.honestBytesBatchU P G key sys T bw grind)))
                                                            (P3.Wire.encodeMessages bw.messages)
                                                            (P3.Wire.encodeBatch
                                                              (P3.Complete.honestBytesBatchU P G key sys T bw grind)) =
                                                          true) ∧
                                        Oracle.FractionLE
                                          (fun c => ¬Exec.Stark.ChallengesGoodU P3.GoldilocksExt3.starkModel sys T bw c)
                                          (↑((List.map Prod.snd
                                                    (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T
                                                      bw)).length +
                                                ∑ h,
                                                  Stark.Model.pointBadCount sys.fri.logBlowup
                                                    (Exec.Stark.shardKsU sys (bw.shardAt ↑h)
                                                      P3.GoldilocksExt3.starkModel.extData.d)) /
                                            ↑(Fintype.card P3.Fp3Model))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Complete.verifyBytesOf_complete_except

/--
info: P3.Complete.verifyBytesOf_complete_compact400KBBalanced : ∀ (P : Stark.Profile),
  P.fri = FriParams.compact400KBBalanced →
    ∀ (G : P3.DomainSep.KeyedInput → P3.Digest) {vkBytes : ByteArray} {key : P3.Wire.Key}
      {sys : Stark.System P3.Goldilocks P3.Digest},
      P3.Wire.decodeKey vkBytes = some key →
        key.toSystem = some sys →
          sys.fri = P.fri →
            P.zk = false →
              ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
                (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
                sys.FixedOk →
                  Exec.Stark.rankOk sys = true →
                    Exec.Stark.fixedTraceOk sys T = true →
                      (sys.preprocessedCommit =
                          if Exec.Stark.fixedCircuits sys = [] then none
                          else
                            some
                              (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G)
                                (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                        sys.maxLogDegree ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
                          (∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain) →
                            (∀ c ∈ sys.circuits.toList,
                                c.stage2Width =
                                  Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize *
                                    P3.GoldilocksExt3.starkModel.extData.d) →
                              bw.shards.size ≠ 0 →
                                (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                                  (∀ h < bw.shards.size,
                                      Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                          (bw.shardAt h) =
                                        true) →
                                    (∀ h < bw.shards.size,
                                        ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                          (sys.circuits.getD p.1 default).quotientFitsOk
                                              ((bw.shardAt h).logDegrees.getD p.2 0) =
                                            true) →
                                      (∀ h < bw.shards.size,
                                          Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                        Stark.Model.Balanced
                                            (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                          P.preambleOk sys (P3.Complete.honestBytesBatchU P G key sys T bw grind) =
                                              true →
                                            P.statementAdmitted sys
                                                  (P3.batchClaims
                                                    (P3.Complete.honestBytesBatchU P G key sys T bw grind))
                                                  bw.messages =
                                                true →
                                              (P3.Complete.honestBytesBatchU P G key sys T bw grind).wireOk = true →
                                                P3.Wire.ClaimsWireOk
                                                    (P3.batchClaims
                                                      (P3.Complete.honestBytesBatchU P G key sys T bw grind)) →
                                                  P3.Wire.MessagesWireOk bw.messages →
                                                    Exec.Stark.BatchDenominatorsOk P3.GoldilocksExt3.starkModel sys T bw
                                                        (P3.GoldilocksExt3.starkModel.ext.toModel
                                                          (Exec.Stark.honestLookupU P3.GoldilocksExt3.starkModel sys
                                                              (Merkle.root
                                                                (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                              (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                              (fun h =>
                                                                Exec.Stark.honestShardPolys P3.GoldilocksExt3.starkModel
                                                                  sys T (bw.shardAt h))
                                                              (P3.v6BatchInit key)).1)
                                                        (P3.GoldilocksExt3.starkModel.ext.toModel
                                                          (Exec.Stark.honestLookupU P3.GoldilocksExt3.starkModel sys
                                                                (Merkle.root
                                                                  (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                                (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                                (fun h =>
                                                                  Exec.Stark.honestShardPolys
                                                                    P3.GoldilocksExt3.starkModel sys T (bw.shardAt h))
                                                                (P3.v6BatchInit key)).2.1) →
                                                      (∀ h < bw.shards.size,
                                                          Exec.Stark.ShardPointsGoodU P3.GoldilocksExt3.starkModel sys
                                                            (bw.shardAt h)
                                                            (P3.GoldilocksExt3.starkModel.ext.toModel
                                                              (Exec.Stark.honestZetaU P3.GoldilocksExt3.starkModel sys T
                                                                (Merkle.root
                                                                  (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                                (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G)
                                                                (Exec.Stark.tensorPcsProve P3.GoldilocksExt3.starkModel
                                                                  P.multiArity
                                                                  (Exec.HonestMmcs.pruned
                                                                    (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                                  (Exec.HonestMmcs.pruned
                                                                    (P3.ByteOracle.ext3HasherOf P3.DomainSep.v6Batch G))
                                                                  (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G)
                                                                  grind)
                                                                bw
                                                                (fun h =>
                                                                  Exec.Stark.honestShardPolys
                                                                    P3.GoldilocksExt3.starkModel sys T (bw.shardAt h))
                                                                (P3.v6BatchInit key) h))) →
                                                        (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                            ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                      G).checkWitness
                                                                  s bits (grind s bits)).1 =
                                                              true) →
                                                          P.multiArity = true ∧
                                                            P.verifyBytesOf G vkBytes
                                                                (P3.Wire.encodeClaims
                                                                  (P3.batchClaims
                                                                    (P3.Complete.honestBytesBatchU P G key sys T bw
                                                                      grind)))
                                                                (P3.Wire.encodeMessages bw.messages)
                                                                (P3.Wire.encodeBatch
                                                                  (P3.Complete.honestBytesBatchU P G key sys T bw
                                                                    grind)) =
                                                              true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Complete.verifyBytesOf_complete_compact400KBBalanced

/--
info: P3.Complete.verifyBytesPinnedOf_complete_compact400KBBalanced : ∀ (P : Stark.Profile),
  P.fri = FriParams.compact400KBBalanced →
    ∀ (G : P3.DomainSep.KeyedInput → P3.Digest) {vkBytes : ByteArray} {key : P3.Wire.Key}
      {sys : Stark.System P3.Goldilocks P3.Digest},
      P3.Wire.decodeKey vkBytes = some key →
        key.toPinnedSystem = some sys →
          sys.fri = P.fri →
            P.zk = false →
              P.stage1Pinning = true →
                ∀ (T : Exec.Stark.FixedTrace P3.Goldilocks) (bw : Exec.Stark.BatchWitness P3.Goldilocks)
                  (grind : P3.ChallengerState → ℕ → P3.Goldilocks),
                  sys.FixedOk →
                    Exec.Stark.rankOk sys = true →
                      Exec.Stark.fixedTraceOk sys T = true →
                        (sys.preprocessedCommit =
                            if Exec.Stark.fixedCircuits sys = [] then none
                            else
                              some
                                (Merkle.root (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G)
                                  (Exec.Stark.fixedMatsF P3.GoldilocksExt3.starkModel sys T))) →
                          sys.maxLogDegree ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
                            (∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain) →
                              (∀ c ∈ sys.circuits.toList,
                                  c.stage2Width =
                                    Stark.lookupGroups c.graph.lookups.size c.lookupGroupSize *
                                      P3.GoldilocksExt3.starkModel.extData.d) →
                                bw.shards.size ≠ 0 →
                                  (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                                    (∀ h < bw.shards.size,
                                        Exec.Stark.pcsShapeOk sys (ExtensionOps.degree P3.Goldilocks P3.GoldilocksExt3)
                                            (bw.shardAt h) =
                                          true) →
                                      (∀ h < bw.shards.size,
                                          ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                            (sys.circuits.getD p.1 default).quotientFitsOk
                                                ((bw.shardAt h).logDegrees.getD p.2 0) =
                                              true) →
                                        (∀ h < bw.shards.size,
                                            Exec.Stark.ZerosHold P3.GoldilocksExt3.starkModel sys T (bw.shardAt h)) →
                                          Stark.Model.Balanced
                                              (Exec.Stark.honestBatchItems P3.GoldilocksExt3.starkModel sys T bw) →
                                            P.pinnedPreambleChecks sys
                                                  (P3.Complete.honestBytesBatch P G key sys T bw grind).batch =
                                                true →
                                              P.statementAdmitted sys
                                                    (P3.batchClaims
                                                      (P3.Complete.honestBytesBatch P G key sys T bw grind).batch)
                                                    bw.messages =
                                                  true →
                                                (P3.Complete.honestBytesBatch P G key sys T bw grind).wireOk = true →
                                                  P3.Wire.ClaimsWireOk
                                                      (P3.batchClaims
                                                        (P3.Complete.honestBytesBatch P G key sys T bw grind).batch) →
                                                    P3.Wire.MessagesWireOk bw.messages →
                                                      Exec.Stark.BatchDenominatorsOk P3.GoldilocksExt3.starkModel sys T
                                                          bw
                                                          (P3.GoldilocksExt3.starkModel.ext.toModel
                                                            (Exec.Stark.honestLookup P3.GoldilocksExt3.starkModel sys T
                                                                (Merkle.root
                                                                  (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                                (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                                (fun h =>
                                                                  Exec.Stark.honestShardPolys
                                                                    P3.GoldilocksExt3.starkModel sys T (bw.shardAt h))
                                                                (P3.v6BatchInit key)).1)
                                                          (P3.GoldilocksExt3.starkModel.ext.toModel
                                                            (Exec.Stark.honestLookup P3.GoldilocksExt3.starkModel sys T
                                                                  (Merkle.root
                                                                    (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                                  (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G) bw
                                                                  (fun h =>
                                                                    Exec.Stark.honestShardPolys
                                                                      P3.GoldilocksExt3.starkModel sys T (bw.shardAt h))
                                                                  (P3.v6BatchInit key)).2.1) →
                                                        (∀ h < bw.shards.size,
                                                            Exec.Stark.ShardPointsGood P3.GoldilocksExt3.starkModel sys
                                                              (bw.shardAt h)
                                                              (P3.GoldilocksExt3.starkModel.ext.toModel
                                                                (Exec.Stark.honestZeta P3.GoldilocksExt3.starkModel sys
                                                                  T
                                                                  (Merkle.root
                                                                    (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch G))
                                                                  (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G)
                                                                  (Exec.Stark.tensorPcsProve
                                                                    P3.GoldilocksExt3.starkModel P.multiArity
                                                                    (Exec.HonestMmcs.pruned
                                                                      (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                        G))
                                                                    (Exec.HonestMmcs.pruned
                                                                      (P3.ByteOracle.ext3HasherOf P3.DomainSep.v6Batch
                                                                        G))
                                                                    (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G)
                                                                    grind)
                                                                  bw
                                                                  (fun h =>
                                                                    Exec.Stark.honestShardPolys
                                                                      P3.GoldilocksExt3.starkModel sys T (bw.shardAt h))
                                                                  (P3.v6BatchInit key) h))
                                                              (P3.GoldilocksExt3.starkModel.ext.toModel
                                                                (Exec.Stark.honestZ0 P3.GoldilocksExt3.starkModel sys
                                                                    (Merkle.root
                                                                      (P3.ByteOracle.baseHasherOf P3.DomainSep.v6Batch
                                                                        G))
                                                                    (P3.ByteOracle.challengerOf P3.DomainSep.v6Batch G)
                                                                    bw
                                                                    (fun h =>
                                                                      Exec.Stark.honestShardPolys
                                                                        P3.GoldilocksExt3.starkModel sys T
                                                                        (bw.shardAt h))
                                                                    (P3.v6BatchInit key)).1)) →
                                                          (∀ (s : P3.ChallengerState) (bits : ℕ),
                                                              ((P3.ByteOracle.challengerOf P3.DomainSep.v6Batch
                                                                        G).checkWitness
                                                                    s bits (grind s bits)).1 =
                                                                true) →
                                                            P.multiArity = true ∧
                                                              P.verifyBytesPinnedOf G vkBytes
                                                                  (P3.Wire.encodeClaims
                                                                    (P3.batchClaims
                                                                      (P3.Complete.honestBytesBatch P G key sys T bw
                                                                          grind).batch))
                                                                  (P3.Wire.encodeMessages bw.messages)
                                                                  (P3.Wire.encodeBatchPinned
                                                                    (P3.Complete.honestBytesBatch P G key sys T bw
                                                                      grind)) =
                                                                true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Complete.verifyBytesPinnedOf_complete_compact400KBBalanced

/--
info: @Exec.Stark.verifyBatchTensorOf_complete : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) [inst_6 : BEq D]
  [LawfulBEq D] [inst_8 : Inhabited D] (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
  (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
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
                  ∀ (bw : Exec.Stark.BatchWitness F) (init : σ),
                    bw.shards.size ≠ 0 →
                      (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                        (∀ h < bw.shards.size,
                            Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree F EF) (bw.shardAt h) = true) →
                          (∀ h < bw.shards.size,
                              ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) =
                                  true) →
                            (∀ h < bw.shards.size, Exec.Stark.ZerosHold M sys T (bw.shardAt h)) →
                              Stark.Model.Balanced (Exec.Stark.honestBatchItems M sys T bw) →
                                Exec.Stark.BatchDenominatorsOk M sys T bw
                                    (M.ext.toModel
                                      (Exec.Stark.honestLookupU M sys commitIn chal bw
                                          (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init).1)
                                    (M.ext.toModel
                                      (Exec.Stark.honestLookupU M sys commitIn chal bw
                                            (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init).2.1) →
                                  (∀ h < bw.shards.size,
                                      Exec.Stark.ShardPointsGoodU M sys (bw.shardAt h)
                                        (M.ext.toModel
                                          (Exec.Stark.honestZetaU M sys T commitIn chal prover.prove bw
                                            (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init h))) →
                                    autoParam
                                        (∀ h < bw.shards.size,
                                          Exec.Stark.ShardPreU M sys T commitIn chal prover (bw.shardAt h)
                                            (Exec.Stark.honestShardPolys M sys T (bw.shardAt h))
                                            (Exec.Stark.honestLookupU M sys commitIn chal bw
                                                  (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h))
                                                  init).2.2
                                            (Exec.Stark.honestLookupU M sys commitIn chal bw
                                                (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init).1
                                            (Exec.Stark.honestLookupU M sys commitIn chal bw
                                                  (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h))
                                                  init).2.1
                                            h)
                                        Exec.Stark.verifyBatchTensorOf_complete._auto_1 →
                                      Exec.Stark.verifyBatchTensorOf multiArity inputMmcs friMmcs chal init sys
                                          (Exec.Stark.honestBatch M sys T commitIn chal prover.prove bw
                                            (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init) =
                                        true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorOf_complete

/--
info: @Exec.Stark.verifyBatchTensor_complete : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) [inst_6 : BEq D]
  [LawfulBEq D] [inst_8 : Inhabited D] (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D)
  (commitIn : List (Merkle.Matrix F) → D)
  (prover : Exec.Stark.PcsProver M commitIn (Exec.Stark.pinnedPcsCheck false inputMmcs friMmcs chal)),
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
                  ∀ (bw : Exec.Stark.BatchWitness F) (init : σ),
                    bw.shards.size ≠ 0 →
                      (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                        (∀ h < bw.shards.size,
                            Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree F EF) (bw.shardAt h) = true) →
                          (∀ h < bw.shards.size,
                              ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) =
                                  true) →
                            (∀ h < bw.shards.size, Exec.Stark.ZerosHold M sys T (bw.shardAt h)) →
                              Stark.Model.Balanced (Exec.Stark.honestBatchItems M sys T bw) →
                                Exec.Stark.BatchDenominatorsOk M sys T bw
                                    (M.ext.toModel
                                      (Exec.Stark.honestLookupU M sys commitIn chal bw
                                          (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init).1)
                                    (M.ext.toModel
                                      (Exec.Stark.honestLookupU M sys commitIn chal bw
                                            (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init).2.1) →
                                  (∀ h < bw.shards.size,
                                      Exec.Stark.ShardPointsGoodU M sys (bw.shardAt h)
                                        (M.ext.toModel
                                          (Exec.Stark.honestZetaU M sys T commitIn chal prover.prove bw
                                            (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init h))) →
                                    autoParam
                                        (∀ h < bw.shards.size,
                                          Exec.Stark.ShardPreU M sys T commitIn chal prover (bw.shardAt h)
                                            (Exec.Stark.honestShardPolys M sys T (bw.shardAt h))
                                            (Exec.Stark.honestLookupU M sys commitIn chal bw
                                                  (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h))
                                                  init).2.2
                                            (Exec.Stark.honestLookupU M sys commitIn chal bw
                                                (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init).1
                                            (Exec.Stark.honestLookupU M sys commitIn chal bw
                                                  (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h))
                                                  init).2.1
                                            h)
                                        Exec.Stark.verifyBatchTensor_complete._auto_1 →
                                      Stark.verifyBatchTensor inputMmcs friMmcs chal init sys
                                          (Exec.Stark.honestBatch M sys T commitIn chal prover.prove bw
                                            (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init) =
                                        true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.verifyBatchTensor_complete

/--
info: @Exec.Stark.verifyBatchTensorMultiArity_complete : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) [inst_6 : BEq D]
  [LawfulBEq D] [inst_8 : Inhabited D] (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D)
  (commitIn : List (Merkle.Matrix F) → D)
  (prover : Exec.Stark.PcsProver M commitIn (Exec.Stark.pinnedPcsCheck true inputMmcs friMmcs chal)),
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
                  ∀ (bw : Exec.Stark.BatchWitness F) (init : σ),
                    bw.shards.size ≠ 0 →
                      (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                        (∀ h < bw.shards.size,
                            Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree F EF) (bw.shardAt h) = true) →
                          (∀ h < bw.shards.size,
                              ∀ p ∈ (Stark.activeIndices (bw.shardAt h).active).zipIdx,
                                (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) =
                                  true) →
                            (∀ h < bw.shards.size, Exec.Stark.ZerosHold M sys T (bw.shardAt h)) →
                              Stark.Model.Balanced (Exec.Stark.honestBatchItems M sys T bw) →
                                Exec.Stark.BatchDenominatorsOk M sys T bw
                                    (M.ext.toModel
                                      (Exec.Stark.honestLookupU M sys commitIn chal bw
                                          (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init).1)
                                    (M.ext.toModel
                                      (Exec.Stark.honestLookupU M sys commitIn chal bw
                                            (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init).2.1) →
                                  (∀ h < bw.shards.size,
                                      Exec.Stark.ShardPointsGoodU M sys (bw.shardAt h)
                                        (M.ext.toModel
                                          (Exec.Stark.honestZetaU M sys T commitIn chal prover.prove bw
                                            (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init h))) →
                                    autoParam
                                        (∀ h < bw.shards.size,
                                          Exec.Stark.ShardPreU M sys T commitIn chal prover (bw.shardAt h)
                                            (Exec.Stark.honestShardPolys M sys T (bw.shardAt h))
                                            (Exec.Stark.honestLookupU M sys commitIn chal bw
                                                  (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h))
                                                  init).2.2
                                            (Exec.Stark.honestLookupU M sys commitIn chal bw
                                                (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init).1
                                            (Exec.Stark.honestLookupU M sys commitIn chal bw
                                                  (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h))
                                                  init).2.1
                                            h)
                                        Exec.Stark.verifyBatchTensorMultiArity_complete._auto_1 →
                                      Stark.verifyBatchTensorMultiArity inputMmcs friMmcs chal init sys
                                          (Exec.Stark.honestBatch M sys T commitIn chal prover.prove bw
                                            (fun h => Exec.Stark.honestShardPolys M sys T (bw.shardAt h)) init) =
                                        true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorMultiArity_complete

/--
info: @Exec.Stark.verifyBatchTensorOf_honest : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) [inst_6 : BEq D]
  [LawfulBEq D] [inst_8 : Inhabited D] (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
  (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
  (prover : Exec.Stark.PcsProver M commitIn (Exec.Stark.pinnedPcsCheck multiArity inputMmcs friMmcs chal)),
  sys.FixedOk →
    Exec.Stark.rankOk sys = true →
      Exec.Stark.fixedTraceOk sys T = true →
        (sys.preprocessedCommit =
            if Exec.Stark.fixedCircuits sys = [] then none else some (commitIn (Exec.Stark.fixedMatsF M sys T))) →
          ∀ (bw : Exec.Stark.BatchWitness F) (P : ℕ → Exec.Stark.ShardPolys K) (init : σ),
            bw.shards.size ≠ 0 →
              (∀ h < bw.shards.size, Exec.Stark.shardWitnessOk sys (bw.shardAt h) = true) →
                (∀ h < bw.shards.size, Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree F EF) (bw.shardAt h) = true) →
                  (Stark.messagesAccumulator (Exec.Stark.honestLookupU M sys commitIn chal bw P init).1
                          (Exec.Stark.honestLookupU M sys commitIn chal bw P init).2.1
                          (List.map (fun m => (m.args, m.multiplicity)) bw.messages.toList)).1 =
                      true →
                    (∀ h < bw.shards.size,
                        (Stark.claimsAccumulator (Exec.Stark.honestLookupU M sys commitIn chal bw P init).1
                              (Exec.Stark.honestLookupU M sys commitIn chal bw P init).2.1 (bw.shardAt h).claims).1 =
                          true) →
                      (∀ h < bw.shards.size,
                          Exec.Stark.ShardPolys.Honest M sys T (bw.shardAt h) (P h)
                            (M.ext.toModel (Exec.Stark.honestLookupU M sys commitIn chal bw P init).1)
                            (M.ext.toModel (Exec.Stark.honestLookupU M sys commitIn chal bw P init).2.1)
                            (M.ext.toModel
                              (Stark.claimsAccumulator (Exec.Stark.honestLookupU M sys commitIn chal bw P init).1
                                  (Exec.Stark.honestLookupU M sys commitIn chal bw P init).2.1
                                  (bw.shardAt h).claims).2)) →
                        (∀ h < bw.shards.size,
                            Exec.Stark.ShardPointsGoodU M sys (bw.shardAt h)
                              (M.ext.toModel (Exec.Stark.honestZetaU M sys T commitIn chal prover.prove bw P init h))) →
                          M.ext.toModel
                                  (Stark.messagesAccumulator (Exec.Stark.honestLookupU M sys commitIn chal bw P init).1
                                      (Exec.Stark.honestLookupU M sys commitIn chal bw P init).2.1
                                      (List.map (fun m => (m.args, m.multiplicity)) bw.messages.toList)).2 +
                                ∑ h ∈ Finset.range bw.shards.size,
                                  (P h).accOut
                                    (M.ext.toModel (Exec.Stark.honestLookupU M sys commitIn chal bw P init).1)
                                    (M.ext.toModel (Exec.Stark.honestLookupU M sys commitIn chal bw P init).2.1)
                                    (M.ext.toModel
                                      (Stark.claimsAccumulator
                                          (Exec.Stark.honestLookupU M sys commitIn chal bw P init).1
                                          (Exec.Stark.honestLookupU M sys commitIn chal bw P init).2.1
                                          (bw.shardAt h).claims).2)
                                    ((Stark.activeIndices (bw.shardAt h).active).length - 1) =
                              0 →
                            autoParam
                                (∀ h < bw.shards.size,
                                  Exec.Stark.ShardPreU M sys T commitIn chal prover (bw.shardAt h) (P h)
                                    (Exec.Stark.honestLookupU M sys commitIn chal bw P init).2.2
                                    (Exec.Stark.honestLookupU M sys commitIn chal bw P init).1
                                    (Exec.Stark.honestLookupU M sys commitIn chal bw P init).2.1 h)
                                Exec.Stark.verifyBatchTensorOf_honest._auto_1 →
                              Exec.Stark.verifyBatchTensorOf multiArity inputMmcs friMmcs chal init sys
                                  (Exec.Stark.honestBatch M sys T commitIn chal prover.prove bw P init) =
                                true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.verifyBatchTensorOf_honest

/--
info: @Exec.Stark.shardOkTensorOf_honest : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) [inst_6 : BEq D]
  [LawfulBEq D] [inst_8 : Inhabited D] (multiArity : Bool) (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
  (chal : Challenger σ F EF D) (commitIn : List (Merkle.Matrix F) → D)
  (prover : Exec.Stark.PcsProver M commitIn (Exec.Stark.pinnedPcsCheck multiArity inputMmcs friMmcs chal)),
  sys.FixedOk →
    Exec.Stark.rankOk sys = true →
      Exec.Stark.fixedTraceOk sys T = true →
        (sys.preprocessedCommit =
            if Exec.Stark.fixedCircuits sys = [] then none else some (commitIn (Exec.Stark.fixedMatsF M sys T))) →
          ∀ (w : Exec.Stark.ShardWitness F) (P : Exec.Stark.ShardPolys K),
            Exec.Stark.shardWitnessOk sys w = true →
              Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree F EF) w = true →
                ∀ (s : σ) (β γ : EF) (h : ℕ),
                  (Stark.claimsAccumulator β γ w.claims).1 = true →
                    Exec.Stark.ShardPolys.Honest M sys T w P (M.ext.toModel β) (M.ext.toModel γ)
                        (M.ext.toModel (Stark.claimsAccumulator β γ w.claims).2) →
                      Exec.Stark.ShardPointsGoodU M sys w
                          (M.ext.toModel
                            (Stark.mainChallenges chal (chal.observe s (Stark.observeNat h))
                                (Exec.Stark.honestShardProofUnpinned M sys T commitIn chal prover.prove w P
                                  (chal.observe s (Stark.observeNat h)) β γ)).zeta) →
                        autoParam (Exec.Stark.ShardPreU M sys T commitIn chal prover w P s β γ h)
                            Exec.Stark.shardOkTensorOf_honest._auto_1 →
                          Exec.Stark.shardOkTensorOf multiArity inputMmcs friMmcs chal sys s β γ h
                              (Exec.Stark.honestHeader M sys commitIn w P)
                              (Exec.Stark.honestShardProofUnpinned M sys T commitIn chal prover.prove w P
                                (chal.observe s (Stark.observeNat h)) β γ) =
                            true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.shardOkTensorOf_honest

/--
info: @Exec.Stark.pcsCheck_honestU : ∀ {σ F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF] [inst_2 : TwoAdicOps F]
  [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K] (M : Exec.Stark.StarkModel F EF K)
  (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) (commitIn : List (Merkle.Matrix F) → D) [Inhabited D]
  {IP CP : Type} (check : σ → FriParams → Array (CommitmentOpening EF D) → FriProof F EF D IP CP → Bool)
  (prover : Exec.Stark.PcsProver M commitIn check),
  Exec.Stark.rankOk sys = true →
    Exec.Stark.fixedTraceOk sys T = true →
      (sys.preprocessedCommit =
          if Exec.Stark.fixedCircuits sys = [] then none else some (commitIn (Exec.Stark.fixedMatsF M sys T))) →
        ∀ (w : Exec.Stark.ShardWitness F) (P : Exec.Stark.ShardPolys K),
          Exec.Stark.shardWitnessOk sys w = true →
            Exec.Stark.pcsShapeOkU sys (ExtensionOps.degree F EF) w = true →
              ∀ (βK γK acc αK : K) (ζ : EF) (st : σ),
                Exec.Stark.ShardPolys.Honest M sys T w P βK γK acc →
                  Exec.Stark.ShardPointsGoodU M sys w (M.ext.toModel ζ) →
                    prover.pre st sys.fri (Exec.Stark.shardCommitted M sys T w P βK γK acc αK)
                        (Stark.openingClaims sys
                          (Exec.Stark.shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ)
                            (commitIn (Exec.Stark.stage2Mats M sys w P βK γK acc))
                            (commitIn (Exec.Stark.quotientMats M sys w P βK γK acc αK)) Exec.Stark.emptyFriProof)
                          ζ) →
                      check st sys.fri
                          (Stark.openingClaims sys
                            (Exec.Stark.shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ)
                              (commitIn (Exec.Stark.stage2Mats M sys w P βK γK acc))
                              (commitIn (Exec.Stark.quotientMats M sys w P βK γK acc αK)) Exec.Stark.emptyFriProof)
                            ζ)
                          (prover.prove st sys.fri (Exec.Stark.shardCommitted M sys T w P βK γK acc αK)
                            (Stark.openingClaims sys
                              (Exec.Stark.shardSkeleton M sys T commitIn w P βK γK acc αK (M.ext.toModel ζ)
                                (commitIn (Exec.Stark.stage2Mats M sys w P βK γK acc))
                                (commitIn (Exec.Stark.quotientMats M sys w P βK γK acc αK)) Exec.Stark.emptyFriProof)
                              ζ)) =
                        true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.pcsCheck_honestU

/--
info: @Exec.Stark.fractionLE_not_challengesGoodU : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (T : Exec.Stark.FixedTrace F) [inst_6 : Fintype K]
  (bw : Exec.Stark.BatchWitness F),
  (∀ h < bw.shards.size,
      Fri.logMaxHeight sys.fri.logBlowup
          (Exec.Stark.starkShape sys M.extData.d (bw.shardAt h).active (bw.shardAt h).logDegrees) ≤
        TwoAdicOps.twoAdicity F) →
    Oracle.FractionLE (fun c => ¬Exec.Stark.ChallengesGoodU M sys T bw c)
      (↑((List.map Prod.snd (Exec.Stark.honestBatchItems M sys T bw)).length +
            ∑ h, Stark.Model.pointBadCount sys.fri.logBlowup (Exec.Stark.shardKsU sys (bw.shardAt ↑h) M.extData.d)) /
        ↑(Fintype.card K))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.fractionLE_not_challengesGoodU

end Cryptix.CertiFRI.Audit128
