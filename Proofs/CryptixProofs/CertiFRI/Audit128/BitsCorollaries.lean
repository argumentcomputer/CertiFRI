import CryptixProofs.CertiFRI.P3.BitsDischarge
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBits
import CryptixProofs.CertiFRI.P3.VerifyBytesOneShardCompactBits

/-!
# Axiom pins and signature locks: concrete security-level corollaries

* `P3/BitsDischarge.lean`: concrete query-count and `SQ`-ratio discharges for wire-valid keys
  and `fixedTraceOk`, plus the simultaneous tight bound `simBound` and its `124`-bit, `123.4`-bit,
  and `122.5`-bit security levels.
* `P3/VerifyBytesPinnedBits.lean`: concrete `124`-bit, `123.4`-bit, `122.5`-bit, `117.4`-bit,
  and `111.4`-bit soundness, knowledge soundness, and simultaneous extraction theorems for
  `Profile.verifyBytesPinned` and `Profile.verifyBytesPinnedWeak`.
* `P3/VerifyBytesOneShardCompactBits.lean`: concrete `124`-bit, `124.1`-bit, and `123.7`-bit
  soundness and knowledge soundness theorems for `Profile.verifyBytes` (one-shard),
  `Profile.verifyBytesWeak`, `Profile.verifyCompactBytes`, `Profile.verifyCompactSingleBytes`,
  and `Profile.verifyCompactSingleBytesWeak`.

Each lock is followed by a pin of the constant's axioms.
-/
namespace Cryptix.CertiFRI.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000




/--
info: @P3.TightBound.fixedRootQueries_le_of_fixedTraceOk : ∀ {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  Exec.Stark.fixedTraceOk sys T = true → Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T ≤ 2 ^ 34
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.fixedRootQueries_le_of_fixedTraceOk

/--
info: 'Cryptix.CertiFRI.P3.TightBound.fixedRootQueries_le_of_fixedTraceOk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.fixedRootQueries_le_of_fixedTraceOk

/--
info: @P3.TightBound.two_nt_add_pinnedBatchQueries_le_pow48 : ∀ {NT q S : ℕ},
  NT ≤ 2 ^ 34 → S ≤ 2 ^ 16 → q < 2 ^ 16 → NT + (NT + P3.ByteQueries.pinnedBatchQueries q S) ≤ 2 ^ 48
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.two_nt_add_pinnedBatchQueries_le_pow48

/--
info: 'Cryptix.CertiFRI.P3.TightBound.two_nt_add_pinnedBatchQueries_le_pow48' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.two_nt_add_pinnedBatchQueries_le_pow48

/--
info: @P3.TightBound.two_nt_add_byteBatchQueries_le_pow48 : ∀ {NT q S : ℕ},
  NT ≤ 2 ^ 34 → S ≤ 2 ^ 16 → q < 2 ^ 16 → NT + (NT + P3.ByteQueries.byteBatchQueries q S) ≤ 2 ^ 48
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.two_nt_add_byteBatchQueries_le_pow48

/--
info: 'Cryptix.CertiFRI.P3.TightBound.two_nt_add_byteBatchQueries_le_pow48' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.two_nt_add_byteBatchQueries_le_pow48

/--
info: P3.TightBound.pinnedSQ_le_two_mul_16 : ∀ (sys : Stark.System P3.Goldilocks P3.Digest) (B : Stark.BatchBounds) (NT : ℕ),
  B.shards ≤ 2 ^ 16 →
    B.shards * Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤
      2 * (NT + (NT + P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries B.shards))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.pinnedSQ_le_two_mul_16

/--
info: 'Cryptix.CertiFRI.P3.TightBound.pinnedSQ_le_two_mul_16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.pinnedSQ_le_two_mul_16

/--
info: P3.TightBound.pinnedSQ_le_binary_24 : ∀ (sys : Stark.System P3.Goldilocks P3.Digest) (B : Stark.BatchBounds) (NT : ℕ),
  B.shards ≤ 2 ^ 24 →
    128 ≤ sys.fri.numQueries →
      4 * (B.shards * Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32) ≤
        75 * (NT + (NT + P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries B.shards))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.pinnedSQ_le_binary_24

/--
info: 'Cryptix.CertiFRI.P3.TightBound.pinnedSQ_le_binary_24' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.pinnedSQ_le_binary_24

/--
info: P3.TightBound.pinnedSQ_le_ep1_24 : ∀ (sys : Stark.System P3.Goldilocks P3.Digest) (B : Stark.BatchBounds) (NT : ℕ),
  B.shards ≤ 2 ^ 24 →
    55 ≤ sys.fri.numQueries →
      B.shards * Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 ≤
        40 * (NT + (NT + P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries B.shards))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.pinnedSQ_le_ep1_24

/--
info: 'Cryptix.CertiFRI.P3.TightBound.pinnedSQ_le_ep1_24' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.pinnedSQ_le_ep1_24

/--
info: P3.TightBound.unpinnedSQ_le_two_mul : ∀ (sys : Stark.System P3.Goldilocks P3.Digest) (B : Stark.BatchBounds) (NT : ℕ),
  B.shards ≤ 2 ^ 16 →
    B.shards * Exec.Stark.shardQueriesPrunedSponge sys B.toBounds 32 ≤
      2 * (NT + (NT + P3.ByteQueries.byteBatchQueries sys.fri.numQueries B.shards))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.unpinnedSQ_le_two_mul

/--
info: 'Cryptix.CertiFRI.P3.TightBound.unpinnedSQ_le_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.unpinnedSQ_le_two_mul

/--
info: P3.TightBound.simBound_setup_bits_124 : ∀ (S NT SQ NS ND Q W : ℕ),
  S ≤ 2 ^ 16 →
    NS + ND ≤ 2 ^ 48 →
      NT ≤ NS + ND →
        SQ ≤ 2 * (NS + ND) →
          min 1 (P3.TightBound.simBound NT SQ (NS + Q + ND) (NS * (S + 1) + W + ND * (S + 1))) ≤
            ↑(NS + Q + ND + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.simBound_setup_bits_124

/--
info: 'Cryptix.CertiFRI.P3.TightBound.simBound_setup_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.simBound_setup_bits_124

/--
info: P3.TightBound.simBound_setup_bits_123_4 : ∀ (S NT SQ NS ND Q W : ℕ),
  S ≤ 2 ^ 24 →
    NS + ND ≤ 2 ^ 48 →
      NT ≤ NS + ND →
        4 * SQ ≤ 75 * (NS + ND) →
          min 1 (P3.TightBound.simBound NT SQ (NS + Q + ND) (NS * (S + 1) + W + ND * (S + 1))) ≤
            ↑(NS + Q + ND + W) / 2 ^ 123.4
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.simBound_setup_bits_123_4

/--
info: 'Cryptix.CertiFRI.P3.TightBound.simBound_setup_bits_123_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.simBound_setup_bits_123_4

/--
info: P3.TightBound.simBound_setup_bits_122_5 : ∀ (S NT SQ NS ND Q W : ℕ),
  S ≤ 2 ^ 24 →
    NS + ND ≤ 2 ^ 48 →
      NT ≤ NS + ND →
        SQ ≤ 40 * (NS + ND) →
          min 1 (P3.TightBound.simBound NT SQ (NS + Q + ND) (NS * (S + 1) + W + ND * (S + 1))) ≤
            ↑(NS + Q + ND + W) / 2 ^ 122.5
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.simBound_setup_bits_122_5

/--
info: 'Cryptix.CertiFRI.P3.TightBound.simBound_setup_bits_122_5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.simBound_setup_bits_122_5

/--
info: P3.TightBound.simBound_bits_124_of_tight : ∀ (S NT N SQ Qc Wc : ℕ),
  S ≤ 2 ^ 16 →
    NT + (NT + N) ≤ 2 ^ 48 →
      SQ ≤ 2 * (NT + (NT + N)) → min 1 (P3.TightBound.simBound NT SQ Qc Wc) ≤ ↑(NT + Qc + (NT + N) + Wc) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.TightBound.simBound_bits_124_of_tight

/--
info: 'Cryptix.CertiFRI.P3.TightBound.simBound_bits_124_of_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.TightBound.simBound_bits_124_of_tight

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.mainWidthOk sys = true →
                            Stark.Admissible.constraintsPlainOk sys = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                      (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Oracle.OracleComp.QueryCost
                                              (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G
                                                            (P3.Wire.encodeKey
                                                              (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                        P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1.2).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_v6_569_keyed_plain_base_bits_124 : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.mainWidthOk sys = true →
                            Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                              P.statementChecks = true →
                                Stark.Admissible.constraintsPlainOk sys = true →
                                  ∀ (s₀ : P3.Digest),
                                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                    ∃ verifyM,
                                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                          (NT + N) verifyM ∧
                                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                          (Q W : ℕ),
                                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                            (∀ (vk : ByteArray),
                                                Oracle.OracleComp.QueryCost
                                                  (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                    (P.bounds.shards + 1))
                                                  (adv vk) W) →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesPinnedOf G
                                                                (P3.Wire.encodeKey
                                                                  (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                                (output out.1.2).1 (output out.1.2).2.1
                                                                (output out.1.2).2.2 =
                                                              true) ∧
                                                        ¬Exec.Stark.BatchStatementHoldsPlainBase
                                                            P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                            P.bounds
                                                            (P3.ByteLinkPinned.pinnedBatchOf
                                                                  (output out.1.2).2.2).batch.preamble)
                                                    (P3.ByteLink.byteExperiment verifyM
                                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                      (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                    [] ≤
                                                  ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_keyed_plain_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_keyed_plain_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_keyed_plain_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_checked_bits_124 : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinnedImported Stark.Preset.binary vkBytes T false true = true →
    P.bounds.shards ≤ 2 ^ 16 →
      ∃ k sys,
        P3.Wire.decodeKey vkBytes = some k ∧
          k.toPinnedSystem = some sys ∧
            P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
              Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                  P3.Wire.encodeKey k ∧
                (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                    (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                    (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                    (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                            attempt).Outcome
                        [] out l →
                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                          List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                        P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                  (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
                      P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
                        P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes) ∧
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Oracle.OracleComp.QueryCost
                                  (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T
                                            P3.Goldilocks.toZMod P.bounds
                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                      (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_checked_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_checked_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_checked_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_checked_bits_123_4 : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinnedImported Stark.Preset.binary vkBytes T false true = true →
    P.bounds.shards ≤ 2 ^ 24 →
      P.fri.numQueries ≤ 2048 →
        ∃ k sys,
          P3.Wire.decodeKey vkBytes = some k ∧
            k.toPinnedSystem = some sys ∧
              P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                    P3.Wire.encodeKey k ∧
                  (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                      (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                      (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                              attempt).Outcome
                          [] out l →
                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                            List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                          P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
                        P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
                          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes) ∧
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T) (NT + N)
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost
                                    (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                                              T P3.Goldilocks.toZMod P.bounds
                                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(NT + Q + (NT + N) + W) / 2 ^ 123.4
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_checked_bits_123_4

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_checked_bits_123_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_checked_bits_123_4




/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_v6_569_imported_plain_base_bits_124 : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toPinnedSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards ≤ 2 ^ 16 →
                P.multiArity = false →
                  P.fri.logBlowup = 2 →
                    128 ≤ P.fri.numQueries →
                      P.fri.queryPowBits = 20 →
                        P.fri.commitPowBits ≤ 64 →
                          sys.admissible = true →
                            Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                              Stark.Admissible.mainWidthOk sys = true →
                                Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                                  P.statementChecks = true →
                                    Stark.Admissible.constraintsPlainOk sys = true →
                                      ∀ (s₀ : P3.Digest),
                                        P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                          Oracle.OracleComp.run P3.Encoding.keyedDigest
                                                (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                              P3.Wire.encodeKey k ∧
                                            (∀ {A Att : Type}
                                                (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                                (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                                (l : Oracle.Log P3.ByteOracle.ByteAns),
                                                (P3.ByteLink.byteExperiment verifyM
                                                        (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                                                        attempt).Outcome
                                                    [] out l →
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                                      List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                                    P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                              (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                  (claimsBytes messagesBytes proofBytes : ByteArray),
                                                  P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
                                                    P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) claimsBytes
                                                      messagesBytes proofBytes) ∧
                                                have N :=
                                                  P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                                have NT :=
                                                  Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                                ∃ verifyM,
                                                  P3.ByteLink.ComputesByteVerifier
                                                      (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T) (NT + N) verifyM ∧
                                                    ∀ (A : Type)
                                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                      (Q W : ℕ),
                                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                        (∀ (vk : ByteArray),
                                                            Oracle.OracleComp.QueryCost
                                                              (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                                (P.bounds.shards + 1))
                                                              (adv vk) W) →
                                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                            Oracle.OracleComp.prob
                                                                (fun out l =>
                                                                  (∃ G,
                                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                          List.dlookup x l = some y → G x = y) ∧
                                                                        P.verifyBytesPinnedOf G
                                                                            (P3.Wire.encodeKey
                                                                              (P3.ByteLinkPinnedFixed.keyWith k
                                                                                out.1.1))
                                                                            (output out.1.2).1 (output out.1.2).2.1
                                                                            (output out.1.2).2.2 =
                                                                          true) ∧
                                                                    ¬Exec.Stark.BatchStatementHoldsPlainBase
                                                                        P3.GoldilocksExt3.starkModel sys T
                                                                        P3.Goldilocks.toZMod P.bounds
                                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                                              (output out.1.2).2.2).batch.preamble)
                                                                (P3.ByteLink.byteExperiment verifyM
                                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                                                                  fun p =>
                                                                  (p.1,
                                                                    P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                                [] ≤
                                                              ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_imported_plain_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_imported_plain_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_imported_plain_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.mainWidthOk sys = true →
                            Stark.Admissible.constraintsPlainOk sys = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                      verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Oracle.OracleComp.QueryCost
                                              (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                            (output out.1).2.1 (output out.1).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                        P3.GoldilocksExt3.starkModel sys
                                                        (P3.VerifyBytesPinnedNoFixed.emptyTrace sys)
                                                        P3.Goldilocks.toZMod P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                  P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(Q + N + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_bits_124 : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.mainWidthOk sys = true →
                            Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                              P.statementChecks = true →
                                Stark.Admissible.constraintsPlainOk sys = true →
                                  ∀ (s₀ : P3.Digest),
                                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                    ∃ verifyM,
                                      P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                          verifyM ∧
                                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                          (Q W : ℕ),
                                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                            (∀ (vk : ByteArray),
                                                Oracle.OracleComp.QueryCost
                                                  (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                    (P.bounds.shards + 1))
                                                  (adv vk) W) →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesPinnedOf G (P3.Wire.encodeKey k)
                                                                (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                                              true) ∧
                                                        ¬Exec.Stark.BatchStatementHoldsPlainBase
                                                            P3.GoldilocksExt3.starkModel sys
                                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys)
                                                            P3.Goldilocks.toZMod P.bounds
                                                            (P3.ByteLinkPinned.pinnedBatchOf
                                                                  (output out.1).2.2).batch.preamble)
                                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k))
                                                      fun a => P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                                    [] ≤
                                                  ↑(Q + N + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.mainWidthOk sys = true →
                            Stark.Admissible.constraintsPlainOk sys = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier
                                      (P3.VerifyBytesPinnedWeak.fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Oracle.OracleComp.QueryCost
                                              (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedWeakOf G
                                                            (P3.Wire.encodeKey
                                                              (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                        P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1.2).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_soundness_v6_569_keyed_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.mainWidthOk sys = true →
                            Stark.Admissible.constraintsPlainOk sys = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckWeakOf k sys G pb) N
                                      verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Oracle.OracleComp.QueryCost
                                              (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedWeakOf G (P3.Wire.encodeKey k)
                                                            (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                        P3.GoldilocksExt3.starkModel sys
                                                        (P3.VerifyBytesPinnedNoFixed.emptyTrace sys)
                                                        P3.Goldilocks.toZMod P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                  P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(Q + N + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_soundness_v6_569_noFixed_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinnedWeak_soundness_v6_569_imported_plain_field_base_checked_bits_124 : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinnedImported Stark.Preset.binary vkBytes T false true = true →
    P.bounds.shards ≤ 2 ^ 16 →
      ∃ k sys,
        P3.Wire.decodeKey vkBytes = some k ∧
          k.toPinnedSystem = some sys ∧
            P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
              Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                  P3.Wire.encodeKey k ∧
                (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                    (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                    (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                    (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                            attempt).Outcome
                        [] out l →
                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                          List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                        P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                  (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
                      P.verifyBytesPinnedWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
                        P.verifyBytesPinnedWeakOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes) ∧
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesPinnedWeak.fixedCheckWeakOf P k sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            (∀ (vk : ByteArray),
                                Oracle.OracleComp.QueryCost
                                  (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1)) (adv vk)
                                  W) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedWeakOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T
                                            P3.Goldilocks.toZMod P.bounds
                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                      (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_soundness_v6_569_imported_plain_field_base_checked_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_soundness_v6_569_imported_plain_field_base_checked_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_soundness_v6_569_imported_plain_field_base_checked_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.mainWidthOk sys = true →
                    Stark.Admissible.constraintsPlainOk sys = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Oracle.OracleComp.QueryCost
                                      (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                                sys T P3.Goldilocks.toZMod P.bounds
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toPinnedSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards ≤ 2 ^ 16 →
                P.fri = FriParams.compact400KBBalanced →
                  sys.admissible = true →
                    Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                      Stark.Admissible.mainWidthOk sys = true →
                        Stark.Admissible.constraintsPlainOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                              Oracle.OracleComp.run P3.Encoding.keyedDigest
                                    (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                  P3.Wire.encodeKey k ∧
                                (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                    (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                    (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                    (l : Oracle.Log P3.ByteOracle.ByteAns),
                                    (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                        [] out l →
                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                          List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                        P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                  (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                      (claimsBytes messagesBytes proofBytes : ByteArray),
                                      P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
                                        P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                          proofBytes) ∧
                                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                    ∃ verifyM,
                                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T)
                                          (NT + N) verifyM ∧
                                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                          (Q W : ℕ),
                                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                            (∀ (vk : ByteArray),
                                                Oracle.OracleComp.QueryCost
                                                  (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                    (P.bounds.shards + 1))
                                                  (adv vk) W) →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesPinnedOf G
                                                                (P3.Wire.encodeKey
                                                                  (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                (output out.1.2).1 (output out.1.2).2.1
                                                                (output out.1.2).2.2 =
                                                              true) ∧
                                                        ¬Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                            P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                            P.bounds
                                                            (P3.ByteLinkPinned.pinnedBatchOf
                                                                  (output out.1.2).2.2).batch.preamble)
                                                    (P3.ByteLink.byteExperiment verifyM
                                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                      (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                    [] ≤
                                                  ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base_bits_122_5 : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toPinnedSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards ≤ 2 ^ 24 →
                P.fri = FriParams.compact400KBBalanced →
                  sys.fri = P.fri →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                Oracle.OracleComp.run P3.Encoding.keyedDigest
                                      (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                    P3.Wire.encodeKey k ∧
                                  (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                      (l : Oracle.Log P3.ByteOracle.ByteAns),
                                      (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                          [] out l →
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                          P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                        (claimsBytes messagesBytes proofBytes : ByteArray),
                                        P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
                                          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                            proofBytes) ∧
                                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                      ∃ verifyM,
                                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T)
                                            (NT + N) verifyM ∧
                                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                            (Q W : ℕ),
                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                              (∀ (vk : ByteArray),
                                                  Oracle.OracleComp.QueryCost
                                                    (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                      (P.bounds.shards + 1))
                                                    (adv vk) W) →
                                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                  Oracle.OracleComp.prob
                                                      (fun out l =>
                                                        (∃ G,
                                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                List.dlookup x l = some y → G x = y) ∧
                                                              P.verifyBytesPinnedOf G
                                                                  (P3.Wire.encodeKey
                                                                    (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                  (output out.1.2).1 (output out.1.2).2.1
                                                                  (output out.1.2).2.2 =
                                                                true) ∧
                                                          ¬Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                              P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                              P.bounds
                                                              (P3.ByteLinkPinned.pinnedBatchOf
                                                                    (output out.1.2).2.2).batch.preamble)
                                                      (P3.ByteLink.byteExperiment verifyM
                                                        (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                      [] ≤
                                                    ↑(NT + Q + (NT + N) + W) / 2 ^ 122.5
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base_bits_122_5

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base_bits_122_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base_bits_122_5

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.mainWidthOk sys = true →
                    Stark.Admissible.constraintsPlainOk sys = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Oracle.OracleComp.QueryCost
                                      (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2.1 (output out.1).2.2 =
                                                  true) ∧
                                            ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                                sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                        [] ≤
                                      ↑(Q + N + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.mainWidthOk sys = true →
                    Stark.Admissible.constraintsPlainOk sys = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Oracle.OracleComp.QueryCost
                                      (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                                sys T P3.Goldilocks.toZMod P.bounds
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toPinnedSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards ≤ 2 ^ 16 →
                P.fri = FriParams.ultraCompact400KBZk →
                  sys.admissible = true →
                    Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                      Stark.Admissible.mainWidthOk sys = true →
                        Stark.Admissible.constraintsPlainOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                              Oracle.OracleComp.run P3.Encoding.keyedDigest
                                    (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                  P3.Wire.encodeKey k ∧
                                (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                    (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                    (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                    (l : Oracle.Log P3.ByteOracle.ByteAns),
                                    (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                        [] out l →
                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                          List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                        P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                  (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                      (claimsBytes messagesBytes proofBytes : ByteArray),
                                      P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
                                        P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                          proofBytes) ∧
                                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                    ∃ verifyM,
                                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T)
                                          (NT + N) verifyM ∧
                                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                          (Q W : ℕ),
                                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                            (∀ (vk : ByteArray),
                                                Oracle.OracleComp.QueryCost
                                                  (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                    (P.bounds.shards + 1))
                                                  (adv vk) W) →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesPinnedOf G
                                                                (P3.Wire.encodeKey
                                                                  (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                (output out.1.2).1 (output out.1.2).2.1
                                                                (output out.1.2).2.2 =
                                                              true) ∧
                                                        ¬Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                            P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                            P.bounds
                                                            (P3.ByteLinkPinned.pinnedBatchOf
                                                                  (output out.1.2).2.2).batch.preamble)
                                                    (P3.ByteLink.byteExperiment verifyM
                                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                      (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                    [] ≤
                                                  ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base_bits_122_5 : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toPinnedSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards ≤ 2 ^ 24 →
                P.fri = FriParams.ultraCompact400KBZk →
                  sys.fri = P.fri →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                Oracle.OracleComp.run P3.Encoding.keyedDigest
                                      (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                    P3.Wire.encodeKey k ∧
                                  (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                      (l : Oracle.Log P3.ByteOracle.ByteAns),
                                      (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                          [] out l →
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                          P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                        (claimsBytes messagesBytes proofBytes : ByteArray),
                                        P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
                                          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                            proofBytes) ∧
                                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                      ∃ verifyM,
                                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T)
                                            (NT + N) verifyM ∧
                                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                            (Q W : ℕ),
                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                              (∀ (vk : ByteArray),
                                                  Oracle.OracleComp.QueryCost
                                                    (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                      (P.bounds.shards + 1))
                                                    (adv vk) W) →
                                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                  Oracle.OracleComp.prob
                                                      (fun out l =>
                                                        (∃ G,
                                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                List.dlookup x l = some y → G x = y) ∧
                                                              P.verifyBytesPinnedOf G
                                                                  (P3.Wire.encodeKey
                                                                    (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                  (output out.1.2).1 (output out.1.2).2.1
                                                                  (output out.1.2).2.2 =
                                                                true) ∧
                                                          ¬Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                              P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                              P.bounds
                                                              (P3.ByteLinkPinned.pinnedBatchOf
                                                                    (output out.1.2).2.2).batch.preamble)
                                                      (P3.ByteLink.byteExperiment verifyM
                                                        (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                      [] ≤
                                                    ↑(NT + Q + (NT + N) + W) / 2 ^ 122.5
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base_bits_122_5

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base_bits_122_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base_bits_122_5

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.mainWidthOk sys = true →
                    Stark.Admissible.constraintsPlainOk sys = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Oracle.OracleComp.QueryCost
                                      (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2.1 (output out.1).2.2 =
                                                  true) ∧
                                            ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                                sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                        [] ≤
                                      ↑(Q + N + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.mainWidthOk sys = true →
                            Stark.Admissible.constraintsPlainOk sys = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                      (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Oracle.OracleComp.QueryCost
                                              (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G
                                                            (P3.Wire.encodeKey
                                                              (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes
                                                        k₀ sys T P.bounds (569 / 1024) l out.1.1
                                                        (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base_bits_124




/--
info: @P3.PinnedBits.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base_bits_124 : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.mainWidthOk sys = true →
                            Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                              P.statementChecks = true →
                                Stark.Admissible.constraintsPlainOk sys = true →
                                  ∀ (s₀ : P3.Digest),
                                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                    ∃ verifyM,
                                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                          (NT + N) verifyM ∧
                                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                          (Q W : ℕ),
                                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                            (∀ (vk : ByteArray),
                                                Oracle.OracleComp.QueryCost
                                                  (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                    (P.bounds.shards + 1))
                                                  (adv vk) W) →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesPinnedOf G
                                                                (P3.Wire.encodeKey
                                                                  (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                                (output out.1.2).1 (output out.1.2).2.1
                                                                (output out.1.2).2.2 =
                                                              true) ∧
                                                        ¬P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseValidBytes k₀
                                                            sys T P.bounds (569 / 1024) l out.1.1
                                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                                    (P3.ByteLink.byteExperiment verifyM
                                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                      (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                    [] ≤
                                                  ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.mainWidthOk sys = true →
                    Stark.Admissible.constraintsPlainOk sys = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Oracle.OracleComp.QueryCost
                                      (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀ sys T
                                                P.bounds (77 / 256) l out.1.1
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.mainWidthOk sys = true →
                    Stark.Admissible.constraintsPlainOk sys = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                (∀ (vk : ByteArray),
                                    Oracle.OracleComp.QueryCost
                                      (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                      (adv vk) W) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀ sys T
                                                P.bounds (37 / 128) l out.1.1
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.mainWidthOk sys = true →
                            Stark.Admissible.constraintsPlainOk sys = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                      verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Oracle.OracleComp.QueryCost
                                              (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                            (output out.1).2.1 (output out.1).2.2 =
                                                          true) ∧
                                                    ¬P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseValidBytesKey
                                                        k sys P.bounds (569 / 1024) l
                                                        (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                                (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                  P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(Q + N + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.mainWidthOk sys = true →
                            Stark.Admissible.constraintsPlainOk sys = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                      (NT + N) verifyM ∧
                                    ∀ (A : Type) (E : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                                      E.QueryBound Q →
                                        Oracle.OracleComp.QueryCost
                                            (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                            E W →
                                          Oracle.OracleComp.prob
                                              (fun x l =>
                                                P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM
                                                  (fun l d pb =>
                                                    P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀
                                                      sys T P.bounds (569 / 1024) l d pb)
                                                  l)
                                              E [] ≤
                                            ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.mainWidthOk sys = true →
                            Stark.Admissible.constraintsPlainOk sys = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier
                                      (P3.VerifyBytesPinnedWeak.fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type) (E : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                                      E.QueryBound Q →
                                        Oracle.OracleComp.QueryCost
                                            (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1))
                                            E W →
                                          Oracle.OracleComp.prob
                                              (fun x l =>
                                                P3.VerifyBytesPinnedExtractSim.LogInvalidAcceptedWith (fun x => 0) P k₀
                                                  verifyM
                                                  (fun l d pb =>
                                                    P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀
                                                      sys T P.bounds (569 / 1024) l d pb)
                                                  l)
                                              E [] ≤
                                            ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_sim_setup_checked_unique_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.mainWidthOk sys = true →
                            Stark.Admissible.constraintsPlainOk sys = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                      (NT + N) verifyM ∧
                                    ∀ (A : Type) (E : Oracle.OracleComp P3.ByteOracle.ByteAns A) (NS ND Q W : ℕ),
                                      NT + (NT + N) ≤ NS + ND →
                                        NS + ND ≤ 2 ^ 48 →
                                          E.QueryBound (NS + Q + ND) →
                                            Oracle.OracleComp.QueryCost
                                                (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                  (P.bounds.shards + 1))
                                                E (NS * (P.bounds.shards + 1) + W + ND * (P.bounds.shards + 1)) →
                                              Oracle.OracleComp.prob
                                                  (fun x l =>
                                                    P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted P k₀ verifyM
                                                      (fun l d pb =>
                                                        P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes
                                                          k₀ sys T P.bounds (569 / 1024) l d pb)
                                                      l)
                                                  E [] ≤
                                                ↑(NS + Q + ND + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_sim_setup_checked_unique_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_sim_setup_checked_unique_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_sim_setup_checked_unique_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinnedWeak_knowledgeField_v6_569_sim_setup_checked_unique_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards ≤ 2 ^ 16 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.mainWidthOk sys = true →
                            Stark.Admissible.constraintsPlainOk sys = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier
                                      (P3.VerifyBytesPinnedWeak.fixedCheckWeakOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type) (E : Oracle.OracleComp P3.ByteOracle.ByteAns A) (NS ND Q W : ℕ),
                                      NT + (NT + N) ≤ NS + ND →
                                        NS + ND ≤ 2 ^ 48 →
                                          E.QueryBound (NS + Q + ND) →
                                            Oracle.OracleComp.QueryCost
                                                (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch
                                                  (P.bounds.shards + 1))
                                                E (NS * (P.bounds.shards + 1) + W + ND * (P.bounds.shards + 1)) →
                                              Oracle.OracleComp.prob
                                                  (fun x l =>
                                                    P3.VerifyBytesPinnedExtractSim.LogInvalidAcceptedWith (fun x => 0) P
                                                      k₀ verifyM
                                                      (fun l d pb =>
                                                        P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes
                                                          k₀ sys T P.bounds (569 / 1024) l d pb)
                                                      l)
                                                  E [] ≤
                                                ↑(NS + Q + ND + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_knowledgeField_v6_569_sim_setup_checked_unique_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_knowledgeField_v6_569_sim_setup_checked_unique_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinnedWeak_knowledgeField_v6_569_sim_setup_checked_unique_plain_field_base_bits_124

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_imported_plain_field_base_checked_cBound_bits_111_4 : ∀ {P : Stark.Profile}
  {pre : Stark.Preset} {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinnedImported pre vkBytes T false true = true →
    P.bounds.shards ≤ 2 ^ 16 →
      ∃ k sys,
        P3.Wire.decodeKey vkBytes = some k ∧
          k.toPinnedSystem = some sys ∧
            P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
              Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                  P3.Wire.encodeKey k ∧
                (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                    (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                    (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                    (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                            attempt).Outcome
                        [] out l →
                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                          List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                        P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                  (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
                      P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
                        P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes) ∧
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T
                                          P3.Goldilocks.toZMod P.bounds
                                          (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(NT + Q + (NT + N)) / 2 ^ 111.4
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_imported_plain_field_base_checked_cBound_bits_111_4

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_imported_plain_field_base_checked_cBound_bits_111_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_imported_plain_field_base_checked_cBound_bits_111_4

/--
info: @P3.PinnedBits.verifyBytesPinned_soundness_imported_plain_field_base_checked_cBound_bits_117_4 : ∀ {P : Stark.Profile}
  {pre : Stark.Preset} {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinnedImported pre vkBytes T false true = true →
    P.bounds.shards ≤ 2 ^ 10 →
      ∃ k sys,
        P3.Wire.decodeKey vkBytes = some k ∧
          k.toPinnedSystem = some sys ∧
            P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
              Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                  P3.Wire.encodeKey k ∧
                (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                    (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                    (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                    (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                            attempt).Outcome
                        [] out l →
                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                          List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                        P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                  (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
                      P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
                        P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes) ∧
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T
                                          P3.Goldilocks.toZMod P.bounds
                                          (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(NT + Q + (NT + N)) / 2 ^ 117.4
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_imported_plain_field_base_checked_cBound_bits_117_4

/--
info: 'Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_imported_plain_field_base_checked_cBound_bits_117_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_soundness_imported_plain_field_base_checked_cBound_bits_117_4

/--
info: @P3.OneShardCompactBits.verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.multiArity = false →
                  P.fri.logBlowup = 2 →
                    128 ≤ P.fri.numQueries →
                      P.fri.queryPowBits = 20 →
                        P.fri.commitPowBits ≤ 64 →
                          sys.admissible = true →
                            Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                    Oracle.OracleComp.run P3.Encoding.keyedDigest
                                          (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                        P3.Wire.encodeKey k ∧
                                      (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                          (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                          (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                          (l : Oracle.Log P3.ByteOracle.ByteAns),
                                          (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                              [] out l →
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                                List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                              P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                        (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                            (claimsBytes messagesBytes proofBytes : ByteArray),
                                            P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes =
                                              P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                                proofBytes) ∧
                                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                          ∃ verifyM,
                                            P3.ByteLink.ComputesByteVerifier
                                                (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k sys T) (NT + N)
                                                verifyM ∧
                                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                (Q W : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  (∀ (vk : ByteArray),
                                                      Oracle.OracleComp.QueryCost
                                                        (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                                        (adv vk) W) →
                                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                      Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyBytesOf G
                                                                      (P3.Wire.encodeKey
                                                                        (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2.1
                                                                      (output out.1.2).2.2 =
                                                                    true) ∧
                                                              ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                                  P3.GoldilocksExt3.starkModel sys T
                                                                  P3.Goldilocks.toZMod P.bounds
                                                                  (P3.ByteLinkSoundness.batchOf
                                                                      (output out.1.2).2.2).preamble)
                                                          (P3.ByteLink.byteExperiment verifyM
                                                            (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                            (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                          [] ≤
                                                        ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.fri = FriParams.compact400KBBalanced →
                  sys.admissible = true →
                    Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                P3.Wire.encodeKey k ∧
                              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                  (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                  (l : Oracle.Log P3.ByteOracle.ByteAns),
                                  (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                      [] out l →
                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                    (claimsBytes messagesBytes proofBytes : ByteArray),
                                    P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes =
                                      P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes) ∧
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          (∀ (vk : ByteArray),
                                              Oracle.OracleComp.QueryCost
                                                (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2) (adv vk) W) →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesOf G
                                                              (P3.Wire.encodeKey
                                                                (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                              (output out.1.2).1 (output out.1.2).2.1
                                                              (output out.1.2).2.2 =
                                                            true) ∧
                                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                          P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                          P.bounds
                                                          (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                                  (P3.ByteLink.byteExperiment verifyM
                                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                  [] ≤
                                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.fri = FriParams.ultraCompact400KBZk →
                  sys.admissible = true →
                    Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                P3.Wire.encodeKey k ∧
                              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                  (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                  (l : Oracle.Log P3.ByteOracle.ByteAns),
                                  (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                      [] out l →
                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                    (claimsBytes messagesBytes proofBytes : ByteArray),
                                    P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes =
                                      P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes) ∧
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          (∀ (vk : ByteArray),
                                              Oracle.OracleComp.QueryCost
                                                (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2) (adv vk) W) →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesOf G
                                                              (P3.Wire.encodeKey
                                                                (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                              (output out.1.2).1 (output out.1.2).2.1
                                                              (output out.1.2).2.2 =
                                                            true) ∧
                                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                          P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                          P.bounds
                                                          (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                                  (P3.ByteLink.byteExperiment verifyM
                                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                  [] ≤
                                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyBytes_oneShard_soundness_ep1Fast_imported_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.fri = FriParams.compact400KBFast →
                  sys.admissible = true →
                    Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                P3.Wire.encodeKey k ∧
                              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                  (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                  (l : Oracle.Log P3.ByteOracle.ByteAns),
                                  (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                      [] out l →
                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                    (claimsBytes messagesBytes proofBytes : ByteArray),
                                    P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes =
                                      P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes) ∧
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          (∀ (vk : ByteArray),
                                              Oracle.OracleComp.QueryCost
                                                (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2) (adv vk) W) →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesOf G
                                                              (P3.Wire.encodeKey
                                                                (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                              (output out.1.2).1 (output out.1.2).2.1
                                                              (output out.1.2).2.2 =
                                                            true) ∧
                                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                          P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                          P.bounds
                                                          (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                                  (P3.ByteLink.byteExperiment verifyM
                                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                  [] ≤
                                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_ep1Fast_imported_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_ep1Fast_imported_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_ep1Fast_imported_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_v6_569_imported_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.multiArity = false →
                  P.fri.logBlowup = 2 →
                    128 ≤ P.fri.numQueries →
                      P.fri.queryPowBits = 20 →
                        P.fri.commitPowBits ≤ 64 →
                          sys.admissible = true →
                            Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                    Oracle.OracleComp.run P3.Encoding.keyedDigest
                                          (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                        P3.Wire.encodeKey k ∧
                                      (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                          (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                          (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                          (l : Oracle.Log P3.ByteOracle.ByteAns),
                                          (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                              [] out l →
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                                List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                              P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                        (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                            (claimsBytes messagesBytes proofBytes : ByteArray),
                                            P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
                                              P.verifyBytesWeakOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                                proofBytes) ∧
                                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                          ∃ verifyM,
                                            P3.ByteLink.ComputesByteVerifier
                                                (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOfWith P k sys T fun x => 0)
                                                (NT + N) verifyM ∧
                                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                (Q W : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  (∀ (vk : ByteArray),
                                                      Oracle.OracleComp.QueryCost
                                                        (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                                        (adv vk) W) →
                                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                      Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyBytesWeakOf G
                                                                      (P3.Wire.encodeKey
                                                                        (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2.1
                                                                      (output out.1.2).2.2 =
                                                                    true) ∧
                                                              ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                                  P3.GoldilocksExt3.starkModel sys T
                                                                  P3.Goldilocks.toZMod P.bounds
                                                                  (P3.ByteLinkSoundness.batchOf
                                                                      (output out.1.2).2.2).preamble)
                                                          (P3.ByteLink.byteExperiment verifyM
                                                            (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                            (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                          [] ≤
                                                        ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_v6_569_imported_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_v6_569_imported_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_v6_569_imported_plain_field_base_bits_124




/--
info: @P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_ep1Balanced_imported_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.fri = FriParams.compact400KBBalanced →
                  sys.admissible = true →
                    Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                P3.Wire.encodeKey k ∧
                              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                  (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                  (l : Oracle.Log P3.ByteOracle.ByteAns),
                                  (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                      [] out l →
                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                    (claimsBytes messagesBytes proofBytes : ByteArray),
                                    P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
                                      P.verifyBytesWeakOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                        proofBytes) ∧
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOfWith P k sys T fun x => 0) (NT + N)
                                        verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          (∀ (vk : ByteArray),
                                              Oracle.OracleComp.QueryCost
                                                (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2) (adv vk) W) →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesWeakOf G
                                                              (P3.Wire.encodeKey
                                                                (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                              (output out.1.2).1 (output out.1.2).2.1
                                                              (output out.1.2).2.2 =
                                                            true) ∧
                                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                          P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                          P.bounds
                                                          (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                                  (P3.ByteLink.byteExperiment verifyM
                                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                  [] ≤
                                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_ep1Balanced_imported_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_ep1Balanced_imported_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_ep1Balanced_imported_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_ep1UltraZk_imported_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.fri = FriParams.ultraCompact400KBZk →
                  sys.admissible = true →
                    Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                P3.Wire.encodeKey k ∧
                              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                  (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                  (l : Oracle.Log P3.ByteOracle.ByteAns),
                                  (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                      [] out l →
                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                    (claimsBytes messagesBytes proofBytes : ByteArray),
                                    P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
                                      P.verifyBytesWeakOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                        proofBytes) ∧
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOfWith P k sys T fun x => 0) (NT + N)
                                        verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          (∀ (vk : ByteArray),
                                              Oracle.OracleComp.QueryCost
                                                (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2) (adv vk) W) →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesWeakOf G
                                                              (P3.Wire.encodeKey
                                                                (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                              (output out.1.2).1 (output out.1.2).2.1
                                                              (output out.1.2).2.2 =
                                                            true) ∧
                                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                          P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                          P.bounds
                                                          (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                                  (P3.ByteLink.byteExperiment verifyM
                                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                  [] ≤
                                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_ep1UltraZk_imported_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_ep1UltraZk_imported_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_ep1UltraZk_imported_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_ep1Fast_imported_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.fri = FriParams.compact400KBFast →
                  sys.admissible = true →
                    Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                P3.Wire.encodeKey k ∧
                              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                  (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                  (l : Oracle.Log P3.ByteOracle.ByteAns),
                                  (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                      [] out l →
                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                    (claimsBytes messagesBytes proofBytes : ByteArray),
                                    P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
                                      P.verifyBytesWeakOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                        proofBytes) ∧
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOfWith P k sys T fun x => 0) (NT + N)
                                        verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          (∀ (vk : ByteArray),
                                              Oracle.OracleComp.QueryCost
                                                (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2) (adv vk) W) →
                                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                              Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyBytesWeakOf G
                                                              (P3.Wire.encodeKey
                                                                (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                              (output out.1.2).1 (output out.1.2).2.1
                                                              (output out.1.2).2.2 =
                                                            true) ∧
                                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                          P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                          P.bounds
                                                          (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                                  (P3.ByteLink.byteExperiment verifyM
                                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                  [] ≤
                                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_ep1Fast_imported_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_ep1Fast_imported_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_ep1Fast_imported_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_base_bits_124_1 : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      (∀ (vk : ByteArray),
                                          Oracle.OracleComp.QueryCost
                                            (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2) (adv vk) W) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G
                                                          (P3.Wire.encodeKey
                                                            (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀
                                                      sys T P.bounds (569 / 1024) l out.1.1
                                                      (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                              (P3.ByteLink.byteExperiment verifyM
                                                (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                              [] ≤
                                            ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_base_bits_124_1

/--
info: @P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1 : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys T
                                              P.bounds (77 / 256) l out.1.1
                                              (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1

/--
info: @P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1 : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys T
                                              P.bounds (37 / 128) l out.1.1
                                              (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1

/--
info: @P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1 : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys T
                                              P.bounds (79 / 256) l out.1.1
                                              (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1

/--
info: @P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_base_bits_124_1 : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                        Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      (∀ (vk : ByteArray),
                                          Oracle.OracleComp.QueryCost
                                            (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2) (adv vk) W) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                          (output out.1).2.1 (output out.1).2.2 =
                                                        true) ∧
                                                  ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK k
                                                      sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                      (569 / 1024) l (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                              (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                P3.ByteLinkSoundness.batchOf (output a).2.2)
                                              [] ≤
                                            ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_base_bits_124_1

/--
info: @P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                              sys T P3.Goldilocks.toZMod P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                              sys T P3.Goldilocks.toZMod P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                              sys T P3.Goldilocks.toZMod P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                              sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                              P.bounds
                                              (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                      [] ≤
                                    ↑(Q + N + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                              sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                              P.bounds
                                              (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                      [] ≤
                                    ↑(Q + N + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base_bits_124 : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              (∀ (vk : ByteArray),
                                  Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2)
                                    (adv vk) W) →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                              sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                              P.bounds
                                              (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                      [] ≤
                                    ↑(Q + N + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShardImported Stark.Preset.balanced vkBytes T false true = true →
    ∃ k sys,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                P3.Wire.encodeKey k ∧
              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                  (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                  (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                          attempt).Outcome
                      [] out l →
                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                    P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                      P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N)
                        verifyM ∧
                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                          (∀ (vk : ByteArray),
                              Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                (adv vk) W) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                                          T P3.Goldilocks.toZMod P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k default).compactShape (output out.1.2).1
                                              (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_bits_124




/--
info: @P3.OneShardCompactBits.verifyCompactSingleBytesWeak_soundness_ep1Balanced_checked_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShardImported Stark.Preset.balanced vkBytes T false true = true →
    ∃ k sys,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                P3.Wire.encodeKey k ∧
              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                  (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                  (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                          attempt).Outcome
                      [] out l →
                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                    P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
                      P.verifyCompactSingleBytesWeakOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier
                        (P3.VerifyBytesCompactSingle.fixedSingleCheckOfWith P k sys T fun x => 0) (NT + N) verifyM ∧
                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                          (∀ (vk : ByteArray),
                              Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                (adv vk) W) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesWeakOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                                          T P3.Goldilocks.toZMod P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k default).compactShape (output out.1.2).1
                                              (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytesWeak_soundness_ep1Balanced_checked_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytesWeak_soundness_ep1Balanced_checked_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytesWeak_soundness_ep1Balanced_checked_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShardImported Stark.Preset.ultraZk vkBytes T false true = true →
    ∃ k sys,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                P3.Wire.encodeKey k ∧
              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                  (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                  (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                          attempt).Outcome
                      [] out l →
                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                    P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                      P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N)
                        verifyM ∧
                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                          (∀ (vk : ByteArray),
                              Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                (adv vk) W) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                                          T P3.Goldilocks.toZMod P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k default).compactShape (output out.1.2).1
                                              (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyCompactSingleBytesWeak_soundness_ep1UltraZk_checked_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShardImported Stark.Preset.ultraZk vkBytes T false true = true →
    ∃ k sys,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                P3.Wire.encodeKey k ∧
              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                  (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                  (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                          attempt).Outcome
                      [] out l →
                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                    P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
                      P.verifyCompactSingleBytesWeakOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier
                        (P3.VerifyBytesCompactSingle.fixedSingleCheckOfWith P k sys T fun x => 0) (NT + N) verifyM ∧
                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                          (∀ (vk : ByteArray),
                              Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                (adv vk) W) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesWeakOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                                          T P3.Goldilocks.toZMod P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k default).compactShape (output out.1.2).1
                                              (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytesWeak_soundness_ep1UltraZk_checked_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytesWeak_soundness_ep1UltraZk_checked_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytesWeak_soundness_ep1UltraZk_checked_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShardImported Stark.Preset.fast vkBytes T false true = true →
    ∃ k sys,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                P3.Wire.encodeKey k ∧
              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                  (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                  (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                          attempt).Outcome
                      [] out l →
                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                    P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                      P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N)
                        verifyM ∧
                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                          (∀ (vk : ByteArray),
                              Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                (adv vk) W) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                                          T P3.Goldilocks.toZMod P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k default).compactShape (output out.1.2).1
                                              (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyCompactSingleBytesWeak_soundness_ep1Fast_checked_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShardImported Stark.Preset.fast vkBytes T false true = true →
    ∃ k sys,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                P3.Wire.encodeKey k ∧
              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                  (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                  (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                          attempt).Outcome
                      [] out l →
                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                    P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
                      P.verifyCompactSingleBytesWeakOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier
                        (P3.VerifyBytesCompactSingle.fixedSingleCheckOfWith P k sys T fun x => 0) (NT + N) verifyM ∧
                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                          (∀ (vk : ByteArray),
                              Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2)
                                (adv vk) W) →
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactSingleBytesWeakOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                                          T P3.Goldilocks.toZMod P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k default).compactShape (output out.1.2).1
                                              (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytesWeak_soundness_ep1Fast_checked_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytesWeak_soundness_ep1Fast_checked_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytesWeak_soundness_ep1Fast_checked_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key},
  P3.Wire.decodeKey vkBytes = some k →
    P.keyChecksOneShardNoFixed Stark.Preset.balanced k true = true →
      ∃ sys,
        k.toSystem = some sys ∧
          (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
              P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
            have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
            ∃ verifyM,
              P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                    (∀ (vk : ByteArray),
                        Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2) (adv vk)
                          W) →
                      ∀ (output : A → ByteArray × ByteArray),
                        Oracle.OracleComp.prob
                            (fun out l =>
                              (∃ G,
                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                        (output out.1).2 =
                                      true) ∧
                                ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod P.bounds
                                    (P3.Wire.compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                              P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                            [] ≤
                          ↑(Q + N + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key},
  P3.Wire.decodeKey vkBytes = some k →
    P.keyChecksOneShardNoFixed Stark.Preset.ultraZk k true = true →
      ∃ sys,
        k.toSystem = some sys ∧
          (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
              P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
            have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
            ∃ verifyM,
              P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                    (∀ (vk : ByteArray),
                        Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2) (adv vk)
                          W) →
                      ∀ (output : A → ByteArray × ByteArray),
                        Oracle.OracleComp.prob
                            (fun out l =>
                              (∃ G,
                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                        (output out.1).2 =
                                      true) ∧
                                ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod P.bounds
                                    (P3.Wire.compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                              P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                            [] ≤
                          ↑(Q + N + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_bits_124 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key},
  P3.Wire.decodeKey vkBytes = some k →
    P.keyChecksOneShardNoFixed Stark.Preset.fast k true = true →
      ∃ sys,
        k.toSystem = some sys ∧
          (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
              P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
            have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
            ∃ verifyM,
              P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                    (∀ (vk : ByteArray),
                        Oracle.OracleComp.QueryCost (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2) (adv vk)
                          W) →
                      ∀ (output : A → ByteArray × ByteArray),
                        Oracle.OracleComp.prob
                            (fun out l =>
                              (∃ G,
                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                        (output out.1).2 =
                                      true) ∧
                                ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod P.bounds
                                    (P3.Wire.compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                              P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                            [] ≤
                          ↑(Q + N + W) / 2 ^ 124
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_bits_124

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_bits_124

/--
info: @P3.OneShardCompactBits.verifyBytes_oneShard_soundness_imported_plain_field_base_checked_cBound_bits_123_7 : ∀
  {P : Stark.Profile} {pre : Stark.Preset} {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShardImported pre vkBytes T false true = true →
    ∃ k sys,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                P3.Wire.encodeKey k ∧
              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                  (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                  (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                          attempt).Outcome
                      [] out l →
                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
                    P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes =
                      P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes) ∧
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k sys T) (NT + N)
                        verifyM ∧
                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                            Oracle.OracleComp.prob
                                (fun out l =>
                                  (∃ G,
                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                          List.dlookup x l = some y → G x = y) ∧
                                        P.verifyBytesOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                            (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                          true) ∧
                                    ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T
                                        P3.Goldilocks.toZMod P.bounds
                                        (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                                  fun p => (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                [] ≤
                              ↑(NT + Q + (NT + N)) / 2 ^ 123.7
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_imported_plain_field_base_checked_cBound_bits_123_7

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_imported_plain_field_base_checked_cBound_bits_123_7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_soundness_imported_plain_field_base_checked_cBound_bits_123_7

/--
info: @P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_imported_plain_field_base_checked_cBound_bits_123_7 : ∀
  {P : Stark.Profile} {pre : Stark.Preset} {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShardImported pre vkBytes T false true = true →
    ∃ k sys,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
            Oracle.OracleComp.run P3.Encoding.keyedDigest (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                P3.Wire.encodeKey k ∧
              (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (attempt : P3.Digest × A → Att)
                  (out : (P3.Digest × A) × Bool) (l : Oracle.Log P3.ByteOracle.ByteAns),
                  (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                          attempt).Outcome
                      [] out l →
                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                        List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                      P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
                    P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
                      P.verifyBytesWeakOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes) ∧
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier
                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOfWith P k sys T fun x => 0) (NT + N) verifyM ∧
                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                            Oracle.OracleComp.prob
                                (fun out l =>
                                  (∃ G,
                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                          List.dlookup x l = some y → G x = y) ∧
                                        P.verifyBytesWeakOf G
                                            (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                            (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                          true) ∧
                                    ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T
                                        P3.Goldilocks.toZMod P.bounds
                                        (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                                  fun p => (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                [] ≤
                              ↑(NT + Q + (NT + N)) / 2 ^ 123.7
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_imported_plain_field_base_checked_cBound_bits_123_7

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_imported_plain_field_base_checked_cBound_bits_123_7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytesWeak_oneShard_soundness_imported_plain_field_base_checked_cBound_bits_123_7

/--
info: @P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_keyed_plain_field_checked_cBound_bits_123_7 : ∀
  {P : Stark.Profile} {pre : Stark.Preset} {k₀ : P3.Wire.Key} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShard pre k₀ T false true = true →
    ∃ sys,
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys ∧
        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
        ∃ verifyM,
          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                  Oracle.OracleComp.prob
                      (fun out l =>
                        (∃ G,
                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest), List.dlookup x l = some y → G x = y) ∧
                              P.verifyBytesOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                true) ∧
                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesU k₀ sys T P.bounds pre.theta l
                              out.1.1 (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                      (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                      [] ≤
                    ↑(NT + Q + (NT + N)) / 2 ^ 123.7
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_keyed_plain_field_checked_cBound_bits_123_7

/--
info: 'Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_keyed_plain_field_checked_cBound_bits_123_7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.OneShardCompactBits.verifyBytes_oneShard_knowledge_keyed_plain_field_checked_cBound_bits_123_7

end Cryptix.CertiFRI.Audit128
