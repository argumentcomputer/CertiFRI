import CryptixProofs.CertiFRI.P3.VerifyCompactBytesExtract
import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardWeakSingle
import CryptixProofs.CertiFRI.P3.VerifyBytesWeakExtract
import CryptixProofs.CertiFRI.P3.VerifyBytesCompactSingleExtract

/-!
# Axiom pins and signature locks: byte-level knowledge soundness for compact and weak verifiers

* `P3/VerifyCompactBytesExtract.lean`: straight-line byte-level extractors
  `extractCompactBytesU` and `extractCompactBytesK`, tight knowledge soundness, and
  `124.1`-bit corollaries for `Profile.verifyCompactBytes` across all EP1 presets.
* `Exec/Stark/ExtractOneShardWeakSingle.lean`: ideal straight-line knowledge soundness under
  arbitrary `shapeOkWith qlog` for binary and multi-arity one-shard batch verifiers and
  multi-arity single-proof verifiers.
* `P3/VerifyBytesWeakExtract.lean`: tight and `124.1`-bit straight-line byte-level knowledge
  soundness for `Profile.verifyBytesWeak` across the binary and EP1 presets.
* `P3/VerifyBytesCompactSingleExtract.lean`: straight-line byte-level extractors
  `extractBytesSingleU` and `extractBytesSingleK`, validity predicates, and tight and
  `124.1`-bit knowledge soundness for `Profile.verifyCompactSingleBytes` and
  `Profile.verifyCompactSingleBytesWeak` across all EP1 presets.

Each lock is followed by a pin of the constant's axioms.
-/
namespace Cryptix.CertiFRI.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000




/--
info: P3.VerifyCompactBytes.extractCompactBytesU : P3.Wire.Key →
  (sys : Stark.System P3.Goldilocks P3.Digest) →
    ℝ →
      Oracle.Log P3.ByteOracle.ByteAns →
        P3.Digest →
          ByteArray →
            ByteArray → ℕ → (p : ℕ × ℕ) → Fin (Exec.Stark.w12 (sys.circuits.getD p.1 default)) → Polynomial P3.Fp3Model
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.extractCompactBytesU

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.extractCompactBytesU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.extractCompactBytesU

/--
info: P3.VerifyCompactBytes.extractCompactBytesK : P3.Wire.Key →
  (sys : Stark.System P3.Goldilocks P3.Digest) →
    ℝ →
      Oracle.Log P3.ByteOracle.ByteAns →
        ByteArray →
          ByteArray → ℕ → (p : ℕ × ℕ) → Fin (Exec.Stark.w12 (sys.circuits.getD p.1 default)) → Polynomial P3.Fp3Model
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.extractCompactBytesK

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.extractCompactBytesK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.extractCompactBytesK

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_field_base_tight : ∀ {P : Stark.Profile}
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
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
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
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys T
                                              P.bounds (77 / 256) l out.1.1
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_field_base_tight

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_field_base_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1 : ∀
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
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys T
                                              P.bounds (77 / 256) l out.1.1
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_unique_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  (∀ (vk : ByteArray),
                                      Oracle.OracleComp.QueryCost
                                        (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch 2) (adv vk) W) →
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
                                              ¬P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU k₀ sys T
                                                  P.bounds (77 / 256) l out.1.1
                                                  (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2))
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1,
                                              P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output p.2).1 (output p.2).2))
                                          [] ≤
                                        P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_unique_tight

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_unique_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_unique_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1 : ∀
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
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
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
                                              ¬P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU k₀ sys T
                                                  P.bounds (77 / 256) l out.1.1
                                                  (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2))
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1,
                                              P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output p.2).1 (output p.2).2))
                                          [] ≤
                                        ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_noFixed_plain_field_base_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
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
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK k sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (77 / 256) l
                                              (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2))
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                      [] ≤
                                    P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_noFixed_plain_field_base_tight

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_noFixed_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_noFixed_plain_field_base_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1 : ∀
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
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK k sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (77 / 256) l
                                              (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2))
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                      [] ≤
                                    ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_field_base_tight : ∀ {P : Stark.Profile}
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
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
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
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys T
                                              P.bounds (37 / 128) l out.1.1
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_field_base_tight

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_field_base_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1 : ∀ {P : Stark.Profile}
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
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys T
                                              P.bounds (37 / 128) l out.1.1
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_base_unique_bits_124_1 : ∀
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
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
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
                                              ¬P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU k₀ sys T
                                                  P.bounds (37 / 128) l out.1.1
                                                  (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2))
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1,
                                              P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output p.2).1 (output p.2).2))
                                          [] ≤
                                        ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_base_unique_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_base_unique_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_keyed_plain_base_unique_bits_124_1

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_noFixed_plain_field_base_bits_124_1 : ∀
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
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK k sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (37 / 128) l
                                              (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2))
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                      [] ≤
                                    ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_noFixed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_noFixed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1UltraZk_noFixed_plain_field_base_bits_124_1

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_keyed_plain_field_base_tight : ∀ {P : Stark.Profile}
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
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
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
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys T
                                              P.bounds (79 / 256) l out.1.1
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_keyed_plain_field_base_tight

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_keyed_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_keyed_plain_field_base_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1 : ∀ {P : Stark.Profile}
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
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys T
                                              P.bounds (79 / 256) l out.1.1
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_keyed_plain_base_unique_bits_124_1 : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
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
                                              ¬P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU k₀ sys T
                                                  P.bounds (79 / 256) l out.1.1
                                                  (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2))
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1,
                                              P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output p.2).1 (output p.2).2))
                                          [] ≤
                                        ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_keyed_plain_base_unique_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_keyed_plain_base_unique_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_keyed_plain_base_unique_bits_124_1




/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_noFixed_plain_field_base_bits_124_1 : ∀ {P : Stark.Profile}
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
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK k sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (79 / 256) l
                                              (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2))
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                      [] ≤
                                    ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_noFixed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_noFixed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_knowledge_ep1Fast_noFixed_plain_field_base_bits_124_1

/--
info: @Exec.Stark.knowledge_tensorFixed_all_sqWith : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  [inst_6 : Inhabited D] [inst_7 : DecidableEq D] [inst_8 : DecidableEq F] [inst_9 : DecidableEq EF]
  {fslots slots width : ℕ} (s₀ : D) (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (θ : ℝ)
  (B : Exec.Stark.Bounds) {qlog : Stark.Circuit F → ℕ} [inst_10 : Fintype K] [inst_11 : Fintype D] [Nonempty D]
  (T : Exec.Stark.FixedTrace F),
  (∀ c ∈ sys.circuits, c.LookupsPlain) →
    2 ≠ 0 →
      sys.FixedOk →
        sys.HeightOk →
          sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity F →
            B.shards = 1 →
              ∀ {N : ℕ},
                Exec.Stark.BoundsLE sys B N →
                  (∀ (a b : ℕ), a ≤ N → b ≤ N → ↑a = ↑b → a = b) →
                    1 ≤ sys.fri.logBlowup →
                      0 < θ →
                        θ ≤ 1 →
                          (1 / 2) ^ sys.fri.logBlowup < θ ^ 2 →
                            ∀ {L : ℕ},
                              (θ - (1 / 2) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2) ^ sys.fri.logBlowup) < ↑L + 1 →
                                ∀ {εpcs εmax : ℝ},
                                  0 ≤ εpcs →
                                    Exec.Stark.fslotsBound sys M.extData.d ≤ fslots →
                                      sys.fri.numQueries + 1 ≤ slots →
                                        sys.fri.commitPowBits ≤ width →
                                          sys.fri.queryPowBits ≤ width →
                                            TwoAdicOps.twoAdicity F ≤ width →
                                              (∀ (d : D) (v : Exec.Stark.ShardView F EF D K)
                                                  (hs : Exec.Stark.SupportedJ M (sys.withFixedCommit d) v),
                                                  Oracle.RbrSound (⋯.params.rounds + 2)
                                                    (PcsRbr.grindDoomed
                                                      (Exec.powBits sys.fri
                                                        (Exec.Stark.ShardView.shape M (sys.withFixedCommit d) v))
                                                      (PcsRbr.doomedTensorJoint ⋯.params.ldt ⋯.params.shift
                                                        (Exec.Stark.starkTensorCoord M (sys.withFixedCommit d) ⋯) θ
                                                        ⋯.params.queries))
                                                    fun x => εpcs) →
                                                (∀ (i : ℕ), Exec.Stark.roundErrJ1O M sys B L εpcs i ≤ εmax) →
                                                  0 ≤ εmax →
                                                    Exec.Stark.fixedTraceOk sys T = true →
                                                      ∀ {A : Type}
                                                        {adv :
                                                          Oracle.OracleComp
                                                            (Exec.Stark.STAnsSponge F EF D K fslots slots width) A}
                                                        {Q Qs : ℕ},
                                                        adv.QueryBound Q →
                                                          Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                                                            ∀ (attempt : A → D × Exec.Stark.BAttemptPruned F EF D),
                                                              Oracle.OracleComp.prob
                                                                  (fun out l =>
                                                                    (∃ f,
                                                                        (∀
                                                                            (x :
                                                                              Oracle.SpongeQuery
                                                                                (Exec.Stark.SpongeStarkMsg F EF D) D
                                                                                (Oracle.HashQuery K D))
                                                                            (y :
                                                                              Exec.Stark.STAnsSponge F EF D K fslots
                                                                                slots width x),
                                                                            List.dlookup x l = some y → f x = y) ∧
                                                                          Exec.Stark.tensorFixedAcceptsWith s₀ M sys T
                                                                              qlog f (attempt out.1) =
                                                                            true) ∧
                                                                      Exec.Stark.BatchCoveredPruned B
                                                                          (attempt out.1).2 ∧
                                                                        ¬Exec.Stark.GoodValidUWith s₀ M sys θ B qlog T l
                                                                            (attempt out.1))
                                                                  (Exec.Stark.batchExperimentTensorFixed s₀ M sys T B
                                                                    adv attempt)
                                                                  [] ≤
                                                                ↑(Qs +
                                                                        B.shards *
                                                                          Exec.Stark.shardQueriesPrunedSponge sys B
                                                                            (TwoAdicOps.twoAdicity F)) *
                                                                    εmax +
                                                                  3 *
                                                                      ↑(Q +
                                                                              B.shards *
                                                                                Exec.Stark.shardQueriesPrunedSponge sys
                                                                                  B (TwoAdicOps.twoAdicity F) +
                                                                            Exec.Stark.fixedRootQueries M sys T) ^
                                                                        2 /
                                                                    (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.knowledge_tensorFixed_all_sqWith

/--
info: 'Cryptix.CertiFRI.Exec.Stark.knowledge_tensorFixed_all_sqWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.knowledge_tensorFixed_all_sqWith

/--
info: @Exec.Stark.knowledge_tensorSys_all_sqWith : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  [inst_6 : Inhabited D] [inst_7 : DecidableEq D] [inst_8 : DecidableEq F] [inst_9 : DecidableEq EF]
  {fslots slots width : ℕ} (s₀ : D) (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D) (θ : ℝ)
  (B : Exec.Stark.Bounds) {qlog : Stark.Circuit F → ℕ} [inst_10 : Fintype K] [inst_11 : Fintype D] [Nonempty D]
  (T : Exec.Stark.FixedTrace F),
  (∀ c ∈ sys.circuits, c.LookupsPlain) →
    2 ≠ 0 →
      sys.FixedOk →
        sys.HeightOk →
          sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity F →
            B.shards = 1 →
              ∀ {N : ℕ},
                Exec.Stark.BoundsLE sys B N →
                  (∀ (a b : ℕ), a ≤ N → b ≤ N → ↑a = ↑b → a = b) →
                    1 ≤ sys.fri.logBlowup →
                      0 < θ →
                        θ ≤ 1 →
                          (1 / 2) ^ sys.fri.logBlowup < θ ^ 2 →
                            ∀ {L : ℕ},
                              (θ - (1 / 2) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2) ^ sys.fri.logBlowup) < ↑L + 1 →
                                ∀ {εpcs εmax : ℝ},
                                  0 ≤ εpcs →
                                    Exec.Stark.fslotsBound sys M.extData.d ≤ fslots →
                                      sys.fri.numQueries + 1 ≤ slots →
                                        sys.fri.commitPowBits ≤ width →
                                          sys.fri.queryPowBits ≤ width →
                                            TwoAdicOps.twoAdicity F ≤ width →
                                              (∀ (v : Exec.Stark.ShardView F EF D K)
                                                  (hs : Exec.Stark.SupportedJ M sys v),
                                                  Oracle.RbrSound (⋯.params.rounds + 2)
                                                    (PcsRbr.grindDoomed
                                                      (Exec.powBits sys.fri (Exec.Stark.ShardView.shape M sys v))
                                                      (PcsRbr.doomedTensorJoint ⋯.params.ldt ⋯.params.shift
                                                        (Exec.Stark.starkTensorCoord M sys ⋯) θ ⋯.params.queries))
                                                    fun x => εpcs) →
                                                (∀ (i : ℕ), Exec.Stark.roundErrJ1O M sys B L εpcs i ≤ εmax) →
                                                  0 ≤ εmax →
                                                    sys.preprocessedIndices.all Option.isNone = true →
                                                      ∀ {A : Type}
                                                        {adv :
                                                          Oracle.OracleComp
                                                            (Exec.Stark.STAnsSponge F EF D K fslots slots width) A}
                                                        {Q Qs : ℕ},
                                                        adv.QueryBound Q →
                                                          Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                                                            ∀ (attempt : A → Exec.Stark.BAttemptPruned F EF D),
                                                              Oracle.OracleComp.prob
                                                                  (fun out l =>
                                                                    (∃ f,
                                                                        (∀
                                                                            (x :
                                                                              Oracle.SpongeQuery
                                                                                (Exec.Stark.SpongeStarkMsg F EF D) D
                                                                                (Oracle.HashQuery K D))
                                                                            (y :
                                                                              Exec.Stark.STAnsSponge F EF D K fslots
                                                                                slots width x),
                                                                            List.dlookup x l = some y → f x = y) ∧
                                                                          Exec.Stark.batchTensorPrunedSpongeAcceptsWith
                                                                              s₀ M sys qlog f (attempt out.1) =
                                                                            true) ∧
                                                                      Exec.Stark.BatchCoveredPruned B (attempt out.1) ∧
                                                                        ¬Exec.Stark.GoodValidUSysWith s₀ M sys θ B qlog
                                                                            T l (attempt out.1))
                                                                  (Exec.Stark.batchExperimentTensorStarkPrunedSponge s₀
                                                                    M sys B adv attempt)
                                                                  [] ≤
                                                                ↑(Qs +
                                                                        B.shards *
                                                                          Exec.Stark.shardQueriesPrunedSponge sys B
                                                                            (TwoAdicOps.twoAdicity F)) *
                                                                    εmax +
                                                                  3 *
                                                                      ↑(Q +
                                                                            B.shards *
                                                                              Exec.Stark.shardQueriesPrunedSponge sys B
                                                                                (TwoAdicOps.twoAdicity F)) ^
                                                                        2 /
                                                                    (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.knowledge_tensorSys_all_sqWith

/--
info: 'Cryptix.CertiFRI.Exec.Stark.knowledge_tensorSys_all_sqWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.knowledge_tensorSys_all_sqWith

/--
info: @Exec.Stark.knowledge_tensorFixedMulti_all_sqWith : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  [inst_6 : Inhabited D] [inst_7 : DecidableEq D] [inst_8 : DecidableEq F] [inst_9 : DecidableEq EF]
  {fslots slots width : ℕ} (s₀ : D) (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : Exec.Stark.Bounds) {qlog : Stark.Circuit F → ℕ} [inst_10 : Fintype K]
  [inst_11 : Fintype D] [Nonempty D] (T : Exec.Stark.FixedTrace F),
  (∀ c ∈ sys.circuits, c.LookupsPlain) →
    2 ≠ 0 →
      sys.FixedOk →
        sys.HeightOk →
          sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity F →
            B.shards = 1 →
              ∀ {N : ℕ},
                Exec.Stark.BoundsLE sys B N →
                  (∀ (a b : ℕ), a ≤ N → b ≤ N → ↑a = ↑b → a = b) →
                    1 ≤ sys.fri.logBlowup →
                      0 < θ →
                        θ ≤ 1 →
                          (1 / 2) ^ sys.fri.logBlowup < θ ^ 2 →
                            ∀ {L : ℕ},
                              (θ - (1 / 2) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2) ^ sys.fri.logBlowup) < ↑L + 1 →
                                ∀ {εpcs εmax : ℝ},
                                  0 ≤ εpcs →
                                    Exec.Stark.fslotsBound sys M.extData.d ≤ fslots →
                                      sys.fri.numQueries + 1 ≤ slots →
                                        sys.fri.commitPowBits ≤ width →
                                          sys.fri.queryPowBits ≤ width →
                                            TwoAdicOps.twoAdicity F ≤ width →
                                              (∀ (d : D) (v : Exec.Stark.ShardView F EF D K)
                                                  (hs : Exec.Stark.SupportedJ M (sys.withFixedCommit d) v),
                                                  Oracle.RbrSound ((⋯.paramsMulti hcap).rounds + 2)
                                                    (PcsRbr.grindDoomed
                                                      (Exec.powBitsMulti sys.fri
                                                        (Fri.scheduleOfShape sys.fri
                                                          (Exec.Stark.ShardView.shape M (sys.withFixedCommit d) v)))
                                                      (PcsRbr.doomedTensorMultiJoint (⋯.paramsMulti hcap).ldt
                                                        (⋯.paramsMulti hcap).shift
                                                        (Exec.Stark.starkTensorCoordMulti M (sys.withFixedCommit d) ⋯
                                                          hcap)
                                                        θ (⋯.paramsMulti hcap).queries))
                                                    fun x => εpcs) →
                                                (∀ (i : ℕ), Exec.Stark.roundErrJ1O M sys B L εpcs i ≤ εmax) →
                                                  0 ≤ εmax →
                                                    Exec.Stark.fixedTraceOk sys T = true →
                                                      ∀ {A : Type}
                                                        {adv :
                                                          Oracle.OracleComp
                                                            (Exec.Stark.STAnsSponge F EF D K fslots slots width) A}
                                                        {Q Qs : ℕ},
                                                        adv.QueryBound Q →
                                                          Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                                                            ∀ (attempt : A → D × Exec.Stark.BAttemptPruned F EF D),
                                                              Oracle.OracleComp.prob
                                                                  (fun out l =>
                                                                    (∃ f,
                                                                        (∀
                                                                            (x :
                                                                              Oracle.SpongeQuery
                                                                                (Exec.Stark.SpongeStarkMsg F EF D) D
                                                                                (Oracle.HashQuery K D))
                                                                            (y :
                                                                              Exec.Stark.STAnsSponge F EF D K fslots
                                                                                slots width x),
                                                                            List.dlookup x l = some y → f x = y) ∧
                                                                          Exec.Stark.tensorFixedMultiAcceptsWith s₀ M
                                                                              sys T qlog f (attempt out.1) =
                                                                            true) ∧
                                                                      Exec.Stark.BatchCoveredPruned B
                                                                          (attempt out.1).2 ∧
                                                                        ¬Exec.Stark.GoodValidUMultiWith s₀ M sys θ B
                                                                            qlog T l (attempt out.1))
                                                                  (Exec.Stark.batchExperimentTensorMultiFixed s₀ M sys T
                                                                    hcap B adv attempt)
                                                                  [] ≤
                                                                ↑(Qs +
                                                                        B.shards *
                                                                          Exec.Stark.shardQueriesPrunedSponge sys B
                                                                            (TwoAdicOps.twoAdicity F)) *
                                                                    εmax +
                                                                  3 *
                                                                      ↑(Q +
                                                                              B.shards *
                                                                                Exec.Stark.shardQueriesPrunedSponge sys
                                                                                  B (TwoAdicOps.twoAdicity F) +
                                                                            Exec.Stark.fixedRootQueries M sys T) ^
                                                                        2 /
                                                                    (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.knowledge_tensorFixedMulti_all_sqWith

/--
info: 'Cryptix.CertiFRI.Exec.Stark.knowledge_tensorFixedMulti_all_sqWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.knowledge_tensorFixedMulti_all_sqWith

/--
info: @Exec.Stark.knowledge_tensorSysMulti_all_sqWith : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  [inst_6 : Inhabited D] [inst_7 : DecidableEq D] [inst_8 : DecidableEq F] [inst_9 : DecidableEq EF]
  {fslots slots width : ℕ} (s₀ : D) (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : Exec.Stark.Bounds) {qlog : Stark.Circuit F → ℕ} [inst_10 : Fintype K]
  [inst_11 : Fintype D] [Nonempty D] (T : Exec.Stark.FixedTrace F),
  (∀ c ∈ sys.circuits, c.LookupsPlain) →
    2 ≠ 0 →
      sys.FixedOk →
        sys.HeightOk →
          sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity F →
            B.shards = 1 →
              ∀ {N : ℕ},
                Exec.Stark.BoundsLE sys B N →
                  (∀ (a b : ℕ), a ≤ N → b ≤ N → ↑a = ↑b → a = b) →
                    1 ≤ sys.fri.logBlowup →
                      0 < θ →
                        θ ≤ 1 →
                          (1 / 2) ^ sys.fri.logBlowup < θ ^ 2 →
                            ∀ {L : ℕ},
                              (θ - (1 / 2) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2) ^ sys.fri.logBlowup) < ↑L + 1 →
                                ∀ {εpcs εmax : ℝ},
                                  0 ≤ εpcs →
                                    Exec.Stark.fslotsBound sys M.extData.d ≤ fslots →
                                      sys.fri.numQueries + 1 ≤ slots →
                                        sys.fri.commitPowBits ≤ width →
                                          sys.fri.queryPowBits ≤ width →
                                            TwoAdicOps.twoAdicity F ≤ width →
                                              (∀ (v : Exec.Stark.ShardView F EF D K)
                                                  (hs : Exec.Stark.SupportedJ M sys v),
                                                  Oracle.RbrSound ((⋯.paramsMulti hcap).rounds + 2)
                                                    (PcsRbr.grindDoomed
                                                      (Exec.powBitsMulti sys.fri
                                                        (Fri.scheduleOfShape sys.fri
                                                          (Exec.Stark.ShardView.shape M sys v)))
                                                      (PcsRbr.doomedTensorMultiJoint (⋯.paramsMulti hcap).ldt
                                                        (⋯.paramsMulti hcap).shift
                                                        (Exec.Stark.starkTensorCoordMulti M sys ⋯ hcap) θ
                                                        (⋯.paramsMulti hcap).queries))
                                                    fun x => εpcs) →
                                                (∀ (i : ℕ), Exec.Stark.roundErrJ1O M sys B L εpcs i ≤ εmax) →
                                                  0 ≤ εmax →
                                                    sys.preprocessedIndices.all Option.isNone = true →
                                                      ∀ {A : Type}
                                                        {adv :
                                                          Oracle.OracleComp
                                                            (Exec.Stark.STAnsSponge F EF D K fslots slots width) A}
                                                        {Q Qs : ℕ},
                                                        adv.QueryBound Q →
                                                          Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                                                            ∀ (attempt : A → Exec.Stark.BAttemptPruned F EF D),
                                                              Oracle.OracleComp.prob
                                                                  (fun out l =>
                                                                    (∃ f,
                                                                        (∀
                                                                            (x :
                                                                              Oracle.SpongeQuery
                                                                                (Exec.Stark.SpongeStarkMsg F EF D) D
                                                                                (Oracle.HashQuery K D))
                                                                            (y :
                                                                              Exec.Stark.STAnsSponge F EF D K fslots
                                                                                slots width x),
                                                                            List.dlookup x l = some y → f x = y) ∧
                                                                          Exec.Stark.batchTensorMultiArityPrunedSpongeAcceptsWith
                                                                              s₀ M sys qlog f (attempt out.1) =
                                                                            true) ∧
                                                                      Exec.Stark.BatchCoveredPruned B (attempt out.1) ∧
                                                                        ¬Exec.Stark.GoodValidUSysMultiWith s₀ M sys θ B
                                                                            qlog T l (attempt out.1))
                                                                  (Exec.Stark.batchExperimentTensorMultiStarkPrunedSponge
                                                                    s₀ M sys hcap B adv attempt)
                                                                  [] ≤
                                                                ↑(Qs +
                                                                        B.shards *
                                                                          Exec.Stark.shardQueriesPrunedSponge sys B
                                                                            (TwoAdicOps.twoAdicity F)) *
                                                                    εmax +
                                                                  3 *
                                                                      ↑(Q +
                                                                            B.shards *
                                                                              Exec.Stark.shardQueriesPrunedSponge sys B
                                                                                (TwoAdicOps.twoAdicity F)) ^
                                                                        2 /
                                                                    (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.knowledge_tensorSysMulti_all_sqWith

/--
info: 'Cryptix.CertiFRI.Exec.Stark.knowledge_tensorSysMulti_all_sqWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.knowledge_tensorSysMulti_all_sqWith

/--
info: @Exec.Stark.knowledge_singleTensorFixedMulti_all_sqWith : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  [inst_6 : Inhabited D] [inst_7 : DecidableEq D] [inst_8 : DecidableEq F] [inst_9 : DecidableEq EF]
  {fslots slots width : ℕ} (s₀ : D) (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : Exec.Stark.Bounds) {qlog : Stark.Circuit F → ℕ} [inst_10 : Fintype K]
  [inst_11 : Fintype D] [Nonempty D] (T : Exec.Stark.FixedTrace F),
  (∀ c ∈ sys.circuits, c.LookupsPlain) →
    2 ≠ 0 →
      sys.FixedOk →
        sys.HeightOk →
          sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity F →
            1 ≤ B.shards →
              ∀ {N : ℕ},
                Exec.Stark.BoundsLE sys B N →
                  (∀ (a b : ℕ), a ≤ N → b ≤ N → ↑a = ↑b → a = b) →
                    1 ≤ sys.fri.logBlowup →
                      0 < θ →
                        θ ≤ 1 →
                          (1 / 2) ^ sys.fri.logBlowup < θ ^ 2 →
                            ∀ {L : ℕ},
                              (θ - (1 / 2) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2) ^ sys.fri.logBlowup) < ↑L + 1 →
                                ∀ {εpcs εmax : ℝ},
                                  0 ≤ εpcs →
                                    Exec.Stark.fslotsBound sys M.extData.d ≤ fslots →
                                      sys.fri.numQueries + 1 ≤ slots →
                                        sys.fri.commitPowBits ≤ width →
                                          sys.fri.queryPowBits ≤ width →
                                            TwoAdicOps.twoAdicity F ≤ width →
                                              (∀ (d : D) (v : Exec.Stark.ShardView F EF D K)
                                                  (hs : Exec.Stark.SupportedJ M (sys.withFixedCommit d) v),
                                                  Oracle.RbrSound ((⋯.paramsMulti hcap).rounds + 2)
                                                    (PcsRbr.grindDoomed
                                                      (Exec.powBitsMulti sys.fri
                                                        (Fri.scheduleOfShape sys.fri
                                                          (Exec.Stark.ShardView.shape M (sys.withFixedCommit d) v)))
                                                      (PcsRbr.doomedTensorMultiJoint (⋯.paramsMulti hcap).ldt
                                                        (⋯.paramsMulti hcap).shift
                                                        (Exec.Stark.starkTensorCoordMulti M (sys.withFixedCommit d) ⋯
                                                          hcap)
                                                        θ (⋯.paramsMulti hcap).queries))
                                                    fun x => εpcs) →
                                                (∀ (i : ℕ), Exec.Stark.roundErrJ1O M sys B L εpcs i ≤ εmax) →
                                                  0 ≤ εmax →
                                                    Exec.Stark.fixedTraceOk sys T = true →
                                                      ∀ {A : Type}
                                                        {adv :
                                                          Oracle.OracleComp
                                                            (Exec.Stark.STAnsSponge F EF D K fslots slots width) A}
                                                        {Q Qs : ℕ},
                                                        adv.QueryBound Q →
                                                          Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                                                            ∀ (attempt : A → D × Exec.Stark.SAttemptPruned F EF D),
                                                              Oracle.OracleComp.prob
                                                                  (fun out l =>
                                                                    (∃ f,
                                                                        (∀
                                                                            (x :
                                                                              Oracle.SpongeQuery
                                                                                (Exec.Stark.SpongeStarkMsg F EF D) D
                                                                                (Oracle.HashQuery K D))
                                                                            (y :
                                                                              Exec.Stark.STAnsSponge F EF D K fslots
                                                                                slots width x),
                                                                            List.dlookup x l = some y → f x = y) ∧
                                                                          Exec.Stark.singleTensorFixedMultiAcceptsWith
                                                                              s₀ M sys T qlog f (attempt out.1) =
                                                                            true) ∧
                                                                      Exec.Stark.CoveredPruned B (attempt out.1).2 ∧
                                                                        ¬Exec.Stark.GoodValidSingleUWith s₀ M sys θ B
                                                                            qlog T l (attempt out.1))
                                                                  (Exec.Stark.experimentTensorMultiFixedSingle s₀ M sys
                                                                    T hcap B adv attempt)
                                                                  [] ≤
                                                                ↑(Qs +
                                                                        Exec.Stark.shardQueriesPrunedSponge sys B
                                                                          (TwoAdicOps.twoAdicity F)) *
                                                                    εmax +
                                                                  3 *
                                                                      ↑(Q +
                                                                              Exec.Stark.shardQueriesPrunedSponge sys B
                                                                                (TwoAdicOps.twoAdicity F) +
                                                                            Exec.Stark.fixedRootQueries M sys T) ^
                                                                        2 /
                                                                    (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.knowledge_singleTensorFixedMulti_all_sqWith

/--
info: 'Cryptix.CertiFRI.Exec.Stark.knowledge_singleTensorFixedMulti_all_sqWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.knowledge_singleTensorFixedMulti_all_sqWith

/--
info: @Exec.Stark.knowledge_singleTensorSysMulti_all_sqWith : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  [inst_6 : Inhabited D] [inst_7 : DecidableEq D] [inst_8 : DecidableEq F] [inst_9 : DecidableEq EF]
  {fslots slots width : ℕ} (s₀ : D) (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : Exec.Stark.Bounds) {qlog : Stark.Circuit F → ℕ} [inst_10 : Fintype K]
  [inst_11 : Fintype D] [Nonempty D] (T : Exec.Stark.FixedTrace F),
  (∀ c ∈ sys.circuits, c.LookupsPlain) →
    2 ≠ 0 →
      sys.FixedOk →
        sys.HeightOk →
          sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity F →
            1 ≤ B.shards →
              ∀ {N : ℕ},
                Exec.Stark.BoundsLE sys B N →
                  (∀ (a b : ℕ), a ≤ N → b ≤ N → ↑a = ↑b → a = b) →
                    1 ≤ sys.fri.logBlowup →
                      0 < θ →
                        θ ≤ 1 →
                          (1 / 2) ^ sys.fri.logBlowup < θ ^ 2 →
                            ∀ {L : ℕ},
                              (θ - (1 / 2) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2) ^ sys.fri.logBlowup) < ↑L + 1 →
                                ∀ {εpcs εmax : ℝ},
                                  0 ≤ εpcs →
                                    Exec.Stark.fslotsBound sys M.extData.d ≤ fslots →
                                      sys.fri.numQueries + 1 ≤ slots →
                                        sys.fri.commitPowBits ≤ width →
                                          sys.fri.queryPowBits ≤ width →
                                            TwoAdicOps.twoAdicity F ≤ width →
                                              (∀ (v : Exec.Stark.ShardView F EF D K)
                                                  (hs : Exec.Stark.SupportedJ M sys v),
                                                  Oracle.RbrSound ((⋯.paramsMulti hcap).rounds + 2)
                                                    (PcsRbr.grindDoomed
                                                      (Exec.powBitsMulti sys.fri
                                                        (Fri.scheduleOfShape sys.fri
                                                          (Exec.Stark.ShardView.shape M sys v)))
                                                      (PcsRbr.doomedTensorMultiJoint (⋯.paramsMulti hcap).ldt
                                                        (⋯.paramsMulti hcap).shift
                                                        (Exec.Stark.starkTensorCoordMulti M sys ⋯ hcap) θ
                                                        (⋯.paramsMulti hcap).queries))
                                                    fun x => εpcs) →
                                                (∀ (i : ℕ), Exec.Stark.roundErrJ1O M sys B L εpcs i ≤ εmax) →
                                                  0 ≤ εmax →
                                                    sys.preprocessedIndices.all Option.isNone = true →
                                                      ∀ {A : Type}
                                                        {adv :
                                                          Oracle.OracleComp
                                                            (Exec.Stark.STAnsSponge F EF D K fslots slots width) A}
                                                        {Q Qs : ℕ},
                                                        adv.QueryBound Q →
                                                          Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                                                            ∀ (attempt : A → Exec.Stark.SAttemptPruned F EF D),
                                                              Oracle.OracleComp.prob
                                                                  (fun out l =>
                                                                    (∃ f,
                                                                        (∀
                                                                            (x :
                                                                              Oracle.SpongeQuery
                                                                                (Exec.Stark.SpongeStarkMsg F EF D) D
                                                                                (Oracle.HashQuery K D))
                                                                            (y :
                                                                              Exec.Stark.STAnsSponge F EF D K fslots
                                                                                slots width x),
                                                                            List.dlookup x l = some y → f x = y) ∧
                                                                          Exec.Stark.verifyTensorMultiArityPrunedSpongeAcceptsWith
                                                                              s₀ M sys qlog f (attempt out.1) =
                                                                            true) ∧
                                                                      Exec.Stark.CoveredPruned B (attempt out.1) ∧
                                                                        ¬Exec.Stark.GoodValidSingleKWith s₀ M sys θ B
                                                                            qlog T l (attempt out.1))
                                                                  (Exec.Stark.experimentTensorMultiStarkPrunedSponge s₀
                                                                    M sys hcap B adv attempt)
                                                                  [] ≤
                                                                ↑(Qs +
                                                                        Exec.Stark.shardQueriesPrunedSponge sys B
                                                                          (TwoAdicOps.twoAdicity F)) *
                                                                    εmax +
                                                                  3 *
                                                                      ↑(Q +
                                                                            Exec.Stark.shardQueriesPrunedSponge sys B
                                                                              (TwoAdicOps.twoAdicity F)) ^
                                                                        2 /
                                                                    (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.knowledge_singleTensorSysMulti_all_sqWith

/--
info: 'Cryptix.CertiFRI.Exec.Stark.knowledge_singleTensorSysMulti_all_sqWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.knowledge_singleTensorSysMulti_all_sqWith

/--
info: @P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_field_base_tight : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier
                                    (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOfWith P k₀ sys T fun x => 0) (NT + N)
                                    verifyM ∧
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
                                                      P.verifyBytesWeakOf G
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
                                            P3.TightBound.tightBoundE (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_field_base_tight

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_field_base_tight

/--
info: @P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_field_base_bits_124_1 : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                                P3.ByteLink.ComputesByteVerifier
                                    (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOfWith P k₀ sys T fun x => 0) (NT + N)
                                    verifyM ∧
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
                                                      P.verifyBytesWeakOf G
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
#check @Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_base_unique_bits_124_1 : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                          Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOfWith P k₀ sys T fun x => 0) (NT + N)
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
                                                                (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                              (output out.1.2).1 (output out.1.2).2.1
                                                              (output out.1.2).2.2 =
                                                            true) ∧
                                                      ¬P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU k₀
                                                          sys T P.bounds (569 / 1024) l out.1.1
                                                          (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                                  (P3.ByteLink.byteExperiment verifyM
                                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                  [] ≤
                                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_base_unique_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_base_unique_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_keyed_plain_base_unique_bits_124_1

/--
info: @P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_noFixed_plain_field_base_bits_124_1 : ∀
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
                                P3.ByteLink.ComputesByteVerifier
                                    (fun G b => Stark.Profile.batchCheckOfWith (fun x => 0) P k sys G b) N verifyM ∧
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
                                                      P.verifyBytesWeakOf G (P3.Wire.encodeKey k) (output out.1).1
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
#check @Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_noFixed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_noFixed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_noFixed_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_noFixed_plain_base_bits_124_1 : ∀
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
                          Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (fun G b => Stark.Profile.batchCheckOfWith (fun x => 0) P k sys G b) N verifyM ∧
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
                                                          P.verifyBytesWeakOf G (P3.Wire.encodeKey k) (output out.1).1
                                                              (output out.1).2.1 (output out.1).2.2 =
                                                            true) ∧
                                                      ¬P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesK k sys
                                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                          (569 / 1024) l
                                                          (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k))
                                                    fun a => P3.ByteLinkSoundness.batchOf (output a).2.2)
                                                  [] ≤
                                                ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_noFixed_plain_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_noFixed_plain_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_v6_569_noFixed_plain_base_bits_124_1

/--
info: @P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1 : ∀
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
                        P3.ByteLink.ComputesByteVerifier
                            (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOfWith P k₀ sys T fun x => 0) (NT + N) verifyM ∧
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
                                              P.verifyBytesWeakOf G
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
#check @Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1 : ∀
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
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier
                                (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOfWith P k₀ sys T fun x => 0) (NT + N)
                                verifyM ∧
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
                                                  P.verifyBytesWeakOf G
                                                      (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU k₀ sys T
                                                  P.bounds (77 / 256) l out.1.1
                                                  (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1

/--
info: @P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1 : ∀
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
                        P3.ByteLink.ComputesByteVerifier
                            (fun G b => Stark.Profile.batchCheckOfWith (fun x => 0) P k sys G b) N verifyM ∧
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
                                              P.verifyBytesWeakOf G (P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK k sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (77 / 256) l
                                              (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1




/--
info: @P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1 : ∀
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
                        P3.ByteLink.ComputesByteVerifier
                            (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOfWith P k₀ sys T fun x => 0) (NT + N) verifyM ∧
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
                                              P.verifyBytesWeakOf G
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
#check @Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base_bits_124_1 : ∀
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
                        P3.ByteLink.ComputesByteVerifier
                            (fun G b => Stark.Profile.batchCheckOfWith (fun x => 0) P k sys G b) N verifyM ∧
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
                                              P.verifyBytesWeakOf G (P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK k sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (37 / 128) l
                                              (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1 : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                        P3.ByteLink.ComputesByteVerifier
                            (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOfWith P k₀ sys T fun x => 0) (NT + N) verifyM ∧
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
                                              P.verifyBytesWeakOf G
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
#check @Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Fast_keyed_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Fast_noFixed_plain_field_base_bits_124_1 : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                        P3.ByteLink.ComputesByteVerifier
                            (fun G b => Stark.Profile.batchCheckOfWith (fun x => 0) P k sys G b) N verifyM ∧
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
                                              P.verifyBytesWeakOf G (P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2.1 (output out.1).2.2 =
                                                true) ∧
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK k sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (79 / 256) l
                                              (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Fast_noFixed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Fast_noFixed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesWeakExtract.verifyBytesWeak_oneShard_knowledge_ep1Fast_noFixed_plain_field_base_bits_124_1

/--
info: P3.VerifyBytesCompactSingleExtract.extractBytesSingleU : P3.Wire.Key →
  (sys : Stark.System P3.Goldilocks P3.Digest) →
    ℝ →
      Oracle.Log P3.ByteOracle.ByteAns →
        P3.Digest →
          ByteArray →
            ByteArray → ℕ → (p : ℕ × ℕ) → Fin (Exec.Stark.w12 (sys.circuits.getD p.1 default)) → Polynomial P3.Fp3Model
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.extractBytesSingleU

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.extractBytesSingleU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.extractBytesSingleU

/--
info: P3.VerifyBytesCompactSingleExtract.extractBytesSingleK : P3.Wire.Key →
  (sys : Stark.System P3.Goldilocks P3.Digest) →
    ℝ →
      Oracle.Log P3.ByteOracle.ByteAns →
        ByteArray →
          ByteArray → ℕ → (p : ℕ × ℕ) → Fin (Exec.Stark.w12 (sys.circuits.getD p.1 default)) → Polynomial P3.Fp3Model
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.extractBytesSingleK

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.extractBytesSingleK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.extractBytesSingleK

/--
info: @P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleU.holds : ∀ {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {d : P3.Digest}
  {a : Exec.Stark.SAttemptPruned P3.Goldilocks P3.GoldilocksExt3 P3.Digest},
  P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleU k₀ sys T B θ l d a →
    Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod B a.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleU.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleU.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleU.holds

/--
info: @P3.VerifyBytesCompactSingleExtract.ExtractedPlainBaseValidSingleU.holds : ∀ {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {d : P3.Digest}
  {a : Exec.Stark.SAttemptPruned P3.Goldilocks P3.GoldilocksExt3 P3.Digest},
  P3.VerifyBytesCompactSingleExtract.ExtractedPlainBaseValidSingleU k₀ sys T B θ l d a →
    Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod B a.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.ExtractedPlainBaseValidSingleU.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.ExtractedPlainBaseValidSingleU.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.ExtractedPlainBaseValidSingleU.holds

/--
info: @P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleK.holds : ∀ {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {a : Exec.Stark.SAttemptPruned P3.Goldilocks P3.GoldilocksExt3 P3.Digest},
  P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleK key sys T B θ l a →
    Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod B a.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleK.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleK.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleK.holds

/--
info: @P3.VerifyBytesCompactSingleExtract.ExtractedPlainBaseValidSingleK.holds : ∀ {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {a : Exec.Stark.SAttemptPruned P3.Goldilocks P3.GoldilocksExt3 P3.Digest},
  P3.VerifyBytesCompactSingleExtract.ExtractedPlainBaseValidSingleK key sys T B θ l a →
    Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod B a.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.ExtractedPlainBaseValidSingleK.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.ExtractedPlainBaseValidSingleK.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.ExtractedPlainBaseValidSingleK.holds

/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1 : ∀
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
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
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
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleU k₀ sys
                                              T P.bounds (77 / 256) l out.1.1
                                              (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                            (output p.2).2))
                                      [] ≤
                                    ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1 : ∀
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
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  (∀ (vk : ByteArray),
                                      Oracle.OracleComp.QueryCost
                                        (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Single 2) (adv vk) W) →
                                    ∀ (output : A → ByteArray × ByteArray),
                                      Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyCompactSingleBytesOf G
                                                      (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2 =
                                                    true) ∧
                                              ¬P3.VerifyBytesCompactSingleExtract.ExtractedPlainBaseValidSingleU k₀ sys
                                                  T P.bounds (77 / 256) l out.1.1
                                                  (P3.Wire.compactSingleOf
                                                    (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                    (output out.1.2).1 (output out.1.2).2))
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1,
                                              P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                                (output p.2).2))
                                          [] ≤
                                        ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_keyed_plain_base_unique_bits_124_1

/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1 : ∀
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
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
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
                                              P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                  (output out.1).2 =
                                                true) ∧
                                          ¬P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleK k sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (77 / 256) l
                                              (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2))
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                      [] ≤
                                    ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_checked_plain_field_base_bits_124_1 : ∀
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
                                      ¬P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleU k sys T
                                          P.bounds (77 / 256) l out.1.1
                                          (P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k default).compactShape (output out.1.2).1
                                            (output out.1.2).2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_checked_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_checked_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_checked_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_checked_plain_field_base_bits_124_1 : ∀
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
                                ¬P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleK k sys
                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (77 / 256) l
                                    (P3.Wire.compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                              P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                            [] ≤
                          ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_checked_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_checked_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Balanced_noFixed_checked_plain_field_base_bits_124_1




/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1UltraZk_checked_plain_field_base_bits_124_1 : ∀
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
                                      ¬P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleU k sys T
                                          P.bounds (37 / 128) l out.1.1
                                          (P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k default).compactShape (output out.1.2).1
                                            (output out.1.2).2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1UltraZk_checked_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1UltraZk_checked_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1UltraZk_checked_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_checked_plain_field_base_bits_124_1 : ∀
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
                                ¬P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleK k sys
                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (37 / 128) l
                                    (P3.Wire.compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                              P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                            [] ≤
                          ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_checked_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_checked_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1UltraZk_noFixed_checked_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Fast_checked_plain_field_base_bits_124_1 : ∀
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
                                      ¬P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleU k sys T
                                          P.bounds (79 / 256) l out.1.1
                                          (P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k default).compactShape (output out.1.2).1
                                            (output out.1.2).2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Fast_checked_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Fast_checked_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Fast_checked_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_checked_plain_field_base_bits_124_1 : ∀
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
                                ¬P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleK k sys
                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (79 / 256) l
                                    (P3.Wire.compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                              P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                            [] ≤
                          ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_checked_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_checked_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytes_knowledge_ep1Fast_noFixed_checked_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Balanced_checked_plain_field_base_bits_124_1 : ∀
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
                                      ¬P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleU k sys T
                                          P.bounds (77 / 256) l out.1.1
                                          (P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k default).compactShape (output out.1.2).1
                                            (output out.1.2).2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Balanced_checked_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Balanced_checked_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Balanced_checked_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Balanced_noFixed_checked_plain_field_base_bits_124_1 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key},
  P3.Wire.decodeKey vkBytes = some k →
    P.keyChecksOneShardNoFixed Stark.Preset.balanced k true = true →
      ∃ sys,
        k.toSystem = some sys ∧
          (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
              P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
                P.verifyCompactSingleBytesWeakOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
            have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
            ∃ verifyM,
              P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N verifyM ∧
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
                                    P.verifyCompactSingleBytesWeakOf G (P3.Wire.encodeKey k) (output out.1).1
                                        (output out.1).2 =
                                      true) ∧
                                ¬P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleK k sys
                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (77 / 256) l
                                    (P3.Wire.compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                              P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                            [] ≤
                          ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Balanced_noFixed_checked_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Balanced_noFixed_checked_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Balanced_noFixed_checked_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_checked_plain_field_base_bits_124_1 : ∀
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
                                      ¬P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleU k sys T
                                          P.bounds (37 / 128) l out.1.1
                                          (P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k default).compactShape (output out.1.2).1
                                            (output out.1.2).2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_checked_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_checked_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_checked_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_noFixed_checked_plain_field_base_bits_124_1 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key},
  P3.Wire.decodeKey vkBytes = some k →
    P.keyChecksOneShardNoFixed Stark.Preset.ultraZk k true = true →
      ∃ sys,
        k.toSystem = some sys ∧
          (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
              P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
                P.verifyCompactSingleBytesWeakOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
            have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
            ∃ verifyM,
              P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N verifyM ∧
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
                                    P.verifyCompactSingleBytesWeakOf G (P3.Wire.encodeKey k) (output out.1).1
                                        (output out.1).2 =
                                      true) ∧
                                ¬P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleK k sys
                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (37 / 128) l
                                    (P3.Wire.compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                              P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                            [] ≤
                          ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_noFixed_checked_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_noFixed_checked_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1UltraZk_noFixed_checked_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Fast_checked_plain_field_base_bits_124_1 : ∀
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
                                      ¬P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleU k sys T
                                          P.bounds (79 / 256) l out.1.1
                                          (P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k default).compactShape (output out.1.2).1
                                            (output out.1.2).2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(NT + Q + (NT + N) + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Fast_checked_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Fast_checked_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Fast_checked_plain_field_base_bits_124_1

/--
info: @P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Fast_noFixed_checked_plain_field_base_bits_124_1 : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key},
  P3.Wire.decodeKey vkBytes = some k →
    P.keyChecksOneShardNoFixed Stark.Preset.fast k true = true →
      ∃ sys,
        k.toSystem = some sys ∧
          (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
              P.verifyCompactSingleBytesWeakOf G vkBytes claimsBytes compactBytes =
                P.verifyCompactSingleBytesWeakOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
            have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
            ∃ verifyM,
              P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckWeakOf G k sys a.claims a.proof) N verifyM ∧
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
                                    P.verifyCompactSingleBytesWeakOf G (P3.Wire.encodeKey k) (output out.1).1
                                        (output out.1).2 =
                                      true) ∧
                                ¬P3.VerifyBytesCompactSingleExtract.ExtractedFieldPlainBaseValidSingleK k sys
                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (79 / 256) l
                                    (P3.Wire.compactSingleOf k.compactShape (output out.1).1 (output out.1).2))
                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                              P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                            [] ≤
                          ↑(Q + N + W) / 2 ^ 124.1
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Fast_noFixed_checked_plain_field_base_bits_124_1

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Fast_noFixed_checked_plain_field_base_bits_124_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingleExtract.verifyCompactSingleBytesWeak_knowledge_ep1Fast_noFixed_checked_plain_field_base_bits_124_1

end Cryptix.CertiFRI.Audit128
