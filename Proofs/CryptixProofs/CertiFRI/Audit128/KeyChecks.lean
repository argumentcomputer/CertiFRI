import CryptixProofs.CertiFRI.P3.KeyChecksPinned
import CryptixProofs.CertiFRI.P3.KeyChecksOneShard
import CryptixProofs.CertiFRI.P3.KeyChecksImported

/-!
# Axiom pins and statement locks for the key checkers and the imported field theorems

Pins, with `#guard_msgs` on `#print axioms`, the axioms of the theorems about the key checkers of
`Cryptix/CertiFRI/P3/KeyChecks.lean` (`P3/KeyChecks.lean`), of the byte-level theorems restated over them
(`P3/KeyChecksPinned.lean`, `P3/KeyChecksOneShard.lean`, `P3/KeyChecksImported.lean`), and of the
imported-key theorems with balance in the field (`P3/VerifyBytesPinnedImportedField.lean`,
`P3/VerifyBytesUnpinnedImportedField.lean`), and locks, with `#guard_msgs` on `#check @`, the full
statement of each, so that a weaker statement fails the build.
-/

namespace Cryptix.CertiFRI.Audit128

/--
info: P3.KeyChecked.keyWith_eq : ∀ (k₀ : P3.Wire.Key) (d : P3.Digest),
  Stark.KeyChecks.keyWith k₀ d = P3.ByteLinkPinnedFixed.keyWith k₀ d
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.keyWith_eq

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.keyWith_eq' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.keyWith_eq

/--
info: @P3.KeyChecked.fixedTraceOk_eq : ∀ {D : Type} (sys : Stark.System P3.Goldilocks D)
  (T : Exec.Stark.FixedTrace P3.Goldilocks), Stark.KeyChecks.fixedTraceOk sys T = Exec.Stark.fixedTraceOk sys T
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.fixedTraceOk_eq

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.fixedTraceOk_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.fixedTraceOk_eq

/--
info: @P3.KeyChecked.oneShardBounds_eq : ∀ {D : Type} (sys : Stark.System P3.Goldilocks D) (B : Stark.BatchBounds),
  Stark.KeyChecks.oneShardBounds sys B = Exec.Stark.oneShardBounds sys B
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.oneShardBounds_eq

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.oneShardBounds_eq' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.oneShardBounds_eq

/--
info: @P3.KeyChecked.oneShardBalanceKeyOk_eq : ∀ {D : Type} (sys : Stark.System P3.Goldilocks D) (B : Stark.BatchBounds),
  Stark.Model.balanceKeyOk P3.Goldilocks.order (Stark.KeyChecks.oneShardBounds sys B) sys =
    Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order B sys
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.oneShardBalanceKeyOk_eq

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.oneShardBalanceKeyOk_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.oneShardBalanceKeyOk_eq

/--
info: @Stark.Preset.friOk_binary : ∀ {P : Stark.Profile},
  Stark.Preset.binary.friOk P = true →
    P.multiArity = false ∧
      P.fri.logBlowup = 2 ∧ 128 ≤ P.fri.numQueries ∧ P.fri.queryPowBits = 20 ∧ P.fri.commitPowBits ≤ 64
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Preset.friOk_binary

/--
info: 'Cryptix.CertiFRI.Stark.Preset.friOk_binary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Preset.friOk_binary

/--
info: @Stark.Preset.friOk_balanced : ∀ {P : Stark.Profile},
  Stark.Preset.balanced.friOk P = true → P.fri = FriParams.compact400KBBalanced
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Preset.friOk_balanced

/--
info: 'Cryptix.CertiFRI.Stark.Preset.friOk_balanced' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Preset.friOk_balanced

/--
info: @Stark.Preset.friOk_ultraZk : ∀ {P : Stark.Profile},
  Stark.Preset.ultraZk.friOk P = true → P.fri = FriParams.ultraCompact400KBZk
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Preset.friOk_ultraZk

/--
info: 'Cryptix.CertiFRI.Stark.Preset.friOk_ultraZk' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Preset.friOk_ultraZk

/--
info: @Stark.Preset.friOk_fast : ∀ {P : Stark.Profile}, Stark.Preset.fast.friOk P = true → P.fri = FriParams.compact400KBFast
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Preset.friOk_fast

/--
info: 'Cryptix.CertiFRI.Stark.Preset.friOk_fast' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Preset.friOk_fast

/--
info: @P3.KeyChecked.pinnedSysOk_spec : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {sys : Stark.System P3.Goldilocks P3.Digest} {balance plain : Bool},
  Stark.KeyChecks.pinnedSysOk P pre sys balance plain = true →
    pre.pinned = true ∧
      pre.friOk P = true ∧
        sys.admissible = true ∧
          Stark.Admissible.pinningOk P3.Goldilocks.order 3 pre.listBound P.bounds sys = true ∧
            Stark.Admissible.mainWidthOk sys = true ∧
              (balance = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true ∧ P.statementChecks = true) ∧
                (plain = true → Stark.Admissible.constraintsPlainOk sys = true)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.pinnedSysOk_spec

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.pinnedSysOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.pinnedSysOk_spec

/--
info: @P3.KeyChecked.oneShardSysOk_spec : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {sys : Stark.System P3.Goldilocks P3.Digest} {balance plain : Bool},
  Stark.KeyChecks.oneShardSysOk P pre sys balance plain = true →
    pre.friOk P = true ∧
      P.bounds.shards = 1 ∧
        sys.admissible = true ∧
          Stark.Admissible.numericOk P3.Goldilocks.order 3 pre.listBound P.bounds sys = true ∧
            (balance = true →
                Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true ∧ P.statementChecks = true) ∧
              (plain = true → Stark.Admissible.constraintsPlainOk sys = true)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.oneShardSysOk_spec

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.oneShardSysOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.oneShardSysOk_spec

/--
info: @P3.KeyChecked.keyChecksPinned_spec : ∀ {P : Stark.Profile} {pre : Stark.Preset} {k₀ : P3.Wire.Key}
  {T : Exec.Stark.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksPinned pre k₀ T balance plain = true →
    ∃ sys,
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys ∧
        k₀.wireOk = true ∧
          (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true ∧
            Exec.Stark.fixedTraceOk sys T = true ∧ Stark.KeyChecks.pinnedSysOk P pre sys balance plain = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinned_spec

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinned_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinned_spec

/--
info: @P3.KeyChecked.keyChecksPinnedImported_spec : ∀ {P : Stark.Profile} {pre : Stark.Preset} {vkBytes : ByteArray}
  {T : Exec.Stark.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksPinnedImported pre vkBytes T balance plain = true →
    ∃ k sys,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.toPinnedSystem = some sys ∧
          k.wireOk = true ∧
            k.check = true ∧
              Exec.Stark.fixedTraceOk sys T = true ∧
                k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] ∧
                  Stark.KeyChecks.pinnedSysOk P pre sys balance plain = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec

/--
info: @P3.KeyChecked.keyChecksPinnedNoFixed_spec : ∀ {P : Stark.Profile} {pre : Stark.Preset} {k : P3.Wire.Key}
  {balance plain : Bool},
  P.keyChecksPinnedNoFixed pre k balance plain = true →
    ∃ sys,
      k.toPinnedSystem = some sys ∧
        k.wireOk = true ∧
          k.check = true ∧
            sys.preprocessedIndices.all Option.isNone = true ∧
              Stark.KeyChecks.pinnedSysOk P pre sys balance plain = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedNoFixed_spec

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedNoFixed_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedNoFixed_spec

/--
info: @P3.KeyChecked.keyChecksOneShard_spec : ∀ {P : Stark.Profile} {pre : Stark.Preset} {k₀ : P3.Wire.Key}
  {T : Exec.Stark.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksOneShard pre k₀ T balance plain = true →
    ∃ sys,
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys ∧
        k₀.wireOk = true ∧
          (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true ∧
            Exec.Stark.fixedTraceOk sys T = true ∧ Stark.KeyChecks.oneShardSysOk P pre sys balance plain = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.keyChecksOneShard_spec

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.keyChecksOneShard_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.keyChecksOneShard_spec

/--
info: @P3.KeyChecked.keyChecksOneShardImported_spec : ∀ {P : Stark.Profile} {pre : Stark.Preset} {vkBytes : ByteArray}
  {T : Exec.Stark.FixedTrace P3.Goldilocks} {balance plain : Bool},
  P.keyChecksOneShardImported pre vkBytes T balance plain = true →
    ∃ k sys,
      P3.Wire.decodeKey vkBytes = some k ∧
        k.toSystem = some sys ∧
          k.wireOk = true ∧
            k.check = true ∧
              Exec.Stark.fixedTraceOk sys T = true ∧
                k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] ∧
                  Stark.KeyChecks.oneShardSysOk P pre sys balance plain = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.keyChecksOneShardImported_spec

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.keyChecksOneShardImported_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.keyChecksOneShardImported_spec

/--
info: @P3.KeyChecked.keyChecksOneShardNoFixed_spec : ∀ {P : Stark.Profile} {pre : Stark.Preset} {k : P3.Wire.Key}
  {plain : Bool},
  P.keyChecksOneShardNoFixed pre k plain = true →
    ∃ sys,
      k.toSystem = some sys ∧
        k.wireOk = true ∧
          k.check = true ∧
            sys.preprocessedIndices.all Option.isNone = true ∧
              Stark.KeyChecks.oneShardSysOk P pre sys false plain = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.keyChecksOneShardNoFixed_spec

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.keyChecksOneShardNoFixed_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.keyChecksOneShardNoFixed_spec

/--
info: @P3.KeyChecked.verifyBytesPinned_soundness_keyed_checked : ∀ {P : Stark.Profile} {pre : Stark.Preset} {k₀ : P3.Wire.Key}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinned pre k₀ T true false = true →
    ∃ sys,
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys ∧
        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
        have c := P.bounds.shards + 11;
        ∃ verifyM,
          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                  Oracle.OracleComp.prob
                      (fun out l =>
                        (∃ G,
                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest), List.dlookup x l = some y → G x = y) ∧
                              P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                true) ∧
                          ¬Exec.Stark.BatchStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                      (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                      [] ≤
                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_keyed_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_keyed_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_keyed_checked

/--
info: @P3.KeyChecked.verifyBytesPinned_knowledge_keyed_unique_checked : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {k₀ : P3.Wire.Key} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinned pre k₀ T true false = true →
    ∃ sys,
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys ∧
        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
        have c := P.bounds.shards + 11;
        ∃ verifyM,
          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                  Oracle.OracleComp.prob
                      (fun out l =>
                        (∃ G,
                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest), List.dlookup x l = some y → G x = y) ∧
                              P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                true) ∧
                          ¬P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds pre.theta l out.1.1
                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                      (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                      [] ≤
                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_knowledge_keyed_unique_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_knowledge_keyed_unique_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_knowledge_keyed_unique_checked

/--
info: @P3.KeyChecked.verifyBytesPinned_knowledgeField_keyed_unique_checked : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {k₀ : P3.Wire.Key} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinned pre k₀ T false false = true →
    ∃ sys,
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys ∧
        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
        have c := P.bounds.shards + 11;
        ∃ verifyM,
          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                  Oracle.OracleComp.prob
                      (fun out l =>
                        (∃ G,
                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest), List.dlookup x l = some y → G x = y) ∧
                              P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                true) ∧
                          ¬P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T P.bounds pre.theta l
                              out.1.1 (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                      (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                      [] ≤
                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_knowledgeField_keyed_unique_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_knowledgeField_keyed_unique_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_knowledgeField_keyed_unique_checked

/--
info: @P3.KeyChecked.verifyBytesPinned_knowledgeField_noFixed_plain_checked : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {k : P3.Wire.Key},
  P.keyChecksPinnedNoFixed pre k false true = true →
    ∃ sys,
      k.toPinnedSystem = some sys ∧
        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
        have c := P.bounds.shards + 11;
        ∃ verifyM,
          P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                  Oracle.OracleComp.prob
                      (fun out l =>
                        (∃ G,
                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest), List.dlookup x l = some y → G x = y) ∧
                              P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                  (output out.1).2.2 =
                                true) ∧
                          ¬Exec.Stark.FieldWitnessPlain P3.GoldilocksExt3.starkModel sys
                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble fun h p =>
                              Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                (P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys pre.theta l (output out.1).2.2
                                  h p))
                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                        P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                      [] ≤
                    ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                        (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_knowledgeField_noFixed_plain_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_knowledgeField_noFixed_plain_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_knowledgeField_noFixed_plain_checked

/--
info: @P3.KeyChecked.verifyBytesPinned_soundness_v6_569_keyed_plain_base_checked : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinned Stark.Preset.binary k₀ T true true = true →
    ∃ sys,
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys ∧
        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
        have c := P.bounds.shards + 11;
        ∃ verifyM,
          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                  Oracle.OracleComp.prob
                      (fun out l =>
                        (∃ G,
                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest), List.dlookup x l = some y → G x = y) ∧
                              P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                true) ∧
                          ¬Exec.Stark.BatchStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys T
                              P3.Goldilocks.toZMod P.bounds
                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                      (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                      [] ≤
                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_keyed_plain_base_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_keyed_plain_base_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_keyed_plain_base_checked

/--
info: @P3.KeyChecked.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_checked : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinned Stark.Preset.binary k₀ T false true = true →
    ∃ sys,
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys ∧
        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
        have c := P.bounds.shards + 11;
        ∃ verifyM,
          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                  Oracle.OracleComp.prob
                      (fun out l =>
                        (∃ G,
                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest), List.dlookup x l = some y → G x = y) ∧
                              P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                true) ∧
                          ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T
                              P3.Goldilocks.toZMod P.bounds
                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                      (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                      [] ≤
                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_checked

/--
info: @P3.KeyChecked.verifyBytesPinned_soundness_v6_569_imported_plain_base_checked : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinnedImported Stark.Preset.binary vkBytes T true true = true →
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
                  have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                  have c := P.bounds.shards + 11;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T) (NT + N) verifyM ∧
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
                                    ¬Exec.Stark.BatchStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys T
                                        P3.Goldilocks.toZMod P.bounds
                                        (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                                  fun p => (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                [] ≤
                              ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_imported_plain_base_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_imported_plain_base_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_imported_plain_base_checked

/--
info: @P3.KeyChecked.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_checked : ∀ {P : Stark.Profile} {k : P3.Wire.Key},
  P.keyChecksPinnedNoFixed Stark.Preset.binary k true true = true →
    ∃ sys,
      k.toPinnedSystem = some sys ∧
        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
        have c := P.bounds.shards + 11;
        ∃ verifyM,
          P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                  Oracle.OracleComp.prob
                      (fun out l =>
                        (∃ G,
                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest), List.dlookup x l = some y → G x = y) ∧
                              P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                  (output out.1).2.2 =
                                true) ∧
                          ¬Exec.Stark.BatchStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod P.bounds
                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                        P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                      [] ≤
                    ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                        (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_checked

/--
info: @P3.KeyChecked.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_checked : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key},
  P.keyChecksPinnedNoFixed Stark.Preset.binary k false true = true →
    ∃ sys,
      k.toPinnedSystem = some sys ∧
        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
        have c := P.bounds.shards + 11;
        ∃ verifyM,
          P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                  Oracle.OracleComp.prob
                      (fun out l =>
                        (∃ G,
                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest), List.dlookup x l = some y → G x = y) ∧
                              P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                  (output out.1).2.2 =
                                true) ∧
                          ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod P.bounds
                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                        P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                      [] ≤
                    ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                        (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_checked

/--
info: @P3.KeyChecked.verifyBytes_oneShard_soundness_keyed_checked : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {k₀ : P3.Wire.Key} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShard pre k₀ T true false = true →
    ∃ sys,
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys ∧
        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
        have c := P.bounds.shards + 11;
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
                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                              (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                      (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                      [] ≤
                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_soundness_keyed_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_soundness_keyed_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_soundness_keyed_checked

/--
info: @P3.KeyChecked.verifyBytes_oneShard_soundness_keyed_plain_field_checked : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {k₀ : P3.Wire.Key} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShard pre k₀ T false true = true →
    ∃ sys,
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys ∧
        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
        have c := P.bounds.shards + 11;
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
                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T P.bounds
                              (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                      (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                      [] ≤
                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 + 3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_soundness_keyed_plain_field_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_soundness_keyed_plain_field_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_soundness_keyed_plain_field_checked

/--
info: @P3.KeyChecked.verifyBytes_oneShard_knowledge_keyed_plain_field_checked : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {k₀ : P3.Wire.Key} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShard pre k₀ T false true = true →
    ∃ sys,
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys ∧
        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
        have c := P.bounds.shards + 11;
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
                    ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_knowledge_keyed_plain_field_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_knowledge_keyed_plain_field_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_knowledge_keyed_plain_field_checked

/--
info: @P3.KeyChecked.verifyBytes_oneShard_soundness_noFixed_plain_field_checked : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {k : P3.Wire.Key},
  P.keyChecksOneShardNoFixed pre k true = true →
    ∃ sys,
      k.toSystem = some sys ∧
        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
        have c := P.bounds.shards + 11;
        ∃ verifyM,
          P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                  Oracle.OracleComp.prob
                      (fun out l =>
                        (∃ G,
                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest), List.dlookup x l = some y → G x = y) ∧
                              P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                  (output out.1).2.2 =
                                true) ∧
                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                              (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                        P3.ByteLinkSoundness.batchOf (output a).2.2)
                      [] ≤
                    ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                        (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_soundness_noFixed_plain_field_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_soundness_noFixed_plain_field_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_soundness_noFixed_plain_field_checked

/--
info: @P3.KeyChecked.verifyBytes_oneShard_knowledge_noFixed_plain_field_checked : ∀ {P : Stark.Profile} {pre : Stark.Preset}
  {k : P3.Wire.Key},
  P.keyChecksOneShardNoFixed pre k true = true →
    ∃ sys,
      k.toSystem = some sys ∧
        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
        have c := P.bounds.shards + 11;
        ∃ verifyM,
          P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                  Oracle.OracleComp.prob
                      (fun out l =>
                        (∃ G,
                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest), List.dlookup x l = some y → G x = y) ∧
                              P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                  (output out.1).2.2 =
                                true) ∧
                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesK k sys
                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds pre.theta l
                              (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                        P3.ByteLinkSoundness.batchOf (output a).2.2)
                      [] ≤
                    ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                        (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                      1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_knowledge_noFixed_plain_field_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_knowledge_noFixed_plain_field_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_knowledge_noFixed_plain_field_checked

/--
info: @P3.KeyChecked.verifyBytesPinned_soundness_imported_plain_field_base_checked : ∀ {P : Stark.Profile}
  {pre : Stark.Preset} {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinnedImported pre vkBytes T false true = true →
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
                  have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                  have c := P.bounds.shards + 11;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T) (NT + N) verifyM ∧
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
                                (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                                  fun p => (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                [] ≤
                              ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_imported_plain_field_base_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_imported_plain_field_base_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_imported_plain_field_base_checked

/--
info: @P3.KeyChecked.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checked : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksPinnedImported Stark.Preset.binary vkBytes T false true = true →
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
                  have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T) (NT + N) verifyM ∧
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
                                P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checked

/--
info: @P3.KeyChecked.verifyBytes_oneShard_soundness_imported_plain_field_base_checked : ∀ {P : Stark.Profile}
  {pre : Stark.Preset} {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                  have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                  have c := P.bounds.shards + 11;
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
                              ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_soundness_imported_plain_field_base_checked

/--
info: 'Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_soundness_imported_plain_field_base_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.KeyChecked.verifyBytes_oneShard_soundness_imported_plain_field_base_checked

/--
info: @P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_field_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toPinnedSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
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
                                          have N :=
                                            P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                          have SQ :=
                                            P.bounds.shards *
                                              Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                          have c := P.bounds.shards + 11;
                                          ∃ verifyM,
                                            P3.ByteLink.ComputesByteVerifier
                                                (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T) (NT + N) verifyM ∧
                                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                              ↑(NT + Q + (NT + N))) /
                                                            2 ^ 256 +
                                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                            (↑(c * (NT + Q + (NT + N))) + 1) /
                                                          2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_field_base

/--
info: @P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toPinnedSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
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
                                          have N :=
                                            P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                          have SQ :=
                                            P.bounds.shards *
                                              Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                          ∃ verifyM,
                                            P3.ByteLink.ComputesByteVerifier
                                                (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T) (NT + N) verifyM ∧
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
                                                                  P3.GoldilocksExt3.starkModel sys T
                                                                  P3.Goldilocks.toZMod P.bounds
                                                                  (P3.ByteLinkPinned.pinnedBatchOf
                                                                        (output out.1.2).2.2).batch.preamble)
                                                          (P3.ByteLink.byteExperiment verifyM
                                                            (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                            (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                          [] ≤
                                                        P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight

/--
info: @P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toPinnedSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.fri = FriParams.compact400KBBalanced →
                sys.admissible = true →
                  Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                    Stark.Admissible.mainWidthOk sys = true →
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
                                    P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
                                      P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                        proofBytes) ∧
                                  have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T)
                                        (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                        P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1.2).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                      ↑(NT + Q + (NT + N))) /
                                                    2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                    (↑(c * (NT + Q + (NT + N))) + 1) /
                                                  2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1Balanced_imported_plain_field_base

/--
info: @P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toPinnedSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.fri = FriParams.ultraCompact400KBZk →
                sys.admissible = true →
                  Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                    Stark.Admissible.mainWidthOk sys = true →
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
                                    P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
                                      P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                        proofBytes) ∧
                                  have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T)
                                        (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                        P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1.2).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                      ↑(NT + Q + (NT + N))) /
                                                    2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                    (↑(c * (NT + Q + (NT + N))) + 1) /
                                                  2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base : ∀ {P : Stark.Profile}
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
                                          have SQ :=
                                            P.bounds.shards *
                                              Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                          have c := P.bounds.shards + 11;
                                          ∃ verifyM,
                                            P3.ByteLink.ComputesByteVerifier
                                                (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k sys T) (NT + N)
                                                verifyM ∧
                                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                                (P3.ByteLinkSoundness.batchOf
                                                                    (output out.1.2).2.2).preamble)
                                                        (P3.ByteLink.byteExperiment verifyM
                                                          (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                          (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                              ↑(NT + Q + (NT + N))) /
                                                            2 ^ 256 +
                                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                            (↑(c * (NT + Q + (NT + N))) + 1) /
                                                          2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_field_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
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
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                        P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                        (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                      ↑(NT + Q + (NT + N))) /
                                                    2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                    (↑(c * (NT + Q + (NT + N))) + 1) /
                                                  2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_field_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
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
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                        P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                        (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                      ↑(NT + Q + (NT + N))) /
                                                    2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                    (↑(c * (NT + Q + (NT + N))) + 1) /
                                                  2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_ep1Fast_imported_plain_field_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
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
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                        P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                        (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                      ↑(NT + Q + (NT + N))) /
                                                    2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                    (↑(c * (NT + Q + (NT + N))) + 1) /
                                                  2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_ep1Fast_imported_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_ep1Fast_imported_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_ep1Fast_imported_plain_field_base

end Cryptix.CertiFRI.Audit128
