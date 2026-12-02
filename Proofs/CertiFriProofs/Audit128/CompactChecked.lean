import CertiFriProofs.P3.KeyChecksCompactSingle
import CertiFriProofs.P3.KeyCanonical

/-!
# Pins and locks for the checked compact single-proof theorems and key-decoder canonicity

Pins the axioms (`#print axioms`) and locks the statements (`#check @`) of
`verifyCompactSingleBytes_soundness_<preset>_imported_plain_field_base[_tight]`
(`P3/VerifyBytesCompactSingleImportedField.lean`), of their checked forms and those for keys
without fixed traces (`P3/KeyChecksCompactSingle.lean`), and of the canonicity of the key decoders
`decodeKey` and `decodeZkKey` (`P3/KeyCanonical.lean`): an accepted key encoding is the encoding
of the decoded key, so the decoders are injective on the bytes they accept.
-/

namespace CertiFri.Audit128

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_field_base : ∀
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
                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                                    P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                                      P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyCompactSingleBytesOf G
                                                            (P3.Wire.encodeKey
                                                              (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2 =
                                                          true) ∧
                                                    ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                        P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                        (P3.Wire.compactSingleOf
                                                            (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                            (output out.1.2).1 (output out.1.2).2).preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                  (p.1,
                                                    P3.Wire.compactSingleOf
                                                      (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                      (output p.2).1 (output p.2).2))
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
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_field_base

/--
info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_field_base

/--
info: @P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShardImported Stark.Preset.balanced vkBytes T false true = true →
    ∀ (s₀ : P3.Digest),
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
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T)
                          (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base

/--
info: 'CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base

/--
info: @P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key},
  P3.Wire.decodeKey vkBytes = some k →
    P.keyChecksOneShardNoFixed Stark.Preset.balanced k true = true →
      ∀ (s₀ : P3.Digest),
        ∃ sys,
          k.toSystem = some sys ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                  P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
              have c := P.bounds.shards + 11;
              ∃ verifyM,
                P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                          ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                              (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                            1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base

/--
info: 'CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_field_base_tight : ∀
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
                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                                    P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                                      P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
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
                                                              (P3.Wire.encodeKey
                                                                (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                              (output out.1.2).1 (output out.1.2).2 =
                                                            true) ∧
                                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                          P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                          P.bounds
                                                          (P3.Wire.compactSingleOf
                                                              (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                                  (P3.ByteLink.byteExperiment verifyM
                                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                    (p.1,
                                                      P3.Wire.compactSingleOf
                                                        (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                        (output p.2).1 (output p.2).2))
                                                  [] ≤
                                                P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_field_base_tight

/--
info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_field_base_tight

/--
info: @P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_tight : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShardImported Stark.Preset.balanced vkBytes T false true = true →
    ∀ (s₀ : P3.Digest),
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
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T)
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
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_tight

/--
info: 'CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_tight

/--
info: @P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_tight : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key},
  P3.Wire.decodeKey vkBytes = some k →
    P.keyChecksOneShardNoFixed Stark.Preset.balanced k true = true →
      ∀ (s₀ : P3.Digest),
        ∃ sys,
          k.toSystem = some sys ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                  P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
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
                                      (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                          (output out.1).2).preamble)
                              (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                              [] ≤
                            P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_tight

/--
info: 'CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_field_base : ∀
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
                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                                    P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                                      P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyCompactSingleBytesOf G
                                                            (P3.Wire.encodeKey
                                                              (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2 =
                                                          true) ∧
                                                    ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                        P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                        (P3.Wire.compactSingleOf
                                                            (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                            (output out.1.2).1 (output out.1.2).2).preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                  (p.1,
                                                    P3.Wire.compactSingleOf
                                                      (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                      (output p.2).1 (output p.2).2))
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
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_field_base

/--
info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_field_base

/--
info: @P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShardImported Stark.Preset.ultraZk vkBytes T false true = true →
    ∀ (s₀ : P3.Digest),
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
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T)
                          (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base

/--
info: 'CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base

/--
info: @P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key},
  P3.Wire.decodeKey vkBytes = some k →
    P.keyChecksOneShardNoFixed Stark.Preset.ultraZk k true = true →
      ∀ (s₀ : P3.Digest),
        ∃ sys,
          k.toSystem = some sys ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                  P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
              have c := P.bounds.shards + 11;
              ∃ verifyM,
                P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                          ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                              (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                            1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base

/--
info: 'CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_field_base_tight : ∀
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
                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                                    P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                                      P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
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
                                                              (P3.Wire.encodeKey
                                                                (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                              (output out.1.2).1 (output out.1.2).2 =
                                                            true) ∧
                                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                          P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                          P.bounds
                                                          (P3.Wire.compactSingleOf
                                                              (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                                  (P3.ByteLink.byteExperiment verifyM
                                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                    (p.1,
                                                      P3.Wire.compactSingleOf
                                                        (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                        (output p.2).1 (output p.2).2))
                                                  [] ≤
                                                P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_field_base_tight

/--
info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_field_base_tight

/--
info: @P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_tight : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShardImported Stark.Preset.ultraZk vkBytes T false true = true →
    ∀ (s₀ : P3.Digest),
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
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T)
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
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_tight

/--
info: 'CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_tight

/--
info: @P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_tight : ∀
  {P : Stark.Profile} {vkBytes : ByteArray} {k : P3.Wire.Key},
  P3.Wire.decodeKey vkBytes = some k →
    P.keyChecksOneShardNoFixed Stark.Preset.ultraZk k true = true →
      ∀ (s₀ : P3.Digest),
        ∃ sys,
          k.toSystem = some sys ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                  P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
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
                                      (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                          (output out.1).2).preamble)
                              (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                              [] ≤
                            P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_tight

/--
info: 'CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_field_base : ∀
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
                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                                    P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                                      P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyCompactSingleBytesOf G
                                                            (P3.Wire.encodeKey
                                                              (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2 =
                                                          true) ∧
                                                    ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                        P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                        (P3.Wire.compactSingleOf
                                                            (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                            (output out.1.2).1 (output out.1.2).2).preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                  (p.1,
                                                    P3.Wire.compactSingleOf
                                                      (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                      (output p.2).1 (output p.2).2))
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
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_field_base

/--
info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_field_base

/--
info: @P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShardImported Stark.Preset.fast vkBytes T false true = true →
    ∀ (s₀ : P3.Digest),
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
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T)
                          (NT + N) verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base

/--
info: 'CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base

/--
info: @P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key},
  P3.Wire.decodeKey vkBytes = some k →
    P.keyChecksOneShardNoFixed Stark.Preset.fast k true = true →
      ∀ (s₀ : P3.Digest),
        ∃ sys,
          k.toSystem = some sys ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                  P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
              have c := P.bounds.shards + 11;
              ∃ verifyM,
                P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                          ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                              (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                            1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base

/--
info: 'CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_field_base_tight : ∀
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
                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                                    P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                                      P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q W : ℕ),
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
                                                              (P3.Wire.encodeKey
                                                                (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                              (output out.1.2).1 (output out.1.2).2 =
                                                            true) ∧
                                                      ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                          P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                          P.bounds
                                                          (P3.Wire.compactSingleOf
                                                              (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                                  (P3.ByteLink.byteExperiment verifyM
                                                    (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                    (p.1,
                                                      P3.Wire.compactSingleOf
                                                        (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                        (output p.2).1 (output p.2).2))
                                                  [] ≤
                                                P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_field_base_tight

/--
info: 'CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_field_base_tight

/--
info: @P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_tight : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.keyChecksOneShardImported Stark.Preset.fast vkBytes T false true = true →
    ∀ (s₀ : P3.Digest),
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
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T)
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
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_tight

/--
info: 'CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_tight

/--
info: @P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_tight : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key},
  P3.Wire.decodeKey vkBytes = some k →
    P.keyChecksOneShardNoFixed Stark.Preset.fast k true = true →
      ∀ (s₀ : P3.Digest),
        ∃ sys,
          k.toSystem = some sys ∧
            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                  P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes compactBytes) ∧
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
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
                                      (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                          (output out.1).2).preamble)
                              (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                              [] ≤
                            P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_tight

/--
info: 'CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_tight

/--
info: @P3.Wire.encodeKey_of_decodeKey : ∀ {b : ByteArray} {k : P3.Wire.Key},
  P3.Wire.decodeKey b = some k → P3.Wire.encodeKey k = b
-/
#guard_msgs in
#check @CertiFri.P3.Wire.encodeKey_of_decodeKey

/--
info: 'CertiFri.P3.Wire.encodeKey_of_decodeKey' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.Wire.encodeKey_of_decodeKey

/--
info: @P3.Wire.decodeKey_injective : ∀ {a b : ByteArray} {k : P3.Wire.Key},
  P3.Wire.decodeKey a = some k → P3.Wire.decodeKey b = some k → a = b
-/
#guard_msgs in
#check @CertiFri.P3.Wire.decodeKey_injective

/--
info: 'CertiFri.P3.Wire.decodeKey_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.Wire.decodeKey_injective

/--
info: @P3.Wire.encodeZkKey_of_decodeZkKey : ∀ {b : ByteArray} {k : P3.Wire.ZkKey},
  P3.Wire.decodeZkKey b = some k → P3.Wire.encodeZkKey k = b
-/
#guard_msgs in
#check @CertiFri.P3.Wire.encodeZkKey_of_decodeZkKey

/--
info: 'CertiFri.P3.Wire.encodeZkKey_of_decodeZkKey' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.Wire.encodeZkKey_of_decodeZkKey

/--
info: @P3.Wire.decodeZkKey_injective : ∀ {a b : ByteArray} {k : P3.Wire.ZkKey},
  P3.Wire.decodeZkKey a = some k → P3.Wire.decodeZkKey b = some k → a = b
-/
#guard_msgs in
#check @CertiFri.P3.Wire.decodeZkKey_injective

/--
info: 'CertiFri.P3.Wire.decodeZkKey_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.Wire.decodeZkKey_injective

/--
info: @P3.Wire.encodeKey_of_run : ∀ {b : ByteArray} {k : P3.Wire.Key}, P3.Wire.key.run b = some k → P3.Wire.encodeKey k = b
-/
#guard_msgs in
#check @CertiFri.P3.Wire.encodeKey_of_run

/--
info: 'CertiFri.P3.Wire.encodeKey_of_run' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.Wire.encodeKey_of_run

/--
info: @P3.Wire.encodeZkKey_of_run : ∀ {b : ByteArray} {k : P3.Wire.ZkKey},
  P3.Wire.zkKey.run b = some k → P3.Wire.encodeZkKey k = b
-/
#guard_msgs in
#check @CertiFri.P3.Wire.encodeZkKey_of_run

/--
info: 'CertiFri.P3.Wire.encodeZkKey_of_run' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiFri.P3.Wire.encodeZkKey_of_run

end CertiFri.Audit128
