import CryptixProofs.CertiFRI.P3.ByteLinkPinned
import CryptixProofs.CertiFRI.P3.PinnedKeyCoverage
import CryptixProofs.CertiFRI.P3.UnpinnedMultiFast
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseImported
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseNoFixed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractBinField
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMultiField
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMulti
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedChecked
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedField
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedPlain
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixedField
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixedPlain
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedSound
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedSoundSq
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedTight
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtract
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractMultiFast
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractMulti
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractNoFixed
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractPlain
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedKeyedField
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiField
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiSound
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedNoFixed
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedSound

/-!
# Statement locks for the byte-level theorems

Locks, with `#guard_msgs` on `#check @`, the full statement of every byte-level soundness and
knowledge theorem of `Profile.verifyBytes` and `Profile.verifyBytesPinned` whose axioms the other
files of `Audit128/` pin, and of the coverage lemmas `Key.pinned_cases` and `Key.unpinned_cases`.
An axiom pin passes for any statement; a lock fails the build when a statement changes, for
example when a hypothesis is added or the conclusion is weakened.
-/

namespace Cryptix.CertiFRI.Audit128

/--
info: @P3.ByteLinkPinned.verifyBytesPinned_soundness_v6_569 : ∀ {P : Stark.Profile} {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      P.multiArity = false →
        P.fri.logBlowup = 2 →
          128 ≤ P.fri.numQueries →
            P.fri.queryPowBits = 20 →
              sys.admissible = true →
                Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                  Stark.Admissible.mainWidthOk sys = true →
                    ∀ {s₀ : P3.Digest} {fslots slots width N : ℕ} {Q' : ℕ → ℕ} {ε : ℕ → ℝ},
                      32 ≤ fslots →
                        P.fri.numQueries + 1 ≤ slots →
                          P.fri.commitPowBits ≤ width →
                            P.fri.queryPowBits ≤ width →
                              32 ≤ width →
                                (∀ (Q : ℕ), 0 ≤ ε Q) →
                                  P3.ByteLinkPinned.ByteLinkObligationPinned P key sys s₀ fslots slots width N Q' ε
                                      (569 / 1024) →
                                    ∃ verifyM,
                                      P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N
                                          verifyM ∧
                                        ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                          adv.QueryBound Q →
                                            6 *
                                                  (Q' Q +
                                                    P.bounds.shards *
                                                      Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) ≤
                                                2 ^ 128 →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesPinnedOf G vkBytes (output out.1).1
                                                                (output out.1).2.1 (output out.1).2.2 =
                                                              true) ∧
                                                        ∀
                                                          (l' :
                                                            Oracle.Log
                                                              (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3
                                                                P3.Digest P3.Fp3Model fslots slots width))
                                                          (f :
                                                            (x :
                                                                Oracle.SpongeQuery
                                                                  (Exec.Stark.SpongeStarkMsg P3.Goldilocks
                                                                    P3.GoldilocksExt3 P3.Digest)
                                                                  P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                              Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3
                                                                P3.Digest P3.Fp3Model fslots slots width x),
                                                          Exec.Stark.BatchViolatesPinnedJ s₀
                                                            P3.GoldilocksExt3.starkModel sys (569 / 1024) l' f
                                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                                    (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                      P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                                    [] ≤
                                                  ↑(Q' Q +
                                                          P.bounds.shards *
                                                            Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds
                                                              32) /
                                                      2 ^ 128 +
                                                    ε Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.ByteLinkPinned.verifyBytesPinned_soundness_v6_569

/--
info: @P3.PinnedKeyCoverage.Key.pinned_cases : ∀ {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.check = true →
    k.toPinnedSystem = some sys →
      sys.preprocessedIndices.all Option.isNone = true ∨
        ∃ d,
          k.preprocessedCommit = some #[d] ∧
            P3.ByteLinkPinnedFixed.keyWith k d = k ∧
              (P3.ByteLinkPinnedFixed.keyWith k default).check = true ∧
                ∀ (d' : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k d').toPinnedSystem = some (sys.withFixedCommit d')
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.PinnedKeyCoverage.Key.pinned_cases

/--
info: @P3.UnpinnedWalk.verifyBytes_oneShard_soundness_v6_569_sq : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      P.multiArity = false →
        P.fri.logBlowup = 2 →
          128 ≤ P.fri.numQueries →
            P.fri.queryPowBits = 20 →
              P.fri.commitPowBits ≤ 64 →
                sys.admissible = true →
                  Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                    P.bounds.shards = 1 →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have c := P.bounds.shards + 11;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have fslots := max 32 (Exec.Stark.fslotsBound sys 3);
                        have slots := max P.fri.numQueries sys.fri.numQueries + 1;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
                            ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              adv.QueryBound Q →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1
                                                  (output out.1).2.2 =
                                                true) ∧
                                          ∀ (l' : Oracle.Log (P3.ByteLinkSoundness.IAns fslots slots 64))
                                            (f :
                                              (x :
                                                  Oracle.SpongeQuery
                                                    (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3
                                                      P3.Digest)
                                                    P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                P3.ByteLinkSoundness.IAns fslots slots 64 x),
                                            Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀
                                              P3.GoldilocksExt3.starkModel sys (569 / 1024) l' f
                                              (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                      (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                        P3.ByteLinkSoundness.batchOf (output a).2.2)
                                      [] ≤
                                    ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      ((↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_oneShard_soundness_v6_569_sq

/--
info: @P3.UnpinnedWalk.verifyBytes_soundness_ep1Balanced_sq : ∀ {P : Stark.Profile} {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.compact400KBBalanced →
        sys.admissible = true →
          Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
            ∀ (s₀ : P3.Digest),
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
              have c := P.bounds.shards + 11;
              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
              have fslots := max 32 (Exec.Stark.fslotsBound sys 3);
              have slots := sys.fri.numQueries + 1;
              ∃ verifyM,
                P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
                  ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                    adv.QueryBound Q →
                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                        Oracle.OracleComp.prob
                            (fun out l =>
                              (∃ G,
                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                      true) ∧
                                ∀ (l' : Oracle.Log (P3.ByteLinkSoundness.IAns fslots slots 64))
                                  (f :
                                    (x :
                                        Oracle.SpongeQuery
                                          (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                                          P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                      P3.ByteLinkSoundness.IAns fslots slots 64 x),
                                  Exec.Stark.BatchViolatesTensorPrunedSpongeJ s₀ P3.GoldilocksExt3.starkModel sys
                                    (77 / 256) l' f (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                            (P3.ByteLink.byteExperiment verifyM adv fun a =>
                              P3.ByteLinkSoundness.batchOf (output a).2.2)
                            [] ≤
                          ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                            ((↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                              1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_soundness_ep1Balanced_sq

/--
info: @P3.UnpinnedWalk.verifyBytes_soundness_ep1UltraZk_sq : ∀ {P : Stark.Profile} {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.ultraCompact400KBZk →
        sys.admissible = true →
          Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
            ∀ (s₀ : P3.Digest),
              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
              have c := P.bounds.shards + 11;
              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
              have fslots := max 32 (Exec.Stark.fslotsBound sys 3);
              have slots := sys.fri.numQueries + 1;
              ∃ verifyM,
                P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
                  ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                    adv.QueryBound Q →
                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                        Oracle.OracleComp.prob
                            (fun out l =>
                              (∃ G,
                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                      List.dlookup x l = some y → G x = y) ∧
                                    P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1 (output out.1).2.2 =
                                      true) ∧
                                ∀ (l' : Oracle.Log (P3.ByteLinkSoundness.IAns fslots slots 64))
                                  (f :
                                    (x :
                                        Oracle.SpongeQuery
                                          (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                                          P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                      P3.ByteLinkSoundness.IAns fslots slots 64 x),
                                  Exec.Stark.BatchViolatesTensorPrunedSpongeJ s₀ P3.GoldilocksExt3.starkModel sys
                                    (37 / 128) l' f (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                            (P3.ByteLink.byteExperiment verifyM adv fun a =>
                              P3.ByteLinkSoundness.batchOf (output a).2.2)
                            [] ≤
                          ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                            ((↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                              1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_soundness_ep1UltraZk_sq

/--
info: @P3.UnpinnedWalk.verifyBytes_soundness_v6_569_sq : ∀ {P : Stark.Profile} {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      P.multiArity = false →
        P.fri.logBlowup = 2 →
          128 ≤ P.fri.numQueries →
            P.fri.queryPowBits = 20 →
              P.fri.commitPowBits ≤ 64 →
                sys.admissible = true →
                  Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have c := P.bounds.shards + 11;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have fslots := max 32 (Exec.Stark.fslotsBound sys 3);
                      have slots := max P.fri.numQueries sys.fri.numQueries + 1;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            adv.QueryBound Q →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1
                                                (output out.1).2.2 =
                                              true) ∧
                                        ∀ (l' : Oracle.Log (P3.ByteLinkSoundness.IAns fslots slots 64))
                                          (f :
                                            (x :
                                                Oracle.SpongeQuery
                                                  (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                                                  P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                              P3.ByteLinkSoundness.IAns fslots slots 64 x),
                                          Exec.Stark.BatchViolatesTensorPrunedSpongeJ s₀ P3.GoldilocksExt3.starkModel
                                            sys (569 / 1024) l' f (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                      P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    ((↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.UnpinnedWalk.verifyBytes_soundness_v6_569_sq

/--
info: @P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                                      (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys T P.bounds
                                                  (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble
                                                  (P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (569 / 1024) l
                                                    out.1.1 (output out.1.2).2.2))
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked

/--
info: @P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                                      (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T
                                                  P.bounds (569 / 1024) l out.1.1
                                                  (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Exec.Stark.StatementWitness P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble
                                              (P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l out.1.1
                                                (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds (77 / 256)
                                              l out.1.1 (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Exec.Stark.StatementWitness P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble
                                              (P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l out.1.1
                                                (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds (37 / 128)
                                              l out.1.1 (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys T P.bounds
                                          (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble
                                          (P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (77 / 256) l out.1.1
                                            (output out.1.2).2.2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T P.bounds
                                          (77 / 256) l out.1.1 (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys T P.bounds
                                          (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble
                                          (P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (37 / 128) l out.1.1
                                            (output out.1.2).2.2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked

/--
info: @P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T P.bounds
                                          (37 / 128) l out.1.1 (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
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
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2.1 (output out.1).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                          (P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys (77 / 256) l
                                            (output out.1).2.2))
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    Stark.Admissible.constraintsPlainOk sys = true →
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
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.FieldWitnessPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                            fun h p =>
                                            Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                              (P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys (77 / 256) l
                                                (output out.1).2.2 h p))
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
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
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2.1 (output out.1).2.2 =
                                            true) ∧
                                      ¬P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField k sys P.bounds
                                          (77 / 256) l (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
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
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2.1 (output out.1).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                          (P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys (37 / 128) l
                                            (output out.1).2.2))
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    Stark.Admissible.constraintsPlainOk sys = true →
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
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.FieldWitnessPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                            fun h p =>
                                            Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                              (P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys (37 / 128) l
                                                (output out.1).2.2 h p))
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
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
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2.1 (output out.1).2.2 =
                                            true) ∧
                                      ¬P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField k sys P.bounds
                                          (37 / 128) l (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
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
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                      (output out.1).2.1 (output out.1).2.2 =
                                                    true) ∧
                                              ¬Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys
                                                  (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                  (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                                  (P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys (569 / 1024)
                                                    l (output out.1).2.2))
                                          (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                            P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                          [] ≤
                                        ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            Stark.Admissible.constraintsPlainOk sys = true →
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                    verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬Exec.Stark.FieldWitnessPlain P3.GoldilocksExt3.starkModel sys
                                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble
                                                    fun h p =>
                                                    Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                      (P3.VerifyBytesPinnedExtractNoFixed.extractBytesKey k sys
                                                        (569 / 1024) l (output out.1).2.2 h p))
                                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                              P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain

/--
info: @P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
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
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                      (output out.1).2.1 (output out.1).2.2 =
                                                    true) ∧
                                              ¬P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField k sys
                                                  P.bounds (569 / 1024) l
                                                  (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                          (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                            P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                          [] ≤
                                        ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixed.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique

/--
info: @P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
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
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                      (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (P3.Wire.encodeKey
                                                            (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.StatementWitness P3.GoldilocksExt3.starkModel sys T
                                                      P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1.2).2.2).batch.preamble
                                                      (P3.VerifyBytesPinnedExtract.extractBytes k₀ sys (569 / 1024) l
                                                        out.1.1 (output out.1.2).2.2))
                                              (P3.ByteLink.byteExperiment verifyM
                                                (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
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
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked

/--
info: @P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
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
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                      (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (P3.Wire.encodeKey
                                                            (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T P.bounds
                                                      (569 / 1024) l out.1.1
                                                      (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                              (P3.ByteLink.byteExperiment verifyM
                                                (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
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
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique

/--
info: @P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base : ∀ {P : Stark.Profile}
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
                                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                P.bounds.shards *
                                                  Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                              have c := P.bounds.shards + 11;
                                              ∃ verifyM,
                                                P3.ByteLink.ComputesByteVerifier
                                                    (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T) (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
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
                                                                ¬Exec.Stark.BatchStatementHoldsPlainBase
                                                                    P3.GoldilocksExt3.starkModel sys T
                                                                    P3.Goldilocks.toZMod P.bounds
                                                                    (P3.ByteLinkPinned.pinnedBatchOf
                                                                          (output out.1.2).2.2).batch.preamble)
                                                            (P3.ByteLink.byteExperiment verifyM
                                                              (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                                                              fun p =>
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
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base

/--
info: @P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base_tight : ∀ {P : Stark.Profile}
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
                                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                P.bounds.shards *
                                                  Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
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
                                                                            (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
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
                                                                (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                              [] ≤
                                                            P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_v6_569_imported_plain_base_tight

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.WireOk →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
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
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                      (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (P3.Wire.encodeKey
                                                            (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.BatchStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                      P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1.2).2.2).batch.preamble)
                                              (P3.ByteLink.byteExperiment verifyM
                                                (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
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
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_base : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.WireOk →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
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
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                      (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (P3.Wire.encodeKey
                                                            (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.BatchStatementHoldsBase P3.GoldilocksExt3.starkModel sys T
                                                      P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1.2).2.2).batch.preamble)
                                              (P3.ByteLink.byteExperiment verifyM
                                                (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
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
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_base

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_base_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.WireOk →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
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
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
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
                                                    ¬Exec.Stark.BatchStatementHoldsBase P3.GoldilocksExt3.starkModel sys
                                                        T P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1.2).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_base_tight

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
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
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                      (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (P3.Wire.encodeKey
                                                            (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.BatchStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                      P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1.2).2.2).batch.preamble)
                                              (P3.ByteLink.byteExperiment verifyM
                                                (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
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
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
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
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                      (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G
                                                          (P3.Wire.encodeKey
                                                            (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.BatchStatementHoldsBase P3.GoldilocksExt3.starkModel sys T
                                                      P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1.2).2.2).batch.preamble)
                                              (P3.ByteLink.byteExperiment verifyM
                                                (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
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
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_base

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_base_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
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
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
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
                                                    ¬Exec.Stark.BatchStatementHoldsBase P3.GoldilocksExt3.starkModel sys
                                                        T P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1.2).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_base_tight

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                                      (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬Exec.Stark.BatchStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                                  P.bounds
                                                  (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                                      (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                                  T P.bounds
                                                  (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field_base

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field_base_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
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
                                                ¬Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel
                                                    sys T P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf
                                                          (output out.1.2).2.2).batch.preamble)
                                            (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                            [] ≤
                                          P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked_field_base_tight

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.WireOk →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                                      (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬Exec.Stark.BatchStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                                  P.bounds
                                                  (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.WireOk →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                                      (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                                  T P.bounds
                                                  (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field_base

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field_base_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.WireOk →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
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
                                                ¬Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel
                                                    sys T P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf
                                                          (output out.1.2).2.2).batch.preamble)
                                            (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                            [] ≤
                                          P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_field_base_tight

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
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
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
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
                                                              (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.BatchStatementHoldsPlain P3.GoldilocksExt3.starkModel
                                                        sys T P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1.2).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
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
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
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
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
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
                                                              (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.BatchStatementHoldsPlainBase
                                                        P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1.2).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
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
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_base

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_base_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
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
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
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
                                                P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_base_tight

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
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
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                ¬Exec.Stark.BatchStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel
                                                    sys T P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf
                                                          (output out.1.2).2.2).batch.preamble)
                                            (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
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
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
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
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                ¬Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                    P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf
                                                          (output out.1.2).2.2).batch.preamble)
                                            (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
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
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base

/--
info: @P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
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
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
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
                                                          (P3.Wire.encodeKey
                                                            (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                      P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1.2).2.2).batch.preamble)
                                              (P3.ByteLink.byteExperiment verifyM
                                                (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                              [] ≤
                                            P3.TightBound.tightBound P.bounds.shards NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight

/--
info: @P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Exec.Stark.BatchStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked

/--
info: @P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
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
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Exec.Stark.BatchStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                      verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                          (output out.1).2.1 (output out.1).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.BatchStatementHolds P3.GoldilocksExt3.starkModel sys
                                                      (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1).2.2).batch.preamble)
                                              (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_base : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                      verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                          (output out.1).2.1 (output out.1).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.BatchStatementHoldsBase P3.GoldilocksExt3.starkModel sys
                                                      (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1).2.2).batch.preamble)
                                              (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_base

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_base_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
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
                                                    ¬Exec.Stark.BatchStatementHoldsBase P3.GoldilocksExt3.starkModel sys
                                                        (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                  P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                                [] ≤
                                              P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_base_tight

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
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
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                      (output out.1).2.1 (output out.1).2.2 =
                                                    true) ∧
                                              ¬Exec.Stark.BatchStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                                  (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                  (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                                          (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                            P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                          [] ≤
                                        ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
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
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                      (output out.1).2.1 (output out.1).2.2 =
                                                    true) ∧
                                              ¬Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                                  (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                  (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                                          (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                            P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                          [] ≤
                                        ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field_base

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field_base_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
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
                                                ¬Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel
                                                    sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                              P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                            [] ≤
                                          P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_field_base_tight

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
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
                                                        P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                            (output out.1).2.1 (output out.1).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.BatchStatementHoldsPlain P3.GoldilocksExt3.starkModel
                                                        sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                  P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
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
                                                        P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                            (output out.1).2.1 (output out.1).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.BatchStatementHoldsPlainBase
                                                        P3.GoldilocksExt3.starkModel sys
                                                        (P3.VerifyBytesPinnedNoFixed.emptyTrace sys)
                                                        P3.Goldilocks.toZMod P.bounds
                                                        (P3.ByteLinkPinned.pinnedBatchOf
                                                              (output out.1).2.2).batch.preamble)
                                                (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                  P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_base

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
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
                                                      ¬Exec.Stark.BatchStatementHoldsPlainBase
                                                          P3.GoldilocksExt3.starkModel sys
                                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys)
                                                          P3.Goldilocks.toZMod P.bounds
                                                          (P3.ByteLinkPinned.pinnedBatchOf
                                                                (output out.1).2.2).batch.preamble)
                                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k))
                                                    fun a => P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                                  [] ≤
                                                P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_base_tight

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                    verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬Exec.Stark.BatchStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel
                                                    sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                              P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                    verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                    P.bounds
                                                    (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                              P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base

/--
info: @P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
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
                                                      P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                          (output out.1).2.1 (output out.1).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.BatchStatementHoldsFieldPlainBase
                                                      P3.GoldilocksExt3.starkModel sys
                                                      (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                      P.bounds
                                                      (P3.ByteLinkPinned.pinnedBatchOf
                                                            (output out.1).2.2).batch.preamble)
                                              (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                              [] ≤
                                            P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight

/--
info: @P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_final : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      P.multiArity = false →
        P.fri.logBlowup = 2 →
          128 ≤ P.fri.numQueries →
            P.fri.queryPowBits = 20 →
              P.fri.commitPowBits ≤ 64 →
                sys.admissible = true →
                  Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                    Stark.Admissible.mainWidthOk sys = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have c := P.bounds.shards + 11;
                        have slots := max P.fri.numQueries sys.fri.numQueries + 1;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
                            ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              adv.QueryBound Q →
                                6 *
                                      (c * (Q + N) +
                                        P.bounds.shards *
                                          Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) ≤
                                    2 ^ 128 →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G vkBytes (output out.1).1 (output out.1).2.1
                                                    (output out.1).2.2 =
                                                  true) ∧
                                            ∀
                                              (l' :
                                                Oracle.Log
                                                  (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest
                                                    P3.Fp3Model 32 slots 64))
                                              (f :
                                                (x :
                                                    Oracle.SpongeQuery
                                                      (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3
                                                        P3.Digest)
                                                      P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                  Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest
                                                    P3.Fp3Model 32 slots 64 x),
                                              Exec.Stark.BatchViolatesPinnedJ s₀ P3.GoldilocksExt3.starkModel sys
                                                (569 / 1024) l' f (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                        (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                          P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                        [] ≤
                                      ↑(c * (Q + N) +
                                              P.bounds.shards *
                                                Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) /
                                          2 ^ 128 +
                                        ((↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_final

/--
info: @P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_sq : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      P.multiArity = false →
        P.fri.logBlowup = 2 →
          128 ≤ P.fri.numQueries →
            P.fri.queryPowBits = 20 →
              P.fri.commitPowBits ≤ 64 →
                sys.admissible = true →
                  Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                    Stark.Admissible.mainWidthOk sys = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have c := P.bounds.shards + 11;
                        have slots := max P.fri.numQueries sys.fri.numQueries + 1;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
                            ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              adv.QueryBound Q →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G vkBytes (output out.1).1 (output out.1).2.1
                                                  (output out.1).2.2 =
                                                true) ∧
                                          ∀
                                            (l' :
                                              Oracle.Log
                                                (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest
                                                  P3.Fp3Model 32 slots 64))
                                            (f :
                                              (x :
                                                  Oracle.SpongeQuery
                                                    (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3
                                                      P3.Digest)
                                                    P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest
                                                  P3.Fp3Model 32 slots 64 x),
                                            Exec.Stark.BatchViolatesPinnedJ s₀ P3.GoldilocksExt3.starkModel sys
                                              (569 / 1024) l' f (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                      (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                        P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                      [] ≤
                                    ↑(5 * (Q + N) +
                                              P.bounds.shards *
                                                Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) /
                                          2 ^ 128 +
                                        3 *
                                            ↑(c * (Q + N) +
                                                  P.bounds.shards *
                                                    Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) ^
                                              2 /
                                          2 ^ 257 +
                                      ((↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_sq

/--
info: @P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_tight : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toPinnedSystem = some sys →
      P.multiArity = false →
        P.fri.logBlowup = 2 →
          128 ≤ P.fri.numQueries →
            P.fri.queryPowBits = 20 →
              P.fri.commitPowBits ≤ 64 →
                sys.admissible = true →
                  Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                    Stark.Admissible.mainWidthOk sys = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have slots := max P.fri.numQueries sys.fri.numQueries + 1;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
                            ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q W : ℕ),
                              adv.QueryBound Q →
                                Oracle.OracleComp.QueryCost
                                    (P3.TranscriptSim.transcriptLoad P3.DomainSep.v6Batch (P.bounds.shards + 1)) adv W →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G vkBytes (output out.1).1 (output out.1).2.1
                                                    (output out.1).2.2 =
                                                  true) ∧
                                            ∀
                                              (l' :
                                                Oracle.Log
                                                  (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest
                                                    P3.Fp3Model 32 slots 64))
                                              (f :
                                                (x :
                                                    Oracle.SpongeQuery
                                                      (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3
                                                        P3.Digest)
                                                      P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                  Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest
                                                    P3.Fp3Model 32 slots 64 x),
                                              Exec.Stark.BatchViolatesPinnedJ s₀ P3.GoldilocksExt3.starkModel sys
                                                (569 / 1024) l' f (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                        (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                          P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                        [] ≤
                                      P3.TightBound.tightBound P.bounds.shards 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_tight

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed : ∀ {P : Stark.Profile}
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
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                          ¬Exec.Stark.StatementWitness P3.GoldilocksExt3.starkModel sys T
                                              (Exec.Stark.oneShardBounds sys P.bounds)
                                              (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                              (P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (77 / 256) l out.1.1
                                                (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                      ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T P.bounds
                                          (77 / 256) l out.1.1 (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field : ∀ {P : Stark.Profile}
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
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                        ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesU k₀ sys T P.bounds
                                            (77 / 256) l out.1.1 (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique : ∀ {P : Stark.Profile}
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
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T P.bounds
                                              (77 / 256) l out.1.1 (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_unique

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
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
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                              (output out.1).2.2 =
                                            true) ∧
                                      ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (77 / 256) l
                                          (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.ByteLinkSoundness.batchOf (output a).2.2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                      3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field : ∀ {P : Stark.Profile}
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
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                                (output out.1).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesK k sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (77 / 256) l
                                            (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                        3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                          ¬Exec.Stark.StatementWitness P3.GoldilocksExt3.starkModel sys T
                                              (Exec.Stark.oneShardBounds sys P.bounds)
                                              (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                              (P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (79 / 256) l out.1.1
                                                (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                      ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T P.bounds
                                          (79 / 256) l out.1.1 (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field : ∀ {P : Stark.Profile}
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
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                        ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesU k₀ sys T P.bounds
                                            (79 / 256) l out.1.1 (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique : ∀ {P : Stark.Profile}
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
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T P.bounds
                                              (79 / 256) l out.1.1 (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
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
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                              (output out.1).2.2 =
                                            true) ∧
                                      ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (79 / 256) l
                                          (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.ByteLinkSoundness.batchOf (output a).2.2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                      3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field : ∀ {P : Stark.Profile}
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
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                                (output out.1).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesK k sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (79 / 256) l
                                            (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                        3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                          ¬Exec.Stark.StatementWitness P3.GoldilocksExt3.starkModel sys T
                                              (Exec.Stark.oneShardBounds sys P.bounds)
                                              (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                              (P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (37 / 128) l out.1.1
                                                (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                      ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T P.bounds
                                          (37 / 128) l out.1.1 (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field : ∀ {P : Stark.Profile}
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
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                        ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesU k₀ sys T P.bounds
                                            (37 / 128) l out.1.1 (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                          ¬P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T P.bounds
                                              (37 / 128) l out.1.1 (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_unique

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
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
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                              (output out.1).2.2 =
                                            true) ∧
                                      ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (37 / 128) l
                                          (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.ByteLinkSoundness.batchOf (output a).2.2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                      3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                                (output out.1).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesK k sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (37 / 128) l
                                            (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                        3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier
                                      (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                  ¬Exec.Stark.StatementWitness P3.GoldilocksExt3.starkModel sys T
                                                      (Exec.Stark.oneShardBounds sys P.bounds)
                                                      (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                      (P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (569 / 1024) l
                                                        out.1.1 (output out.1.2).2.2))
                                              (P3.ByteLink.byteExperiment verifyM
                                                (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                              [] ≤
                                            ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                                  3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                    ↑(NT + Q + (NT + N))) /
                                                  2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                  (↑(c * (NT + Q + (NT + N))) + 1) /
                                                2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_field : ∀ {P : Stark.Profile}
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
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                  (NT + N) verifyM ∧
                                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                              ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesU k₀ sys T P.bounds
                                                  (569 / 1024) l out.1.1
                                                  (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field : ∀ {P : Stark.Profile}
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
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesU k₀ sys T
                                                    P.bounds (569 / 1024) l out.1.1
                                                    (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                            (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                            [] ≤
                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                                3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                              (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                  ↑(NT + Q + (NT + N))) /
                                                2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                (↑(c * (NT + Q + (NT + N))) + 1) /
                                              2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_unique : ∀ {P : Stark.Profile}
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
                          Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier
                                      (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                  ¬P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T P.bounds
                                                      (569 / 1024) l out.1.1
                                                      (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                              (P3.ByteLink.byteExperiment verifyM
                                                (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                              [] ≤
                                            ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                                  3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                    ↑(NT + Q + (NT + N))) /
                                                  2 ^ 256 +
                                              1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                  (↑(c * (NT + Q + (NT + N))) + 1) /
                                                2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_unique

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                          ∀ (s₀ : P3.Digest),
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
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                      (output out.1).2.1 (output out.1).2.2 =
                                                    true) ∧
                                              ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldValidBytesK k sys
                                                  (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (569 / 1024) l
                                                  (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                          (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                            P3.ByteLinkSoundness.batchOf (output a).2.2)
                                          [] ≤
                                        ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                              3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_field

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesK k sys
                                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (569 / 1024) l
                                                    (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                              P3.ByteLinkSoundness.batchOf (output a).2.2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                                3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field

/--
info: @P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier
                                      (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                  ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                      P.bounds
                                                      (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                              (P3.ByteLink.byteExperiment verifyM
                                                (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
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
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed

/--
info: @P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field : ∀ {P : Stark.Profile}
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
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                  (NT + N) verifyM ∧
                                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                              ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                                  P.bounds (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_field

/--
info: @P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain : ∀ {P : Stark.Profile}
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
                          Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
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
                                                              (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.OneShardStatementHoldsPlain P3.GoldilocksExt3.starkModel
                                                        sys T P.bounds
                                                        (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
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
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain

/--
info: @P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field : ∀ {P : Stark.Profile}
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
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                                ¬Exec.Stark.OneShardStatementHoldsFieldPlain
                                                    P3.GoldilocksExt3.starkModel sys T P.bounds
                                                    (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                            (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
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
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedKeyed.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed : ∀ {P : Stark.Profile}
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
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field : ∀ {P : Stark.Profile}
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
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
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
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                              (output out.1).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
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
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field : ∀ {P : Stark.Profile}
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
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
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
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed : ∀ {P : Stark.Profile}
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
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_field

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field : ∀ {P : Stark.Profile}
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
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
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
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                              (output out.1).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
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
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field : ∀ {P : Stark.Profile}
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
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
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
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                              (NT + N) verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field : ∀ {P : Stark.Profile}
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
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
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
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                              (output out.1).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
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
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field

/--
info: @P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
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
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field

/--
info: @P3.VerifyBytesUnpinnedNoFixed.Key.unpinned_cases : ∀ {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.check = true →
    k.toSystem = some sys →
      sys.preprocessedIndices.all Option.isNone = true ∨
        ∃ d,
          k.preprocessedCommit = some #[d] ∧
            P3.ByteLinkPinnedFixed.keyWith k d = k ∧
              (P3.ByteLinkPinnedFixed.keyWith k default).check = true ∧
                ∀ (d' : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k d').toSystem = some (sys.withFixedCommit d')
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.Key.unpinned_cases

/--
info: @P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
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
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                have SQ :=
                                  P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                have c := P.bounds.shards + 11;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                          (output out.1).2.1 (output out.1).2.2 =
                                                        true) ∧
                                                  ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys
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
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed

/--
info: @P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                          ∀ (s₀ : P3.Digest),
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
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                      (output out.1).2.1 (output out.1).2.2 =
                                                    true) ∧
                                              ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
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
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_field

/--
info: @P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                            (output out.1).2.1 (output out.1).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.OneShardStatementHoldsPlain P3.GoldilocksExt3.starkModel
                                                        sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                        (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                                (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                  P3.ByteLinkSoundness.batchOf (output a).2.2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain

/--
info: @P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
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
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬Exec.Stark.OneShardStatementHoldsFieldPlain
                                                    P3.GoldilocksExt3.starkModel sys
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
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field

end Cryptix.CertiFRI.Audit128
