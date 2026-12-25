import CryptixProofs.CertiFRI.Exec.Stark.VerifierWeak
import CryptixProofs.CertiFRI.P3.KeyChecksImported
import CryptixProofs.CertiFRI.P3.VerifyBytesImportedFieldBaseTight
import Cryptix.CertiFRI.P3.VerifyBytesWeak

/-!
# Soundness of the byte-level verifier without the quotient-domain bound

`Profile.verifyBytesWeak` (`Cryptix/CertiFRI/P3/VerifyBytesWeak.lean`) is `Profile.verifyBytes` with the
shape check `shapeOkWeak`: for an active circuit with a trace of `2 ^ k` rows it checks
`k ≤ maxLogDegree` in place of `k + log₂ quotientDegree ≤ maxLogDegree`. No soundness argument
reads the quotient-domain bound. Every lemma of the one-shard soundness chain that reads the shape
check is proved for `shapeOkWith qlog`, for every `qlog` (the theorems named `…With`); the shipped
theorems are their instances at `quotientLog`, and this file states their instances at
`fun _ => 0`, the weak verifier, with the same bounds and conclusions.

## Main results

* `Profile.verifyBytesWeakOf_keyedDigest`: against the keyed BLAKE3 digest, the oracle form of the
  weak verifier is `Profile.verifyBytesWeak`.
* `Profile.verifyBytesWeak_of_verifyBytes`, `Profile.verifyBytesWeakOf_of_verifyBytesOf`: every
  input the shipped verifier accepts, the weak verifier accepts.
* `verifyBytesWeak_oneShard_soundness_imported_plain_field_base_checked` and
  `verifyBytesWeak_oneShard_soundness_{v6_569,ep1Balanced,ep1UltraZk,ep1Fast}_imported_plain_field_base_tight`:
  the one-shard soundness theorems with balance in the field for the weak verifier.
-/

namespace Cryptix.CertiFRI.P3.ByteOracle

open Encoding

/-- `verifyBatchOf_keyedDigest`, for the shape check with any quotient-domain bound `qlog`. -/
theorem verifyBatchOfWith_keyedDigest (qlog : Stark.Circuit Goldilocks → ℕ) (sep : DomainSep)
    (init : ChallengerState) (sys : Stark.System Goldilocks Digest)
    (batch : Stark.BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) :
    verifyBatchOfWith qlog sep keyedDigest init sys batch =
      Stark.verifyBatchTensorWith qlog (prunedMmcs (baseHasherSep sep))
        (prunedMmcs (ext3HasherSep sep)) (challenger3Sep sep) init sys batch := by
  unfold verifyBatchOfWith
  rw [baseHasherOf_keyedDigest, ext3HasherOf_keyedDigest, challengerOf_keyedDigest]

/-- `verifyBatchMultiArityOf_keyedDigest`, for the shape check with any quotient-domain bound
`qlog`. -/
theorem verifyBatchMultiArityOfWith_keyedDigest (qlog : Stark.Circuit Goldilocks → ℕ)
    (sep : DomainSep) (init : ChallengerState) (sys : Stark.System Goldilocks Digest)
    (batch : Stark.BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) :
    verifyBatchMultiArityOfWith qlog sep keyedDigest init sys batch =
      Stark.verifyBatchTensorMultiArityWith qlog (prunedMmcs (baseHasherSep sep))
        (prunedMmcs (ext3HasherSep sep)) (challenger3Sep sep) init sys batch := by
  unfold verifyBatchMultiArityOfWith
  rw [baseHasherOf_keyedDigest, ext3HasherOf_keyedDigest, challengerOf_keyedDigest]

/-- A smaller quotient-domain bound accepts more batches, against any oracle. -/
theorem verifyBatchOfWith_mono {qlog qlog' : Stark.Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {sep : DomainSep} {G : DomainSep.KeyedInput → Digest}
    {init : ChallengerState} {sys : Stark.System Goldilocks Digest}
    {batch : Stark.BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)}
    (h : verifyBatchOfWith qlog sep G init sys batch = true) :
    verifyBatchOfWith qlog' sep G init sys batch = true :=
  Exec.Stark.verifyBatchTensorWith_mono hq h

/-- A smaller quotient-domain bound accepts more batches, against any oracle, with
variable-arity folding. -/
theorem verifyBatchMultiArityOfWith_mono {qlog qlog' : Stark.Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {sep : DomainSep} {G : DomainSep.KeyedInput → Digest}
    {init : ChallengerState} {sys : Stark.System Goldilocks Digest}
    {batch : Stark.BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)}
    (h : verifyBatchMultiArityOfWith qlog sep G init sys batch = true) :
    verifyBatchMultiArityOfWith qlog' sep G init sys batch = true :=
  Exec.Stark.verifyBatchTensorMultiArityWith_mono hq h

end Cryptix.CertiFRI.P3.ByteOracle

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.Exec.Stark Encoding

/-- The byte-level verifier without the quotient-domain bound, with keyed BLAKE3 answered by the
oracle `G`. -/
abbrev Profile.verifyBytesWeakOf (P : Profile) (G : DomainSep.KeyedInput → Digest)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  P.verifyBytesOfWith (fun _ => 0) G vkBytes claimsBytes messagesBytes proofBytes

/-- `Profile.verifyBatch_eq_keyedDigest`, for the shape check with any quotient-domain bound
`qlog`. -/
theorem Profile.verifyBatch_eq_keyedDigestWith (qlog : Circuit Goldilocks → ℕ) (P : Profile)
    (init : ChallengerState) (sys : System Goldilocks Digest) (b : Batch) :
    P.verifyBatchWith qlog init sys b =
      if P.multiArity then verifyBatchMultiArityOfWith qlog .v6Batch keyedDigest init sys b
      else verifyBatchOfWith qlog .v6Batch keyedDigest init sys b := by
  unfold Profile.verifyBatchWith v6InputMmcs v6FriMmcs challenger3V6Batch
  rw [verifyBatchOfWith_keyedDigest, verifyBatchMultiArityOfWith_keyedDigest]

/-- `Profile.verifyBytesOf_keyedDigest`, for the shape check with any quotient-domain bound
`qlog`. -/
theorem Profile.verifyBytesOf_keyedDigestWith (qlog : Circuit Goldilocks → ℕ) (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesOfWith qlog keyedDigest vkBytes claimsBytes messagesBytes proofBytes =
      P.verifyBytesWith qlog vkBytes claimsBytes messagesBytes proofBytes := by
  unfold Profile.verifyBytesOfWith Profile.verifyBytesWith
  simp only [Profile.verifyBatch_eq_keyedDigestWith]
  rcases decodeKey vkBytes with _ | key
  · rfl
  rcases hs : key.toSystem with _ | sys
  · simp only [hs]
  rcases decodeClaims claimsBytes with _ | e <;>
    rcases decodeMessages messagesBytes with _ | ms <;>
    rcases decodeBatch proofBytes with _ | b <;> simp only [hs]

/-- **At the keyed BLAKE3 digest, the oracle form of the weak verifier is
`Profile.verifyBytesWeak`.** -/
theorem Profile.verifyBytesWeakOf_keyedDigest (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesWeakOf keyedDigest vkBytes claimsBytes messagesBytes proofBytes =
      P.verifyBytesWeak vkBytes claimsBytes messagesBytes proofBytes :=
  Profile.verifyBytesOf_keyedDigestWith _ P vkBytes claimsBytes messagesBytes proofBytes

/-- A smaller quotient-domain bound accepts more batches, for the STARK verifier of a profile. -/
theorem Profile.verifyBatchWith_mono {qlog qlog' : Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {P : Profile} {init : ChallengerState}
    {sys : System Goldilocks Digest} {b : Batch}
    (h : P.verifyBatchWith qlog init sys b = true) : P.verifyBatchWith qlog' init sys b = true := by
  unfold Profile.verifyBatchWith at h ⊢
  cases hm : P.multiArity <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact verifyBatchTensorWith_mono hq h
  · exact verifyBatchTensorMultiArityWith_mono hq h

/-- A smaller quotient-domain bound accepts more inputs, for the byte-level verifier of a
profile. -/
theorem Profile.verifyBytesWith_mono {qlog qlog' : Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesWith qlog vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.verifyBytesWith qlog' vkBytes claimsBytes messagesBytes proofBytes = true := by
  unfold Profile.verifyBytesWith at h ⊢
  revert h
  cases P.zk <;> simp only [Bool.false_eq_true, ↓reduceIte, imp_self]
  cases decodeKey vkBytes <;> simp only [imp_self]
  rename_i key
  cases key.toSystem <;> simp only [imp_self]
  rename_i sys
  by_cases hf : sys.fri ≠ P.fri
  · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte, imp_self]
  simp only [hf, ↓reduceIte]
  cases decodeClaims claimsBytes <;> cases decodeMessages messagesBytes <;>
    cases decodeBatch proofBytes <;> try simp only [imp_self]
  simp only [Bool.and_eq_true]
  exact fun h => ⟨⟨⟨h.1.1.1, Profile.verifyBatchWith_mono hq h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- A smaller quotient-domain bound accepts more inputs, for the byte-level verifier of a profile
against any oracle. -/
theorem Profile.verifyBytesOfWith_mono {qlog qlog' : Circuit Goldilocks → ℕ}
    (hq : ∀ c, qlog' c ≤ qlog c) {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesOfWith qlog G vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.verifyBytesOfWith qlog' G vkBytes claimsBytes messagesBytes proofBytes = true := by
  unfold Profile.verifyBytesOfWith at h ⊢
  revert h
  cases P.zk <;> simp only [Bool.false_eq_true, ↓reduceIte, imp_self]
  cases decodeKey vkBytes <;> simp only [imp_self]
  rename_i key
  cases key.toSystem <;> simp only [imp_self]
  rename_i sys
  by_cases hf : sys.fri ≠ P.fri
  · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte, imp_self]
  simp only [hf, ↓reduceIte]
  cases decodeClaims claimsBytes <;> cases decodeMessages messagesBytes <;>
    cases decodeBatch proofBytes <;> try simp only [imp_self]
  simp only [Bool.and_eq_true]
  refine fun h => ⟨⟨⟨h.1.1.1, ?_⟩, h.1.2⟩, h.2⟩
  have h' := h.1.1.2
  cases hm : P.multiArity <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at h' ⊢
  · exact verifyBatchOfWith_mono hq h'
  · exact verifyBatchMultiArityOfWith_mono hq h'

/-- **Every input the shipped byte-level verifier accepts, the weak verifier accepts.** -/
theorem Profile.verifyBytesWeak_of_verifyBytes {P : Profile}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.verifyBytesWeak vkBytes claimsBytes messagesBytes proofBytes = true :=
  Profile.verifyBytesWith_mono (qlog := quotientLog) (fun _ => Nat.zero_le _) h

/-- **Against every oracle, every input the shipped byte-level verifier accepts, the weak verifier
accepts.** -/
theorem Profile.verifyBytesWeakOf_of_verifyBytesOf {P : Profile}
    {G : DomainSep.KeyedInput → Digest} {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes = true :=
  Profile.verifyBytesOfWith_mono (qlog := quotientLog) (fun _ => Nat.zero_le _) h

end Cryptix.CertiFRI.Stark


namespace Cryptix.CertiFRI.P3.KeyChecked

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned ByteLinkSoundness Cryptix.CertiFRI.P3.Wire
  GoldilocksExt3 ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed TranscriptSim
  TightBound VerifyBytesPinnedImported VerifyBytesUnpinnedBase

/-- One-shard soundness with imported keys without the quotient-domain bound. -/
theorem verifyBytesWeak_oneShard_soundness_imported_plain_field_base_checked {P : Profile}
    {pre : Preset} {vkBytes : ByteArray} {T : FixedTrace Goldilocks}
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
    (keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesWeakOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2) :=
  verifyBytes_oneShard_soundness_imported_plain_field_base_checkedWith (qlog := fun _ => 0) hchk

end Cryptix.CertiFRI.P3.KeyChecked

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  UnpinnedWalk VerifyBytesUnpinnedNoFixed VerifyBytesUnpinnedMultiKeyed TranscriptSim TightBound

/-- Tight one-shard soundness with imported keys without the quotient-domain bound. -/
theorem verifyBytesWeak_oneShard_soundness_v6_569_imported_plain_field_base_tight {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesWeakOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytes_oneShard_soundness_v6_569_imported_plain_field_base_tightWith (qlog := fun _ => 0)
    hdec hw hck hks hT hroot hshards1 hma hbl hqn hqpow hcpow hadm hnum hplainC s₀

/-- Tight one-shard soundness for the balanced EP1 preset with imported keys without the quotient-domain bound. -/
theorem verifyBytesWeak_oneShard_soundness_ep1Balanced_imported_plain_field_base_tight {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesWeakOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_field_base_tightWith (qlog := fun _ => 0)
    hdec hw hck hks hT hroot hshards1 hfri hadm hnum hplainC s₀

/-- Tight one-shard soundness for the ultra-compact EP1 preset with imported keys without the quotient-domain bound. -/
theorem verifyBytesWeak_oneShard_soundness_ep1UltraZk_imported_plain_field_base_tight {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesWeakOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_field_base_tightWith (qlog := fun _ => 0)
    hdec hw hck hks hT hroot hshards1 hfri hadm hnum hplainC s₀

/-- Tight one-shard soundness for the fast EP1 preset with imported keys without the quotient-domain bound. -/
theorem verifyBytesWeak_oneShard_soundness_ep1Fast_imported_plain_field_base_tight {P : Profile}
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hw : k.wireOk = true) (hck : k.check = true)
    (hks : k.toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesWeakOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesWeakOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOfWith (qlog := fun _ => 0) P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesWeakOf G (encodeKey (keyWith k out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (batchOf (output out.1.2).2.2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBound 1 NT N SQ Q W :=
  verifyBytes_oneShard_soundness_ep1Fast_imported_plain_field_base_tightWith (qlog := fun _ => 0)
    hdec hw hck hks hT hroot hshards1 hfri hadm hnum hplainC s₀

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase
