import CryptixProofs.CertiFRI.P3.VerifyCompactBytes
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiBaseTight

/-!
# The compact one-shard verifier with base-field statements at the tight bound

The transfer of `P3/VerifyCompactBytes.lean` (`compact_keyed_transfer`, `compact_noFixed_transfer`)
applied to the base-field one-shard theorems at the tight bound
(`P3/VerifyBytesUnpinnedMultiBaseTight.lean`: statements over Goldilocks tuples and tables, bound
`tightBound 1 N_T N SQ Q W` for adversaries of transcript load at most `W`, with `N_T = 0` for keys
without fixed traces). The transfer keeps the failing statement of the preamble and the adversary
unchanged: an accepted compact proof is an accepted batch of one shard with the same preamble, so
its query bound and its transcript load are those the one-shard theorems ask for. Each theorem has
the hypotheses and the bound of the one-shard theorem it is named after.

## Main results

For `ep1Balanced`, `ep1UltraZk` and `ep1Fast`:
`verifyCompactBytes_soundness_<preset>_{keyed_field,keyed_plain_field,keyed_plain,noFixed_field,
noFixed_plain_field,noFixed_plain}_base_tight`.
-/

namespace Cryptix.CertiFRI.P3.VerifyCompactBytes

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  VerifyBytesUnpinnedMultiKeyed VerifyBytesUnpinnedMultiBase TranscriptSim TightBound

/-- **Soundness of `Profile.verifyCompactBytes` for generated keys, base-field tuples and field balance, at `compact400KBBalanced`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1Balanced_keyed_field_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base_tight hw hck hks hT hshards1
    hfri hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for generated keys, base-field tables, plain constraints and field balance, at `compact400KBBalanced`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_base_tight hw hck hks hT hshards1
    hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for generated keys, base-field tables, plain constraints and integer balance, at `compact400KBBalanced`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1Balanced_keyed_plain_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_base_tight hw hck hks hT hshards1
    hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for keys without fixed traces, base-field tuples and field balance, at `compact400KBBalanced`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1Balanced_noFixed_field_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_base_tight hw hck hks hnf
    hshards1 hfri hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for keys without fixed traces, base-field tables, plain constraints and field balance, at `compact400KBBalanced`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_base_tight hw hck hks hnf
    hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for keys without fixed traces, base-field tables, plain constraints and integer balance, at `compact400KBBalanced`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_base_tight hw hck hks hnf
    hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for generated keys, base-field tuples and field balance, at `ultraCompact400KBZk`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1UltraZk_keyed_field_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base_tight hw hck hks hT hshards1
    hfri hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for generated keys, base-field tables, plain constraints and field balance, at `ultraCompact400KBZk`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_base_tight hw hck hks hT hshards1
    hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for generated keys, base-field tables, plain constraints and integer balance, at `ultraCompact400KBZk`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_base_tight hw hck hks hT hshards1
    hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for keys without fixed traces, base-field tuples and field balance, at `ultraCompact400KBZk`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_base_tight hw hck hks hnf
    hshards1 hfri hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for keys without fixed traces, base-field tables, plain constraints and field balance, at `ultraCompact400KBZk`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_base_tight hw hck hks hnf
    hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for keys without fixed traces, base-field tables, plain constraints and integer balance, at `ultraCompact400KBZk`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_base_tight hw hck hks hnf
    hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for generated keys, base-field tuples and field balance, at `compact400KBFast`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1Fast_keyed_field_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base_tight hw hck hks hT hshards1
    hfri hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for generated keys, base-field tables, plain constraints and field balance, at `compact400KBFast`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_base_tight hw hck hks hT hshards1
    hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for generated keys, base-field tables, plain constraints and integer balance, at `compact400KBFast`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1Fast_keyed_plain_base_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactBatchOf (keyWith k₀ default) (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, compactBatchOf (keyWith k₀ default) (output p.2).1 (output p.2).2))
              [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_base_tight hw hck hks hT hshards1
    hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_keyed_transfer (Key.wireOk_spec hw) hck
      (fun pre => ¬ OneShardStatementHoldsPlainBase starkModel sys T Goldilocks.toZMod P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for keys without fixed traces, base-field tuples and field balance, at `compact400KBFast`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1Fast_noFixed_field_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_base_tight hw hck hks hnf
    hshards1 hfri hadm hnum s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsFieldBase starkModel sys (emptyTrace sys) P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for keys without fixed traces, base-field tables, plain constraints and field balance, at `compact400KBFast`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_base_tight hw hck hks hnf
    hshards1 hfri hadm hnum hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod P.bounds pre) (hb A adv Q W hadv hload) output⟩

/-- **Soundness of `Profile.verifyCompactBytes` for keys without fixed traces, base-field tables, plain constraints and integer balance, at `compact400KBFast`, tight bound**: the hypotheses and the bound of `verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_base_tight`, for an adversary that outputs claims
and compact bytes; the event is that `Profile.verifyCompactBytesOf` accepts while the batch of one
shard they describe (`compactBatchOf`) fails the statement. -/
theorem verifyCompactBytes_soundness_ep1Fast_noFixed_plain_base_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactBytesOf G (encodeKey k) (output out.1).1 (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod P.bounds
                (compactBatchOf k (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactBatchOf k (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W := by
  intro N SQ
  obtain ⟨verifyM, hv, hb⟩ := verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_base_tight hw hck hks hnf
    hshards1 hfri hadm hnum hkey hstmt hplainC s₀
  exact ⟨verifyM, hv, fun A adv Q W hadv hload output =>
    compact_noFixed_transfer (decodeKey_encodeKey k (Key.wireOk_spec hw) hck)
      (fun pre => ¬ OneShardStatementHoldsPlainBase starkModel sys (emptyTrace sys) Goldilocks.toZMod P.bounds pre) (hb A adv Q W hadv hload) output⟩


end Cryptix.CertiFRI.P3.VerifyCompactBytes
