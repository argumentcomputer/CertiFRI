import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractTight
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractPlain

/-!
# Straight-line extraction for the one-shard unpinned verifier at the tight bound, plain forms

The knowledge theorems of `P3/VerifyBytesUnpinnedExtractPlain.lean` (the plain field statement of
one shard, for keys whose constraints pass `Admissible.constraintsPlainOk`), with their hypotheses
and events, for every adversary with at most `Q` queries and every `W` bounding its transcript
load on every key, at the bound `tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`
(`P3/UnpinnedTightBound.lean`), with `N_T = 0` for keys without fixed traces. Each follows from
the field form of `P3/VerifyBytesUnpinnedExtractTight.lean` as the earlier theorem follows from
the earlier field form.

## Main results

* `verifyBytes_oneShard_knowledge_{v6_569, ep1Balanced, ep1UltraZk, ep1Fast}_keyed_plain_field_tight`.
* `verifyBytes_oneShard_knowledge_{v6_569, ep1Balanced, ep1UltraZk, ep1Fast}_noFixed_plain_field_tight`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesPinnedNoFixed
  UnpinnedWalk VerifyBytesUnpinnedKeyed VerifyBytesUnpinnedMultiKeyed TranscriptSim TightBound
open Polynomial

/-- **Knowledge soundness of the binary one-shard byte-level verifier for generated keys, plain
field statement, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field`, for an adversary with at most `Q`
queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainValidBytesU k₀ sys T P.bounds (569 / 1024) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_v6_569_keyed_field_tight hw
    hck hks hT hshards1 hma hbl hqn hqpow hcpow hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      ⟨hv.1.plain hplainC hT (heights_of_verifyBytesOf hma hdec hsys hG.2), hv.2⟩)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the binary one-shard byte-level verifier for keys without fixed
traces, plain field statement, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field`, for an adversary with at most `Q`
queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainValidBytesK k sys (emptyTrace sys) P.bounds (569 / 1024) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_v6_569_noFixed_field_tight hw
    hck hks hnf hshards1 hma hbl hqn hqpow hcpow hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hv => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  rw [hbo] at hv ⊢
  simp only [Profile.batchCheckOf, hma, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    verifyBatchOf] at hchk
  exact ⟨hv.1.plain hplainC hT (heights_of_verifyBatchTensor hchk.2), hv.2⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBBalanced` for generated
keys, plain field statement, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field`, for an adversary with at most `Q`
queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainValidBytesU k₀ sys T P.bounds (77 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Balanced_keyed_field_tight hw
    hck hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      ⟨hv.1.plain hplainC hT
        (heights_of_verifyBytesOfM (multiArity_of_compact400KBBalanced hfri) hdec hsys hG.2), hv.2⟩)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.ultraCompact400KBZk` for generated
keys, plain field statement, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field`, for an adversary with at most `Q`
queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainValidBytesU k₀ sys T P.bounds (37 / 128) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_field_tight hw
    hck hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      ⟨hv.1.plain hplainC hT
        (heights_of_verifyBytesOfM (multiArity_of_ultraCompact400KBZk hfri) hdec hsys hG.2), hv.2⟩)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBFast` for generated
keys, plain field statement, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field`, for an adversary with at most `Q`
queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 N_T N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldPlainValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Fast_keyed_field_tight hw
    hck hks hT hshards1 hfri hadm hnum s₀
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toSystem hks
  exact ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun hv => hE.2 (hE.1.elim fun _ hG =>
      ⟨hv.1.plain hplainC hT
        (heights_of_verifyBytesOfM (multiArity_of_compact400KBFast hfri) hdec hsys hG.2), hv.2⟩)⟩)
      _ _).trans (hbound A adv Q W hadv hload output)⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBBalanced` for keys
without fixed traces, plain field statement, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field`, for an adversary with at most `Q`
queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBBalanced) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainValidBytesK k sys (emptyTrace sys) P.bounds (77 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_field_tight hw
    hck hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hv => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  rw [hbo] at hv ⊢
  exact ⟨hv.1.plain hplainC hT (heights_of_batchCheckOfM (multiArity_of_compact400KBBalanced hfri) hchk), hv.2⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.ultraCompact400KBZk` for keys
without fixed traces, plain field statement, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field`, for an adversary with at most `Q`
queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.ultraCompact400KBZk) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 10 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainValidBytesK k sys (emptyTrace sys) P.bounds (37 / 128) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_field_tight hw
    hck hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hv => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  rw [hbo] at hv ⊢
  exact ⟨hv.1.plain hplainC hT (heights_of_batchCheckOfM (multiArity_of_ultraCompact400KBZk hfri) hchk), hv.2⟩

/-- **Knowledge soundness of the one-shard byte-level verifier at `FriParams.compact400KBFast` for keys
without fixed traces, plain field statement, at the tight bound**: the hypotheses and the event of
`verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field`, for an adversary with at most `Q`
queries and transcript load at most `W` on every key, at the bound
`tightBoundE ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_tight {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hfri : P.fri = FriParams.compact400KBFast) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ ExtractedFieldPlainValidBytesK k sys (emptyTrace sys) P.bounds (79 / 256) l
                (batchOf (output out.1).2.2))
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            tightBoundE ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) 1 0 N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_knowledge_ep1Fast_noFixed_field_tight hw
    hck hks hnf hshards1 hfri hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := VerifyBytesUnpinnedNoFixed.fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q W hadv hload output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hv => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q W hadv hload output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  rw [hbo] at hv ⊢
  exact ⟨hv.1.plain hplainC hT (heights_of_batchCheckOfM (multiArity_of_compact400KBFast hfri) hchk), hv.2⟩

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract
