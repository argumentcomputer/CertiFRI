import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ExtractOneShardAllSys

/-!
# Straight-line extraction for the one-shard byte-level verifier at the fast 8-ary preset

Knowledge soundness of `Profile.verifyBytes` without stage-1 pinning at
`FriParams.compact400KBFast` (`logBlowup 4`, `62` queries, query proof of work `24`, arity up to
`8`), for keys generated from fixed traces, at agreement `θ = 79 / 256`, from the generic
variable-arity theorems of `P3/VerifyBytesUnpinnedExtractMulti.lean` and the field-level instance
`knowledge_tensorFixedMulti_compact400KBFast_all_sq`.

## Results

* `verifyBytes_oneShard_knowledge_ep1Fast_keyed_field`: under the hypotheses of
  `verifyBytes_oneShard_soundness_ep1Fast_keyed_field`, the extraction witnesses the field
  statement of one shard;
* `verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique`,
  `verifyBytes_oneShard_knowledge_ep1Fast_keyed`:
  under the hypotheses of `verifyBytes_oneShard_soundness_ep1Fast_keyed`, the integer statement.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  ByteLinkPinnedFixed ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedKeyed
  VerifyBytesUnpinnedMultiKeyed
open Polynomial


/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.compact400KBFast`, with the field statement of one shard**: the
hypotheses of
`verifyBytes_oneShard_soundness_ep1Fast_keyed_field`, the field form of
`verifyBytes_oneShard_soundness_ep1Fast_keyed` (no check of integer balance, no statement
checks of the profile). The probability that `verifyBytesOf` accepts the generated
key with the adversary's output while the extraction at agreement `θ = 79 / 256` is not valid
(`ExtractedFieldValidBytesU`: the extracted family is a `FieldWitness` of the decoded preamble at
the bounds of one shard, so `OneShardStatementHoldsField` holds, and its stage-1 tuple is
determined by the byte-level log and the openings) is at most
`(5 M₀ + SQ) ((3 / 4) / 2 ^ 128 + 1 / 2 ^ 150) + 3 (c M₀ + SQ + N_T) ^ 2 / 2 ^ 257
+ (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`,
`N = byteBatchQueries q 1`, `M₀ = (N_T + Q) + (N_T + N)`, `c = 12`: the bound of
`verifyBytes_oneShard_soundness_ep1Fast_keyed` with the per-round error
`(3 / 4) / 2 ^ 128 + 1 / 2 ^ 150` in place of `(3 / 4) / 2 ^ 128`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_keyed_field {P : Profile} {k₀ : Key}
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
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedFieldValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_knowledge_keyed_field_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) (by rw [hfri]; decide) hnum s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorFixedMulti_compact400KBFast_all_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _) le_rfl (by norm_num) hadv
        hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.compact400KBFast`, with the stage-1 tuple determined by the byte-level
log and the openings**,
under the hypotheses of `verifyBytes_oneShard_soundness_ep1Fast_keyed`: the probability that
`verifyBytesOf` accepts the generated key with the adversary's output while the extraction at
agreement `θ = 79 / 256` does not witness the statement of one shard of the decoded preamble, or its
stage-1 tuple is not the only member of the stage-1 ball under the byte-level log with its values
at the `ζ` read off the log (`ExtractedValidBytesU`), is at most the bound of
`verifyBytes_oneShard_knowledge_ep1Fast_keyed_field`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ ExtractedValidBytesU k₀ sys T P.bounds (79 / 256) l out.1.1
                (batchOf (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  verifyBytesUnpinnedMulti_knowledge_keyed_unique_of_ideal (Key.wireOk_spec hw) hck hks
    (multiArity_of_compact400KBFast hfri) (by rw [hfri]; decide) (by rw [hfri]; decide)
    hnum hkey hstmt s₀
    fun hf _ _ _ _ hadv hadvS attempt =>
      knowledge_tensorFixedMulti_compact400KBFast_all_sq s₀ sys T P.bounds
        (hf.trans hfri) hadm hnum hT hshards1
        (by rw [Key.toSystem_maxLogDegree hks, hf.trans hfri]; decide) (le_max_right _ _) le_rfl (by norm_num) hadv
        hadvS attempt

/-- **Knowledge soundness of the one-shard byte-level verifier for keys generated from fixed
traces, at `FriParams.compact400KBFast`**: under the hypotheses of
`verifyBytes_oneShard_soundness_ep1Fast_keyed`,
the probability that `verifyBytesOf` accepts the generated key with the adversary's output while
the family extracted from the final byte-level log, the digest of the generated key and the proof
bytes (`extractBytesU` at `θ = 79 / 256`) does not witness the statement of one shard of the decoded
preamble (`StatementWitness` for `oneShardBounds`) is at most the bound of
`verifyBytes_oneShard_knowledge_ep1Fast_keyed_field`. -/
theorem verifyBytes_oneShard_knowledge_ep1Fast_keyed {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hshards1 : P.bounds.shards = 1) (hfri : P.fri = FriParams.compact400KBFast)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 8 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey (keyWith k₀ out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ StatementWitness starkModel sys T (oneShardBounds sys P.bounds)
                (batchOf (output out.1.2).2.2).preamble
                (extractBytesU k₀ sys (79 / 256) l out.1.1 (output out.1.2).2.2))
            (byteExperiment verifyM (keyedAdversary k₀ sys T adv)
              fun p => (p.1, batchOf (output p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128 + 1 / 2 ^ 150) +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, h⟩ := verifyBytes_oneShard_knowledge_ep1Fast_keyed_unique hw hck hks hT
    hshards1 hfri hadm hnum hkey hstmt s₀
  exact ⟨verifyM, hv, fun A adv Q hadv output => (prob_mono (fun out l ⟨hacc, hnot⟩ =>
    ⟨hacc, fun hv' => hnot hv'.1⟩) _ _).trans (h A adv Q hadv output)⟩


end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract
