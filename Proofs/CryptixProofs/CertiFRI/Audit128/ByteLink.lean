import CryptixProofs.CertiFRI.P3.ByteLinkSoundness
import CryptixProofs.CertiFRI.P3.ByteTranscript

/-!
# Axiom pins for the byte link (`P3/EncodingInjective.lean`, `P3/ChallengerUniformCore.lean`,
`P3/ChallengerUniform.lean`, `P3/ByteOracle.lean`, `P3/ByteQueries.lean`,
`P3/ByteFailClosed.lean`, `P3/ByteLink.lean`, `P3/ByteTranscript.lean`,
`P3/ByteLinkSoundness.lean`)

* Encodings: the executable `v6` hashers and challenger hash the byte encodings
  of rows, pairs of digests and transcripts with keyed BLAKE3, and distinct
  hash calls have distinct keyed inputs.
* Sampling: rejection sampling of Goldilocks and `GoldilocksExt3` elements over
  a uniform word stream returns each element with the same probability, at most
  `1 / p` per base coordinate.
* Link: the `v6` verifiers (binary and multi-arity) against a byte-level
  oracle, their equality with the executable verifiers at keyed BLAKE3, the
  field-level oracle that reproduces both byte-level hashers.
* Query count: the byte-level verifiers of batches of at most `S` shards are
  computed with at most `byteBatchQueries numQueries S` oracle queries.
* Fail-closed: a failed rejection sample makes the whole verifier reject.
* Transcript: prefix-free encoding for fixed kinds, uniqueness of hash chains
  without collisions, the collision bound, and the kinds of the messages.
* Byte-level statements: the field-level theorems composed with the link,
  and the random-oracle statement for `Profile.verifyBytes`.

`ByteLink.ByteLinkObligation` and `ByteLink.ByteLinkObligationMultiArity` are
definitions, not theorems, and are not pinned; every byte-level statement is an
implication from one of them.
-/

namespace Cryptix.CertiFRI.Audit128.ByteLink

/-! ## Encodings (`P3/EncodingInjective.lean`) -/

/-- info: 'Cryptix.CertiFRI.P3.Encoding.bytesBlock_rowBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.bytesBlock_rowBytes

/-- info: 'Cryptix.CertiFRI.P3.Encoding.bytesBlock_ext3RowBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.bytesBlock_ext3RowBytes

/-- info: 'Cryptix.CertiFRI.P3.Encoding.bytesBlock_pairBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.bytesBlock_pairBytes

/-- info: 'Cryptix.CertiFRI.P3.Encoding.baseHasherSep_hashRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.baseHasherSep_hashRows

/-- info: 'Cryptix.CertiFRI.P3.Encoding.ext3HasherSep_hashRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.ext3HasherSep_hashRows

/-- info: 'Cryptix.CertiFRI.P3.Encoding.baseHasherSep_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.baseHasherSep_compress

/-- info: 'Cryptix.CertiFRI.P3.Encoding.blake3Transcript_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.blake3Transcript_eq

/-- info: 'Cryptix.CertiFRI.P3.Encoding.HashCall.input_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.HashCall.input_injective

/-- info: 'Cryptix.CertiFRI.P3.Encoding.leafInput_rowBytes_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.leafInput_rowBytes_injective

/--
info: 'Cryptix.CertiFRI.P3.Encoding.leafInput_ext3RowBytes_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.leafInput_ext3RowBytes_injective

/-- info: 'Cryptix.CertiFRI.P3.Encoding.pushBytes_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.pushBytes_injective

/-- info: 'Cryptix.CertiFRI.P3.Goldilocks.ofCanonical?_val' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Goldilocks.ofCanonical?_val

/-- info: 'Cryptix.CertiFRI.P3.Encoding.rowBytes_zero_eq_pairBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.rowBytes_zero_eq_pairBytes

/-- info: 'Cryptix.CertiFRI.P3.Encoding.baseHasherSep_flatten3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.baseHasherSep_flatten3

/-- info: 'Cryptix.CertiFRI.P3.Encoding.obs3Bytes_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.obs3Bytes_injective

/-- info: 'Cryptix.CertiFRI.P3.Encoding.observeAll3_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.observeAll3_eq

/-- info: 'Cryptix.CertiFRI.P3.Encoding.obs3ListBytes_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.obs3ListBytes_injective

/--
info: 'Cryptix.CertiFRI.P3.Encoding.obs3ListBytes_base_ext_eq_digest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.Encoding.obs3ListBytes_base_ext_eq_digest

/-! ## Rejection sampling, counting (`P3/ChallengerUniformCore.lean`) -/

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.card_uint64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.card_uint64

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.card_noncanonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.card_noncanonical

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.card_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.card_canonical

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.card_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.card_preimage

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.sampleBaseWith_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.sampleBaseWith_fst

/--
info: 'Cryptix.CertiFRI.P3.ChallengerUniform.sampleBaseWith_of_exhausted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.sampleBaseWith_of_exhausted

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.sampleByte_exhausted_of_hash' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.sampleByte_exhausted_of_hash

/--
info: 'Cryptix.CertiFRI.P3.ChallengerUniform.order_mul_acceptProb_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.order_mul_acceptProb_add

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.acceptProb_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.acceptProb_le

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.rejectProb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.rejectProb_eq

/--
info: 'Cryptix.CertiFRI.P3.ChallengerUniform.rejectProb_rejectionFuel_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.rejectProb_rejectionFuel_lt

/-! ## Rejection sampling, probabilities (`P3/ChallengerUniform.lean`) -/

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.run_rejectM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.run_rejectM

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.sampleBaseWith_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.sampleBaseWith_eq_run

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.prob_rejectM_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.prob_rejectM_some

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.prob_rejectM_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.prob_rejectM_none

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.prob_rejectM_mem_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.prob_rejectM_mem_le

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.prob_ext3M_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.prob_ext3M_some

/-- info: 'Cryptix.CertiFRI.P3.ChallengerUniform.prob_ext3M_mem_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ChallengerUniform.prob_ext3M_mem_le

/-! ## The byte-level verifier and the link (`P3/ByteOracle.lean`, `P3/ByteLink.lean`) -/

/-- info: 'Cryptix.CertiFRI.P3.ByteOracle.verifyBatchOf_keyedDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteOracle.verifyBatchOf_keyedDigest

/-- info: 'Cryptix.CertiFRI.P3.ByteOracle.leafInput_ne_flatten3_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteOracle.leafInput_ne_flatten3_embed

/-- info: 'Cryptix.CertiFRI.P3.ByteLink.byteExperiment_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiFRI.P3.ByteLink.byteExperiment_accepts

/-! ## Query count, fail-closed sampling, transcript chain and the byte-level statements
(`P3/ByteQueries.lean`, `P3/ByteFailClosed.lean`, `P3/ByteTranscript.lean`,
`P3/ByteLinkSoundness.lean`) -/

/-- info: 'Cryptix.CertiFRI.P3.ByteOracle.verifyBatchMultiArityOf_keyedDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteOracle.verifyBatchMultiArityOf_keyedDigest

/-- info: 'Cryptix.CertiFRI.P3.ByteQueries.qc_sampleWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteQueries.qc_sampleWord

/-- info: 'Cryptix.CertiFRI.P3.ByteQueries.qc_sampleExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteQueries.qc_sampleExt

/-- info: 'Cryptix.CertiFRI.P3.ByteQueries.qc_prunedVerify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteQueries.qc_prunedVerify

/-- info: 'Cryptix.CertiFRI.P3.ByteQueries.qc_verifyFromTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteQueries.qc_verifyFromTensor

/-- info: 'Cryptix.CertiFRI.P3.ByteQueries.qc_verifyFromTensorMultiArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteQueries.qc_verifyFromTensorMultiArity

/-- info: 'Cryptix.CertiFRI.P3.ByteQueries.qc_verifyBatchBoundedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteQueries.qc_verifyBatchBoundedOf

/-- info: 'Cryptix.CertiFRI.P3.ByteQueries.qc_verifyBatchMultiArityBoundedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteQueries.qc_verifyBatchMultiArityBoundedOf

/-- info: 'Cryptix.CertiFRI.P3.FailClosed.verifyBatchTensor_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.FailClosed.verifyBatchTensor_strict

/-- info: 'Cryptix.CertiFRI.P3.FailClosed.verifyBatchTensorMultiArity_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.FailClosed.verifyBatchTensorMultiArity_strict

/-- info: 'Cryptix.CertiFRI.P3.FailClosed.verifyBatchOf_eq_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.FailClosed.verifyBatchOf_eq_strict

/-- info: 'Cryptix.CertiFRI.P3.FailClosed.verifyBatchMultiArityOf_eq_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.FailClosed.verifyBatchMultiArityOf_eq_strict

/-- info: 'Cryptix.CertiFRI.P3.FailClosed.verifyFromTensor_strict_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.FailClosed.verifyFromTensor_strict_none

/-- info: 'Cryptix.CertiFRI.P3.FailClosed.tailAfterSchedule_strict_of_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.FailClosed.tailAfterSchedule_strict_of_none

/-- info: 'Cryptix.CertiFRI.P3.FailClosed.checkAfterChallengesTensor_strict_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.FailClosed.checkAfterChallengesTensor_strict_none

/-- info: 'Cryptix.CertiFRI.P3.FailClosed.verifyBatchTensor_strict_lookup_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.FailClosed.verifyBatchTensor_strict_lookup_none

/-- info: 'Cryptix.CertiFRI.P3.FailClosed.verifyBatchTensorMultiArity_strict_lookup_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.FailClosed.verifyBatchTensorMultiArity_strict_lookup_none

/-- info: 'Cryptix.CertiFRI.P3.ByteLink.induced_hashers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLink.induced_hashers

/-- info: 'Cryptix.CertiFRI.P3.ByteLink.exists_computesVerifyBatchBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLink.exists_computesVerifyBatchBounded

/-- info: 'Cryptix.CertiFRI.P3.ByteLink.exists_computesVerifyBatchMultiArityBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLink.exists_computesVerifyBatchMultiArityBounded

/-- info: 'Cryptix.CertiFRI.P3.ByteTranscript.obs3ListBytes_append_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteTranscript.obs3ListBytes_append_inj

/-- info: 'Cryptix.CertiFRI.P3.ByteTranscript.stepInput_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteTranscript.stepInput_injective

/-- info: 'Cryptix.CertiFRI.P3.ByteTranscript.observeAll_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteTranscript.observeAll_input

/-- info: 'Cryptix.CertiFRI.P3.ByteTranscript.ByteChain.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteTranscript.ByteChain.unique

/-- info: 'Cryptix.CertiFRI.P3.ByteTranscript.prob_digestCollision_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteTranscript.prob_digestCollision_le

/-- info: 'Cryptix.CertiFRI.P3.ByteTranscript.prob_byteExperiment_digestCollision_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteTranscript.prob_byteExperiment_digestCollision_le

/-- info: 'Cryptix.CertiFRI.P3.ByteTranscript.batchFirstMessage_kinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteTranscript.batchFirstMessage_kinds

/-- info: 'Cryptix.CertiFRI.P3.ByteTranscript.secondMessage_kinds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteTranscript.secondMessage_kinds

/-- info: 'Cryptix.CertiFRI.P3.ByteTranscript.finalMessageMulti_kinds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteTranscript.finalMessageMulti_kinds

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundness_of_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundness_of_link

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundnessMultiArity_of_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundnessMultiArity_of_link

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundness_ud160_digest32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundness_ud160_digest32

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundness_lookups_ud160_digest32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundness_lookups_ud160_digest32

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundnessJ_v6_569' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundnessJ_v6_569

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundnessJ_v6_71' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundnessJ_v6_71

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundnessJ_compact400KBBalanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundnessJ_compact400KBBalanced

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundnessJ_ultraCompact400KBZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundnessJ_ultraCompact400KBZk

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundnessJBL_compact400KBBalanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundnessJBL_compact400KBBalanced

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundnessJBL_ultraCompact400KBZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkSoundness.byteSoundnessJBL_ultraCompact400KBZk

/-- info: 'Cryptix.CertiFRI.Stark.Profile.verifyBytesOf_keyedDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Profile.verifyBytesOf_keyedDigest

/-- info: 'Cryptix.CertiFRI.Stark.Profile.verifyBytesOf_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Profile.verifyBytesOf_accepts

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkSoundness.verifyBytes_soundness_of_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkSoundness.verifyBytes_soundness_of_link

/-- info: 'Cryptix.CertiFRI.P3.ByteLinkSoundness.verifyBytes_soundness_of_link_multiArity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.ByteLinkSoundness.verifyBytes_soundness_of_link_multiArity

end Cryptix.CertiFRI.Audit128.ByteLink
