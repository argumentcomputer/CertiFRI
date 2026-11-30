import CertiFriProofs.P3.ByteLink

/-!
# Axiom pins for the byte link (`P3/EncodingInjective.lean`, `P3/ChallengerUniformCore.lean`,
`P3/ChallengerUniform.lean`, `P3/ByteOracle.lean`, `P3/ByteLink.lean`)

* Encodings: the executable `v6` hashers and challenger hash the byte encodings
  of rows, pairs of digests and transcripts with keyed BLAKE3, and distinct
  hash calls have distinct keyed inputs.
* Sampling: rejection sampling of Goldilocks and `GoldilocksExt3` elements over
  a uniform word stream returns each element with the same probability, at most
  `1 / p` per base coordinate.
* Link: the `v6` verifier against a byte-level oracle, its equality with the
  executable verifier at keyed BLAKE3, and the field-level hasher obstruction.

`ByteLink.ByteLinkObligation` is a definition, not a theorem, and is not pinned.
-/

namespace CertiFri.Audit128.ByteLink

/-! ## Encodings (`P3/EncodingInjective.lean`) -/

/-- info: 'CertiFri.P3.Encoding.bytesBlock_rowBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.bytesBlock_rowBytes

/-- info: 'CertiFri.P3.Encoding.bytesBlock_ext3RowBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.bytesBlock_ext3RowBytes

/-- info: 'CertiFri.P3.Encoding.bytesBlock_pairBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.bytesBlock_pairBytes

/-- info: 'CertiFri.P3.Encoding.baseHasherSep_hashRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.baseHasherSep_hashRows

/-- info: 'CertiFri.P3.Encoding.ext3HasherSep_hashRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.ext3HasherSep_hashRows

/-- info: 'CertiFri.P3.Encoding.baseHasherSep_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.baseHasherSep_compress

/-- info: 'CertiFri.P3.Encoding.blake3Transcript_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.blake3Transcript_eq

/-- info: 'CertiFri.P3.Encoding.HashCall.input_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.HashCall.input_injective

/-- info: 'CertiFri.P3.Encoding.leafInput_rowBytes_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.leafInput_rowBytes_injective

/-- info: 'CertiFri.P3.Encoding.leafInput_ext3RowBytes_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.leafInput_ext3RowBytes_injective

/-- info: 'CertiFri.P3.Encoding.pushBytes_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.pushBytes_injective

/-- info: 'CertiFri.P3.Goldilocks.ofCanonical?_val' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CertiFri.P3.Goldilocks.ofCanonical?_val

/-- info: 'CertiFri.P3.Encoding.rowBytes_zero_eq_pairBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.rowBytes_zero_eq_pairBytes

/-- info: 'CertiFri.P3.Encoding.baseHasherSep_flatten3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.baseHasherSep_flatten3

/-- info: 'CertiFri.P3.Encoding.obs3Bytes_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.obs3Bytes_injective

/-- info: 'CertiFri.P3.Encoding.observeAll3_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.observeAll3_eq

/-- info: 'CertiFri.P3.Encoding.obs3ListBytes_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.obs3ListBytes_injective

/-- info: 'CertiFri.P3.Encoding.obs3ListBytes_base_ext_eq_digest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.Encoding.obs3ListBytes_base_ext_eq_digest

/-! ## Rejection sampling, counting (`P3/ChallengerUniformCore.lean`) -/

/-- info: 'CertiFri.P3.ChallengerUniform.card_uint64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.card_uint64

/-- info: 'CertiFri.P3.ChallengerUniform.card_noncanonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.card_noncanonical

/-- info: 'CertiFri.P3.ChallengerUniform.card_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.card_canonical

/-- info: 'CertiFri.P3.ChallengerUniform.card_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.card_preimage

/-- info: 'CertiFri.P3.ChallengerUniform.sampleBaseWith_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.sampleBaseWith_fst

/-- info: 'CertiFri.P3.ChallengerUniform.sampleBaseWith_of_exhausted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.sampleBaseWith_of_exhausted

/-- info: 'CertiFri.P3.ChallengerUniform.sampleByte_exhausted_of_hash' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.sampleByte_exhausted_of_hash

/-- info: 'CertiFri.P3.ChallengerUniform.order_mul_acceptProb_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.order_mul_acceptProb_add

/-- info: 'CertiFri.P3.ChallengerUniform.acceptProb_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.acceptProb_le

/-- info: 'CertiFri.P3.ChallengerUniform.rejectProb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.rejectProb_eq

/-- info: 'CertiFri.P3.ChallengerUniform.rejectProb_rejectionFuel_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.rejectProb_rejectionFuel_lt

/-! ## Rejection sampling, probabilities (`P3/ChallengerUniform.lean`) -/

/-- info: 'CertiFri.P3.ChallengerUniform.run_rejectM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.run_rejectM

/-- info: 'CertiFri.P3.ChallengerUniform.sampleBaseWith_eq_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.sampleBaseWith_eq_run

/-- info: 'CertiFri.P3.ChallengerUniform.prob_rejectM_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.prob_rejectM_some

/-- info: 'CertiFri.P3.ChallengerUniform.prob_rejectM_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.prob_rejectM_none

/-- info: 'CertiFri.P3.ChallengerUniform.prob_rejectM_mem_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.prob_rejectM_mem_le

/-- info: 'CertiFri.P3.ChallengerUniform.prob_ext3M_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.prob_ext3M_some

/-- info: 'CertiFri.P3.ChallengerUniform.prob_ext3M_mem_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ChallengerUniform.prob_ext3M_mem_le

/-! ## The byte-level verifier and the link (`P3/ByteOracle.lean`, `P3/ByteLink.lean`) -/

/-- info: 'CertiFri.P3.ByteOracle.verifyBatchOf_keyedDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteOracle.verifyBatchOf_keyedDigest

/-- info: 'CertiFri.P3.ByteOracle.leafInput_ne_flatten3_embed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteOracle.leafInput_ne_flatten3_embed

/-- info: 'CertiFri.P3.ByteLink.induced_hashers_collide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteLink.induced_hashers_collide

/-- info: 'CertiFri.P3.ByteLink.no_induced_hashers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteLink.no_induced_hashers

/-- info: 'CertiFri.P3.ByteLink.byteExperiment_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteLink.byteExperiment_accepts

end CertiFri.Audit128.ByteLink
