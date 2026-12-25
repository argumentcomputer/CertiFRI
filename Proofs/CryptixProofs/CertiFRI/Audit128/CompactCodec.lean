import CryptixProofs.CertiFRI.P3.VerifyCompactBytes
import CryptixProofs.CertiFRI.P3.VerifyBytesCompactSingleEp1
import CryptixProofs.CertiFRI.P3.VerifyCompactBytesTight
import CryptixProofs.CertiFRI.P3.VerifyBytesCompactSingleTight
import CryptixProofs.CertiFRI.P3.VerifyBytesCompactSingleBase
import CryptixProofs.CertiFRI.P3.VerifyCompactZkBytes
import CryptixProofs.CertiFRI.P3.VerifyCompactZkBytesImported

/-!
# Axiom pins for the compact proof format of Endpoint 1

* Canonicity of the compact decoder (`P3/CompactOracle.lean`) and the round trip of the batch
  encoder (`P3/BatchRoundTrip.lean`); the oracle forms of the two compact verifiers are the
  executable verifiers at keyed BLAKE3.
* Random-oracle soundness of `Profile.verifyCompactSingleBytes`, the single-proof protocol Ix
  ships, at `compact400KBBalanced`, `ultraCompact400KBZk` (non-hiding) and `compact400KBFast`
  (`P3/VerifyBytesCompactSingleEp1.lean`, from `P3/VerifyBytesCompactSingleKeyed.lean`,
  `P3/VerifyBytesCompactSingleSound.lean`, `P3/ByteFaithfulSingle.lean`,
  `P3/UnpinnedWalkSingle.lean` and the ideal-model theorems of `Exec/Stark/SingleMulti.lean`,
  `P3/GoldilocksExt3SingleMulti.lean`).
* Random-oracle soundness of `Profile.verifyCompactBytes`, the same bytes as a batch of one
  shard (`P3/VerifyCompactBytes.lean`).
* The tight forms (`P3/VerifyBytesCompactSingleTight.lean`, `P3/VerifyCompactBytesTight.lean`) and the
  base-field forms (`P3/VerifyBytesCompactSingleBase.lean`, `P3/VerifyCompactBytesTight.lean`) of both.
* The hiding compact format (`P3/CompactZkTransfer.lean`, `P3/VerifyCompactZkBytes.lean`): canonicity
  of the hiding compact decoder and every hiding single-proof theorem for compact bytes.
* Hiding compact proofs for imported keys (`P3/VerifyCompactZkBytesImported.lean`).
* Signature locks (`#check @`) of every headline theorem.
-/

namespace Cryptix.CertiFRI.Audit128.CompactCodec

/-- info: 'Cryptix.CertiFRI.P3.Wire.decodeCompactV6_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.Wire.decodeCompactV6_canonical

/-- info: 'Cryptix.CertiFRI.P3.Wire.decodeBatch_encodeBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.Wire.decodeBatch_encodeBatch

/-- info: 'Cryptix.CertiFRI.Stark.Profile.verifyCompactBytesOf_keyedDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Profile.verifyCompactBytesOf_keyedDigest

/-- info: 'Cryptix.CertiFRI.Stark.Profile.verifyCompactSingleBytesOf_keyedDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Stark.Profile.verifyCompactSingleBytesOf_keyedDigest

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleTensorFixedMulti_compact400KBBalanced_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleTensorFixedMulti_compact400KBBalanced_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleTensorFixedMultiField_compact400KBBalanced_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleTensorFixedMultiField_compact400KBBalanced_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleNoFixedField_compact400KBBalanced_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleNoFixedField_compact400KBBalanced_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleTensorFixedMulti_ultraCompact400KBZk_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleTensorFixedMulti_ultraCompact400KBZk_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleTensorFixedMultiField_ultraCompact400KBZk_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleTensorFixedMultiField_ultraCompact400KBZk_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleNoFixedField_ultraCompact400KBZk_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleNoFixedField_ultraCompact400KBZk_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleTensorFixedMulti_compact400KBFast_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleTensorFixedMulti_compact400KBFast_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleTensorFixedMultiField_compact400KBFast_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleTensorFixedMultiField_compact400KBFast_checked_sq

/-- info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleNoFixedField_compact400KBFast_checked_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_singleNoFixedField_compact400KBFast_checked_sq


/-! ## Axioms of the tight and base-field forms -/

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_tight

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_base

/-! ## Signature locks -/

/--
info: @P3.Wire.decodeCompactV6_canonical : ∀ {sh : P3.Wire.CompactShape} {bytes : ByteArray} {p : P3.Wire.ShardProof},
  P3.Wire.decodeCompactV6 sh bytes = some p → P3.Wire.encodeCompactV6 p = bytes
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Wire.decodeCompactV6_canonical

/--
info: @P3.Wire.decodeBatch_encodeBatch : ∀ {b : P3.Wire.Batch},
  b.wireOk = true → P3.Wire.decodeBatch (P3.Wire.encodeBatch b) = some b
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Wire.decodeBatch_encodeBatch

/--
info: Stark.Profile.verifyCompactBytesOf_keyedDigest : ∀ (P : Stark.Profile) (vkBytes claimsBytes compactBytes : ByteArray),
  P.verifyCompactBytesOf P3.Encoding.keyedDigest vkBytes claimsBytes compactBytes =
    P.verifyCompactBytes vkBytes claimsBytes compactBytes
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Profile.verifyCompactBytesOf_keyedDigest

/--
info: Stark.Profile.verifyCompactSingleBytesOf_keyedDigest : ∀ (P : Stark.Profile)
  (vkBytes claimsBytes compactBytes : ByteArray),
  P.verifyCompactSingleBytesOf P3.Encoding.keyedDigest vkBytes claimsBytes compactBytes =
    P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Stark.Profile.verifyCompactSingleBytesOf_keyedDigest

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed : ∀ {P : Stark.Profile}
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
                          P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.Wire.compactSingleOf
                                                  (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                            (output p.2).2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_tight : ∀ {P : Stark.Profile}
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
                                            ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                P.bounds
                                                (P3.Wire.compactSingleOf
                                                    (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                              (output p.2).2))
                                        [] ≤
                                      P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_tight : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                                            ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                P.bounds
                                                (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output p.2).1 (output p.2).2))
                                        [] ≤
                                      P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field : ∀ {P : Stark.Profile}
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
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_tight : ∀ {P : Stark.Profile}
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
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default) (output p.2).1
                                        (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_tight : ∀ {P : Stark.Profile}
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
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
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
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field : ∀ {P : Stark.Profile}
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
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_tight : ∀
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
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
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
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              T P.bounds
                                              (P3.Wire.compactSingleOf
                                                  (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                            (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field : ∀ {P : Stark.Profile}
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_tight : ∀ {P : Stark.Profile}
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
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              T P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field : ∀ {P : Stark.Profile}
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
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                              (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_tight : ∀ {P : Stark.Profile}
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
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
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
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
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
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_tight : ∀ {P : Stark.Profile}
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
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field : ∀ {P : Stark.Profile}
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
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_tight : ∀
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
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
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
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                  (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                      [] ≤
                                    P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field : ∀ {P : Stark.Profile}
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
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_tight : ∀ {P : Stark.Profile}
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
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                      [] ≤
                                    P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_base : ∀ {P : Stark.Profile}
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
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_base : ∀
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
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_base : ∀ {P : Stark.Profile}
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
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.Wire.compactSingleOf
                                                    (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                              (output p.2).2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_keyed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_base : ∀ {P : Stark.Profile}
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
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                              (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_base : ∀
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
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                                verifyM ∧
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
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                    (output out.1).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_base : ∀ {P : Stark.Profile}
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
                      Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                        P.statementChecks = true →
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
                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                                        P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                                          P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes
                                            compactBytes) ∧
                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                      have SQ :=
                                        P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      have c := P.bounds.shards + 11;
                                      ∃ verifyM,
                                        P3.ByteLink.ComputesByteVerifier
                                            (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N)
                                            verifyM ∧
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
                                                        ¬Exec.Stark.OneShardStatementHoldsPlainBase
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
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Balanced_imported_plain_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_base : ∀ {P : Stark.Profile}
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
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default) (output p.2).1
                                        (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base : ∀ {P : Stark.Profile}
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_base : ∀ {P : Stark.Profile}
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
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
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
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output p.2).1 (output p.2).2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_keyed_plain_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_base : ∀ {P : Stark.Profile}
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
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base : ∀ {P : Stark.Profile}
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
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Balanced_noFixed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed : ∀ {P : Stark.Profile}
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
                          P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.Wire.compactSingleOf
                                                  (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                            (output p.2).2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_tight : ∀ {P : Stark.Profile}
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
                                            ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                P.bounds
                                                (P3.Wire.compactSingleOf
                                                    (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                              (output p.2).2))
                                        [] ≤
                                      P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_tight : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                                            ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                P.bounds
                                                (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output p.2).1 (output p.2).2))
                                        [] ≤
                                      P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field : ∀ {P : Stark.Profile}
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
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_tight : ∀ {P : Stark.Profile}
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
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default) (output p.2).1
                                        (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_tight : ∀ {P : Stark.Profile}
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
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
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
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field : ∀ {P : Stark.Profile}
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
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_tight : ∀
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
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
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
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              T P.bounds
                                              (P3.Wire.compactSingleOf
                                                  (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                            (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field : ∀ {P : Stark.Profile}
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_tight : ∀ {P : Stark.Profile}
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
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              T P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field : ∀ {P : Stark.Profile}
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
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                              (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_tight : ∀ {P : Stark.Profile}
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
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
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
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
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
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_tight : ∀ {P : Stark.Profile}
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
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field : ∀ {P : Stark.Profile}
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
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_tight : ∀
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
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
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
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                  (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                      [] ≤
                                    P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field : ∀ {P : Stark.Profile}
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
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_tight : ∀ {P : Stark.Profile}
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
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                      [] ≤
                                    P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_base : ∀ {P : Stark.Profile}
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
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_base : ∀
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
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_base : ∀ {P : Stark.Profile}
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
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.Wire.compactSingleOf
                                                    (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                              (output p.2).2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_keyed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_base : ∀ {P : Stark.Profile}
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
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                              (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_base : ∀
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
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                                verifyM ∧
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
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                    (output out.1).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_base : ∀ {P : Stark.Profile}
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
                      Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                        P.statementChecks = true →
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
                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                                        P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                                          P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes
                                            compactBytes) ∧
                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                      have SQ :=
                                        P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      have c := P.bounds.shards + 11;
                                      ∃ verifyM,
                                        P3.ByteLink.ComputesByteVerifier
                                            (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N)
                                            verifyM ∧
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
                                                        ¬Exec.Stark.OneShardStatementHoldsPlainBase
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
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1UltraZk_imported_plain_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_base : ∀ {P : Stark.Profile}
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
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default) (output p.2).1
                                        (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base : ∀ {P : Stark.Profile}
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_base : ∀ {P : Stark.Profile}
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
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output p.2).1 (output p.2).2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_keyed_plain_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_base : ∀ {P : Stark.Profile}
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
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base : ∀ {P : Stark.Profile}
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
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1UltraZk_noFixed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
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
                          P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2 =
                                                true) ∧
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.Wire.compactSingleOf
                                                  (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                            (output p.2).2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_tight : ∀ {P : Stark.Profile}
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
                                            ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                P.bounds
                                                (P3.Wire.compactSingleOf
                                                    (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                              (output p.2).2))
                                        [] ≤
                                      P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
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
                                          ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_tight : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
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
                                            ¬Exec.Stark.OneShardStatementHolds P3.GoldilocksExt3.starkModel sys T
                                                P.bounds
                                                (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output p.2).1 (output p.2).2))
                                        [] ≤
                                      P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field : ∀ {P : Stark.Profile}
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
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_tight : ∀ {P : Stark.Profile}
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
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default) (output p.2).1
                                        (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_tight : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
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
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field : ∀ {P : Stark.Profile}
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
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_tight : ∀ {P : Stark.Profile}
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
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              T P.bounds
                                              (P3.Wire.compactSingleOf
                                                  (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactSingleOf
                                            (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                            (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys T
                                            P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_tight : ∀ {P : Stark.Profile}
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
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              T P.bounds
                                              (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                  (output out.1.2).1 (output out.1.2).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1,
                                          P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                            (output p.2).1 (output p.2).2))
                                      [] ≤
                                    P3.TightBound.tightBound 1 NT N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field : ∀ {P : Stark.Profile}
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
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                              (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_tight : ∀ {P : Stark.Profile}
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
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N verifyM ∧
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
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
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
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_tight : ∀ {P : Stark.Profile}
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
                                        ¬Exec.Stark.OneShardStatementHoldsField P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field : ∀ {P : Stark.Profile}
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
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_tight : ∀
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
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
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
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                  (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                      [] ≤
                                    P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_tight

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field : ∀ {P : Stark.Profile}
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
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_tight : ∀ {P : Stark.Profile}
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
                                          ¬Exec.Stark.OneShardStatementHoldsFieldPlain P3.GoldilocksExt3.starkModel sys
                                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                              (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                      (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                        P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                      [] ≤
                                    P3.TightBound.tightBound 1 0 N SQ Q W
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_tight

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_base : ∀ {P : Stark.Profile}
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
                      P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                        (output p.2).1 (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_base : ∀ {P : Stark.Profile}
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
                        P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactSingleOf
                                                (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactSingleOf (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_base : ∀ {P : Stark.Profile}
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
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k₀ sys T)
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
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.Wire.compactSingleOf
                                                    (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactSingleOf
                                              (P3.ByteLinkPinnedFixed.keyWith k₀ default).compactShape (output p.2).1
                                              (output p.2).2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_keyed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_base : ∀ {P : Stark.Profile}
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
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                              (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_base : ∀ {P : Stark.Profile}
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
                        P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                            verifyM ∧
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds
                                            (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_field_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
                                verifyM ∧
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
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.Wire.compactSingleOf k.compactShape (output out.1).1
                                                    (output out.1).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.Wire.compactSingleOf k.compactShape (output a).1 (output a).2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_plain_base

/--
info: @P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_base : ∀ {P : Stark.Profile}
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
                      Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                        P.statementChecks = true →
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
                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (claimsBytes compactBytes : ByteArray),
                                        P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
                                          P.verifyCompactSingleBytesOf G (P3.Wire.encodeKey k) claimsBytes
                                            compactBytes) ∧
                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                      have SQ :=
                                        P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      have c := P.bounds.shards + 11;
                                      ∃ verifyM,
                                        P3.ByteLink.ComputesByteVerifier
                                            (P3.VerifyBytesCompactSingle.fixedSingleCheckOf P k sys T) (NT + N)
                                            verifyM ∧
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
                                                        ¬Exec.Stark.OneShardStatementHoldsPlainBase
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
#check @Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.verifyCompactSingleBytes_soundness_ep1Fast_imported_plain_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_base : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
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
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output out.1.2).1 (output out.1.2).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1,
                                      P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default) (output p.2).1
                                        (output p.2).2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base : ∀ {P : Stark.Profile}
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
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                (output out.1.2).1 (output out.1.2).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1,
                                        P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                          (output p.2).1 (output p.2).2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_base : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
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
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                                    (output out.1.2).1 (output out.1.2).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1,
                                            P3.Wire.compactBatchOf (P3.ByteLinkPinnedFixed.keyWith k₀ default)
                                              (output p.2).1 (output p.2).2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_keyed_plain_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_base : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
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
                            ∀ (output : A → ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                              (output out.1).2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base : ∀ {P : Stark.Profile}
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
                              ∀ (output : A → ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds
                                            (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_field_base

/--
info: @P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_base : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyCompactBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.Wire.compactBatchOf k (output out.1).1 (output out.1).2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.Wire.compactBatchOf k (output a).1 (output a).2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactBytes.verifyCompactBytes_soundness_ep1Fast_noFixed_plain_base

/-! ## The hiding compact format -/

/-- info: 'Cryptix.CertiFRI.P3.Wire.decodeCompactV6Zk_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.Wire.decodeCompactV6Zk_canonical

/-- info: 'Cryptix.CertiFRI.P3.CompactZkTransfer.zkSingleOf_zkOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.CompactZkTransfer.zkSingleOf_zkOutput

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_sq_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_sq_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_balanced_sq_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_balanced_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_balanced_sq_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_balanced_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fast_sq_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fast_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_fast_sq_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_fast_sq_checked

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_balanced_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_balanced_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_balanced_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_balanced_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fast_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fast_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_fast_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_fast_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fieldLift_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fieldLift_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_field_base_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_field_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_base_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_field_base_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_field_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_int_base_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_int_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_base_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_fieldLift_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_fieldLift_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_base_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_base_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_sq

/--
info: @P3.Wire.decodeCompactV6Zk_canonical : ∀ {sh : P3.Wire.CompactShape} {bytes : ByteArray} {p : P3.Wire.ZkShardProof},
  P3.Wire.decodeCompactV6Zk sh bytes = some p → P3.Wire.encodeCompactV6Zk p = bytes
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.Wire.decodeCompactV6Zk_canonical

/--
info: @P3.CompactZkTransfer.zkSingleOf_zkOutput : ∀ {A : Type} (key : P3.Wire.ZkKey) (output : A → ByteArray × ByteArray)
  (a : A),
  P3.VerifyBytesZkSingleSound.zkSingleOf (P3.CompactZkTransfer.zkOutput key output a).1
      (P3.CompactZkTransfer.zkOutput key output a).2 =
    P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1 (output a).2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.CompactZkTransfer.zkSingleOf_zkOutput

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.ultraCompact400KBZk →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            sys.FixedOk →
              sys.HeightOk →
                Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                  4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                    4 * 2 ^ 128 * (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                        3 * P3.Goldilocks.order ^ 3 →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                        have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
                              verifyM ∧
                            ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              adv.QueryBound Q →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 =
                                                true) ∧
                                          ∀
                                            (l' :
                                              Oracle.Log (P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64))
                                            (f :
                                              (x :
                                                  Oracle.SpongeQuery
                                                    (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3
                                                      P3.Digest)
                                                    P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                            Exec.Stark.SingleViolatesTensorPrunedSpongeJZk s₀
                                              P3.GoldilocksExt3.starkModel sys key.hidingParams (37 / 128)
                                              P3.DomainSep.saltLen l' f
                                              (P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output out.1).1
                                                (output out.1).2))
                                      (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                        P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1
                                          (output a).2)
                                      [] ≤
                                    ↑(12 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) + 3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.ultraCompact400KBZk →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            (∀ c ∈ sys.circuits, c.LookupsPlain) →
              sys.FixedOk →
                sys.HeightOk →
                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                    4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                        3 * P3.Goldilocks.order ^ 3 →
                      4 * 2 ^ 128 *
                            (10 *
                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                          3 * P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                              3 * P3.Goldilocks.order ^ 3 →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                              have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier
                                    (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                  ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    adv.QueryBound Q →
                                      ∀ (output : A → ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                        (output out.1).2 =
                                                      true) ∧
                                                ∀
                                                  (l' :
                                                    Oracle.Log
                                                      (P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64))
                                                  (f :
                                                    (x :
                                                        Oracle.SpongeQuery
                                                          (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3
                                                            P3.Digest)
                                                          P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                      P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                                  Exec.Stark.SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀
                                                    P3.GoldilocksExt3.starkModel sys key.hidingParams (37 / 128)
                                                    P3.DomainSep.saltLen l' f
                                                    (P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                      (output out.1).1 (output out.1).2))
                                            (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                              P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1
                                                (output a).2)
                                            [] ≤
                                          ↑(12 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                              3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_sq : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.ultraCompact400KBZk →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            sys.FixedOk →
              sys.HeightOk →
                Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                  4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                    4 * 2 ^ 128 * (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                        3 * P3.Goldilocks.order ^ 3 →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                        have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
                              verifyM ∧
                            ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              adv.QueryBound Q →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 =
                                                true) ∧
                                          ∀
                                            (l' :
                                              Oracle.Log (P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64))
                                            (f :
                                              (x :
                                                  Oracle.SpongeQuery
                                                    (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3
                                                      P3.Digest)
                                                    P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                            Exec.Stark.SingleViolatesTensorPrunedSpongeJZk s₀
                                              P3.GoldilocksExt3.starkModel sys key.hidingParams (37 / 128)
                                              P3.DomainSep.saltLen l' f
                                              (P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output out.1).1
                                                (output out.1).2))
                                      (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                        P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1
                                          (output a).2)
                                      [] ≤
                                    ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) + 3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_sq : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.ultraCompact400KBZk →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            (∀ c ∈ sys.circuits, c.LookupsPlain) →
              sys.FixedOk →
                sys.HeightOk →
                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                    4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                        3 * P3.Goldilocks.order ^ 3 →
                      4 * 2 ^ 128 *
                            (10 *
                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                          3 * P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                              3 * P3.Goldilocks.order ^ 3 →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                              have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier
                                    (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                  ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    adv.QueryBound Q →
                                      ∀ (output : A → ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                        (output out.1).2 =
                                                      true) ∧
                                                ∀
                                                  (l' :
                                                    Oracle.Log
                                                      (P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64))
                                                  (f :
                                                    (x :
                                                        Oracle.SpongeQuery
                                                          (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3
                                                            P3.Digest)
                                                          P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                      P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                                  Exec.Stark.SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀
                                                    P3.GoldilocksExt3.starkModel sys key.hidingParams (37 / 128)
                                                    P3.DomainSep.saltLen l' f
                                                    (P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                      (output out.1).1 (output out.1).2))
                                            (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                              P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1
                                                (output a).2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                              3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_sq_checked : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.ultraCompact400KBZk →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            sys.admissible = true →
              Stark.Admissible.constraintsNumericOkZk P3.Goldilocks.order 3 10 P.bounds sys = true →
                ∀ (s₀ : P3.Digest),
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                  have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
                        verifyM ∧
                      ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                        adv.QueryBound Q →
                          ∀ (output : A → ByteArray × ByteArray),
                            Oracle.OracleComp.prob
                                (fun out l =>
                                  (∃ G,
                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                          List.dlookup x l = some y → G x = y) ∧
                                        P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
                                    ∀ (l' : Oracle.Log (P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64))
                                      (f :
                                        (x :
                                            Oracle.SpongeQuery
                                              (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                                              P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                          P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                      Exec.Stark.SingleViolatesTensorPrunedSpongeJZk s₀ P3.GoldilocksExt3.starkModel sys
                                        key.hidingParams (37 / 128) P3.DomainSep.saltLen l' f
                                        (P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output out.1).1
                                          (output out.1).2))
                                (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                  P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1 (output a).2)
                                [] ≤
                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) + 3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_sq_checked

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_sq_checked : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.ultraCompact400KBZk →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            sys.admissible = true →
              Stark.Admissible.numericOkZk P3.Goldilocks.order 3 10 P.bounds sys = true →
                ∀ (s₀ : P3.Digest),
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                  have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
                        verifyM ∧
                      ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                        adv.QueryBound Q →
                          ∀ (output : A → ByteArray × ByteArray),
                            Oracle.OracleComp.prob
                                (fun out l =>
                                  (∃ G,
                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                          List.dlookup x l = some y → G x = y) ∧
                                        P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
                                    ∀ (l' : Oracle.Log (P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64))
                                      (f :
                                        (x :
                                            Oracle.SpongeQuery
                                              (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                                              P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                          P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                      Exec.Stark.SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀
                                        P3.GoldilocksExt3.starkModel sys key.hidingParams (37 / 128)
                                        P3.DomainSep.saltLen l' f
                                        (P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output out.1).1
                                          (output out.1).2))
                                (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                  P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1 (output a).2)
                                [] ≤
                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) + 3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_sq_checked

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_balanced_sq_checked : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.compact400KBBalanced →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            sys.admissible = true →
              Stark.Admissible.constraintsNumericOkZk P3.Goldilocks.order 3 8 P.bounds sys = true →
                ∀ (s₀ : P3.Digest),
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                  have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
                        verifyM ∧
                      ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                        adv.QueryBound Q →
                          ∀ (output : A → ByteArray × ByteArray),
                            Oracle.OracleComp.prob
                                (fun out l =>
                                  (∃ G,
                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                          List.dlookup x l = some y → G x = y) ∧
                                        P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
                                    ∀ (l' : Oracle.Log (P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64))
                                      (f :
                                        (x :
                                            Oracle.SpongeQuery
                                              (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                                              P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                          P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                      Exec.Stark.SingleViolatesTensorPrunedSpongeJZk s₀ P3.GoldilocksExt3.starkModel sys
                                        key.hidingParams (77 / 256) P3.DomainSep.saltLen l' f
                                        (P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output out.1).1
                                          (output out.1).2))
                                (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                  P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1 (output a).2)
                                [] ≤
                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) + 3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_balanced_sq_checked

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_balanced_sq_checked : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.compact400KBBalanced →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            sys.admissible = true →
              Stark.Admissible.numericOkZk P3.Goldilocks.order 3 8 P.bounds sys = true →
                ∀ (s₀ : P3.Digest),
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                  have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
                        verifyM ∧
                      ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                        adv.QueryBound Q →
                          ∀ (output : A → ByteArray × ByteArray),
                            Oracle.OracleComp.prob
                                (fun out l =>
                                  (∃ G,
                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                          List.dlookup x l = some y → G x = y) ∧
                                        P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
                                    ∀ (l' : Oracle.Log (P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64))
                                      (f :
                                        (x :
                                            Oracle.SpongeQuery
                                              (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                                              P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                          P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                      Exec.Stark.SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀
                                        P3.GoldilocksExt3.starkModel sys key.hidingParams (77 / 256)
                                        P3.DomainSep.saltLen l' f
                                        (P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output out.1).1
                                          (output out.1).2))
                                (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                  P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1 (output a).2)
                                [] ≤
                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) + 3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_balanced_sq_checked

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fast_sq_checked : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.compact400KBFast →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            sys.admissible = true →
              Stark.Admissible.constraintsNumericOkZk P3.Goldilocks.order 3 8 P.bounds sys = true →
                ∀ (s₀ : P3.Digest),
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                  have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
                        verifyM ∧
                      ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                        adv.QueryBound Q →
                          ∀ (output : A → ByteArray × ByteArray),
                            Oracle.OracleComp.prob
                                (fun out l =>
                                  (∃ G,
                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                          List.dlookup x l = some y → G x = y) ∧
                                        P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
                                    ∀ (l' : Oracle.Log (P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64))
                                      (f :
                                        (x :
                                            Oracle.SpongeQuery
                                              (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                                              P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                          P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                      Exec.Stark.SingleViolatesTensorPrunedSpongeJZk s₀ P3.GoldilocksExt3.starkModel sys
                                        key.hidingParams (79 / 256) P3.DomainSep.saltLen l' f
                                        (P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output out.1).1
                                          (output out.1).2))
                                (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                  P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1 (output a).2)
                                [] ≤
                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) + 3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fast_sq_checked

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_fast_sq_checked : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.compact400KBFast →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            sys.admissible = true →
              Stark.Admissible.numericOkZk P3.Goldilocks.order 3 8 P.bounds sys = true →
                ∀ (s₀ : P3.Digest),
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                  have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
                        verifyM ∧
                      ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                        adv.QueryBound Q →
                          ∀ (output : A → ByteArray × ByteArray),
                            Oracle.OracleComp.prob
                                (fun out l =>
                                  (∃ G,
                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                          List.dlookup x l = some y → G x = y) ∧
                                        P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
                                    ∀ (l' : Oracle.Log (P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64))
                                      (f :
                                        (x :
                                            Oracle.SpongeQuery
                                              (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                                              P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                          P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                      Exec.Stark.SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀
                                        P3.GoldilocksExt3.starkModel sys key.hidingParams (79 / 256)
                                        P3.DomainSep.saltLen l' f
                                        (P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output out.1).1
                                          (output out.1).2))
                                (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                  P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1 (output a).2)
                                [] ≤
                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) + 3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_fast_sq_checked

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_balanced_sq : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.compact400KBBalanced →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            sys.FixedOk →
              sys.HeightOk →
                Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                  4 * 2 ^ 128 * (8 * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                    4 * 2 ^ 128 * (8 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                        3 * P3.Goldilocks.order ^ 3 →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                        have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
                              verifyM ∧
                            ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              adv.QueryBound Q →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 =
                                                true) ∧
                                          ∀
                                            (l' :
                                              Oracle.Log (P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64))
                                            (f :
                                              (x :
                                                  Oracle.SpongeQuery
                                                    (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3
                                                      P3.Digest)
                                                    P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                            Exec.Stark.SingleViolatesTensorPrunedSpongeJZk s₀
                                              P3.GoldilocksExt3.starkModel sys key.hidingParams (77 / 256)
                                              P3.DomainSep.saltLen l' f
                                              (P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output out.1).1
                                                (output out.1).2))
                                      (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                        P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1
                                          (output a).2)
                                      [] ≤
                                    ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) + 3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_balanced_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_balanced_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.compact400KBBalanced →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            (∀ c ∈ sys.circuits, c.LookupsPlain) →
              sys.FixedOk →
                sys.HeightOk →
                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                    4 * 2 ^ 128 * (8 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                      4 * 2 ^ 128 *
                            (8 *
                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                          3 * P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 * (8 * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (8 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                              3 * P3.Goldilocks.order ^ 3 →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                              have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier
                                    (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                  ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    adv.QueryBound Q →
                                      ∀ (output : A → ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                        (output out.1).2 =
                                                      true) ∧
                                                ∀
                                                  (l' :
                                                    Oracle.Log
                                                      (P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64))
                                                  (f :
                                                    (x :
                                                        Oracle.SpongeQuery
                                                          (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3
                                                            P3.Digest)
                                                          P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                      P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                                  Exec.Stark.SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀
                                                    P3.GoldilocksExt3.starkModel sys key.hidingParams (77 / 256)
                                                    P3.DomainSep.saltLen l' f
                                                    (P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                      (output out.1).1 (output out.1).2))
                                            (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                              P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1
                                                (output a).2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                              3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_balanced_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fast_sq : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.compact400KBFast →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            sys.FixedOk →
              sys.HeightOk →
                Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                  4 * 2 ^ 128 * (8 * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                    4 * 2 ^ 128 * (8 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                        3 * P3.Goldilocks.order ^ 3 →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                        have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N
                              verifyM ∧
                            ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              adv.QueryBound Q →
                                ∀ (output : A → ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyCompactZkBytesOf G vkBytes (output out.1).1 (output out.1).2 =
                                                true) ∧
                                          ∀
                                            (l' :
                                              Oracle.Log (P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64))
                                            (f :
                                              (x :
                                                  Oracle.SpongeQuery
                                                    (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3
                                                      P3.Digest)
                                                    P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                            Exec.Stark.SingleViolatesTensorPrunedSpongeJZk s₀
                                              P3.GoldilocksExt3.starkModel sys key.hidingParams (79 / 256)
                                              P3.DomainSep.saltLen l' f
                                              (P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output out.1).1
                                                (output out.1).2))
                                      (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                        P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1
                                          (output a).2)
                                      [] ≤
                                    ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) + 3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fast_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_fast_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.compact400KBFast →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            (∀ c ∈ sys.circuits, c.LookupsPlain) →
              sys.FixedOk →
                sys.HeightOk →
                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                    4 * 2 ^ 128 * (8 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                      4 * 2 ^ 128 *
                            (8 *
                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                          3 * P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 * (8 * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (8 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                              3 * P3.Goldilocks.order ^ 3 →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                              have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier
                                    (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                  ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    adv.QueryBound Q →
                                      ∀ (output : A → ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                        (output out.1).2 =
                                                      true) ∧
                                                ∀
                                                  (l' :
                                                    Oracle.Log
                                                      (P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64))
                                                  (f :
                                                    (x :
                                                        Oracle.SpongeQuery
                                                          (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3
                                                            P3.Digest)
                                                          P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                                      P3.ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x),
                                                  Exec.Stark.SingleViolatesOrUnbalancedTensorPrunedSpongeJ1Zk s₀
                                                    P3.GoldilocksExt3.starkModel sys key.hidingParams (79 / 256)
                                                    P3.DomainSep.saltLen l' f
                                                    (P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                      (output out.1).1 (output out.1).2))
                                            (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                              P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1
                                                (output a).2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                              3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_lookups_fast_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fieldLift_sq : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.ultraCompact400KBZk →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            (∀ c ∈ sys.circuits, c.LookupsPlain) →
              sys.FixedOk →
                sys.HeightOk →
                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                    4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                        3 * P3.Goldilocks.order ^ 3 →
                      4 * 2 ^ 128 *
                            (10 *
                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                          3 * P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                              3 * P3.Goldilocks.order ^ 3 →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                              have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier
                                    (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                  ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    adv.QueryBound Q →
                                      ∀ (output : A → ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                        (output out.1).2 =
                                                      true) ∧
                                                ¬Exec.Stark.OneShardStatementHoldsFieldLiftZk
                                                    P3.GoldilocksExt3.starkModel sys P.bounds
                                                    (Exec.Stark.SAttemptPrunedZk.preamble
                                                      (P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                        (output out.1).1 (output out.1).2)))
                                            (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                              P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1
                                                (output a).2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                              3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_fieldLift_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_sq : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.ultraCompact400KBZk →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            (∀ c ∈ sys.circuits, c.LookupsPlain) →
              sys.FixedOk →
                sys.HeightOk →
                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                    4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                        3 * P3.Goldilocks.order ^ 3 →
                      4 * 2 ^ 128 *
                            (10 *
                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                          3 * P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                              3 * P3.Goldilocks.order ^ 3 →
                            Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                              P.statementChecks = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                  have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                      ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                        adv.QueryBound Q →
                                          ∀ (output : A → ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                            (output out.1).2 =
                                                          true) ∧
                                                    ¬Exec.Stark.OneShardStatementHoldsIntZk P3.GoldilocksExt3.starkModel
                                                        sys P.bounds
                                                        (Exec.Stark.SAttemptPrunedZk.preamble
                                                          (P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                            (output out.1).1 (output out.1).2)))
                                                (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                  P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1
                                                    (output a).2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                  3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_field_base_sq : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.ultraCompact400KBZk →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            (∀ c ∈ sys.circuits, c.LookupsPlain) →
              sys.FixedOk →
                sys.HeightOk →
                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                    4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                        3 * P3.Goldilocks.order ^ 3 →
                      4 * 2 ^ 128 *
                            (10 *
                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                          3 * P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                              3 * P3.Goldilocks.order ^ 3 →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                              have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier
                                    (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                  ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    adv.QueryBound Q →
                                      ∀ (output : A → ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                        (output out.1).2 =
                                                      true) ∧
                                                ¬Exec.Stark.OneShardStatementHoldsFieldLiftBaseZk
                                                    P3.GoldilocksExt3.starkModel sys P.bounds
                                                    (Exec.Stark.SAttemptPrunedZk.preamble
                                                      (P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                        (output out.1).1 (output out.1).2)))
                                            (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                              P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1
                                                (output a).2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                              3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_field_base_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_base_sq : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.ultraCompact400KBZk →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            (∀ c ∈ sys.circuits, c.LookupsPlain) →
              sys.FixedOk →
                sys.HeightOk →
                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                    4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                        3 * P3.Goldilocks.order ^ 3 →
                      4 * 2 ^ 128 *
                            (10 *
                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                          3 * P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                              3 * P3.Goldilocks.order ^ 3 →
                            Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                              P.statementChecks = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                  have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                      ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                        adv.QueryBound Q →
                                          ∀ (output : A → ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                            (output out.1).2 =
                                                          true) ∧
                                                    ¬Exec.Stark.OneShardStatementHoldsIntBaseZk
                                                        P3.GoldilocksExt3.starkModel sys P.bounds
                                                        (Exec.Stark.SAttemptPrunedZk.preamble
                                                          (P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                            (output out.1).1 (output out.1).2)))
                                                (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                  P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1
                                                    (output a).2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                  3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_int_base_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_field_base_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.ultraCompact400KBZk →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            (∀ c ∈ sys.circuits, c.LookupsPlain) →
              sys.FixedOk →
                sys.HeightOk →
                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                    4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                        3 * P3.Goldilocks.order ^ 3 →
                      4 * 2 ^ 128 *
                            (10 *
                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                          3 * P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                              3 * P3.Goldilocks.order ^ 3 →
                            Stark.Admissible.constraintsPlainOk sys = true →
                              ∀ (s₀ : P3.Digest),
                                have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  P3.ByteLink.ComputesByteVerifier
                                      (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                    ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                      adv.QueryBound Q →
                                        ∀ (output : A → ByteArray × ByteArray),
                                          Oracle.OracleComp.prob
                                              (fun out l =>
                                                (∃ G,
                                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                        List.dlookup x l = some y → G x = y) ∧
                                                      P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                          (output out.1).2 =
                                                        true) ∧
                                                  ¬Exec.Stark.OneShardStatementHoldsFieldPlainBaseZk
                                                      P3.GoldilocksExt3.starkModel sys P3.Goldilocks.toZMod P.bounds
                                                      (Exec.Stark.SAttemptPrunedZk.preamble
                                                        (P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                          (output out.1).1 (output out.1).2)))
                                              (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1
                                                  (output a).2)
                                              [] ≤
                                            ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_field_base_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_int_base_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {key : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeZkKey vkBytes = some key →
    key.toSystem = some sys →
      P.fri = FriParams.ultraCompact400KBZk →
        key.key.params.logBlowup = 4 →
          0 < sys.fri.maxLogArity →
            (∀ c ∈ sys.circuits, c.LookupsPlain) →
              sys.FixedOk →
                sys.HeightOk →
                  Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                    4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                        3 * P3.Goldilocks.order ^ 3 →
                      4 * 2 ^ 128 *
                            (10 *
                              (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                          3 * P3.Goldilocks.order ^ 3 →
                        4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤ 3 * P3.Goldilocks.order ^ 3 →
                          4 * 2 ^ 128 * (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                              3 * P3.Goldilocks.order ^ 3 →
                            Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                              P.statementChecks = true →
                                Stark.Admissible.constraintsPlainOk sys = true →
                                  ∀ (s₀ : P3.Digest),
                                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                    have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                    ∃ verifyM,
                                      P3.ByteLink.ComputesByteVerifier
                                          (fun G a => P.singleCheckZkOf G key sys a.claims a.proof) N verifyM ∧
                                        ∀ (A : Type) (adv : Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                          adv.QueryBound Q →
                                            ∀ (output : A → ByteArray × ByteArray),
                                              Oracle.OracleComp.prob
                                                  (fun out l =>
                                                    (∃ G,
                                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                            List.dlookup x l = some y → G x = y) ∧
                                                          P.verifyCompactZkBytesOf G vkBytes (output out.1).1
                                                              (output out.1).2 =
                                                            true) ∧
                                                      ¬Exec.Stark.OneShardStatementHoldsIntPlainBaseZk
                                                          P3.GoldilocksExt3.starkModel sys P3.Goldilocks.toZMod P.bounds
                                                          (Exec.Stark.SAttemptPrunedZk.preamble
                                                            (P3.CompactZkTransfer.compactZkSingleOf key.compactShape
                                                              (output out.1).1 (output out.1).2)))
                                                  (P3.ByteLink.byteExperiment verifyM adv fun a =>
                                                    P3.CompactZkTransfer.compactZkSingleOf key.compactShape (output a).1
                                                      (output a).2)
                                                  [] ≤
                                                ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128) +
                                                    3 * ↑(12 * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  P3.ByteLinkHybrid.hybridLoss 12 N Q
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_plain_int_base_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_sq : ∀ {P : Stark.Profile} {k₀ : P3.Wire.ZkKey}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                P.fri = FriParams.ultraCompact400KBZk →
                  k₀.key.params.logBlowup = 4 →
                    0 < sys.fri.maxLogArity →
                      (∀ c ∈ sys.circuits, c.LookupsPlain) →
                        sys.FixedOk →
                          sys.HeightOk →
                            Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                              4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                  3 * P3.Goldilocks.order ^ 3 →
                                4 * 2 ^ 128 *
                                      (10 *
                                        (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                          Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                    3 * P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      ∀ (s₀ : P3.Digest),
                                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                        have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                        have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                        ∃ verifyM,
                                          P3.ByteLink.ComputesByteVerifier
                                              (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T) (NT + N)
                                              verifyM ∧
                                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                              (Q : ℕ),
                                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                ∀ (output : A → ByteArray × ByteArray),
                                                  Oracle.OracleComp.prob
                                                      (fun out l =>
                                                        (∃ G,
                                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                List.dlookup x l = some y → G x = y) ∧
                                                              P.verifyCompactZkBytesOf G
                                                                  (P3.Wire.encodeZkKey
                                                                    (P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                  (output out.1.2).1 (output out.1.2).2 =
                                                                true) ∧
                                                          ¬Exec.Stark.OneShardStatementHoldsFieldFixedZk
                                                              P3.GoldilocksExt3.starkModel sys T
                                                              (Exec.Stark.SAttemptPrunedZk.preamble
                                                                (P3.CompactZkTransfer.compactZkSingleOf
                                                                  (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                                  (output out.1.2).1 (output out.1.2).2)))
                                                      (P3.ByteLink.byteExperiment verifyM
                                                        (P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv) fun p =>
                                                        (p.1,
                                                          P3.CompactZkTransfer.compactZkSingleOf
                                                            (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                            (output p.2).1 (output p.2).2))
                                                      [] ≤
                                                    ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                        3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                      P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_sq : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                P.fri = FriParams.ultraCompact400KBZk →
                  k₀.key.params.logBlowup = 4 →
                    0 < sys.fri.maxLogArity →
                      (∀ c ∈ sys.circuits, c.LookupsPlain) →
                        sys.FixedOk →
                          sys.HeightOk →
                            Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                              4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                  3 * P3.Goldilocks.order ^ 3 →
                                4 * 2 ^ 128 *
                                      (10 *
                                        (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                          Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                    3 * P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      Stark.Admissible.constraintsPlainOk sys = true →
                                        ∀ (s₀ : P3.Digest),
                                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                          have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                          ∃ verifyM,
                                            P3.ByteLink.ComputesByteVerifier
                                                (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T) (NT + N)
                                                verifyM ∧
                                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyCompactZkBytesOf G
                                                                    (P3.Wire.encodeZkKey
                                                                      (P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬Exec.Stark.OneShardStatementHoldsFieldPlainFixedZk
                                                                P3.GoldilocksExt3.starkModel sys T
                                                                (Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (P3.CompactZkTransfer.compactZkSingleOf
                                                                    (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (P3.ByteLink.byteExperiment verifyM
                                                          (P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv) fun p =>
                                                          (p.1,
                                                            P3.CompactZkTransfer.compactZkSingleOf
                                                              (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_base_sq : ∀ {P : Stark.Profile} {k₀ : P3.Wire.ZkKey}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                P.fri = FriParams.ultraCompact400KBZk →
                  k₀.key.params.logBlowup = 4 →
                    0 < sys.fri.maxLogArity →
                      (∀ c ∈ sys.circuits, c.LookupsPlain) →
                        sys.FixedOk →
                          sys.HeightOk →
                            Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                              4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                  3 * P3.Goldilocks.order ^ 3 →
                                4 * 2 ^ 128 *
                                      (10 *
                                        (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                          Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                    3 * P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      ∀ (s₀ : P3.Digest),
                                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                        have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                        have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                        ∃ verifyM,
                                          P3.ByteLink.ComputesByteVerifier
                                              (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T) (NT + N)
                                              verifyM ∧
                                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                              (Q : ℕ),
                                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                ∀ (output : A → ByteArray × ByteArray),
                                                  Oracle.OracleComp.prob
                                                      (fun out l =>
                                                        (∃ G,
                                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                List.dlookup x l = some y → G x = y) ∧
                                                              P.verifyCompactZkBytesOf G
                                                                  (P3.Wire.encodeZkKey
                                                                    (P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                  (output out.1.2).1 (output out.1.2).2 =
                                                                true) ∧
                                                          ¬Exec.Stark.OneShardStatementHoldsFieldFixedBaseZk
                                                              P3.GoldilocksExt3.starkModel sys T
                                                              (Exec.Stark.SAttemptPrunedZk.preamble
                                                                (P3.CompactZkTransfer.compactZkSingleOf
                                                                  (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                                  (output out.1.2).1 (output out.1.2).2)))
                                                      (P3.ByteLink.byteExperiment verifyM
                                                        (P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv) fun p =>
                                                        (p.1,
                                                          P3.CompactZkTransfer.compactZkSingleOf
                                                            (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                            (output p.2).1 (output p.2).2))
                                                      [] ≤
                                                    ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                        3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                      P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_base_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_fieldLift_sq : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                P.fri = FriParams.ultraCompact400KBZk →
                  k₀.key.params.logBlowup = 4 →
                    0 < sys.fri.maxLogArity →
                      (∀ c ∈ sys.circuits, c.LookupsPlain) →
                        sys.FixedOk →
                          sys.HeightOk →
                            Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                              4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                  3 * P3.Goldilocks.order ^ 3 →
                                4 * 2 ^ 128 *
                                      (10 *
                                        (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                          Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                    3 * P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      ∀ (s₀ : P3.Digest),
                                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                        have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                        have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                        ∃ verifyM,
                                          P3.ByteLink.ComputesByteVerifier
                                              (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T) (NT + N)
                                              verifyM ∧
                                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                              (Q : ℕ),
                                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                ∀ (output : A → ByteArray × ByteArray),
                                                  Oracle.OracleComp.prob
                                                      (fun out l =>
                                                        (∃ G,
                                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                List.dlookup x l = some y → G x = y) ∧
                                                              P.verifyCompactZkBytesOf G
                                                                  (P3.Wire.encodeZkKey
                                                                    (P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                  (output out.1.2).1 (output out.1.2).2 =
                                                                true) ∧
                                                          ¬Exec.Stark.OneShardStatementHoldsFieldLiftFixedZk
                                                              P3.GoldilocksExt3.starkModel sys T P.bounds
                                                              (Exec.Stark.SAttemptPrunedZk.preamble
                                                                (P3.CompactZkTransfer.compactZkSingleOf
                                                                  (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                                  (output out.1.2).1 (output out.1.2).2)))
                                                      (P3.ByteLink.byteExperiment verifyM
                                                        (P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv) fun p =>
                                                        (p.1,
                                                          P3.CompactZkTransfer.compactZkSingleOf
                                                            (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                            (output p.2).1 (output p.2).2))
                                                      [] ≤
                                                    ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                        3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                      P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_fieldLift_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_sq : ∀ {P : Stark.Profile} {k₀ : P3.Wire.ZkKey}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                P.fri = FriParams.ultraCompact400KBZk →
                  k₀.key.params.logBlowup = 4 →
                    0 < sys.fri.maxLogArity →
                      (∀ c ∈ sys.circuits, c.LookupsPlain) →
                        sys.FixedOk →
                          sys.HeightOk →
                            Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                              4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                  3 * P3.Goldilocks.order ^ 3 →
                                4 * 2 ^ 128 *
                                      (10 *
                                        (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                          Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                    3 * P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                                        P.statementChecks = true →
                                          ∀ (s₀ : P3.Digest),
                                            have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                            have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                            have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                            ∃ verifyM,
                                              P3.ByteLink.ComputesByteVerifier
                                                  (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T) (NT + N)
                                                  verifyM ∧
                                                ∀ (A : Type)
                                                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray),
                                                      Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyCompactZkBytesOf G
                                                                      (P3.Wire.encodeZkKey
                                                                        (P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2 =
                                                                    true) ∧
                                                              ¬Exec.Stark.OneShardStatementHoldsIntFixedZk
                                                                  P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                  (Exec.Stark.SAttemptPrunedZk.preamble
                                                                    (P3.CompactZkTransfer.compactZkSingleOf
                                                                      (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                                      (output out.1.2).1 (output out.1.2).2)))
                                                          (P3.ByteLink.byteExperiment verifyM
                                                            (P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv)
                                                            fun p =>
                                                            (p.1,
                                                              P3.CompactZkTransfer.compactZkSingleOf
                                                                (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                                (output p.2).1 (output p.2).2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_base_sq : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                P.fri = FriParams.ultraCompact400KBZk →
                  k₀.key.params.logBlowup = 4 →
                    0 < sys.fri.maxLogArity →
                      (∀ c ∈ sys.circuits, c.LookupsPlain) →
                        sys.FixedOk →
                          sys.HeightOk →
                            Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                              4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                  3 * P3.Goldilocks.order ^ 3 →
                                4 * 2 ^ 128 *
                                      (10 *
                                        (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                          Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                    3 * P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      ∀ (s₀ : P3.Digest),
                                        have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                        have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                        have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                        ∃ verifyM,
                                          P3.ByteLink.ComputesByteVerifier
                                              (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T) (NT + N)
                                              verifyM ∧
                                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                              (Q : ℕ),
                                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                ∀ (output : A → ByteArray × ByteArray),
                                                  Oracle.OracleComp.prob
                                                      (fun out l =>
                                                        (∃ G,
                                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                List.dlookup x l = some y → G x = y) ∧
                                                              P.verifyCompactZkBytesOf G
                                                                  (P3.Wire.encodeZkKey
                                                                    (P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                  (output out.1.2).1 (output out.1.2).2 =
                                                                true) ∧
                                                          ¬Exec.Stark.OneShardStatementHoldsFieldLiftFixedBaseZk
                                                              P3.GoldilocksExt3.starkModel sys T P.bounds
                                                              (Exec.Stark.SAttemptPrunedZk.preamble
                                                                (P3.CompactZkTransfer.compactZkSingleOf
                                                                  (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                                  (output out.1.2).1 (output out.1.2).2)))
                                                      (P3.ByteLink.byteExperiment verifyM
                                                        (P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv) fun p =>
                                                        (p.1,
                                                          P3.CompactZkTransfer.compactZkSingleOf
                                                            (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                            (output p.2).1 (output p.2).2))
                                                      [] ≤
                                                    ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                        3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                      P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_field_base_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_base_sq : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                P.fri = FriParams.ultraCompact400KBZk →
                  k₀.key.params.logBlowup = 4 →
                    0 < sys.fri.maxLogArity →
                      (∀ c ∈ sys.circuits, c.LookupsPlain) →
                        sys.FixedOk →
                          sys.HeightOk →
                            Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                              4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                  3 * P3.Goldilocks.order ^ 3 →
                                4 * 2 ^ 128 *
                                      (10 *
                                        (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                          Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                    3 * P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                                        P.statementChecks = true →
                                          ∀ (s₀ : P3.Digest),
                                            have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                            have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                            have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                            ∃ verifyM,
                                              P3.ByteLink.ComputesByteVerifier
                                                  (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T) (NT + N)
                                                  verifyM ∧
                                                ∀ (A : Type)
                                                  (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                    ∀ (output : A → ByteArray × ByteArray),
                                                      Oracle.OracleComp.prob
                                                          (fun out l =>
                                                            (∃ G,
                                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                    List.dlookup x l = some y → G x = y) ∧
                                                                  P.verifyCompactZkBytesOf G
                                                                      (P3.Wire.encodeZkKey
                                                                        (P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                      (output out.1.2).1 (output out.1.2).2 =
                                                                    true) ∧
                                                              ¬Exec.Stark.OneShardStatementHoldsIntFixedBaseZk
                                                                  P3.GoldilocksExt3.starkModel sys T P.bounds
                                                                  (Exec.Stark.SAttemptPrunedZk.preamble
                                                                    (P3.CompactZkTransfer.compactZkSingleOf
                                                                      (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                                      (output out.1.2).1 (output out.1.2).2)))
                                                          (P3.ByteLink.byteExperiment verifyM
                                                            (P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv)
                                                            fun p =>
                                                            (p.1,
                                                              P3.CompactZkTransfer.compactZkSingleOf
                                                                (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                                (output p.2).1 (output p.2).2))
                                                          [] ≤
                                                        ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                            3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                          P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_int_base_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_sq : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                P.fri = FriParams.ultraCompact400KBZk →
                  k₀.key.params.logBlowup = 4 →
                    0 < sys.fri.maxLogArity →
                      (∀ c ∈ sys.circuits, c.LookupsPlain) →
                        sys.FixedOk →
                          sys.HeightOk →
                            Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                              4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                  3 * P3.Goldilocks.order ^ 3 →
                                4 * 2 ^ 128 *
                                      (10 *
                                        (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                          Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                    3 * P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      Stark.Admissible.constraintsPlainOk sys = true →
                                        ∀ (s₀ : P3.Digest),
                                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                          have NT := Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                          have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                          ∃ verifyM,
                                            P3.ByteLink.ComputesByteVerifier
                                                (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T) (NT + N)
                                                verifyM ∧
                                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                (Q : ℕ),
                                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                  ∀ (output : A → ByteArray × ByteArray),
                                                    Oracle.OracleComp.prob
                                                        (fun out l =>
                                                          (∃ G,
                                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                  List.dlookup x l = some y → G x = y) ∧
                                                                P.verifyCompactZkBytesOf G
                                                                    (P3.Wire.encodeZkKey
                                                                      (P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                    (output out.1.2).1 (output out.1.2).2 =
                                                                  true) ∧
                                                            ¬Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk
                                                                P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                                P.bounds
                                                                (Exec.Stark.SAttemptPrunedZk.preamble
                                                                  (P3.CompactZkTransfer.compactZkSingleOf
                                                                    (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                                    (output out.1.2).1 (output out.1.2).2)))
                                                        (P3.ByteLink.byteExperiment verifyM
                                                          (P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv) fun p =>
                                                          (p.1,
                                                            P3.CompactZkTransfer.compactZkSingleOf
                                                              (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                              (output p.2).1 (output p.2).2))
                                                        [] ≤
                                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                          3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                        P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_field_base_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_sq : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.key.wireOk = true →
    k₀.randomizerWidth < 65536 →
      k₀.minLogDegree < 65536 →
        (P3.KeygenZk.zkKeyWith k₀ default).check = true →
          (P3.KeygenZk.zkKeyWith k₀ default).toSystem = some sys →
            Exec.Stark.fixedTraceOkZk sys T = true →
              ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                P.fri = FriParams.ultraCompact400KBZk →
                  k₀.key.params.logBlowup = 4 →
                    0 < sys.fri.maxLogArity →
                      (∀ c ∈ sys.circuits, c.LookupsPlain) →
                        sys.FixedOk →
                          sys.HeightOk →
                            Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                              4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                  3 * P3.Goldilocks.order ^ 3 →
                                4 * 2 ^ 128 *
                                      (10 *
                                        (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                          Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                    3 * P3.Goldilocks.order ^ 3 →
                                  4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                                        P.statementChecks = true →
                                          Stark.Admissible.constraintsPlainOk sys = true →
                                            ∀ (s₀ : P3.Digest),
                                              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                              have NT :=
                                                Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                              have SQ := Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                              ∃ verifyM,
                                                P3.ByteLink.ComputesByteVerifier
                                                    (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k₀ sys T)
                                                    (NT + N) verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      ∀ (output : A → ByteArray × ByteArray),
                                                        Oracle.OracleComp.prob
                                                            (fun out l =>
                                                              (∃ G,
                                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                      List.dlookup x l = some y → G x = y) ∧
                                                                    P.verifyCompactZkBytesOf G
                                                                        (P3.Wire.encodeZkKey
                                                                          (P3.KeygenZk.zkKeyWith k₀ out.1.1))
                                                                        (output out.1.2).1 (output out.1.2).2 =
                                                                      true) ∧
                                                                ¬Exec.Stark.OneShardStatementHoldsIntPlainFixedBaseZk
                                                                    P3.GoldilocksExt3.starkModel sys T
                                                                    P3.Goldilocks.toZMod P.bounds
                                                                    (Exec.Stark.SAttemptPrunedZk.preamble
                                                                      (P3.CompactZkTransfer.compactZkSingleOf
                                                                        (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                                        (output out.1.2).1 (output out.1.2).2)))
                                                            (P3.ByteLink.byteExperiment verifyM
                                                              (P3.VerifyBytesZkKeyed.keyedAdversaryZk k₀ sys T adv)
                                                              fun p =>
                                                              (p.1,
                                                                P3.CompactZkTransfer.compactZkSingleOf
                                                                  (P3.KeygenZk.zkKeyWith k₀ default).compactShape
                                                                  (output p.2).1 (output p.2).2))
                                                            [] ≤
                                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                              3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                            P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_keyed_plain_int_base_sq

/-! ## Hiding compact proofs for imported keys -/

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytesOf_congr_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytesOf_congr_key

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_field_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_field_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_sq

/-- info: 'Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytesOf_congr_key : ∀ {P : Stark.Profile}
  {G : P3.DomainSep.KeyedInput → P3.Digest} {vkBytes vkBytes' : ByteArray} {k : P3.Wire.ZkKey},
  P3.Wire.decodeZkKey vkBytes = some k →
    P3.Wire.decodeZkKey vkBytes' = some k →
      (∀ (claimsBytes proofBytes : ByteArray),
          P.verifyBytesZkSingleOf G vkBytes claimsBytes proofBytes =
            P.verifyBytesZkSingleOf G vkBytes' claimsBytes proofBytes) →
        ∀ (claimsBytes compactBytes : ByteArray),
          P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
            P.verifyCompactZkBytesOf G vkBytes' claimsBytes compactBytes
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytesOf_congr_key

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_field_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    P.fri = FriParams.ultraCompact400KBZk →
                      k.key.params.logBlowup = 4 →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 *
                                            (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          ∀ (s₀ : P3.Digest),
                                            P3.KeygenZk.keygenZk k sys T = k ∧
                                              Oracle.OracleComp.run P3.keyedBlake3
                                                    (P3.VerifyBytesZkKeyed.keygenRootZk sys T) =
                                                  P3.KeygenZk.fixedRootZk sys T ∧
                                                (∀ {A Att : Type}
                                                    (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                                    (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                    (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                                    (l : Oracle.Log P3.ByteOracle.ByteAns),
                                                    (P3.ByteLink.byteExperiment verifyM
                                                            (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                                                            attempt).Outcome
                                                        [] out l →
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                                          List.dlookup x l = some y → P3.keyedBlake3 x = y) →
                                                        P3.KeygenZk.zkKeyWith k out.1.1 = k) ∧
                                                  (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                      (claimsBytes compactBytes : ByteArray),
                                                      P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
                                                        P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                          compactBytes) ∧
                                                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                    have NT :=
                                                      Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys T;
                                                    have SQ :=
                                                      Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                    ∃ verifyM,
                                                      P3.ByteLink.ComputesByteVerifier
                                                          (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                          (NT + N) verifyM ∧
                                                        ∀ (A : Type)
                                                          (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                          (Q : ℕ),
                                                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                            ∀ (output : A → ByteArray × ByteArray),
                                                              Oracle.OracleComp.prob
                                                                  (fun out l =>
                                                                    (∃ G,
                                                                        (∀ (x : P3.DomainSep.KeyedInput)
                                                                            (y : P3.Digest),
                                                                            List.dlookup x l = some y → G x = y) ∧
                                                                          P.verifyCompactZkBytesOf G
                                                                              (P3.Wire.encodeZkKey
                                                                                (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                              (output out.1.2).1 (output out.1.2).2 =
                                                                            true) ∧
                                                                      ¬Exec.Stark.OneShardStatementHoldsFieldFixedZk
                                                                          P3.GoldilocksExt3.starkModel sys T
                                                                          (Exec.Stark.SAttemptPrunedZk.preamble
                                                                            (P3.CompactZkTransfer.compactZkSingleOf
                                                                              (P3.KeygenZk.zkKeyWith k
                                                                                  default).compactShape
                                                                              (output out.1.2).1 (output out.1.2).2)))
                                                                  (P3.ByteLink.byteExperiment verifyM
                                                                    (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                                                                    fun p =>
                                                                    (p.1,
                                                                      P3.CompactZkTransfer.compactZkSingleOf
                                                                        (P3.KeygenZk.zkKeyWith k default).compactShape
                                                                        (output p.2).1 (output p.2).2))
                                                                  [] ≤
                                                                ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                    3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                      2 ^ 257 +
                                                                  P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_field_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    P.fri = FriParams.ultraCompact400KBZk →
                      k.key.params.logBlowup = 4 →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 *
                                            (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          Stark.Admissible.constraintsPlainOk sys = true →
                                            ∀ (s₀ : P3.Digest),
                                              P3.KeygenZk.keygenZk k sys T = k ∧
                                                Oracle.OracleComp.run P3.keyedBlake3
                                                      (P3.VerifyBytesZkKeyed.keygenRootZk sys T) =
                                                    P3.KeygenZk.fixedRootZk sys T ∧
                                                  (∀ {A Att : Type}
                                                      (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                      (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                                      (l : Oracle.Log P3.ByteOracle.ByteAns),
                                                      (P3.ByteLink.byteExperiment verifyM
                                                              (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                                                              attempt).Outcome
                                                          [] out l →
                                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                                            List.dlookup x l = some y → P3.keyedBlake3 x = y) →
                                                          P3.KeygenZk.zkKeyWith k out.1.1 = k) ∧
                                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                        (claimsBytes compactBytes : ByteArray),
                                                        P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
                                                          P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                            compactBytes) ∧
                                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                      have NT :=
                                                        Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys
                                                          T;
                                                      have SQ :=
                                                        Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                      ∃ verifyM,
                                                        P3.ByteLink.ComputesByteVerifier
                                                            (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                            (NT + N) verifyM ∧
                                                          ∀ (A : Type)
                                                            (adv :
                                                              ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                            (Q : ℕ),
                                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                              ∀ (output : A → ByteArray × ByteArray),
                                                                Oracle.OracleComp.prob
                                                                    (fun out l =>
                                                                      (∃ G,
                                                                          (∀ (x : P3.DomainSep.KeyedInput)
                                                                              (y : P3.Digest),
                                                                              List.dlookup x l = some y → G x = y) ∧
                                                                            P.verifyCompactZkBytesOf G
                                                                                (P3.Wire.encodeZkKey
                                                                                  (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                                (output out.1.2).1 (output out.1.2).2 =
                                                                              true) ∧
                                                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainFixedZk
                                                                            P3.GoldilocksExt3.starkModel sys T
                                                                            (Exec.Stark.SAttemptPrunedZk.preamble
                                                                              (P3.CompactZkTransfer.compactZkSingleOf
                                                                                (P3.KeygenZk.zkKeyWith k
                                                                                    default).compactShape
                                                                                (output out.1.2).1 (output out.1.2).2)))
                                                                    (P3.ByteLink.byteExperiment verifyM
                                                                      (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T
                                                                        adv)
                                                                      fun p =>
                                                                      (p.1,
                                                                        P3.CompactZkTransfer.compactZkSingleOf
                                                                          (P3.KeygenZk.zkKeyWith k default).compactShape
                                                                          (output p.2).1 (output p.2).2))
                                                                    [] ≤
                                                                  ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                      3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                        2 ^ 257 +
                                                                    P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_sq

/--
info: @P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_sq : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.ZkKey} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeZkKey vkBytes = some k →
    k.key.wireOk = true →
      k.randomizerWidth < 65536 →
        k.minLogDegree < 65536 →
          k.check = true →
            k.toSystem = some sys →
              Exec.Stark.fixedTraceOkZk sys T = true →
                k.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk sys T] →
                  ((List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome) = true →
                    P.fri = FriParams.ultraCompact400KBZk →
                      k.key.params.logBlowup = 4 →
                        0 < sys.fri.maxLogArity →
                          (∀ c ∈ sys.circuits, c.LookupsPlain) →
                            sys.FixedOk →
                              sys.HeightOk →
                                Stark.Admissible.boundsMax sys P.bounds < P3.Goldilocks.order →
                                  4 * 2 ^ 128 * (10 * (2 * Exec.Stark.itemBound sys P.bounds.toBounds)) ≤
                                      3 * P3.Goldilocks.order ^ 3 →
                                    4 * 2 ^ 128 *
                                          (10 *
                                            (2 * Exec.Stark.itemBound sys P.bounds.toBounds *
                                              Exec.Stark.lenBound sys P.bounds.toBounds)) ≤
                                        3 * P3.Goldilocks.order ^ 3 →
                                      4 * 2 ^ 128 * (10 * (Exec.Stark.constraintBound sys 3 - 1)) ≤
                                          3 * P3.Goldilocks.order ^ 3 →
                                        4 * 2 ^ 128 *
                                              (10 * Exec.Stark.zetaBoundZkMasked sys + Exec.Stark.cosetBoundZk sys) ≤
                                            3 * P3.Goldilocks.order ^ 3 →
                                          Stark.Admissible.constraintsPlainOk sys = true →
                                            ∀ (s₀ : P3.Digest),
                                              P3.KeygenZk.keygenZk k sys T = k ∧
                                                Oracle.OracleComp.run P3.keyedBlake3
                                                      (P3.VerifyBytesZkKeyed.keygenRootZk sys T) =
                                                    P3.KeygenZk.fixedRootZk sys T ∧
                                                  (∀ {A Att : Type}
                                                      (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                      (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                                      (l : Oracle.Log P3.ByteOracle.ByteAns),
                                                      (P3.ByteLink.byteExperiment verifyM
                                                              (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T adv)
                                                              attempt).Outcome
                                                          [] out l →
                                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                                            List.dlookup x l = some y → P3.keyedBlake3 x = y) →
                                                          P3.KeygenZk.zkKeyWith k out.1.1 = k) ∧
                                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                        (claimsBytes compactBytes : ByteArray),
                                                        P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
                                                          P.verifyCompactZkBytesOf G (P3.Wire.encodeZkKey k) claimsBytes
                                                            compactBytes) ∧
                                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries 1;
                                                      have NT :=
                                                        Exec.Stark.fixedRootQueriesZk P3.GoldilocksExt3.starkModel sys
                                                          T;
                                                      have SQ :=
                                                        Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                                      ∃ verifyM,
                                                        P3.ByteLink.ComputesByteVerifier
                                                            (P3.VerifyBytesZkSingleKeyed.fixedSingleCheckZkOf P k sys T)
                                                            (NT + N) verifyM ∧
                                                          ∀ (A : Type)
                                                            (adv :
                                                              ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                            (Q : ℕ),
                                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                              ∀ (output : A → ByteArray × ByteArray),
                                                                Oracle.OracleComp.prob
                                                                    (fun out l =>
                                                                      (∃ G,
                                                                          (∀ (x : P3.DomainSep.KeyedInput)
                                                                              (y : P3.Digest),
                                                                              List.dlookup x l = some y → G x = y) ∧
                                                                            P.verifyCompactZkBytesOf G
                                                                                (P3.Wire.encodeZkKey
                                                                                  (P3.KeygenZk.zkKeyWith k out.1.1))
                                                                                (output out.1.2).1 (output out.1.2).2 =
                                                                              true) ∧
                                                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainFixedBaseZk
                                                                            P3.GoldilocksExt3.starkModel sys T
                                                                            P3.Goldilocks.toZMod P.bounds
                                                                            (Exec.Stark.SAttemptPrunedZk.preamble
                                                                              (P3.CompactZkTransfer.compactZkSingleOf
                                                                                (P3.KeygenZk.zkKeyWith k
                                                                                    default).compactShape
                                                                                (output out.1.2).1 (output out.1.2).2)))
                                                                    (P3.ByteLink.byteExperiment verifyM
                                                                      (P3.VerifyBytesZkKeyed.keyedAdversaryZk k sys T
                                                                        adv)
                                                                      fun p =>
                                                                      (p.1,
                                                                        P3.CompactZkTransfer.compactZkSingleOf
                                                                          (P3.KeygenZk.zkKeyWith k default).compactShape
                                                                          (output p.2).1 (output p.2).2))
                                                                    [] ≤
                                                                  ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128) +
                                                                      3 * ↑(12 * (NT + Q + (NT + N)) + SQ + NT) ^ 2 /
                                                                        2 ^ 257 +
                                                                    P3.ByteLinkHybrid.hybridLoss 12 (NT + N) (NT + Q)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyCompactZkBytes.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_sq

end Cryptix.CertiFRI.Audit128.CompactCodec
