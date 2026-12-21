import CertiFriProofs.P3.ByteLinkPinned

/-!
# Axiom pins for the pinned byte link (`P3/ByteLinkPinned.lean`)

* The pinned batch verifier against a byte-level oracle and its equality with the executable
  pinned verifier at keyed BLAKE3.
* `Profile.verifyBytesPinnedOf`, its equality with `Profile.verifyBytesPinned` at keyed BLAKE3,
  and what its acceptance means (decoding, FRI parameters, coverage, the byte-level check).
* The byte-level soundness statement for binary profiles at `(logBlowup 2, ≥ 128 queries,
  query proof of work 20)`, from `ByteLinkPinned.ByteLinkObligationPinned`.

`ByteLinkPinned.ByteLinkObligationPinned` is a definition, not a theorem, and is not pinned;
`verifyBytesPinned_soundness_v6_569` is an implication from it.
-/

namespace CertiFri.Audit128.ByteLinkPinned

/-- info: 'CertiFri.P3.ByteOracle.verifyBatchPinnedOf_keyedDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteOracle.verifyBatchPinnedOf_keyedDigest

/-- info: 'CertiFri.Stark.Profile.verifyBatchPinned_eq_keyedDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Profile.verifyBatchPinned_eq_keyedDigest

/-- info: 'CertiFri.Stark.Profile.verifyBytesPinnedOf_keyedDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Profile.verifyBytesPinnedOf_keyedDigest

/-- info: 'CertiFri.Stark.Profile.verifyBytesPinnedOf_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.Stark.Profile.verifyBytesPinnedOf_accepts

/-- info: 'CertiFri.P3.ByteLinkPinned.verifyBytesPinned_soundness_v6_569' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CertiFri.P3.ByteLinkPinned.verifyBytesPinned_soundness_v6_569

end CertiFri.Audit128.ByteLinkPinned
