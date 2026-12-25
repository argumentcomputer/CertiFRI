import Cryptix.CertiFRI.Stark.PinnedWeak
import Cryptix.CertiFRI.P3.VerifyBytes

/-!
# The pinned byte-level verifier without the quotient-domain bound

`Profile.verifyBytesPinned` with the shape check `shapeOkWeak` (`Cryptix/CertiFRI/Stark/PinnedWeak.lean`)
in place of `shapeOk`: it does not ask that the quotient domain of an active circuit with a trace
of `2 ^ k` rows, of `2 ^ k · quotientDegree` points, be within the system's `maxLogDegree`; it asks
only that the trace domain is. Everything else, the decoding, the checks of the key and of the
preamble, the transcript and the opening proofs, is that of `Profile.verifyBytesPinned`, which this
file does not change.

* `Profile.verifyBatchPinnedWith qlog`, `Profile.verifyBytesPinnedWith qlog`: the pinned verifiers
  of a profile with the shape check `shapeOkWith qlog`; at `quotientLog` they are
  `Profile.verifyBatchPinned` and `Profile.verifyBytesPinned` (`Profile.verifyBytesPinned_eq_with`).
* `Profile.verifyBatchPinnedWeak`, `Profile.verifyBytesPinnedWeak`: the same at `fun _ => 0`.
-/

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- `Profile.verifyBatchPinned` with the shape check `shapeOkWith qlog`. -/
def Profile.verifyBatchPinnedWith (qlog : Circuit Goldilocks → Nat) (P : Profile)
    (init : ChallengerState) (sys : System Goldilocks Digest) (pb : PinnedBatch) : Bool :=
  if P.multiArity then
    _root_.Cryptix.CertiFRI.Stark.verifyBatchPinnedWith qlog true v6InputMmcs v6FriMmcs challenger3V6Batch
      init sys pb
  else
    _root_.Cryptix.CertiFRI.Stark.verifyBatchPinnedWith qlog false v6InputMmcs v6FriMmcs challenger3V6Batch
      init sys pb

/-- `Profile.verifyBytesPinned` with the shape check `shapeOkWith qlog`. -/
def Profile.verifyBytesPinnedWith (qlog : Circuit Goldilocks → Nat) (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  if P.zk || !P.stage1Pinning then false
  else
    match decodeKey vkBytes with
    | none => false
    | some key =>
      match key.toPinnedSystem with
      | none => false
      | some sys =>
        if sys.fri ≠ P.fri then false
        else
          match decodeClaims claimsBytes, decodeMessages messagesBytes,
            decodeBatchPinned proofBytes with
          | some expected, some msgs, some pb =>
            P.pinnedPreambleChecks sys pb.batch
              && P.verifyBatchPinnedWith qlog (v6BatchInit key) sys pb
              && carriesStatement pb.batch expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false

/-- **The pinned STARK verifier of a profile without the quotient-domain bound.** -/
def Profile.verifyBatchPinnedWeak (P : Profile) (init : ChallengerState)
    (sys : System Goldilocks Digest) (pb : PinnedBatch) : Bool :=
  P.verifyBatchPinnedWith (fun _ => 0) init sys pb

/-- **The pinned byte-level verifier of a profile without the quotient-domain bound**:
`Profile.verifyBytesPinned` with `shapeOkWeak` in place of `shapeOk` in every shard. -/
def Profile.verifyBytesPinnedWeak (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  P.verifyBytesPinnedWith (fun _ => 0) vkBytes claimsBytes messagesBytes proofBytes

/-- `Profile.verifyBatchPinned` is `Profile.verifyBatchPinnedWith quotientLog`. -/
theorem Profile.verifyBatchPinned_eq_with (P : Profile) (init : ChallengerState)
    (sys : System Goldilocks Digest) (pb : PinnedBatch) :
    P.verifyBatchPinned init sys pb = P.verifyBatchPinnedWith quotientLog init sys pb :=
  rfl

/-- `Profile.verifyBytesPinned` is `Profile.verifyBytesPinnedWith quotientLog`. -/
theorem Profile.verifyBytesPinned_eq_with (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes =
      P.verifyBytesPinnedWith quotientLog vkBytes claimsBytes messagesBytes proofBytes :=
  rfl

end Cryptix.CertiFRI.Stark
