import Cryptix.CertiFRI.Stark.VerifierWeak
import Cryptix.CertiFRI.P3.VerifyBytes

/-!
# The byte-level verifier without the quotient-domain bound

`Profile.verifyBytes` with the shape check `shapeOkWeak` (`Cryptix/CertiFRI/Stark/PinnedWeak.lean`) in
place of `shapeOk` in every shard: it does not ask that the quotient domain of an active circuit
with a trace of `2 ^ k` rows, of `2 ^ k · quotientDegree` points, be within the system's
`maxLogDegree`; it asks only that the trace domain is. Everything else, the decoding, the checks
of the key and of the preamble, the transcript and the opening proofs, is that of
`Profile.verifyBytes`, which this file does not change.

* `Profile.verifyBatchWith qlog`, `Profile.verifyBytesWith qlog`: the STARK verifier and the
  byte-level verifier of a profile with the shape check `shapeOkWith qlog`; at `quotientLog` they
  are `Profile.verifyBatch` and `Profile.verifyBytes` (`Profile.verifyBytes_eq_with`).
* `Profile.verifyBatchWeak`, `Profile.verifyBytesWeak`: the same at `fun _ => 0`.
-/

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- `Profile.verifyBatch` with the shape check `shapeOkWith qlog`. -/
def Profile.verifyBatchWith (qlog : Circuit Goldilocks → Nat) (P : Profile)
    (init : ChallengerState) (sys : System Goldilocks Digest) (b : Batch) : Bool :=
  if P.multiArity then
    verifyBatchTensorMultiArityWith qlog v6InputMmcs v6FriMmcs challenger3V6Batch init sys b
  else
    verifyBatchTensorWith qlog v6InputMmcs v6FriMmcs challenger3V6Batch init sys b

/-- `Profile.verifyBytes` with the shape check `shapeOkWith qlog`. -/
def Profile.verifyBytesWith (qlog : Circuit Goldilocks → Nat) (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  if P.zk then false
  else
    match decodeKey vkBytes with
    | none => false
    | some key =>
      match key.toSystem with
      | none => false
      | some sys =>
        if sys.fri ≠ P.fri then false
        else
          match decodeClaims claimsBytes, decodeMessages messagesBytes, decodeBatch proofBytes with
          | some expected, some msgs, some b =>
            P.preambleOk sys b
              && P.verifyBatchWith qlog (v6BatchInit key) sys b
              && carriesStatement b expected msgs
              && P.statementAdmitted sys expected msgs
          | _, _, _ => false

/-- **The STARK verifier of a profile without the quotient-domain bound.** -/
def Profile.verifyBatchWeak (P : Profile) (init : ChallengerState)
    (sys : System Goldilocks Digest) (b : Batch) : Bool :=
  P.verifyBatchWith (fun _ => 0) init sys b

/-- **The byte-level verifier of a profile without the quotient-domain bound**:
`Profile.verifyBytes` with `shapeOkWeak` in place of `shapeOk` in every shard. -/
def Profile.verifyBytesWeak (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  P.verifyBytesWith (fun _ => 0) vkBytes claimsBytes messagesBytes proofBytes

/-- `Profile.verifyBatch` is `Profile.verifyBatchWith quotientLog`. -/
theorem Profile.verifyBatch_eq_with (P : Profile) (init : ChallengerState)
    (sys : System Goldilocks Digest) (b : Batch) :
    P.verifyBatch init sys b = P.verifyBatchWith quotientLog init sys b :=
  rfl

/-- `Profile.verifyBytes` is `Profile.verifyBytesWith quotientLog`. -/
theorem Profile.verifyBytes_eq_with (P : Profile)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    P.verifyBytes vkBytes claimsBytes messagesBytes proofBytes =
      P.verifyBytesWith quotientLog vkBytes claimsBytes messagesBytes proofBytes :=
  rfl

end Cryptix.CertiFRI.Stark
