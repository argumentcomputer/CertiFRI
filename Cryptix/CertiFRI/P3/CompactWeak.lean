import Cryptix.CertiFRI.P3.Compact
import Cryptix.CertiFRI.P3.VerifyBytesWeak

/-!
# The compact single-proof verifier without the quotient-domain bound

`Profile.verifyCompactSingleBytes` with the shape check `shapeOkWeak`
(`Cryptix/CertiFRI/Stark/PinnedWeak.lean`) in place of `shapeOk`: it does not ask that the quotient domain
of an active circuit with a trace of `2 ^ k` rows, of `2 ^ k · quotientDegree` points, be within
the system's `maxLogDegree`; it asks only that the trace domain is. Everything else, the decoding,
the checks of the key and of the preamble, the transcript and the opening proof, is that of
`Profile.verifyCompactSingleBytes`, which this file does not change.

* `Profile.verifySingleWith qlog`, `Profile.singleCheckWith qlog`,
  `Profile.verifyCompactSingleBytesWith qlog`: the single-proof verifier, the check of a decoded
  single proof and the byte-level verifier of a profile with the shape check `shapeOkWith qlog`;
  at `quotientLog` they are the shipped ones (`Profile.verifyCompactSingleBytes_eq_with`).
* `Profile.verifySingleWeak`, `Profile.singleCheckWeak`, `Profile.verifyCompactSingleBytesWeak`:
  the same at `fun _ => 0`.
-/

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- `Profile.verifySingle` with the shape check `shapeOkWith qlog`. -/
def Profile.verifySingleWith (qlog : Circuit Goldilocks → Nat) (P : Profile)
    (init : ChallengerState) (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (p : ShardProof) : Bool :=
  if P.multiArity then
    verifyTensorMultiArityWith qlog v6InputMmcs v6FriMmcs challenger3V6Single init sys claims p
  else
    verifyTensorWith qlog v6InputMmcs v6FriMmcs challenger3V6Single init sys claims p

/-- `Profile.singleCheck` with the shape check `shapeOkWith qlog`. -/
def Profile.singleCheckWith (qlog : Circuit Goldilocks → Nat) (P : Profile) (key : Key)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks)) (p : ShardProof) : Bool :=
  P.preambleChecks sys (oneShardBatch claims p)
    && P.verifySingleWith qlog (v6SingleInit key) sys claims p

/-- `Profile.verifyCompactSingleBytes` with the shape check `shapeOkWith qlog`. -/
def Profile.verifyCompactSingleBytesWith (qlog : Circuit Goldilocks → Nat) (P : Profile)
    (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  if P.zk || P.stage1Pinning then false
  else
    match decodeKey vkBytes with
    | none => false
    | some key =>
      match key.toSystem with
      | none => false
      | some sys =>
        if sys.fri ≠ P.fri then false
        else
          match decodeClaims claimsBytes, decodeCompactV6 key.compactShape compactBytes with
          | some claims, some p =>
            P.singleCheckWith qlog key sys claims p && P.statementAdmitted sys claims #[]
          | _, _ => false

/-- **The single-proof verifier of a profile without the quotient-domain bound.** -/
def Profile.verifySingleWeak (P : Profile) (init : ChallengerState)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks)) (p : ShardProof) : Bool :=
  P.verifySingleWith (fun _ => 0) init sys claims p

/-- The check of a decoded single proof without the quotient-domain bound. -/
def Profile.singleCheckWeak (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (claims : Array (Array Goldilocks)) (p : ShardProof) : Bool :=
  P.singleCheckWith (fun _ => 0) key sys claims p

/-- **The byte-level verifier of compact single proofs without the quotient-domain bound**:
`Profile.verifyCompactSingleBytes` with `shapeOkWeak` in place of `shapeOk`. -/
def Profile.verifyCompactSingleBytesWeak (P : Profile)
    (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  P.verifyCompactSingleBytesWith (fun _ => 0) vkBytes claimsBytes compactBytes

/-- `Profile.verifySingle` is `Profile.verifySingleWith quotientLog`. -/
theorem Profile.verifySingle_eq_with (P : Profile) (init : ChallengerState)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks)) (p : ShardProof) :
    P.verifySingle init sys claims p = P.verifySingleWith quotientLog init sys claims p :=
  rfl

/-- `Profile.singleCheck` is `Profile.singleCheckWith quotientLog`. -/
theorem Profile.singleCheck_eq_with (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (claims : Array (Array Goldilocks)) (p : ShardProof) :
    P.singleCheck key sys claims p = P.singleCheckWith quotientLog key sys claims p :=
  rfl

/-- `Profile.verifyCompactSingleBytes` is `Profile.verifyCompactSingleBytesWith quotientLog`. -/
theorem Profile.verifyCompactSingleBytes_eq_with (P : Profile)
    (vkBytes claimsBytes compactBytes : ByteArray) :
    P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes =
      P.verifyCompactSingleBytesWith quotientLog vkBytes claimsBytes compactBytes :=
  rfl

end Cryptix.CertiFRI.Stark
