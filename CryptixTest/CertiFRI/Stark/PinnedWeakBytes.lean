import CryptixTest.CertiFRI.Stark.V6Bytes
import Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak

/-!
# The pinned verifier without the quotient-domain bound on the pinned fixtures

`Profile.verifyBytesPinnedWeak` (`Cryptix/CertiFRI/P3/VerifyBytesPinnedWeak.lean`) accepts the pinned
fixtures that `Profile.verifyBytesPinned` accepts, at both arities, and rejects the fixture whose
shard proofs do not open the stage-1 columns at `z₀`.

The two verifiers differ only in the shape check. `pinned_three_shard` has traces of `2 ^ 2` rows
and a circuit with two quotient chunks, so its quotient domain has `2 ^ 3` points. With the
system's `maxLogDegree` lowered to `2`, the trace domains are within the bound and the quotient
domain is not: the STARK verifier without the quotient-domain bound accepts the batch, and the
shipped one rejects it. Nothing else of either verifier reads `maxLogDegree`.
-/

namespace CryptixTest.CertiFRI.Stark.PinnedWeakBytes

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire CryptixTest.CertiFRI.Stark.V6Bytes

/-- The weak pinned byte-level verifier of a profile on a fixture. -/
def weakAccepts (P : Profile) (f : Fixture) : Bool :=
  P.verifyBytesPinnedWeak f.system f.claims (messagesOf f) f.proof

#guard weakAccepts (profileOf multiCircuitFri pinnedThreeShard true) pinnedThreeShard
#guard weakAccepts (profileOf eightAryFri pinnedThreeShard8ary true) pinnedThreeShard8ary
#guard !weakAccepts (profileOf multiCircuitFri pinnedThreeShard true)
  { pinnedThreeShard with proof := noZ0Opening }

/-- The STARK verifiers with and without the quotient-domain bound on the batch of
`pinned_three_shard`, for its system with `maxLogDegree` replaced by `m`. -/
def withMaxLog (m : Nat) : Option (Bool × Bool) := do
  let P := profileOf multiCircuitFri pinnedThreeShard true
  let key ← decodeKey pinnedThreeShard.system
  let sys ← key.toPinnedSystem
  let pb ← decodeBatchPinned pinnedThreeShard.proof
  let sys' := { sys with maxLogDegree := m }
  return (P.verifyBatchPinned (v6BatchInit key) sys' pb,
    P.verifyBatchPinnedWeak (v6BatchInit key) sys' pb)

#guard withMaxLog 3 == some (true, true)
#guard withMaxLog 2 == some (false, true)
#guard withMaxLog 1 == some (false, false)

end CryptixTest.CertiFRI.Stark.PinnedWeakBytes
