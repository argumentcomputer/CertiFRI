import Cryptix.CertiFRI.P3.CompactWeak
import CryptixTest.CertiFRI.Stark.CompactChecked
import CryptixTest.CertiFRI.Stark.OneShardPresetHypotheses

/-! # Unpinned one-shard and compact single-proof fixtures without the quotient-domain bound -/

namespace CryptixTest.CertiFRI.Stark.WeakBytes

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire CryptixTest.CertiFRI.Stark.V6Bytes
open UnpinnedOneShardHypotheses (binProfile unpinnedOneShard)

#guard OneShardPresetHypotheses.cases.all fun (_, c) =>
  (OneShardPresetHypotheses.profile c).verifyBytesWeak c.fixture.system c.fixture.claims
    (messagesOf c.fixture) c.fixture.proof

#guard CompactChecked.presets.all fun (_, fri, noFixed, fixed) =>
  let P := Compact.profile fri false
  [noFixed, fixed].all fun f => P.verifyCompactSingleBytesWeak f.system f.claims f.single

#guard !(Compact.profile FriParams.compact400KBBalanced false).verifyCompactSingleBytesWeak
  Compact.balanced.system Compact.balanced.claims ByteArray.empty

#guard !binProfile.verifyBytesWeak
  unpinnedOneShard.system ByteArray.empty
  (messagesOf unpinnedOneShard) unpinnedOneShard.proof

/-- The one-shard binary fixture has trace height four and a circuit with two quotient chunks. -/
def batchAtHeight (maxLogDegree : Nat) : Option (Bool × Bool) := do
  let f := unpinnedOneShard
  let key ← decodeKey f.system
  let sys ← key.toSystem
  let b ← decodeBatch f.proof
  let P := binProfile
  let sys' := { sys with maxLogDegree }
  return (P.verifyBatch (v6BatchInit key) sys' b,
    P.verifyBatchWith (fun _ => 0) (v6BatchInit key) sys' b)

#guard batchAtHeight 3 == some (true, true)
#guard batchAtHeight 2 == some (false, true)
#guard batchAtHeight 1 == some (false, false)

end CryptixTest.CertiFRI.Stark.WeakBytes
