import Cryptix.CertiFRI.P3.ZkFreshChecks
import CryptixTest.CertiFRI.Stark.V6Bytes

/-!
# The freshness checks on the keys of the hiding single-proof fixtures

`Cryptix.CertiFRI.P3.ZkFreshChecks.freshChecks` (the fixed tree has a height group, its public salts are
pairwise distinct, its height groups fit a salt table) evaluated on the keys of the
`three_circuit`, `three_circuit_8ary` and `ultra_compact_400kb_zk` hiding single-proof fixtures
(`V6ZkSingle.lean`), whose circuit `1` is the fixed table of `n` rows `(i, i²)`,
`i = 1, …, n` (`n = 32`, `128`, `512`), as in `KeygenZkFixtures.lean`. The fixed trees have one
height group each, of `2 ^ 8`, `2 ^ 10` and `2 ^ 14` leaves.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkFreshChecks

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.FixedKeygen Cryptix.CertiFRI.P3.ZkFreshChecks
open CryptixTest.CertiFRI.Stark.V6Bytes (ofCharCodes)

/-- The fixed traces of the fixtures: circuit `1` is the table of `n` rows `(i, i²)`. -/
def tableTrace (n : Nat) : FixedTrace Goldilocks :=
  #[#[], (Array.range n).map (fun r => #[Goldilocks.ofNat (r + 1), Goldilocks.ofNat ((r + 1) ^ 2)]),
    #[]]

def threeCircuitKey : ByteArray :=
  include_bytes "../vectors/stark/v6-zk-single/three_circuit/system.bin"

def threeCircuit8aryKey : ByteArray :=
  include_bytes "../vectors/stark/v6-zk-single/three_circuit_8ary/system.bin"

def ultraKey : ByteArray :=
  include_bytes "../vectors/stark/v6-zk-single/ultra_compact_400kb_zk/system.bin"

#guard fixedHeights threeCircuitKey (tableTrace 32) == some [8]
#guard fixedHeights threeCircuit8aryKey (tableTrace 128) == some [10]
#guard fixedHeights ultraKey (tableTrace 512) == some [14]

#guard freshChecks threeCircuitKey (tableTrace 32) 32 (2 ^ 31)
#guard freshChecks threeCircuit8aryKey (tableTrace 128) 32 (2 ^ 31)
#guard freshChecks ultraKey (tableTrace 512) 32 (2 ^ 31)

end CryptixTest.CertiFRI.Stark.V6ZkFreshChecks
