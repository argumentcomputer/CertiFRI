import Cryptix.CertiFRI.P3.ZkConcreteChecks
import CryptixTest.CertiFRI.Stark.V6ZkSingle

/-!
# The key conditions of the concrete zero-knowledge theorem on the hiding single-proof fixtures

`Cryptix.CertiFRI.P3.ZkConcreteChecks.keyOkBytes` evaluated on the keys and proofs of the
`three_circuit`, `three_circuit_8ary` and `ultra_compact_400kb_zk` fixtures (`V6ZkSingle.lean`),
three active circuits each, so `P = 2` published sums, with `fuel = 0` and `nF = 32` salted
FRI rounds.

The degree bound of the numerators with blinded columns of degree `2 N - 1` holds from `S = 11`
quotient slices on these keys (circuit `0` has node degree `2` and lookup groups of two), and
fails at `S = 10`. With `P = 1` the count of published sums is wrong. The one-circuit fixture has
a single layer, so the check fails there.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkConcrete

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkConcreteChecks
open CryptixTest.CertiFRI.Stark.V6ZkSingle (Fixture oneCircuit threeCircuit threeCircuit8ary ultraCompact)

/-- The check on a fixture with `S` slices and `P` published sums. -/
def check (f : Fixture) (S P : Nat) : Bool := keyOkBytes f.system f.proof S P 0 32

#guard check threeCircuit 11 2
#guard check threeCircuit8ary 11 2
#guard check ultraCompact 11 2

#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f => !check f 10 2
#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f => !check f 11 1
#guard !check oneCircuit 11 0

/-- The circuit conditions that do not read the trace heights, on every circuit of the key. -/
def circuitsOk (f : Fixture) : Bool :=
  match Wire.decodeZkKey f.system with
  | some k => (k.toSystem.map circuitsB).getD false
  | none => false

#guard [threeCircuit, threeCircuit8ary, ultraCompact].all circuitsOk

end CryptixTest.CertiFRI.Stark.V6ZkConcrete
