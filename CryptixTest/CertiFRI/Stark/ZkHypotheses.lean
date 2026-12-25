import Cryptix.CertiFRI.Stark.AdmissibleZk
import Cryptix.CertiFRI.P3.KeygenZk
import CryptixTest.CertiFRI.Stark.StatementHypotheses
import CryptixTest.CertiFRI.Stark.V6ZkSingle

/-!
# The hypotheses of the hiding soundness theorems on real proofs

The byte-level soundness theorems of the hiding verifiers take their hypotheses on the decoded
hiding key, its system (`ZkKey.toSystem`), the fixed traces and the profile. Each is a `Bool`
check or a decidable proposition; the numeric ones are the checks of
`Cryptix/CertiFRI/Stark/AdmissibleZk.lean` (`Admissible.numericOkZk`, `constraintsNumericOkZk`), which
`CryptixProofs/CertiFRI/Exec/Stark/AdmissibleZkSound.lean` turns into the hypotheses `hC`, `hZ`, `hB`,
`hG` and `hNp`, and the key checks of `System.admissible` (`hfixed`, `hheightOk`, `hplain`). This
file evaluates every one of them on the proofs made by multi-stark at
`FriParams.ultraCompact400KBZk` and checks that the byte-level verifiers accept them:

* `v6-zk-bytes/ultra_compact_400kb_zk` (`V6ZkBytes.ultraCompact`): three circuits active in one
  shard, the second the fixed table `(i, i²)`, `i = 1, …, 512`; the hypotheses of
  `verifyBytesZk_soundness_v6zk{,_sq}`, `verifyBytesZk_soundness_v6zk_oneShard{,_sq}`,
  `verifyBytesZk_oneShard_soundness_v6zk_{field,plain_field}_sq` and
  `verifyBytesZk_oneShard_soundness_v6zk_keyed_{field,plain_field}_sq`;
* `v6-zk-single/ultra_compact_400kb_zk` (`V6ZkSingle.ultraCompact`): the same circuits in a single
  hiding proof; the hypotheses of `verifyBytesZkSingle_soundness_v6zk{,_lookups}{,_sq}`.

The height hypothesis of the ideal theorems (`maxLogDegree + 5 ≤ 31`) is not a hypothesis of the
byte theorems: the system of a hiding key has `maxLogDegree = twoAdicity - 2 - logBlowup`, `26`
here (`ZkKey.toSystem`), and the shape check rejects every taller trace. It is evaluated below as
well.

The other fixtures of both directories have toy FRI parameters (`8` queries); no headline theorem
is about them, which is checked last.
-/

namespace CryptixTest.CertiFRI.Stark.ZkHypotheses

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.FixedKeygen
  Cryptix.CertiFRI.P3.KeygenZk
open CryptixTest.CertiFRI.Stark.StatementHypotheses
open Cryptix.CertiFRI.Stark.KeyChecks (fixedTraceOk)

/-- A placeholder system, for a key that has none. -/
def noSystem : System Goldilocks Digest :=
  { circuits := #[], preprocessedCommit := none, preprocessedIndices := #[],
    fri := FriParams.ultraCompact400KBZk, maxLogDegree := 0 }

/-- The numeric and key checks of the hiding theorems at `ultraCompact400KBZk` (Johnson list size
`L = 10` over `p ^ 3`), with the value of each. -/
def systemChecks (P : Profile) (key : ZkKey) (sys : System Goldilocks Digest) :
    List (String × Bool) :=
  [ ("P.fri = FriParams.ultraCompact400KBZk", P.fri == FriParams.ultraCompact400KBZk),
    ("sys.fri = P.fri", sys.fri == P.fri),
    ("key.key.params.logBlowup = 4", key.key.params.logBlowup == 4),
    ("0 < sys.fri.maxLogArity", decide (0 < sys.fri.maxLogArity)),
    ("sys.FixedOk (Admissible.fixedOk)", Admissible.fixedOk sys),
    ("sys.HeightOk (Admissible.heightOk)", Admissible.heightOk sys),
    ("∀ c ∈ sys.circuits, c.LookupsPlain (Admissible.lookupsPlainOk)",
      Admissible.lookupsPlainOk sys),
    ("hC, hZ, hNp (Admissible.constraintsNumericOkZk p 3 10)",
      Admissible.constraintsNumericOkZk Goldilocks.order 3 10 P.bounds sys),
    ("hB, hG, hC, hZ, hNp (Admissible.numericOkZk p 3 10)",
      Admissible.numericOkZk Goldilocks.order 3 10 P.bounds sys),
    ("Admissible.constraintsPlainOk sys (plain forms)", Admissible.constraintsPlainOk sys) ]

/-- The height of the hiding system and the height condition of the ideal theorems. -/
def heights (sys : System Goldilocks Digest) : List (String × Bool) :=
  [ ("sys.maxLogDegree = 26", sys.maxLogDegree == 26),
    ("sys.maxLogDegree + 5 ≤ 31", decide (sys.maxLogDegree + 5 ≤ 31)),
    ("first domain 2 ^ (maxLogDegree + 1 + logBlowup) = 2 ^ 31",
      sys.maxLogDegree + 1 + sys.fri.logBlowup == 31) ]

/-! ## The batch fixture -/

def batchFixture : V6ZkBytes.Fixture := V6ZkBytes.ultraCompact

/-- The profile of the batch theorems: the fixture's sizes, one shard. -/
def batchProfile : Profile := V6ZkBytes.profile batchFixture

/-- The concrete profile `Profile.ultraCompact400KBZk` at the fixture's sizes. -/
def batchProfileUltra : Profile := Profile.ultraCompact400KBZk batchFixture.bounds

def batchKey : ZkKey := (decodeZkKey batchFixture.system).get!

def batchSys : System Goldilocks Digest := batchKey.toSystem.getD noSystem

/-- The fixed traces of the key: none for circuits `0` and `2`, the table `(i, i²)` of `512`
rows for circuit `1`. -/
def batchFixedTrace : FixedTrace Goldilocks :=
  #[#[], (Array.range 512).map fun r =>
      #[Goldilocks.ofNat (r + 1), Goldilocks.ofNat ((r + 1) ^ 2)],
    #[]]

/-- The system read with the blowup of the doubled coset (`System.zkFixedView`), against which
`fixedTraceOkZk` checks the fixed traces. -/
def batchZkFixedView : System Goldilocks Digest :=
  { batchSys with fri := { batchSys.fri with logBlowup := batchSys.fri.logBlowup + 1 } }

/-- The root the key commits to. -/
def batchRoot : Digest := (batchKey.key.preprocessedCommit.bind fun cap => cap[0]?).getD default

/-- The hypotheses of the keyed theorems on the template `k₀ = batchKey`, with the value of
each. That the root is `KeygenZk.fixedRootZk sys T` is not evaluated here: `fixedEntry`
interpolates each of the `2 ^ 14` points of the extension from the `512` rows, too slow for the
interpreter; `CryptixTest/CertiFRI/Stark/KeygenZk.lean` checks the same computation on a key of `32`
rows. -/
def keyedChecks : List (String × Bool) :=
  [ ("k₀.key.wireOk", batchKey.key.wireOk),
    ("k₀.randomizerWidth < 65536", decide (batchKey.randomizerWidth < 65536)),
    ("k₀.minLogDegree < 65536", decide (batchKey.minLogDegree < 65536)),
    ("(zkKeyWith k₀ default).check", (zkKeyWith batchKey default).check),
    ("(zkKeyWith k₀ default).toSystem = some sys",
      (zkKeyWith batchKey default).toSystem.isSome),
    ("fixedTraceOkZk sys T", fixedTraceOk batchZkFixedView batchFixedTrace),
    ("some circuit has a fixed trace (hfix1)",
      (List.range batchSys.circuits.size).any fun ci =>
        (batchSys.preprocessedIndices.getD ci none).isSome),
    ("P.bounds.shards = 1", batchProfile.bounds.shards == 1),
    ("the key bytes are those of zkKeyWith k₀ d for its root d",
      encodeZkKey (zkKeyWith batchKey batchRoot) == batchFixture.system) ]

#guard (decodeZkKey batchFixture.system).isSome
#guard batchKey.toSystem.isSome
#guard batchSys.preprocessedIndices == #[none, some 0, none]

#guard (systemChecks batchProfile batchKey batchSys).all (·.2)
#guard (systemChecks batchProfileUltra batchKey batchSys).all (·.2)
#guard batchProfile.bounds.shards == 1
#guard (heights batchSys).all (·.2)
#guard keyedChecks.all (·.2)
#guard V6ZkBytes.accepts batchProfile batchFixture
#guard batchProfileUltra.verifyBytesZk batchFixture.system batchFixture.claims
  batchFixture.messages batchFixture.proof

#eval systemChecks batchProfile batchKey batchSys ++ heights batchSys ++ keyedChecks

/-! ## The single-proof fixture -/

def singleFixture : V6ZkSingle.Fixture := V6ZkSingle.ultraCompact

def singleProfile : Profile := V6ZkSingle.profile singleFixture

def singleKey : ZkKey := (decodeZkKey singleFixture.system).get!

def singleSys : System Goldilocks Digest := singleKey.toSystem.getD noSystem

#guard (decodeZkKey singleFixture.system).isSome
#guard singleKey.toSystem.isSome
#guard (systemChecks singleProfile singleKey singleSys).all (·.2)
#guard (heights singleSys).all (·.2)
#guard V6ZkSingle.accepts singleProfile singleFixture

#eval systemChecks singleProfile singleKey singleSys ++ heights singleSys

/-! ## The height cap

A key whose system had the height of multi-stark's earlier hiding configuration,
`twoAdicity - 1 - logBlowup = 27`, would fail the height condition of the ideal theorems. -/

#guard !decide (twoAdicity - 1 - batchKey.key.params.logBlowup + 5 ≤ 31)

/-! ## The toy fixtures

The other fixtures are not at `ultraCompact400KBZk`, nor at the binary `v6` parameters of
`soundness_verifyBatchTensorPrunedSpongeJZkBin_v6_569_closed` (`128` queries, query proof of work
`20`). -/

#guard [V6ZkBytes.single, V6ZkBytes.threeCircuit, V6ZkBytes.threeCircuit8ary,
    V6ZkBytes.twoShard].all fun f =>
  f.fri != FriParams.ultraCompact400KBZk && decide (f.fri.numQueries < 128)
#guard [V6ZkSingle.oneCircuit, V6ZkSingle.threeCircuit, V6ZkSingle.threeCircuit8ary].all fun f =>
  f.fri != FriParams.ultraCompact400KBZk && decide (f.fri.numQueries < 128)

end CryptixTest.CertiFRI.Stark.ZkHypotheses
