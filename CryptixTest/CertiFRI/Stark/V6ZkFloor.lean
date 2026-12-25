import CryptixTest.CertiFRI.Stark.V6ZkWholeProofZk

/-!
# The trace-height floor of hiding proofs on the presets and the fixture

`Proofs/CryptixProofs/CertiFRI/Exec/Zk/WholeProofFloor.lean` derives the opening counts of
`HidingHeights.HGood` and of the first folding round of `ByteZk.FriGood` from the least log trace
height `minZkLogDegree q 3 a` that `ZkKey.check` imposes and `shapeOkZk` enforces. This file
evaluates that arithmetic:

* at the three hiding presets: the floor `q · 2 ^ max a 1 + 6 ≤ 2 ^ m`, the layer count
  `2 · 3 + 2 q ≤ 2 ^ m`, the first-round counts `3 + q + 1 ≤ 2 · 2 ^ m` and
  `2 ^ max a 1 · (2 + q) + 1 < 2 · 2 ^ m - 1`, and the mask count with `2 ^ (max a 1 + 1)`
  layers;
* the mask count when every log height from the floor to the largest log trace height
  `twoAdicity - 2 - logBlowup` holds a layer: it holds at `ultraCompact400KBZk` and fails at
  `compact400KBBalanced` and at the third preset, so the floor alone does not give
  `HGood.mask_count`;
* on the fixture `v6-zk-single/ultra_compact_400kb_zk`: the decoded key's least log trace height
  is `minZkLogDegree` of its parameters, every active log trace height is at least it, and the
  floor holds at every active height.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkFloor

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open CryptixTest.CertiFRI.Stark.V6ZkWholeProofZk (systemBytes proofBytes hidingPresets)

/-- The log of the floor of a preset. -/
def floorLog (f : FriParams) : Nat := minZkLogDegree f.numQueries 3 f.maxLogArity

/-- The number of log heights from the floor to the largest log trace height of a hiding key. -/
def maxLayers (f : FriParams) : Nat := twoAdicity - 2 - f.logBlowup - floorLog f + 1

/-- The counts the floor gives at a preset. -/
def paramChecks (f : FriParams) : List (String × Bool) :=
  let q := f.numQueries
  let a := max f.maxLogArity 1
  let N := 2 ^ floorLog f
  [ ("floor q·2^a + 6 ≤ 2^m", decide (q * 2 ^ a + 6 ≤ N)),
    ("count 2·3 + 2q ≤ 2^m", decide (2 * 3 + 2 * q ≤ N)),
    ("hD 3 + q + 1 ≤ 2·2^m", decide (3 + q + 1 ≤ 2 * N)),
    ("hEdeg 2^a·(2 + q) + 1 < 2·2^m - 1", decide (2 ^ a * (2 + q) + 1 < 2 * N - 1)),
    ("mask with 2^(a+1) layers", decide (3 + 2 ^ (a + 1) * q + 1 ≤ 2 * N)) ]

/-- The mask count when every log height from the floor holds a layer. -/
def maskAllHeights (f : FriParams) : Bool :=
  decide (3 + maxLayers f * f.numQueries + 1 ≤ 2 * 2 ^ floorLog f)

#guard hidingPresets.all fun f => (paramChecks f).all (·.2)

#guard hidingPresets.all fun f => floorLog f == 9

#guard hidingPresets.map maxLayers == [18, 18, 18]

#guard hidingPresets.map maskAllHeights == [true, false, false]

/-- The floor checks on a decoded key, its system and a proof. -/
def floorChecks (key : ZkKey) (sys : System Goldilocks Digest) (p : ZkShardProof) :
    List (String × Bool) :=
  let q := key.key.params.numQueries
  let a := max key.key.params.maxLogArity 1
  let logs := p.logDegrees.toList
  [ ("key.check", key.check),
    ("minLogDegree = minZkLogDegree",
      key.minLogDegree == minZkLogDegree q 3 key.key.params.maxLogArity),
    ("key parameters are the system's", q == sys.fri.numQueries
      && key.key.params.maxLogArity == sys.fri.maxLogArity),
    ("every active log height ≥ minLogDegree", logs.all fun k => decide (key.minLogDegree ≤ k)),
    ("floor at every active height", logs.all fun k => decide (q * 2 ^ a + 6 ≤ 2 ^ k)) ]

/-- The floor checks on the fixture; one failing entry if a decoding fails. -/
def fixtureChecks : List (String × Bool) :=
  match decodeZkKey systemBytes with
  | none => [("decodeZkKey", false)]
  | some key =>
    match key.toSystem with
    | none => [("ZkKey.toSystem", false)]
    | some sys =>
      match decodeZkSingle proofBytes with
      | none => [("decodeZkSingle", false)]
      | some p => floorChecks key sys p

#guard fixtureChecks.all (·.2)

end CryptixTest.CertiFRI.Stark.V6ZkFloor
