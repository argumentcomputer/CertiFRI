import CryptixTest.CertiFRI.Stark.V6ZkWholeProofZk

/-!
# The per-mask count on the presets and the fixture

`Proofs/CryptixProofs/CertiFRI/Exec/Zk/WholeProofMaskFloor.lean` proves the per-mask count of
`HidingHeightsMask.HGoodM`, `3 + |MPtsP p| + 1 ≤ 2 N_lm` with `|MPtsP p| ≤ 3 q`, from the floor
`minZkLogDegree q 3 a` of `ZkKey.check`, for any number of heights. This file evaluates the
arithmetic `3 + 3 q + 1 ≤ 2 · 2 ^ minZkLogDegree q 3 a` at the three hiding presets, and on the
fixture `v6-zk-single/ultra_compact_400kb_zk` at its smallest active height. The count does not
depend on the number of heights, so it covers batches with a layer at every log height from the
floor to `twoAdicity - 2 - logBlowup`.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkMaskCount

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open CryptixTest.CertiFRI.Stark.V6ZkWholeProofZk (systemBytes proofBytes hidingPresets)

/-- The per-mask count at the floor of a preset. -/
def maskCountAtFloor (f : FriParams) : Bool :=
  decide (3 + 3 * f.numQueries + 1 ≤ 2 * 2 ^ minZkLogDegree f.numQueries 3 f.maxLogArity)

#guard maskCountAtFloor FriParams.ultraCompact400KBZk

#guard maskCountAtFloor FriParams.compact400KBBalanced

/-- The third hiding preset, `FriParams.compact400KBFast`. -/
def fastParams : FriParams :=
  { logBlowup := 4, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 62,
    commitPowBits := 0, queryPowBits := 24 }

#guard maskCountAtFloor fastParams

#guard hidingPresets.all maskCountAtFloor

/-- The per-mask count on the fixture, at its smallest active height. -/
def fixtureMaskCount : Bool :=
  match decodeZkKey systemBytes, decodeZkSingle proofBytes with
  | some key, some p =>
    let q := key.key.params.numQueries
    let minLog := p.logDegrees.toList.foldr min 64
    decide (0 < p.logDegrees.size) && decide (3 + 3 * q + 1 ≤ 2 * 2 ^ minLog)
  | _, _ => false

#guard fixtureMaskCount

end CryptixTest.CertiFRI.Stark.V6ZkMaskCount
