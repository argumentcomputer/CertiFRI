import CryptixTest.CertiFRI.Stark.V6ZkShapeOraclePerRows

/-!
# The published sums and the fixed-trace DEEP terms of the engines in the verifier's format

The engines of `WholeProofZkHeadlinePerN.lean` (`algHonest3N`, `algDummyN`, `algLay2N`) publish
`n` sums, the `P = n - 1` masked sums followed by the public zero, and the prover absorbs them in
the second message, after the digest of the lookup commitment and before `α` (`starkRunO`:
`.digest c₂ :: accs.map .ext`). The honest engine folds in the DEEP quotients of the fixed
columns of every layer (`fixDeep`). On every fixture:

* the model's published-sum count `accsPer` is the number `n` of active circuits and the real
  proof's `intermediateAccumulators.size`, and the real proof's last sum is zero;
* the second absorbed message of the model, read as the kinds of its observations, is the real
  `secondMessage`: the digest at offset `0`, the `n` sums at offsets `1, …, n`; the absorbed
  messages up to `α` (the first and the second) have the real lengths;
* the reduced openings of the model with the fixed columns are the real ones, and on the
  fixtures with fixed columns they differ from those without.

Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkShapeOracleAccsN

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ZkShapeOracle
open Cryptix.CertiFRI.P3.ZkConcreteChecks
open CryptixTest.CertiFRI.Stark.V6ZkSingle (Fixture fixtures)
open CryptixTest.CertiFRI.Stark.V6ZkShapeOracle (real)
open CryptixTest.CertiFRI.Stark.V6ZkShapeOraclePerRows (modelRows)

/-- The kind of an observation: base element, extension element, digest. -/
def kindOf {F EF D : Type} : Observation F EF D → Nat
  | .base _ => 0
  | .ext _ => 1
  | .digest _ => 2

/-- The decoded proof of a fixture. -/
def proofOf (f : Fixture) : Option Wire.ZkShardProof := Wire.decodeZkSingle f.proof

/-- The kinds of the model's second message: the digest of the lookup commitment, then the
`accsPer` published sums. -/
def modelSecond (active : Array Bool) : List Nat :=
  2 :: List.replicate (accsPer active) 1

/-- The kinds of the real second message. -/
def realSecond (p : Wire.ZkShardProof) : List Nat :=
  (secondMessage (F := Goldilocks) p).map kindOf

/-- The offsets of the published sums in a message of kinds. -/
def sumOffsets (m : List Nat) : List Nat :=
  (m.zipIdx.filter fun x => x.1 == 1).map (·.2)

/-! ## The number of published sums -/

#guard fixtures.all fun f => match proofOf f with
  | some p => accsPer p.active == nAct p.active &&
      p.intermediateAccumulators.size == nAct p.active
  | none => false

#guard fixtures.all fun f => match proofOf f with
  | some p => p.intermediateAccumulators.back? == some GoldilocksExt3.zero
  | none => false

#guard fixtures.all fun f =>
  (real f).isSome && (real f).map (·.accs) == (modelRows f true).map (·.accs)

/-! ## The second absorbed message, before `α` -/

#guard fixtures.all fun f => match proofOf f with
  | some p => modelSecond p.active == realSecond p
  | none => false

#guard fixtures.all fun f => match proofOf f with
  | some p => sumOffsets (modelSecond p.active) == (List.range (nAct p.active)).map (· + 1) &&
      sumOffsets (realSecond p) == (List.range (nAct p.active)).map (· + 1)
  | none => false

#guard fixtures.all fun f =>
  (real f).isSome && (real f).map (·.absorb.take 2) == (modelRows f true).map (·.absorb.take 2)

/-! ## The reduced openings with the fixed columns -/

#guard fixtures.all fun f =>
  (real f).isSome && (real f).map (·.rollIns) == (modelRows f true).map (·.rollIns)

#guard fixtures.map (fun f => (real f).map (·.rollIns) != (modelRows f false).map (·.rollIns)) ==
  [false, true, true, true]

/-! ## The values on the fixtures -/

#guard fixtures.map (fun f => (proofOf f).map fun p => (realSecond p).length) ==
  [some 2, some 4, some 4, some 4]

end CryptixTest.CertiFRI.Stark.V6ZkShapeOracleAccsN
