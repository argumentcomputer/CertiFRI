import CertiFriProofs.P3.CompleteFinalProfiles
import CertiFriTest.Stark.UnpinnedOneShardHypotheses

/-!
# The runnable hypotheses of the final completeness theorems on real fixtures

`verifyBytesPinned_complete_final_v6`, `verifyBytes_complete_final_ep1UltraZk` and
`verifyBytes_complete_final_ep1Balanced` (`P3/CompleteFinalProfiles.lean`) take `Bool` checks on
the key, the profile, the fixed traces and the witness. This file evaluates each of them, with
the definitions the theorems use, on keys and proofs written by multi-stark
(`CertiFriTest/Stark/V6Bytes.lean`, `UnpinnedOneShardHypotheses.lean`):

* `pinned_three_shard` at `v6PinnedProfile`: two circuits, the second with the fixed table
  `(i, i ^ 2)`, `i = 1, …, 4`, three shards, pinned, at `FriParams.v6Binary`;
* `ep1_ultra_one_shard` at `ep1UltraZkProfile`: one circuit without fixed trace, one shard,
  at `FriParams.ultraCompact400KBZk`;
* `ep1_balanced` at `ep1BalancedProfile`: one circuit, one shard. Its key has a final polynomial
  of one coefficient (`ep1BalancedFri`), not the `256` of `FriParams.compact400KBBalanced`, so
  the check `decide (sys.fri = FriParams.compact400KBBalanced)` fails on it, and every other
  check holds.

A batch witness carries, besides its main traces, the activation bitmaps, log trace heights and
claims of its shards and the messages of the batch; the honest proof's preamble carries the same
(`preambleView_honestPreamble`). The checks on the witness read only those, so they are evaluated
on the witness `witnessOf` whose shape is that of the fixture's proof (its main traces, which no
check reads, are empty). The conditions that read the traces (`ZerosHold`, `Balanced`) are the
definition of a satisfying witness and are not runnable checks.
-/

namespace CertiFri.Audit128.CompleteFinalFixtures

open CertiFri CertiFri.Stark CertiFri.Exec.Stark CertiFri.P3 CertiFri.P3.Wire
  CertiFri.P3.HonestWire CertiFri.P3.HonestChecks CertiFri.P3.HonestRunBound
  CertiFri.P3.CompleteFinal
open CertiFriTest.Stark.V6Bytes CertiFriTest.Stark.StatementHypotheses
  CertiFriTest.Stark.UnpinnedOneShardHypotheses

/-- The shard witness with the shape of a shard header and no main trace. -/
def shardOf (h : ShardHeader Goldilocks Digest) : ShardWitness Goldilocks :=
  ⟨h.active, h.logDegrees, fun _ _ => #[], h.claims⟩

/-- The batch witness with the shape of a preamble. -/
def witnessOf (pre : BatchPreamble Goldilocks Digest) : BatchWitness Goldilocks :=
  ⟨pre.headers.map shardOf, pre.messages⟩

/-- An empty system, the value of a failed decoding. -/
def noSys : System Goldilocks Digest :=
  { circuits := #[], preprocessedCommit := none, preprocessedIndices := #[],
    fri := FriParams.v6Binary, maxLogDegree := 0 }

/-- The checks on a key's system and the fixed traces: the profile's FRI parameters `fri`,
`System.FixedOk`, the ranks of the fixed traces, plain lookups and zeros, the width of the lookup
trace, and the shape of `T`. -/
def keyChecks (sys : System Goldilocks Digest) (fri : FriParams) (T : FixedTrace Goldilocks) :
    List (String × Bool) :=
  [ ("decide (sys.fri = P.fri)", decide (sys.fri = fri)),
    ("Admissible.fixedOk sys", Admissible.fixedOk sys),
    ("rankOk sys", rankOk sys),
    ("Admissible.lookupsPlainOk sys", Admissible.lookupsPlainOk sys),
    ("Admissible.constraintsPlainOk sys", Admissible.constraintsPlainOk sys),
    ("stage2WidthOk 3 sys", stage2WidthOk 3 sys),
    ("fixedTraceOk sys T", fixedTraceOk sys T) ]

/-- The checks on the witness common to both verifiers. -/
def witnessChecks (P : Profile) (sys : System Goldilocks Digest) (bw : BatchWitness Goldilocks) :
    List (String × Bool) :=
  [ ("bw.shards.size != 0", bw.shards.size != 0),
    ("allShardsOk sys bw", allShardsOk sys bw),
    ("shardCountOk bw", shardCountOk bw),
    ("messagesWireOkB bw.messages", messagesWireOkB bw.messages),
    ("P.statementAdmitted sys (witnessClaims bw) bw.messages",
      P.statementAdmitted sys (witnessClaims bw) bw.messages),
    ("Model.statementOk sys (witnessClaims bw) bw.messages",
      Model.statementOk sys (witnessClaims bw) bw.messages),
    ("honestWireOk sys bw", honestWireOk sys bw),
    ("claimsWireOkB (witnessClaims bw)", claimsWireOkB (witnessClaims bw)) ]

/-! ## `pinned_three_shard` at the binary pinned profile -/

def v6P : Profile := v6PinnedProfile pinnedThreeShard.bounds false

def v6Key : Key := (decodeKey pinnedThreeShard.system).get!

def v6Sys : System Goldilocks Digest := v6Key.toPinnedSystem.getD noSys

def v6Witness : BatchWitness Goldilocks :=
  witnessOf (((decodeBatchPinned pinnedThreeShard.proof).map (·.batch.preamble)).getD ⟨#[], #[]⟩)

def v6Checks : List (String × Bool) :=
  keyChecks v6Sys FriParams.v6Binary T ++ witnessChecks v6P v6Sys v6Witness ++
    [ ("allPcsShapeOk sys bw", allPcsShapeOk v6Sys v6Witness),
      ("witnessPinnedPreambleChecks P sys bw", witnessPinnedPreambleChecks v6P v6Sys v6Witness),
      ("P.zk = false", v6P.zk == false),
      ("P.stage1Pinning = true", v6P.stage1Pinning),
      ("P.multiArity = false", v6P.multiArity == false) ]

#guard (decodeKey pinnedThreeShard.system).isSome
#guard v6Key.toPinnedSystem.isSome
#guard (decodeBatchPinned pinnedThreeShard.proof).isSome
#guard v6Witness.shards.size == 3
-- The witness's claims and messages are the fixture's statement.
#guard witnessClaims v6Witness == (decodeClaims pinnedThreeShard.claims).get!
#guard (encodeMessages v6Witness.messages).data == (messagesOf pinnedThreeShard).data
#guard v6Checks.all (·.2)

#eval v6Checks

/-! ## `ep1_ultra_one_shard` at the `EP1` ultra-compact profile -/

def ultraP : Profile := ep1UltraZkProfile ep1UltraOneShard.bounds false

def ultraSys' : System Goldilocks Digest := ultraKey.toSystem.getD noSys

/-- No fixed trace for any circuit. -/
def ultraT : FixedTrace Goldilocks := Array.replicate ultraSys'.circuits.size #[]

def ultraWitness : BatchWitness Goldilocks :=
  witnessOf (((decodeBatch ep1UltraOneShard.proof).map (·.preamble)).getD ⟨#[], #[]⟩)

def ultraChecks : List (String × Bool) :=
  keyChecks ultraSys' FriParams.ultraCompact400KBZk ultraT ++
    witnessChecks ultraP ultraSys' ultraWitness ++
    [ ("allPcsShapeOkU sys bw", allPcsShapeOkU ultraSys' ultraWitness),
      ("witnessPreambleChecks P sys bw", witnessPreambleChecks ultraP ultraSys' ultraWitness),
      ("P.zk = false", ultraP.zk == false),
      ("P.stage1Pinning = false", ultraP.stage1Pinning == false),
      ("P.multiArity = true", ultraP.multiArity) ]

#guard ultraKey.toSystem.isSome
#guard (decodeBatch ep1UltraOneShard.proof).isSome
#guard ultraWitness.shards.size == 1
#guard witnessClaims ultraWitness == (decodeClaims ep1UltraOneShard.claims).get!
#guard (encodeMessages ultraWitness.messages).data == (messagesOf ep1UltraOneShard).data
#guard ultraChecks.all (·.2)

#eval ultraChecks

/-! ## `ep1_balanced` at the `EP1` balanced profile -/

def balP : Profile := ep1BalancedProfile ep1Balanced.bounds false

def balSys : System Goldilocks Digest :=
  ((decodeKey ep1Balanced.system).bind Key.toSystem).getD noSys

def balT : FixedTrace Goldilocks := Array.replicate balSys.circuits.size #[]

def balWitness : BatchWitness Goldilocks :=
  witnessOf (((decodeBatch ep1Balanced.proof).map (·.preamble)).getD ⟨#[], #[]⟩)

def balChecks : List (String × Bool) :=
  keyChecks balSys FriParams.compact400KBBalanced balT ++ witnessChecks balP balSys balWitness ++
    [ ("allPcsShapeOkU sys bw", allPcsShapeOkU balSys balWitness),
      ("witnessPreambleChecks P sys bw", witnessPreambleChecks balP balSys balWitness),
      ("P.zk = false", balP.zk == false),
      ("P.stage1Pinning = false", balP.stage1Pinning == false),
      ("P.multiArity = true", balP.multiArity) ]

#guard ((decodeKey ep1Balanced.system).bind Key.toSystem).isSome
#guard (decodeBatch ep1Balanced.proof).isSome
#guard balWitness.shards.size == 1
-- The fixture's key is at `ep1BalancedFri` (final polynomial of one coefficient), which differs
-- from `FriParams.compact400KBBalanced` in `logFinalPolyLen` only; every other check holds.
#guard balSys.fri == ep1BalancedFri
#guard { ep1BalancedFri with logFinalPolyLen := 8 } == FriParams.compact400KBBalanced
#guard balChecks.map (·.2) == [false] ++ List.replicate (balChecks.length - 1) true

#eval balChecks

end CertiFri.Audit128.CompleteFinalFixtures
