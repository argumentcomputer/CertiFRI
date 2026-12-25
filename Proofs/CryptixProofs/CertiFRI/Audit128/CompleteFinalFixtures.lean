import CryptixProofs.CertiFRI.P3.CompleteFinalProfiles
import CryptixProofs.CertiFRI.Audit128.ZkCompactCheckedFixtures
import CryptixProofs.CertiFRI.Audit128.CompactCheckedFixtures
import CryptixTest.CertiFRI.Stark.UnpinnedOneShardHypotheses
import CryptixTest.CertiFRI.Stark.OneShardPresetHypotheses
import CryptixProofs.CertiFRI.P3.CompleteFinalFast
import CryptixProofs.CertiFRI.P3.CompleteFinalOneShard
import CryptixProofs.CertiFRI.P3.CompleteCompact

/-!
# The runnable hypotheses of the final completeness theorems on real fixtures

`verifyBytesPinned_complete_final_v6`, `verifyBytes_complete_final_ep1UltraZk` and
`verifyBytes_complete_final_ep1Balanced` (`P3/CompleteFinalProfiles.lean`) take `Bool` checks on
the key, the profile, the fixed traces and the witness. This file evaluates each of them, with
the definitions the theorems use, on keys and proofs written by multi-stark
(`CryptixTest/CertiFRI/Stark/V6Bytes.lean`, `UnpinnedOneShardHypotheses.lean`):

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

namespace Cryptix.CertiFRI.Audit128.CompleteFinalFixtures

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
  Cryptix.CertiFRI.P3.HonestWire Cryptix.CertiFRI.P3.HonestChecks Cryptix.CertiFRI.P3.HonestRunBound
  Cryptix.CertiFRI.P3.CompleteFinal
open CryptixTest.CertiFRI.Stark.V6Bytes CryptixTest.CertiFRI.Stark.StatementHypotheses
  CryptixTest.CertiFRI.Stark.UnpinnedOneShardHypotheses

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

/-! ## `unpinned_one_shard_balanced` and `unpinned_one_shard_fast` at the exact presets

The two-circuit system with the fixed table `(i, i ^ 2)`, `i = 1, …, 512`, one shard, a claim and
two batch messages, at exactly `FriParams.compact400KBBalanced` and `FriParams.compact400KBFast`
(`OneShardPresetHypotheses.lean`): the key checks of `verifyBytes_complete_final_ep1Balanced` and
`verifyBytes_complete_final_ep1Fast`, `decide (sys.fri = P.fri)` included, on the key and its fixed
traces, and the witness checks on the witness of the fixture's proof. -/

open CryptixTest.CertiFRI.Stark.PinnedPresetHypotheses CryptixTest.CertiFRI.Stark.OneShardPresetHypotheses

/-- The checks of the one-shard completeness theorems on a key at the FRI parameters `fri`, its
fixed traces `T`, a profile and the witness with the shape of the fixture's proof. -/
def presetChecks (f : CryptixTest.CertiFRI.Stark.V6Bytes.Fixture) (fri : FriParams)
    (T : FixedTrace Goldilocks) (P : Profile) : List (String × Bool) :=
  let sys := ((decodeKey f.system).bind Key.toSystem).getD noSys
  let bw := witnessOf (((decodeBatch f.proof).map (·.preamble)).getD ⟨#[], #[]⟩)
  keyChecks sys fri T ++ witnessChecks P sys bw ++
    [ ("allPcsShapeOkU sys bw", allPcsShapeOkU sys bw),
      ("witnessPreambleChecks P sys bw", witnessPreambleChecks P sys bw),
      ("P.zk = false", P.zk == false),
      ("P.stage1Pinning = false", P.stage1Pinning == false),
      ("P.multiArity = true", P.multiArity) ]

def balancedPresetChecks : List (String × Bool) :=
  presetChecks unpinnedOneShardBalanced FriParams.compact400KBBalanced (tableN 512)
    (ep1BalancedProfile unpinnedOneShardBalanced.bounds false)

def fastPresetChecks : List (String × Bool) :=
  presetChecks unpinnedOneShardFast FriParams.compact400KBFast (tableN 512)
    (ep1FastProfile unpinnedOneShardFast.bounds false)

#eval balancedPresetChecks
#eval fastPresetChecks

/-- The witness of the fixture's proof without its batch messages. -/
def withoutMessages (f : CryptixTest.CertiFRI.Stark.V6Bytes.Fixture) : BatchWitness Goldilocks :=
  { witnessOf (((decodeBatch f.proof).map (·.preamble)).getD ⟨#[], #[]⟩) with messages := #[] }

-- At the profiles `ep1BalancedProfile` and `ep1FastProfile` (made by `Profile.oneShard`, which
-- bounds the batch messages by `0`) every key and witness check holds, `decide (sys.fri = P.fri)`
-- included, except the profile's preamble checks: these batches carry two messages.
#guard namesWith false balancedPresetChecks == ["witnessPreambleChecks P sys bw"]
#guard namesWith false fastPresetChecks == ["witnessPreambleChecks P sys bw"]
#guard (ep1BalancedProfile unpinnedOneShardBalanced.bounds false).bounds.messages == 0
#guard witnessPreambleChecks (ep1BalancedProfile unpinnedOneShardBalanced.bounds false)
  (((decodeKey unpinnedOneShardBalanced.system).bind Key.toSystem).getD noSys)
  (withoutMessages unpinnedOneShardBalanced)
#guard witnessPreambleChecks (ep1FastProfile unpinnedOneShardFast.bounds false)
  (((decodeKey unpinnedOneShardFast.system).bind Key.toSystem).getD noSys)
  (withoutMessages unpinnedOneShardFast)

/-! ## The same fixtures at the profiles of the one-shard soundness theorems

`verifyBytes_complete_final_ep1Balanced_profile`, `_ep1Fast_profile` and `_ep1UltraZk_profile`
(`P3/CompleteFinalOneShard.lean`) take any profile `P` of one shard at the preset's FRI
parameters, with its own message bound. At the profile of the one-shard soundness theorems
(`OneShardPresetHypotheses.profile`: bounds `⟨1, 64, 1024, 64, 2^36, 2^40⟩`, statement checks on)
every runnable hypothesis holds on the fixtures, messages included. -/

/-- Every runnable hypothesis of the `*_profile` completeness theorems at the FRI parameters
`fri`, for the profile `P`, the key and fixed traces `T` of the fixture and the witness with the
shape of its proof. -/
def profileChecks (f : CryptixTest.CertiFRI.Stark.V6Bytes.Fixture) (fri : FriParams)
    (T : FixedTrace Goldilocks) (P : Profile) : List (String × Bool) :=
  let sys := ((decodeKey f.system).bind Key.toSystem).getD noSys
  let bw := witnessOf (((decodeBatch f.proof).map (·.preamble)).getD ⟨#[], #[]⟩)
  [ ("P.bounds.shards = 1", P.bounds.shards == 1),
    ("P.fri = fri", decide (P.fri = fri)),
    ("P.zk = false", P.zk == false),
    ("P.stage1Pinning = false", P.stage1Pinning == false) ] ++
    keyChecks sys fri T ++ witnessChecks P sys bw ++
    [ ("allPcsShapeOkU sys bw", allPcsShapeOkU sys bw),
      ("witnessPreambleChecks P sys bw", witnessPreambleChecks P sys bw) ]

/-- The case of `OneShardPresetHypotheses.cases` with the given name. -/
def caseNamed (name : String) : Case :=
  ((CryptixTest.CertiFRI.Stark.OneShardPresetHypotheses.cases.find? (·.1 == name)).map
    (·.2)).getD
    ⟨unpinnedOneShardBalanced, FriParams.compact400KBBalanced, .balanced, tableN 512⟩

def balancedProfileChecks : List (String × Bool) :=
  let c := caseNamed "unpinned_one_shard_balanced"
  profileChecks c.fixture FriParams.compact400KBBalanced c.T
    (CryptixTest.CertiFRI.Stark.OneShardPresetHypotheses.profile c)

def fastProfileChecks : List (String × Bool) :=
  let c := caseNamed "unpinned_one_shard_fast"
  profileChecks c.fixture FriParams.compact400KBFast c.T
    (CryptixTest.CertiFRI.Stark.OneShardPresetHypotheses.profile c)

def ultraProfileChecks : List (String × Bool) :=
  let c := caseNamed "unpinned_one_shard_ultra_keyed"
  profileChecks c.fixture FriParams.ultraCompact400KBZk c.T
    (CryptixTest.CertiFRI.Stark.OneShardPresetHypotheses.profile c)

#eval balancedProfileChecks
#eval fastProfileChecks
#eval ultraProfileChecks

#guard (caseNamed "unpinned_one_shard_balanced").fixture.proof.data ==
  unpinnedOneShardBalanced.proof.data
#guard (caseNamed "unpinned_one_shard_fast").fixture.proof.data == unpinnedOneShardFast.proof.data
#guard (caseNamed "unpinned_one_shard_ultra_keyed").fixture.proof.data ==
  unpinnedOneShardUltraKeyed.proof.data
#guard balancedProfileChecks.all (·.2)
#guard fastProfileChecks.all (·.2)
#guard ultraProfileChecks.all (·.2)
-- The witnesses carry the fixtures' two batch messages.
#guard (witnessOf (((decodeBatch unpinnedOneShardBalanced.proof).map (·.preamble)).getD
  ⟨#[], #[]⟩)).messages.size == 2
#guard (witnessOf (((decodeBatch unpinnedOneShardFast.proof).map (·.preamble)).getD
  ⟨#[], #[]⟩)).messages.size == 2
-- The witness's claims and messages are the fixture's statement.
#guard witnessClaims (witnessOf (((decodeBatch unpinnedOneShardBalanced.proof).map
  (·.preamble)).getD ⟨#[], #[]⟩)) == (decodeClaims unpinnedOneShardBalanced.claims).get!
#guard (encodeMessages (witnessOf (((decodeBatch unpinnedOneShardBalanced.proof).map
  (·.preamble)).getD ⟨#[], #[]⟩)).messages).data == (messagesOf unpinnedOneShardBalanced).data
#guard witnessClaims (witnessOf (((decodeBatch unpinnedOneShardFast.proof).map
  (·.preamble)).getD ⟨#[], #[]⟩)) == (decodeClaims unpinnedOneShardFast.claims).get!
#guard (encodeMessages (witnessOf (((decodeBatch unpinnedOneShardFast.proof).map
  (·.preamble)).getD ⟨#[], #[]⟩)).messages).data == (messagesOf unpinnedOneShardFast).data

/-! ## The compact theorems

`verifyCompactBytes_complete_final_*_profile` (`P3/CompleteCompact.lean`) take, besides the
hypotheses of the bincode theorems, a batch without messages and `allCompactOk`. The compact check
holds on the witnesses of the fixtures at the exact presets; `ep1_ultra_one_shard` has no batch
messages, and every runnable hypothesis of the compact theorem at `ultraCompact400KBZk` holds on
it at the profile `ultraP` (one shard, the fixture's bounds). -/

#guard allCompactOk ultraSys' ultraWitness
#guard ultraWitness.messages.isEmpty
#guard (ultraChecks.map (·.2)).all id
#guard allCompactOk (((decodeKey unpinnedOneShardBalanced.system).bind Key.toSystem).getD noSys)
  (witnessOf (((decodeBatch unpinnedOneShardBalanced.proof).map (·.preamble)).getD ⟨#[], #[]⟩))
#guard allCompactOk (((decodeKey unpinnedOneShardFast.system).bind Key.toSystem).getD noSys)
  (witnessOf (((decodeBatch unpinnedOneShardFast.proof).map (·.preamble)).getD ⟨#[], #[]⟩))

end Cryptix.CertiFRI.Audit128.CompleteFinalFixtures
