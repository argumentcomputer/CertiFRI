import CertiFriTest.Stark.StatementHypotheses
import CertiFri.MultiArity

/-!
# The hypotheses of the unpinned one-shard soundness theorems on real proofs

The byte-level soundness theorems of the verifier without stage-1 pinning, for one shard, take
their hypotheses on the decoded key, its system, the fixed traces and the profile. Each is a
`Bool` check or a decidable proposition; this file evaluates every one of them on two proofs made
by multi-stark (`multi-stark/tests/v6_byte_fixtures.rs`) and checks that the byte-level verifier
accepts them:

* `unpinned_one_shard`: the two-circuit system of `pinned_three_shard` (the second circuit with
  the fixed table `(i, i ^ 2)`, `i = 1, …, 4`) without pinning, both circuits in one shard, at the
  multi-circuit profile (`logBlowup 2`, binary folding, `128` queries, query proof of work `20`).
  These are the hypotheses of `verifyBytes_oneShard_soundness_v6_569_keyed_field`, its plain
  forms, and `verifyBytes_oneShard_soundness_v6_569_keyed`
  (`Proofs/CertiFriProofs/P3/VerifyBytesUnpinnedKeyed{,Field}.lean`).
* `ep1_ultra_one_shard`: one circuit without fixed columns, `2 ^ 9` rows, one shard, at exactly
  `FriParams.ultraCompact400KBZk`. These are the hypotheses of
  `verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field` and its plain form
  (`Proofs/CertiFriProofs/P3/VerifyBytesUnpinnedMultiField.lean`).

The theorems have no hypothesis on the trace height: the system of an unpinned key has the largest
log trace height `unpinnedMaxLogLdeHeight - logBlowup` (`Key.toSystem_maxLogDegree`), `29` and
`27` here, and the verifier rejects every taller trace. The height conditions of the ideal
theorems they are proved from (`maxLogDegree + 2 ≤ 31`, `maxLogDegree + 4 ≤ 31`) are evaluated
below as well.

`oneShardBalanceKeyOk` is defined in the proofs package, which this package cannot import;
`oneShardBoundsExec` below is a copy of `oneShardBounds`.
-/

namespace CertiFriTest.Stark.UnpinnedOneShardHypotheses

open CertiFri CertiFri.Fri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire
open CertiFriTest.Stark.V6Bytes CertiFriTest.Stark.StatementHypotheses

/-- `Exec.Stark.oneShardBounds`: the bounds of `B` with one shard and the row budgets of every
circuit active once at the largest trace height. -/
def oneShardBoundsExec {D : Type} (sys : System Goldilocks D) (B : BatchBounds) : BatchBounds where
  shards := 1
  claims := B.claims
  messages := B.messages
  len := B.len
  rows := (sys.circuits.toList.map fun _ => 2 ^ sys.maxLogDegree).sum
  lookupRows := (sys.circuits.toList.map fun c => 2 ^ sys.maxLogDegree * c.graph.lookups.size).sum

/-- `Exec.Stark.oneShardBalanceKeyOk` at Goldilocks. -/
def oneShardBalanceKeyOkExec {D : Type} (B : BatchBounds) (sys : System Goldilocks D) : Bool :=
  Model.balanceKeyOk Goldilocks.order (oneShardBoundsExec sys B) sys

/-! ## The binary fixture -/

def unpinnedOneShard : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/unpinned_one_shard/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/unpinned_one_shard/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/unpinned_one_shard/proof.bin"
  bounds := ⟨1, 1, 0, 3, 0, 0⟩

/-- The binary profile of one shard, statement checks off (the field theorems). -/
def binProfile : Profile := profileOf multiCircuitFri unpinnedOneShard false

/-- The same profile with the statement checks on (`verifyBytes_oneShard_soundness_v6_569_keyed`). -/
def binProfileStmt : Profile := { binProfile with statementChecks := true }

/-- The decoded key of the fixture. -/
def binKey : Key := (decodeKey unpinnedOneShard.system).get!

/-- The system of the template with the default commitment. -/
def binSys : System Goldilocks Digest :=
  ((keyWith binKey default).toSystem).getD
    { circuits := #[], preprocessedCommit := none, preprocessedIndices := #[],
      fri := multiCircuitFri, maxLogDegree := 0 }

def binClaims : Array (Array Goldilocks) := (decodeClaims unpinnedOneShard.claims).get!

def binMessages : Array (BatchMessage Goldilocks) :=
  (decodeMessages (messagesOf unpinnedOneShard)).get!

def binRoot : Option Digest := binKey.preprocessedCommit.bind fun cap => cap[0]?

/-- Every hypothesis of the binary keyed theorems, with its value on the fixture. -/
def binHypotheses : List (String × Bool) :=
  [ ("k₀.wireOk", binKey.wireOk),
    ("(keyWith k₀ default).check", (keyWith binKey default).check),
    ("(keyWith k₀ default).toSystem = some sys", ((keyWith binKey default).toSystem).isSome),
    ("fixedTraceOk sys T", fixedTraceOkExec binSys T),
    ("P.bounds.shards = 1", binProfile.bounds.shards == 1),
    ("P.multiArity = false", binProfile.multiArity == false),
    ("P.fri.logBlowup = 2", binProfile.fri.logBlowup == 2),
    ("128 ≤ P.fri.numQueries", decide (128 ≤ binProfile.fri.numQueries)),
    ("P.fri.queryPowBits = 20", binProfile.fri.queryPowBits == 20),
    ("P.fri.commitPowBits ≤ 64", decide (binProfile.fri.commitPowBits ≤ 64)),
    ("sys.admissible", binSys.admissible),
    ("Admissible.numericOk Goldilocks.order 3 5 P.bounds sys",
      Admissible.numericOk Goldilocks.order 3 5 binProfile.bounds binSys),
    ("Admissible.constraintsPlainOk sys (plain forms)", Admissible.constraintsPlainOk binSys),
    ("oneShardBalanceKeyOk Goldilocks.order P.bounds sys (integer form)",
      oneShardBalanceKeyOkExec binProfileStmt.bounds binSys),
    ("P.statementChecks (integer form)", binProfileStmt.statementChecks),
    ("Model.statementOk sys claims messages (integer form)",
      Model.statementOk binSys binClaims binMessages),
    ("P.verifyBytes accepts the fixture", accepts binProfile unpinnedOneShard),
    ("P.verifyBytes accepts the fixture (statement checks on)",
      accepts binProfileStmt unpinnedOneShard) ]

/-- The height conditions of the ideal theorems, and the cap the verifier enforces. -/
def binHeights : List (String × Bool) :=
  [ ("sys.maxLogDegree = 29", binSys.maxLogDegree == 29),
    ("sys.maxLogDegree = P.maxLogDegree", binSys.maxLogDegree == binProfile.maxLogDegree),
    ("sys.maxLogDegree + 2 ≤ 31", decide (binSys.maxLogDegree + 2 ≤ 31)) ]

#guard (decodeKey unpinnedOneShard.system).isSome
#guard ((keyWith binKey default).toSystem).isSome
#guard (decodeClaims unpinnedOneShard.claims).isSome
#guard (decodeMessages (messagesOf unpinnedOneShard)).isSome
-- The key commits to the fixed traces `T` by a single root, so it is `keyWith k₀ d₀` for that
-- root, and the bytes the verifier reads are those of the generated key.
#guard binRoot == some (FixedKeygen.fixedRoot binSys T)
#guard binRoot.map (fun d => (encodeKey (keyWith binKey d)).data == unpinnedOneShard.system.data) ==
  some true
#guard !binSys.preprocessedIndices.all Option.isNone

#guard binHypotheses.all (·.2)
#guard binHeights.all (·.2)

-- The pinned key of the same circuits keeps the full height `twoAdicity - logBlowup`.
#guard ((decodeKey pinnedThreeShard.system).bind Key.toPinnedSystem).map (·.maxLogDegree) ==
  some 30

-- A key of the same system whose height cap were that of the pinned key would fail the ideal
-- theorem's height condition: the cap is what makes the hypotheses satisfiable.
#guard !decide (twoAdicity - binProfile.fri.logBlowup + 2 ≤ 31)

#eval binHypotheses ++ binHeights

/-! ## The Endpoint 1 fixture -/

def ep1UltraOneShard : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/ep1_ultra_one_shard/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/ep1_ultra_one_shard/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/ep1_ultra_one_shard/proof.bin"
  bounds := ⟨1, 1, 0, 4, 0, 0⟩

def ultraProfile : Profile := profileOf FriParams.ultraCompact400KBZk ep1UltraOneShard false

def ultraKey : Key := (decodeKey ep1UltraOneShard.system).get!

def ultraSys : System Goldilocks Digest :=
  (ultraKey.toSystem).getD
    { circuits := #[], preprocessedCommit := none, preprocessedIndices := #[],
      fri := FriParams.ultraCompact400KBZk, maxLogDegree := 0 }

/-- Every hypothesis of the `ep1UltraZk` theorems for keys without fixed traces, with its value
on the fixture. -/
def ultraHypotheses : List (String × Bool) :=
  [ ("k.wireOk", ultraKey.wireOk),
    ("k.check", ultraKey.check),
    ("k.toSystem = some sys", ultraKey.toSystem.isSome),
    ("sys.preprocessedIndices.all Option.isNone", ultraSys.preprocessedIndices.all Option.isNone),
    ("P.bounds.shards = 1", ultraProfile.bounds.shards == 1),
    ("P.fri = FriParams.ultraCompact400KBZk", ultraProfile.fri == FriParams.ultraCompact400KBZk),
    ("sys.admissible", ultraSys.admissible),
    ("Admissible.numericOk Goldilocks.order 3 10 P.bounds sys",
      Admissible.numericOk Goldilocks.order 3 10 ultraProfile.bounds ultraSys),
    ("Admissible.constraintsPlainOk sys (plain form)", Admissible.constraintsPlainOk ultraSys),
    ("P.verifyBytes accepts the fixture", accepts ultraProfile ep1UltraOneShard) ]

def ultraHeights : List (String × Bool) :=
  [ ("sys.maxLogDegree = 27", ultraSys.maxLogDegree == 27),
    ("sys.maxLogDegree = P.maxLogDegree", ultraSys.maxLogDegree == ultraProfile.maxLogDegree),
    ("sys.maxLogDegree + 4 ≤ 31", decide (ultraSys.maxLogDegree + 4 ≤ 31)) ]

#guard (decodeKey ep1UltraOneShard.system).isSome
#guard ultraKey.toSystem.isSome
#guard ultraKey.params.toFriParams == FriParams.ultraCompact400KBZk
#guard ultraHypotheses.all (·.2)
#guard ultraHeights.all (·.2)

-- A profile of the same parameters with the final polynomial of one coefficient (the older
-- `ep1_compact` fixture's) rejects this proof: the theorem's profile is the preset itself.
#guard !accepts (profileOf ep1CompactFri ep1UltraOneShard false) ep1UltraOneShard

#eval ultraHypotheses ++ ultraHeights

end CertiFriTest.Stark.UnpinnedOneShardHypotheses
