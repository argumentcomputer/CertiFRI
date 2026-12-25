import CryptixTest.CertiFRI.Stark.StatementHypotheses
import Cryptix.CertiFRI.P3.KeyChecks

/-!
# The hypotheses of the pinned theorems at the exact presets, on real batches

The pinned byte-level theorems are stated at three presets: the binary multi-circuit profile
(`verifyBytesPinned_soundness_v6_569_*`, `verifyBytesPinned_knowledge*_v6_569_*`) and the 8-ary
presets `FriParams.compact400KBBalanced` and `FriParams.ultraCompact400KBZk`
(`*_ep1Balanced_*`, `*_ep1UltraZk_*`), whose hypotheses ask for `P.fri` to equal the preset. This
file evaluates every hypothesis of each of them on a batch made by multi-stark at that preset
(`multi-stark/tests/v6_byte_fixtures.rs`, `v6_hypothesis_fixtures`), with production-scale bounds
`⟨2^16, 64, 1024, 64, 2^36, 2^40⟩` (shards, claims of a shard, messages, longest claim or message,
rows, lookup rows) and the statement checks on:

* `pinned_three_shard_messages`: the two-circuit system of `pinned_three_shard` (the second
  circuit with the fixed table `(i, i ^ 2)`, `i = 1, …, 4`), three shards, claims and two batch
  messages, a push and a pull, that the batch needs to balance; binary preset.
* `pinned_three_shard_balanced`, `pinned_three_shard_ultra`: the same system with traces and
  fixed table of `512` rows, three shards, claims and two batch messages, at
  `compact400KBBalanced` and `ultraCompact400KBZk`.

Each fixture's key has a fixed table, so the keyed and imported theorems apply to it, not the
theorems for keys without fixed traces. The base-field forms (`*_base`, conclusions over
`ZMod p` with base-field tables) and the tight forms (`*_tight`) of these theorems take the same
hypotheses on the key, the fixed traces and the profile, with `constraintsPlainOk` for the plain
forms; the tight forms add the adversary's transcript load `W`, a bound on the adversary, not a
check. The imported forms with balance in the field (`*_imported_plain_field_base[_tight]`) take
the checks of `keyChecksPinnedImported pre vkBytes T false true`. The hypotheses are evaluated one by one and through the
library checkers (`Cryptix/CertiFRI/P3/KeyChecks.lean`); the verifier is checked to accept the batch and to
reject changed ones.
-/

namespace CryptixTest.CertiFRI.Stark.PinnedPresetHypotheses

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open CryptixTest.CertiFRI.Stark.V6Bytes
open Cryptix.CertiFRI.Stark.KeyChecks (keyWith fixedTraceOk)

/-- Production-scale bounds: `2 ^ 16` shards of at most `64` claims, `1024` messages, claims and
messages of at most `64` elements, `2 ^ 36` rows and `2 ^ 40` lookup rows. -/
def prodBounds : BatchBounds := ⟨2 ^ 16, 64, 1024, 64, 2 ^ 36, 2 ^ 40⟩

/-- The fixed traces of the two-circuit system with `n` rows: none for the first circuit, the
table `(i, i ^ 2)`, `i = 1, …, n`, for the second. -/
def tableN (n : Nat) : FixedKeygen.FixedTrace Goldilocks :=
  #[#[], ((List.range n).map fun i =>
    #[Goldilocks.ofNat (i + 1), Goldilocks.ofNat ((i + 1) ^ 2)]).toArray]

def pinnedThreeShardMessages : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard_messages/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard_messages/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard_messages/proof.bin"
  bounds := ⟨3, 1, 2, 3, 16, 40⟩

def pinnedThreeShardBalanced : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard_balanced/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard_balanced/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard_balanced/proof.bin"
  bounds := ⟨3, 1, 2, 3, 2048, 5120⟩

def pinnedThreeShardUltra : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard_ultra/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard_ultra/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard_ultra/proof.bin"
  bounds := ⟨3, 1, 2, 3, 2048, 5120⟩

/-- A fixture at a preset, with its fixed traces. -/
structure Case where
  fixture : Fixture
  fri : FriParams
  pre : Preset
  T : FixedKeygen.FixedTrace Goldilocks

def cases : List (String × Case) :=
  [ ("pinned_three_shard_messages", ⟨pinnedThreeShardMessages, multiCircuitFri, .binary, tableN 4⟩),
    ("pinned_three_shard_balanced",
      ⟨pinnedThreeShardBalanced, FriParams.compact400KBBalanced, .balanced, tableN 512⟩),
    ("pinned_three_shard_ultra",
      ⟨pinnedThreeShardUltra, FriParams.ultraCompact400KBZk, .ultraZk, tableN 512⟩) ]

/-- The profile of the theorems: the preset, production-scale bounds, statement checks on. -/
def Case.profile (c : Case) : Profile :=
  { profileOf c.fri c.fixture true with bounds := prodBounds, statementChecks := true }

def Case.key (c : Case) : Key := (decodeKey c.fixture.system).get!

def Case.sys (c : Case) : System Goldilocks Digest :=
  ((keyWith c.key default).toPinnedSystem).getD
    { circuits := #[], preprocessedCommit := none, preprocessedIndices := #[],
      fri := c.fri, maxLogDegree := 0 }

def Case.claims (c : Case) : Array (Array Goldilocks) := (decodeClaims c.fixture.claims).get!

def Case.messages (c : Case) : Array (BatchMessage Goldilocks) :=
  (decodeMessages (messagesOf c.fixture)).get!

def Case.root (c : Case) : Option Digest := c.key.preprocessedCommit.bind fun cap => cap[0]?

/-- The profile conditions of the theorems at the case's preset, one by one. -/
def Case.profileHypotheses (c : Case) : List (String × Bool) :=
  let P := c.profile
  match c.pre with
  | .binary =>
    [ ("P.multiArity = false", P.multiArity == false),
      ("P.fri.logBlowup = 2", P.fri.logBlowup == 2),
      ("128 ≤ P.fri.numQueries", decide (128 ≤ P.fri.numQueries)),
      ("P.fri.queryPowBits = 20", P.fri.queryPowBits == 20),
      ("P.fri.commitPowBits ≤ 64", decide (P.fri.commitPowBits ≤ 64)) ]
  | .balanced =>
    [("P.fri = FriParams.compact400KBBalanced", decide (P.fri = .compact400KBBalanced))]
  | .ultraZk => [("P.fri = FriParams.ultraCompact400KBZk", decide (P.fri = .ultraCompact400KBZk))]
  | .fast => [("no pinned theorem at compact400KBFast", false)]
  | .balancedLb5 => [("no pinned theorem at compact400KBBalancedLb5", false)]
  | .ultraZkLb5 => [("no pinned theorem at ultraCompact400KBZkLb5", false)]
  | .fastLb5 => [("no pinned theorem at compact400KBFastLb5", false)]

/-- Every hypothesis of the keyed, plain, base, knowledge and imported pinned theorems at the
case's preset, with its value. -/
def Case.hypotheses (c : Case) : List (String × Bool) :=
  let P := c.profile
  let sys := c.sys
  [ ("decodeKey vkBytes = some k", (decodeKey c.fixture.system).isSome),
    ("k₀.wireOk", c.key.wireOk),
    ("(keyWith k₀ default).check", (keyWith c.key default).check),
    ("(keyWith k₀ default).toPinnedSystem = some sys",
      ((keyWith c.key default).toPinnedSystem).isSome),
    ("k.check", c.key.check),
    ("k.toPinnedSystem = some (sys.withFixedCommit root)", c.key.toPinnedSystem.isSome),
    ("fixedTraceOk sys T", fixedTraceOk sys c.T),
    ("k.preprocessedCommit = some #[fixedRoot sys T]",
      decide (c.key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys c.T])),
    ("keyWith k₀ (fixedRoot sys T) encodes to the key bytes",
      (encodeKey (keyWith c.key (FixedKeygen.fixedRoot sys c.T))).data == c.fixture.system.data),
    ("sys.admissible", sys.admissible),
    (s!"Admissible.pinningOk Goldilocks.order 3 {c.pre.listBound} P.bounds sys",
      Admissible.pinningOk Goldilocks.order 3 c.pre.listBound P.bounds sys),
    ("Admissible.mainWidthOk sys", Admissible.mainWidthOk sys),
    ("balanceKeyOk Goldilocks.order P.bounds sys",
      Model.balanceKeyOk Goldilocks.order P.bounds sys),
    ("P.statementChecks", P.statementChecks),
    ("Admissible.constraintsPlainOk sys", Admissible.constraintsPlainOk sys) ] ++
  c.profileHypotheses ++
  [ ("the key has a fixed trace", !sys.preprocessedIndices.all Option.isNone),
    ("claims are nonempty", !c.claims.isEmpty),
    ("messages: one push and one pull",
      c.messages.size == 2 && c.messages.any (·.multiplicity == 1)
        && c.messages.any (·.multiplicity == -1)),
    ("Model.statementOk sys claims messages", Model.statementOk sys c.claims c.messages),
    ("P.verifyBytesPinned accepts the batch",
      P.verifyBytesPinned c.fixture.system c.fixture.claims (messagesOf c.fixture) c.fixture.proof),
    ("keyChecksPinned pre k₀ T true true", P.keyChecksPinned c.pre c.key c.T true true),
    ("keyChecksPinned pre k₀ T true false", P.keyChecksPinned c.pre c.key c.T true false),
    ("keyChecksPinned pre k₀ T false false", P.keyChecksPinned c.pre c.key c.T false false),
    ("keyChecksPinnedImported pre vkBytes T true true",
      P.keyChecksPinnedImported c.pre c.fixture.system c.T true true),
    ("keyChecksPinnedImported pre vkBytes T false true",
      P.keyChecksPinnedImported c.pre c.fixture.system c.T false true) ]

/-- Changes to the batch, the statement and the key at the production profile, each of which the
verifier must reject. -/
def Case.changes (c : Case) : List (String × Bool) :=
  let P := c.profile
  let f := c.fixture
  let n := f.proof.size
  let v (vk claims msgs proof : ByteArray) := P.verifyBytesPinned vk claims msgs proof
  [ ("proof byte 12", v f.system f.claims (messagesOf f) (flipByte f.proof 12)),
    ("proof middle byte", v f.system f.claims (messagesOf f) (flipByte f.proof (n / 2))),
    ("proof last byte", v f.system f.claims (messagesOf f) (flipByte f.proof (n - 1))),
    ("claims last byte", v f.system (flipByte f.claims (f.claims.size - 1)) (messagesOf f) f.proof),
    ("first message negated", v f.system f.claims (otherMessages f) f.proof),
    ("no messages", v f.system f.claims (encodeMessages #[]) f.proof),
    ("key last byte", v (flipByte f.system (f.system.size - 1)) f.claims (messagesOf f) f.proof),
    ("query proof of work one bit less",
      ({ P with fri := { P.fri with queryPowBits := P.fri.queryPowBits - 1 } }).verifyBytesPinned
        f.system f.claims (messagesOf f) f.proof),
    ("other fixed table", P.keyChecksPinnedImported c.pre f.system
      (c.T.set! 1 ((c.T[1]!).set! 0 #[Goldilocks.ofNat 1, Goldilocks.ofNat 2])) true true),
    ("checker, profile without pinning",
      ({ P with stage1Pinning := false }).keyChecksPinnedImported c.pre f.system c.T false true),
    ("checker, hiding profile",
      ({ P with zk := true }).keyChecksPinnedImported c.pre f.system c.T false true),
    ("checker, template, hiding profile",
      ({ P with zk := true }).keyChecksPinned c.pre c.key c.T false false),
    ("checker, one query more",
      ({ P with fri := { P.fri with numQueries := P.fri.numQueries + 1 } }).keyChecksPinnedImported
        c.pre f.system c.T false true),
    ("verifier, one query more",
      ({ P with fri := { P.fri with numQueries := P.fri.numQueries + 1 } }).verifyBytesPinned
        f.system f.claims (messagesOf f) f.proof) ]

/-- The names of the entries that are `b`. -/
def namesWith (b : Bool) (l : List (String × Bool)) : List String :=
  l.filterMap fun (n, v) => if v == b then some n else none

#eval cases.map fun (name, c) => (name, namesWith false c.hypotheses)
#eval cases.map fun (name, c) => (name, namesWith true c.changes)

/-! ## The checks -/

#guard cases.all fun (_, c) => (decodeKey c.fixture.system).isSome
#guard cases.all fun (_, c) => (decodeClaims c.fixture.claims).isSome
#guard cases.all fun (_, c) => (decodeMessages (messagesOf c.fixture)).isSome

-- Every hypothesis of every theorem at the fixture's preset holds.
#guard cases.all fun (_, c) => c.hypotheses.all (·.2)

-- The verifier rejects every change, at the production bounds and at the fixture's own bounds
-- (where one shard, row or lookup row fewer is also rejected).
#guard cases.all fun (_, c) => c.changes.all (!·.2)
#guard cases.all fun (_, c) => acceptedPinnedChanges c.fri c.fixture == []

-- The 8-ary fixtures are at the exact presets: a final polynomial of `256` coefficients.
#guard (decodeKey pinnedThreeShardBalanced.system).map (·.params.toFriParams) ==
  some FriParams.compact400KBBalanced
#guard (decodeKey pinnedThreeShardUltra.system).map (·.params.toFriParams) ==
  some FriParams.ultraCompact400KBZk

end CryptixTest.CertiFRI.Stark.PinnedPresetHypotheses
