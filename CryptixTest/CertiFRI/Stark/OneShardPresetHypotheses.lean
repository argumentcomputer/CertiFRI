import CryptixTest.CertiFRI.Stark.PinnedPresetHypotheses
import CryptixTest.CertiFRI.Stark.UnpinnedOneShardHypotheses
import Cryptix.CertiFRI.MultiArityFast

/-!
# The hypotheses of the one-shard theorems at every preset, on real proofs

The byte-level theorems of the verifier without stage-1 pinning for one shard are stated at four
presets: the binary multi-circuit profile (`verifyBytes_oneShard_*_v6_569_*`) and
`compact400KBBalanced`, `ultraCompact400KBZk`, `compact400KBFast` (`*_ep1Balanced_*`,
`*_ep1UltraZk_*`, `*_ep1Fast_*`). This file evaluates every hypothesis of the keyed theorems
(integer balance, plain statement with balance in the field, extraction) at each preset on a proof
made by multi-stark at that preset, with bounds of one shard at production scale
`⟨1, 64, 1024, 64, 2^36, 2^40⟩` and the statement checks on:

* `unpinned_one_shard` (binary): the two-circuit system, fixed table of four rows, claims, no
  messages;
* `unpinned_one_shard_balanced`, `unpinned_one_shard_fast`, `unpinned_one_shard_ultra_keyed`:
  the two-circuit system with traces and fixed table of `512` rows, claims and two batch messages.

The base-field forms (`*_base`), the tight forms (`*_tight`, whose load bound is a bound on the
adversary) and the imported forms with balance in the field (`*_imported_plain_field_base`,
the checks of `keyChecksOneShardImported pre vkBytes T false true`) take the same hypotheses.

The theorems for keys without fixed traces are evaluated on `ep1_ultra_one_shard`
(`UnpinnedOneShardHypotheses.lean`) at the same bounds.
-/

namespace CryptixTest.CertiFRI.Stark.OneShardPresetHypotheses

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open CryptixTest.CertiFRI.Stark.V6Bytes CryptixTest.CertiFRI.Stark.PinnedPresetHypotheses
open Cryptix.CertiFRI.Stark.KeyChecks (keyWith fixedTraceOk oneShardBounds)

/-- Production-scale bounds of one shard. -/
def oneShardProdBounds : BatchBounds := { prodBounds with shards := 1 }

def unpinnedOneShardBalanced : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/unpinned_one_shard_balanced/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/unpinned_one_shard_balanced/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/unpinned_one_shard_balanced/proof.bin"
  bounds := ⟨1, 1, 2, 3, 0, 0⟩

def unpinnedOneShardFast : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/unpinned_one_shard_fast/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/unpinned_one_shard_fast/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/unpinned_one_shard_fast/proof.bin"
  bounds := ⟨1, 1, 2, 3, 0, 0⟩

def unpinnedOneShardUltraKeyed : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/unpinned_one_shard_ultra_keyed/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/unpinned_one_shard_ultra_keyed/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/unpinned_one_shard_ultra_keyed/proof.bin"
  bounds := ⟨1, 1, 2, 3, 0, 0⟩

def cases : List (String × Case) :=
  [ ("unpinned_one_shard",
      ⟨UnpinnedOneShardHypotheses.unpinnedOneShard, multiCircuitFri, .binary,
        StatementHypotheses.T⟩),
    ("unpinned_one_shard_balanced",
      ⟨unpinnedOneShardBalanced, FriParams.compact400KBBalanced, .balanced, tableN 512⟩),
    ("unpinned_one_shard_fast",
      ⟨unpinnedOneShardFast, FriParams.compact400KBFast, .fast, tableN 512⟩),
    ("unpinned_one_shard_ultra_keyed",
      ⟨unpinnedOneShardUltraKeyed, FriParams.ultraCompact400KBZk, .ultraZk, tableN 512⟩) ]

/-- The profile of the theorems: the preset, bounds of one shard, statement checks on. -/
def profile (c : Case) : Profile :=
  { profileOf c.fri c.fixture false with bounds := oneShardProdBounds, statementChecks := true }

def sys (c : Case) : System Goldilocks Digest :=
  ((keyWith c.key default).toSystem).getD
    { circuits := #[], preprocessedCommit := none, preprocessedIndices := #[],
      fri := c.fri, maxLogDegree := 0 }

/-- The profile conditions of the theorems at the case's preset. -/
def profileHypotheses (c : Case) : List (String × Bool) :=
  let P := profile c
  ("P.bounds.shards = 1", P.bounds.shards == 1) ::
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
  | .fast => [("P.fri = FriParams.compact400KBFast", decide (P.fri = .compact400KBFast))]
  | .balancedLb5 =>
    [("P.fri = FriParams.compact400KBBalancedLb5", decide (P.fri = .compact400KBBalancedLb5))]
  | .ultraZkLb5 =>
    [("P.fri = FriParams.ultraCompact400KBZkLb5", decide (P.fri = .ultraCompact400KBZkLb5))]
  | .fastLb5 =>
    [("P.fri = FriParams.compact400KBFastLb5", decide (P.fri = .compact400KBFastLb5))]

/-- Every hypothesis of the keyed one-shard theorems at the case's preset, with its value. -/
def hypotheses (c : Case) : List (String × Bool) :=
  let P := profile c
  let s := sys c
  [ ("k₀.wireOk", c.key.wireOk),
    ("(keyWith k₀ default).check", (keyWith c.key default).check),
    ("(keyWith k₀ default).toSystem = some sys", ((keyWith c.key default).toSystem).isSome),
    ("fixedTraceOk sys T", fixedTraceOk s c.T),
    ("key root = fixedRoot sys T", c.root == some (FixedKeygen.fixedRoot s c.T)),
    ("sys.admissible", s.admissible),
    (s!"Admissible.numericOk Goldilocks.order 3 {c.pre.listBound} P.bounds sys",
      Admissible.numericOk Goldilocks.order 3 c.pre.listBound P.bounds s),
    ("oneShardBalanceKeyOk Goldilocks.order P.bounds sys",
      Model.balanceKeyOk Goldilocks.order (oneShardBounds s P.bounds) s),
    ("P.statementChecks", P.statementChecks),
    ("Admissible.constraintsPlainOk sys", Admissible.constraintsPlainOk s) ] ++
  profileHypotheses c ++
  [ ("the key has a fixed trace", !s.preprocessedIndices.all Option.isNone),
    ("Model.statementOk sys claims messages", Model.statementOk s c.claims c.messages),
    ("P.verifyBytes accepts the proof", accepts P c.fixture),
    ("keyChecksOneShard pre k₀ T true true", P.keyChecksOneShard c.pre c.key c.T true true),
    ("keyChecksOneShard pre k₀ T true false", P.keyChecksOneShard c.pre c.key c.T true false),
    ("keyChecksOneShard pre k₀ T false true", P.keyChecksOneShard c.pre c.key c.T false true),
    ("keyChecksOneShardImported pre vkBytes T true true",
      P.keyChecksOneShardImported c.pre c.fixture.system c.T true true),
    ("keyChecksOneShardImported pre vkBytes T false true",
      P.keyChecksOneShardImported c.pre c.fixture.system c.T false true) ]

/-- Changes each of which the verifier must reject. -/
def changes (c : Case) : List (String × Bool) :=
  let P := profile c
  let f := c.fixture
  let n := f.proof.size
  let v (vk claims msgs proof : ByteArray) := P.verifyBytes vk claims msgs proof
  [ ("proof byte 12", v f.system f.claims (messagesOf f) (flipByte f.proof 12)),
    ("proof middle byte", v f.system f.claims (messagesOf f) (flipByte f.proof (n / 2))),
    ("proof last byte", v f.system f.claims (messagesOf f) (flipByte f.proof (n - 1))),
    ("claims last byte", v f.system (flipByte f.claims (f.claims.size - 1)) (messagesOf f) f.proof),
    ("other messages", v f.system f.claims (otherMessages f) f.proof),
    ("key last byte", v (flipByte f.system (f.system.size - 1)) f.claims (messagesOf f) f.proof),
    ("query proof of work one bit less",
      accepts { P with fri := { P.fri with queryPowBits := P.fri.queryPowBits - 1 } } f),
    ("hiding", accepts { P with zk := true } f),
    ("pinned", accepts { P with stage1Pinning := true } f),
    ("checker, hiding profile",
      ({ P with zk := true }).keyChecksOneShardImported c.pre f.system c.T false true),
    ("checker, pinned profile",
      ({ P with stage1Pinning := true }).keyChecksOneShardImported c.pre f.system c.T false true),
    ("checker, template, pinned profile",
      ({ P with stage1Pinning := true }).keyChecksOneShard c.pre c.key c.T false true),
    ("checker, one query more",
      ({ P with fri := { P.fri with numQueries := P.fri.numQueries + 1 } }).keyChecksOneShardImported
        c.pre f.system c.T false true),
    ("verifier, one query more",
      accepts { P with fri := { P.fri with numQueries := P.fri.numQueries + 1 } } f) ]

#eval cases.map fun (name, c) => (name, namesWith false (hypotheses c))
#eval cases.map fun (name, c) => (name, namesWith true (changes c))

#guard cases.all fun (_, c) => (decodeKey c.fixture.system).isSome
#guard cases.all fun (_, c) => (hypotheses c).all (·.2)
#guard cases.all fun (_, c) => (changes c).all (!·.2)

-- The 8-ary fixtures carry two batch messages, a push and a pull.
#guard (cases.drop 1).all fun (_, c) =>
  c.messages.size == 2 && c.messages.any (·.multiplicity == 1)
    && c.messages.any (·.multiplicity == -1)

/-! ## A key without fixed traces -/

open UnpinnedOneShardHypotheses in
/-- The profile of `ep1_ultra_one_shard` at production-scale bounds of one shard. -/
def ultraNoFixedProfile : Profile := { ultraProfile with bounds := oneShardProdBounds }

open UnpinnedOneShardHypotheses in
#guard ultraNoFixedProfile.keyChecksOneShardNoFixed .ultraZk ultraKey true
open UnpinnedOneShardHypotheses in
#guard accepts ultraNoFixedProfile ep1UltraOneShard

end CryptixTest.CertiFRI.Stark.OneShardPresetHypotheses
