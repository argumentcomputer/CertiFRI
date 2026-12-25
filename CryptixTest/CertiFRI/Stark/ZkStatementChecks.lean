import CryptixTest.CertiFRI.Stark.CompactZk
import CryptixTest.CertiFRI.Stark.UnpinnedOneShardHypotheses

/-!
# The statement checks and the claims of hiding proofs

The integer-balance theorems of the hiding verifiers (`…_int_…_sq`, at every preset) take two
hypotheses beyond those of the field-balance theorems: the key check of integer balance of one
shard, `oneShardBalanceKeyOk Goldilocks.order P.bounds sys` (`hkey`), and a profile that checks the
statement, `P.statementChecks = true` (`hstmt`), under which acceptance includes `statementOk` of
the claims. This file evaluates both on the hiding fixtures, with the statement checks on:

* the compact fixtures of `v6-zk-compact/<preset>` at the three presets (compact bytes and the
  same proof in bincode), and the single proof of `v6-zk-single/ultra_compact_400kb_zk`;
* with the statement checks on, the verifiers accept, the claims pass `statementOk`, and the key
  passes `oneShardBalanceKeyOk` (`Model.balanceKeyOk` at `KeyChecks.oneShardBounds`);
* changed claims are rejected, with the statement checks on and off: the claims enter the
  transcript before the lookup challenges, so the verifier binds them;
* the keyed hypotheses of the generated-key theorems hold for the keys of all three presets.
-/

namespace CryptixTest.CertiFRI.Stark.ZkStatementChecks

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.KeygenZk
open CryptixTest.CertiFRI.Stark.CompactZk CryptixTest.CertiFRI.Stark.StatementHypotheses
open CryptixTest.CertiFRI.Stark.UnpinnedOneShardHypotheses CryptixTest.CertiFRI.Stark.V6Bytes

/-- The hiding profile of a compact fixture with the statement checks as given. -/
def profileStmt (f : ZkCompactFixture) (stmt : Bool) : Profile :=
  { zkProfile f with statementChecks := stmt }

/-- The claims of a fixture. -/
def claimsOf (f : ZkCompactFixture) : Array (Array Goldilocks) :=
  (decodeClaims f.claims).getD #[]

/-- Both verifiers accept the fixture under the profile. -/
def acceptsUnder (P : Profile) (f : ZkCompactFixture) : Bool :=
  P.verifyCompactZkBytes f.system f.claims f.compact
    && P.verifyBytesZkSingle f.system f.claims f.proof

/-- The hypotheses `hkey` and `hstmt` of the integer-balance theorems, and `statementOk` of the
claims, with the value of each. -/
def intHypotheses (f : ZkCompactFixture) : List (String × Bool) :=
  let P := profileStmt f true
  [ ("P.statementChecks", P.statementChecks),
    ("oneShardBalanceKeyOk p P.bounds sys", Model.balanceKeyOk Goldilocks.order (KeyChecks.oneShardBounds (zkSys f) P.bounds) (zkSys f)),
    ("statementOk sys claims #[]", Model.statementOk (zkSys f) (claimsOf f) #[]),
    ("the verifiers accept with the statement checks on", acceptsUnder P f) ]

/-- The claims changed: the first entry of the first claim incremented, the first claim dropped,
a claim appended. -/
def claimsChanges (f : ZkCompactFixture) : List (String × ByteArray) :=
  let cs := claimsOf f
  [ ("first claim entry", encodeClaims (cs.modify 0 (·.modify 0 (· + 1)))),
    ("first claim dropped", encodeClaims (cs.extract 1 cs.size)),
    ("claim appended", encodeClaims (cs.push #[1, 1, 1])),
    ("claims last byte", flipByte f.claims (f.claims.size - 1)) ]

/-- The changes to the claims that a verifier accepts, under both profiles; empty when every
change is rejected. -/
def acceptedClaimsChanges (f : ZkCompactFixture) : List String :=
  (claimsChanges f).filterMap fun (name, c) =>
    if [true, false].any fun stmt =>
        (profileStmt f stmt).verifyCompactZkBytes f.system c f.compact
          || (profileStmt f stmt).verifyBytesZkSingle f.system c f.proof then
      some name
    else none

/-- The keyed hypotheses of the generated-key theorems on the key of a fixture: the template is
the decoded key, the fixed trace the table `(i, i²)` of `512` rows, the key bytes those of
`zkKeyWith k₀ d` for its root `d`. -/
def keyedHypothesesOf (f : ZkCompactFixture) : List (String × Bool) :=
  let k₀ := zkKey f
  let sys := zkSys f
  let root := (k₀.key.preprocessedCommit.bind fun cap => cap[0]?).getD default
  [ ("k₀.key.wireOk", k₀.key.wireOk),
    ("k₀.randomizerWidth < 65536", decide (k₀.randomizerWidth < 65536)),
    ("k₀.minLogDegree < 65536", decide (k₀.minLogDegree < 65536)),
    ("(zkKeyWith k₀ default).check", (zkKeyWith k₀ default).check),
    ("(zkKeyWith k₀ default).toSystem = some sys", (zkKeyWith k₀ default).toSystem.isSome),
    ("fixedTraceOkZk sys T",
      KeyChecks.fixedTraceOk { sys with fri := { sys.fri with logBlowup := sys.fri.logBlowup + 1 } }
        ZkHypotheses.batchFixedTrace),
    ("some circuit has a fixed trace (hfix1)",
      (List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome),
    ("the key bytes are those of zkKeyWith k₀ d for its root d",
      encodeZkKey (zkKeyWith k₀ root) == f.system) ]

#guard fixtures.all fun f => (intHypotheses f).all (·.2)
#guard fixtures.all fun f => acceptedClaimsChanges f == []
#guard fixtures.all fun f => (keyedHypothesesOf f).all (·.2)

/-! ## The bincode single proof of `v6-zk-single` -/

/-- The single-proof fixture with the statement checks on. -/
def singleProfileStmt : Profile :=
  { V6ZkSingle.profile V6ZkSingle.ultraCompact with statementChecks := true }

#guard V6ZkSingle.accepts singleProfileStmt V6ZkSingle.ultraCompact
#guard Model.balanceKeyOk Goldilocks.order
  (KeyChecks.oneShardBounds ZkHypotheses.singleSys singleProfileStmt.bounds) ZkHypotheses.singleSys
#guard Model.statementOk ZkHypotheses.singleSys
  ((decodeClaims V6ZkSingle.ultraCompact.claims).getD #[]) #[]
#guard !V6ZkSingle.acceptsClaimsChanged V6ZkSingle.ultraCompact (·.modify 0 (·.modify 0 (· + 1)))

#eval fixtures.map intHypotheses

end CryptixTest.CertiFRI.Stark.ZkStatementChecks
