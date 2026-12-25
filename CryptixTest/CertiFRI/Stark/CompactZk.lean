import Cryptix.CertiFRI.P3.CompactZk
import CryptixTest.CertiFRI.Stark.ZkHypotheses
import CryptixTest.CertiFRI.Stark.KeygenZkFixtures
import CryptixTest.CertiFRI.Stark.Compact

/-!
# Hiding compact proofs made by multi-stark

The vectors of `CryptixTest/CertiFRI/vectors/stark/v6-zk-compact/<preset>` are written by
`multi-stark/tests/v6_zk_single_fixtures.rs` (`v6_zk_compact_fixtures`) with a copy of the hiding
codec of Ix's `crates/stark-shrinker/src/compact_codec.rs` (`multi-stark/tests/compact_zk/mod.rs`),
at the three Endpoint 1 presets (`compact400KBBalanced`, `ultraCompact400KBZk`,
`compact400KBFast`): the three-circuit system of `v6-zk-single/ultra_compact_400kb_zk` (a fixed
table of `512` rows, the boundary mask of three active circuits), its hiding key
(`system.bin`), the claims (`claims.bin`), one hiding single proof in the compact format
(`compact.bin`) and the same proof in bincode (`proof.bin`). Rust decodes, re-encodes and verifies
the compact proof, and checks that it decodes to the bincode proof.

The checks:

* the compact proof decodes for the key's hiding layout, re-encodes to its bytes, and its bincode
  encoding is `proof.bin` byte for byte;
* `Profile.verifyCompactZkBytes` accepts it, and a profile of another preset rejects it;
* tampered bytes are rejected (`Compact.tampers`), the non-canonical ones by the decoder itself;
* the hypotheses of the hiding theorems the compact theorems are reduced to evaluate to `true`
  (`ZkHypotheses.systemChecks`; at `ultraCompact400KBZk` also the keyed hypotheses), and the
  imported-key hypotheses, the commitment `KeygenZk.fixedRootZk sys T` included, on every fixture.
-/

namespace CryptixTest.CertiFRI.Stark.CompactZk

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.KeygenZk
open CryptixTest.CertiFRI.Stark.V6Bytes CryptixTest.CertiFRI.Stark.StatementHypotheses CryptixTest.CertiFRI.Stark.Compact
open CryptixTest.CertiFRI.Stark.ZkHypotheses
open Cryptix.CertiFRI.Stark.KeyChecks (fixedTraceOk)

/-- A hiding compact fixture. -/
structure ZkCompactFixture where
  system : ByteArray
  claims : ByteArray
  compact : ByteArray
  proof : ByteArray
  fri : FriParams

def balanced : ZkCompactFixture where
  system := include_bytes "../vectors/stark/v6-zk-compact/balanced/system.bin"
  claims := include_bytes "../vectors/stark/v6-zk-compact/balanced/claims.bin"
  compact := include_bytes "../vectors/stark/v6-zk-compact/balanced/compact.bin"
  proof := include_bytes "../vectors/stark/v6-zk-compact/balanced/proof.bin"
  fri := FriParams.compact400KBBalanced

def ultra : ZkCompactFixture where
  system := include_bytes "../vectors/stark/v6-zk-compact/ultra/system.bin"
  claims := include_bytes "../vectors/stark/v6-zk-compact/ultra/claims.bin"
  compact := include_bytes "../vectors/stark/v6-zk-compact/ultra/compact.bin"
  proof := include_bytes "../vectors/stark/v6-zk-compact/ultra/proof.bin"
  fri := FriParams.ultraCompact400KBZk

def fast : ZkCompactFixture where
  system := include_bytes "../vectors/stark/v6-zk-compact/fast/system.bin"
  claims := include_bytes "../vectors/stark/v6-zk-compact/fast/claims.bin"
  compact := include_bytes "../vectors/stark/v6-zk-compact/fast/compact.bin"
  proof := include_bytes "../vectors/stark/v6-zk-compact/fast/proof.bin"
  fri := fastFri

def fixtures : List ZkCompactFixture := [balanced, ultra, fast]

/-- The hiding profile of a fixture: its FRI parameters, one shard of one claim of length `3`. -/
def zkProfile (f : ZkCompactFixture) : Profile where
  fri := f.fri
  bounds := ⟨1, 1, 0, 3, 0, 0⟩
  listSize := 1
  zk := true

def zkKey (f : ZkCompactFixture) : ZkKey := (decodeZkKey f.system).get!

def zkSys (f : ZkCompactFixture) : System Goldilocks Digest := (zkKey f).toSystem.getD noSystem

def decoded? (f : ZkCompactFixture) : Option ZkShardProof :=
  decodeCompactV6Zk (zkKey f).compactShape f.compact

/-- The compact proof decodes, re-encodes to its bytes, and is the bincode proof. -/
def roundTrips (f : ZkCompactFixture) : Bool :=
  ((decoded? f).map fun p =>
      (encodeCompactV6Zk p).data == f.compact.data && (encodeZkSingle p).data == f.proof.data
        && zkSingleWireOk p) == some true

/-- The compact verifier accepts the fixture and agrees with the bincode verifier. -/
def accepts (f : ZkCompactFixture) : Bool :=
  (zkProfile f).verifyCompactZkBytes f.system f.claims f.compact
    && (zkProfile f).verifyBytesZkSingle f.system f.claims f.proof

/-- Every tamper of the compact proof is rejected. -/
def rejectsTampers (f : ZkCompactFixture) : List String :=
  [ ("version", setByte f.compact 0 (· + 1)),
    ("padding bit", setByte f.compact 1 (· ||| 0x80)),
    ("first lookup sum", setByte f.compact 6 (· ^^^ 1)),
    ("middle", setByte f.compact (f.compact.size / 2) (· ^^^ 1)),
    ("last byte", setByte f.compact (f.compact.size - 1) (· ^^^ 1)),
    ("trailing byte", f.compact.push 0),
    ("truncated", f.compact.extract 0 (f.compact.size - 1)),
    ("empty", ByteArray.empty) ].filterMap fun (name, b) =>
    if (zkProfile f).verifyCompactZkBytes f.system f.claims b then some name else none

/-- The decoder itself rejects the non-canonical encodings. -/
def decoderRejects (f : ZkCompactFixture) : Bool :=
  let sh := (zkKey f).compactShape
  (decodeCompactV6Zk sh (setByte f.compact 0 (· + 1))).isNone
    && (decodeCompactV6Zk sh (setByte f.compact 1 (· ||| 0x80))).isNone
    && (decodeCompactV6Zk sh (f.compact.push 0)).isNone
    && (decodeCompactV6Zk sh (f.compact.extract 0 (f.compact.size - 1))).isNone

#guard fixtures.all roundTrips
#guard fixtures.all decoderRejects
#guard fixtures.all accepts
#guard fixtures.all fun f => rejectsTampers f == []
#guard !({ zkProfile balanced with fri := fastFri }).verifyCompactZkBytes balanced.system
  balanced.claims balanced.compact

/-! ## A nonzero commit grinding witness

The presets do not grind in the commit phase, so the challenger neither absorbs nor checks a
commit witness and the STARK verifier accepts a proof whatever witness it carries there.
`commit_pow.bin` and `commit_pow_compact.bin` are the fixture's proof with its first commit witness
set to `1`, in bincode and in the compact format, written by
`multi-stark/tests/v6_zk_single_fixtures.rs` (`nonzero_commit_pow_witness_is_rejected`), whose
verifier rejects both. Lean writes the same bytes for the same change; the profile's size and
statement checks and the STARK verifier accept the changed proof, its grinding witnesses are not
canonical (`Profile.powWitnessCanonicalZk`), and the bincode and compact verifiers reject it. -/

/-- The proof with its first commit grinding witness set to `1`. -/
def withCommitPow (p : ZkShardProof) : ZkShardProof :=
  { p with openingProof := { p.openingProof with
      commitPowWitnesses := p.openingProof.commitPowWitnesses.modify 0 fun _ => 1 } }

/-- The bytes multi-stark writes for the change at each preset: bincode, then compact. -/
def commitPowBytes : List (ZkCompactFixture × ByteArray × ByteArray) :=
  [(balanced, include_bytes "../vectors/stark/v6-zk-compact/balanced/commit_pow.bin",
     include_bytes "../vectors/stark/v6-zk-compact/balanced/commit_pow_compact.bin"),
   (ultra, include_bytes "../vectors/stark/v6-zk-compact/ultra/commit_pow.bin",
     include_bytes "../vectors/stark/v6-zk-compact/ultra/commit_pow_compact.bin"),
   (fast, include_bytes "../vectors/stark/v6-zk-compact/fast/commit_pow.bin",
     include_bytes "../vectors/stark/v6-zk-compact/fast/commit_pow_compact.bin")]

/-- The checks on the changed proof of a fixture, given multi-stark's bincode and compact bytes
of it. -/
def commitPowChecks (f : ZkCompactFixture) (bin cbin : ByteArray) : List (String × Bool) :=
  let P := zkProfile f
  let key := zkKey f
  let sys := zkSys f
  match decoded? f, decodeClaims f.claims with
  | some p, some cs =>
    let q := withCommitPow p
    [("no commit grinding", P.fri.commitPowBits == 0),
     ("a nonzero commit witness", q.openingProof.commitPowWitnesses.any (· != 0)),
     ("bincode bytes", (encodeZkSingle q).data == bin.data),
     ("compact bytes", (encodeCompactV6Zk q).data == cbin.data),
     ("size bounds", Admissible.preambleCoveredOk P.bounds (zkSinglePreamble q cs)),
     ("STARK verifier",
       P.verifySingleZkOf keyedBlake3 key.hidingParams (v6ZkSingleInit key) sys cs q),
     ("statement", P.statementAdmitted sys cs #[]),
     ("not canonical", !P.powWitnessCanonicalZk q),
     ("bincode rejected", !P.verifyBytesZkSingle f.system f.claims bin),
     ("compact rejected", !P.verifyCompactZkBytes f.system f.claims cbin)]
  | _, _ => [("decodes", false)]

#guard commitPowBytes.all fun (f, bin, cbin) => (commitPowChecks f bin cbin).all (·.2)

/-! ## The hypotheses of the theorems

The checks of the hiding theorems (`ZkHypotheses.systemChecks`, written for
`ultraCompact400KBZk` with list size `10`) at each preset: at `ultraCompact400KBZk` all of them,
at the other two presets every check but the preset equality, with the numeric checks at the list
size of the preset's theorems (`L = 8`). -/

/-- The numeric and key checks at list size `L`. -/
def presetChecks (f : ZkCompactFixture) (L : Nat) : List (String × Bool) :=
  let P := zkProfile f
  let key := zkKey f
  let sys := zkSys f
  [ ("decodeZkKey vkBytes = some key", (decodeZkKey f.system).isSome),
    ("key.toSystem = some sys", key.toSystem.isSome),
    ("P.fri = preset", P.fri == f.fri), ("sys.fri = P.fri", sys.fri == P.fri),
    ("key.key.params.logBlowup = 4", key.key.params.logBlowup == 4),
    ("0 < sys.fri.maxLogArity", decide (0 < sys.fri.maxLogArity)),
    ("sys.admissible", sys.admissible),
    ("Admissible.constraintsNumericOkZk p 3 L",
      Admissible.constraintsNumericOkZk Goldilocks.order 3 L P.bounds sys),
    ("Admissible.numericOkZk p 3 L", Admissible.numericOkZk Goldilocks.order 3 L P.bounds sys),
    ("Admissible.constraintsPlainOk sys", Admissible.constraintsPlainOk sys) ]

#guard (presetChecks balanced 8).all (·.2)
#guard (presetChecks fast 8).all (·.2)
#guard (presetChecks ultra 10).all (·.2)
#guard (systemChecks (zkProfile ultra) (zkKey ultra) (zkSys ultra)).all (·.2)
#guard (heights (zkSys ultra)).all (·.2)

/-- The keyed hypotheses at `ultraCompact400KBZk`: the template is the decoded key, the fixed
trace that of `ZkHypotheses.batchFixedTrace`, the key bytes those of `zkKeyWith k₀ d` for its
root `d`. -/
def keyedHypotheses : List (String × Bool) :=
  let k₀ := zkKey ultra
  let sys := zkSys ultra
  let root := (k₀.key.preprocessedCommit.bind fun cap => cap[0]?).getD default
  [ ("k₀.key.wireOk", k₀.key.wireOk),
    ("k₀.randomizerWidth < 65536", decide (k₀.randomizerWidth < 65536)),
    ("k₀.minLogDegree < 65536", decide (k₀.minLogDegree < 65536)),
    ("(zkKeyWith k₀ default).check", (zkKeyWith k₀ default).check),
    ("(zkKeyWith k₀ default).toSystem = some sys", (zkKeyWith k₀ default).toSystem.isSome),
    ("fixedTraceOkZk sys T",
      fixedTraceOk { sys with fri := { sys.fri with logBlowup := sys.fri.logBlowup + 1 } }
        batchFixedTrace),
    ("some circuit has a fixed trace (hfix1)",
      (List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome),
    ("the key bytes are those of zkKeyWith k₀ d for its root d",
      encodeZkKey (zkKeyWith k₀ root) == ultra.system) ]

#guard keyedHypotheses.all (·.2)

/-- The hypotheses of the imported-key theorems on the key bytes of every fixture
(`KeygenZkFixtures.importedKeyChecks`): the key checks, the shape of the fixed table of `512` rows,
and the commitment `KeygenZk.fixedRootZk sys T`, evaluated by the radix-2 coset transform of the
hiding key generator. -/
def importedHypotheses (f : ZkCompactFixture) : List (String × Bool) :=
  KeygenZkFixtures.importedKeyChecks f.system (CryptixTest.CertiFRI.Stark.KeygenZk.tableTrace 512)

#guard fixtures.all fun f => (importedHypotheses f).all (·.2)
#guard !(KeygenZkFixtures.importedKeyChecks ultra.system
  (CryptixTest.CertiFRI.Stark.KeygenZk.tableTrace 256)).all (·.2)

#eval presetChecks balanced 8
#eval keyedHypotheses

end CryptixTest.CertiFRI.Stark.CompactZk
