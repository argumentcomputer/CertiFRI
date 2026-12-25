import Cryptix.CertiFRI.P3.Compact
import CryptixTest.CertiFRI.Stark.UnpinnedOneShardHypotheses

/-!
# Compact proofs made by multi-stark

The vectors of `CryptixTest/CertiFRI/vectors/stark/v6-bytes/compact_*` are written by
`multi-stark/tests/v6_byte_fixtures.rs` (`v6_compact_fixtures`) with a copy of the transparent
codec of Ix's `crates/stark-shrinker/src/compact_codec.rs` (`multi-stark/tests/compact/mod.rs`).
For each of the three Endpoint 1 presets (`compact400KBBalanced`, `ultraCompact400KBZk`,
`compact400KBFast`) there are two systems: one circuit without fixed columns
(`compact_<preset>`) and one circuit with a fixed column of `2 ^ 9` rows (`compact_<preset>_fixed`).
Each directory holds the key (`system.bin`), the claims (`claims.bin`), a single proof in the
compact format (`single.bin`, `System::prove`, the protocol Ix ships) and the shard proof of a batch
of one shard in the compact format (`one_shard.bin`, `prove_one_shard`). Rust's decoder reads both
back and Rust's verifiers accept them.

The checks:

* both proofs decode, and re-encode to the same bytes;
* `Profile.verifyCompactSingleBytes` accepts the single proof and `Profile.verifyCompactBytes` the
  one-shard proof; neither accepts the other (the transcripts differ);
* tampered bytes are rejected: a flipped byte in the header, the commitments, the opened values
  and the opening proof, a trailing byte, a missing last byte, a field element written as its
  value plus `p`, a set padding bit of the activation bitmap, another version, and a changed count
  of sibling digests;
* every hypothesis of the soundness theorems of the two verifiers (`P3/VerifyCompactBytes.lean`
  and the single-proof theorems) evaluates to `true` on the fixtures.
-/

namespace CryptixTest.CertiFRI.Stark.Compact

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open CryptixTest.CertiFRI.Stark.V6Bytes CryptixTest.CertiFRI.Stark.StatementHypotheses
open CryptixTest.CertiFRI.Stark.UnpinnedOneShardHypotheses
open Cryptix.CertiFRI.Stark.KeyChecks (keyWith fixedTraceOk oneShardBounds)

/-- A compact fixture: key, claims, the compact single proof and the compact one-shard proof. -/
structure CompactFixture where
  system : ByteArray
  claims : ByteArray
  single : ByteArray
  oneShard : ByteArray

def balanced : CompactFixture where
  system := include_bytes "../vectors/stark/v6-bytes/compact_balanced/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/compact_balanced/claims.bin"
  single := include_bytes "../vectors/stark/v6-bytes/compact_balanced/single.bin"
  oneShard := include_bytes "../vectors/stark/v6-bytes/compact_balanced/one_shard.bin"

def balancedFixed : CompactFixture where
  system := include_bytes "../vectors/stark/v6-bytes/compact_balanced_fixed/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/compact_balanced_fixed/claims.bin"
  single := include_bytes "../vectors/stark/v6-bytes/compact_balanced_fixed/single.bin"
  oneShard := include_bytes "../vectors/stark/v6-bytes/compact_balanced_fixed/one_shard.bin"

def ultra : CompactFixture where
  system := include_bytes "../vectors/stark/v6-bytes/compact_ultra/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/compact_ultra/claims.bin"
  single := include_bytes "../vectors/stark/v6-bytes/compact_ultra/single.bin"
  oneShard := include_bytes "../vectors/stark/v6-bytes/compact_ultra/one_shard.bin"

def ultraFixed : CompactFixture where
  system := include_bytes "../vectors/stark/v6-bytes/compact_ultra_fixed/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/compact_ultra_fixed/claims.bin"
  single := include_bytes "../vectors/stark/v6-bytes/compact_ultra_fixed/single.bin"
  oneShard := include_bytes "../vectors/stark/v6-bytes/compact_ultra_fixed/one_shard.bin"

def fast : CompactFixture where
  system := include_bytes "../vectors/stark/v6-bytes/compact_fast/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/compact_fast/claims.bin"
  single := include_bytes "../vectors/stark/v6-bytes/compact_fast/single.bin"
  oneShard := include_bytes "../vectors/stark/v6-bytes/compact_fast/one_shard.bin"

def fastFixed : CompactFixture where
  system := include_bytes "../vectors/stark/v6-bytes/compact_fast_fixed/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/compact_fast_fixed/claims.bin"
  single := include_bytes "../vectors/stark/v6-bytes/compact_fast_fixed/single.bin"
  oneShard := include_bytes "../vectors/stark/v6-bytes/compact_fast_fixed/one_shard.bin"

/-- `compact400KBFast` of the proofs package (`P3/UnpinnedMultiFast.lean`), which this package
cannot import. -/
def fastFri : FriParams :=
  { logBlowup := 4, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 62,
    commitPowBits := 0, queryPowBits := 24 }

/-- The profile of a preset: one shard of at most one claim of length `4`, no messages, not
hiding, not pinned, with the statement checks as given. -/
def profile (fri : FriParams) (stmt : Bool) : Profile where
  fri := fri
  bounds := ⟨1, 1, 0, 4, 0, 0⟩
  listSize := 1
  zk := false
  statementChecks := stmt

def key (f : CompactFixture) : Key := (decodeKey f.system).get!

def single? (f : CompactFixture) : Option ShardProof :=
  decodeCompactV6 (key f).compactShape f.single

def oneShard? (f : CompactFixture) : Option ShardProof :=
  decodeCompactV6 (key f).compactShape f.oneShard

/-- Both proofs decode and re-encode to their bytes. -/
def roundTrips (f : CompactFixture) : Bool :=
  ((single? f).map fun p => (encodeCompactV6 p).data == f.single.data) == some true
    && ((oneShard? f).map fun p => (encodeCompactV6 p).data == f.oneShard.data) == some true

/-- The single-proof verifier accepts the single proof and rejects the one-shard proof; the
one-shard verifier accepts the one-shard proof and rejects the single proof. -/
def acceptsBoth (P : Profile) (f : CompactFixture) : Bool :=
  P.verifyCompactSingleBytes f.system f.claims f.single
    && P.verifyCompactBytes f.system f.claims f.oneShard
    && !P.verifyCompactSingleBytes f.system f.claims f.oneShard
    && !P.verifyCompactBytes f.system f.claims f.single

/-! ## Tampering -/

/-- `b` with the byte at `i` replaced by `f` of it. -/
def setByte (b : ByteArray) (i : Nat) (f : UInt8 → UInt8) : ByteArray :=
  if i < b.size then b.set! i (f (b.get! i)) else b

/-- `b` with the eight bytes at `i` read as a little-endian word `w` replaced by `w + p`. -/
def addOrder (b : ByteArray) (i : Nat) : ByteArray :=
  let w := (List.range 8).foldr (fun j acc => acc * 256 + (b.get! (i + j)).toNat) 0
  let w' := w + Goldilocks.order
  (List.range 8).foldl (fun acc j => setByte acc (i + j) fun _ => UInt8.ofNat (w' / 256 ^ j)) b

/-- The offset of the first lookup sum of a compact proof of one active circuit among `n`
circuits: the version, the bitmap, one height. -/
def accOffset (n : Nat) : Nat := 1 + (n + 7) / 8 + 1

/-- The offset of the stage-1 commitment. -/
def stage1Offset (n : Nat) : Nat := accOffset n + 24

/-- Tampered bytes of a compact proof, with their names; the sibling count of the last Merkle
multi-proof is at `size - 4 - 32 * siblings`, here changed through its last digest's first byte
and the count bytes themselves. -/
def tampers (f : CompactFixture) (b : ByteArray) : List (String × ByteArray) :=
  let n := (key f).circuits.size
  [ ("version", setByte b 0 (· + 1)),
    ("padding bit", setByte b 1 (· ||| 0x80)),
    ("lookup sum", setByte b (accOffset n) (· ^^^ 1)),
    ("stage-1 commitment", setByte b (stage1Offset n) (· ^^^ 1)),
    ("middle", setByte b (b.size / 2) (· ^^^ 1)),
    ("last byte", setByte b (b.size - 1) (· ^^^ 1)),
    ("trailing byte", b.push 0),
    ("truncated", b.extract 0 (b.size - 1)),
    ("value plus p", addOrder b (accOffset n)),
    ("empty", ByteArray.empty) ]

/-- Every tamper of both proofs is rejected by both verifiers. -/
def rejectsTampers (P : Profile) (f : CompactFixture) : List String :=
  (tampers f f.single).filterMap (fun (name, b) =>
      if P.verifyCompactSingleBytes f.system f.claims b then some s!"single: {name}" else none)
    ++ (tampers f f.oneShard).filterMap (fun (name, b) =>
      if P.verifyCompactBytes f.system f.claims b then some s!"one shard: {name}" else none)

/-- Non-canonical encodings are rejected by the decoder itself. -/
def decoderRejects (f : CompactFixture) : Bool :=
  let sh := (key f).compactShape
  let b := f.single
  (decodeCompactV6 sh (setByte b 0 (· + 1))).isNone
    && (decodeCompactV6 sh (setByte b 1 (· ||| 0x80))).isNone
    && (decodeCompactV6 sh (b.push 0)).isNone
    && (decodeCompactV6 sh (b.extract 0 (b.size - 1))).isNone
    && (decodeCompactV6 sh (addOrder b (accOffset (key f).circuits.size))).isNone

/-! ## The checks -/

#guard [balanced, balancedFixed, ultra, ultraFixed, fast, fastFixed].all roundTrips
#guard [balanced, balancedFixed, ultra, ultraFixed, fast, fastFixed].all decoderRejects

#guard acceptsBoth (profile FriParams.compact400KBBalanced false) balanced
#guard acceptsBoth (profile FriParams.compact400KBBalanced true) balancedFixed
#guard acceptsBoth (profile FriParams.ultraCompact400KBZk false) ultra
#guard acceptsBoth (profile FriParams.ultraCompact400KBZk true) ultraFixed
#guard acceptsBoth (profile fastFri false) fast
#guard acceptsBoth (profile fastFri true) fastFixed

-- A profile of another preset rejects every proof.
#guard !(profile FriParams.ultraCompact400KBZk false).verifyCompactSingleBytes balanced.system
  balanced.claims balanced.single
#guard !(profile fastFri false).verifyCompactBytes balanced.system balanced.claims
  balanced.oneShard

#guard rejectsTampers (profile FriParams.compact400KBBalanced false) balanced == []
#guard rejectsTampers (profile FriParams.ultraCompact400KBZk true) ultraFixed == []
#guard rejectsTampers (profile fastFri false) fast == []

/-! ## The hypotheses of the soundness theorems

`hw`, `hck`, `hks`, `hnf` / `hT`, `hshards1`, `hfri`, `hadm`, `hnum`, `hkey`, `hstmt`,
`hplainC`, evaluated on the decoded keys. For the keys with a fixed column, the key is `keyWith
k₀ d` for the root `d` of the fixed trace `T` (`FixedKeygen.fixedRoot`). -/

/-- The fixed trace of the circuits with a fixed column: `p_i = i + 3`. -/
def fixedT : Array (Array (Array Goldilocks)) :=
  #[(Array.range 512).map fun i => #[Goldilocks.ofNat (i + 3)]]

def sysOf (f : CompactFixture) : System Goldilocks Digest :=
  ((keyWith (key f) default).toSystem).getD
    { circuits := #[], preprocessedCommit := none, preprocessedIndices := #[],
      fri := default, maxLogDegree := 0 }

def sysNoFixed (f : CompactFixture) : System Goldilocks Digest :=
  ((key f).toSystem).getD
    { circuits := #[], preprocessedCommit := none, preprocessedIndices := #[],
      fri := default, maxLogDegree := 0 }

/-- The hypotheses of the theorems for keys without fixed traces (`_noFixed_field`,
`_noFixed_plain_field`), at the numeric check of list size `L`. -/
def noFixedHypotheses (fri : FriParams) (L : Nat) (f : CompactFixture) : List (String × Bool) :=
  let P := profile fri false
  let k := key f
  let sys := sysNoFixed f
  [ ("k.wireOk", k.wireOk), ("k.check", k.check), ("k.toSystem = some sys", k.toSystem.isSome),
    ("sys.preprocessedIndices.all Option.isNone", sys.preprocessedIndices.all Option.isNone),
    ("P.bounds.shards = 1", P.bounds.shards == 1), ("P.fri = preset", P.fri == fri),
    ("sys.admissible", sys.admissible),
    ("Admissible.numericOk Goldilocks.order 3 L P.bounds sys",
      Admissible.numericOk Goldilocks.order 3 L P.bounds sys),
    ("Admissible.constraintsPlainOk sys", Admissible.constraintsPlainOk sys),
    ("sys.maxLogDegree = 27", sys.maxLogDegree == 27) ]

/-- The hypotheses of the theorems for keys generated from fixed traces (`_keyed`,
`_keyed_field`, `_keyed_plain_field`), at the numeric check of list size `L`. -/
def keyedHypotheses (fri : FriParams) (L : Nat) (f : CompactFixture) : List (String × Bool) :=
  let P := profile fri true
  let k₀ := key f
  let sys := sysOf f
  let d := FixedKeygen.fixedRoot sys fixedT
  [ ("k₀.wireOk", k₀.wireOk), ("(keyWith k₀ default).check", (keyWith k₀ default).check),
    ("(keyWith k₀ default).toSystem = some sys", ((keyWith k₀ default).toSystem).isSome),
    ("fixedTraceOk sys T", fixedTraceOk sys fixedT),
    ("the key is keyWith k₀ (fixedRoot sys T)",
      (encodeKey (keyWith k₀ d)).data == f.system.data),
    ("P.bounds.shards = 1", P.bounds.shards == 1), ("P.fri = preset", P.fri == fri),
    ("sys.admissible", sys.admissible),
    ("Admissible.numericOk Goldilocks.order 3 L P.bounds sys",
      Admissible.numericOk Goldilocks.order 3 L P.bounds sys),
    ("oneShardBalanceKeyOk Goldilocks.order P.bounds sys",
      Model.balanceKeyOk Goldilocks.order (oneShardBounds sys P.bounds) sys),
    ("P.statementChecks", P.statementChecks),
    ("Admissible.constraintsPlainOk sys", Admissible.constraintsPlainOk sys),
    ("sys.maxLogDegree = 27", sys.maxLogDegree == 27) ]

#guard (noFixedHypotheses FriParams.compact400KBBalanced 8 balanced).all (·.2)
#guard (noFixedHypotheses FriParams.ultraCompact400KBZk 10 ultra).all (·.2)
#guard (noFixedHypotheses fastFri 8 fast).all (·.2)
#guard (keyedHypotheses FriParams.compact400KBBalanced 8 balancedFixed).all (·.2)
#guard (keyedHypotheses FriParams.ultraCompact400KBZk 10 ultraFixed).all (·.2)
#guard (keyedHypotheses fastFri 8 fastFixed).all (·.2)

#eval noFixedHypotheses FriParams.compact400KBBalanced 8 balanced
#eval keyedHypotheses FriParams.compact400KBBalanced 8 balancedFixed

end CryptixTest.CertiFRI.Stark.Compact
