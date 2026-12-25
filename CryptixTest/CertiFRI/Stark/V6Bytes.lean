import Lean.Elab.Term
import Cryptix.CertiFRI.P3.VerifyBytes

/-!
# The byte-level verifier on `v6` batch proofs made by multi-stark

The files under `CryptixTest/CertiFRI/vectors/stark/v6-bytes` are verifying keys
(`system.bin`), expected claims (`claims.bin`) and batch proofs (`proof.bin`)
in multi-stark's `v6` wire format, written by the Rust prover; `claims.json`
records how each was made. They are the fixtures of Ix's multi-stark verifier
tests (`Tests/Fixtures/MultiStark`):

* `grouped_prep`: two circuits, the second with a fixed table, grouped
  cross-circuit lookups, one shard;
* `single_no_prep`: one circuit without a fixed table, one lookup, one shard;
* `prep_first`: two circuits, the one with a fixed table first, one shard;
* `two_shard`: the key of `grouped_prep`, two shards, each with one circuit
  active, so each leaves the other circuit inactive; the second shard leaves
  the circuit with the fixed table inactive;
* `memseg_two_shard`: one circuit, two shards, two batch messages;
* `pinned_three_shard`, `pinned_three_shard_8ary`: the circuits of
  `grouped_prep` in three shards with stage-1 pinning
  (`Cryptix/CertiFRI/Stark/Pinned.lean`), at the multi-circuit profile's parameters
  and folding by eight;
* `pinned_one_shard`, `pinned_one_shard_8ary`: the same keys proved in one
  shard (`prove_one_shard`), verified under `Profile.oneShard`;
* `ep1_balanced`, `ep1_compact`: the circuit of `single_no_prep` at the two
  Endpoint 1 parameter sets.

The first five keys fold by two (`maxLogArity = 1`) with blowup `16`, `77`
queries, no commit grinding and `10` bits of query grinding. These are not the
parameters of any profile with a 128-bit theorem; the test is about the
decoders and the verifier, not about the parameters. The parameters of the
other fixtures are given in their section below. All fixtures are written by
`multi-stark/tests/v6_byte_fixtures.rs`; the first five are those of Ix's
generator, byte for byte, with the key in layout version `7`: the pinning flag
added as an eighth parameter and the version raised from `6`.

For each fixture the test builds a `Profile` with the key's FRI parameters and
the batch's sizes as bounds, and checks that `Profile.verifyBytes` accepts
with the messages the proof carries (`messagesOf`), that it rejects after any
of a set of changes to the proof, the claims, the messages or the profile,
and the values of the key checks (`System.admissible`, `Admissible.numericOk`
at `L = 1`, `Admissible.openingOk`, `Admissible.singleOk`). It also checks the effect of
`Profile.rejectInactivePreprocessed` on `two_shard`, and a set of proofs
changed by multi-stark's own fixture generator: a fixed table proved at a
height other than its own (`prep_first/logdeg_*`), a nonzero commit
proof-of-work witness when no commit grinding is configured
(`single_no_prep/nonzero_cpow`), and a valid proof for a key with parameters
below the fixtures' (`single_no_prep/below_floor`). The pinned fixtures'
bounds carry the exact row sums of their batches, and one row fewer in either
row budget makes the pinned verifier reject. Encodings of a valid proof that
are not canonical (`noncanonical/`) and keys of layout version `6`
(`legacy_v6_keys/`) are rejected.

This is a test on a handful of proofs. Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6Bytes

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## Reading the files -/

/-- The bytes whose codes are the characters of `s`, each below `256`. -/
def ofCharCodes (s : String) : ByteArray :=
  ⟨(s.toList.map fun c => c.toNat.toUInt8).toArray⟩

open Lean Elab Term in
/-- `include_bytes "path"`: the contents of the file at `path`, relative to
the source file, read when the term is elaborated. The bytes are carried as a
string literal of characters `0` to `255` (`ofCharCodes`). -/
elab "include_bytes " path:str : term => do
  let ctx ← readThe Lean.Core.Context
  let some dir := (System.FilePath.mk ctx.fileName).parent
    | throwError "cannot compute the directory of `{ctx.fileName}`"
  let bytes ← IO.FS.readBinFile (dir / path.getString)
  let s := String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat)
  return Lean.mkApp (Lean.mkConst ``ofCharCodes) (Lean.mkStrLit s)

/-- A key, expected claims and a batch proof, with the sizes of the batch. -/
structure Fixture where
  /-- The verifying key. -/
  system : ByteArray
  /-- The expected claims. -/
  claims : ByteArray
  /-- The batch proof. -/
  proof : ByteArray
  /-- The number of shards, of claims of a shard, of messages, and the longest
  claim or message. -/
  bounds : BatchBounds

def groupedPrep : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/grouped_prep/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/grouped_prep/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/grouped_prep/proof.bin"
  bounds := ⟨1, 1, 0, 3, 0, 0⟩

def singleNoPrep : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/single_no_prep/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/single_no_prep/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/single_no_prep/proof.bin"
  bounds := ⟨1, 1, 0, 4, 0, 0⟩

def prepFirst : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/prep_first/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/prep_first/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/prep_first/proof.bin"
  bounds := ⟨1, 1, 0, 3, 0, 0⟩

def twoShard : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/two_shard/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/two_shard/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/two_shard/proof.bin"
  bounds := ⟨2, 1, 0, 3, 0, 0⟩

def memsegTwoShard : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/memseg_two_shard/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/memseg_two_shard/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/memseg_two_shard/proof.bin"
  bounds := ⟨2, 0, 2, 3, 0, 0⟩

/-! ## The profile of the fixtures -/

/-- The FRI parameters of every fixture key: blowup `16`, a final polynomial
of one coefficient, folding by two, `77` queries, no commit grinding, `10`
bits of query grinding. -/
def fixtureFri : FriParams where
  logBlowup := 4
  logFinalPolyLen := 0
  maxLogArity := 1
  numQueries := 77
  commitPowBits := 0
  queryPowBits := 10

/-- The profile of a fixture: the fixtures' FRI parameters, its sizes as
bounds, unique decoding, no hiding, inactive fixed traces allowed. -/
def profile (f : Fixture) : Profile where
  fri := fixtureFri
  bounds := f.bounds
  listSize := 1
  zk := false

/-- The system the key of a fixture describes. -/
def system? (f : Fixture) : Option (System Goldilocks Digest) :=
  (decodeKey f.system).bind Key.toSystem

/-- The batch proof of a fixture. -/
def batch? (f : Fixture) : Option Batch :=
  decodeBatch f.proof

/-- The expected messages of a fixture: the messages its proof carries, read
with the pinned decoder or, failing that, the unpinned one, encoded as the
verifiers take them. -/
def messagesOf (f : Fixture) : ByteArray :=
  encodeMessages ((pinnedBatchMessagesOf f.proof).getD ((batchMessagesOf f.proof).getD #[]))

/-- The expected messages of a fixture with the multiplicity of the first one
negated, or one pulled message added if there is none. -/
def otherMessages (f : Fixture) : ByteArray :=
  let ms := (pinnedBatchMessagesOf f.proof).getD ((batchMessagesOf f.proof).getD #[])
  encodeMessages <| match ms[0]? with
    | some m => ms.set! 0 { m with multiplicity := -m.multiplicity }
    | none => #[{ args := #[Goldilocks.ofNat 16, 1, 0], multiplicity := -1 }]

/-- The bytes with the low bit of the byte at `i` flipped. -/
def flipByte (bs : ByteArray) (i : Nat) : ByteArray :=
  if h : i < bs.size then bs.set i (bs[i] ^^^ 1) h else bs

/-! ## The checks -/

/-- The profile accepts the fixture. -/
def accepts (P : Profile) (f : Fixture) : Bool :=
  P.verifyBytes f.system f.claims (messagesOf f) f.proof

/-- Changes to the proof, the claims or the profile, each of which must make
the verifier reject. -/
def changes (f : Fixture) : List (String × Bool) :=
  let P := profile f
  let n := f.proof.size
  [("proof byte 12", P.verifyBytes f.system f.claims (messagesOf f) (flipByte f.proof 12)),
   ("proof middle byte", P.verifyBytes f.system f.claims (messagesOf f) (flipByte f.proof (n / 2))),
   ("proof tail byte", P.verifyBytes f.system f.claims (messagesOf f) (flipByte f.proof (n - 17))),
   ("proof last byte", P.verifyBytes f.system f.claims (messagesOf f) (flipByte f.proof (n - 1))),
   ("truncated proof", P.verifyBytes f.system f.claims (messagesOf f) (f.proof.extract 0 (n - 1))),
   ("claims first byte", P.verifyBytes f.system (flipByte f.claims 0) (messagesOf f) f.proof),
   ("claims last byte", P.verifyBytes f.system (flipByte f.claims (f.claims.size - 1)) (messagesOf f) f.proof),
   ("key last byte", P.verifyBytes (flipByte f.system (f.system.size - 1)) f.claims (messagesOf f) f.proof),
   ("other messages", P.verifyBytes f.system f.claims (otherMessages f) f.proof),
   ("messages last byte", P.verifyBytes f.system f.claims (flipByte (messagesOf f) ((messagesOf f).size - 1)) f.proof),
   ("one shard fewer", accepts { P with bounds := { f.bounds with shards := f.bounds.shards - 1 } } f),
   ("shorter claims and messages", accepts { P with bounds := { f.bounds with len := f.bounds.len - 1 } } f),
   ("one more query", accepts { P with fri := { fixtureFri with numQueries := 78 } } f),
   ("hiding", accepts { P with zk := true } f)]

/-- The names of the changes after which the verifier still accepts. -/
def acceptedChanges (f : Fixture) : List String :=
  (changes f).filterMap fun (name, ok) => if ok then some name else none

/-- The values of the checks on the key and the bounds: `System.admissible`,
`Admissible.numericOk` over `GoldilocksExt3` at `L = 1`,
`Admissible.openingOk` and `Admissible.singleOk`. -/
def keyChecks (f : Fixture) : Option (Bool × Bool × Bool × Bool) :=
  (system? f).map fun sys =>
    (sys.admissible, Admissible.numericOk Goldilocks.order 3 1 f.bounds sys,
      Admissible.openingOk 3 sys, Admissible.singleOk f.bounds sys)

/-- The value of the check of active fixed traces on a fixture. -/
def fixedActive (f : Fixture) : Option Bool := do
  let sys ← system? f
  let b ← batch? f
  pure (Admissible.fixedActiveOk sys b.preamble)

/-! ## Acceptance -/

#guard accepts (profile groupedPrep) groupedPrep
#guard accepts (profile singleNoPrep) singleNoPrep
#guard accepts (profile prepFirst) prepFirst
#guard accepts (profile twoShard) twoShard
#guard accepts (profile memsegTwoShard) memsegTwoShard

/-! ## Rejection of changed proofs, claims, keys and profiles -/

#guard acceptedChanges groupedPrep == []
#guard acceptedChanges singleNoPrep == []
#guard acceptedChanges prepFirst == []
#guard acceptedChanges twoShard == []
#guard acceptedChanges memsegTwoShard == []

/-! ## The checks on the keys

Every key is admissible, within the numeric bounds at `L = 1` and within the
tensor batching. Only `single_no_prep` has one circuit and one shard;
`memseg_two_shard` has one circuit and two shards, the others two circuits. -/

#guard keyChecks groupedPrep == some (true, true, true, false)
#guard keyChecks singleNoPrep == some (true, true, true, true)
#guard keyChecks prepFirst == some (true, true, true, false)
#guard keyChecks twoShard == some (true, true, true, false)
#guard keyChecks memsegTwoShard == some (true, true, true, false)

/-! ## Inactive fixed traces

In `two_shard` the second shard leaves the circuit with the fixed table
inactive. multi-stark accepts that batch and so does the verifier by default;
a profile with `rejectInactivePreprocessed` rejects it, and accepts the other
fixtures, in which every circuit with a fixed table is active. -/

/-- The profile of a fixture, rejecting inactive fixed traces. -/
def strict (f : Fixture) : Profile :=
  { profile f with rejectInactivePreprocessed := true }

#guard fixedActive twoShard == some false
#guard accepts (profile twoShard) twoShard
#guard !accepts (strict twoShard) twoShard

#guard fixedActive groupedPrep == some true
#guard fixedActive prepFirst == some true
#guard accepts (strict groupedPrep) groupedPrep
#guard accepts (strict singleNoPrep) singleNoPrep
#guard accepts (strict prepFirst) prepFirst
#guard accepts (strict memsegTwoShard) memsegTwoShard

/-! ## Proofs changed by the fixture generator -/

/-- `prep_first` with its fixed table of four rows proved at log height `0`,
`1`, `3` and `4` in place of `2`. -/
def prepFirstHeightMutants : List ByteArray :=
  [include_bytes "../vectors/stark/v6-bytes/prep_first/logdeg_0/proof.bin",
   include_bytes "../vectors/stark/v6-bytes/prep_first/logdeg_1/proof.bin",
   include_bytes "../vectors/stark/v6-bytes/prep_first/logdeg_3/proof.bin",
   include_bytes "../vectors/stark/v6-bytes/prep_first/logdeg_4/proof.bin"]

#guard prepFirstHeightMutants.all fun p => !accepts (profile prepFirst) { prepFirst with proof := p }

/-- `single_no_prep` with a nonzero commit proof-of-work witness. -/
def nonzeroCommitPow : ByteArray :=
  include_bytes "../vectors/stark/v6-bytes/single_no_prep/nonzero_cpow/proof.bin"

-- At zero commit grinding the witness is neither absorbed nor checked
-- (`Challenger.checkWitness`, as Plonky3's `check_witness`), so the STARK
-- verifier alone accepts the changed proof; the byte-level verifier requires
-- the witness to be `0` (`Profile.powWitnessesCanonical`), as multi-stark's
-- does, and rejects it.
#guard !accepts (profile singleNoPrep) { singleNoPrep with proof := nonzeroCommitPow }
#guard match decodeKey singleNoPrep.system, decodeBatch nonzeroCommitPow with
  | some k, some b => match k.toSystem with
    | some sys => (profile singleNoPrep).verifyBatch (v6BatchInit k) sys b
        && !(profile singleNoPrep).powWitnessesCanonical b
    | none => false
  | _, _ => false

/-! ## Non-canonical encodings

The files under `noncanonical` are a key without fixed traces and without
grinding (blowup `16`, `77` queries), the claims, a valid proof, and three
other encodings of it, each of which multi-stark's verifier rejects
(`multi-stark/tests/v6_byte_fixtures.rs`, `noncanonical_encodings_are_rejected`):
a commit grinding witness of `1`, a query grinding witness of `1`, and the
fixed-trace openings as a present but empty round (`Some(vec![])`) in place of
an absent one. The byte-level verifier rejects the same three. -/

/-- The valid proof of `noncanonical`. -/
def zeroPow : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/noncanonical/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/noncanonical/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/noncanonical/proof.bin"
  bounds := ⟨1, 1, 0, 4, 0, 0⟩

/-- The profile of `noncanonical`: no grinding in either phase. -/
def zeroPowProfile : Profile :=
  { profile zeroPow with fri := { fixtureFri with queryPowBits := 0 } }

/-- The three other encodings of the proof of `noncanonical`. -/
def noncanonicalProofs : List (String × ByteArray) :=
  [("commit_pow", include_bytes "../vectors/stark/v6-bytes/noncanonical/commit_pow.bin"),
   ("query_pow", include_bytes "../vectors/stark/v6-bytes/noncanonical/query_pow.bin"),
   ("empty_prep", include_bytes "../vectors/stark/v6-bytes/noncanonical/empty_prep.bin")]

#guard accepts zeroPowProfile zeroPow
#guard noncanonicalProofs.all fun (_, p) => !accepts zeroPowProfile { zeroPow with proof := p }
-- The grinding witnesses decode and fail `powWitnessesCanonical`; the empty
-- round of fixed-trace openings does not decode.
#guard noncanonicalProofs.map (fun (n, p) => (n, (decodeBatch p).map zeroPowProfile.powWitnessesCanonical)) ==
  [("commit_pow", some false), ("query_pow", some false), ("empty_prep", none)]
-- Present and empty differs from absent in one tag byte and an empty length.
#guard (noncanonicalProofs.getD 2 ("", .empty)).2.size == zeroPow.proof.size + 8

/-- A valid proof for the circuit of `single_no_prep` under blowup `4`, `4`
queries, one bit of commit grinding and two bits of query grinding. -/
def belowFloor : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/single_no_prep/below_floor/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/single_no_prep/below_floor/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/single_no_prep/below_floor/proof.bin"
  bounds := ⟨1, 1, 0, 4, 0, 0⟩

/-- The parameters of `belowFloor`. -/
def belowFloorFri : FriParams :=
  { logBlowup := 2, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 4, commitPowBits := 1,
    queryPowBits := 2 }

-- A profile fixes the parameters: the proof is accepted under its own and
-- rejected under those of the other fixtures.
#guard accepts { profile belowFloor with fri := belowFloorFri } belowFloor
#guard !accepts (profile belowFloor) belowFloor

/-! ## Keys of layout version `6`

Ix's `stark-key` wrote keys with seven `u16` parameters and no pinning flag under version `6`.
The files under `legacy_v6_keys` are such keys, for the circuits of five fixtures, whose proofs
are unchanged. They decode to nothing (`Wire.keyVersion` is `7`), and the verifier rejects
them with the fixture's proof. -/

/-- A `u16`, as two bytes. -/
def u16Bytes (n : Nat) : ByteArray := ⟨(encU16 n).toArray⟩

/-- The keys of layout version `6` of `grouped_prep`, `memseg_two_shard`, `prep_first`,
`single_no_prep` and `two_shard`, with the fixtures of the same circuits. -/
def legacyKeys : List (ByteArray × Fixture) :=
  [(include_bytes "../vectors/stark/v6-bytes/legacy_v6_keys/grouped_prep.bin", groupedPrep),
   (include_bytes "../vectors/stark/v6-bytes/legacy_v6_keys/memseg_two_shard.bin", memsegTwoShard),
   (include_bytes "../vectors/stark/v6-bytes/legacy_v6_keys/prep_first.bin", prepFirst),
   (include_bytes "../vectors/stark/v6-bytes/legacy_v6_keys/single_no_prep.bin", singleNoPrep),
   (include_bytes "../vectors/stark/v6-bytes/legacy_v6_keys/two_shard.bin", twoShard)]

#guard legacyKeys.all fun (k, _) => k[0]! == 6 && k[1]! == 0
#guard legacyKeys.all fun (k, _) => (decodeKey k).isNone
#guard legacyKeys.all fun (k, f) => !accepts (profile f) { f with system := k }
-- The current key of each is the legacy key with the version raised and the flag `0` inserted
-- after the seven parameters.
#guard legacyKeys.all fun (k, f) =>
  f.system == (u16Bytes keyVersion ++ k.extract 2 52 ++ u16Bytes 0 ++ k.extract 52 k.size)
-- With only its version raised, a legacy key of one circuit has its circuit count `1` read as
-- the pinning flag; it still fails to decode, at the circuit records.
#guard legacyKeys.all fun (k, _) => (decodeKey (u16Bytes keyVersion ++ k.extract 2 k.size)).isNone

/-! ## Stage-1 pinning

`pinned_three_shard` is the key of `grouped_prep` with the pinning flag, at the
parameters of the multi-circuit profile (blowup `4`, folding by two, `128`
queries, `20` bits of query grinding), proved in three shards: both circuits,
the first alone, the second (with the fixed table) alone.
`pinned_three_shard_8ary` is the same batch folding by eight (blowup `16`, `58`
queries, `8` bits of query grinding). `pinned_three_shard/no_z0_opening` has
the pinned transcript and the claimed values of `pinned_three_shard`, but shard
proofs whose opening proofs do not open the stage-1 columns at `z₀`.

`ep1_balanced` and `ep1_compact` are the circuit of `single_no_prep`, without
pinning, at the two Endpoint 1 parameter sets: blowup `16`, folding by eight,
`58` queries and `28` bits of query grinding, and `55` queries and `30` bits. -/

def pinnedThreeShard : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard/proof.bin"
  bounds := ⟨3, 1, 0, 3, 16, 40⟩

def pinnedThreeShard8ary : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard_8ary/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard_8ary/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/pinned_three_shard_8ary/proof.bin"
  bounds := ⟨3, 1, 0, 3, 16, 40⟩

def ep1Balanced : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/ep1_balanced/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/ep1_balanced/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/ep1_balanced/proof.bin"
  bounds := ⟨1, 1, 0, 4, 0, 0⟩

def ep1Compact : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/ep1_compact/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/ep1_compact/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/ep1_compact/proof.bin"
  bounds := ⟨1, 1, 0, 4, 0, 0⟩

/-- The multi-circuit profile's FRI parameters. -/
def multiCircuitFri : FriParams :=
  { logBlowup := 2, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 128,
    commitPowBits := 0, queryPowBits := 20 }

/-- The FRI parameters of `pinned_three_shard_8ary`. -/
def eightAryFri : FriParams :=
  { logBlowup := 4, logFinalPolyLen := 0, maxLogArity := 3, numQueries := 58,
    commitPowBits := 0, queryPowBits := 8 }

/-- Endpoint 1, balanced. -/
def ep1BalancedFri : FriParams :=
  { logBlowup := 4, logFinalPolyLen := 0, maxLogArity := 3, numQueries := 58,
    commitPowBits := 0, queryPowBits := 28 }

/-- Endpoint 1, compact. -/
def ep1CompactFri : FriParams :=
  { logBlowup := 4, logFinalPolyLen := 0, maxLogArity := 3, numQueries := 55,
    commitPowBits := 0, queryPowBits := 30 }

/-- A profile with the given FRI parameters, the fixture's sizes as bounds,
unique decoding, no hiding, and the given pinning flag. -/
def profileOf (fri : FriParams) (f : Fixture) (pinning : Bool) : Profile where
  fri := fri
  bounds := f.bounds
  listSize := 1
  zk := false
  stage1Pinning := pinning

/-- The profile selects the verifier and accepts the fixture. -/
def acceptsAny (P : Profile) (f : Fixture) : Bool :=
  P.verifyBytesAny f.system f.claims (messagesOf f) f.proof

/-- The byte offset of the claimed values at `z₀` in a pinned proof: the
proof's length minus that of the list of claimed values (a `u64` length per
list, `24` bytes per value). -/
def pinnedOffset (f : Fixture) : Nat :=
  match decodeBatchPinned f.proof with
  | some pb =>
    f.proof.size - (8 + pb.pinned.foldl (fun acc shard =>
      acc + 8 + shard.foldl (fun acc row => acc + 8 + 24 * row.size) 0) 0)
  | none => 0

/-- The bytes with the `24`-byte blocks at `i` and `j` exchanged. -/
def swapBlocks (bs : ByteArray) (i j : Nat) : ByteArray :=
  let a := bs.extract i (i + 24)
  let b := bs.extract j (j + 24)
  (bs.extract 0 i ++ b ++ bs.extract (i + 24) j ++ a ++ bs.extract (j + 24) bs.size)

/-- The key bytes with the pinning flag (the eighth parameter, at byte `52`)
set to `v`. -/
def withFlag (key : ByteArray) (v : UInt8) : ByteArray :=
  if h : 52 < key.size then key.set 52 v h else key

/-- `pinned_three_shard` with its shard proofs made without the `z₀` openings. -/
def noZ0Opening : ByteArray :=
  include_bytes "../vectors/stark/v6-bytes/pinned_three_shard/no_z0_opening/proof.bin"

/-- Changes to a pinned fixture, each of which must make the verifier the
profile selects reject. -/
def pinnedChanges (fri : FriParams) (f : Fixture) : List (String × Bool) :=
  let P := profileOf fri f true
  let n := f.proof.size
  let o := pinnedOffset f
  -- The first value: after the list's length, the first shard's and the first
  -- circuit's.
  let first := o + 24
  let any (vk claims msgs proof : ByteArray) := P.verifyBytesAny vk claims msgs proof
  [("first pinned value", any f.system f.claims (messagesOf f) (flipByte f.proof first)),
   ("last pinned value", any f.system f.claims (messagesOf f) (flipByte f.proof (n - 24))),
   ("pinned values swapped", any f.system f.claims (messagesOf f) (swapBlocks f.proof first (first + 24))),
   ("pinned values dropped", any f.system f.claims (messagesOf f) (f.proof.extract 0 o)),
   ("proof byte 12", any f.system f.claims (messagesOf f) (flipByte f.proof 12)),
   ("proof middle byte", any f.system f.claims (messagesOf f) (flipByte f.proof (o / 2))),
   ("truncated proof", any f.system f.claims (messagesOf f) (f.proof.extract 0 (n - 1))),
   ("claims last byte", any f.system (flipByte f.claims (f.claims.size - 1)) (messagesOf f) f.proof),
   ("other messages", any f.system f.claims (otherMessages f) f.proof),
   ("key without the flag", any (withFlag f.system 0) f.claims (messagesOf f) f.proof),
   ("key flag 2", any (withFlag f.system 2) f.claims (messagesOf f) f.proof),
   ("profile without pinning", acceptsAny (profileOf fri f false) f),
   ("pinned profile, verifyBytes", P.verifyBytes f.system f.claims (messagesOf f) f.proof),
   ("unpinned profile, unpinned key",
     (profileOf fri f false).verifyBytesAny (withFlag f.system 0) f.claims (messagesOf f) f.proof),
   ("one shard fewer",
     acceptsAny { P with bounds := { f.bounds with shards := f.bounds.shards - 1 } } f),
   ("row budget one fewer",
     acceptsAny { P with bounds := { f.bounds with rows := f.bounds.rows - 1 } } f),
   ("lookup row budget one fewer",
     acceptsAny { P with bounds := { f.bounds with lookupRows := f.bounds.lookupRows - 1 } } f),
   ("one more query", acceptsAny { P with fri := { fri with numQueries := fri.numQueries + 1 } } f),
   ("hiding", acceptsAny { P with zk := true } f)]

/-- The names of the changes after which the verifier still accepts. -/
def acceptedPinnedChanges (fri : FriParams) (f : Fixture) : List String :=
  (pinnedChanges fri f).filterMap fun (name, ok) => if ok then some name else none

#guard pinnedOffset pinnedThreeShard != 0
#guard acceptsAny (profileOf multiCircuitFri pinnedThreeShard true) pinnedThreeShard
#guard acceptsAny (profileOf eightAryFri pinnedThreeShard8ary true) pinnedThreeShard8ary
#guard (profileOf multiCircuitFri pinnedThreeShard true).verifyBytesPinned
  pinnedThreeShard.system pinnedThreeShard.claims (messagesOf pinnedThreeShard)
  pinnedThreeShard.proof
#guard acceptedPinnedChanges multiCircuitFri pinnedThreeShard == []
#guard acceptedPinnedChanges eightAryFri pinnedThreeShard8ary == []

-- The decoded keys fit the wire format.
#guard (decodeKey groupedPrep.system).map Key.wireOk == some true
#guard (decodeKey pinnedThreeShard.system).map Key.wireOk == some true

-- The shard proofs must open the stage-1 columns at `z₀`.
#guard !acceptsAny (profileOf multiCircuitFri pinnedThreeShard true)
  { pinnedThreeShard with proof := noZ0Opening }
#guard (decodeBatchPinned noZ0Opening).isSome

-- A pinned profile rejects a key and a proof without pinning, and a key of an
-- unpinned fixture with the flag set.
#guard !acceptsAny (profileOf fixtureFri groupedPrep true) groupedPrep
#guard !acceptsAny (profileOf fixtureFri twoShard true)
  { twoShard with system := withFlag twoShard.system 1 }
#guard acceptsAny (profileOf fixtureFri twoShard false) twoShard
#guard !acceptsAny (profileOf fixtureFri twoShard false)
  { twoShard with system := withFlag twoShard.system 1 }

-- `verifyBytesAny` is `verifyBytes` on the unpinned fixtures.
#guard [groupedPrep, singleNoPrep, prepFirst, twoShard, memsegTwoShard].all fun f =>
  acceptsAny (profile f) f

/-- The pinned key's system, built whatever its flag. -/
def pinnedSystem? (f : Fixture) : Option (System Goldilocks Digest) :=
  (decodeKey f.system).bind Key.toPinnedSystem

#guard (pinnedSystem? pinnedThreeShard).isSome
#guard (system? pinnedThreeShard).isNone
#guard (pinnedSystem? groupedPrep).isNone

/-! ### The row budgets

The rows of a pinned batch, read off its headers (`Admissible.preambleRows`):
the sum of the trace heights of the pairs (shard, active circuit), and the same
sum with each height times the number of lookups of the circuit. Both keys
have two circuits with `3` and `2` lookups, every trace has `4` rows, and the
three shards activate both circuits, the first, and the second: `16` rows and
`4 · (3 + 2) + 4 · 3 + 4 · 2 = 40` lookup rows. The fixtures' bounds are these
sums exactly, so one row fewer in either budget rejects the batch (the
changes `row budget one fewer` and `lookup row budget one fewer` above). -/

/-- The two row sums of a pinned fixture's batch, and whether its bounds pass
the numeric check of the pinned verifier at `L`. -/
def pinnedRows (f : Fixture) (L : Nat) : Option (Nat × Nat × Bool) := do
  let sys ← pinnedSystem? f
  let pb ← decodeBatchPinned f.proof
  pure (Admissible.preambleRows (fun _ => 1) sys pb.batch.preamble,
    Admissible.preambleRows (fun c => c.graph.lookups.size) sys pb.batch.preamble,
    Admissible.pinningOk Goldilocks.order 3 L f.bounds sys)

#guard pinnedRows pinnedThreeShard 5 == some (16, 40, true)
#guard pinnedRows pinnedThreeShard8ary 8 == some (16, 40, true)

/-! ### The largest admissible row budgets of a key

`Admissible.pinningOk` reads the row budgets in two inequalities over the
integers, `4 · 2 ^ 128 · (L (L − 1) / 2 · rows) ≤ 3 p ^ 3` (the round of `z₀`)
and `4 · 2 ^ 128 · (2 · (shards · claims + lookupRows + messages) · lenBound)
≤ 3 p ^ 3` (the round of `γ`; that of `β` is the same without the factor
`lenBound`). The largest budgets are therefore quotients: `rows` up to
`⌊3 p ^ 3 / (4 · 2 ^ 128 · L (L − 1) / 2)⌋`, and `shards · claims +
lookupRows + messages` up to `⌊3 p ^ 3 / (4 · 2 ^ 128 · 2 · lenBound)⌋`.

For a key of `247` circuits with `3352` lookups whose longest lookup message
has `163` field elements, at `L = 5`, with one claim per shard of at most `163`
elements and no messages: a shard whose `247` circuits are all active at
`2 ^ 23` rows has `3352 · 2 ^ 23` lookup rows and `247 · 2 ^ 23` rows, so the
`γ` round admits `⌊⌊3 p ^ 3 / (2 ^ 131 · 163)⌋ / (1 + 3352 · 2 ^ 23)⌋` such
shards, far below what the `z₀` round admits. -/

/-- `⌊3 p ^ 3 / (4 · 2 ^ 128 · L (L − 1) / 2)⌋` at `L = 5`. -/
def maxRowsL5 : Nat := 3 * Goldilocks.order ^ 3 / (4 * 2 ^ 128 * 10)

/-- `⌊3 p ^ 3 / (4 · 2 ^ 128 · 2 · 163)⌋`: the largest
`shards · claims + lookupRows + messages` at `lenBound = 163`. -/
def maxItems163 : Nat := 3 * Goldilocks.order ^ 3 / (4 * 2 ^ 128 * 2 * 163)

/-- The shards of `247` active circuits at `2 ^ 23` rows with `3352` lookups
and one claim each that the `γ` round admits. -/
def maxShards23 : Nat := maxItems163 / (1 + 3352 * 2 ^ 23)

#guard maxRowsL5 = 1383505804561848730
#guard Admissible.securityOk Goldilocks.order 3 (10 * maxRowsL5)
#guard !Admissible.securityOk Goldilocks.order 3 (10 * (maxRowsL5 + 1))
#guard maxItems163 = 42438828360792905
#guard Admissible.securityOk Goldilocks.order 3 (2 * maxItems163 * 163)
#guard !Admissible.securityOk Goldilocks.order 3 (2 * (maxItems163 + 1) * 163)
#guard maxShards23 = 1509278
#guard Admissible.securityOk Goldilocks.order 3
  (2 * (maxShards23 * 1 + maxShards23 * (3352 * 2 ^ 23) + 0) * 163)
#guard !Admissible.securityOk Goldilocks.order 3
  (2 * ((maxShards23 + 1) * 1 + (maxShards23 + 1) * (3352 * 2 ^ 23) + 0) * 163)
#guard maxShards23 * (247 * 2 ^ 23) ≤ maxRowsL5

/-! ### The tensor batching under pinning

For every shard of a pinned fixture: the largest width, the largest number of
opening groups at one height, and the largest log height of its opening claims
(`openingClaimsPinned`), with `kCol + kOpen` against the cap `32`
(`tensorCapOk`). -/

/-- `(maxWidth, maxOpeningsPerHeight, logMaxHeight, kCol + kOpen)` of each
shard's opening claims; the opening points are irrelevant to the shape. -/
def pinnedShapes (f : Fixture) : List (Nat × Nat × Nat × Nat) :=
  match pinnedSystem? f, decodeBatchPinned f.proof with
  | some sys, some pb =>
    (pb.batch.proofs.toList.zip pb.pinned.toList).map fun (proof, pins) =>
      let shape := claimShape (openingClaimsPinned sys proof default default pins)
      let w := maxWidth shape
      let m := maxOpeningsPerHeight sys.fri.logBlowup shape
      (w, m, logMaxHeight sys.fri.logBlowup shape, tensorNumChallenges w + tensorNumChallenges m)
  | _, _ => []

/-- The same for the claims without pinning (`openingClaims`). -/
def plainShapes (f : Fixture) : List (Nat × Nat × Nat × Nat) :=
  match pinnedSystem? f, decodeBatchPinned f.proof with
  | some sys, some pb =>
    pb.batch.proofs.toList.map fun proof =>
      let shape := claimShape (openingClaims sys proof default)
      let w := maxWidth shape
      let m := maxOpeningsPerHeight sys.fri.logBlowup shape
      (w, m, logMaxHeight sys.fri.logBlowup shape, tensorNumChallenges w + tensorNumChallenges m)
  | _, _ => []

-- Every matrix has the same height. Shard 0 has both circuits active: five
-- opening groups per circuit (stage 1 and stage 2 at two points, the quotient
-- at one) and two for the fixed table, `12`; pinning adds one per main matrix
-- and one for the fixed table, `15`. Shard 1 has the first circuit alone and
-- the fixed table inactive (one group), `6` and `7`; shard 2 the second alone,
-- `7` and `9`, which takes `kOpen` from `3` to `4`. The widest matrix has six
-- columns (`kCol = 3`).
#guard pinnedShapes pinnedThreeShard == [(6, 15, 4, 7), (6, 7, 4, 6), (6, 9, 4, 7)]
#guard plainShapes pinnedThreeShard == [(6, 12, 4, 7), (6, 6, 4, 6), (6, 7, 4, 6)]
#guard pinnedShapes pinnedThreeShard8ary == [(6, 15, 6, 7), (6, 7, 6, 6), (6, 9, 6, 7)]

/-! ## Proofs of one shard under stage-1 pinning

`pinned_one_shard` and `pinned_one_shard_8ary` are the keys of
`pinned_three_shard` and `pinned_three_shard_8ary` proved in one shard with
both circuits active by multi-stark's `prove_one_shard`: a pinned batch of one
shard and no messages, verified under `Profile.oneShard`. -/

def pinnedOneShard : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/pinned_one_shard/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/pinned_one_shard/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/pinned_one_shard/proof.bin"
  bounds := ⟨1, 1, 0, 3, 8, 20⟩

def pinnedOneShard8ary : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/pinned_one_shard_8ary/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/pinned_one_shard_8ary/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/pinned_one_shard_8ary/proof.bin"
  bounds := ⟨1, 1, 0, 3, 8, 20⟩

#guard pinnedOneShard.system == pinnedThreeShard.system
#guard pinnedOneShard8ary.system == pinnedThreeShard8ary.system
#guard acceptsAny (profileOf multiCircuitFri pinnedOneShard true).oneShard pinnedOneShard
#guard acceptsAny (profileOf eightAryFri pinnedOneShard8ary true).oneShard pinnedOneShard8ary
#guard acceptedPinnedChanges multiCircuitFri pinnedOneShard == []
#guard acceptedPinnedChanges eightAryFri pinnedOneShard8ary == []
#guard (decodeBatchPinned pinnedOneShard.proof).map (fun pb =>
  (pb.batch.preamble.headers.size, pb.batch.preamble.messages.size, pb.pinned.size)) ==
  some (1, 0, 1)

-- The profile of one shard rejects a batch of three shards; the batch profile
-- accepts the proof of one shard.
#guard !acceptsAny (profileOf multiCircuitFri pinnedThreeShard true).oneShard pinnedThreeShard
#guard acceptsAny (profileOf multiCircuitFri pinnedThreeShard true) pinnedOneShard

-- At one shard the pinning check is about the circuits alone, at `L = 5`, `8`
-- and `10`.
#guard (pinnedSystem? pinnedOneShard).map (fun sys =>
  [5, 8, 10].map fun L =>
    Admissible.pinningOk Goldilocks.order 3 L
      (profileOf multiCircuitFri pinnedOneShard true).oneShard.bounds sys) ==
  some [true, true, true]

/-! ## Endpoint 1 parameters, without pinning -/

#guard acceptsAny (profileOf ep1BalancedFri ep1Balanced false) ep1Balanced
#guard acceptsAny (profileOf ep1CompactFri ep1Compact false) ep1Compact
#guard (profileOf ep1BalancedFri ep1Balanced false).verifyBytes ep1Balanced.system
  ep1Balanced.claims (messagesOf ep1Balanced)
  ep1Balanced.proof
#guard !acceptsAny (profileOf ep1BalancedFri ep1Balanced true) ep1Balanced
#guard !acceptsAny (profileOf ep1CompactFri ep1Balanced false) ep1Balanced
#guard !acceptsAny (profileOf ep1BalancedFri ep1Compact false) ep1Compact

end CryptixTest.CertiFRI.Stark.V6Bytes
