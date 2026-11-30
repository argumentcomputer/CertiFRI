import Lean.Elab.Term
import CertiFriP3.VerifyBytes

/-!
# The byte-level verifier on `v6` batch proofs made by multi-stark

The files under `CertiFriTest/vectors/stark/v6-bytes` are verifying keys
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
* `memseg_two_shard`: one circuit, two shards, two batch messages.

All five keys fold by two (`maxLogArity = 1`) with blowup `16`, `77` queries,
no commit grinding and `10` bits of query grinding. These are not the
parameters of any profile with a 128-bit theorem; the test is about the
decoders and the verifier, not about the parameters.

For each fixture the test builds a `Profile` with the key's FRI parameters and
the batch's sizes as bounds, and checks that `Profile.verifyBytes` accepts,
that it rejects after any of a set of changes to the proof, the claims or the
profile, and the values of the key checks (`System.admissible`,
`Admissible.numericOk` at `L = 1`, `Admissible.openingOk`,
`Admissible.singleOk`). It also checks the effect of
`Profile.rejectInactivePreprocessed` on `two_shard`, and a set of proofs
changed by multi-stark's own fixture generator: a fixed table proved at a
height other than its own (`prep_first/logdeg_*`), a nonzero commit
proof-of-work witness when no commit grinding is configured
(`single_no_prep/nonzero_cpow`), and a valid proof for a key with parameters
below the fixtures' (`single_no_prep/below_floor`).

This is a test on a handful of proofs. Nothing is proved here.
-/

namespace CertiFriTest.Stark.V6Bytes

open CertiFri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire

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
  bounds := ⟨1, 1, 0, 3⟩

def singleNoPrep : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/single_no_prep/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/single_no_prep/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/single_no_prep/proof.bin"
  bounds := ⟨1, 1, 0, 4⟩

def prepFirst : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/prep_first/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/prep_first/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/prep_first/proof.bin"
  bounds := ⟨1, 1, 0, 3⟩

def twoShard : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/two_shard/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/two_shard/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/two_shard/proof.bin"
  bounds := ⟨2, 1, 0, 3⟩

def memsegTwoShard : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/memseg_two_shard/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/memseg_two_shard/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/memseg_two_shard/proof.bin"
  bounds := ⟨2, 0, 2, 3⟩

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

/-- The bytes with the low bit of the byte at `i` flipped. -/
def flipByte (bs : ByteArray) (i : Nat) : ByteArray :=
  if h : i < bs.size then bs.set i (bs[i] ^^^ 1) h else bs

/-! ## The checks -/

/-- The profile accepts the fixture. -/
def accepts (P : Profile) (f : Fixture) : Bool :=
  P.verifyBytes f.system f.claims f.proof

/-- Changes to the proof, the claims or the profile, each of which must make
the verifier reject. -/
def changes (f : Fixture) : List (String × Bool) :=
  let P := profile f
  let n := f.proof.size
  [("proof byte 12", P.verifyBytes f.system f.claims (flipByte f.proof 12)),
   ("proof middle byte", P.verifyBytes f.system f.claims (flipByte f.proof (n / 2))),
   ("proof tail byte", P.verifyBytes f.system f.claims (flipByte f.proof (n - 17))),
   ("proof last byte", P.verifyBytes f.system f.claims (flipByte f.proof (n - 1))),
   ("truncated proof", P.verifyBytes f.system f.claims (f.proof.extract 0 (n - 1))),
   ("claims first byte", P.verifyBytes f.system (flipByte f.claims 0) f.proof),
   ("claims last byte", P.verifyBytes f.system (flipByte f.claims (f.claims.size - 1)) f.proof),
   ("key last byte", P.verifyBytes (flipByte f.system (f.system.size - 1)) f.claims f.proof),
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
-- (`Challenger.checkWitness`, as Plonky3's `check_witness`), so the changed
-- proof is accepted. Ix's verifier additionally requires the witness to be
-- zero; this one, like multi-stark's, does not.
#guard accepts (profile singleNoPrep) { singleNoPrep with proof := nonzeroCommitPow }

/-- A valid proof for the circuit of `single_no_prep` under blowup `4`, `4`
queries, one bit of commit grinding and two bits of query grinding. -/
def belowFloor : Fixture where
  system := include_bytes "../vectors/stark/v6-bytes/single_no_prep/below_floor/system.bin"
  claims := include_bytes "../vectors/stark/v6-bytes/single_no_prep/below_floor/claims.bin"
  proof := include_bytes "../vectors/stark/v6-bytes/single_no_prep/below_floor/proof.bin"
  bounds := ⟨1, 1, 0, 4⟩

/-- The parameters of `belowFloor`. -/
def belowFloorFri : FriParams :=
  { logBlowup := 2, logFinalPolyLen := 0, maxLogArity := 1, numQueries := 4, commitPowBits := 1,
    queryPowBits := 2 }

-- A profile fixes the parameters: the proof is accepted under its own and
-- rejected under those of the other fixtures.
#guard accepts { profile belowFloor with fri := belowFloorFri } belowFloor
#guard !accepts (profile belowFloor) belowFloor

end CertiFriTest.Stark.V6Bytes
