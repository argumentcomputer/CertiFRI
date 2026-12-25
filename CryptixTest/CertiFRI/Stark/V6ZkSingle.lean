import Cryptix.CertiFRI.P3.VerifyBytesZkSingle
import CryptixTest.CertiFRI.Stark.V6ZkBytes

/-!
# The hiding byte-level verifier on `v6-zk` single proofs made by multi-stark

The files under `CryptixTest/CertiFRI/vectors/stark/v6-zk-single` are hiding verifying
keys (`system.bin`), expected claims (`claims.bin`) and hiding single proofs
(`proof.bin`, one `Proof` in the format of `Cryptix/CertiFRI/P3/WireZkSingle.lean`),
written by the Rust prover under `GoldilocksBlake3V6ZkConfig` with
`System::prove_multiple_claims` (the single-proof transcript
`multi-stark/v6-zk/transcript/single`) by
`multi-stark/tests/v6_zk_single_fixtures.rs`; `claims.json` records how each
was made:

* `one_circuit`: one circuit, folding by two;
* `three_circuit`: three circuits active (grouped lookups, a fixed table, no
  lookups) at three trace heights, so the proof carries the boundary mask on
  the smallest domain and the randomizer on the largest; folding by two;
* `three_circuit_8ary`: the same at larger heights, folding by eight;
* `ultra_compact_400kb_zk`: the three circuits at exactly
  `FriParams.ultraCompact400KBZk`.

For each fixture the test checks that `Profile.verifyBytesZkSingle` accepts
under the hiding profile with the key's FRI parameters and the claims' sizes as
bounds, that the decoders read back what the encoders write and the encoders
write multi-stark's bytes back exactly, and that the verifier rejects after
each change in a list: to the bytes of the proof, to a salt, to an opened
value, to a commitment, to the randomizer row, to the boundary mask, to an
accumulator (the last one: the lookup sum must vanish), to the final
polynomial, to the claims, to the key and to the profile.

It also checks that the two transcripts are separated: the batch verifier
rejects a single proof wrapped as a batch of one shard with the same claims,
and the single-proof verifier rejects the shard proof of a hiding batch of one
shard (`v6-zk-bytes/single`, the same system and claims as `one_circuit`);
neither proof format decodes as the other.

This is a test on a handful of proofs. Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkSingle

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open CryptixTest.CertiFRI.Stark.V6Bytes (flipByte)
open CryptixTest.CertiFRI.Stark.V6ZkBytes (binaryFri octalFri flipSalt flipDigest bumpExt bumpFelt
  bumpFirst bumpLast onSalt)

/-- A hiding key, expected claims and a hiding single proof, with the FRI
parameters of the key and the sizes of the claims. -/
structure Fixture where
  /-- The hiding verifying key. -/
  system : ByteArray
  /-- The expected claims. -/
  claims : ByteArray
  /-- The hiding single proof. -/
  proof : ByteArray
  /-- The FRI parameters of the key. -/
  fri : FriParams
  /-- The size bounds: one shard, the number of claims and the longest claim. -/
  bounds : BatchBounds

def oneCircuit : Fixture where
  system := include_bytes "../vectors/stark/v6-zk-single/one_circuit/system.bin"
  claims := include_bytes "../vectors/stark/v6-zk-single/one_circuit/claims.bin"
  proof := include_bytes "../vectors/stark/v6-zk-single/one_circuit/proof.bin"
  fri := binaryFri
  bounds := ⟨1, 1, 0, 4, 0, 0⟩

def threeCircuit : Fixture where
  system := include_bytes "../vectors/stark/v6-zk-single/three_circuit/system.bin"
  claims := include_bytes "../vectors/stark/v6-zk-single/three_circuit/claims.bin"
  proof := include_bytes "../vectors/stark/v6-zk-single/three_circuit/proof.bin"
  fri := binaryFri
  bounds := ⟨1, 1, 0, 3, 0, 0⟩

def threeCircuit8ary : Fixture where
  system := include_bytes "../vectors/stark/v6-zk-single/three_circuit_8ary/system.bin"
  claims := include_bytes "../vectors/stark/v6-zk-single/three_circuit_8ary/claims.bin"
  proof := include_bytes "../vectors/stark/v6-zk-single/three_circuit_8ary/proof.bin"
  fri := octalFri
  bounds := ⟨1, 1, 0, 3, 0, 0⟩

def ultraCompact : Fixture where
  system := include_bytes "../vectors/stark/v6-zk-single/ultra_compact_400kb_zk/system.bin"
  claims := include_bytes "../vectors/stark/v6-zk-single/ultra_compact_400kb_zk/claims.bin"
  proof := include_bytes "../vectors/stark/v6-zk-single/ultra_compact_400kb_zk/proof.bin"
  fri := FriParams.ultraCompact400KBZk
  bounds := ⟨1, 1, 0, 3, 0, 0⟩

def fixtures : List Fixture := [oneCircuit, threeCircuit, threeCircuit8ary, ultraCompact]

/-! ## The profile and the checks -/

/-- The hiding profile of a fixture: its FRI parameters and sizes. -/
def profile (f : Fixture) : Profile where
  fri := f.fri
  bounds := f.bounds
  listSize := 1
  zk := true

/-- The profile accepts the fixture. -/
def accepts (P : Profile) (f : Fixture) : Bool :=
  P.verifyBytesZkSingle f.system f.claims f.proof

/-- The verdict on the fixture with its proof decoded, changed by `g` and
encoded again; `true` (a failure of the test) if the proof does not decode. -/
def acceptsChanged (f : Fixture) (g : ZkShardProof → ZkShardProof) : Bool :=
  match decodeZkSingle f.proof with
  | some p => (profile f).verifyBytesZkSingle f.system f.claims (encodeZkSingle (g p))
  | none => true

/-- The verdict on the fixture with its key decoded, changed by `g` and encoded
again; `true` if the key does not decode. -/
def acceptsKeyChanged (f : Fixture) (g : ZkKey → ZkKey) : Bool :=
  match decodeZkKey f.system with
  | some k => (profile f).verifyBytesZkSingle (encodeZkKey (g k)) f.claims f.proof
  | none => true

/-- The verdict on the fixture with its claims decoded, changed by `g` and
encoded again; `true` if the claims do not decode. -/
def acceptsClaimsChanged (f : Fixture) (g : Array (Array Goldilocks) → Array (Array Goldilocks)) :
    Bool :=
  match decodeClaims f.claims with
  | some cs => (profile f).verifyBytesZkSingle f.system (encodeClaims (g cs)) f.proof
  | none => true

/-! ### Changes to a decoded proof -/

def onFri (g : FriProof Goldilocks GoldilocksExt3 Digest HidingPaths HidingPaths →
    FriProof Goldilocks GoldilocksExt3 Digest HidingPaths HidingPaths) :
    ZkShardProof → ZkShardProof :=
  fun p => { p with openingProof := g p.openingProof }

/-- Change a salt of the first input commitment. -/
def inputSalt (group : HidingPaths → Nat) : ZkShardProof → ZkShardProof :=
  onFri fun f => { f with inputOpenings := f.inputOpenings.modify 0 fun o =>
    { o with openingProof := onSalt group o.openingProof } }

/-- Change a salt of the first folding round. -/
def friSalt : ZkShardProof → ZkShardProof :=
  onFri fun f => { f with commitPhaseOpenings := f.commitPhaseOpenings.modify 0 fun s =>
    { s with openingProof := onSalt (fun _ => 0) s.openingProof } }

/-- Change an opened row of the first input commitment. -/
def inputValue : ZkShardProof → ZkShardProof :=
  onFri fun f => { f with inputOpenings := f.inputOpenings.modify 0 fun o =>
    { o with openedValues := bumpFirst bumpFelt o.openedValues } }

/-- Change an opened row of the randomizer in the quotient tree. -/
def randomizerLeaf : ZkShardProof → ZkShardProof :=
  onFri fun f => { f with inputOpenings := f.inputOpenings.modify 2 fun o =>
    { o with openedValues := o.openedValues.modify 0 fun rows =>
      rows.modify (rows.size - 1) (·.modify 0 bumpFelt) } }

/-- Change a sibling value of the first folding round. -/
def friValue : ZkShardProof → ZkShardProof :=
  onFri fun f => { f with commitPhaseOpenings := f.commitPhaseOpenings.modify 0 fun s =>
    { s with siblingValues := s.siblingValues.modify 0 (·.modify 0 bumpExt) } }

/-- The changes to the decoded proof, each of which must make the verifier
reject. -/
def proofChanges : List (String × (ZkShardProof → ZkShardProof)) :=
  [("input salt, tallest group", inputSalt fun _ => 0),
   ("input salt, shortest group", inputSalt fun h => h.salts.size - 1),
   ("folding-round salt", friSalt),
   ("input opened value", inputValue),
   ("randomizer opened in the quotient tree", randomizerLeaf),
   ("folding-round value", friValue),
   ("main trace at zeta", fun p => { p with stage1Opened := bumpFirst bumpExt p.stage1Opened }),
   ("randomizer row at zeta", fun p => { p with quotientOpened := bumpLast bumpExt p.quotientOpened }),
   ("randomizer dropped", fun p => { p with quotientOpened := p.quotientOpened.pop }),
   ("last lookup matrix at zeta", fun p => { p with stage2Opened := bumpLast bumpExt p.stage2Opened }),
   ("quotient chunk at zeta", fun p => { p with quotientOpened := bumpFirst bumpExt p.quotientOpened }),
   ("main commitment", fun p => { p with stage1Commit := flipDigest p.stage1Commit }),
   ("lookup commitment", fun p => { p with stage2Commit := flipDigest p.stage2Commit }),
   ("quotient commitment", fun p => { p with quotientCommit := flipDigest p.quotientCommit }),
   ("first accumulator", fun p =>
     { p with intermediateAccumulators := p.intermediateAccumulators.modify 0 bumpExt }),
   ("last accumulator", fun p =>
     { p with intermediateAccumulators :=
       p.intermediateAccumulators.modify (p.intermediateAccumulators.size - 1) bumpExt }),
   ("activation bit", fun p => { p with active := p.active.modify 0 not }),
   ("trace height", fun p => { p with logDegrees := p.logDegrees.modify 0 (· + 1) }),
   ("folding commitment", onFri fun f =>
     { f with commitPhaseCommits := f.commitPhaseCommits.modify 0 flipDigest }),
   ("final polynomial", onFri fun f => { f with finalPoly := f.finalPoly.modify 0 bumpExt }),
   ("query proof of work", onFri fun f => { f with queryPowWitness := f.queryPowWitness + 1 })]

/-- Changes to the bytes, the claims, the key and the profile, each of which
must make the verifier reject. -/
def otherChanges (f : Fixture) : List (String × Bool) :=
  let P := profile f
  let n := f.proof.size
  [("proof byte 12", P.verifyBytesZkSingle f.system f.claims (flipByte f.proof 12)),
   ("proof middle byte", P.verifyBytesZkSingle f.system f.claims (flipByte f.proof (n / 2))),
   ("proof last byte", P.verifyBytesZkSingle f.system f.claims (flipByte f.proof (n - 1))),
   ("truncated proof", P.verifyBytesZkSingle f.system f.claims (f.proof.extract 0 (n - 1))),
   ("claims last byte", P.verifyBytesZkSingle f.system (flipByte f.claims (f.claims.size - 1))
     f.proof),
   ("claim value", acceptsClaimsChanged f fun cs => cs.modify 0 (·.modify 0 bumpFelt)),
   ("claim dropped", acceptsClaimsChanged f fun _ => #[]),
   ("claim repeated", acceptsClaimsChanged f fun cs => cs ++ cs),
   ("key digest", P.verifyBytesZkSingle (flipByte f.system 6) f.claims f.proof),
   ("key last byte", P.verifyBytesZkSingle (flipByte f.system (f.system.size - 1)) f.claims
     f.proof),
   ("randomizer width 5", acceptsKeyChanged f fun k => { k with randomizerWidth := 5 }),
   ("least height one more", acceptsKeyChanged f fun k => { k with minLogDegree := k.minLogDegree + 1 }),
   ("not hiding", accepts { P with zk := false } f),
   ("pinned", accepts { P with stage1Pinning := true } f),
   ("one more query", accepts { P with fri := { f.fri with numQueries := f.fri.numQueries + 1 } } f),
   ("no shard allowed", accepts { P with bounds := { f.bounds with shards := 0 } } f),
   ("no claim allowed", accepts { P with bounds := { f.bounds with claims := 0 } } f),
   ("shorter claims", accepts { P with bounds := { f.bounds with len := f.bounds.len - 1 } } f)]

/-- The names of the changes after which the verifier still accepts. -/
def acceptedChanges (f : Fixture) : List String :=
  (proofChanges.filterMap fun (name, g) => if acceptsChanged f g then some name else none)
    ++ (otherChanges f).filterMap fun (name, ok) => if ok then some name else none

/-- The decoders read back the encoders' bytes, and the encoders write
multi-stark's bytes back exactly. -/
def reencodes (f : Fixture) : Bool :=
  ((decodeZkSingle f.proof).map encodeZkSingle == some f.proof)
    && ((decodeZkKey f.system).map encodeZkKey == some f.system)

/-- The stages of `Profile.verifyBytesZkSingle` on a fixture and whether each
passes: for locating a rejection. -/
def stages (f : Fixture) : List (String × Bool) :=
  let P := profile f
  match decodeZkKey f.system, decodeZkSingle f.proof, decodeClaims f.claims with
  | some k, some p, some cs =>
    match k.toSystem with
    | some sys =>
      [("FRI parameters", decide (sys.fri = P.fri)),
       ("size checks", P.singleChecksZk sys cs p),
       ("shape", shapeOkZk k.hidingParams sys p),
       ("lookup sum", residual p == 0),
       ("STARK verifier", P.verifySingleZkOf keyedBlake3 k.hidingParams (v6ZkSingleInit k) sys cs p)]
    | none => [("system", false)]
  | k, p, cs => [("key", k.isSome), ("proof", p.isSome), ("claims", cs.isSome)]

/-! ### The two transcripts -/

/-- The fixture's single proof wrapped as a hiding batch of one shard with the
fixture's claims and no messages, under the batch verifier; `true` if the proof
or the claims do not decode. -/
def acceptedAsBatch (f : Fixture) : Bool :=
  match decodeZkSingle f.proof, decodeClaims f.claims with
  | some p, some cs =>
    let b : ZkBatch :=
      { preamble := ⟨#[⟨p.active, p.stage1Commit, p.logDegrees, cs⟩], #[]⟩, proofs := #[p] }
    (profile f).verifyBytesZk f.system f.claims (encodeMessages #[]) (encodeZkBatch b)
  | _, _ => true

/-- The shard proof of the hiding batch fixture `v6-zk-bytes/single` (one
circuit, one shard, no messages) under the single-proof verifier, with that
fixture's key and claims; `true` if the batch does not decode. -/
def batchShardAcceptedAsSingle : Bool :=
  let f := V6ZkBytes.single
  match decodeZkBatch f.proof with
  | some b =>
    match b.proofs[0]? with
    | some p =>
      let g : Fixture :=
        { system := f.system, claims := f.claims, proof := encodeZkSingle p, fri := f.fri,
          bounds := ⟨1, 1, 0, 4, 0, 0⟩ }
      (profile g).verifyBytesZkSingle f.system f.claims (encodeZkSingle p)
    | none => true
  | none => true

/-! ## Acceptance -/

#guard fixtures.all fun f => accepts (profile f) f

/- The fixture at `ultraCompact400KBZk` is accepted under the concrete profile
of that name. -/
#guard (Profile.ultraCompact400KBZk ⟨1, 1, 0, 3, 0, 0⟩).verifyBytesZkSingle ultraCompact.system
  ultraCompact.claims ultraCompact.proof

/- With three active circuits, the lookup commitment carries the boundary mask
after the three lookup traces, and the quotient commitment the randomizer after
the three quotients. -/
#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f =>
  (decodeZkSingle f.proof).any fun p => p.stage2Opened.size == 4 && p.quotientOpened.size == 4

/- The last intermediate accumulator of a single proof is zero. -/
#guard fixtures.all fun f => (decodeZkSingle f.proof).any fun p => residual p == 0

/-! ## Byte-exact codecs -/

#guard fixtures.all reencodes

/-! ## Rejection -/

#guard acceptedChanges oneCircuit == []
#guard acceptedChanges threeCircuit == []
#guard acceptedChanges threeCircuit8ary == []
#guard acceptedChanges ultraCompact == []

/-! ## Grinding witnesses at zero bits

`three_circuit_8ary` and `ultra_compact_400kb_zk` do not grind in the commit
phase, so the challenger neither absorbs nor checks a commit witness and the
STARK verifier accepts a proof whatever witness it carries there.
`commit_pow.bin` is the fixture's proof with its first commit witness set to
`1`, written by `multi-stark/tests/v6_zk_single_fixtures.rs`
(`nonzero_commit_pow_witness_is_rejected`), whose verifier rejects it. Lean
writes the same bytes for the same change; every stage of the verifier but the
size checks accepts the changed proof, its grinding witnesses are not canonical
(`Profile.powWitnessCanonicalZk`), and the verifier rejects it. -/

/-- The proof with its first commit grinding witness set to `1`. -/
def withCommitPow : ZkShardProof → ZkShardProof :=
  onFri fun f => { f with commitPowWitnesses := f.commitPowWitnesses.modify 0 fun _ => 1 }

/-- The fixtures without commit grinding and multi-stark's bytes of their changed proofs. -/
def commitPowBytes : List (Fixture × ByteArray) :=
  [(threeCircuit8ary, include_bytes "../vectors/stark/v6-zk-single/three_circuit_8ary/commit_pow.bin"),
   (ultraCompact,
     include_bytes "../vectors/stark/v6-zk-single/ultra_compact_400kb_zk/commit_pow.bin")]

#guard commitPowBytes.all fun (f, bin) =>
  f.fri.commitPowBits == 0
    && (decodeZkSingle f.proof).map (fun p => (encodeZkSingle (withCommitPow p)).data) == some bin.data
    && (decodeZkSingle bin).any (fun p => p.openingProof.commitPowWitnesses.any (· != 0))
    && (decodeZkSingle bin).map (profile f).powWitnessCanonicalZk == some false
    && !accepts (profile f) { f with proof := bin }
    && stages { f with proof := bin } ==
      [("FRI parameters", true), ("size checks", false), ("shape", true), ("lookup sum", true),
       ("STARK verifier", true)]

/- The query witness is checked alike: under the profile with no query
grinding, the fixture's query witness (nonzero, ground at the key's bits) is
not canonical. -/
#guard
  let P := { profile threeCircuit8ary with fri := { octalFri with queryPowBits := 0 } }
  (decodeZkSingle threeCircuit8ary.proof).map (fun p =>
    p.openingProof.queryPowWitness != 0 && !P.powWitnessCanonicalZk p) == some true

/-! ## Single proofs and batches

The single-proof transcript (`multi-stark/v6-zk/transcript/single`, first
message `firstMessage`, no shard index) and the batch transcript
(`multi-stark/v6-zk/transcript/batch`, first message `batchFirstMessage`, the
shard index after `γ`) give different challenges, so neither verifier accepts
the other's proof of the same statement. -/

#guard fixtures.all fun f => !acceptedAsBatch f
#guard !batchShardAcceptedAsSingle

/- The key and the claims of the one-circuit single fixture are those of the
one-circuit batch fixture: the same system and witness. -/
#guard oneCircuit.system == V6ZkBytes.single.system && oneCircuit.claims == V6ZkBytes.single.claims

/- Neither proof format decodes as the other. -/
#guard (decodeZkSingle V6ZkBytes.single.proof).isNone
#guard fixtures.all fun f => (decodeZkBatch f.proof).isNone

/- The batch verifier and the `v6` verifiers reject every single fixture. -/
#guard fixtures.all fun f =>
  !(profile f).verifyBytesZk f.system f.claims (encodeMessages #[]) f.proof
    && !Profile.verifyBytesAny { profile f with zk := false } f.system f.claims
      (encodeMessages #[]) f.proof

end CryptixTest.CertiFRI.Stark.V6ZkSingle
