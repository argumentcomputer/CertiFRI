import Cryptix.CertiFRI.P3.VerifyBytesZk
import CryptixTest.CertiFRI.Stark.V6Bytes

/-!
# The hiding byte-level verifier on `v6-zk` batch proofs made by multi-stark

The files under `CryptixTest/CertiFRI/vectors/stark/v6-zk-bytes` are hiding verifying
keys (`system.bin`), expected claims (`claims.bin`), expected batch messages
(`messages.bin`) and hiding batch proofs (`proof.bin`) in multi-stark's
`v6-zk` wire format (`Cryptix/CertiFRI/P3/WireZk.lean`), written by the Rust prover
under `GoldilocksBlake3V6ZkConfig` (tensor FRI batching, `W_R = 4`) with
`multi-stark/tests/v6_zk_byte_fixtures.rs`; `claims.json` records how each was
made:

* `single`: one circuit, one shard, folding by two;
* `three_circuit`: three circuits active in one shard (grouped lookups, a
  fixed table, no lookups) at three trace heights, so the proof carries the
  boundary mask on the smallest domain and the randomizer on the largest;
  folding by two;
* `three_circuit_8ary`: the same at larger heights, folding by eight;
* `two_shard`: the three circuits in two shards, the claim of the first moved
  to a batch message, the fixed table inactive in the second;
* `ultra_compact_400kb_zk`: the three circuits in one shard at exactly
  `FriParams.ultraCompact400KBZk` (blowup `16`, folding by eight, `55` queries,
  `30` bits of query grinding, a final polynomial of `256` coefficients).

The other fixtures have toy parameters (blowup `4`, `8` queries); the test is
about the decoders and the verifier, not about the parameters.

For each fixture the test checks that `Profile.verifyBytesZk` accepts under the
hiding profile with the key's FRI parameters and the batch's sizes as bounds,
that the decoders read back what the encoders write and that the encoders
write multi-stark's bytes back exactly, and that the verifier rejects after
each change in a list: to the bytes of the proof, to a salt (of an input
commitment and of a folding round), to an opened value (in a Merkle opening
and at the out-of-domain point), to a commitment, to the randomizer row, to
the boundary mask, to an accumulator, to the final polynomial, to the claims,
the messages and the key (its digest, its randomizer width), and to the
profile (not hiding, one more query). It also checks that the hiding
verifier rejects a `v6` proof and that the `v6` verifier rejects a hiding one.

This is a test on a handful of proofs. Nothing is proved here.
-/

namespace CryptixTest.CertiFRI.Stark.V6ZkBytes

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open CryptixTest.CertiFRI.Stark.V6Bytes (flipByte)

/-- A hiding key, expected claims and messages and a hiding batch proof, with
the FRI parameters of the key and the sizes of the batch. -/
structure Fixture where
  /-- The hiding verifying key. -/
  system : ByteArray
  /-- The expected claims. -/
  claims : ByteArray
  /-- The expected batch messages. -/
  messages : ByteArray
  /-- The hiding batch proof. -/
  proof : ByteArray
  /-- The FRI parameters of the key. -/
  fri : FriParams
  /-- The number of shards, of claims of a shard, of messages, and the longest
  claim or message. -/
  bounds : BatchBounds

/-- Blowup `4`, folding by two, `8` queries, `2` bits of commit grinding, `4`
bits of query grinding. -/
def binaryFri : FriParams where
  logBlowup := 2
  logFinalPolyLen := 0
  maxLogArity := 1
  numQueries := 8
  commitPowBits := 2
  queryPowBits := 4

/-- Blowup `4`, folding by eight, `8` queries, a final polynomial of `4`
coefficients, `4` bits of query grinding. -/
def octalFri : FriParams where
  logBlowup := 2
  logFinalPolyLen := 2
  maxLogArity := 3
  numQueries := 8
  commitPowBits := 0
  queryPowBits := 4

def single : Fixture where
  system := include_bytes "../vectors/stark/v6-zk-bytes/single/system.bin"
  claims := include_bytes "../vectors/stark/v6-zk-bytes/single/claims.bin"
  messages := include_bytes "../vectors/stark/v6-zk-bytes/single/messages.bin"
  proof := include_bytes "../vectors/stark/v6-zk-bytes/single/proof.bin"
  fri := binaryFri
  bounds := ⟨1, 1, 0, 4, 0, 0⟩

def threeCircuit : Fixture where
  system := include_bytes "../vectors/stark/v6-zk-bytes/three_circuit/system.bin"
  claims := include_bytes "../vectors/stark/v6-zk-bytes/three_circuit/claims.bin"
  messages := include_bytes "../vectors/stark/v6-zk-bytes/three_circuit/messages.bin"
  proof := include_bytes "../vectors/stark/v6-zk-bytes/three_circuit/proof.bin"
  fri := binaryFri
  bounds := ⟨1, 1, 0, 3, 0, 0⟩

def threeCircuit8ary : Fixture where
  system := include_bytes "../vectors/stark/v6-zk-bytes/three_circuit_8ary/system.bin"
  claims := include_bytes "../vectors/stark/v6-zk-bytes/three_circuit_8ary/claims.bin"
  messages := include_bytes "../vectors/stark/v6-zk-bytes/three_circuit_8ary/messages.bin"
  proof := include_bytes "../vectors/stark/v6-zk-bytes/three_circuit_8ary/proof.bin"
  fri := octalFri
  bounds := ⟨1, 1, 0, 3, 0, 0⟩

def twoShard : Fixture where
  system := include_bytes "../vectors/stark/v6-zk-bytes/two_shard/system.bin"
  claims := include_bytes "../vectors/stark/v6-zk-bytes/two_shard/claims.bin"
  messages := include_bytes "../vectors/stark/v6-zk-bytes/two_shard/messages.bin"
  proof := include_bytes "../vectors/stark/v6-zk-bytes/two_shard/proof.bin"
  fri := binaryFri
  bounds := ⟨2, 1, 1, 3, 0, 0⟩

def ultraCompact : Fixture where
  system := include_bytes "../vectors/stark/v6-zk-bytes/ultra_compact_400kb_zk/system.bin"
  claims := include_bytes "../vectors/stark/v6-zk-bytes/ultra_compact_400kb_zk/claims.bin"
  messages := include_bytes "../vectors/stark/v6-zk-bytes/ultra_compact_400kb_zk/messages.bin"
  proof := include_bytes "../vectors/stark/v6-zk-bytes/ultra_compact_400kb_zk/proof.bin"
  fri := FriParams.ultraCompact400KBZk
  bounds := ⟨1, 1, 0, 3, 0, 0⟩

/-! ## The profile and the checks -/

/-- The hiding profile of a fixture: its FRI parameters and sizes. -/
def profile (f : Fixture) : Profile where
  fri := f.fri
  bounds := f.bounds
  listSize := 1
  zk := true

/-- The hiding profile accepts the fixture. -/
def accepts (P : Profile) (f : Fixture) : Bool :=
  P.verifyBytesZk f.system f.claims f.messages f.proof

/-- The verdict on the fixture with its proof decoded, changed by `g` and
encoded again; `true` (a failure of the test) if the proof does not decode. -/
def acceptsChanged (f : Fixture) (g : ZkBatch → ZkBatch) : Bool :=
  match decodeZkBatch f.proof with
  | some b => (profile f).verifyBytesZk f.system f.claims f.messages (encodeZkBatch (g b))
  | none => true

/-- The verdict on the fixture with its key decoded, changed by `g` and encoded
again; `true` if the key does not decode. -/
def acceptsKeyChanged (f : Fixture) (g : ZkKey → ZkKey) : Bool :=
  match decodeZkKey f.system with
  | some k => (profile f).verifyBytesZk (encodeZkKey (g k)) f.claims f.messages f.proof
  | none => true

/-! ### Changes to a decoded proof -/

def flipSalt (s : Salt) : Salt :=
  ⟨Vector.ofFn fun i => if i.val = 0 then s.bytes[i] ^^^ 1 else s.bytes[i]⟩

def flipDigest (d : Digest) : Digest := { d with w0 := d.w0 ^^^ 1 }

def bumpExt (e : GoldilocksExt3) : GoldilocksExt3 := { e with c0 := e.c0 + 1 }

def bumpFelt (a : Goldilocks) : Goldilocks := a + 1

/-- Change the first entry of the first row of the first matrix. -/
def bumpFirst {α : Type} (g : α → α) (m : Array (Array (Array α))) : Array (Array (Array α)) :=
  m.modify 0 (·.modify 0 (·.modify 0 g))

/-- Change the first entry of the first row of the last matrix. -/
def bumpLast {α : Type} (g : α → α) (m : Array (Array (Array α))) : Array (Array (Array α)) :=
  m.modify (m.size - 1) (·.modify 0 (·.modify 0 g))

def onShard0 (g : ZkShardProof → ZkShardProof) (b : ZkBatch) : ZkBatch :=
  { b with proofs := b.proofs.modify 0 g }

def onFri (g : FriProof Goldilocks GoldilocksExt3 Digest HidingPaths HidingPaths →
    FriProof Goldilocks GoldilocksExt3 Digest HidingPaths HidingPaths) : ZkBatch → ZkBatch :=
  onShard0 fun p => { p with openingProof := g p.openingProof }

/-- Change salt `0` of height group `group` of the multi-proof. -/
def onSalt (group : HidingPaths → Nat) (h : HidingPaths) : HidingPaths :=
  { h with salts := h.salts.modify (group h) (·.modify 0 flipSalt) }

/-- Change a salt of the first input commitment. -/
def inputSalt (group : HidingPaths → Nat) : ZkBatch → ZkBatch :=
  onFri fun f => { f with inputOpenings := f.inputOpenings.modify 0 fun o =>
    { o with openingProof := onSalt group o.openingProof } }

/-- Change a salt of the first folding round. -/
def friSalt : ZkBatch → ZkBatch :=
  onFri fun f => { f with commitPhaseOpenings := f.commitPhaseOpenings.modify 0 fun s =>
    { s with openingProof := onSalt (fun _ => 0) s.openingProof } }

/-- Drop the last salt group of the first input commitment. -/
def dropSaltGroup : ZkBatch → ZkBatch :=
  onFri fun f => { f with inputOpenings := f.inputOpenings.modify 0 fun o =>
    { o with openingProof := { o.openingProof with salts := o.openingProof.salts.pop } } }

/-- Change an opened row of the first input commitment. -/
def inputValue : ZkBatch → ZkBatch :=
  onFri fun f => { f with inputOpenings := f.inputOpenings.modify 0 fun o =>
    { o with openedValues := bumpFirst bumpFelt o.openedValues } }

/-- Change an opened row of the quotient commitment, the third input
commitment: the row of its last matrix, the randomizer. -/
def randomizerLeaf : ZkBatch → ZkBatch :=
  onFri fun f => { f with inputOpenings := f.inputOpenings.modify 2 fun o =>
    { o with openedValues := o.openedValues.modify 0 fun rows =>
      rows.modify (rows.size - 1) (·.modify 0 bumpFelt) } }

/-- Change a sibling value of the first folding round. -/
def friValue : ZkBatch → ZkBatch :=
  onFri fun f => { f with commitPhaseOpenings := f.commitPhaseOpenings.modify 0 fun s =>
    { s with siblingValues := s.siblingValues.modify 0 (·.modify 0 bumpExt) } }

/-- The changes to the decoded proof, each of which must make the verifier
reject. -/
def proofChanges : List (String × (ZkBatch → ZkBatch)) :=
  [("input salt, tallest group", inputSalt fun _ => 0),
   ("input salt, shortest group", inputSalt fun h => h.salts.size - 1),
   ("folding-round salt", friSalt),
   ("salt group dropped", dropSaltGroup),
   ("input opened value", inputValue),
   ("randomizer opened in the quotient tree", randomizerLeaf),
   ("folding-round value", friValue),
   ("main trace at zeta", onShard0 fun p => { p with stage1Opened := bumpFirst bumpExt p.stage1Opened }),
   ("randomizer row at zeta", onShard0 fun p => { p with quotientOpened := bumpLast bumpExt p.quotientOpened }),
   ("randomizer dropped", onShard0 fun p => { p with quotientOpened := p.quotientOpened.pop }),
   ("last lookup matrix (the mask) at zeta",
     onShard0 fun p => { p with stage2Opened := bumpLast bumpExt p.stage2Opened }),
   ("quotient chunk at zeta", onShard0 fun p => { p with quotientOpened := bumpFirst bumpExt p.quotientOpened }),
   ("lookup commitment", onShard0 fun p => { p with stage2Commit := flipDigest p.stage2Commit }),
   ("quotient commitment", onShard0 fun p => { p with quotientCommit := flipDigest p.quotientCommit }),
   ("main commitment", fun b => onShard0 (fun p => { p with stage1Commit := flipDigest p.stage1Commit })
     { b with preamble := { b.preamble with headers := b.preamble.headers.modify 0 fun h =>
       { h with stage1Commit := flipDigest h.stage1Commit } } }),
   ("accumulator", onShard0 fun p =>
     { p with intermediateAccumulators := p.intermediateAccumulators.modify 0 bumpExt }),
   ("folding commitment", onFri fun f => { f with commitPhaseCommits := f.commitPhaseCommits.modify 0 flipDigest }),
   ("final polynomial", onFri fun f => { f with finalPoly := f.finalPoly.modify 0 bumpExt }),
   ("query proof of work", onFri fun f => { f with queryPowWitness := f.queryPowWitness + 1 })]

/-- Changes to the bytes, the claims, the messages, the key and the profile,
each of which must make the verifier reject. -/
def otherChanges (f : Fixture) : List (String × Bool) :=
  let P := profile f
  let n := f.proof.size
  [("proof byte 12", P.verifyBytesZk f.system f.claims f.messages (flipByte f.proof 12)),
   ("proof middle byte", P.verifyBytesZk f.system f.claims f.messages (flipByte f.proof (n / 2))),
   ("proof last byte", P.verifyBytesZk f.system f.claims f.messages (flipByte f.proof (n - 1))),
   ("truncated proof", P.verifyBytesZk f.system f.claims f.messages (f.proof.extract 0 (n - 1))),
   ("claims last byte", P.verifyBytesZk f.system (flipByte f.claims (f.claims.size - 1))
     f.messages f.proof),
   ("messages first byte", P.verifyBytesZk f.system f.claims (flipByte f.messages 0) f.proof),
   ("key digest", P.verifyBytesZk (flipByte f.system 6) f.claims f.messages f.proof),
   ("key last byte", P.verifyBytesZk (flipByte f.system (f.system.size - 1)) f.claims
     f.messages f.proof),
   ("randomizer width 5", acceptsKeyChanged f fun k => { k with randomizerWidth := 5 }),
   ("least height one more", acceptsKeyChanged f fun k => { k with minLogDegree := k.minLogDegree + 1 }),
   ("not hiding", accepts { P with zk := false } f),
   ("not hiding, dispatcher", Profile.verifyBytesAll { P with zk := false } f.system f.claims f.messages f.proof),
   ("v6 verifier", Profile.verifyBytes { P with zk := false } f.system f.claims f.messages f.proof),
   ("pinned", accepts { P with stage1Pinning := true } f),
   ("one more query", accepts { P with fri := { f.fri with numQueries := f.fri.numQueries + 1 } } f),
   ("one shard fewer", accepts { P with bounds := { f.bounds with shards := f.bounds.shards - 1 } } f)]

/-- The names of the changes after which the verifier still accepts. -/
def acceptedChanges (f : Fixture) : List String :=
  (proofChanges.filterMap fun (name, g) => if acceptsChanged f g then some name else none)
    ++ (otherChanges f).filterMap fun (name, ok) => if ok then some name else none

/-- The decoders read back the encoders' bytes, and the encoders write
multi-stark's bytes back exactly. -/
def reencodes (f : Fixture) : Bool :=
  ((decodeZkBatch f.proof).map encodeZkBatch == some f.proof)
    && ((decodeZkKey f.system).map encodeZkKey == some f.system)

/-- The stages of `Profile.verifyBytesZk` on a fixture and whether each passes:
for locating a rejection. -/
def stages (f : Fixture) : List (String × Bool) :=
  let P := profile f
  match decodeZkKey f.system, decodeZkBatch f.proof, decodeClaims f.claims,
    decodeMessages f.messages with
  | some k, some b, some cs, some ms =>
    match k.toSystem with
    | some sys =>
      [("FRI parameters", decide (sys.fri = P.fri)),
       ("preamble", P.preambleChecksZk sys b),
       ("shape", b.proofs.all (shapeOkZk k.hidingParams sys)),
       ("STARK verifier", P.verifyBatchZkOf keyedBlake3 k.hidingParams (v6ZkBatchInit k) sys b),
       ("statement", carriesStatementZk b cs ms)]
    | none => [("system", false)]
  | k, b, cs, ms => [("key", k.isSome), ("proof", b.isSome), ("claims", cs.isSome),
      ("messages", ms.isSome)]

/-! ## Acceptance -/

#guard accepts (profile single) single
#guard accepts (profile threeCircuit) threeCircuit
#guard accepts (profile threeCircuit8ary) threeCircuit8ary
#guard accepts (profile twoShard) twoShard
#guard accepts (profile ultraCompact) ultraCompact

/- The fixture at `ultraCompact400KBZk` is accepted under the concrete
profile of that name. -/
#guard (Profile.ultraCompact400KBZk ⟨1, 1, 0, 3, 0, 0⟩).verifyBytesAll ultraCompact.system
  ultraCompact.claims ultraCompact.messages ultraCompact.proof

/- With three active circuits, the lookup commitment carries the boundary mask
after the three lookup traces, and the quotient commitment the randomizer after
the three quotients. -/
#guard [threeCircuit, threeCircuit8ary, ultraCompact].all fun f =>
  (decodeZkBatch f.proof).any fun b => b.proofs.all fun p =>
    p.stage2Opened.size == 4 && p.quotientOpened.size == 4

/-! ## Byte-exact codecs -/

#guard reencodes single
#guard reencodes threeCircuit
#guard reencodes threeCircuit8ary
#guard reencodes twoShard
#guard reencodes ultraCompact

/-! ## Rejection -/

#guard acceptedChanges single == []
#guard acceptedChanges threeCircuit == []
#guard acceptedChanges threeCircuit8ary == []
#guard acceptedChanges twoShard == []
#guard acceptedChanges ultraCompact == []

/-! ## A nonzero commit grinding witness

`three_circuit_8ary` and `ultra_compact_400kb_zk` do not grind in the commit
phase, so the challenger neither absorbs nor checks a commit witness and the
STARK verifier accepts a batch whatever witness its shard proof carries there.
`commit_pow.bin` is the fixture's batch with the first commit witness of its
shard proof set to `1`, written by `multi-stark/tests/v6_zk_byte_fixtures.rs`
(`nonzero_commit_pow_witness_is_rejected`), whose verifier rejects it. Lean
writes the same bytes for the same change; every stage of the verifier but the
preamble checks accepts the changed batch, its grinding witnesses are not
canonical (`Profile.powWitnessesCanonicalZk`), and the verifier rejects it. -/

/-- The first commit grinding witness of the first shard proof set to `1`. -/
def withCommitPow : ZkBatch → ZkBatch :=
  onFri fun f => { f with commitPowWitnesses := f.commitPowWitnesses.modify 0 fun _ => 1 }

/-- The fixtures without commit grinding and multi-stark's bytes of their changed batches. -/
def commitPowBytes : List (Fixture × ByteArray) :=
  [(threeCircuit8ary, include_bytes "../vectors/stark/v6-zk-bytes/three_circuit_8ary/commit_pow.bin"),
   (ultraCompact,
     include_bytes "../vectors/stark/v6-zk-bytes/ultra_compact_400kb_zk/commit_pow.bin")]

#guard commitPowBytes.all fun (f, bin) =>
  f.fri.commitPowBits == 0
    && (decodeZkBatch f.proof).map (fun b => (encodeZkBatch (withCommitPow b)).data) == some bin.data
    && (decodeZkBatch bin).any (fun b => b.proofs.any fun p =>
        p.openingProof.commitPowWitnesses.any (· != 0))
    && (decodeZkBatch bin).map (profile f).powWitnessesCanonicalZk == some false
    && !accepts (profile f) { f with proof := bin }
    && stages { f with proof := bin } ==
      [("FRI parameters", true), ("preamble", false), ("shape", true), ("STARK verifier", true),
       ("statement", true)]

/-! ## `v6` proofs and hiding proofs

The hiding verifier rejects a `v6` key and proof under a hiding profile with
their FRI parameters, and the `v6` verifiers reject every hiding fixture. -/

#guard !(profile { single with
    system := V6Bytes.singleNoPrep.system, claims := V6Bytes.singleNoPrep.claims,
    messages := encodeMessages #[], proof := V6Bytes.singleNoPrep.proof,
    fri := V6Bytes.fixtureFri }).verifyBytesZk V6Bytes.singleNoPrep.system
  V6Bytes.singleNoPrep.claims (encodeMessages #[]) V6Bytes.singleNoPrep.proof
#guard (decodeZkKey V6Bytes.singleNoPrep.system).isNone
#guard (decodeKey single.system).isNone
#guard (decodeZkBatch V6Bytes.singleNoPrep.proof).isNone
#guard (decodeBatch single.proof).isNone
#guard [single, threeCircuit, threeCircuit8ary, twoShard, ultraCompact].all fun f =>
  !Profile.verifyBytesAny { profile f with zk := false } f.system f.claims f.messages f.proof

end CryptixTest.CertiFRI.Stark.V6ZkBytes
