import Cryptix.CertiFRI.Stark.Pinned
import Cryptix.CertiFRI.Stark.QuotientFits
import Cryptix.CertiFRI.P3.GoldilocksExt3
import Cryptix.CertiFRI.P3.Digest
import Cryptix.CertiFRI.P3.Pruned
import Cryptix.CertiFRI.P3.DomainSep

/-!
# Decoding keys, claims and batch proofs of multi-stark `v6`

Decoders from bytes to the types the STARK verifier of this library reads
(`Cryptix.CertiFRI.Stark.System`, `Cryptix.CertiFRI.Stark.BatchProof`), for the Goldilocks
field, its cubic extension `GoldilocksExt3`, 32-byte BLAKE3 digests and
Plonky3's pruned Merkle proofs. Encoders are given for the claims, for the
batch messages and for the key, so that the decoders of the inputs that fix
the statement can be specified by round trips (`Proofs/CryptixProofs/CertiFRI/P3/WireRoundTrip.lean`).

## The formats

**Claims and batch proofs** are bincode with little-endian fixed-width
integers (`standard().with_little_endian().with_fixed_int_encoding()`, the
`serde_config` of multi-stark's `Proof`):

* a `Vec` is its length as a `u64`, then its elements; a fixed-size array
  (a digest, the coordinates of an extension element) has no length;
* a base-field element is its canonical representative as a `u64`; a value of
  `p` or more is rejected, as Plonky3's `Goldilocks` deserializer does;
* an extension element is its three coordinates;
* a `bool` is one byte, `0` or `1`; an `Option` is a tag byte `0` or `1`, then
  the value;
* a Merkle cap (`MerkleCap`) is a `Vec` of 32-byte digests.

The claims are a `Vec<Vec<Val>>`; the batch messages a `Vec<BatchMessage>`,
each its arguments (`Vec<Val>`) and its multiplicity (`Val`). A batch proof is
multi-stark's `BatchProof` (`src/batch.rs`): the preamble (headers, then messages)
and the shard proofs (`Proof`, `src/prover.rs`), whose opening proof is Plonky3's
`FriProof` with one `BatchMultiOpening` per input commitment and pruned Merkle multi-proofs
(`PrunedMerklePaths`). Under stage-1 pinning the shard proofs are followed by
the claimed values at `z₀`, a `Vec<Vec<Vec<Challenge>>>` (`decodeBatchPinned`);
without pinning nothing follows them.

**The key** is the dense `v6` verifying-key format of Ix's `stark-key` crate
(`to_bytes`, `from_bytes`) in its layout version `7` (`keyVersion`): `u16`
header fields, `u16` node identifiers, the variable's source and row packed into
the node tag, small and large constants under distinct tags, then the
preprocessed commitment and the preprocessed index of each circuit (`0xFFFF`
for none). The eighth `u16` parameter is the stage-1 pinning flag, `0` or `1`;
it is bound into the challenger seed. The layout version is not: the challenger
seed and the digest of the circuits are those of protocol `v6` under either
layout. See `Key`.

## Failing closed

Every decoder rejects (`none`):

* input that ends early, and bytes left over after the value;
* a field element or a large constant of `p` or more, and a large constant
  below `2 ^ 16` (which has a small encoding);
* a `bool` or `Option` tag or a pinning flag other than `0` or `1`, and an
  unknown node tag;
* a round of fixed-trace openings that is present but empty, a second encoding
  of the absent round (`preprocessedRound`);
* a key with another layout version (`keyVersion`; the version `6` layout,
  without the pinning flag, included), extension degree or FRI batching.

A length is read as a number and the elements are then read one by one, so a
length larger than the input fails when the input runs out; nothing is
allocated from a length.

The structural checks a key must pass (`Key.check`) are those of `stark-key`'s
decoder: graph order and degrees, column and public-value bounds, the lookup
prefix and the compiler's contexts, the recorded constraint degree, the
digest of the circuits, and the preprocessed trailer. A key is then turned
into a `System` (`Key.toSystem`); see there for what this verifier
additionally requires.

A batch proof is decoded into the verifier's own types. The verifier handles
commitments of a single root only, so every Merkle cap of a proof must have
exactly one digest. A missing preprocessed opening (`None`) is read as no
opened matrices.
-/

namespace Cryptix.CertiFRI.P3.Wire

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark

/-! ## Decoders -/

/-- A decoder: reads a value off the front of a byte list and returns the
bytes after it, or fails. -/
def Decoder (α : Type) : Type := List UInt8 → Option (α × List UInt8)

namespace Decoder

variable {α β : Type}

/-- Read nothing and return `a`. -/
@[inline] protected def pure (a : α) : Decoder α := fun bs => some (a, bs)

/-- Run `p`, then the decoder `f` picks from its result. -/
@[inline] protected def bind (p : Decoder α) (f : α → Decoder β) : Decoder β := fun bs =>
  match p bs with
  | some (a, rest) => f a rest
  | none => none

instance : Monad Decoder where
  pure := Decoder.pure
  bind := Decoder.bind

/-- Fail. -/
@[inline] def fail : Decoder α := fun _ => none

/-- Fail unless `b` holds. -/
@[inline] def ensure (b : Bool) : Decoder Unit := fun bs => if b then some ((), bs) else none

/-- Run a decoder on a whole byte list: the value, if the decoder succeeds and
reads every byte. -/
def runList (p : Decoder α) (bs : List UInt8) : Option α :=
  match p bs with
  | some (a, []) => some a
  | _ => none

/-- Run a decoder on a whole byte array: the value, if the decoder succeeds and
reads every byte. -/
def run (p : Decoder α) (bytes : ByteArray) : Option α :=
  runList p bytes.data.toList

end Decoder

open Decoder

/-- A `k`-byte unsigned integer, least significant byte first. -/
def uLEAux : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | k + 1, b :: bs =>
    match uLEAux k bs with
    | some (n, rest) => some (b.toNat + 256 * n, rest)
    | none => none

/-- A `k`-byte unsigned integer, least significant byte first. -/
def uLE (k : Nat) : Decoder Nat := uLEAux k

/-- A byte. -/
def u8 : Decoder Nat := uLE 1

/-- A little-endian `u16`. -/
def u16 : Decoder Nat := uLE 2

/-- A little-endian `u32`. -/
def u32 : Decoder Nat := uLE 4

/-- A little-endian `u64`. -/
def u64 : Decoder Nat := uLE 8

/-- The field element with canonical representative `n`, if `n` is below the
order. -/
def feltOfNat? (n : Nat) : Option Goldilocks :=
  if n < Goldilocks.order then Goldilocks.ofCanonical? (UInt64.ofNat n) else none

/-- A base-field element: its canonical representative as a `u64`. -/
def felt : Decoder Goldilocks := do
  let n ← u64
  match feltOfNat? n with
  | some a => pure a
  | none => fail

/-- An element of the cubic extension: its three coordinates. -/
def ext3 : Decoder GoldilocksExt3 := do
  let c0 ← felt
  let c1 ← felt
  let c2 ← felt
  pure ⟨c0, c1, c2⟩

/-- A 32-byte digest, as eight 32-bit words of four bytes each, least
significant byte first (`Digest.ofBytes?`). -/
def digest : Decoder Digest := do
  let w0 ← u32
  let w1 ← u32
  let w2 ← u32
  let w3 ← u32
  let w4 ← u32
  let w5 ← u32
  let w6 ← u32
  let w7 ← u32
  pure ⟨UInt32.ofNat w0, UInt32.ofNat w1, UInt32.ofNat w2, UInt32.ofNat w3,
    UInt32.ofNat w4, UInt32.ofNat w5, UInt32.ofNat w6, UInt32.ofNat w7⟩

/-- A boolean byte: `0` or `1`. -/
def bool : Decoder Bool := do
  let b ← u8
  if b = 0 then pure false
  else if b = 1 then pure true
  else fail

/-- `n` values read one after the other, appended to `acc`. -/
def manyAux {α : Type} (p : Decoder α) : Nat → Array α → List UInt8 → Option (Array α × List UInt8)
  | 0, acc, bs => some (acc, bs)
  | n + 1, acc, bs =>
    match p bs with
    | some (a, rest) => manyAux p n (acc.push a) rest
    | none => none

/-- `n` values read one after the other. -/
def many {α : Type} (p : Decoder α) (n : Nat) : Decoder (Array α) := manyAux p n #[]

/-- A bincode `Vec`: its length as a `u64`, then its elements. -/
def vec {α : Type} (p : Decoder α) : Decoder (Array α) := do
  let n ← u64
  many p n

/-- A bincode `Option`: a tag byte, then the value if the tag is `1`. -/
def option {α : Type} (p : Decoder α) : Decoder (Option α) := do
  let tag ← u8
  if tag = 0 then pure none
  else if tag = 1 then do
    let a ← p
    pure (some a)
  else fail

/-! ## Encoders -/

/-- `n` as `k` bytes, least significant first; the bits of `n` above the
`k`-th byte are dropped. -/
def encLE : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat n :: encLE k (n / 256)

/-- A byte. -/
def encU8 (n : Nat) : List UInt8 := encLE 1 n

/-- A little-endian `u16`. -/
def encU16 (n : Nat) : List UInt8 := encLE 2 n

/-- A little-endian `u32`. -/
def encU32 (n : Nat) : List UInt8 := encLE 4 n

/-- A little-endian `u64`. -/
def encU64 (n : Nat) : List UInt8 := encLE 8 n

/-- A base-field element: its canonical representative as a `u64`. -/
def encFelt (a : Goldilocks) : List UInt8 := encU64 a.val.toNat

/-- An element of the cubic extension: its three coordinates. -/
def encExt3 (e : GoldilocksExt3) : List UInt8 := encFelt e.c0 ++ encFelt e.c1 ++ encFelt e.c2

/-- A 32-byte digest (`Digest.toBytes`). -/
def encDigest (d : Digest) : List UInt8 :=
  encU32 d.w0.toNat ++ encU32 d.w1.toNat ++ encU32 d.w2.toNat ++ encU32 d.w3.toNat
    ++ encU32 d.w4.toNat ++ encU32 d.w5.toNat ++ encU32 d.w6.toNat ++ encU32 d.w7.toNat

/-- The values of an array one after the other, with no length. -/
def encMany {α : Type} (enc : α → List UInt8) (xs : Array α) : List UInt8 :=
  xs.toList.flatMap enc

/-- A bincode `Vec`: its length as a `u64`, then its elements. -/
def encVec {α : Type} (enc : α → List UInt8) (xs : Array α) : List UInt8 :=
  encU64 xs.size ++ encMany enc xs

/-! ## Claims -/

/-- Public claims: a bincode `Vec<Vec<Val>>`. -/
def claims : Decoder (Array (Array Goldilocks)) := vec (vec felt)

/-- Public claims, as a bincode `Vec<Vec<Val>>`. -/
def encClaims (cs : Array (Array Goldilocks)) : List UInt8 := encVec (encVec encFelt) cs

/-- Decode public claims; fails on trailing bytes. -/
def decodeClaims (bytes : ByteArray) : Option (Array (Array Goldilocks)) := run claims bytes

/-- Encode public claims. -/
def encodeClaims (cs : Array (Array Goldilocks)) : ByteArray := ⟨(encClaims cs).toArray⟩

/-! ## The key

The dense `v6` key of `stark-key`:

```text
u16 key_version = 7 (keyVersion), u16 extension_degree = 3, u16 fri_batching = 1
32 bytes vk_digest
u16 x 8  log_blowup, cap_height, log_final_poly_len, max_log_arity,
         num_queries, commit_proof_of_work_bits, query_proof_of_work_bits,
         stage_1_pinning (0 or 1)
u16 circuit count, then each circuit:
  u16 main_width, u16 preprocessed_width, u32 preprocessed_height,
  u16 max_constraint_degree, u8 lookup_group_size,
  u16 node_count, u16 lookup_prefix_len, then the nodes, each a tag byte:
    0 small constant: u16 value     1 large constant: u64 value
    2 public value: u8 index        3, 4, 5 first-row, last-row, transition
    6, 7, 8 add, sub, mul: u16, u16 operands      9 neg: u16 operand
    10 + 2 * source + row (source 0 preprocessed, 1 main, 2 stage 2;
      row 0 current, 1 next): u16 column
  u16 zero count, then u16 node ids
  u16 lookup count, then each: u16 multiplicity node, u16 argument count,
    u16 argument nodes
u8 preprocessed commitment tag, then if 1: u16 root count, 32-byte roots
u16 per circuit: preprocessed index, 0xFFFF for none
```
-/

/-- The commitment and FRI parameters of a key, in wire order. -/
structure KeyParams where
  /-- Log of the blowup factor. -/
  logBlowup : Nat
  /-- Log of the number of roots of a Merkle cap. -/
  capHeight : Nat
  /-- Log of the coefficient count of the final polynomial. -/
  logFinalPolyLen : Nat
  /-- Largest log-arity of a folding round. -/
  maxLogArity : Nat
  /-- Number of query indices. -/
  numQueries : Nat
  /-- Grinding bits before each folding challenge. -/
  commitPowBits : Nat
  /-- Grinding bits before the query indices. -/
  queryPowBits : Nat
  /-- Whether batches pin their stage-1 columns before the lookup challenges
  (`Cryptix/CertiFRI/Stark/Pinned.lean`). Bound into the challenger seed (`v6Seed`). -/
  stage1Pinning : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The FRI parameters of a key. -/
def KeyParams.toFriParams (p : KeyParams) : FriParams where
  logBlowup := p.logBlowup
  logFinalPolyLen := p.logFinalPolyLen
  maxLogArity := p.maxLogArity
  numQueries := p.numQueries
  commitPowBits := p.commitPowBits
  queryPowBits := p.queryPowBits

/-- One circuit record of a key: what the wire carries, nothing derived. -/
structure KeyCircuit where
  /-- Number of columns of the main trace. -/
  mainWidth : Nat
  /-- Number of columns of the fixed trace; zero if the circuit has none. -/
  preprocessedWidth : Nat
  /-- Number of rows of the fixed trace; zero if the circuit has none. -/
  preprocessedHeight : Nat
  /-- The largest constraint degree, of the graph's constraints and of the
  lookup constraints together. -/
  maxConstraintDegree : Nat
  /-- Number of lookups per accumulator step. -/
  lookupGroupSize : Nat
  /-- Number of leading nodes the lookups are evaluated from. -/
  lookupPrefixLen : Nat
  /-- The constraint graph. -/
  graph : Graph Goldilocks
  deriving Inhabited

/-- A verifying key as the wire carries it. -/
structure Key where
  /-- The digest of the circuits the key claims (`compute_vk_digest`). -/
  vkDigest : Digest
  /-- The commitment and FRI parameters. -/
  params : KeyParams
  /-- The circuits. -/
  circuits : Array KeyCircuit
  /-- The roots of the commitment to the fixed traces, if any circuit has one. -/
  preprocessedCommit : Option (Array Digest)
  /-- For each circuit, the position of its fixed trace under the commitment. -/
  preprocessedIndices : Array (Option Nat)
  deriving Inhabited

/-- The source of a column variable, by its code in a node tag. -/
def sourceOfCode : Nat → Source
  | 0 => .preprocessed
  | 1 => .main
  | _ => .stage2

/-- The code of the source of a column variable in a node tag. -/
def sourceCode : Source → Nat
  | .preprocessed => 0
  | .main => 1
  | .stage2 => 2

/-- One node of a constraint graph (`decode_node`). -/
def node : Decoder (Node Goldilocks) := do
  let tag ← u8
  if tag = 0 then do
    let v ← u16
    match feltOfNat? v with
    | some a => pure (.const a)
    | none => fail
  else if tag = 1 then do
    let v ← u64
    if v < 65536 then fail
    else
      match feltOfNat? v with
      | some a => pure (.const a)
      | none => fail
  else if tag = 2 then do
    let i ← u8
    pure (.pub i)
  else if tag = 3 then pure .isFirstRow
  else if tag = 4 then pure .isLastRow
  else if tag = 5 then pure .isTransition
  else if tag = 6 then do
    let a ← u16
    let b ← u16
    pure (.add a b)
  else if tag = 7 then do
    let a ← u16
    let b ← u16
    pure (.sub a b)
  else if tag = 8 then do
    let a ← u16
    let b ← u16
    pure (.mul a b)
  else if tag = 9 then do
    let a ← u16
    pure (.neg a)
  else if 10 ≤ tag ∧ tag ≤ 15 then do
    let col ← u16
    pure (.var ⟨sourceOfCode ((tag - 10) / 2), (tag - 10) % 2 == 1, col⟩)
  else fail

/-- One node of a constraint graph (`push_node`). -/
def encNode : Node Goldilocks → List UInt8
  | .const a =>
    if a.val.toNat < 65536 then encU8 0 ++ encU16 a.val.toNat else encU8 1 ++ encU64 a.val.toNat
  | .pub i => encU8 2 ++ encU8 i
  | .isFirstRow => encU8 3
  | .isLastRow => encU8 4
  | .isTransition => encU8 5
  | .add a b => encU8 6 ++ encU16 a ++ encU16 b
  | .sub a b => encU8 7 ++ encU16 a ++ encU16 b
  | .mul a b => encU8 8 ++ encU16 a ++ encU16 b
  | .neg a => encU8 9 ++ encU16 a
  | .var c => encU8 (10 + 2 * sourceCode c.source + (if c.next then 1 else 0)) ++ encU16 c.index

/-- One lookup: the multiplicity node, then the argument nodes with their
count. -/
def lookup : Decoder Lookup := do
  let multiplicity ← u16
  let n ← u16
  let args ← many u16 n
  pure { multiplicity, args }

/-- One lookup. -/
def encLookup (l : Lookup) : List UInt8 :=
  encU16 l.multiplicity ++ encU16 l.args.size ++ encMany encU16 l.args

/-- One circuit record (`decode_circuit`, without its checks). -/
def keyCircuit : Decoder KeyCircuit := do
  let mainWidth ← u16
  let preprocessedWidth ← u16
  let preprocessedHeight ← u32
  let maxConstraintDegree ← u16
  let lookupGroupSize ← u8
  let nodeCount ← u16
  let lookupPrefixLen ← u16
  let nodes ← many node nodeCount
  let zeroCount ← u16
  let zeros ← many u16 zeroCount
  let lookupCount ← u16
  let lookups ← many lookup lookupCount
  pure ⟨mainWidth, preprocessedWidth, preprocessedHeight, maxConstraintDegree, lookupGroupSize,
    lookupPrefixLen, ⟨nodes, zeros, lookups⟩⟩

/-- One circuit record (`encode_circuit`). -/
def encKeyCircuit (c : KeyCircuit) : List UInt8 :=
  encU16 c.mainWidth ++ encU16 c.preprocessedWidth ++ encU32 c.preprocessedHeight
    ++ encU16 c.maxConstraintDegree ++ encU8 c.lookupGroupSize
    ++ encU16 c.graph.nodes.size ++ encU16 c.lookupPrefixLen ++ encMany encNode c.graph.nodes
    ++ encU16 c.graph.zeros.size ++ encMany encU16 c.graph.zeros
    ++ encU16 c.graph.lookups.size ++ encMany encLookup c.graph.lookups

/-- A flag as a `u16`: `0` or `1`. -/
def flag16 : Decoder Bool := do
  let v ← u16
  if v = 0 then pure false
  else if v = 1 then pure true
  else fail

/-- A flag as a `u16`. -/
def encFlag16 (b : Bool) : List UInt8 := encU16 (if b then 1 else 0)

/-- The eight parameters of the header. -/
def keyParams : Decoder KeyParams := do
  let logBlowup ← u16
  let capHeight ← u16
  let logFinalPolyLen ← u16
  let maxLogArity ← u16
  let numQueries ← u16
  let commitPowBits ← u16
  let queryPowBits ← u16
  let stage1Pinning ← flag16
  pure ⟨logBlowup, capHeight, logFinalPolyLen, maxLogArity, numQueries, commitPowBits,
    queryPowBits, stage1Pinning⟩

/-- The eight parameters of the header. -/
def encKeyParams (p : KeyParams) : List UInt8 :=
  encU16 p.logBlowup ++ encU16 p.capHeight ++ encU16 p.logFinalPolyLen ++ encU16 p.maxLogArity
    ++ encU16 p.numQueries ++ encU16 p.commitPowBits ++ encU16 p.queryPowBits
    ++ encFlag16 p.stage1Pinning

/-- The preprocessed commitment: a tag byte, then the roots with a `u16`
count if the tag is `1`. -/
def keyCommit : Decoder (Option (Array Digest)) := do
  let tag ← u8
  if tag = 0 then pure none
  else if tag = 1 then do
    let n ← u16
    let cap ← many digest n
    pure (some cap)
  else fail

/-- The preprocessed commitment. -/
def encKeyCommit : Option (Array Digest) → List UInt8
  | none => encU8 0
  | some cap => encU8 1 ++ encU16 cap.size ++ encMany encDigest cap

/-- A preprocessed index: a `u16`, `0xFFFF` for none. -/
def prepIndex : Decoder (Option Nat) := do
  let v ← u16
  pure (if v = 65535 then none else some v)

/-- A preprocessed index. -/
def encPrepIndex : Option Nat → List UInt8
  | none => encU16 65535
  | some i => encU16 i

/-- The version of the key layout, the first `u16` of a key. Version `7` is the layout `key`
reads: the header of version `6` with the stage-1 pinning flag as an eighth parameter. A key of
version `6` has the circuit count where this layout has the flag; the version check rejects it
instead of reading its fields shifted by one. -/
def keyVersion : Nat := 7

/-- A key, without its checks. -/
def key : Decoder Key := do
  let version ← u16
  ensure (version == keyVersion)
  let extDegree ← u16
  ensure (extDegree == 3)
  let batching ← u16
  ensure (batching == 1)
  let vkDigest ← digest
  let params ← keyParams
  let n ← u16
  let circuits ← many keyCircuit n
  let preprocessedCommit ← keyCommit
  let preprocessedIndices ← many prepIndex n
  pure ⟨vkDigest, params, circuits, preprocessedCommit, preprocessedIndices⟩

/-- A key (`to_bytes`). The circuit count is written once; the key is expected
to have one preprocessed index per circuit. -/
def encKey (k : Key) : List UInt8 :=
  encU16 keyVersion ++ encU16 3 ++ encU16 1 ++ encDigest k.vkDigest ++ encKeyParams k.params
    ++ encU16 k.circuits.size ++ encMany encKeyCircuit k.circuits
    ++ encKeyCommit k.preprocessedCommit ++ encMany encPrepIndex k.preprocessedIndices

/-! ### Wire widths

Whether a key fits the wire format, field by field: every value fits the width the encoder
writes it in, so that the decoder reads the encoding back. -/

/-- Operands and columns of a node fit a `u16`, a public value index a byte. -/
def nodeWireOk : Node Goldilocks → Bool
  | .var c => decide (c.index < 65536)
  | .pub i => decide (i < 256)
  | .add a b | .sub a b | .mul a b => decide (a < 65536) && decide (b < 65536)
  | .neg a => decide (a < 65536)
  | .const _ | .isFirstRow | .isLastRow | .isTransition => true

/-- The node ids of a lookup and its argument count fit a `u16`. -/
def lookupWireOk (l : Lookup) : Bool :=
  decide (l.multiplicity < 65536) && decide (l.args.size < 65536) && l.args.all (· < 65536)

/-- Every field of a circuit record fits its width, and so do the nodes, the roots, the lookups
and their counts. -/
def KeyCircuit.wireOk (c : KeyCircuit) : Bool :=
  decide (c.mainWidth < 65536) && decide (c.preprocessedWidth < 65536)
    && decide (c.preprocessedHeight < 4294967296) && decide (c.maxConstraintDegree < 65536)
    && decide (c.lookupGroupSize < 256) && decide (c.lookupPrefixLen < 65536)
    && decide (c.graph.nodes.size < 65536) && c.graph.nodes.all nodeWireOk
    && decide (c.graph.zeros.size < 65536) && c.graph.zeros.all (· < 65536)
    && decide (c.graph.lookups.size < 65536) && c.graph.lookups.all lookupWireOk

/-- The numeric parameters of a key fit a `u16` each. -/
def KeyParams.wireOk (p : KeyParams) : Bool :=
  decide (p.logBlowup < 65536) && decide (p.capHeight < 65536)
    && decide (p.logFinalPolyLen < 65536) && decide (p.maxLogArity < 65536)
    && decide (p.numQueries < 65536) && decide (p.commitPowBits < 65536)
    && decide (p.queryPowBits < 65536)

/-- A key fits the wire format: the parameters, the circuit count and every circuit record fit
their widths, the commitment has fewer than `2 ^ 16` roots, there is one preprocessed index per
circuit, and no index is the sentinel `0xFFFF`. -/
def Key.wireOk (k : Key) : Bool :=
  k.params.wireOk && decide (k.circuits.size < 65536) && k.circuits.all KeyCircuit.wireOk
    && (match k.preprocessedCommit with
        | none => true
        | some cap => decide (cap.size < 65536))
    && decide (k.preprocessedIndices.size = k.circuits.size)
    && k.preprocessedIndices.all fun
        | none => true
        | some i => decide (i < 65535)

/-! ### The checks of a key -/

/-- The largest lookup group size (`MAX_LOOKUP_GROUP`). -/
def maxLookupGroup : Nat := 8

/-- The number of public values of a circuit: the four lookup values `β`,
`γ` and the two accumulators, three coordinates each (`num_publics`). -/
def numPublics : Nat := 12

/-- The largest degree multiple of a node (`u32::MAX`). -/
def maxNodeDegree : Nat := 0xFFFFFFFF

/-- The largest proof-of-work count in either grinding phase. -/
def maxPowBits : Nat := 32

/-- The two-adicity of the Goldilocks field. -/
def twoAdicity : Nat := 32

/-- The number of accumulator steps of a circuit: one per group of lookups,
and at least one (`lookup_groups`). -/
def KeyCircuit.lookupGroups (c : KeyCircuit) : Nat :=
  let k := max c.lookupGroupSize 1
  max ((c.graph.lookups.size + k - 1) / k) 1

/-- The width of the lookup trace in base-field columns (`stage2_width`). -/
def KeyCircuit.stage2Width (c : KeyCircuit) : Nat := c.lookupGroups * 3

/-- The number of constraint values folded with the constraint challenge: the
zeros of the graph and three per accumulator step. -/
def KeyCircuit.constraintCount (c : KeyCircuit) : Nat := c.graph.zeros.size + c.lookupGroups * 3

/-- The number of quotient chunks: the least power of two at least
`max(maxConstraintDegree, 2) - 1`. -/
def KeyCircuit.quotientDegree (c : KeyCircuit) : Nat :=
  (max c.maxConstraintDegree 2 - 1).nextPowerOfTwo

/-- The degree multiple of every node, first to last (`recompute_degrees`):
`0` for constants, public values and the transition selector, `1` for
columns and the other selectors, the larger operand for a sum or difference,
the sum of the operands for a product, the operand for a negation. Fails if an
operand is not an earlier node or a product exceeds `maxNodeDegree`. -/
def recomputeDegrees? (nodes : Array (Node Goldilocks)) : Option (Array Nat) :=
  nodes.foldlM (init := #[]) fun degs nd => do
    let d ← match nd with
      | .const _ | .pub _ | .isTransition => some 0
      | .var _ | .isFirstRow | .isLastRow => some 1
      | .add a b | .sub a b => do
        let da ← degs[a]?
        let db ← degs[b]?
        some (max da db)
      | .mul a b => do
        let da ← degs[a]?
        let db ← degs[b]?
        if da + db ≤ maxNodeDegree then some (da + db) else none
      | .neg a => degs[a]?
    some (degs.push d)

/-- Every public value is among the circuit's public values and every column
variable within the width of its matrix. -/
def KeyCircuit.nodeBoundsOk (c : KeyCircuit) : Bool :=
  c.graph.nodes.all fun nd =>
    match nd with
    | .pub i => decide (i < numPublics)
    | .var col =>
      let width := match col.source with
        | .preprocessed => c.preprocessedWidth
        | .main => c.mainWidth
        | .stage2 => c.stage2Width
      decide (col.index < width)
    | _ => true

/-- The node ids a lookup reads: its multiplicity and its arguments. -/
def lookupRoots (l : Lookup) : List Nat := l.multiplicity :: l.args.toList

/-- The compiler's contexts (`check_compiler_contexts`): no node of the lookup
prefix reads a public value, a row selector or a lookup column, and no node
reachable from a constraint root reads a lookup column. Assumes the operands
of every node are earlier nodes. -/
def KeyCircuit.contextsOk (c : KeyCircuit) : Bool := Id.run do
  let nodes := c.graph.nodes
  for id in [0:c.lookupPrefixLen] do
    match nodes[id]? with
    | some (.pub _) | some .isFirstRow | some .isLastRow | some .isTransition => return false
    | some (.var col) => if col.source == .stage2 then return false
    | _ => pure ()
  let mut reached : Array Bool := Array.replicate nodes.size false
  for z in c.graph.zeros do
    reached := reached.set! z true
  for i in [0:nodes.size] do
    let id := nodes.size - 1 - i
    if reached.getD id false then
      match nodes[id]? with
      | some (.var col) => if col.source == .stage2 then return false
      | some (.add a b) | some (.sub a b) | some (.mul a b) =>
        reached := (reached.set! a true).set! b true
      | some (.neg a) => reached := reached.set! a true
      | _ => pure ()
  return true

/-- The degree multiple of the lookup constraints of a circuit, from the
degrees of its nodes (`decode_circuit`): for each group of lookups, with `m_l`
the largest degree of the arguments of lookup `l` and `s` their sum over the
group, the larger of `s + 1` and, for every lookup of the group, the degree of
its multiplicity plus `s - m_l`; at least `1`. -/
def KeyCircuit.lookupDegree (c : KeyCircuit) (degrees : Array Nat) : Nat := Id.run do
  let lookups := c.graph.lookups
  let k := max c.lookupGroupSize 1
  let numGroups := (lookups.size + k - 1) / k
  let mut result := 1
  for g in [0:numGroups] do
    let start := g * k
    let stop := min (start + k) lookups.size
    let mut argDegs : Array Nat := #[]
    let mut sum := 0
    for j in [start:stop] do
      let l := lookups.getD j default
      let md := l.args.foldl (fun acc n => max acc (degrees.getD n 0)) 0
      sum := sum + md
      argDegs := argDegs.push md
    result := max result (sum + 1)
    for offset in [0:stop - start] do
      let l := lookups.getD (start + offset) default
      result := max result (degrees.getD l.multiplicity 0 + (sum - argDegs.getD offset 0))
  return result

/-- **The checks of one circuit record** (`decode_circuit`), under blowup
`2 ^ logBlowup`. Returns the largest degree of the graph's constraint roots if
the record passes:

* a circuit without a fixed trace has no fixed columns, and a fixed trace has
  a power-of-two height;
* the lookup group size is between `1` and `maxLookupGroup`, and the lookup
  prefix is within the graph;
* every operand is an earlier node and no degree overflows
  (`recomputeDegrees?`); bounds on public values and columns (`nodeBoundsOk`);
* every constraint root is a node, and every node a lookup reads is in the
  lookup prefix;
* the compiler's contexts (`contextsOk`);
* the recorded constraint degree is the larger of the degree of the roots and
  of the lookup constraints;
* the quotient has at most `2 ^ logBlowup` chunks;
* the quotient fits in its chunks on every trace height up to `2 ^ twoAdicity`
  (`Graph.quotientFits`): every folded constraint has degree below
  `(quotientDegree + 1) * n` with the transition selector counted as degree
  one. The recorded degree counts it as zero, and a zero with two
  transition-selector factors would otherwise pass with a quotient that does not
  fit, rejecting every honest proof. -/
def KeyCircuit.validate (logBlowup : Nat) (c : KeyCircuit) : Option Nat := do
  let h := c.preprocessedHeight
  if h == 0 then
    if c.preprocessedWidth != 0 then none
  else if h &&& (h - 1) != 0 then none
  if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ maxLookupGroup) then none
  if !(c.lookupPrefixLen ≤ c.graph.nodes.size) then none
  let degrees ← recomputeDegrees? c.graph.nodes
  if !c.nodeBoundsOk then none
  if !c.graph.zeros.all (· < c.graph.nodes.size) then none
  if !c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) then none
  if !c.contextsOk then none
  let userMax := c.graph.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
  if max userMax (c.lookupDegree degrees) != c.maxConstraintDegree then none
  if !decide (c.quotientDegree ≤ 2 ^ logBlowup) then none
  if !c.graph.quotientFits c.quotientDegree c.lookupGroupSize twoAdicity then none
  some userMax

/-- The bytes hashed into the digest of the circuits
(`compute_vk_digest_with_domain` of multi-stark, `src/system.rs`), given the
largest root degree of each circuit: the extension degree and its modulus tag,
then each circuit's sizes, its nodes with `u32` operands, its roots and its
lookups. -/
def vkDigestPreimage (circuits : Array KeyCircuit) (userMax : Array Nat) : List UInt8 :=
  encU64 3 ++ encU8 2 ++ encU64 circuits.size
    ++ (circuits.toList.zipIdx.flatMap fun (c, i) =>
      encU64 c.mainWidth ++ encU64 c.preprocessedWidth ++ encU64 c.preprocessedHeight
        ++ encU64 c.graph.lookups.size ++ encU64 c.stage2Width ++ encU64 numPublics
        ++ encU64 c.lookupGroupSize ++ encU64 c.constraintCount ++ encU64 c.maxConstraintDegree
        ++ encU64 c.lookupPrefixLen ++ encU32 (userMax.getD i 0)
        ++ encU64 c.graph.nodes.size
        ++ (c.graph.nodes.toList.flatMap fun
          | .const a => encU8 0 ++ encFelt a
          | .var col => encU8 1 ++ encU8 (sourceCode col.source)
              ++ encU8 (if col.next then 1 else 0) ++ encU32 col.index
          | .pub i => encU8 2 ++ encU32 i
          | .isFirstRow => encU8 3
          | .isLastRow => encU8 4
          | .isTransition => encU8 5
          | .add a b => encU8 6 ++ encU32 a ++ encU32 b
          | .sub a b => encU8 7 ++ encU32 a ++ encU32 b
          | .mul a b => encU8 8 ++ encU32 a ++ encU32 b
          | .neg a => encU8 9 ++ encU32 a)
        ++ encU64 c.graph.zeros.size ++ encMany encU32 c.graph.zeros
        ++ encU64 c.graph.lookups.size
        ++ (c.graph.lookups.toList.flatMap fun l =>
          encU32 l.multiplicity ++ encU64 l.args.size ++ encMany encU32 l.args))

/-- The digest of the circuits under `derive_key("multi-stark/v6/vk")`. -/
def vkDigestOf (circuits : Array KeyCircuit) (userMax : Array Nat) : Digest :=
  Blake3Domain.verifyingKey.hash ⟨(vkDigestPreimage circuits userMax).toArray⟩

/-- The parameters are usable: `1 ≤ logBlowup ≤ twoAdicity`, and neither
grinding phase asks for more than `maxPowBits` bits. -/
def KeyParams.ok (p : KeyParams) : Bool :=
  decide (1 ≤ p.logBlowup) && decide (p.logBlowup ≤ twoAdicity)
    && decide (p.commitPowBits ≤ maxPowBits) && decide (p.queryPowBits ≤ maxPowBits)

/-- The preprocessed trailer: one index per circuit; a circuit has an index
exactly when it has a fixed trace, and the indices are the circuits' ranks
among those with one; there is a commitment exactly when some circuit has a
fixed trace, with `2 ^ min(capHeight, h + logBlowup)` roots for `2 ^ h` the
tallest fixed trace. -/
def Key.trailerOk (k : Key) : Bool := Id.run do
  if k.preprocessedIndices.size != k.circuits.size then return false
  let mut ranked := 0
  let mut maxPrepLog := 0
  for ci in [0:k.circuits.size] do
    let c := k.circuits.getD ci default
    let hasPrep := c.preprocessedHeight != 0
    match k.preprocessedIndices.getD ci none with
    | none => if hasPrep then return false
    | some v =>
      if !hasPrep || v != ranked then return false
      ranked := ranked + 1
      maxPrepLog := max maxPrepLog (Nat.log2 c.preprocessedHeight)
  match k.preprocessedCommit with
  | none => return ranked == 0
  | some cap =>
    if ranked == 0 then return false
    let shift := min k.params.capHeight (maxPrepLog + k.params.logBlowup)
    return decide (shift < 16) && cap.size == 2 ^ shift

/-- **The checks of a key** (`stark-key`'s `decode`, without the security
floor): the parameters are usable (`KeyParams.ok`), every circuit record
passes `KeyCircuit.validate`, the digest in the header is the digest of the
circuits, and the trailer is consistent (`trailerOk`). -/
def Key.check (k : Key) : Bool :=
  k.params.ok &&
    match k.circuits.mapM (KeyCircuit.validate k.params.logBlowup) with
    | none => false
    | some userMax => k.vkDigest == vkDigestOf k.circuits userMax && k.trailerOk

/-- Decode a key and run its checks; fails on trailing bytes. -/
def decodeKey (bytes : ByteArray) : Option Key :=
  match run key bytes with
  | some k => if k.check then some k else none
  | none => none

/-- Encode a key. -/
def encodeKey (k : Key) : ByteArray := ⟨(encKey k).toArray⟩

/-! ### From a key to a system -/

/-- The circuit a record describes, with its derived sizes. -/
def KeyCircuit.toCircuit (c : KeyCircuit) : Circuit Goldilocks where
  graph := c.graph
  mainWidth := c.mainWidth
  preprocessedWidth := c.preprocessedWidth
  preprocessedHeight := c.preprocessedHeight
  stage2Width := c.stage2Width
  lookupGroupSize := c.lookupGroupSize
  constraintCount := c.constraintCount
  maxConstraintDegree := c.maxConstraintDegree

/-- The largest log height of a low-degree extension of a key without stage-1
pinning: `2 ^ 31`, one below the two-adicity of Goldilocks.

The one-shard soundness theorems of the verifier without pinning bound the
error of the opening proof through the Johnson list size, which grows with the
evaluation domain; at the binary `v6` parameters (`logBlowup = 2`) and at
`FriParams.ultraCompact400KBZk` that bound reaches `128` bits only for
domains of at most `2 ^ 31` points. The trace height of such a key is
therefore at most `2 ^ (31 - logBlowup)`; the verifier's shape check
(`k ≤ maxLogDegree`, `k + log₂ q ≤ maxLogDegree`) rejects every taller
trace. Keys with stage-1 pinning keep `twoAdicity - logBlowup`: their
theorems bound the rows of a batch by the row budgets of the profile. -/
def unpinnedMaxLogLdeHeight : Nat := 31

/-- **The system a key describes**, whatever its pinning flag, with the largest
log trace height `maxLogDegree`.

The verifier here opens commitments of a single root only, so the key must
have cap height `0`, and its preprocessed commitment, if any, exactly one
root; otherwise there is no system. -/
def Key.buildSystem (k : Key) (maxLogDegree : Nat) : Option (System Goldilocks Digest) :=
  if k.params.capHeight != 0 then none
  else
    let commit? : Option (Option Digest) :=
      match k.preprocessedCommit with
      | none => some none
      | some cap =>
        match cap.toList with
        | [d] => some (some d)
        | _ => none
    commit?.map fun commit =>
      { circuits := k.circuits.map KeyCircuit.toCircuit
        preprocessedCommit := commit
        preprocessedIndices := k.preprocessedIndices
        fri := k.params.toFriParams
        maxLogDegree := maxLogDegree }

/-- **The system of a key without stage-1 pinning**, the one the verifiers of
`Cryptix/CertiFRI/Stark/Verifier.lean` check batches against: none for a key with the
pinning flag set. Its largest log trace height is
`unpinnedMaxLogLdeHeight - logBlowup`. -/
def Key.toSystem (k : Key) : Option (System Goldilocks Digest) :=
  if k.params.stage1Pinning then none
  else k.buildSystem (unpinnedMaxLogLdeHeight - k.params.logBlowup)

/-- **The system of a key with stage-1 pinning**, the one the verifiers of
`Cryptix/CertiFRI/Stark/Pinned.lean` check batches against: none for a key without the
pinning flag. Its largest log trace height is `twoAdicity - logBlowup`, as in
multi-stark's `v6` configuration. -/
def Key.toPinnedSystem (k : Key) : Option (System Goldilocks Digest) :=
  if k.params.stage1Pinning then k.buildSystem (twoAdicity - k.params.logBlowup) else none

/-- The system of a key without stage-1 pinning has the largest log trace
height `unpinnedMaxLogLdeHeight - logBlowup`. -/
theorem Key.toSystem_maxLogDegree {k : Key} {sys : System Goldilocks Digest}
    (h : k.toSystem = some sys) :
    sys.maxLogDegree = unpinnedMaxLogLdeHeight - sys.fri.logBlowup := by
  unfold Key.toSystem Key.buildSystem at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · obtain ⟨commit, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl

/-! ## Batch proofs -/

/-- The batch proofs the verifier reads: Goldilocks, its cubic extension,
32-byte digests and pruned Merkle multi-proofs. -/
abbrev Batch : Type :=
  BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)

/-- A shard proof of a `Batch`. -/
abbrev ShardProof : Type :=
  Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)

/-- A Merkle cap of exactly one root. -/
def cap1 : Decoder Digest := do
  let n ← u64
  if n = 1 then digest else fail

/-- A pruned Merkle multi-proof (`PrunedMerklePaths`): its sibling digests. -/
def prunedPaths : Decoder (PrunedPaths Digest) := do
  let siblingHashes ← vec digest
  pure { siblingHashes }

/-- The openings of one input commitment (`BatchMultiOpening`). -/
def batchOpening : Decoder (BatchOpening Goldilocks (PrunedPaths Digest)) := do
  let openedValues ← vec (vec (vec felt))
  let openingProof ← prunedPaths
  pure { openedValues, openingProof }

/-- The openings of one folding round (`CommitPhaseMultiStep`). -/
def commitPhaseStep : Decoder (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)) := do
  let logArity ← u8
  let siblingValues ← vec (vec ext3)
  let openingProof ← prunedPaths
  pure { logArity, siblingValues, openingProof }

/-- An opening proof (`FriProof`). -/
def friProof : Decoder
    (FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) := do
  let commitPhaseCommits ← vec cap1
  let commitPowWitnesses ← vec felt
  let inputOpenings ← vec batchOpening
  let commitPhaseOpenings ← vec commitPhaseStep
  let finalPoly ← vec ext3
  let queryPowWitness ← felt
  pure ⟨commitPhaseCommits, commitPowWitnesses, inputOpenings, commitPhaseOpenings, finalPoly,
    queryPowWitness⟩

/-- Opened values of one commitment round, by matrix, point and column. -/
def openedRound : Decoder (Array (Array (Array GoldilocksExt3))) := vec (vec (vec ext3))

/-- The opened values of the fixed traces: absent (`None`), read as no
matrices, or present with at least one matrix. `Some` of no matrices, a second
encoding of the absent round, is rejected, as multi-stark's verifier rejects it
(`None` exactly when the key has no fixed traces). -/
def preprocessedRound : Decoder (Array (Array (Array GoldilocksExt3))) := do
  let opened ← option openedRound
  match opened with
  | none => pure #[]
  | some r => if r.size = 0 then fail else pure r

/-- One shard proof (`Proof`): the activation bitmap, the three commitments,
the accumulators, the log trace heights (bytes), the opening proof, and the
opened values of the quotients, of the fixed traces (optional, nonempty when
present: `preprocessedRound`), of the main traces and of the lookup traces. -/
def shardProof : Decoder ShardProof := do
  let active ← vec bool
  let stage1Commit ← cap1
  let stage2Commit ← cap1
  let quotientCommit ← cap1
  let intermediateAccumulators ← vec ext3
  let logDegrees ← vec u8
  let openingProof ← friProof
  let quotientOpened ← openedRound
  let preprocessedOpened ← preprocessedRound
  let stage1Opened ← openedRound
  let stage2Opened ← openedRound
  pure ⟨active, stage1Commit, stage2Commit, quotientCommit, intermediateAccumulators, logDegrees,
    quotientOpened, preprocessedOpened, stage1Opened, stage2Opened, openingProof⟩

/-- One shard header (`ShardHeader`). -/
def shardHeader : Decoder (ShardHeader Goldilocks Digest) := do
  let active ← vec bool
  let stage1Commit ← cap1
  let logDegrees ← vec u8
  let claims ← vec (vec felt)
  pure { active, stage1Commit, logDegrees, claims }

/-- One message of a batch (`BatchMessage`). -/
def batchMessage : Decoder (BatchMessage Goldilocks) := do
  let args ← vec felt
  let multiplicity ← felt
  pure { args, multiplicity }

/-- A batch proof (`BatchProof`): the headers, the messages, the shard
proofs. -/
def batch : Decoder Batch := do
  let headers ← vec shardHeader
  let messages ← vec batchMessage
  let proofs ← vec shardProof
  pure { preamble := { headers, messages }, proofs }

/-- Decode a batch proof; fails on trailing bytes. -/
def decodeBatch (bytes : ByteArray) : Option Batch := run batch bytes

/-- The batch proofs under stage-1 pinning the verifier reads. -/
abbrev PinnedBatch : Type :=
  PinnedBatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)

/-- A batch proof under stage-1 pinning: a batch proof (`batch`), then the
claimed values at `z₀` as a `Vec<Vec<Vec<Challenge>>>` (shard, active circuit,
column), which multi-stark writes after the shard proofs
(`BatchProof::to_bytes`). -/
def pinnedBatch : Decoder PinnedBatch := do
  let b ← batch
  let pinned ← vec (vec (vec ext3))
  pure { batch := b, pinned }

/-- Decode a batch proof under stage-1 pinning; fails on trailing bytes. -/
def decodeBatchPinned (bytes : ByteArray) : Option PinnedBatch := run pinnedBatch bytes

/-! ## Batch messages

The messages of a batch are part of the statement a batch proof is checked
against, as the claims are: the byte-level verifiers take them as an input and
compare them with the messages the proof carries. Their encoding is the one
they have inside a batch proof, a bincode `Vec<BatchMessage>`. -/

instance : DecidableEq (BatchMessage Goldilocks) := fun a b =>
  if h : a.args = b.args ∧ a.multiplicity = b.multiplicity then
    isTrue (by cases a; cases b; cases h.1; cases h.2; rfl)
  else isFalse fun e => h (by cases e; exact ⟨rfl, rfl⟩)

/-- Batch messages: a bincode `Vec<BatchMessage>`. -/
def messages : Decoder (Array (BatchMessage Goldilocks)) := vec batchMessage

/-- One batch message: its arguments as a bincode `Vec<Val>`, then its
multiplicity. -/
def encBatchMessage (m : BatchMessage Goldilocks) : List UInt8 :=
  encVec encFelt m.args ++ encFelt m.multiplicity

/-- Batch messages, as a bincode `Vec<BatchMessage>`. -/
def encMessages (ms : Array (BatchMessage Goldilocks)) : List UInt8 :=
  encVec encBatchMessage ms

/-- Decode batch messages; fails on trailing bytes. -/
def decodeMessages (bytes : ByteArray) : Option (Array (BatchMessage Goldilocks)) :=
  run messages bytes

/-- Encode batch messages. -/
def encodeMessages (ms : Array (BatchMessage Goldilocks)) : ByteArray :=
  ⟨(encMessages ms).toArray⟩

/-- The messages a batch proof carries, if it decodes. -/
def batchMessagesOf (proofBytes : ByteArray) : Option (Array (BatchMessage Goldilocks)) :=
  (decodeBatch proofBytes).map (·.preamble.messages)

/-- The messages a batch proof under stage-1 pinning carries, if it decodes. -/
def pinnedBatchMessagesOf (proofBytes : ByteArray) :
    Option (Array (BatchMessage Goldilocks)) :=
  (decodeBatchPinned proofBytes).map (·.batch.preamble.messages)

end Cryptix.CertiFRI.P3.Wire
