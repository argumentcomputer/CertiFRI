import Cryptix.CertiFRI.P3.Pruned
import Cryptix.CertiWHIR.Params
import Cryptix.CertiWHIR.Sumcheck

/-!
# Two-Cursor Wire Framing and Pruned Binary `BLAKE2b-512` Merkle Openings

Implements the `Ix 0.6.0` exact-match header prefix check and two-cursor proof
reader inspired by `leanVM/crates/verifier/src/transcript.rs`:

* Header (4 bytes): `[0xF9, 0x04, 0x00, 0x06]` (transparent `v7-whir-128`) or
  `[0xF9, 0x05, 0x00, 0x06]` (hiding `v7-whir-128-zk`). Any mismatching version
  or mode byte fails closed with `none`.
* Body (`bytes[4..]`):
  - `front` advances left-to-right across absorbed transcript data (roots,
    masked sum claim, OOD evals, sumcheck round `(c_0, c_2)`, PoW nonces,
    residual polynomial coefficients).
  - `back` retreats right-to-left across unabsorbed pruned Merkle openings
    (for each opening: ascending unique query indices reading `salt` if ZK then
    `payload`, forming leaf bytes `payload || salt`, followed by bottom-up
    missing sibling digests ascending).
  - `finish` enforces `front == back` (zero unread or trailing bytes).
* Every pruned Merkle opening is restored and verified via `Cryptix.CertiFRI.P3.prunedMmcs`,
  inheriting `Cryptix.CertiFRI.P3.prunedMmcs_accepts` and `Cryptix.CertiFRI.Merkle.verifyOpenings_binding`.
-/

namespace Cryptix.CertiWHIR

open Cryptix.CertiFRI
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7

/-- Two-cursor slice over the proof body (`front ≤ back ≤ bytes.size`). -/
structure TwoCursor where
  bytes : ByteArray
  front : Nat
  back : Nat
  deriving DecidableEq

namespace TwoCursor

/-- Read an exact `UInt64` little-endian from `bytes` at `off` (caller ensures bounds). -/
def getU64LE (bytes : ByteArray) (off : Nat) : UInt64 :=
  LittleEndian.word64 bytes off

/-- Parse the 4-byte `Ix 0.6.0` header prefix and return `(mode, bodyCursor)`.
Fails closed on short input, wrong magic byte, wrong mode byte, or wrong
protocol version (e.g., `[0x01, 0x00]`). -/
def init (bytes : ByteArray) : Option (WhirMode × TwoCursor) :=
  if bytes.size < 4 then
    none
  else if bytes[0]! != 0xF9 || bytes[2]! != 0x00 || bytes[3]! != 0x06 then
    none
  else if bytes[1]! == 0x04 then
    some (.transparent, { bytes := bytes, front := 4, back := bytes.size })
  else if bytes[1]! == 0x05 then
    some (.zk, { bytes := bytes, front := 4, back := bytes.size })
  else
    none

/-- Number of unread bytes between `front` and `back`. -/
def remaining (c : TwoCursor) : Nat :=
  if c.front <= c.back then c.back - c.front else 0

/-- Enforce exact cursor meeting (`front == back`, zero trailing bytes). -/
def finish (c : TwoCursor) : Bool :=
  c.front == c.back

/-- Read `n` bytes from the front cursor. -/
def readFrontBytes (c : TwoCursor) (n : Nat) : Option (TwoCursor × ByteArray) :=
  if c.front + n <= c.back && c.back <= c.bytes.size then
    some ({ c with front := c.front + n }, c.bytes.extract c.front (c.front + n))
  else
    none

/-- Read `n` bytes from the back cursor (retreating `back` by `n`). -/
def readBackBytes (c : TwoCursor) (n : Nat) : Option (TwoCursor × ByteArray) :=
  if c.front + n <= c.back && c.back <= c.bytes.size then
    let start := c.back - n
    some ({ c with back := start }, c.bytes.extract start c.back)
  else
    none

/-- Read a raw little-endian `UInt64` from the front cursor. -/
def readFrontU64 (c : TwoCursor) : Option (TwoCursor × UInt64) :=
  if c.front + 8 <= c.back && c.back <= c.bytes.size then
    some ({ c with front := c.front + 8 }, getU64LE c.bytes c.front)
  else
    none

/-- Read a canonical `Goldilocks` element (`< p`) from the front cursor. -/
def readFrontBase (c : TwoCursor) : Option (TwoCursor × Goldilocks) := do
  let (c', w) ← c.readFrontU64
  let x ← Goldilocks.ofCanonical? w
  some (c', x)

/-- Read a canonical `GoldilocksExt5` element (40 B LE, every limb `< p`) from the front cursor. -/
def readFrontExt5 (c : TwoCursor) : Option (TwoCursor × GoldilocksExt5) := do
  if c.front + 40 <= c.back && c.back <= c.bytes.size then
    let x ← GoldilocksExt5.ofBytesAt? c.bytes c.front
    some ({ c with front := c.front + 40 }, x)
  else
    none

/-- Read a 64-byte `Digest64` (8 little-endian `UInt64` words) from the front cursor. -/
def readFrontDigest64 (c : TwoCursor) : Option (TwoCursor × Digest64) := do
  let (c', bs) ← c.readFrontBytes 64
  let d ← Digest64.ofBytes? bs
  some (c', d)

/-- Read a 64-byte `Digest64` from the back cursor. -/
def readBackDigest64 (c : TwoCursor) : Option (TwoCursor × Digest64) := do
  let (c', bs) ← c.readBackBytes 64
  let d ← Digest64.ofBytes? bs
  some (c', d)

end TwoCursor

/-! ## Leaf payload decoders -/

/-- Decode `numCols × leafLen` canonical `Goldilocks` elements from a round-0 leaf
payload (column-major: `col 0 lane 0..leafLen-1, col 1 lane 0..leafLen-1, ...`). -/
def decodeBaseColsLeaf (payload : ByteArray) (numCols leafLen : Nat) :
    Option (Array (Array Goldilocks)) := do
  if payload.size != numCols * leafLen * 8 then
    none
  else
    let mut cols := Array.mkEmpty numCols
    let mut off := 0
    for _ in [0:numCols] do
      let mut col := Array.mkEmpty leafLen
      for _ in [0:leafLen] do
        match Goldilocks.ofCanonical? (TwoCursor.getU64LE payload off) with
        | some x =>
          col := col.push x
          off := off + 8
        | none => failure
      cols := cols.push col
    some cols

/-- Decode `leafLen` canonical `GoldilocksExt5` elements from a round `≥ 1` (or ZK mask) leaf. -/
def decodeExt5Leaf (payload : ByteArray) (leafLen : Nat) :
    Option (Array GoldilocksExt5) := do
  if payload.size != leafLen * 40 then
    none
  else
    let mut vals := Array.mkEmpty leafLen
    let mut off := 0
    for _ in [0:leafLen] do
      match GoldilocksExt5.ofBytesAt? payload off with
      | some x =>
        vals := vals.push x
        off := off + 40
      | none => failure
    some vals

/-! ## Pruned binary `BLAKE2b-512` Merkle opening via `Cryptix.CertiFRI.P3.Pruned` -/

/-- Oracle-parameterized binary Merkle hasher operating directly on serialized
leaf `ByteArray`s (`payload` or `payload || salt_64B`) and `whirNode` 2-to-1 compression. -/
def whirMerkleHasherWith (H : WhirHashOracle) (leafDomain : Blake2bDomain) :
    MerkleHasher ByteArray Digest64 where
  hashRows rows := H.hashBytes leafDomain (rows.getD 0 ByteArray.empty)
  compress left right := H.compressPair .whirNode left right

/-- Pure-`Cryptix.CertiFRI` `BLAKE2b-512` Merkle hasher operating directly on serialized
leaf `ByteArray`s (`payload` or `payload || salt_64B`) and `whirNode` 2-to-1 compression. -/
def whirMerkleHasher (leafDomain : Blake2bDomain) : MerkleHasher ByteArray Digest64 :=
  whirMerkleHasherWith blake2bWhirOracle leafDomain

/-- One level of missing-sibling counting for a strictly ascending frontier. -/
def countMissingLevel : List Nat → Nat × List Nat
  | [] => (0, [])
  | [a] => (1, [a / 2])
  | a :: b :: rest =>
    if a / 2 = b / 2 then
      let (m, ps) := countMissingLevel rest
      (m, a / 2 :: ps)
    else
      let (m, ps) := countMissingLevel (b :: rest)
      (m + 1, a / 2 :: ps)

/-- Exact number of missing sibling digests needed by a pruned binary Merkle
multi-opening of height `height` over sorted deduplicated indices `frontier`. -/
def countMissingSiblings : Nat → List Nat → Nat
  | 0, _ => 0
  | h + 1, frontier =>
    let (m, parents) := countMissingLevel frontier
    m + countMissingSiblings h parents

/-- Deduplicate and sort query indices in strictly ascending order. -/
def uniqueSortedIndices (queries : Array Nat) : List Nat :=
  (queries.toList.mergeSort (· ≤ ·)).eraseReps

/-- Look up a byte entry by node index in an association list. -/
def lookupBytes (entries : List (Nat × ByteArray)) (idx : Nat) : Option ByteArray :=
  match entries with
  | [] => none
  | (k, v) :: rest => if k == idx then some v else lookupBytes rest idx

/-- Oracle-parameterized version of `readAndVerifyPrunedOpening`. -/
def readAndVerifyPrunedOpeningWith (H : WhirHashOracle) (c : TwoCursor) (root : Digest64)
    (logLeaves : Nat) (queries : Array Nat) (payloadBytes saltBytes : Nat)
    (leafDomain : Blake2bDomain) :
    Option (TwoCursor × Array ByteArray) := do
  if queries.isEmpty then
    none
  else
    let numLeaves := 2 ^ logLeaves
    if !(queries.all (· < numLeaves)) then
      none
    else
      let uniqueIdx := uniqueSortedIndices queries
      let mut cur := c
      let mut leafEntries : List (Nat × ByteArray) := []
      let mut payloadEntries : List (Nat × ByteArray) := []
      for idx in uniqueIdx do
        let salt ←
          if saltBytes > 0 then
            let (c', s) ← cur.readBackBytes saltBytes
            cur := c'
            some s
          else
            some ByteArray.empty
        let (c', payload) ← cur.readBackBytes payloadBytes
        cur := c'
        leafEntries := (idx, payload ++ salt) :: leafEntries
        payloadEntries := (idx, payload) :: payloadEntries
      let numSibs := countMissingSiblings logLeaves uniqueIdx
      let mut siblings := Array.mkEmpty numSibs
      for _ in [0:numSibs] do
        let (c', sib) ← cur.readBackDigest64
        cur := c'
        siblings := siblings.push sib
      let mut openedRows : Array (Array (Array ByteArray)) := Array.mkEmpty queries.size
      let mut queryPayloads : Array ByteArray := Array.mkEmpty queries.size
      for q in queries do
        let leafBytes ← lookupBytes leafEntries q
        let payload ← lookupBytes payloadEntries q
        openedRows := openedRows.push #[#[leafBytes]]
        queryPayloads := queryPayloads.push payload
      let dims : Array Dimensions := #[{ width := 1, logHeight := logLeaves }]
      let hasher := whirMerkleHasherWith H leafDomain
      if (prunedMmcs hasher).verifyMultiBatch root dims queries openedRows ⟨siblings⟩ then
        some (cur, queryPayloads)
      else
        none

/-- Read a pruned binary `BLAKE2b-512` Merkle multi-opening from the back cursor
and verify it against `root` through `Cryptix.CertiFRI.P3.prunedMmcs`.

Back-cursor read order (matches `leanVM`):
1. For each unique queried index in ascending order:
   - if `saltBytes > 0`, read `salt` (`saltBytes` bytes) from back cursor;
   - read `payload` (`payloadBytes` bytes) from back cursor;
   - form leaf preimage `payload || salt`.
2. Read `countMissingSiblings logLeaves uniqueIdx` sibling digests (`64 B` each)
   from back cursor (bottom level up, ascending node index).

Returns `(updatedCursor, payloadsInQueryOrder)` on acceptance. -/
def readAndVerifyPrunedOpening (c : TwoCursor) (root : Digest64) (logLeaves : Nat)
    (queries : Array Nat) (payloadBytes saltBytes : Nat) (leafDomain : Blake2bDomain) :
    Option (TwoCursor × Array ByteArray) :=
  readAndVerifyPrunedOpeningWith blake2bWhirOracle c root logLeaves queries payloadBytes
    saltBytes leafDomain

end Cryptix.CertiWHIR
