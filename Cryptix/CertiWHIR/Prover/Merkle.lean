import Cryptix.CertiWHIR.Wire
import Cryptix.CertiWHIR.Prover.Multilinear

/-!
# Pruned Binary `BLAKE2b-512` Merkle Tree (`CutTree` + Keyed `64 B` ZK Leaf Salts)

Pure-Lean (`Init`-only, zero `partial`, zero `while`) binary Merkle committer and
pruned multi-opening generator matching `Cryptix.CertiWHIR.Wire.readAndVerifyPrunedOpening`,
`Cryptix.CertiFRI.P3.prunedMmcs`, and Rust `whir-prover/src/merkle.rs` bit-for-bit:

* **Exact `CutTree` optimization (`cut ≥ 0`):** stores only levels `cut .. height`
  (default `cut = 4` for `height ≥ 6` → `16×` less Merkle RAM!) and recomputes
  touched `2^cut`-leaf groups on the fly during `openPruned`, emitting byte-identical
  roots and openings for every `0 ≤ cut ≤ height`.
* **Keyed `BLAKE2b-512` `64 B` leaf salts (`personal = "ix/v7zk/salt\0\0\0\0"`):**
  `deriveZkLeafSalt saltSeed numLeaves leafIdx` matches Rust `merkle.rs::derive_zk_leaf_salt`
  and hashes `payload || salt_64B` under `Blake2bDomain.whirZkLeaf`.
* **Column-major round-0 leaf encoding & `Ext5` round `≥ 1` leaf encoding** matching
  `Cryptix.CertiWHIR.decodeBaseColsLeaf` and `decodeExt5Leaf` bit-for-bit.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Prover

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR

/-! ## Keyed `BLAKE2b-512` `64 B` leaf salt derivation -/

/-- Default `CutTree` level cut (`2^4 = 16` leaves per group, matching Rust `DEFAULT_CUT_LEVEL`). -/
def defaultCutLevel : Nat := 4

/-- Exact 16-byte RFC 7693 `personal` tag `"ix/v7zk/salt\0\0\0\0"` matching Rust `merkle.rs`. -/
def zkSaltPersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f,
                 0x73, 0x61, 0x6c, 0x74, 0x00, 0x00, 0x00, 0x00]

/-- Precomputed keyed-BLAKE2b mid-state after compressing the 32-byte `saltSeed` block,
so each `(numLeaves, leafIdx)` salt derivation executes ONE single 128-byte compression. -/
structure SaltDeriver where
  /-- Keyed `BLAKE2b-512` state after compressing `saltSeed` (`t = 128, isLast = false`). -/
  keyedState : Digest64
  deriving DecidableEq, Inhabited

namespace SaltDeriver

/-- Initialize a `SaltDeriver` from a 32-byte `saltSeed` (keys of other lengths are first
normalized via `BLAKE2b-512` to 32 bytes; 32-byte keys are used directly so they match
Rust `derive_zk_leaf_salt` bit-for-bit!). -/
def init (saltSeed : ByteArray) : SaltDeriver :=
  let key32 :=
    if saltSeed.size == 32 then saltSeed
    else (Blake2b.hashWithPersonal zkSaltPersonal saltSeed).toBytes.extract 0 32
  let h0 := Blake2b.initState 64 32 zkSaltPersonal
  let keyBlock := Blake2b.bytesBlock key32 0
  let h1 := Blake2b.compress h0 keyBlock 128 0 false
  { keyedState := h1 }

/-- Derive the 64-byte `Digest64` salt for `(numLeaves, leafIdx)` via 1 compression call,
matching `Blake2b.hashKeyed saltSeed zkSaltPersonal (numLeaves_u64_le || leafIdx_u64_le)`. -/
@[inline] def deriveDigest (sd : SaltDeriver) (numLeaves leafIdx : Nat) : Digest64 :=
  Blake2b.compress sd.keyedState
    ⟨numLeaves.toUInt64, leafIdx.toUInt64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    144 0 true

/-- Derive the 64-byte leaf salt `ByteArray` for `(numLeaves, leafIdx)`. -/
@[inline] def deriveBytes (sd : SaltDeriver) (numLeaves leafIdx : Nat) : ByteArray :=
  pushDigest64 (ByteArray.emptyWithCapacity 64) (sd.deriveDigest numLeaves leafIdx)

end SaltDeriver

/-- Reference keyed `BLAKE2b-512` `64 B` leaf salt derivation matching Rust
`merkle.rs::derive_zk_leaf_salt` bit-for-bit. -/
def deriveZkLeafSalt (saltSeed : ByteArray) (numLeaves leafIdx : Nat) : ByteArray :=
  (SaltDeriver.init saltSeed).deriveBytes numLeaves leafIdx

/-! ## Leaf payload serializers & combiners -/

/-- Encode a round-0 base-column leaf `leafIdx` from column-major bit-reversed LDE
`ldeCols` (`[numCols][domainLen]`): column `c` lanes `0 .. 2^k - 1` contiguous (`8 B` LE each). -/
def encodeBaseLeafPayload (ldeCols : Array (Array Goldilocks)) (k leafIdx : Nat) : ByteArray :=
  let laneLen := 2 ^ k
  let numCols := ldeCols.size
  let baseRow := leafIdx * laneLen
  let rec pushCol (col : Array Goldilocks) (rem u : Nat) (acc : ByteArray) : ByteArray :=
    match rem with
    | 0 => acc
    | r + 1 => pushCol col r (u + 1) (col[baseRow + u]!.pushBytes acc)
  let rec go (rem c : Nat) (acc : ByteArray) : ByteArray :=
    match rem with
    | 0 => acc
    | r + 1 => go r (c + 1) (pushCol ldeCols[c]! laneLen 0 acc)
  go numCols 0 (ByteArray.emptyWithCapacity (numCols * laneLen * 8))

/-- Encode a round `≥ 1` `GoldilocksExt5` leaf `leafIdx` from bit-reversed LDE `ldeExt5`:
lanes `0 .. 2^k - 1` contiguous (`40 B` LE each). -/
def encodeExt5LeafPayload (ldeExt5 : Array GoldilocksExt5) (k leafIdx : Nat) : ByteArray :=
  let laneLen := 2 ^ k
  let baseRow := leafIdx * laneLen
  let rec go (rem u : Nat) (acc : ByteArray) : ByteArray :=
    match rem with
    | 0 => acc
    | r + 1 => go r (u + 1) (GoldilocksExt5.pushBytes acc ldeExt5[baseRow + u]!)
  go laneLen 0 (ByteArray.emptyWithCapacity (laneLen * 40))

/-- Extract the `2^k` combined transparent `GoldilocksExt5` lanes for round-0 leaf `leafIdx`
directly from column-major LDE `ldeCols` using precomputed `gammas = #[1, γ, ..., γ^(C-1)]`. -/
def combineBaseLeafFromLde (ldeCols : Array (Array Goldilocks)) (gammas : Array GoldilocksExt5)
    (k leafIdx : Nat) : Array GoldilocksExt5 :=
  let laneLen := 2 ^ k
  let numCols := gammas.size
  let baseRow := leafIdx * laneLen
  let rec sumCols (row : Nat) (rem c : Nat) (acc : GoldilocksExt5) : GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | r + 1 =>
      sumCols row r (c + 1) (acc.add (scaleBaseExt5 ldeCols[c]![row]! gammas[c]!))
  let rec go (rem u : Nat) (out : Array GoldilocksExt5) : Array GoldilocksExt5 :=
    match rem with
    | 0 => out
    | r + 1 =>
      go r (u + 1) (out.push (sumCols (baseRow + u) numCols 0 GoldilocksExt5.zero))
  go laneLen 0 (Array.emptyWithCapacity laneLen)

/-- Extract the `2^k` combined ZK `GoldilocksExt5` lanes for round-0 leaf `leafIdx`
directly from the combined `(C + 5)`-column LDE `ldeCols`:
`(∑_{c=0}^{C-1} γ^c · col_c[row]) + zookRho · Ext5(col_{C..C+4}[row])`. -/
def combineZkBaseLeafFromLde (ldeCols : Array (Array Goldilocks))
    (gammas : Array GoldilocksExt5) (zookRho : GoldilocksExt5) (k leafIdx : Nat) :
    Array GoldilocksExt5 :=
  let laneLen := 2 ^ k
  let numCols := gammas.size
  let baseRow := leafIdx * laneLen
  let rec sumCols (row : Nat) (rem c : Nat) (acc : GoldilocksExt5) : GoldilocksExt5 :=
    match rem with
    | 0 => acc
    | r + 1 =>
      sumCols row r (c + 1) (acc.add (scaleBaseExt5 ldeCols[c]![row]! gammas[c]!))
  let rec go (rem u : Nat) (out : Array GoldilocksExt5) : Array GoldilocksExt5 :=
    match rem with
    | 0 => out
    | r + 1 =>
      let row := baseRow + u
      let baseSum := sumCols row numCols 0 GoldilocksExt5.zero
      let maskVal : GoldilocksExt5 :=
        ⟨ldeCols[numCols]![row]!, ldeCols[numCols + 1]![row]!,
         ldeCols[numCols + 2]![row]!, ldeCols[numCols + 3]![row]!,
         ldeCols[numCols + 4]![row]!⟩
      go r (u + 1) (out.push (baseSum.add (zookRho.mul maskVal)))
  go laneLen 0 (Array.emptyWithCapacity laneLen)

/-- Extract the `2^k` `GoldilocksExt5` lanes for round `≥ 1` leaf `leafIdx` from `ldeExt5`. -/
def extractExt5LeafFromLde (ldeExt5 : Array GoldilocksExt5) (k leafIdx : Nat) :
    Array GoldilocksExt5 :=
  let laneLen := 2 ^ k
  let baseRow := leafIdx * laneLen
  ldeExt5.extract baseRow (baseRow + laneLen)

/-! ## Binary `BLAKE2b-512` `CutTree` Merkle committer & pruned opener -/

/-- Binary `BLAKE2b-512` Merkle tree storing levels `cut .. height` (`layers[0]` = level `cut`,
`layers[height - cut]` = `#[root]`). `cut = 0` stores the full tree; `cut > 0` implements the
`leanVM`-style `CutTree` memory optimization with byte-identical roots and openings. -/
structure MerkleTree where
  height : Nat
  numLeaves : Nat
  cut : Nat
  leafDomain : Blake2bDomain
  saltDeriver : Option SaltDeriver
  layers : Array (Array Digest64)
  deriving Inhabited

namespace MerkleTree

/-- Hash one leaf `leafIdx` (`payload` or `payload || salt_64B`) under precomputed `leafInit`. -/
@[inline] private def hashLeafWith (leafInit : Digest64) (saltDeriver : Option SaltDeriver)
    (numLeaves leafIdx : Nat) (payload : ByteArray) : Digest64 :=
  match saltDeriver with
  | none => Blake2b.hashWithInit leafInit payload
  | some sd =>
    let saltBytes := sd.deriveBytes numLeaves leafIdx
    Blake2b.hashWithInit leafInit (payload ++ saltBytes)

/-- Compress one layer of `2 * half` digests into `half` parent digests using `nodeInit`. -/
private def compressLayer (nodeInit : Digest64) (src : Array Digest64) : Array Digest64 :=
  let half := src.size / 2
  let rec go (rem i : Nat) (acc : Array Digest64) : Array Digest64 :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let p := Blake2b.hashPair64WithInit nodeInit src[2 * i]! src[2 * i + 1]!
      go r (i + 1) (acc.push p)
  go half 0 (Array.emptyWithCapacity half)

/-- Build a local subtree of height `cut` (storing levels `0 .. cut - 1`) for group `g`. -/
private def buildLocalSubtree (leafInit nodeInit : Digest64) (saltDeriver : Option SaltDeriver)
    (numLeaves cut g : Nat) (payloadAt : Nat → ByteArray) : Array (Array Digest64) :=
  let groupSize := 2 ^ cut
  let baseLeaf := g <<< cut
  let rec buildLeaves (rem i : Nat) (acc : Array Digest64) : Array Digest64 :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let leafIdx := baseLeaf + i
      let d := hashLeafWith leafInit saltDeriver numLeaves leafIdx (payloadAt leafIdx)
      buildLeaves r (i + 1) (acc.push d)
  let leaves := buildLeaves groupSize 0 (Array.emptyWithCapacity groupSize)
  let rec climb (rem : Nat) (cur : Array Digest64) (acc : Array (Array Digest64)) :
      Array (Array Digest64) :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let next := compressLayer nodeInit cur
      climb r next (acc.push next)
  -- Store levels `0 .. cut` (level `cut` has 1 element = subtree root).
  climb cut leaves (#[leaves])

/-- Build a binary `BLAKE2b-512` `MerkleTree` of height `height` (`2^height` leaves) with
explicit `cut` (`0 ≤ cut ≤ height`). -/
def buildWithCut (height cut : Nat) (leafDomain : Blake2bDomain)
    (saltSeed? : Option ByteArray) (payloadAt : Nat → ByteArray) : MerkleTree :=
  let effCut := if cut > height then height else cut
  let numLeaves := 2 ^ height
  let cutWidth := numLeaves >>> effCut
  let leafInit := leafDomain.initState
  let nodeInit := Blake2bDomain.whirNode.initState
  let saltDeriver := saltSeed?.map SaltDeriver.init
  let rec buildCutLayer (rem g : Nat) (acc : Array Digest64) : Array Digest64 :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let d :=
        if effCut == 0 then
          hashLeafWith leafInit saltDeriver numLeaves g (payloadAt g)
        else
          let sub := buildLocalSubtree leafInit nodeInit saltDeriver numLeaves effCut g payloadAt
          sub[effCut]![0]!
      buildCutLayer r (g + 1) (acc.push d)
  let cutLayer := buildCutLayer cutWidth 0 (Array.emptyWithCapacity cutWidth)
  let rec climbUpper (rem : Nat) (cur : Array Digest64) (acc : Array (Array Digest64)) :
      Array (Array Digest64) :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let next := compressLayer nodeInit cur
      climbUpper r next (acc.push next)
  let layers := climbUpper (height - effCut) cutLayer #[cutLayer]
  {
    height := height
    numLeaves := numLeaves
    cut := effCut
    leafDomain := leafDomain
    saltDeriver := saltDeriver
    layers := layers
  }

/-- Build a `CutTree` using `defaultCutLevel` (`4` when `height ≥ 6`, else `0`), matching
Rust `MerkleTree::build_cut`. -/
def buildCut (height : Nat) (leafDomain : Blake2bDomain) (saltSeed? : Option ByteArray)
    (payloadAt : Nat → ByteArray) : MerkleTree :=
  let cut := if height >= defaultCutLevel + 2 then defaultCutLevel else 0
  buildWithCut height cut leafDomain saltSeed? payloadAt

/-- Build a full tree (`cut = 0`), useful for testing `CutTree` byte-identity. -/
def buildFull (height : Nat) (leafDomain : Blake2bDomain) (saltSeed? : Option ByteArray)
    (payloadAt : Nat → ByteArray) : MerkleTree :=
  buildWithCut height 0 leafDomain saltSeed? payloadAt

/-- Root `Digest64` of the Merkle tree. -/
def root (t : MerkleTree) : Digest64 :=
  t.layers[t.height - t.cut]![0]!

/-- Look up a local subtree by group id `g` in a small sorted association array. -/
private def findLocalGroup (groups : Array (Nat × Array (Array Digest64))) (g : Nat) :
    Option (Array (Array Digest64)) :=
  let rec go (rem i : Nat) : Option (Array (Array Digest64)) :=
    match rem with
    | 0 => none
    | r + 1 =>
      let entry := groups[i]!
      if entry.1 == g then some entry.2 else go r (i + 1)
  go groups.size 0

/-- Build local subtrees strictly for the distinct groups `g = idx >>> cut` touched by
sorted ascending `uniqueIdx`. -/
private def buildTouchedGroups (t : MerkleTree) (uniqueIdx : List Nat)
    (payloadAt : Nat → ByteArray) : Array (Nat × Array (Array Digest64)) :=
  if t.cut == 0 then #[]
  else
    let leafInit := t.leafDomain.initState
    let nodeInit := Blake2bDomain.whirNode.initState
    let rec go (rem : List Nat) (lastG? : Option Nat)
        (acc : Array (Nat × Array (Array Digest64))) :
        Array (Nat × Array (Array Digest64)) :=
      match rem with
      | [] => acc
      | idx :: rest =>
        let g := idx >>> t.cut
        match lastG? with
        | some lg =>
          if lg == g then go rest lastG? acc
          else
            let sub := buildLocalSubtree leafInit nodeInit t.saltDeriver t.numLeaves t.cut g payloadAt
            go rest (some g) (acc.push (g, sub))
        | none =>
          let sub := buildLocalSubtree leafInit nodeInit t.saltDeriver t.numLeaves t.cut g payloadAt
          go rest (some g) (acc.push (g, sub))
    go uniqueIdx none #[]

/-- Retrieve the digest at `(level, idx)` from either stored upper layers (`level ≥ cut`)
or recomputed touched local groups (`level < cut`). -/
private def nodeAt (t : MerkleTree) (localGroups : Array (Nat × Array (Array Digest64)))
    (level idx : Nat) : Option Digest64 :=
  if level >= t.cut then
    some t.layers[level - t.cut]![idx]!
  else
    let groupSize := 2 ^ t.cut
    let width := groupSize >>> level
    let g := idx / width
    let off := idx % width
    match findLocalGroup localGroups g with
    | some sub => some sub[level]![off]!
    | none => none

/-- Walk one level of a strictly ascending frontier, collecting missing siblings in ascending
index order and returning `(parentsRev.reverse, updatedSibs)`. -/
private def collectLevelSiblings (t : MerkleTree)
    (localGroups : Array (Nat × Array (Array Digest64))) (level : Nat) :
    List Nat → List Nat → Array Digest64 → Option (List Nat × Array Digest64)
  | [], parentsRev, sibs => some (parentsRev.reverse, sibs)
  | [a], parentsRev, sibs => do
    let sib ← nodeAt t localGroups level (a ^^^ 1)
    some ((a / 2 :: parentsRev).reverse, sibs.push sib)
  | a :: b :: rest, parentsRev, sibs =>
    if a / 2 == b / 2 then
      collectLevelSiblings t localGroups level rest (a / 2 :: parentsRev) sibs
    else do
      let sib ← nodeAt t localGroups level (a ^^^ 1)
      collectLevelSiblings t localGroups level (b :: rest) (a / 2 :: parentsRev) (sibs.push sib)

/-- Collect all missing sibling digests bottom-up (`level = 0 .. height - 1`) for a
strictly ascending deduplicated `uniqueIdx` frontier. -/
private def collectAllSiblings (t : MerkleTree)
    (localGroups : Array (Nat × Array (Array Digest64))) (uniqueIdx : List Nat) :
    Option (Array Digest64) :=
  let rec go (rem level : Nat) (frontier : List Nat) (sibs : Array Digest64) :
      Option (Array Digest64) :=
    match rem with
    | 0 => some sibs
    | r + 1 => do
      let (parents, sibs') ← collectLevelSiblings t localGroups level frontier [] sibs
      go r (level + 1) parents sibs'
  go t.height 0 uniqueIdx #[]

/-- Generate a pruned binary `BLAKE2b-512` multi-opening serialized in **reverse verifier
read order** (`[sib_{M-1}, ..., sib_0, payload_{u-1}, salt_{u-1}, ..., payload_0, salt_0]`)
so `Cryptix.CertiWHIR.readAndVerifyPrunedOpening` consumes it from the back cursor.
Returns `(openingBytes, numSiblings)` and produces byte-identical output for any `cut`. -/
def openPruned (t : MerkleTree) (queries : Array Nat) (payloadAt : Nat → ByteArray) :
    Option (ByteArray × Nat) := do
  if queries.isEmpty || !(queries.all (· < t.numLeaves)) then
    none
  else
    let uniqueIdx := uniqueSortedIndices queries
    let localGroups := buildTouchedGroups t uniqueIdx payloadAt
    let sibs ← collectAllSiblings t localGroups uniqueIdx
    let rec pushSibsRev (rem : Nat) (acc : ByteArray) : ByteArray :=
      match rem with
      | 0 => acc
      | idx + 1 => pushSibsRev idx (pushDigest64 acc sibs[idx]!)
    let bs0 := pushSibsRev sibs.size (ByteArray.emptyWithCapacity (sibs.size * 64))
    let rec pushLeavesRev (rem : List Nat) (acc : ByteArray) : ByteArray :=
      match rem with
      | [] => acc
      | idx :: rest =>
        let acc1 := acc ++ payloadAt idx
        let acc2 :=
          match t.saltDeriver with
          | none => acc1
          | some sd => acc1 ++ sd.deriveBytes t.numLeaves idx
        pushLeavesRev rest acc2
    let bs := pushLeavesRev uniqueIdx.reverse bs0
    some (bs, sibs.size)

end MerkleTree

end Cryptix.CertiWHIR.Prover
