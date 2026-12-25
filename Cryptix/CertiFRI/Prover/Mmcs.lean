import Cryptix.CertiFRI.Proof
import Cryptix.Ntt.Goldilocks
import Cryptix.Merkle.Blake2b8Way
import Cryptix.CertiFRI.Prover.Transcript

/-!
# Protocol `v7` & `v7-zk` Prover MMCS Commitment & Opening

Flat `Array UInt64`-backed matrix containers (`BaseMatrix`, `Ext5Matrix`),
coset-LDE matrix builders (transparent & ZK degree-doubled blinded), and
8-way `BLAKE2b-512` MMCS commit/open drivers producing exact `PrunedPaths Digest64`
(`v7`) and `HidingMultiProof Salt64 (PrunedPaths Digest64)` (`v7-zk`) proofs
verified directly by `Cryptix.CertiFRI.P3.prunedMmcs` and
`Cryptix.CertiFRI.Stark.hidingMmcs`.
-/

namespace Cryptix.CertiFRI.Prover

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.Ntt.Goldilocks
open Cryptix.Merkle.Blake2b8Way

/-- Protocol `v7` operating mode: transparent (`v7`, unsalted) or hiding
(`v7-zk`, 64-byte keyed leaf salts & blinded trace/quotient extensions). -/
inductive V7Mode where
  | transparent
  | zk
  deriving DecidableEq, Repr, Inhabited

/-! ## Flat Row-Major Matrices (`Array UInt64`, `IxCC`-Ready) -/

/-- Row-major matrix of `2^logHeight` rows × `width` canonical Goldilocks words
stored in a single flat `Array UInt64` (`data[r * width + c]`). -/
structure BaseMatrix where
  logHeight : Nat
  width : Nat
  data : Array UInt64
  deriving DecidableEq

namespace BaseMatrix

@[inline] def height (m : BaseMatrix) : Nat := 1 <<< m.logHeight

@[inline] def dims (m : BaseMatrix) : Dimensions :=
  { width := m.width, logHeight := m.logHeight }

/-- Read entry `(r, c)` as raw canonical `UInt64`. -/
@[inline] def getU64 (m : BaseMatrix) (r c : Nat) : UInt64 :=
  m.data.getD (r * m.width + c) 0

/-- Extract row `r` as `Array Goldilocks`. -/
def getRow (m : BaseMatrix) (r : Nat) : Array Goldilocks :=
  let base := r * m.width
  go m.data base m.width 0 (Array.mkEmpty m.width)
where
  go (data : Array UInt64) (base : Nat) : Nat → Nat → Array Goldilocks → Array Goldilocks
    | 0, _, acc => acc
    | rem + 1, c, acc =>
      go data base rem (c + 1) (acc.push (toGoldilocks (data.getD (base + c) 0)))

/-- Serialize row `r` directly as `8 * width` little-endian bytes (zero intermediate
`Array Goldilocks` allocation). -/
def rowBytes (m : BaseMatrix) (r : Nat) : ByteArray :=
  let base := r * m.width
  go m.data base m.width 0 (ByteArray.emptyWithCapacity (8 * m.width))
where
  go (data : Array UInt64) (base : Nat) : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, c, acc =>
      go data base rem (c + 1) (pushU64LE acc (data.getD (base + c) 0))

/-- Convert to `RawByteMatrix` for `buildMerkleTree8Way`. -/
def toRawByteMatrix (m : BaseMatrix) : RawByteMatrix where
  width := m.width
  logHeight := m.logHeight
  rowByteLen := 8 * m.width
  rowBytes := m.rowBytes

/-- Build a `BaseMatrix` from column-major arrays `cols[c][r]` (`width` columns,
each of length `2^logHeight`). -/
def ofColumns (logHeight : Nat) (cols : Array (Array UInt64)) : BaseMatrix :=
  let width := cols.size
  let numRows := 1 <<< logHeight
  let out := Array.replicate (numRows * width) (0 : UInt64)
  let filled := colLoop cols numRows width width 0 out
  { logHeight, width, data := filled }
where
  rowLoop (col : Array UInt64) (width c : Nat) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, r, arr =>
      rowLoop col width c rem (r + 1) (arr.setIfInBounds (r * width + c) (col.getD r 0))
  colLoop (cols : Array (Array UInt64)) (numRows width : Nat) :
      Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, arr => arr
    | rem + 1, c, arr =>
      let col := cols.getD c #[]
      colLoop cols numRows width rem (c + 1) (rowLoop col width c numRows 0 arr)

/-- Build a `BaseMatrix` from nested row-major `Array (Array Goldilocks)`. -/
def ofRows (logHeight width : Nat) (rows : Array (Array Goldilocks)) : BaseMatrix :=
  let numRows := 1 <<< logHeight
  let data := outerLoop rows width numRows 0 (Array.mkEmpty (numRows * width))
  { logHeight, width, data }
where
  innerLoop (row : Array Goldilocks) : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, acc => acc
    | rem + 1, c, acc =>
      innerLoop row rem (c + 1) (acc.push (row.getD c Goldilocks.zero).val)
  outerLoop (rows : Array (Array Goldilocks)) (width : Nat) :
      Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, acc => acc
    | rem + 1, r, acc =>
      outerLoop rows width rem (r + 1) (innerLoop (rows.getD r #[]) width 0 acc)

/-- Compute a bit-reversed coset LDE `BaseMatrix` directly from column polynomial
coefficients `colCoeffs[c]` (each of degree `< 2^logDeg`) at target domain height
`2^(logDeg + logBlowup)`. -/
def ofCoeffsCosetLdeBitRev (colCoeffs : Array (Array UInt64)) (logTarget : Nat)
    (shift : UInt64 := COSET_SHIFT) : BaseMatrix :=
  let ldeCols := colCoeffs.map fun cs => cosetLdeFromCoeffsBitRev cs logTarget shift
  ofColumns logTarget ldeCols

end BaseMatrix

/-- Row-major matrix of `2^logHeight` rows × `width` `GoldilocksExt5` elements
stored in a single flat `Array UInt64` of length `2^logHeight * width * 5`. -/
structure Ext5Matrix where
  logHeight : Nat
  width : Nat
  data : Array UInt64
  deriving DecidableEq

namespace Ext5Matrix

@[inline] def height (m : Ext5Matrix) : Nat := 1 <<< m.logHeight

@[inline] def dims (m : Ext5Matrix) : Dimensions :=
  { width := m.width, logHeight := m.logHeight }

/-- Extract entry `(r, c)` as `GoldilocksExt5`. -/
@[inline] def getExt5 (m : Ext5Matrix) (r c : Nat) : GoldilocksExt5 :=
  (Ext5U64.getFlat m.data (r * m.width + c)).toExt5

/-- Extract row `r` as `Array GoldilocksExt5`. -/
def getRow (m : Ext5Matrix) (r : Nat) : Array GoldilocksExt5 :=
  let base := r * m.width
  go m.data base m.width 0 (Array.mkEmpty m.width)
where
  go (data : Array UInt64) (base : Nat) : Nat → Nat → Array GoldilocksExt5 → Array GoldilocksExt5
    | 0, _, acc => acc
    | rem + 1, c, acc =>
      go data base rem (c + 1) (acc.push (Ext5U64.getFlat data (base + c)).toExt5)

/-- Serialize row `r` directly as `40 * width` little-endian bytes. -/
def rowBytes (m : Ext5Matrix) (r : Nat) : ByteArray :=
  let baseWord := r * m.width * 5
  let numWords := m.width * 5
  go m.data baseWord numWords 0 (ByteArray.emptyWithCapacity (8 * numWords))
where
  go (data : Array UInt64) (baseWord : Nat) : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | rem + 1, k, acc =>
      go data baseWord rem (k + 1) (pushU64LE acc (data.getD (baseWord + k) 0))

/-- Convert to `RawByteMatrix` for `buildMerkleTree8Way`. -/
def toRawByteMatrix (m : Ext5Matrix) : RawByteMatrix where
  width := m.width
  logHeight := m.logHeight
  rowByteLen := 40 * m.width
  rowBytes := m.rowBytes

/-- Reshape a flat `Array GoldilocksExt5` of length `2^logHeight * width` into an
`Ext5Matrix` of `2^logHeight` rows × `width` columns (used for multi-arity FRI
commit-phase folding rounds where `width = 2^logArity`). -/
def ofFlatExt5 (logHeight width : Nat) (evals : Array GoldilocksExt5) : Ext5Matrix :=
  { logHeight, width, data := Ext5U64.packExt5Array evals }

end Ext5Matrix

/-! ## Prover Data & Commit / Open Operations (`v7` & `v7-zk`) -/

/-- Prover commitment state for a batch of base-field matrices. -/
structure BaseProverData where
  mode : V7Mode
  matrices : Array BaseMatrix
  tree : MerkleTree8Way

/-- Prover commitment state for a batch of `GoldilocksExt5` matrices (FRI commit rounds). -/
structure Ext5ProverData where
  mode : V7Mode
  matrices : Array Ext5Matrix
  tree : MerkleTree8Way

/-- Commit a batch of base-field matrices in transparent `v7` mode using 8-way `BLAKE2b-512`. -/
def commitBaseTransparent (matrices : Array BaseMatrix) : Digest64 × BaseProverData :=
  let raw := matrices.map BaseMatrix.toRawByteMatrix
  let tree := buildMerkleTree8Way .v7MerkleLeaf .v7MerkleCompress none raw
  (tree.root, { mode := .transparent, matrices, tree })

/-- Commit a batch of base-field matrices in hiding `v7-zk` mode (`64 B` keyed
leaf salts derived from `saltSeed32`) using 8-way `BLAKE2b-512`. -/
def commitBaseZk (matrices : Array BaseMatrix) (saltSeed32 : ByteArray) :
    Digest64 × BaseProverData :=
  let raw := matrices.map BaseMatrix.toRawByteMatrix
  let tree := buildMerkleTree8Way .v7ZkMerkleLeaf .v7ZkMerkleCompress (some saltSeed32) raw
  (tree.root, { mode := .zk, matrices, tree })

/-- Commit a batch of `GoldilocksExt5` matrices in transparent `v7` mode. -/
def commitExt5Transparent (matrices : Array Ext5Matrix) : Digest64 × Ext5ProverData :=
  let raw := matrices.map Ext5Matrix.toRawByteMatrix
  let tree := buildMerkleTree8Way .v7MerkleLeaf .v7MerkleCompress none raw
  (tree.root, { mode := .transparent, matrices, tree })

/-- Commit a batch of `GoldilocksExt5` matrices in hiding `v7-zk` mode (`64 B` salts). -/
def commitExt5Zk (matrices : Array Ext5Matrix) (saltSeed32 : ByteArray) :
    Digest64 × Ext5ProverData :=
  let raw := matrices.map Ext5Matrix.toRawByteMatrix
  let tree := buildMerkleTree8Way .v7ZkMerkleLeaf .v7ZkMerkleCompress (some saltSeed32) raw
  (tree.root, { mode := .zk, matrices, tree })

/-- Extract opened rows `openedValues[q][m]` for query `q` at `indices[q]` shifted
to matrix `m`'s height. -/
def BaseProverData.openedRowsAt (data : BaseProverData) (indices : Array Nat) :
    Array (Array (Array Goldilocks)) :=
  let top := data.tree.topLogHeight
  indices.map fun idx =>
    data.matrices.map fun m => m.getRow (idx >>> (top - m.logHeight))

/-- Extract opened `GoldilocksExt5` rows `openedValues[q][m]` for query `q`. -/
def Ext5ProverData.openedRowsAt (data : Ext5ProverData) (indices : Array Nat) :
    Array (Array (Array GoldilocksExt5)) :=
  let top := data.tree.topLogHeight
  indices.map fun idx =>
    data.matrices.map fun m => m.getRow (idx >>> (top - m.logHeight))

/-- Open a transparent `v7` base-field batch at `indices` (emitting a
`BatchOpening` verified directly by `v7InputMmcs.verifyMultiBatch`). -/
def openBaseTransparent (data : BaseProverData) (indices : Array Nat) :
    BatchOpening Goldilocks (PrunedPaths Digest64) :=
  { openedValues := data.openedRowsAt indices
    openingProof := data.tree.openMultiPruned indices }

/-- Open a hiding `v7-zk` base-field batch at `indices` (emitting a
`BatchOpening` verified directly by `v7ZkInputMmcs.verifyMultiBatch`). -/
def openBaseZk (data : BaseProverData) (indices : Array Nat) :
    BatchOpening Goldilocks (HidingMultiProof Salt64 (PrunedPaths Digest64)) :=
  { openedValues := data.openedRowsAt indices
    openingProof := data.tree.openMultiHiding indices }

/-- Open a transparent `v7` `GoldilocksExt5` batch at `indices`. -/
def openExt5Transparent (data : Ext5ProverData) (indices : Array Nat) :
    Array (Array (Array GoldilocksExt5)) × PrunedPaths Digest64 :=
  (data.openedRowsAt indices, data.tree.openMultiPruned indices)

/-- Open a hiding `v7-zk` `GoldilocksExt5` batch at `indices`. -/
def openExt5Zk (data : Ext5ProverData) (indices : Array Nat) :
    Array (Array (Array GoldilocksExt5)) × HidingMultiProof Salt64 (PrunedPaths Digest64) :=
  (data.openedRowsAt indices, data.tree.openMultiHiding indices)

/-! ## Committed Polynomial Batches (Trace Interpolation + Coset LDE + MMCS) -/

/-- A committed matrix together with its natural-order base-field column
polynomial coefficients `colCoeffs[col]` (each of length `2^logPolyDeg`). -/
structure PolyMatrix where
  /-- Log degree bound of each column polynomial (`deg < 2^logDegree`). -/
  logDegree : Nat
  /-- Column polynomial coefficients (`width` arrays, each length `≤ 2^logDegree`). -/
  colCoeffs : Array (Array UInt64)
  /-- Bit-reversed coset LDE matrix of height `2^(logDegree + logBlowup)`. -/
  lde : BaseMatrix

/-- A committed batch of polynomial matrices (`PolyMatrix`) with its MMCS prover data. -/
structure CommittedPolyBatch where
  root : Digest64
  polys : Array PolyMatrix
  proverData : BaseProverData

/-- Commit a transparent `v7` batch of trace matrices, where each trace is given
as column-major subgroup evaluations `traceCols[col][r] = P_col(ω_k^r)` of length `2^k`. -/
def commitTraceBatchTransparent (logBlowup : Nat)
    (traces : Array (Nat × Array (Array UInt64))) : CommittedPolyBatch :=
  let polys : Array PolyMatrix := traces.map fun (logDeg, cols) =>
    let coeffs := cols.map fun col => inttInPlace col logDeg
    let lde := BaseMatrix.ofCoeffsCosetLdeBitRev coeffs (logDeg + logBlowup)
    { logDegree := logDeg, colCoeffs := coeffs, lde }
  let (root, proverData) := commitBaseTransparent (polys.map (·.lde))
  { root, polys, proverData }

/-- Commit a transparent `v7` batch directly from column polynomial coefficients
`(logDeg, colCoeffs)`. -/
def commitCoeffsBatchTransparent (logBlowup : Nat)
    (specs : Array (Nat × Array (Array UInt64))) : CommittedPolyBatch :=
  let polys : Array PolyMatrix := specs.map fun (logDeg, coeffs) =>
    let lde := BaseMatrix.ofCoeffsCosetLdeBitRev coeffs (logDeg + logBlowup)
    { logDegree := logDeg, colCoeffs := coeffs, lde }
  let (root, proverData) := commitBaseTransparent (polys.map (·.lde))
  { root, polys, proverData }

/-- Commit a hiding `v7-zk` batch of trace matrices with degree-doubling blinding
`T(X) = P(X) + (X^N - 1) · B(X)` (so each committed polynomial has `logDegree = k + 1`
and height `2^(k + 1 + logBlowup)`, matching `Stark.openingClaimsZk`) and `64 B`
keyed leaf salts drawn from `rng`. -/
def commitTraceBatchZk (logBlowup : Nat) (rng : Csprng)
    (traces : Array (Nat × Array (Array UInt64))) : Csprng × CommittedPolyBatch :=
  let (rng1, polys) := blindAll logBlowup traces traces.size 0 rng (Array.mkEmpty traces.size)
  let (rng2, saltSeed) := rng1.nextSeed32
  let (root, proverData) := commitBaseZk (polys.map (·.lde)) saltSeed
  (rng2, { root, polys, proverData })
where
  blindCols (logDeg : Nat) (cols : Array (Array UInt64)) :
      Nat → Nat → Csprng → Array (Array UInt64) → Csprng × Array (Array UInt64)
    | 0, _, r, acc => (r, acc)
    | rem + 1, c, r, acc =>
      let coeffs := inttInPlace (cols.getD c #[]) logDeg
      let (r', b) := r.nextGoldilocksArray (1 <<< logDeg)
      let blinded := blindPolyCoeffs coeffs b logDeg
      blindCols logDeg cols rem (c + 1) r' (acc.push blinded)
  blindAll (logBlowup : Nat) (traces : Array (Nat × Array (Array UInt64))) :
      Nat → Nat → Csprng → Array PolyMatrix → Csprng × Array PolyMatrix
    | 0, _, r, acc => (r, acc)
    | rem + 1, idx, r, acc =>
      let (logDeg, cols) := traces.getD idx (0, #[])
      let (r', blindedCoeffs) := blindCols logDeg cols cols.size 0 r (Array.mkEmpty cols.size)
      let zkLogDeg := logDeg + 1
      let lde := BaseMatrix.ofCoeffsCosetLdeBitRev blindedCoeffs (zkLogDeg + logBlowup)
      blindAll logBlowup traces rem (idx + 1) r'
        (acc.push { logDegree := zkLogDeg, colCoeffs := blindedCoeffs, lde })

/-- Commit a hiding `v7-zk` batch directly from pre-built column coefficients
`(logDeg, colCoeffs)` (e.g., already-blinded quotient chunks, randomizer
columns, or unblinded preprocessed traces at `logDeg = k + 1`) with `64 B`
salts derived from `saltSeed32`. -/
def commitCoeffsBatchZk (logBlowup : Nat) (saltSeed32 : ByteArray)
    (specs : Array (Nat × Array (Array UInt64))) : CommittedPolyBatch :=
  let polys : Array PolyMatrix := specs.map fun (logDeg, coeffs) =>
    let lde := BaseMatrix.ofCoeffsCosetLdeBitRev coeffs (logDeg + logBlowup)
    { logDegree := logDeg, colCoeffs := coeffs, lde }
  let (root, proverData) := commitBaseZk (polys.map (·.lde)) saltSeed32
  { root, polys, proverData }

/-- Evaluate every column of `pm` at an out-of-domain point `z : GoldilocksExt5`. -/
def PolyMatrix.evalAt (pm : PolyMatrix) (z : GoldilocksExt5) : Array GoldilocksExt5 :=
  pm.colCoeffs.map fun cs => evalBasePolyAtExt5 cs z

instance : Inhabited BaseMatrix :=
  ⟨{ logHeight := 0, width := 0, data := #[] }⟩

instance : Inhabited Ext5Matrix :=
  ⟨{ logHeight := 0, width := 0, data := #[] }⟩

instance : Inhabited MerkleTree8Way :=
  ⟨{ dims := #[], topLogHeight := 0, leafDomain := .v7MerkleLeaf,
     compressDomain := .v7MerkleCompress, saltSeed := none, layers := #[], root := default }⟩

instance : Inhabited BaseProverData :=
  ⟨{ mode := .transparent, matrices := #[], tree := default }⟩

instance : Inhabited Ext5ProverData :=
  ⟨{ mode := .transparent, matrices := #[], tree := default }⟩

instance : Inhabited PolyMatrix :=
  ⟨{ logDegree := 0, colCoeffs := #[], lde := default }⟩

instance : Inhabited CommittedPolyBatch :=
  ⟨{ root := default, polys := #[], proverData := default }⟩

end Cryptix.CertiFRI.Prover
