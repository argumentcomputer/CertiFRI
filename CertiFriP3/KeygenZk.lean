import CertiFriP3.FixedKeygen
import CertiFriP3.VerifyBytesZk

/-!
# The commitment of a hiding key to its fixed traces

A hiding (`v6-zk`) key commits to the fixed (preprocessed) traces of its circuits by the root of
one salted Merkle tree, as every hiding commitment is made, but with public data only: the fixed
traces are not blinded and the salts are a public function of the leaf. This file computes that
root from the fixed traces, as multi-stark's `commit_preprocessed_streaming` does
(`multi-stark/src/p3_adapter/spill_zk.rs`, `zk.rs`).

## The tree

* **Rows.** A fixed trace of `2 ^ k` rows is read as the values of its columns on the subgroup of
  order `2 ^ k`. Each column is interpolated (degree below `2 ^ k`) and evaluated, without random
  rows, on the coset `s · ⟨g'⟩` of `2 ^ (k + 1 + logBlowup)` points (`compute_preprocessed_lde`:
  `coset_lde_batch` with `log_blowup + 1`), row `j` holding the values at
  `s · g' ^ reverseBitsLen j (k + 1 + logBlowup)`: twice the height of the trace, as the verifier
  of a hiding proof reads every committed matrix. Since the trace is not blinded, the committed
  column is the low-degree extension of an interpolant of degree below `2 ^ k`.
* **Salts.** The salted tree of `hidingMmcs` opens one virtual matrix of width one per height group,
  after the real matrices: a leaf of the group of `2 ^ h` rows hashes the rows of the real
  matrices of that height, in batch order, followed by one 16-byte salt. For the fixed traces the
  salt of row `j` of the group of `2 ^ h` rows is
  `derive_leaf_salt(preprocessed_salt_seed(), 2 ^ h, j)`, with
  `preprocessed_salt_seed() = blake3::derive_key("multi-stark/v6-zk/preprocessed-salt",
  b"preprocessed")` and `derive_leaf_salt(seed, height, row)` the first sixteen bytes of
  `blake3::keyed_hash(seed, height_u64_le ‖ row_u64_le)`. These are computed here exactly
  (`Blake3.deriveKey`, `Blake3.keyedHash`): the first sixteen bytes of a digest are its words
  `w0 … w3`, least significant byte first, which is the byte layout of `DomainSep.Salt16`.
* **Hashes.** The leaf of a row with its salt is hashed as `saltedEntriesBytes` in the leaf domain
  of the batch separation `.v6ZkBatch` (`zkBaseHasherOf`), two digests in its compression domain,
  with the tree layout of `FixedKeygen.root` (cap height `0`).

## Contents

* `preprocessedSaltSeed`, `deriveLeafSalt`, `preprocessedSalt h j`: the public salts.
* `fixedMatrixZk`, `fixedMatsZk`, `saltMatsZk`, `fixedTreeZk`: the matrices of the salted tree.
* `fixedRootZkWith G sys T`, `fixedRootZk sys T`: its root under the keyed BLAKE3 evaluations `G`,
  and under keyed BLAKE3 (`keyedBlake3`).
* `zkKeyWith k₀ d`, `keygenZk k₀ sys T`: the hiding key template `k₀` with the commitment `d`, and
  with the commitment to `T`.

The low-degree extensions are those of `FixedKeygen.fixedMatrix`: `O(N log N)` field operations per
column of `N` committed rows.
-/

namespace CertiFri.P3.KeygenZk

open CertiFri.Stark CertiFri.Merkle CertiFri.P3.Wire CertiFri.P3.FixedKeygen

/-! ## The public salts -/

/-- The context string of the salt seed of the fixed-trace commitments of `v6-zk`
(`PREPROCESSED_SALT_CONTEXT`). -/
def preprocessedSaltContext : String := "multi-stark/v6-zk/preprocessed-salt"

/-- **The salt seed of the fixed-trace commitments**: `blake3::derive_key` of the bytes
`preprocessed` in the context `multi-stark/v6-zk/preprocessed-salt` (`preprocessed_salt_seed`). -/
def preprocessedSaltSeed : Digest :=
  Blake3.deriveKey preprocessedSaltContext "preprocessed".toUTF8

/-- The eight bytes of `n` modulo `2 ^ 64`, least significant first (`u64::to_le_bytes`). -/
def u64Bytes (n : Nat) : ByteArray := ⟨(encU64 n).toArray⟩

/-- **The salt of a leaf** (`derive_leaf_salt`): the first sixteen bytes of the keyed BLAKE3 hash
under `seed` of the height of the group (its number of rows) and the index of the row, each as a
little-endian `u64`. -/
def deriveLeafSalt (seed : Digest) (height row : Nat) : DomainSep.Salt16 :=
  let d := Blake3.keyedHash seed (u64Bytes height ++ u64Bytes row)
  ⟨d.w0, d.w1, d.w2, d.w3⟩

/-- **The salt of row `j` of the height group of `2 ^ h` rows** of a fixed-trace commitment. -/
def preprocessedSalt (h j : Nat) : DomainSep.Salt16 :=
  deriveLeafSalt preprocessedSaltSeed (2 ^ h) j

/-! ## The salted tree of the fixed traces -/

/-- The low-degree extension of the fixed trace of circuit `ci` at twice its height, for a blowup
of `2 ^ lb` and `width` columns, entries as the real entries of a salted row: the rows of
`FixedKeygen.fixedMatrix` at blowup `2 ^ (lb + 1)` (the radix-2 coset transform). -/
def fixedMatrixZk (lb : Nat) (T : FixedTrace Goldilocks) (ci width : Nat) :
    RowsMatrix (Goldilocks ⊕ DomainSep.Salt16) :=
  let m := fixedMatrix (lb + 1) T ci width
  { logHeight := fixedLog T ci + 1 + lb
    width := width
    row := fun j => (m.row j).map .inl }

/-- The real matrices of the fixed batch, in the order of the circuits that have a position under
the commitment. -/
def fixedMatsZk {D : Type} (sys : System Goldilocks D) (T : FixedTrace Goldilocks) :
    List (RowsMatrix (Goldilocks ⊕ DomainSep.Salt16)) :=
  (List.range sys.circuits.size).filterMap fun ci =>
    if (sys.preprocessedIndices.getD ci none).isNone then none
    else
      some (fixedMatrixZk sys.fri.logBlowup T ci (sys.circuits.getD ci default).preprocessedWidth)

/-- The salt matrices of the salted tree over matrices of dimensions `dims`: one matrix of width one
per height group, tallest first, whose row `j` in the group of `2 ^ h` rows is
`preprocessedSalt h j`. -/
def saltMatsZk (dims : List Dimensions) : List (RowsMatrix (Goldilocks ⊕ DomainSep.Salt16)) :=
  (saltGroups dims).map fun h =>
    { logHeight := h, width := 1, row := fun j => #[.inr (preprocessedSalt h j)] }

/-- **The matrices of the salted tree of the fixed traces**: the real matrices, then the salt
matrices of their height groups. -/
def fixedTreeZk {D : Type} (sys : System Goldilocks D) (T : FixedTrace Goldilocks) :
    List (RowsMatrix (Goldilocks ⊕ DomainSep.Salt16)) :=
  fixedMatsZk sys T ++ saltMatsZk (FixedKeygen.dims (fixedMatsZk sys T))

/-- **The root of the salted tree of the fixed traces `T` of `sys`**, every keyed BLAKE3
evaluation answered by `G`. -/
def fixedRootZkWith {D : Type} (G : DomainSep.KeyedInput → Digest) (sys : System Goldilocks D)
    (T : FixedTrace Goldilocks) : Digest :=
  FixedKeygen.root (zkBaseHasherOf .v6ZkBatch G) (fixedTreeZk sys T)

/-- **The commitment of a hiding key to its fixed traces**: the root of their salted tree under
keyed BLAKE3. -/
def fixedRootZk {D : Type} (sys : System Goldilocks D) (T : FixedTrace Goldilocks) : Digest :=
  fixedRootZkWith keyedBlake3 sys T

/-! ## Hiding keys -/

/-- The hiding key template `k₀` with the single commitment root `d` to its fixed traces. -/
def zkKeyWith (k₀ : ZkKey) (d : Digest) : ZkKey :=
  { k₀ with key := { k₀.key with preprocessedCommit := some #[d] } }

/-- **The hiding key generated from the template `k₀`, its system `sys` and the fixed traces
`T`**: the template with the commitment `fixedRootZk sys T`. -/
def keygenZk {D : Type} (k₀ : ZkKey) (sys : System Goldilocks D) (T : FixedTrace Goldilocks) :
    ZkKey :=
  zkKeyWith k₀ (fixedRootZk sys T)

end CertiFri.P3.KeygenZk
