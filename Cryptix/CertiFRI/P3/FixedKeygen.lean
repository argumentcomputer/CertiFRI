import Cryptix.CertiFRI.Stark.System
import Cryptix.CertiFRI.Merkle
import Cryptix.CertiFRI.Bits
import Cryptix.CertiFRI.P3.DomainSep

/-!
# The commitment to the fixed traces of a key

A verifying key commits to the fixed (preprocessed) traces of its circuits by the root of one
Merkle tree. This file computes that root from the fixed traces.

For each circuit with a position under the commitment, in the order of the circuits, the fixed
trace of `2 ^ k` rows is read as the values of its columns at the points `g ^ r` of the subgroup of
order `2 ^ k` (`g = twoAdicGenerator k`). Each column is interpolated and evaluated on the coset
`s · ⟨g'⟩` of `2 ^ (k + logBlowup)` points (`s = cosetShift`, `g'` the generator of that order),
row `j` holding the values at `s · g' ^ reverseBitsLen j (k + logBlowup)`. The matrices are
committed with Plonky3's `MerkleTreeMmcs` layout of cap height `0`: the rows of the matrices of the
same height are concatenated into one leaf or injection, in batch order.

## Contents

* `FixedTrace`, `fixedRows`, `fixedLog`: the fixed traces, one array of rows per circuit.
* `lagrangeEval n x v z`: the value at `z` of the polynomial of degree below `n` taking the value
  `v i` at `x i`, by the Lagrange formula `Σ_i v_i Π_{k ≠ i} (z - x_k) / (x_i - x_k)`.
  `fixedEntry`, `lagrangeMatrix`: the low-degree extensions entry by entry by that formula, the
  specification of the fast extensions.
* `prefixProds`, `powers`, `batchInv`: tables of products and powers; inversion of an array with
  one field inversion.
* `baryMatrix`: the extension by the Lagrange formula with precomputed nodes and barycentric
  weights, `O(n)` field operations per entry for `n` rows.
* `nttGo`, `cosetLde`: the radix-2 transform, and the extension of a column on the coset by an
  inverse transform, scaling by the powers of the shift and a transform of the blown-up size,
  `O(N log N)` field operations for `N` committed rows.
* `fixedMatrix`, `fixedMats`: the low-degree extensions of the fixed traces: by `cosetLde` when
  the extended domain exists in the field, by `baryMatrix` otherwise.
* `RowsMatrix`, `Tree.nodeFrom`, `root`: the Merkle tree over a list of matrices, in the layout
  of `Cryptix.CertiFRI.Merkle`, for any `MerkleHasher`.
* `fixedRootWith H sys T`: the root of the fixed traces under the hasher `H`; `fixedRoot`: under
  the keyed BLAKE3 hasher of the `v6` batch domain (`baseHasherSep .v6Batch`).

The proofs package relates `fixedRootWith` to the commitment of the soundness theorems
(`Proofs/CryptixProofs/CertiFRI/P3/FixedKeygenEq.lean`), and proves both fast extensions equal to
`lagrangeMatrix` (`Proofs/CryptixProofs/CertiFRI/P3/FixedKeygenFast.lean`).
-/

namespace Cryptix.CertiFRI.P3.FixedKeygen

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Merkle

/-! ## Fixed traces and their low-degree extensions -/

section Field

variable {F D : Type} [FieldOps F] [TwoAdicOps F]

/-- The fixed traces of a system: for each circuit, the rows of its fixed trace, empty when it
has none. -/
abbrev FixedTrace (F : Type) : Type := Array (Array (Array F))

/-- The rows of the fixed trace of circuit `ci`. -/
def fixedRows (T : FixedTrace F) (ci : Nat) : Array (Array F) := T.getD ci #[]

/-- The log of the number of rows of the fixed trace of circuit `ci`. -/
def fixedLog (T : FixedTrace F) (ci : Nat) : Nat := Nat.log2 (fixedRows T ci).size

/-- `x ^ n`, by `n` multiplications. -/
def npow (x : F) : Nat → F
  | 0 => 1
  | n + 1 => npow x n * x

/-- `f 0 + ⋯ + f (n - 1)`. -/
def sumTo (f : Nat → F) : Nat → F
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- `f 0 * ⋯ * f (n - 1)`. -/
def prodTo (f : Nat → F) : Nat → F
  | 0 => 1
  | n + 1 => prodTo f n * f n

/-- **The Lagrange interpolant at a point**: the value at `z` of the polynomial of degree below
`n` taking the value `v i` at `x i` for `i < n`, for distinct nodes. -/
def lagrangeEval (n : Nat) (x v : Nat → F) (z : F) : F :=
  sumTo (fun i => v i * prodTo (fun k => if k = i then 1 else (x i - x k)⁻¹ * (z - x k)) n) n

/-- The point of row `r` of the trace domain of `2 ^ k` rows. -/
def tracePoint (k r : Nat) : F := npow (TwoAdicOps.twoAdicGenerator k) r

/-- The point of index `j` of the coset of `2 ^ h` points, in the order the rows are
committed. -/
def cosetPoint (h j : Nat) : F :=
  TwoAdicOps.cosetShift * npow (TwoAdicOps.twoAdicGenerator h) (reverseBitsLen j h)

/-- Entry `col` of row `j` of the low-degree extension of the fixed trace of circuit `ci`, for a
blowup of `2 ^ lb`. -/
def fixedEntry (lb : Nat) (T : FixedTrace F) (ci col j : Nat) : F :=
  lagrangeEval (2 ^ fixedLog T ci) (tracePoint (fixedLog T ci))
    (fun r => ((fixedRows T ci).getD r #[]).getD col 0) (cosetPoint (fixedLog T ci + lb) j)

end Field

/-! ## The Merkle tree -/

/-- A matrix to commit to: `2 ^ logHeight` rows of `width` entries, row `i` given by `row i`. -/
structure RowsMatrix (T : Type) where
  /-- Log of the number of rows. -/
  logHeight : Nat
  /-- Number of columns. -/
  width : Nat
  /-- Row `i`, for `i < 2 ^ logHeight`. -/
  row : Nat → Array T

section Tree

variable {T D : Type}

/-- The dimensions of the matrices, in batch order. -/
def dims (ms : List (RowsMatrix T)) : List Dimensions :=
  ms.map fun M => { width := M.width, logHeight := M.logHeight }

namespace Tree

/-- Row `j` of every matrix of log-height `h`, concatenated in batch order. -/
def groupAt (ms : List (RowsMatrix T)) (h j : Nat) : List T :=
  (ms.filter fun M => M.logHeight = h).flatMap fun M => (M.row j).toList

/-- Node `j` of the layer with `2 ^ h` nodes, from the compression `digest` of its two children:
compressed once more with the hash of row `j` of the matrices of log-height `h`, if any. -/
def injectAt (H : MerkleHasher T D) (ms : List (RowsMatrix T)) (h j : Nat) (digest : D) : D :=
  if ms.any fun M => M.logHeight = h then
    H.compress digest (H.hashRows (groupAt ms h j).toArray)
  else digest

/-- Node `j` of the layer with `2 ^ h` nodes, in a tree whose leaves are `dist` layers above
that layer. -/
def nodeFrom (H : MerkleHasher T D) (ms : List (RowsMatrix T)) : (dist h j : Nat) → D
  | 0, h, j => H.hashRows (groupAt ms h j).toArray
  | dist + 1, h, j =>
    injectAt H ms h j
      (H.compress (nodeFrom H ms dist (h + 1) (2 * j)) (nodeFrom H ms dist (h + 1) (2 * j + 1)))

end Tree

/-- **The root of the Merkle tree over `ms`**, of cap height `0`. -/
def root (H : MerkleHasher T D) (ms : List (RowsMatrix T)) : D :=
  Tree.nodeFrom H ms (maxLogHeight (dims ms)) 0 0

end Tree

/-! ## Fast low-degree extensions -/

section Fast

variable {F : Type} [FieldOps F]

/-- **Prefix products**: entry `i` is `f 0 * ⋯ * f (i - 1)`, for `i ≤ n`. -/
def prefixProds (f : Nat → F) (n : Nat) : Array F :=
  go n 0 1 (Array.mkEmpty (n + 1))
where
  /-- Push `acc`, then its products with `f i`, `f i * f (i + 1)`, …: `k + 1` entries. -/
  go : (k i : Nat) → F → Array F → Array F
    | 0, _, acc, arr => arr.push acc
    | k + 1, i, acc, arr => go k (i + 1) (acc * f i) (arr.push acc)

/-- `x ^ 0, …, x ^ n`. -/
def powers (x : F) (n : Nat) : Array F :=
  prefixProds (fun _ => x) n

/-- **Batch inversion**: the inverses of the entries of `a`, by Montgomery's trick with one field
inversion: the inverse of entry `i` is the product of the other entries over the product of all.
When the product of all entries is zero, each entry is inverted on its own. -/
def batchInv (a : Array F) : Array F :=
  let n := a.size
  let pre := prefixProds (fun k => a.getD k 0) n
  let suf := prefixProds (fun k => a.getD (n - 1 - k) 0) n
  let tot := pre.getD n 0
  if tot == 0 then a.map (·⁻¹)
  else
    let t := tot⁻¹
    Array.ofFn (n := n) fun i => t * (pre.getD i.val 0 * suf.getD (n - 1 - i.val) 0)

/-- The products `Π_{k ≠ r} (z - x k)` over `k < n`, for `r < n`, from prefix and suffix
products. -/
def othersProds (n : Nat) (x : Nat → F) (z : F) : Array F :=
  let pre := prefixProds (fun k => z - x k) n
  let suf := prefixProds (fun k => z - x (n - 1 - k)) n
  Array.ofFn (n := n) fun r => pre.getD r.val 0 * suf.getD (n - 1 - r.val) 0

/-- **The barycentric weights** of the nodes `x 0, …, x (n - 1)`:
`(Π_{k ≠ r} (x r - x k))⁻¹`, inverted in one batch. -/
def baryWeights (n : Nat) (x : Nat → F) : Array F :=
  batchInv (Array.ofFn (n := n) fun r =>
    prodTo (fun k => if k = r.val then 1 else x r.val - x k) n)

/-- The Lagrange basis at `z` of the nodes with weights `wts`:
entry `r` is `wts r * Π_{k ≠ r} (z - x k)`. -/
def baryBasis (n : Nat) (x : Nat → F) (wts : Array F) (z : F) : Array F :=
  let others := othersProds n x z
  Array.ofFn (n := n) fun r => wts.getD r.val 0 * others.getD r.val 0

/-- **The low-degree extension by barycentric weights**: the committed matrix of the fixed trace
of circuit `ci`, each entry the Lagrange formula with precomputed nodes and weights, `O(n)` field
operations per entry for `n` rows. -/
def baryMatrix [TwoAdicOps F] (lb : Nat) (T : FixedTrace F) (ci width : Nat) : RowsMatrix F :=
  let k := fixedLog T ci
  let n := 2 ^ k
  let h := k + lb
  let xs := powers (TwoAdicOps.twoAdicGenerator k) n
  let x := fun r => xs.getD r 0
  let wts := baryWeights n x
  let zs := powers (TwoAdicOps.twoAdicGenerator h) (2 ^ h)
  let rows := fixedRows T ci
  { logHeight := h
    width := width
    row := fun j =>
      let basis := baryBasis n x wts (TwoAdicOps.cosetShift * zs.getD (reverseBitsLen j h) 0)
      Array.ofFn fun c : Fin width =>
        sumTo (fun r => (rows.getD r #[]).getD c 0 * basis.getD r 0) n }

/-- **The radix-2 number-theoretic transform.** With `tw` holding the powers of a root `ω`,
entry `j < 2 ^ m` of `nttGo tw m s a` is `Σ_{i < 2 ^ m} a i * (ω ^ s) ^ (i * j)`, computed from
the transforms of the even and of the odd entries of `a` at `ω ^ (2 * s)`. When
`(ω ^ s) ^ (2 ^ (m - 1)) = -1`, entry `j + 2 ^ (m - 1)` reuses the products of entry `j`. -/
def nttGo (tw : Array F) : (m s : Nat) → Array F → Array F
  | 0, _, a => #[a.getD 0 0]
  | m + 1, s, a =>
    let e := nttGo tw m (2 * s) (Array.ofFn (n := 2 ^ m) fun i => a.getD (2 * i.val) 0)
    let o := nttGo tw m (2 * s) (Array.ofFn (n := 2 ^ m) fun i => a.getD (2 * i.val + 1) 0)
    let t := Array.ofFn (n := 2 ^ m) fun j => tw.getD (j.val * s) 0 * o.getD j.val 0
    Array.ofFn (n := 2 ^ m) (fun j => e.getD j.val 0 + t.getD j.val 0) ++
      Array.ofFn (n := 2 ^ m) (fun j => e.getD j.val 0 - t.getD j.val 0)

/-- **The low-degree extension of one column on a coset**, in natural order: the values `v` at
the `2 ^ k` points `g ^ r` are carried to coefficients by the inverse transform (`twInv` the
powers of `g⁻¹`, `nInv` the inverse of `2 ^ k`), coefficient `i` is scaled by `s ^ i`
(`shiftPows`), and the transform of size `2 ^ (k + lb)` (`twFwd` the powers of `g'`) gives the
values at the points `s * g' ^ e`. -/
def cosetLde (k lb : Nat) (twInv twFwd shiftPows : Array F) (nInv : F) (v : Array F) :
    Array F :=
  let c := nttGo twInv k 1 v
  nttGo twFwd (k + lb) 1 (Array.ofFn (n := 2 ^ (k + lb)) fun i =>
    if i.val < 2 ^ k then nInv * c.getD i.val 0 * shiftPows.getD i.val 0 else 0)

end Fast

/-! ## The commitment -/

section Commit

variable {F D D' : Type} [FieldOps F] [TwoAdicOps F]

/-- The low-degree extension of the fixed trace of circuit `ci` by the Lagrange formula, entry by
entry: the specification of `fixedMatrix`, `O(n ^ 2)` field operations per entry. -/
def lagrangeMatrix (lb : Nat) (T : FixedTrace F) (ci width : Nat) : RowsMatrix F where
  logHeight := fixedLog T ci + lb
  width := width
  row j := Array.ofFn fun c : Fin width => fixedEntry lb T ci c j

/-- **The low-degree extension of the fixed trace of circuit `ci`**, for a blowup of `2 ^ lb` and
`width` columns: row `j` holds the values of the interpolants of the columns at the point
`cosetPoint (fixedLog T ci + lb) j`. When the extended domain of `2 ^ h` points exists in the
field, each column is extended by `cosetLde`, in `O(2 ^ h * h)` field operations; otherwise by
`baryMatrix`. -/
def fixedMatrix (lb : Nat) (T : FixedTrace F) (ci width : Nat) : RowsMatrix F :=
  let k := fixedLog T ci
  let h := k + lb
  if h ≤ TwoAdicOps.twoAdicity (F := F) then
    let twInv := powers (TwoAdicOps.twoAdicGenerator k)⁻¹ (2 ^ k)
    let twFwd := powers (TwoAdicOps.twoAdicGenerator h) (2 ^ h)
    let shiftPows := powers (TwoAdicOps.cosetShift (F := F)) (2 ^ k)
    let nInv := (fieldOfNat (2 ^ k) : F)⁻¹
    let rows := fixedRows T ci
    let cols := Array.ofFn (n := width) fun c =>
      cosetLde k lb twInv twFwd shiftPows nInv
        (Array.ofFn (n := 2 ^ k) fun r => (rows.getD r.val #[]).getD c.val 0)
    { logHeight := h
      width := width
      row := fun j => Array.ofFn fun c : Fin width =>
        (cols.getD c.val #[]).getD (reverseBitsLen j h) 0 }
  else baryMatrix lb T ci width

/-- The matrices of the fixed batch, in the order of the circuits that have a position under the
commitment. -/
def fixedMats (sys : System F D) (T : FixedTrace F) : List (RowsMatrix F) :=
  (List.range sys.circuits.size).filterMap fun ci =>
    if (sys.preprocessedIndices.getD ci none).isNone then none
    else some (fixedMatrix sys.fri.logBlowup T ci (sys.circuits.getD ci default).preprocessedWidth)

/-- **The root of the fixed traces `T` of `sys` under the hasher `H`.** -/
def fixedRootWith (H : MerkleHasher F D') (sys : System F D) (T : FixedTrace F) : D' :=
  root H (fixedMats sys T)

end Commit

/-- **The commitment of a key to its fixed traces**: their root under keyed BLAKE3 in the `v6`
batch domain. -/
def fixedRoot {D : Type} (sys : System Goldilocks D) (T : FixedTrace Goldilocks) : Digest :=
  fixedRootWith (baseHasherSep .v6Batch) sys T

end Cryptix.CertiFRI.P3.FixedKeygen
