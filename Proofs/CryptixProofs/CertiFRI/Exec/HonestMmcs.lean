import CryptixProofs.CertiFRI.Merkle.Tree

/-!
# Commitment schemes whose honest openings verify

The completeness theorems of the opening proof need, of each commitment scheme,
one property: the rows that a tree over a list of matrices holds at some
indices are accepted under the commitment to those matrices, with the proof the
honest prover builds. `HonestMmcs mmcs` packages the commitment, the prover of
openings and that property.

* `HonestMmcs.merkle H`: the Merkle scheme of `Cryptix.CertiFRI.Merkle` with one full
  path per query (`Merkle.merkleMmcs_verifyMultiBatch_tree`).

The scheme with Plonky3's pruned multi-proofs is in `P3/PrunedComplete.lean`.

No program is certified here: the commitment and the proofs are mathematical
functions of the matrices.
-/

namespace Cryptix.CertiFRI.Exec

open Cryptix.CertiFRI.Merkle

/-- **A commitment scheme with an honest prover**: a commitment to a list of
matrices, a proof of the rows at a list of indices, and the property that the
scheme accepts those rows. The matrices must be a nonempty batch whose rows
have the widths of their matrices, and the indices must address rows of the
tallest matrix: the verifier rejects any opening that fails one of these. -/
structure HonestMmcs {T D : Type} (mmcs : Mmcs T D) where
  /-- The commitment to a batch of matrices. -/
  commit : List (Merkle.Matrix T) → D
  /-- The proof of the rows of a batch at some indices. -/
  prove : List (Merkle.Matrix T) → Array ℕ → mmcs.MultiProof
  /-- The rows of the batch at the indices are accepted under its commitment. -/
  accepts : ∀ (ms : List (Merkle.Matrix T)), ms ≠ [] →
    (∀ M ∈ ms, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width) →
    ∀ indices : Array ℕ, (∀ i ∈ indices, i < 2 ^ maxLogHeight (dimsOf ms).toList) →
      mmcs.verifyMultiBatch (commit ms) (dimsOf ms) indices (indices.map (rowsAt ms))
        (prove ms indices) = true

/-- The Merkle scheme with one full authentication path per query: the root of
the tree, and the path of every index. -/
def HonestMmcs.merkle {T D : Type} [DecidableEq D] (H : MerkleHasher T D) :
    HonestMmcs (merkleMmcs H) where
  commit := root H
  prove ms indices := indices.map (pathAt H ms)
  accepts _ hne hwidth indices hindices :=
    merkleMmcs_verifyMultiBatch_tree H hne hwidth indices hindices

/-- The commitment of the Merkle scheme is the root of the tree. -/
@[simp]
theorem HonestMmcs.merkle_commit {T D : Type} [DecidableEq D] (H : MerkleHasher T D) :
    (HonestMmcs.merkle H).commit = root H :=
  rfl

end Cryptix.CertiFRI.Exec
