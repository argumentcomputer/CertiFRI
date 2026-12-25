import CryptixProofs.CertiFRI.P3.ByteOracle
import CryptixProofs.CertiFRI.Exec.Stark.FixedKey

/-!
# Computing a Merkle root against the byte-level oracle

The byte-level oracle answers every keyed input with a digest (`ByteAns`); the base-field Merkle
hasher `baseHasherOf sep G` hashes a row at the keyed input of `HashCall.leaf` and compresses two
digests at the keyed input of `HashCall.node`. This file instantiates the oracle computation of a
Merkle root of `Exec/Stark/FixedKey.lean` with these queries.

## Main results

* `byteIface sep`: the Merkle queries of the byte-level oracle, with
  `funHasher_byteIface : funHasher (byteIface sep) G = baseHasherOf sep G`.
* `outcome_byteMerkleRoot`: after the computation of the root of a base-field tree by byte-level
  queries, every byte-level oracle that agrees with the log hashes the tree to the computed root,
  and the hasher of the log evaluates every node of the tree.
-/

namespace Cryptix.CertiFRI.P3.ByteOracle

open Encoding Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Merkle

/-- The Merkle queries of the byte-level oracle for base-field rows: the keyed inputs of
`HashCall.leaf` and `HashCall.node`, answered by a digest. -/
def byteIface (sep : DomainSep) : HashIface DomainSep.KeyedInput ByteAns Goldilocks Digest where
  rowsQ xs := (HashCall.leaf xs).input sep
  nodeQ a b := (HashCall.node a b).input sep
  ofRows _ y := y
  ofNode _ _ y := y

/-- The hasher of a total byte-level oracle for these queries is `baseHasherOf`. -/
theorem funHasher_byteIface (sep : DomainSep) (G : DomainSep.KeyedInput → Digest) :
    funHasher (byteIface sep) G = baseHasherOf sep G :=
  rfl

/-- **After the byte-level computation of a root, the tree is hashed to it by every oracle that
agrees with the log**, and the hasher of the log evaluates every node of the tree. -/
theorem outcome_byteMerkleRoot {sep : DomainSep} {ms : List (Merkle.Matrix Goldilocks)}
    {l l' : Log ByteAns} {r : Digest} (h : Outcome (merkleRootComp (byteIface sep) ms) l r l') :
    (∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) →
        Merkle.root (baseHasherOf sep G) ms = r) ∧
      ∀ k, k ≤ maxLogHeight (dimsOf ms).toList → ∀ j < 2 ^ k,
        ∃ y, node (ifaceHasher (byteIface sep) l') ms k j = .known y :=
  ⟨fun _ hG => outcome_merkleRootComp_fun h hG,
    ifaceNode_known_of_root (outcome_merkleRootComp h)⟩

end Cryptix.CertiFRI.P3.ByteOracle
