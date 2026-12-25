import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoHidden
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoKeyOriginTree

/-!
# Salted leaves determine their salt

The leaf predicate of `SaltIdealP` for the memoized prover: `SaltLeaf x k a` says that the bytes
of the key `x` end with the sixteen bytes of the salt `a`. A key determines that salt
(`saltLeaf_unique`, the suffix of fixed length), and a salted leaf input of a tree salted from
tape `t` of the table, at a height and a row inside the table, carries the salt of the table at
its coordinate (`saltLeaf_leaf`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

variable {nF H L : ℕ} {T : Type}

/-- The bytes of the key `x` end with those of the salt `a`. -/
def SaltLeaf (x : DomainSep.KeyedInput) (_k : SaltCoord nF H L) (a : Wire.Salt) : Prop :=
  a.toBytes.data.toList <:+ x.payload.data.toList

/-- **A key determines the salt it ends with.** -/
theorem saltLeaf_unique (x : DomainSep.KeyedInput) (k : SaltCoord nF H L) (a b : Wire.Salt)
    (ha : SaltLeaf x k a) (hb : SaltLeaf x k b) : a = b :=
  salt_eq_of_suffix ha hb

/-- **A salted leaf input carries the salt of its coordinate**, for a tree salted from tape `t`
of the table at a height and a row inside the table. -/
theorem saltLeaf_leaf (sep : DomainSep) (enc : Array (T ⊕ Wire.Salt) → ByteArray)
    (hsnoc : ∀ (xs : List (T ⊕ Wire.Salt)) (s : Wire.Salt),
      enc (xs ++ [Sum.inr s]).toArray = enc xs.toArray ++ s.toBytes)
    (ms : List (Matrix T)) (σ : SaltRnd nF H L) (t : Fin (nF + 3)) {h j : ℕ} (hH : h < H)
    (hL : j < L) (hle : h ≤ Merkle.maxLogHeight (dimsOf ms).toList)
    (hany : (ms.any fun M => M.logHeight = h) = true) :
    SaltLeaf (sep.leafInput
        (enc (Merkle.Tree.groupAt (saltedMats ms (tapeOf (σ t))) h j).toArray))
      (t, ⟨h, hH⟩, ⟨j, hL⟩) (saltAt σ (t, ⟨h, hH⟩, ⟨j, hL⟩)) := by
  have hg : Merkle.Tree.groupAt (saltedMats ms (tapeOf (σ t))) h j =
      (Merkle.Tree.groupAt ms h j).map Sum.inl ++ [Sum.inr (tapeOf (σ t) h j)] :=
    groupAt_saltedMs ms (tapeOf (σ t)) hany hle j
  show (σ t ⟨h, hH⟩ ⟨j, hL⟩).toBytes.data.toList <:+
    (enc (Merkle.Tree.groupAt (saltedMats ms (tapeOf (σ t))) h j).toArray).data.toList
  rw [hg, hsnoc, tapeOf_eq (σ t) hH hL, ByteArray.data_append, Array.toList_append]
  exact List.suffix_append _ _

end Cryptix.CertiFRI.Zk.WholeProof
