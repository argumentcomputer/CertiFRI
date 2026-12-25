import CryptixProofs.CertiFRI.Exec.Zk.HidingProverMmcs
import CryptixProofs.CertiFRI.P3.PrunedComplete

/-!
# Completeness of the pruned multi-openings of the hiding prover

The honest pruned proof of the hiding prover (`HidingProver.prunedProofOf`: the digests of the
nodes at `siblingPositions`) is the honest pruned proof of the completeness development
(`P3.prunedProofOf`: the siblings `treeSiblings` the walk takes). So `PrunedComplete` is
`P3.prunedMmcs_verifyMultiBatch_tree`.

* `map_missingIdx`, `map_siblingPositions`, `prunedProofOf_eq`: the two proofs agree;
* `prunedComplete`: **`PrunedComplete`**.
-/

namespace Cryptix.CertiFRI.Zk.HidingProver

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

variable {T D : Type}

theorem map_missingIdx (sib : ℕ → D) :
    ∀ fr : List ℕ, (missingIdx fr).map sib = P3.Pruned.missingSiblings sib fr
  | [] => rfl
  | [j] => rfl
  | j :: k :: rest => by
    by_cases h : j / 2 = k / 2
    · simp only [missingIdx, P3.Pruned.missingSiblings, h, ↓reduceIte]
      exact map_missingIdx sib rest
    · simp only [missingIdx, P3.Pruned.missingSiblings, h, ↓reduceIte, List.map_cons]
      rw [map_missingIdx sib (k :: rest)]

theorem parentIndices_eq : ∀ fr : List ℕ, parentIndices fr = P3.Pruned.parentIndices fr
  | [] => rfl
  | [j] => rfl
  | j :: k :: rest => by
    by_cases h : j / 2 = k / 2
    · simp only [parentIndices, P3.Pruned.parentIndices, h, ↓reduceIte]
      rw [parentIndices_eq rest]
    · simp only [parentIndices, P3.Pruned.parentIndices, h, ↓reduceIte]
      rw [parentIndices_eq (k :: rest)]

theorem map_siblingPositions (H : MerkleHasher T D) (ms : List (Matrix T)) :
    ∀ (h : ℕ) (fr : List ℕ), (siblingPositions h fr).map (fun p => Merkle.node H ms p.1 p.2) =
      P3.Pruned.treeSiblings H ms h fr
  | 0, _ => rfl
  | h + 1, fr => by
    simp only [siblingPositions, P3.Pruned.treeSiblings, List.map_append, List.map_map]
    rw [map_siblingPositions H ms h, ← map_missingIdx, parentIndices_eq]
    rfl

/-- **The two honest pruned proofs agree.** -/
theorem prunedProofOf_eq (H : MerkleHasher T D) (ms : List (Matrix T)) (indices : Array ℕ) :
    prunedProofOf H ms indices = P3.prunedProofOf H ms indices := by
  unfold prunedProofOf P3.prunedProofOf
  rw [map_siblingPositions]
  rfl

/-- **Completeness of the pruned multi-openings of the hiding prover.** -/
theorem prunedComplete : PrunedComplete := by
  intro T H ms hne hwidth indices hidx
  rw [prunedProofOf_eq]
  exact P3.prunedMmcs_verifyMultiBatch_tree H hne hwidth indices hidx

end Cryptix.CertiFRI.Zk.HidingProver
