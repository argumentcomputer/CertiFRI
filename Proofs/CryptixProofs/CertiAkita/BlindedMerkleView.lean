import CryptixProofs.CertiAkita.BlindedMerkle

/-!
# The complete indexed Merkle view at a fixed oracle

Opened rows and salts are public. Their leaf digests are computed at
the same oracle used for every compression. The simulator supplies
only the remaining digests and needs no unopened rows.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Merkle

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Zk
  Cryptix.CertiWHIR.WhirZk
open scoped Classical

variable {L : ℕ} {Row Digest : Type} (depth : ℕ) (opened : Finset (Fin L))
  (rows : Fin L → Row) (known : Shown opened → Row) (salts : Salts opened)

abbrev Tree (Row Digest : Type) := SaltedMerkleView L Row Salt64 Digest opened

def view (H : Address L Row Digest → Digest) (d : Hidden opened → Digest) :
    Tree opened Row Digest :=
  let shown := (queryFin (visible opened known salts)).run H
  let leaves := List.ofFn (combineLeafDigests opened shown d)
  ⟨known,fun i => salts ((openedEquiv opened).symm i),
    (buildMerkleLayers depth leaves).run H⟩

def full (σ : Hidden opened → Salt64) (H : Address L Row Digest → Digest) :
    Tree opened Row Digest :=
  let d := (queryFin (fun i => location opened rows i (σ i))).run H
  view depth opened (fun i => rows i.val) salts H d

/-- At a fixed oracle this is exactly the view delivered to a
continuation of the classical indexed real computation. -/
theorem real_run (σ : Hidden opened → Salt64)
    (D : Tree opened Row Digest → OracleComp (SaltedMerkleAns L Row Salt64 Digest) Bool)
    (H : Address L Row Digest → Digest) :
    (realSaltedMerkleComp depth rows opened salts σ D).run H =
      (D (full depth opened rows salts σ H)).run H := by
  unfold realSaltedMerkleComp
  simp only [run_bind]
  rfl

theorem full_eq (σ : Hidden opened → Salt64) (H : Address L Row Digest → Digest) :
    full depth opened rows salts σ H = view depth opened (fun i => rows i.val) salts H
      (fun i => H (location opened rows i (σ i))) := by
  unfold full
  rw [queryFin_run]

/-- Changing exactly the unopened addresses has no effect once their
digests are supplied. This includes the whole list of tree layers. -/
theorem view_same (σ : Hidden opened → Salt64) (G H : Address L Row Digest → Digest)
    (d : Hidden opened → Digest)
    (same : ∀ x, (∀ i, x ≠ location opened rows i (σ i)) → G x = H x) :
    view depth opened known salts G d = view depth opened known salts H d := by
  have shown : (queryFin (visible opened known salts)).run G =
      (queryFin (visible opened known salts)).run H := by
    rw [queryFin_run,queryFin_run]
    exact funext fun j => same _ (fun i => separate opened rows known salts i (σ i) j)
  unfold view
  rw [shown]
  dsimp only
  rw [layers_same opened rows σ G H same]

end Cryptix.CertiAkita.BlindedHop.Merkle
