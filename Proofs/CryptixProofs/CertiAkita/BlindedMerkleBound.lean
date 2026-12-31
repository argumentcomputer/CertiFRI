import CryptixProofs.CertiAkita.BlindedMerkleGame
import CryptixProofs.CertiAkita.BlindedSaltCoupling
import CryptixProofs.CertiAkita.BlindedHopHvzk

/-!
# Quantum hiding for unopened leaves in the indexed game

Every hidden leaf has its own index and a fresh uniform 64-byte salt.
The ideal experiment uses only opened rows. The M22 instantiation
fixes the number of leaves and the depth. A connection to a concrete
hash input encoding, to adaptive openings, or to a joint Fiat–Shamir
experiment would require additional arguments.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Merkle

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Zk
  Cryptix.CertiWHIR.WhirZk
open scoped Classical

open Observer Program

variable {L : ℕ} {Row Digest : Type} {W : Type*}
  [Fintype Row] [Fintype Digest] [Fintype W]
  (depth : ℕ) (opened : Finset (Fin L)) (rows : Fin L → Row) (known : Shown opened → Row)
  (obs : Tree opened Row Digest → Strategy (Address L Row Digest) W Digest)
  (aux : Tree opened Row Digest → Aux (Address L Row Digest) W)
  (q : Tree opened Row Digest → ℕ)

variable [Nonempty Digest]

theorem hidden_leaves (size : (Finset.univ \ opened).card ≤ 2^24)
    (queries : ∀ b, q b ≤ 2^64) :
    |real depth opened rows obs aux q - ideal depth opened (fun i => rows i.val) obs aux q| ≤
      1 / (2 : ℝ)^179 := by
  rw [real_eq,ideal_eq]
  refine abs_avg_sub_le fun salts => ?_
  exact Salt.coupling64 (location opened rows) (view depth opened (fun i => rows i.val) salts)
    obs aux q (by rw [Fintype.card_fin]; exact size) queries
    (index_injective opened rows) (salt_injective opened rows)
    (view_same depth opened rows _ salts)

theorem two_rows (other : Fin L → Row) (agree : ∀ i ∈ opened, rows i = other i)
    (size : (Finset.univ \ opened).card ≤ 2^24) (queries : ∀ b, q b ≤ 2^64) :
    |real depth opened rows obs aux q - real depth opened other obs aux q| ≤
      1 / (2 : ℝ)^178 := by
  have same : (fun i : Shown opened => rows i.val) = (fun i => other i.val) :=
    funext fun i => agree i.val i.property
  have left := hidden_leaves depth opened rows obs aux q size queries
  have right := hidden_leaves depth opened other obs aux q size queries
  rw [same] at left
  rw [abs_sub_comm] at right
  refine (abs_sub_le _ _ _).trans ((add_le_add left right).trans ?_)
  norm_num

theorem m22 (opened : Finset (Fin leaves)) (rows : Fin leaves → Row)
    (obs : Tree opened Row Digest → Strategy (Address leaves Row Digest) W Digest)
    (aux : Tree opened Row Digest → Aux (Address leaves Row Digest) W)
    (q : Tree opened Row Digest → ℕ) (queries : ∀ b, q b ≤ 2^64) :
    let depth := cert.params.activeParams.roundLeaves 0
    |real depth opened rows obs aux q - ideal depth opened (fun i => rows i.val) obs aux q| ≤
      1 / (2 : ℝ)^179 := by
  have size : (Finset.univ \ opened).card ≤ 2^24 := by
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_fin,leaf_shape.1]
  exact hidden_leaves _ opened rows obs aux q size queries

end Cryptix.CertiAkita.BlindedHop.Merkle
