import CryptixProofs.CertiAkita.BlindedMerkleView
import CryptixProofs.CertiAkita.BlindedSaltGame

/-!
# Indexed salted trees with quantum queries after disclosure

The observer receives all layers and the opened rows and salts. It
then makes quantum queries to the same oracle used to build that tree.
The revealed record can control the observer's starting state, circuit
and number of queries. The set of openings is fixed in advance.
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

def real : ℝ :=
  avg fun salts : Salts opened => avg fun σ : Hidden opened → Salt64 =>
    avg fun H : Address L Row Digest → Digest =>
      let v := full depth opened rows salts σ H
      accept (obs v) (aux v) (q v) H

def ideal : ℝ :=
  avg fun salts : Salts opened => avg fun H : Address L Row Digest → Digest =>
    avg fun d : Hidden opened → Digest =>
      let v := view depth opened known salts H d
      accept (obs v) (aux v) (q v) H

theorem real_eq :
    real depth opened rows obs aux q =
      avg fun salts : Salts opened => Salt.real64 (location opened rows)
        (view depth opened (fun i => rows i.val) salts) obs aux q := by
  unfold real
  simp_rw [full_eq]
  rfl

theorem ideal_eq :
    ideal depth opened known obs aux q =
      avg fun salts : Salts opened =>
        Salt.ideal64 (view depth opened known salts) obs aux q := rfl

end Cryptix.CertiAkita.BlindedHop.Merkle
