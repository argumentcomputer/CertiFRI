import CryptixProofs.CertiAkita.BlindedLeafView
import CryptixProofs.CertiFRI.Theory.Oracle.SaltedHiding

/-!
# Quantum leaf games on the full WHIR oracle

The quantum observer queries the full 25-digest response oracle. The
Merkle computation reads its first digest. The simulator samples an
independent uniform Digest64 for each hidden leaf and uses the same
oracle for all opened leaves and internal compressions.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Leaf

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.WhirZk
open scoped Classical

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.Zk
  Merkle Observer

variable {L : ℕ} {W : Type*} [Fintype W] (depth : ℕ) (opened : Finset (Fin L))
  (rows : Fin L → Payload) (known : Shown opened → Payload)
  (obs : Exposure opened → Strategy WhirQromX W WhirQromY)
  (aux : Exposure opened → Aux WhirQromX W) (q : Exposure opened → ℕ)

private def transpose (I : Type*) : (I → WhirQromY) ≃ (Fin 25 → I → Digest64) where
  toFun f j i := f i j
  invFun f i j := f j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem avg_primary {I : Type*} [Fintype I] [DecidableEq I] (f : (I → Digest64) → ℝ) :
    avg (fun d : I → WhirQromY => f (fun i => d i 0)) = avg f := by
  exact (avg_equiv (transpose I) (fun d => f (d 0))).trans (avg_apply_eval_fun (0 : Fin 25) f)

def real : ℝ :=
  avg fun salts : Salts opened => avg fun σ : Hidden opened → Salt64 =>
    avg fun H : Oracle =>
      let d := fun i => H (key (hidden opened rows i) (σ i)) 0
      let v := tree depth opened (fun i => rows i.val) salts H d
      accept (obs v) (aux v) (q v) H

def ideal : ℝ :=
  avg fun salts : Salts opened => avg fun H : Oracle =>
    avg fun d : Hidden opened → Digest64 =>
      let v := tree depth opened known salts H d
      accept (obs v) (aux v) (q v) H

theorem real_eq :
    real depth opened rows obs aux q =
      avg fun salts : Salts opened => Salt.real64 (fun i => key (hidden opened rows i))
        (record depth opened (fun i => rows i.val) salts) obs aux q := rfl

theorem ideal_eq :
    ideal depth opened known obs aux q =
      avg fun salts : Salts opened =>
        Salt.ideal64 (record depth opened known salts) obs aux q := by
  unfold ideal Salt.ideal64
  refine congrArg avg (funext fun salts => congrArg avg (funext fun H => ?_))
  exact (avg_primary (fun d =>
    let v := tree depth opened known salts H d
    accept (obs v) (aux v) (q v) H)).symm

theorem size (size : L ≤ 2^24) :
    Fintype.card (Hidden opened) + Fintype.card (Fin opened.card) ≤ 2^24 := by
  rw [Fintype.card_fin,Fintype.card_fin,Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ opened),Finset.card_univ,Fintype.card_fin]
  exact size

theorem bound (cap : L ≤ 2^24) (queries : ∀ b, q b ≤ 2^64) :
    |real depth opened rows obs aux q - ideal depth opened (fun i => rows i.val) obs aux q| ≤
      rate := by
  rw [real_eq,ideal_eq]
  refine abs_avg_sub_le fun salts => ?_
  exact coupling _ salts _ obs aux q (size opened cap) queries
    (invariant depth opened rows _ salts)

end Cryptix.CertiAkita.BlindedHop.Leaf
