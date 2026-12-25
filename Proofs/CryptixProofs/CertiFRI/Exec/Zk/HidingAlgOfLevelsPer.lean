import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLevels
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfInputRowsPer
import CryptixProofs.CertiFRI.Exec.Zk.HidingKeyShapePer

/-!
# The levels of the layout as a runnable check, per-circuit widths

`levelsOk_of_check` of `HidingAlgOfLevels.lean` for the circuit `HShape.circuitPer` of a shape:
the check `levelsOkB` on the shape and the levels gives `LevelsOk` whatever the numerators, the
widths `w c` and the slice counts `S c`. The check reads only the layers of the shape.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.WholeProof

variable {n R : ℕ}

/-- **`LevelsOk` from the check**, for the per-circuit circuit of the shape with any
numerators. -/
theorem levelsOk_of_check {w S : Fin n → ℕ} {P : ℕ} (pub : SinglePublic) (sh : HShape n R)
    (Num : (c : Fin n) → (Fin P → Fp3Model) →
      MvPolynomial ((Fin (w c) ⊕ Fin (w c)) ⊕ (Fin P × Fin 3)) (Polynomial Fp3Model))
    (L : DecodeZkPer.Layout n w S P R) (h : levelsOkB pub sh L.lvl = true) :
    LevelsOk pub (sh.circuitPer (S := S) Num) L := by
  simp only [levelsOkB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun c => (h1 c).1.1, fun c => (h1 c).1.2, fun hn => ?_, fun c => (h1 c).2, h3⟩
  rcases h2 with h2 | h2
  · exact absurd hn h2
  · exact h2

end Cryptix.CertiFRI.Zk.WholeProofPer
