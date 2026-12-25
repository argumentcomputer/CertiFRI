import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfInputRows

/-!
# The levels of the layout, as a runnable check

`LevelsOk` asks that every layer of the model sit at the FRI level of the matrices it holds:
the main, lookup and quotient matrices of each circuit at the level of the circuit's layer, the
mask matrix (when there is one) at the level of the mask layer, the randomizer at the level of
the top layer. `levelsOkB` checks this on the shape and the levels, and `levelsOk_of_check`
gives `LevelsOk` for the circuit of the shape, whatever its numerators. `keyLvl` is the level of
each layer of the key's shape: the first domain less the layer's log trace height, the doubling
and the blowup.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights

variable {n R : ℕ}

/-- **The runnable check of `LevelsOk`.** -/
def levelsOkB (pub : SinglePublic) (sh : HShape n R) (lvl : Fin (R + 1) → ℕ) : Bool :=
  (List.finRange n).all (fun c =>
      lvl (sh.lay c) == pubLogMaxHeight pub - hgtOf pub 0 c &&
      lvl (sh.lay c) == pubLogMaxHeight pub - hgtOf pub 1 c &&
      lvl (sh.lay c) == pubLogMaxHeight pub - hgtOf pub 2 c) &&
    (!decide (n < ((pubLogDegrees pub).getD 1 []).length) ||
      lvl sh.lm == pubLogMaxHeight pub - hgtOf pub 1 n) &&
    lvl 0 == pubLogMaxHeight pub - hgtOf pub 2 n

/-- **`LevelsOk` from the check**, for the circuit of the shape with any numerators. -/
theorem levelsOk_of_check {w S P : ℕ} (pub : SinglePublic) (sh : HShape n R)
    (Num : Fin n → (Fin P → Fp3Model) →
      MvPolynomial ((Fin w ⊕ Fin w) ⊕ (Fin P × Fin 3)) (Polynomial Fp3Model))
    (L : DecodeZk.Layout n w S P R) (h : levelsOkB pub sh L.lvl = true) :
    LevelsOk pub (sh.circuit (S := S) Num) L := by
  simp only [levelsOkB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun c => (h1 c).1.1, fun c => (h1 c).1.2, fun hn => ?_, fun c => (h1 c).2, h3⟩
  rcases h2 with h2 | h2
  · exact absurd hn h2
  · exact h2

/-- The level of layer `h` of the key's shape: the first domain less the layer's log trace
height, the doubling and the blowup. -/
def keyLvl (pub : SinglePublic) (h : Fin ((pubLayers pub).length - 1 + 1)) : ℕ :=
  pubLogMaxHeight pub - ((keyShape pub).logN h + 1 + pub.sys.fri.logBlowup)

end Cryptix.CertiFRI.Zk.WholeProof
