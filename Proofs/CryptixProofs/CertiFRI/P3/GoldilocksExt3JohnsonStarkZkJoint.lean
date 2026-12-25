import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonStarkZk
import CryptixProofs.CertiFRI.Exec.Stark.StateMaskedZk

/-!
# The hiding state function of any number of circuits over `GoldilocksExt3`, Endpoint 1
zero-knowledge profile

Concrete bounds for the state function `sdoomedTensorMultiJMZk` (`Exec/Stark/StateMaskedZk.lean`)
over `GoldilocksExt3` (`Fp3Model`, `|K| = p ^ 3`) for `FriParams.ultraCompact400KBZk` at
`θ = 37 / 128`:

* `roundErrJMZk_le_128`: every round error is at most `(3 / 4) / 2 ^ 128`, under
  `4 · 2 ^ 128 · (L · (constraintBound - 1)) ≤ 3 p ^ 3` and
  `4 · 2 ^ 128 · (L · zetaBoundZkMasked + cosetBoundZk) ≤ 3 p ^ 3`.

The joint opening protocol at the hiding shape is
`rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk` (`P3/GoldilocksExt3JohnsonLogupZk.lean`).
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

section JohnsonJointZk

variable {D : Type} [Inhabited D] [DecidableEq D]

set_option maxRecDepth 4000 in
omit [Inhabited D] [DecidableEq D] in
/-- **Every round error of the state function of any number of circuits is at most
`(3 / 4) / 2 ^ 128`** over `GoldilocksExt3`, provided the Johnson list bound `L` times the
constraint bound and the masked hiding out-of-domain bound fit under `(3 / 4) · p ^ 3 / 2 ^ 128`. -/
theorem roundErrJMZk_le_128 (sys : System Goldilocks D) (L : ℕ)
    (hC : 4 * 2 ^ 128 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 128 * (L * zetaBoundZkMasked sys + cosetBoundZk sys) ≤
      3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrJMZk starkModel sys L ((3 / 4 : ℝ) / 2 ^ 128) i ≤ (3 / 4 : ℝ) / 2 ^ 128 := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  unfold roundErrJMZk
  split_ifs with h01 h2 h3
  · positivity
  · rw [starkModel_extData_d, hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * (constraintBound sys 3 - 1)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hC
    push_cast at h
    linarith
  · rw [hcard, mul_div_assoc', ← add_div, div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 128 * (L * zetaBoundZkMasked sys + cosetBoundZk sys) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hZ
    push_cast at h
    linarith
  · exact le_rfl

end JohnsonJointZk

end Cryptix.CertiFRI.P3.GoldilocksExt3
