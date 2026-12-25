import CryptixProofs.CertiFRI.Exec.Zk.HidingKeyShape
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfHonestDegTightPer

/-!
# The shape of the per-circuit hiding model

`hShapeOk_circuit` of `HidingKeyShape.lean` for the circuit `HShape.circuitPer` of a shape, whose
circuit `c` has `w c` columns and `S c` quotient slices: the conditions `HShapeOk` hold for every
numerator when every log trace height is between `2` and `32` and every circuit has a slice.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Zk.WholeProof
open Polynomial

variable {n R : ℕ}

/-- **`HShapeOk` for the per-circuit circuit of a shape**, whatever the numerators. -/
theorem hShapeOk_circuit {w S : Fin n → ℕ} {P : ℕ} (sh : HShape n R) (hok : sh.Ok)
    (hS : ∀ c, 1 ≤ S c)
    (Num : (c : Fin n) → (Fin P → Fp3Model) →
      MvPolynomial ((Fin (w c) ⊕ Fin (w c)) ⊕ (Fin P × Fin 3)) Fp3Model[X]) :
    HidingHeightsPer.HShapeOk (sh.circuitPer (S := S) Num) := by
  have hprim : ∀ h, IsPrimitiveRoot (twoAdicGen (sh.logN h)) (2 ^ sh.logN h) := fun h =>
    goldilocks_twoAdicGenerator_isPrimitiveRoot _ (hok h).2
  refine ⟨finrank_fp3Model_prime, fun c => ?_, hS, fun h => pow_pos (by norm_num) _,
    fun h => ?_, fun h => ?_, fun h => (hprim h).pow_eq_one⟩
  · exact monic_X_pow_sub_C 1 (pow_ne_zero _ (by norm_num))
  · exact twoAdic_ne_zero (Nat.one_le_two_pow) (hprim h).pow_eq_one
  · exact twoAdic_pow_ne_one_finrank (hok h).1 (hprim h).eq_orderOf.symm

end Cryptix.CertiFRI.Zk.WholeProofPer
