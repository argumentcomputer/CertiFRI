import CryptixProofs.CertiAkita.ReferenceBound
import CryptixProofs.CertiAkita.ReferenceWitness

/-!
# Quantitative checks for the bounded terminal example

The joint event includes existence of a valid weak terminal opening.
The bounds do not give the conditional probability given acceptance.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged.Example

set_option exponentiation.threshold 512

theorem one_budget : algebraicError params 1 ≤ 702 / 1000 := by
  unfold algebraicError
  rw [geometry.2.2.2.1,geometry.2.1]
  norm_num [modulus]

variable {W : Type} [Fintype W] (frame : W → Qrom.Frame modulus)
  (A : Qrom.Prover (Key params 1) Word W)

theorem one_query :
    Qrom.probability A op 1 (onAccept params 1 frame inconsistent) ≤ 702 / 1000 :=
  le_trans (inconsistent_bound frame A 1) one_budget

theorem six_queries (Q : ℕ) (hQ : Q ≤ 6) :
    Qrom.probability A op Q (onAccept params 1 frame inconsistent) ≤ 998 / 1000 :=
  le_trans (inconsistent_bound frame A Q) (short_budget Q hQ)

end Cryptix.CertiAkita.OracleReplay.Tagged.Example
