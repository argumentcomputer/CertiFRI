import Cryptix.CertiAkita.V7Budget
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinned

/-!
# The five checked terms of the pinned v7 state function

The executable bounds are converted by the CertiFRI bridge on the
same system and the same batch bounds. There is no profile or height
substitution. These numerical conditions supply the round error
estimate. The actual coverage of any batch must be proved separately.
-/

namespace Cryptix.CertiAkita.V7.Budget

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark

structure Valid (sys : System Goldilocks Digest64) (B : Bounds) : Prop where
  constraint : 4 * 2^261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Goldilocks.order^5
  point : 4 * 2^261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order^5
  beta : 4 * 2^261 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order^5
  gamma : 4 * 2^261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order^5
  pin : 4 * 2^261 * (45 * B.rows) ≤ 3 * Goldilocks.order^5

variable {sys : System Goldilocks Digest64} {B : BatchBounds}

set_option exponentiation.threshold 512 in
theorem check_iff (sys : System Goldilocks Digest64) (B : BatchBounds) :
    check sys B = true ↔ Valid sys B.toBounds := by
  rw [check_spec,Admissible.constraintBound_eq,Admissible.zetaBound_eq,
    Admissible.cosetBound_eq,Admissible.rowItemBound_eq,Admissible.lenBound_eq,
    show B.rows = B.toBounds.rows from rfl]
  constructor
  · rintro ⟨c,z,b,g,p⟩
    exact ⟨c,z,b,g,p⟩
  · intro h
    exact ⟨h.constraint,h.point,h.beta,h.gamma,h.pin⟩

theorem valid (ok : check sys B = true) : Valid sys B.toBounds :=
  (check_iff sys B).mp ok

theorem Valid.round {bounds : Bounds} (h : Valid sys bounds) (i : ℕ) :
    roundErrP GoldilocksExt5.starkModel sys bounds 10 ((3/4 : ℝ) / 2^261) i ≤
      (3/4 : ℝ) / 2^261 :=
  GoldilocksExt5.roundErrP_v7_le_261 sys bounds h.constraint h.point h.beta h.gamma h.pin i

theorem round (ok : check sys B = true) (i : ℕ) :
    roundErrP GoldilocksExt5.starkModel sys B.toBounds 10 ((3/4 : ℝ) / 2^261) i ≤
      (3/4 : ℝ) / 2^261 :=
  (valid ok).round i

end Cryptix.CertiAkita.V7.Budget
