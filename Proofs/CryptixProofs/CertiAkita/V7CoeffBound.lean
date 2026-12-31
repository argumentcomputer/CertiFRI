import CryptixProofs.CertiAkita.V7CoeffNat

/-!
# The curve-list coefficient per degree

Factor out one power of d in each term of the CertiFRI threshold.
The resulting expression is bounded by the existing ratio coefficient
at the verified bounds on multiplicity and Y degree.
-/

namespace Cryptix.CertiAkita.V7

open Cryptix.CertiFRI.CurveListCAProof
open Cryptix.CertiFRI.P3.Exec (curveListRatioBound)

variable {n d A B p q R L : ℕ}

private theorem term₃ {y z Z : ℕ} (hd : 0 < d) (hy : y ≤ L) (hz : z ≤ Z) :
    ((y^2 + 4*y + 4) + 2*d*y*(y^2 + 4*y + 1)) * z ≤
      (((L^2 + 4*L + 4) + 2*L*(L^2 + 4*L + 1)) * Z) * d := by
  have lower : y^2 + 4*y + 4 ≤ (L^2 + 4*L + 4)*d :=
    le_trans (by gcongr) (Nat.le_mul_of_pos_right _ hd)
  calc
    _ ≤ ((L^2 + 4*L + 4)*d + 2*d*L*(L^2 + 4*L + 1))*Z := by gcongr
    _ = _ := by ring

private theorem term₄ {y z Z : ℕ} (hd : 0 < d) (hn : n = B*d) (hy : y ≤ L) (hz : z ≤ Z) :
    (4*y + 2)*z + n*(z+y) ≤ ((4*L + 2)*Z + B*(Z+L))*d := by
  have lower : (4*y+2)*z ≤ ((4*L+2)*Z)*d :=
    le_trans (by gcongr) (Nat.le_mul_of_pos_right _ hd)
  rw [hn]
  calc
    _ ≤ ((4*L+2)*Z)*d + (B*d)*(Z+L) := by gcongr
    _ = _ := by ring

theorem assemble (hd : 2 ≤ d) (hn : n = B*d) (le : A ≤ n)
    (mult : gsMult n d A ≤ R) (deg : gsDegY n d A ≤ L) :
    curveListCoeff n d A ≤ curveListRatioBound B R L * d := by
  have pos : 0 < d := by omega
  have dz := Nat.mul_le_mul (Nat.add_le_add_right mult 1) deg
  have dx : gsDegX n d A ≤ R*(B*d) := by
    rw [←hn]
    exact (Nat.sub_le _ 1).trans (Nat.mul_le_mul mult le)
  unfold curveListCoeff curveListRatioBound
  rw [ite_eq_right (by omega : d ≠ 0),ite_eq_right (by omega : d ≠ 1)]
  dsimp only
  refine le_trans ?_ (Nat.mul_le_mul_right d (le_max_right _ _))
  rw [max_mul_of_nonneg _ _ (Nat.zero_le d)]
  apply max_le_max
  · exact (Nat.mul_le_mul (by omega : 2 * gsDegY n d A + 1 ≤ 2*L+1) dx).trans_eq (by ring)
  · rw [Nat.add_mul _ _ d,Nat.mul_assoc L,max_mul_of_nonneg _ _ (Nat.zero_le d)]
    refine Nat.add_le_add ?_ (Nat.mul_le_mul deg (max_le_max (term₃ pos deg dz) (term₄ pos hn deg dz)))
    exact (Nat.mul_le_mul_left 2 dz).trans (Nat.le_mul_of_pos_right _ pos)

theorem coeff (hd : 256 ≤ d) (hB : 0 < B) (hn : n = B*d) (hq : 0 < q)
    (lo : p*n ≤ q*A) (hi : q*(A-1) < p*n) (le : A ≤ n) (pos : 1 ≤ A)
    (hR : 2*q^2 < R*(B*p^2-q^2)) (hL : R*(p*B*256+q) ≤ (L+1)*q*(256-1)) :
    curveListCoeff n d A ≤ curveListRatioBound B R L * d := by
  have mult := multiplicity (by omega : 0 < d) hB hn lo hR
  exact assemble (by omega) hn le mult (degree_y hd hn hq hi pos mult hL)

end Cryptix.CertiAkita.V7
