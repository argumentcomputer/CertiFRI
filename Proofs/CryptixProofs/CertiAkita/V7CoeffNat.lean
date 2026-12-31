import CryptixProofs.CertiFRI.Exec.SoundnessSponge

/-!
# Sharp degree estimates for the layout-8 FRI profiles

The multiplicity is integral. First bound that integer by R, then
multiply by the rounded agreement threshold. The affine estimate for
the Y degree is checked at d = 256 and its slope controls every larger
degree. This retains the single rounding increment in the threshold.
-/

namespace Cryptix.CertiAkita.V7

open Cryptix.CertiFRI.CurveListCAProof

variable {n d A B p q R L : ℕ}

theorem multiplicity (hd : 0 < d) (hB : 0 < B) (hn : n = B*d)
    (lo : p*n ≤ q*A) (ratio : 2*q^2 < R*(B*p^2-q^2)) :
    gsMult n d A ≤ R := by
  let gap := B*p^2-q^2
  have gap_pos : 0 < gap := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) ratio)
  have add_gap : gap + q^2 = B*p^2 := Nat.sub_add_cancel (by unfold gap at gap_pos;omega)
  have den : gap * (d*n) ≤ q^2 * (A^2 - n*(d-1)) := by
    rw [Nat.mul_sub_left_distrib]
    apply Nat.le_sub_of_add_le
    calc
      _ ≤ gap * (d*n) + q^2 * (n*d) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) _
      _ = (gap + q^2) * (d*n) := by ring
      _ = (p*n)^2 := by rw [add_gap,hn];ring
      _ ≤ (q*A)^2 := Nat.pow_le_pow_left lo 2
      _ = _ := by rw [mul_pow]
  have npos : 0 < n := hn.symm ▸ Nat.mul_pos hB hd
  have strict : 2*(d-1)*n < R*(A^2-n*(d-1)) := by
    apply Nat.lt_of_mul_lt_mul_left (a := q^2)
    calc
      _ ≤ q^2 * (2*d*n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      _ = (2*q^2)*(d*n) := by ring
      _ < (R*gap)*(d*n) := Nat.mul_lt_mul_of_pos_right ratio (Nat.mul_pos hd npos)
      _ = R*(gap*(d*n)) := Nat.mul_assoc ..
      _ ≤ R*(q^2*(A^2-n*(d-1))) := Nat.mul_le_mul_left _ den
      _ = _ := by ring
  have positive : 0 < A^2-n*(d-1) :=
    Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) strict)
  exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul positive).mpr strict)

theorem y_numerator (hd : 256 ≤ d) (hn : n = B*d) (hq : 0 < q)
    (hi : q*(A-1) < p*n) (pos : 1 ≤ A)
    (ratio : R*(p*B*256+q) ≤ (L+1)*q*(256-1)) :
    R*A ≤ (L+1)*(d-1) := by
  have rounded : q*A ≤ p*B*d+q := by
    have h := Nat.add_le_add_right hi.le q
    rw [hn,←Nat.mul_assoc] at h
    rwa [show q*A = q*(A-1)+q by rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]]
  let m := R*p*B
  let c := (L+1)*q
  have base : m*256 + R*q ≤ c*255 := by
    unfold m c
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc] at ratio
    exact ratio
  have slope : m ≤ c := by omega
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    q*(R*A) = R*(q*A) := by ring
    _ ≤ R*(p*B*d+q) := Nat.mul_le_mul_left _ rounded
    _ = m*d + R*q := by unfold m;ring
    _ = (m*256+R*q) + m*(d-256) := by
      rw [Nat.add_right_comm,←Nat.mul_add,Nat.add_sub_of_le hd]
    _ ≤ c*255 + c*(d-256) := Nat.add_le_add base (Nat.mul_le_mul_right _ slope)
    _ = c*(d-1) := by rw [←Nat.mul_add,show 255+(d-256) = d-1 by omega]
    _ = q*((L+1)*(d-1)) := by unfold c;ring

theorem degree_y (hd : 256 ≤ d) (hn : n = B*d) (hq : 0 < q)
    (hi : q*(A-1) < p*n) (pos : 1 ≤ A) (mult : gsMult n d A ≤ R)
    (ratio : R*(p*B*256+q) ≤ (L+1)*q*(256-1)) :
    gsDegY n d A ≤ L := by
  have bound := (Nat.mul_le_mul_right A mult).trans (y_numerator hd hn hq hi pos ratio)
  have nz : 0 < gsMult n d A * A := Nat.mul_pos (Nat.succ_pos _) pos
  rw [gsDegY,ite_eq_right (by omega),gsDegX]
  apply Nat.le_of_lt_succ
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < d-1)).mpr
    ((Nat.sub_lt nz (by decide : 0 < 1)).trans_le bound)

end Cryptix.CertiAkita.V7
