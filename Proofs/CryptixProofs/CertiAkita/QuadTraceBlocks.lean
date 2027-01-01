import CryptixProofs.CertiAkita.QuadTraceData

/-!
# Quadratic recovery from the antisymmetric coefficient pair

For a shift k·n, the contributing coefficients have the same residue
modulo n. Moving from a right block a to the left block a+k introduces
one minus sign exactly when the sum crosses block four.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadTrace

variable {F : Type*} [Field F] {n : ℕ}

theorem psi_zero (L : Slots F n) (i : Fin n) : psi L 0 i = (L i).1.re := rfl
theorem psi_one (L : Slots F n) (i : Fin n) :
    psi L 1 i = (L i).1.im + (L i).2.im := rfl
theorem psi_two (L : Slots F n) (i : Fin n) : psi L 2 i = (L i).2.re := rfl
theorem psi_three (L : Slots F n) (i : Fin n) :
    psi L 3 i = (L i).2.im - (L i).1.im := rfl

def shiftBlock (P : Packed F n) (k a : Fin 4) (i : Fin n) : F :=
  if h : a.val+k.val < 4 then P ⟨a.val+k.val,h⟩ i
  else -P ⟨a.val+k.val-4,by omega⟩ i

def lane (P Q : Packed F n) (k : Fin 4) (i : Fin n) : F :=
  ∑ a : Fin 4, shiftBlock P k a i * Q a i

def coeff (P Q : Packed F n) (k : Fin 4) : F := ∑ i, lane P Q k i

def normalized (P Q : Packed F n) : E F :=
  ⟨coeff P Q 0,(coeff P Q 1 - coeff P Q 3) / 2⟩

theorem lane_zero (P Q : Packed F n) (i : Fin n) :
    lane P Q 0 i = P 0 i * Q 0 i + P 1 i * Q 1 i + P 2 i * Q 2 i + P 3 i * Q 3 i := by
  rw [lane,Fin.sum_univ_four]
  rfl

theorem lane_one (P Q : Packed F n) (i : Fin n) :
    lane P Q 1 i = P 1 i * Q 0 i + P 2 i * Q 1 i + P 3 i * Q 2 i + (-P 0 i) * Q 3 i := by
  rw [lane,Fin.sum_univ_four]
  rfl

theorem lane_two (P Q : Packed F n) (i : Fin n) :
    lane P Q 2 i = P 2 i * Q 0 i + P 3 i * Q 1 i + (-P 0 i) * Q 2 i + (-P 1 i) * Q 3 i := by
  rw [lane,Fin.sum_univ_four]
  rfl

theorem lane_three (P Q : Packed F n) (i : Fin n) :
    lane P Q 3 i = P 3 i * Q 0 i + (-P 0 i) * Q 1 i + (-P 1 i) * Q 2 i +
      (-P 2 i) * Q 3 i := by
  rw [lane,Fin.sum_univ_four]
  rfl

theorem lane_real (L R : Slots F n) (i : Fin n) :
    lane (psi L) (psi R) 0 i = ((L i).1 * (R i).1 + (L i).2 * (R i).2).re := by
  simp only [lane_zero,psi_zero,psi_one,psi_two,psi_three,
    QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul]
  ring

theorem lane_imag (L R : Slots F n) (i : Fin n) :
    lane (psi L) (psi R) 1 i - lane (psi L) (psi R) 3 i =
      ((L i).1 * (R i).1 + (L i).2 * (R i).2).im * 2 := by
  simp only [lane_one,lane_three,psi_zero,psi_one,psi_two,psi_three,
    QuadraticAlgebra.im_add,QuadraticAlgebra.im_mul]
  ring

theorem coeff_real (L R : Slots F n) :
    coeff (psi L) (psi R) 0 = (dot L R).re := by
  change _ = QuadraticAlgebra.reₗ (2 : F) 0
    (∑ i, ((L i).1 * (R i).1 + (L i).2 * (R i).2))
  rw [coeff,map_sum]
  exact Finset.sum_congr rfl fun i _ => lane_real L R i

theorem coeff_imag (L R : Slots F n) :
    coeff (psi L) (psi R) 1 - coeff (psi L) (psi R) 3 = (dot L R).im * 2 := by
  change _ = QuadraticAlgebra.imₗ (2 : F) 0
    (∑ i, ((L i).1 * (R i).1 + (L i).2 * (R i).2)) * 2
  rw [coeff,coeff,← Finset.sum_sub_distrib,map_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => lane_imag L R i

theorem normalized_psi (two : (2 : F) ≠ 0) (L R : Slots F n) :
    normalized (psi L) (psi R) = dot L R := by
  apply QuadraticAlgebra.ext
  · exact coeff_real L R
  · exact (div_eq_iff two).mpr (coeff_imag L R)

theorem normalized_eq_recover (two : (2 : F) ≠ 0) (P Q : Packed F n) :
    normalized P Q = recover P Q := by
  have eq := normalized_psi two (decode P) (decode Q)
  rw [psi_decode two,psi_decode two] at eq
  exact eq

end Cryptix.CertiAkita.QuadTrace
