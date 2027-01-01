import CryptixProofs.CertiAkita.QuadTraceRawCancel
import CryptixProofs.CertiAkita.QuadTraceRawOffsets

/-!
# The raw sum over 8j±1 equals the scaled quadratic projection

Only addresses 0, n, 2n and 3n survive the residue split. Contributions
from 2n cancel, and the other three give the constant and antisymmetric
coordinates. For n a power of two in odd characteristic the factor 2n
can be canceled, so the raw trace check determines its scalar uniquely.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadTrace

variable {F : Type*} [Field F] {n : ℕ}

theorem raw_support (hn : 0 < n) (power : ∃ s : ℕ, n = 2^s) (two : (2 : F) ≠ 0)
    (C : Fin (4*n) → F) (k : Fin (4*n)) :
    rawTrace C k = ∑ a : Fin 4, C (offset hn a) * rawBasis (offset hn a).val k := by
  rw [raw_sum,← Equiv.sum_comp (finProdFinEquiv (m := 4) (n := n)),
    Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single_of_mem (⟨0,hn⟩ : Fin n) (Finset.mem_univ _)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have same : finProdFinEquiv (a,(⟨0,hn⟩ : Fin n)) = offset hn a := by
      change blockIndex a ⟨0,hn⟩ = offset hn a
      apply Fin.ext
      rw [blockIndex_val,offset_val,Nat.add_zero]
    rw [same]
  · intro i _ ne
    refine Finset.sum_eq_zero fun a _ => ?_
    have off : ¬ n ∣ (blockIndex a i).val := by
      intro divides
      have zero := Nat.dvd_iff_mod_eq_zero.mp divides
      rw [blockIndex_val,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt i.isLt] at zero
      exact ne (Fin.ext zero)
    change C (blockIndex a i) * rawBasis (blockIndex a i).val k = 0
    rw [rawBasis_zero_of_not_dvd hn power two _ off,mul_zero]

private theorem indicator (k : Fin (4*n)) (e : ℕ) (x : F) :
    (if k.val = e then x else 0) = x * mask k e := by
  unfold mask
  split <;> simp

private theorem normalize (two : (2 : F) ≠ 0) (m x y z w a b c : F) :
    x * (m * (a+a)) + y * (m * (b-c)) + z * 0 + w * (m * (c-b)) =
      2*m * (x*a + ((y-w)/2)*b - ((y-w)/2)*c) := by
  calc
    _ = m * (2*(x*a) + (y-w)*(b-c)) := by ring
    _ = m * (2*(x*a) + ((y-w)/2)*2*(b-c)) := by rw [div_mul_cancel₀ _ two]
    _ = _ := by ring

theorem raw_eq_scale (hn : 0 < n) (power : ∃ s : ℕ, n = 2^s)
    (two : (2 : F) ≠ 0) (C : Fin (4*n) → F) :
    rawTrace C = scaleTrace C hn := by
  funext k
  have p0 : (offset hn 0).val = 0 := Nat.zero_mul n
  have p1 : (offset hn 1).val = n := Nat.one_mul n
  have p2 : (offset hn 2).val = 2*n := rfl
  have p3 : (offset hn 3).val = 3*n := rfl
  rw [raw_support hn power two,Fin.sum_univ_four,p0,p1,p2,p3,
    raw_zero hn,raw_one hn,raw_two hn,raw_three hn,
    scaleTrace,embed,indicator,indicator,indicator,project,Nat.cast_mul,Nat.cast_ofNat]
  exact normalize two _ _ _ _ _ _ _ _

theorem raw_psi (hn : 0 < n) (power : ∃ s : ℕ, n = 2^s)
    (two : (2 : F) ≠ 0) (L R : Slots F n) :
    rawTrace (convolution (flatten (psi L)) (sigmaNeg (flatten (psi R)))) =
      fun k => ((2*n : ℕ) : F) * embed (dot L R) k := by
  rw [raw_eq_scale hn power two]
  funext k
  rw [scaleTrace,project_psi hn two]

theorem scale_ne_zero (power : ∃ s : ℕ, n = 2^s) (two : (2 : F) ≠ 0) :
    ((2*n : ℕ) : F) ≠ 0 := by
  obtain ⟨s,rfl⟩ := power
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_ne_zero two (pow_ne_zero _ two)

theorem raw_check_iff (hn : 0 < n) (power : ∃ s : ℕ, n = 2^s)
    (two : (2 : F) ≠ 0) (C : Fin (4*n) → F) (z : E F) :
    rawTrace C = (fun k => ((2*n : ℕ) : F) * embed z k) ↔ project hn C = z := by
  rw [raw_eq_scale hn power two]
  constructor
  · intro same
    apply embed_injective hn
    funext k
    exact mul_left_cancel₀ (scale_ne_zero power two) (congrFun same k)
  · rintro rfl
    rfl

end Cryptix.CertiAkita.QuadTrace
