import CryptixProofs.CertiAkita.LinkLiftData

/-!
# No signed wraparound in the diagonal table

For each fixed bit sum a left bit can pair with at most one right bit.
For a fixed output component k the sum of the component factors is
13 − 2k. These independent bounds give the exact uniform budget used
below, including both endpoints of the signed cell range.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkLift

open Cryptix.CertiFRI.P3

private theorem sum_bound {T : Type*} [Fintype T] (f : T → ℤ) (n : ℕ)
    (h : ∀ i, (f i).natAbs ≤ n) :
    (∑ i, f i).natAbs ≤ Fintype.card T * n := by
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : T, n := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

theorem digit_bound (x : Fp5Model) (a : Fin 5) (u : Fin 64) :
    (digit x a u).natAbs ≤ 1 := by
  rw [digit_eq]
  split <;> decide

private theorem pair_bound (x y : Fp5Model) (a b : Fin 5) (u : Fin 64) (t : Fin 127) :
    (∑ v : Fin 64, if degree u v = t then digit x a u * digit y b v else 0).natAbs ≤ 1 := by
  by_cases live : ∃ v, degree u v = t
  · obtain ⟨v,hv⟩ := live
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · rw [ite_eq_left hv,Int.natAbs_mul]
      exact Nat.mul_le_mul (digit_bound ..) (digit_bound ..)
    · intro w _ ne
      have different : degree u w ≠ t := by
        intro h
        have same := congrArg Fin.val (h.trans hv.symm)
        apply ne
        exact Fin.ext (Nat.add_left_cancel same)
      rw [ite_eq_right different]
  · have none (v : Fin 64) : degree u v ≠ t := fun h => live ⟨v,h⟩
    simp [none]

theorem convolution_bound (x y : Fp5Model) (a b : Fin 5) (t : Fin 127) :
    (convolution x y a b t).natAbs ≤ 64 := by
  unfold convolution
  exact (sum_bound _ 1 (fun u => pair_bound x y a b u t)).trans (by simp)

def mass (k : Fin 5) : ℕ :=
  ∑ a : Fin 5, ∑ b : Fin 5, if slot a b = k then (factor a b).natAbs else 0

theorem mass_eq : ∀ k : Fin 5, mass k = 13 - 2*k.val := by decide +kernel

theorem kernel_bound (x y : Fp5Model) (k : Fin 5) (t : Fin 127) :
    (kernel x y k t).natAbs ≤ 13 * 64 := by
  have small : mass k ≤ 13 := by rw [mass_eq]; omega
  refine le_trans ?_ (Nat.mul_le_mul_right 64 small)
  unfold kernel mass
  rw [Finset.sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  unfold block
  split
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (convolution_bound ..)
  · simp

variable {I J : Type*} [Fintype I] [Fintype J] {Y : I → J → ℤ}

theorem D_bound (A : I → Fp5Model) (B : J → Fp5Model)
    (cells : Fintype.card I * Fintype.card J ≤ 2^32)
    (small : ∀ i j, (Y i j).natAbs ≤ 2^85) (k : Fin 5) (t : Fin 127) :
    (D Y A B k t).natAbs ≤ cap := by
  unfold D cap
  calc
    _ ≤ Fintype.card I * (Fintype.card J * (2^85 * (13 * 64))) := by
      apply sum_bound
      intro i
      apply sum_bound
      intro j
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (small i j) (kernel_bound ..)
    _ = 2^85 * (Fintype.card I * Fintype.card J) * 13 * 64 := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right 64 (Nat.mul_le_mul_right 13 (Nat.mul_le_mul_left _ cells))

theorem cap_lt : cap < Fp128.q / 2 := by decide +kernel

theorem centered {z : ℤ} (h : z.natAbs ≤ cap) : (z : K).valMinAbs = z := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  have bound := cap_lt
  exact ⟨rfl,by constructor <;> omega⟩

theorem unique {x y : ℤ} (hx : x.natAbs ≤ cap) (hy : y.natAbs ≤ cap)
    (same : (x : K) = (y : K)) : x = y := by
  exact (centered hx).symm.trans ((congrArg ZMod.valMinAbs same).trans (centered hy))

theorem centered_D (A : I → Fp5Model) (B : J → Fp5Model)
    (cells : Fintype.card I * Fintype.card J ≤ 2^32)
    (small : ∀ i j, (Y i j).natAbs ≤ 2^85) (k : Fin 5) (t : Fin 127) :
    (D Y A B k t : K).valMinAbs = D Y A B k t :=
  centered (D_bound A B cells small k t)

end Cryptix.CertiAkita.LinkLift
