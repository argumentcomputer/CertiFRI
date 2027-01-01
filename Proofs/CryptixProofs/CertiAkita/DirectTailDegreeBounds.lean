import CryptixProofs.CertiAkita.DirectTailDegreeEnergy

/-!
# Two sufficient bounds for an integer energy check

For a column with the intended layout we account separately for
the response, the two mixed-radix regions and the binary suffix.
For an arbitrary recovered column a single much weaker bound
suffices to rule out wraparound. In that case the checked energy
itself bounds the square of every recovered coefficient.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sum

open QuadField (F p)

def Bands (a : Profile) (u : Array F) :=
  (∀ i, i < 262144 → magnitude u i ≤ height a) ∧
  (∀ i, i < 4096*blocks a → magnitude u (262144+i) ≤ 32768) ∧
  (∀ i, i < 32768*blocks a → magnitude u (262144+4096*blocks a+i) ≤ 8) ∧
  (∀ i, i < 73728 → magnitude u (262144+36864*blocks a+i) ≤ 1)

private theorem segment (f : ℕ → ℕ) {n r : ℕ} (ok : ∀ i, i < n → f i ≤ r) :
    (∑ i ∈ Finset.range n, f i ^ 2) ≤ n*r^2 := by
  calc
    _ ≤ ∑ _i ∈ Finset.range n, r^2 := Finset.sum_le_sum fun i hi =>
      Nat.pow_le_pow_left (ok i (Finset.mem_range.mp hi)) _
    _ = _ := by rw [Finset.sum_const,Finset.card_range,smul_eq_mul]

theorem bands_bound (a : Profile) (u : Array F) (size : u.size = active a) (ok : Bands a u) :
    actualEnergy u ≤ maxEnergy a := by
  obtain ⟨z,e,t,b⟩ := ok
  have main : 262144 + 36864*blocks a = 262144 + 4096*blocks a + 32768*blocks a :=
    by omega
  have bits := segment (fun i => magnitude u (262144 + 36864*blocks a + i)) b
  rw [one_pow,mul_one] at bits
  rw [actualEnergy,size,active,Finset.sum_range_add,maxEnergy]
  apply Nat.add_le_add _ bits
  rw [main,Finset.sum_range_add,Finset.sum_range_add]
  exact Nat.add_le_add (Nat.add_le_add (segment (magnitude u) z)
    (segment (fun i => magnitude u (262144+i)) e))
      (segment (fun i => magnitude u (262144+4096*blocks a+i)) t)

theorem cube_room (a : Profile) : active a ≤ 2^Tail.variables a ∧ 2^Tail.variables a ≤ 2^22 := by
  cases a <;> decide +kernel

theorem cap_small (a : Profile) : maxEnergy a < 2^64 ∧ maxEnergy a < p := by
  cases a <;> decide +kernel

theorem bands_iff (h : Header) (u : Array F) (size : u.size = active h.a)
    (ok : Bands h.a u) (cap : h.energy ≤ maxEnergy h.a) :
    EnergyHolds h u ↔ actualEnergy u = h.energy := by
  have small := (cap_small h.a).2
  exact energy_iff h u (size.trans_le (cube_room h.a).1)
    ((bands_bound h.a u size ok).trans_lt small) (cap.trans_lt small)

def Weak (u : Array F) := ∀ i, i < u.size → magnitude u i ≤ 2^53-1

theorem weak_small (u : Array F) (size : u.size ≤ 2^22) (weak : Weak u) :
    actualEnergy u < p :=
  (segment (magnitude u) weak).trans_lt
    ((Nat.mul_le_mul_right _ size).trans_lt (by decide +kernel : 2^22*(2^53-1)^2 < p))

theorem weak_iff (h : Header) (u : Array F) (room : u.size ≤ 2^Tail.variables h.a)
    (weak : Weak u) (cap : h.energy ≤ maxEnergy h.a) :
    EnergyHolds h u ↔ actualEnergy u = h.energy :=
  energy_iff h u room (weak_small u (room.trans (cube_room h.a).2) weak)
    (cap.trans_lt (cap_small h.a).2)

theorem magnitude_square (u : Array F) (i : ℕ) : magnitude u i ^ 2 ≤ actualEnergy u := by
  by_cases live : i < u.size
  · exact Finset.single_le_sum (f:=fun j => magnitude u j ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr live)
  rw [magnitude,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega),
    Option.getD_none,QuadField.scalar_zero,ZMod.valMinAbs_zero]
  exact Nat.zero_le _

theorem weak_recovery (h : Header) (u : Array F) (room : u.size ≤ 2^Tail.variables h.a)
    (weak : Weak u) (cap : h.energy ≤ maxEnergy h.a) (ok : EnergyHolds h u) :
    actualEnergy u = h.energy ∧ ∀ i, magnitude u i ≤ h.energy.sqrt := by
  have eq := (weak_iff h u room weak cap).mp ok
  refine ⟨eq,fun i => Nat.le_sqrt.mpr ?_⟩
  rw [← sq,← eq]
  exact magnitude_square u i

end Cryptix.CertiAkita.Direct.Tail.Sum
