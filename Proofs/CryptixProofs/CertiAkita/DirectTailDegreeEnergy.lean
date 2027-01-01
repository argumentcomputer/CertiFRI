import CryptixProofs.CertiAkita.DirectTailDegreeBatch

/-!
# Integer interpretation of the field energy

The field equation alone is modular. Truncate the zero-padded
cube sum to the observed array, then recover the integer identity
when the actual and declared sums both lie below the modulus.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sum

open QuadField (F K L model p)
open Product (cell)

def magnitude (u : Array F) (i : ℕ) :=
  (QuadField.scalar (u.getD i 0)).valMinAbs.natAbs

def actualEnergy (u : Array F) :=
  ∑ i ∈ Finset.range u.size, magnitude u i ^ 2

private theorem abs_cast (a : ℤ) : ((a.natAbs^2 : ℕ) : K) = (a : K)^2 := by
  have eq := congrArg (fun z : ℤ => (z : K)) (Int.natAbs_sq a)
  simp only [Int.cast_pow,Int.cast_natCast] at eq
  rw [Nat.cast_pow,eq]

theorem energy_cell (u : Array F) (i : ℕ) :
    cell u i ^ 2 = algebraMap K L ((magnitude u i ^ 2 : ℕ) : K) := by
  rw [magnitude,abs_cast,ZMod.coe_valMinAbs,map_pow,cell]

variable (h : Header) (u : Array F)

theorem energy_model (room : u.size ≤ 2^Tail.variables h.a) :
    energy h u = algebraMap K L (actualEnergy u : K) := by
  let extra := 2^Tail.variables h.a - u.size
  have trim : (∑ i ∈ Finset.range extra, cell u (u.size+i) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [cell,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega),
      Option.getD_none,QuadField.scalar_zero,map_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [energy,Fin.sum_univ_eq_sum_range (fun i => cell u i ^ 2),
    show 2^Tail.variables h.a = u.size + extra from (Nat.add_sub_of_le room).symm,
    Finset.sum_range_add,trim,add_zero,actualEnergy,Nat.cast_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => energy_cell u i

theorem energy_iff (room : u.size ≤ 2^Tail.variables h.a)
    (actual : actualEnergy u < p) (declared : h.energy < p) :
    EnergyHolds h u ↔ actualEnergy u = h.energy := by
  rw [EnergyHolds,energy_model h u room,Reduction.Projection.scalar,
    QuadField.model_embed,QuadField.scalar_nat]
  constructor
  · intro same
    have eq := congrArg ZMod.val ((algebraMap K L).injective same)
    rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt actual,
      Nat.mod_eq_of_lt declared] at eq
  · intro same
    rw [same]

end Cryptix.CertiAkita.Direct.Tail.Sum
