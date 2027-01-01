import Cryptix.CertiAkita.QuadMatrixCommit
import CryptixProofs.CertiAkita.QuadField
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.BigOperators.Fin

/-!
# The eight balanced planes of a direct coefficient

The executable uses the residue of a signed radix-65536 digit. Its
centered representative ranges from −32768 through 32767. We prove
recomposition both for the executable gadget row and for its power
sum over the p275 field.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadMatrixCommit

open QuadField (p F K scalar)

def signed (x : F) (i : Fin 8) : ℤ := (scalar (digit x i.val)).valMinAbs

theorem signed_cast (x : F) (i : Fin 8) :
    (signed x i : K) = scalar (digit x i.val) :=
  ZMod.coe_valMinAbs _

theorem signed_bound (x : F) (i : Fin 8) :
    -32768 ≤ signed x i ∧ signed x i ≤ 32767 := by
  obtain ⟨u,lt,eq⟩ := Gadget.balanced_mem 32768 8 x i.val (by decide)
  have center : signed x i = (u : ℤ) - 32768 := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    constructor
    · rw [digit,eq,QuadField.scalar_sub,QuadField.scalar_nat,QuadField.scalar_nat,
        Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,Nat.cast_ofNat]
    · have wide : (65536 : ℤ) < (p : ℤ) := by decide +kernel
      constructor <;> omega
  rw [center]
  omega

theorem digit_zero (i : Fin 8) : digit 0 i.val = 0 := by
  exact (by decide +kernel : ∀ j : Fin 8, digit 0 j.val = 0) i

theorem digit_past (x : F) {i : ℕ} (late : 8 ≤ i) : digit x i = 0 :=
  Gadget.balanced_past 32768 8 x i late

theorem decode_digit (x : F) : Gadget.decode (Fin.ofNat p 65536) 8 (digit x) = x :=
  Gadget.decode_balanced 32768 8 x (by decide) (by decide +kernel)

private theorem decode_sum (b : F) (n : ℕ) (f : ℕ → F) :
    scalar (Gadget.decode b n f) =
      ∑ i : Fin n, scalar b ^ i.val * scalar (f i.val) := by
  induction n generalizing f with
  | zero => rw [Gadget.decode,QuadField.scalar_zero,Finset.univ_eq_empty,Finset.sum_empty]
  | succ n ih =>
    rw [Gadget.decode,QuadField.scalar_add,QuadField.scalar_mul,ih,Fin.sum_univ_succ,
      Fin.val_zero,pow_zero,one_mul,Finset.mul_sum]
    apply congrArg (scalar (f 0) + ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ,pow_succ',mul_assoc]

theorem recompose (x : F) :
    (∑ i : Fin 8, (65536 : K) ^ i.val * (signed x i : K)) = scalar x := by
  have eq := decode_sum (Fin.ofNat p 65536) 8 (digit x)
  rw [decode_digit,QuadField.scalar_nat,Nat.cast_ofNat] at eq
  simp only [signed_cast]
  exact eq.symm

end Cryptix.CertiAkita.QuadMatrixCommit
