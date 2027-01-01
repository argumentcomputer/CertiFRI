import CryptixProofs.CertiAkita.LinkLift

/-!
# Centered representation of an honest AIR cell

The CPU table uses one canonical Goldilocks word per cell. Subtract
the Goldilocks modulus above its midpoint and cast this signed value
to fp128. Multiplying by four still leaves a unique small lift.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkLift

open Cryptix.CertiFRI.P3

def encodeCell (x : GoldilocksField) : K := (x.valMinAbs : K)

theorem encode_word (x : Goldilocks) :
    encodeCell x.toZMod =
      if x.toNat ≤ Goldilocks.order / 2 then (x.toNat : K)
      else -((Goldilocks.order - x.toNat : ℕ) : K) := by
  have value : x.toZMod.val = x.toNat := ZMod.val_natCast_of_lt x.toNat_lt_order
  rw [encodeCell,ZMod.valMinAbs_def_pos,value]
  split
  · rw [Int.cast_natCast]
  · rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      Nat.cast_sub (Nat.le_of_lt x.toNat_lt_order),neg_sub]

theorem cell_bound (x : GoldilocksField) : (4 * x.valMinAbs).natAbs ≤ 2^85 := by
  have small := ZMod.natAbs_valMinAbs_le x
  have width : Goldilocks.order / 2 < 2^63 := by decide
  omega

theorem cell_cast (x : GoldilocksField) :
    ((4 * x.valMinAbs : ℤ) : K) = 4 * encodeCell x := by
  rw [encodeCell,Int.cast_mul,Int.cast_ofNat]

theorem cell_small (x : GoldilocksField) : LinkSign.Small (4 * encodeCell x) :=
  ⟨_,cell_bound x,cell_cast x⟩

theorem gold_encodeCell (x : GoldilocksField) :
    gold (encodeCell x) = Fp5Model.embedHom x := by
  have embed : (x.valMinAbs : Fp5Model) = Fp5Model.embedHom x := by
    rw [← map_intCast Fp5Model.embedHom,ZMod.coe_valMinAbs]
  rw [gold_eq (cell_bound x) (cell_cast x),Int.cast_mul,Int.cast_ofNat,embed,
    div_eq_iff four_ne,mul_comm]

theorem encodeCell_injective : Function.Injective encodeCell := by
  intro x y eq
  apply Fp5Model.embedHom_injective
  rw [← gold_encodeCell,← gold_encodeCell,eq]

end Cryptix.CertiAkita.LinkLift
