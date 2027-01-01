import CryptixProofs.CertiAkita.WideSupplyOpcode
import CryptixProofs.CertiAkita.WideSupplyLift

/-!
# Which high-byte demand occurs in each wide leaf

On an embedded row satisfying the wide residuals, slots 14 and 15
each receive at most one byte correction. The result identifies
the actual numerator and formal-fingerprint denominator when that
correction is added to the old neutral leaf. This does not apply
indicator simplifications at non-Boolean sumcheck points.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideSupply

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air
open Cryptix.CertiWHIR.Hop4Air (selCpuAlu selCpuMemExt selCpuIo selMem cpuMemExtResiduals)
open Cryptix.CertiWHIR.Blake2b512Air (coreSTSubSelectorResiduals coreBlake2bAirResiduals ShiftIn)
open Cryptix.CertiWHIR.Exec.Ext5AirSound (toZMod_injective coreGlobalSelector_partition
  sTSubSelector_partition)

open Cryptix.CertiWHIR.Exec.Ext5AirSound (toModel_injective)
open Cryptix.CertiFRI.Stark.Model (fpPoly)
open WideLimb (upperByte32 addressHigh)
open WideAir (E)
open scoped Classical

def demand (α β : E) (x : Goldilocks) : E × E :=
  (1,(α - busFingerprint β tagXor [GoldilocksExt5.embed x,0,GoldilocksExt5.embed x]) - 1)

/-- The active correction changes the old neutral leaf to a unit
demand for precisely the polynomial of the raw XOR bus entry. -/
theorem inserted (α β : E) (x : Goldilocks) :
    let p := WideAir.addPair (0,1) (demand α β x)
    p.1.toModel = 1 ∧ p.2.toModel = α.toModel - (fpPoly (encode (byte x))).eval β.toModel := by
  dsimp only [WideAir.addPair,demand]
  constructor
  · rw [GoldilocksExt5.toModel_add,GoldilocksExt5.toModel_zero,GoldilocksExt5.toModel_one,zero_add]
  · rw [GoldilocksExt5.toModel_add,GoldilocksExt5.toModel_sub,GoldilocksExt5.toModel_sub,
      GoldilocksExt5.toModel_one,fingerprint]
    ring

private theorem null_left (p : E × E) : WideAir.addPair (0,0) p = p := by
  have h (a : E) : (0:E) + a = a := by
    apply toModel_injective
    rw [GoldilocksExt5.toModel_add,GoldilocksExt5.toModel_zero,zero_add]
  exact Prod.ext (h p.1) (h p.2)

private theorem null_right (p : E × E) : WideAir.addPair p (0,0) = p := by
  have h (a : E) : a + (0:E) = a := by
    apply toModel_injective
    rw [GoldilocksExt5.toModel_add,GoldilocksExt5.toModel_zero,add_zero]
  exact Prod.ext (h p.1) (h p.2)

theorem gate_eq (α β : E) {gate : Goldilocks} {P : Prop}
    (h : Gate gate P) (x : Goldilocks) :
    WideAir.correction α β (GoldilocksExt5.embed gate) (GoldilocksExt5.embed x) =
      if P then demand α β x else (0,0) := by
  by_cases active : P
  · rw [ite_eq_left active,h.1 active]
    have mul (z : E) : (1:E) * z = z := by
      apply toModel_injective
      rw [GoldilocksExt5.toModel_mul,GoldilocksExt5.toModel_one,one_mul]
    exact Prod.ext rfl (mul _)
  · rw [ite_eq_right active,h.2 active]
    have mul (z : E) : (0:E) * z = 0 := by
      apply toModel_injective
      rw [GoldilocksExt5.toModel_mul,GoldilocksExt5.toModel_zero,zero_mul]
    exact Prod.ext rfl (mul _)

private theorem select {P Q : Prop} (apart : P → ¬Q) (u v : E × E) :
    WideAir.addPair (if P then u else (0,0)) (if Q then v else (0,0)) =
      if P then u else if Q then v else (0,0) := by
  by_cases on : P
  · rw [ite_eq_left on,ite_eq_left on,ite_eq_right (apart on),null_right]
  · rw [ite_eq_right on,ite_eq_right on,null_left]

variable {w : Row}

theorem enabled_cpu (on : enabled w) : cpuOn w := .inr (.inl on.1)

theorem Selectors.slot14 (h : Selectors w) (α β : E) :
    WideAir.slot14 α β (liftRow w) =
      if enabled w then demand α β (upperByte32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8))
      else if cell w then demand α β (addressHigh (w 0 0) (w 0 1) (w 0 2))
      else (0,0) := by
  rw [WideAir.slot14,lift_delta_gate,lift_cell,lift_delta,lift_address,
    gate_eq α β h.delta_gate,gate_eq α β h.cell_gate]
  exact select (fun on => h.exclusive (enabled_cpu on)) _ _

theorem Selectors.slot15 (h : Selectors w) (α β : E) :
    WideAir.slot15 α β (liftRow w) =
      if cpuOn w then demand α β (upperByte32 (w 1 0) (w 1 12) (w 1 13) (w 1 14))
      else if cell w then demand α β (upperByte32 (w 0 3) (w 0 4) (w 0 5) (w 0 6))
      else (0,0) := by
  rw [WideAir.slot15,lift_cpu,lift_cell,lift_step,lift_time,
    gate_eq α β h.cpu_gate,gate_eq α β h.cell_gate]
  exact select h.exclusive _ _

end Cryptix.CertiAkita.WideSupply
