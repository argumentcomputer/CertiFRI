import CryptixProofs.CertiAkita.WideSupplySelector

/-!
# Wide gates and byte expressions on embedded trace rows

The actual extension-field lookup expressions agree with the four
base-row quantities checked against the exact XOR bus. This statement
is pointwise on trace rows. The sumcheck point can still lie outside
the embedded base field.
-/

namespace Cryptix.CertiAkita.WideSupply

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air
open Cryptix.CertiWHIR.Hop4Air (selCpuAlu selCpuMemExt selCpuIo selMem cpuMemExtResiduals)
open Cryptix.CertiWHIR.Blake2b512Air (coreSTSubSelectorResiduals coreBlake2bAirResiduals ShiftIn)
open Cryptix.CertiWHIR.Exec.Ext5AirSound (toZMod_injective coreGlobalSelector_partition
  sTSubSelector_partition)

open Cryptix.CertiWHIR.Exec.Ext5AirSound
  (toModel_injective toModel_embed busFingerprint_toModel_eq_fpPoly)
open Cryptix.CertiFRI.Stark.Model (fpPoly)

def liftRow (w : Row) : MacroRow GoldilocksExt5 := fun i j => GoldilocksExt5.embed (w i j)

private theorem up_add (a b : Goldilocks) :
    GoldilocksExt5.embed (a+b) = GoldilocksExt5.embed a + GoldilocksExt5.embed b := by
  apply toModel_injective
  rw [toModel_embed,Goldilocks.toZMod_add,GoldilocksExt5.toModel_add,toModel_embed,toModel_embed]
  exact map_add Fp5Model.embedHom _ _

private theorem up_sub (a b : Goldilocks) :
    GoldilocksExt5.embed (a-b) = GoldilocksExt5.embed a - GoldilocksExt5.embed b := by
  apply toModel_injective
  rw [toModel_embed,Goldilocks.toZMod_sub,GoldilocksExt5.toModel_sub,toModel_embed,toModel_embed]
  exact map_sub Fp5Model.embedHom _ _

private theorem up_mul (a b : Goldilocks) :
    GoldilocksExt5.embed (a*b) = GoldilocksExt5.embed a * GoldilocksExt5.embed b := by
  apply toModel_injective
  rw [toModel_embed,Goldilocks.toZMod_mul,GoldilocksExt5.toModel_mul,toModel_embed,toModel_embed]
  exact map_mul Fp5Model.embedHom _ _

theorem lift_core (w : Row) : selTCore (liftRow w) = GoldilocksExt5.embed (selTCore w) := by
  rw [selTCore,selTCore,up_sub,up_sub,up_sub]
  rfl

theorem lift_mode (w : Row) (j : Fin 13) :
    selTCore (liftRow w) * selTSub (liftRow w) j = GoldilocksExt5.embed (mode w j) := by
  rw [mode,up_mul,lift_core]
  rfl

theorem lift_cpu (w : Row) : WideAir.cpu (liftRow w) = GoldilocksExt5.embed (stepGate w) := by
  rw [WideAir.cpu,selCpuAlu,selCpuMemExt,selCpuIo,lift_mode,lift_mode,lift_mode,
    stepGate,up_add,up_add]
  rfl

theorem lift_flag (w : Row) : WideAir.enabled (liftRow w) = GoldilocksExt5.embed (memFlag w) := by
  rw [WideAir.enabled,memFlag,up_add,up_add,up_add,up_add]
  rfl

theorem lift_delta_gate (w : Row) :
    selCpuMemExt (liftRow w) * WideAir.enabled (liftRow w) = GoldilocksExt5.embed (deltaGate w) := by
  rw [selCpuMemExt,lift_mode,lift_flag,deltaGate,up_mul]
  rfl

theorem lift_cell (w : Row) : selMem (liftRow w) = GoldilocksExt5.embed (selMem w) :=
  lift_mode w 4

theorem lift_upper (x a b c : Goldilocks) :
    WideAir.upper (GoldilocksExt5.embed x) (GoldilocksExt5.embed a)
        (GoldilocksExt5.embed b) (GoldilocksExt5.embed c) =
      GoldilocksExt5.embed (WideLimb.upperByte32 x a b c) := by
  rw [WideAir.upper,WideLimb.upper_eq,WideLimb.wordHigh,WideLimb.pack3,WideLimb.pack2,
    up_mul,up_sub,up_add,up_add,up_mul,up_mul]
  rfl

theorem lift_step (w : Row) :
    WideAir.step (liftRow w) =
      GoldilocksExt5.embed (WideLimb.upperByte32 (w 1 0) (w 1 12) (w 1 13) (w 1 14)) :=
  lift_upper _ _ _ _

theorem lift_delta (w : Row) :
    WideAir.delta (liftRow w) =
      GoldilocksExt5.embed (WideLimb.upperByte32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8)) := by
  rw [← lift_upper,up_sub]
  rfl

theorem lift_address (w : Row) :
    WideAir.address (liftRow w) =
      GoldilocksExt5.embed (WideLimb.addressHigh (w 0 0) (w 0 1) (w 0 2)) := by
  rw [WideAir.address,WideLimb.address_eq,WideLimb.wordHigh,WideLimb.pack2,
    up_mul,up_sub,up_add,up_mul]
  rfl

theorem lift_time (w : Row) :
    WideAir.finalTime (liftRow w) =
      GoldilocksExt5.embed (WideLimb.upperByte32 (w 0 3) (w 0 4) (w 0 5) (w 0 6)) :=
  lift_upper _ _ _ _

theorem fingerprint (β : GoldilocksExt5) (x : Goldilocks) :
    (busFingerprint β tagXor [GoldilocksExt5.embed x,0,GoldilocksExt5.embed x]).toModel =
      (fpPoly (encode (byte x))).eval β.toModel := by
  rw [busFingerprint_toModel_eq_fpPoly]
  refine congrArg (fun l : List Fp5Model => (fpPoly l).eval β.toModel) ?_
  simp only [List.map_cons,List.map_nil,toModel_embed]
  rfl

end Cryptix.CertiAkita.WideSupply
