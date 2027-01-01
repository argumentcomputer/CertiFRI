import CryptixProofs.CertiWHIR.Exec.DagCheck.Core

/-!
# Certified Static Checker for `CoreChipAir` v2 DAG Residuals & `OUT_AIR_RHS`

Zero-`sorry`, zero-custom-axiom static checker verifying:
1. **`coreChipV2Residuals_map`**: lightweight `FieldOpsHom` transport proving that evaluating
   `coreChipV2Residuals (EF := SPoly)` under `SPoly.eval env` equals
   `(coreChipV2Residuals inv2_32Ext5 inv2Ext5 inv256Ext5 ...).map GoldilocksExt5.toModel`.
2. **`checkCoreAirResidual` / `checkCoreAirResidual_sound`**: peels the 336-term `zeta`
   power-weighted residual sum rooted at `airReg` via `peelPowerSum` and verifies every
   term against `coreChipV2Residuals (EF := SPoly)` via `checkLinTermsSPolyEq`, proving exact
   equality with `evalCoreBankedAirResidual zHi wCur wShift (regs DagReg.zeta)`.
3. **`peelOutAirRhs` / `peelOutAirRhs_sound`**: peels the top-level `DagReg.outAirRhs`
   expression `eq(tauHi, zHi) * rAir + eq(rHiLu, zHi) * (lamNum * rLuNum + lamDen * rLuDen)`,
   certifying both `eqEval` chains via `checkEqEvalAny` and returning `(airReg, luNumReg, luDenReg)`
   for downstream composition (shared cleanly by both Direct Hop 3 and Bridged Hop 4a DAG checks).
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.DagCheck

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.WhirVerSchedule

/-! ## 1. Lightweight `FieldOpsHom` Transport for `coreChipV2Residuals` -/

section FieldOpsTransport

/-- Internal ring homomorphism between two `FieldOps` carriers (ignoring `inv` and `beq`). -/
private structure CoreFieldOpsHom (A B : Type) [FieldOps A] [FieldOps B] where
  toFun    : A → B
  map_zero : toFun 0 = 0
  map_one  : toFun 1 = 1
  map_add  : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_sub  : ∀ x y, toFun (x - y) = toFun x - toFun y
  map_mul  : ∀ x y, toFun (x * y) = toFun x * toFun y
  map_neg  : ∀ x, toFun (-x) = -toFun x

/-- Local `FieldOps Fp5Model` instance (never exported, avoiding any downstream instance diamond). -/
local instance instLocalFieldOpsFp5Model : FieldOps Fp5Model where
  zero := (0 : Fp5Model)
  one := (1 : Fp5Model)
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg := (- ·)
  inv := Inv.inv
  beq := fun _ _ => false

@[inline] private def mapMacroRow {A B : Type} (f : A → B) (w : MacroRow A) : MacroRow B :=
  fun b c => f (w b c)

@[inline] private def mapShiftIn {A B : Type} (f : A → B) (s : ShiftIn A) : ShiftIn B where
  aIn j := f (s.aIn j)
  cIn j := f (s.cIn j)
  bIn j := f (s.bIn j)
  dIn j := f (s.dIn j)
  sGPrev r := f (s.sGPrev r)
  sBInitPrev r := f (s.sBInitPrev r)

private noncomputable def spolyEvalHom (env : Nat → Fp5Model) : CoreFieldOpsHom SPoly Fp5Model where
  toFun := SPoly.eval env
  map_zero := SPoly.eval_zero_inst env
  map_one := SPoly.eval_one_inst env
  map_add := SPoly.eval_add_inst env
  map_sub := SPoly.eval_sub_inst env
  map_mul := SPoly.eval_mul_inst env
  map_neg := SPoly.eval_neg_inst env

private noncomputable def ext5ToModelHom : CoreFieldOpsHom GoldilocksExt5 Fp5Model where
  toFun := GoldilocksExt5.toModel
  map_zero := GoldilocksExt5.toModel_zero
  map_one := GoldilocksExt5.toModel_one
  map_add := GoldilocksExt5.toModel_add
  map_sub := GoldilocksExt5.toModel_sub
  map_mul := GoldilocksExt5.toModel_mul
  map_neg := GoldilocksExt5.toModel_neg

section HomLemmas

variable {A B : Type} [FieldOps A] [FieldOps B] (φ : CoreFieldOpsHom A B)

private theorem map_fieldOfNatBits (bits n : Nat) :
    φ.toFun (fieldOfNatBits (F := A) bits n) = fieldOfNatBits (F := B) bits n := by
  induction bits generalizing n with
  | zero => exact φ.map_zero
  | succ bits ih =>
    unfold fieldOfNatBits
    dsimp only
    split_ifs <;> simp only [φ.map_add, φ.map_one, ih]

private theorem map_fieldOfNat (n : Nat) :
    φ.toFun (fieldOfNat (F := A) n) = fieldOfNat (F := B) n :=
  map_fieldOfNatBits φ _ _

private theorem map_array_getD_zero (arr : Array A) (k : Nat) :
    φ.toFun (arr.getD k 0) = (arr.map φ.toFun).getD k 0 := by
  simp only [Array.getD, Array.size_map]
  split_ifs with h
  · simp [Array.getElem_map]
  · exact φ.map_zero

private theorem map_threeF :
    φ.toFun (threeF (EF := A)) = threeF (EF := B) := by
  unfold threeF; simp only [φ.map_add, φ.map_one]

private theorem map_lo32 (u : Fin 8 → A) :
    φ.toFun (lo32 u) = lo32 (fun j => φ.toFun (u j)) := by
  unfold lo32
  simp only [φ.map_add, φ.map_mul, map_fieldOfNat]

private theorem map_hi32 (u : Fin 8 → A) :
    φ.toFun (hi32 u) = hi32 (fun j => φ.toFun (u j)) := by
  unfold hi32
  simp only [φ.map_add, φ.map_mul, map_fieldOfNat]

private theorem map_eqLane (l : Fin 4) (x0 x1 : A) :
    φ.toFun (eqLane l x0 x1) = eqLane l (φ.toFun x0) (φ.toFun x1) := by
  unfold eqLane
  dsimp only
  split_ifs <;> simp only [φ.map_mul, φ.map_sub, φ.map_one]

private theorem map_selTCore (w : MacroRow A) :
    φ.toFun (selTCore w) = selTCore (mapMacroRow φ.toFun w) := by
  unfold selTCore; simp only [φ.map_sub, φ.map_one, mapMacroRow, selG, selBInit, selBFin]

private theorem map_selTSub (w : MacroRow A) (k : Fin 13) :
    φ.toFun (selTSub w k) = selTSub (mapMacroRow φ.toFun w) k := rfl

private theorem map_selTSubSum (w : MacroRow A) :
    φ.toFun (selTSubSum w) = selTSubSum (mapMacroRow φ.toFun w) := by
  unfold selTSubSum; simp only [φ.map_add, mapMacroRow]

private theorem map_selSubLut (w : MacroRow A) :
    φ.toFun (selSubLut w) = selSubLut (mapMacroRow φ.toFun w) := by
  unfold selSubLut; simp only [φ.map_sub, φ.map_one, map_selTSubSum]

private theorem map_ext5FmaBankResiduals (sE : A) (a b d out : Fin 5 → A) :
    (ext5FmaBankResiduals sE a b d out).map φ.toFun =
    ext5FmaBankResiduals (φ.toFun sE) (fun k => φ.toFun (a k)) (fun k => φ.toFun (b k))
      (fun k => φ.toFun (d k)) (fun k => φ.toFun (out k)) := by
  unfold ext5FmaBankResiduals
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul, map_threeF]

private theorem map_coreGlobalSelectorResiduals (w : MacroRow A) :
    (coreGlobalSelectorResiduals w).map φ.toFun =
    coreGlobalSelectorResiduals (mapMacroRow φ.toFun w) := by
  unfold coreGlobalSelectorResiduals
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one,
    selG, selBInit, selBFin, mapMacroRow]

private theorem map_coreSTSubSelectorResiduals (w : MacroRow A) :
    (coreSTSubSelectorResiduals w).map φ.toFun =
    coreSTSubSelectorResiduals (mapMacroRow φ.toFun w) := by
  unfold coreSTSubSelectorResiduals
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    φ.map_sub, φ.map_mul, φ.map_one, map_selTCore, map_selTSubSum, map_selTSub]

private theorem map_gCallResiduals (inv2_32 : A) (w : MacroRow A) (sIn : ShiftIn A) :
    (gCallResiduals inv2_32 w sIn).map φ.toFun =
    gCallResiduals (φ.toFun inv2_32) (mapMacroRow φ.toFun w) (mapShiftIn φ.toFun sIn) := by
  have hcs : ∀ (proj : ∀ {EF}, GCarries EF → EF),
      (∀ c1 c2 c3 c4 c5 c6 c7 c8,
        φ.toFun (proj ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩) =
        proj ⟨φ.toFun c1, φ.toFun c2, φ.toFun c3, φ.toFun c4,
              φ.toFun c5, φ.toFun c6, φ.toFun c7, φ.toFun c8⟩) →
      φ.toFun (proj (computeGCarries inv2_32 w sIn)) =
      proj (computeGCarries (φ.toFun inv2_32) (mapMacroRow φ.toFun w) (mapShiftIn φ.toFun sIn)) := by
    intro proj hproj
    unfold computeGCarries
    dsimp only
    rw [hproj]
    simp only [φ.map_add, φ.map_sub, φ.map_mul, map_lo32, map_hi32]
    rfl
  have hcl2 := hcs (fun c => c.cLo2) (fun _ _ _ _ _ _ _ _ => rfl)
  have hch2 := hcs (fun c => c.cHi2) (fun _ _ _ _ _ _ _ _ => rfl)
  have hcl4 := hcs (fun c => c.cLo4) (fun _ _ _ _ _ _ _ _ => rfl)
  have hch4 := hcs (fun c => c.cHi4) (fun _ _ _ _ _ _ _ _ => rfl)
  have hgt : ∀ i : Fin 8, φ.toFun (gSplitT w i) = gSplitT (mapMacroRow φ.toFun w) i := by
    intro i; unfold gSplitT; split_ifs <;> rfl
  unfold gCallResiduals
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    φ.map_sub, φ.map_mul, φ.map_one, hcl2, hch2, hcl4, hch4, hgt]
  rfl

private theorem map_b2BoundaryWithPredResiduals (xHi : Array A) (w : MacroRow A) (sIn : ShiftIn A) :
    (b2BoundaryWithPredResiduals xHi w sIn).map φ.toFun =
    b2BoundaryWithPredResiduals (xHi.map φ.toFun) (mapMacroRow φ.toFun w) (mapShiftIn φ.toFun sIn) := by
  unfold b2BoundaryWithPredResiduals b2FinPredResiduals h0OfBits
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_flatMap,
    Function.comp_def, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, map_fieldOfNat,
    map_eqLane, map_array_getD_zero]
  refine congrArg₂ (· ++ ·) rfl ?_
  refine List.flatMap_congr fun j _ => ?_
  split_ifs <;> simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul,
    φ.map_one, map_fieldOfNat, map_eqLane, map_array_getD_zero] <;> rfl

private theorem map_coreCarry4TableResiduals (w : MacroRow A) :
    (coreCarry4TableResiduals w).map φ.toFun =
    coreCarry4TableResiduals (mapMacroRow φ.toFun w) := by
  unfold coreCarry4TableResiduals
  simp only [List.map_map, Function.comp_def, φ.map_sub, φ.map_mul, φ.map_one,
    map_selTCore, map_selSubLut, mapMacroRow]

private theorem map_cpuSharedResiduals (w : MacroRow A) :
    (cpuSharedResiduals w).map φ.toFun = cpuSharedResiduals (mapMacroRow φ.toFun w) := by
  unfold cpuSharedResiduals
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul,
    map_fieldOfNat, map_selTCore, map_selTSub, mapMacroRow]

private theorem map_cpuAluResiduals (w : MacroRow A) :
    (cpuAluResiduals w).map φ.toFun = cpuAluResiduals (mapMacroRow φ.toFun w) := by
  unfold cpuAluResiduals selCpuAlu
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_flatMap,
    Function.comp_def, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, map_fieldOfNat,
    map_selTCore, map_selTSub, mapMacroRow]

private theorem map_cpuMemExtResiduals (w : MacroRow A) :
    (cpuMemExtResiduals w).map φ.toFun = cpuMemExtResiduals (mapMacroRow φ.toFun w) := by
  unfold cpuMemExtResiduals selCpuMemExt
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_flatMap,
    Function.comp_def, map_ext5FmaBankResiduals, φ.map_add, φ.map_sub, φ.map_mul,
    φ.map_one, map_fieldOfNat, map_selTCore, map_selTSub,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl, mapMacroRow]
  refine congrArg₂ List.append rfl ?_
  refine List.flatMap_congr fun k _ => ?_
  fin_cases k <;>
    simp only [beq_self_eq_true, show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
      show (3 == 0) = false from rfl, show (4 == 0) = false from rfl,
      show (0 == 1) = false from rfl, show (2 == 1) = false from rfl,
      show (3 == 1) = false from rfl, show (4 == 1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, φ.map_one, φ.map_zero, φ.map_neg]

private theorem map_cpuIoResiduals (w : MacroRow A) :
    (cpuIoResiduals w).map φ.toFun = cpuIoResiduals (mapMacroRow φ.toFun w) := by
  unfold cpuIoResiduals selCpuIo
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, map_fieldOfNat,
    map_selTCore, map_selTSub, mapMacroRow]

private theorem map_sRomResiduals (w : MacroRow A) :
    (sRomResiduals w).map φ.toFun = sRomResiduals (mapMacroRow φ.toFun w) := by
  unfold sRomResiduals selRom
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one,
    map_fieldOfNat, map_lo32, map_hi32, map_selTCore, map_selTSub, mapMacroRow]

private theorem map_sMemResidualsWith (selM : A) (w : MacroRow A) :
    (sMemResidualsWith selM w).map φ.toFun =
    sMemResidualsWith (φ.toFun selM) (mapMacroRow φ.toFun w) := by
  unfold sMemResidualsWith
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul,
    map_fieldOfNat, mapMacroRow]

private theorem map_dMerkleResiduals (w : MacroRow A) :
    (dMerkleResiduals w).map φ.toFun = dMerkleResiduals (mapMacroRow φ.toFun w) := by
  unfold dMerkleResiduals selDMerkle
  simp only [List.map_cons, List.map_nil, φ.map_sub, φ.map_mul, φ.map_one,
    map_selTCore, map_selTSub, mapMacroRow]

private theorem map_dPackResidualsWith (selDp inv2 inv256 : A) (w : MacroRow A) :
    (dPackResidualsWith selDp inv2 inv256 w).map φ.toFun =
    dPackResidualsWith (φ.toFun selDp) (φ.toFun inv2) (φ.toFun inv256) (mapMacroRow φ.toFun w) := by
  unfold dPackResidualsWith
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, map_fieldOfNat,
    map_lo32, map_hi32, mapMacroRow]

private theorem map_dChainResidualsWith (selDc : A) (w : MacroRow A) :
    (dChainResidualsWith selDc w).map φ.toFun =
    dChainResidualsWith (φ.toFun selDc) (mapMacroRow φ.toFun w) := by
  unfold dChainResidualsWith
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap,
    φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, map_fieldOfNat, mapMacroRow]

private theorem coreChipV2Residuals_map_hom (inv2_32 inv2 inv256 : A) (xHi : Array A)
    (w : MacroRow A) (sIn : ShiftIn A) :
    (coreChipV2Residuals inv2_32 inv2 inv256 xHi w sIn).map φ.toFun =
    coreChipV2Residuals (φ.toFun inv2_32) (φ.toFun inv2) (φ.toFun inv256)
      (xHi.map φ.toFun) (mapMacroRow φ.toFun w) (mapShiftIn φ.toFun sIn) := by
  unfold coreChipV2Residuals coreBlake2bAirResiduals sMemResiduals dPackResiduals dChainResiduals
    selMem selDPack selDChain
  simp only [List.map_append,
    map_coreGlobalSelectorResiduals, map_coreSTSubSelectorResiduals,
    map_gCallResiduals, map_b2BoundaryWithPredResiduals, map_coreCarry4TableResiduals,
    map_cpuSharedResiduals, map_cpuAluResiduals, map_cpuMemExtResiduals,
    map_cpuIoResiduals, map_sRomResiduals, map_sMemResidualsWith,
    map_dMerkleResiduals, map_dPackResidualsWith, map_dChainResidualsWith,
    φ.map_mul, map_selTCore, map_selTSub]

end HomLemmas

private theorem eval_const_eq_toModel_embed (env : Nat → Fp5Model) (c : Goldilocks) :
    (SPoly.const c).eval env = (GoldilocksExt5.embed c).toModel := by
  rw [SPoly.eval_const, toModel_embed, Fp5Model.embedHom_apply]

/-- **`FieldOpsHom` Transport for `coreChipV2Residuals`**:
evaluating `coreChipV2Residuals (EF := SPoly)` under `SPoly.eval env` equals
`(coreChipV2Residuals inv2_32Ext5 inv2Ext5 inv256Ext5 xHi w sIn).map GoldilocksExt5.toModel`
whenever the symbolic inputs evaluate to the corresponding `GoldilocksExt5.toModel` values. -/
theorem coreChipV2Residuals_map (env : Nat → Fp5Model)
    (xHiS : Array SPoly) (wS : MacroRow SPoly) (sInS : ShiftIn SPoly)
    (xHi : Array GoldilocksExt5) (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5)
    (hx : xHiS.map (SPoly.eval env) = xHi.map GoldilocksExt5.toModel)
    (hw : ∀ b c, (wS b c).eval env = (w b c).toModel)
    (haIn : ∀ j, (sInS.aIn j).eval env = (sIn.aIn j).toModel)
    (hcIn : ∀ j, (sInS.cIn j).eval env = (sIn.cIn j).toModel)
    (hbIn : ∀ j, (sInS.bIn j).eval env = (sIn.bIn j).toModel)
    (hdIn : ∀ j, (sInS.dIn j).eval env = (sIn.dIn j).toModel)
    (hsG : ∀ r, (sInS.sGPrev r).eval env = (sIn.sGPrev r).toModel)
    (hsBI : ∀ r, (sInS.sBInitPrev r).eval env = (sIn.sBInitPrev r).toModel) :
    (coreChipV2Residuals (SPoly.const inv2_32Base) (SPoly.const inv2Base)
        (SPoly.const inv256Base) xHiS wS sInS).map (SPoly.eval env) =
    (coreChipV2Residuals inv2_32Ext5 inv2Ext5 inv256Ext5 xHi w sIn).map GoldilocksExt5.toModel := by
  have hL := coreChipV2Residuals_map_hom (spolyEvalHom env)
    (SPoly.const inv2_32Base) (SPoly.const inv2Base) (SPoly.const inv256Base) xHiS wS sInS
  have hR := coreChipV2Residuals_map_hom ext5ToModelHom
    inv2_32Ext5 inv2Ext5 inv256Ext5 xHi w sIn
  change (coreChipV2Residuals (SPoly.const inv2_32Base) (SPoly.const inv2Base)
      (SPoly.const inv256Base) xHiS wS sInS).map (SPoly.eval env) = _ at hL
  change (coreChipV2Residuals inv2_32Ext5 inv2Ext5 inv256Ext5 xHi w sIn).map
      GoldilocksExt5.toModel = _ at hR
  rw [hL, hR]
  have hRow : mapMacroRow (SPoly.eval env) wS = mapMacroRow GoldilocksExt5.toModel w := by
    funext b c; exact hw b c
  have hShift : mapShiftIn (SPoly.eval env) sInS = mapShiftIn GoldilocksExt5.toModel sIn := by
    cases sInS; cases sIn
    simp only [mapShiftIn, ShiftIn.mk.injEq]
    exact ⟨funext haIn, funext hcIn, funext hbIn, funext hdIn, funext hsG, funext hsBI⟩
  change coreChipV2Residuals
      ((SPoly.const inv2_32Base).eval env) ((SPoly.const inv2Base).eval env)
      ((SPoly.const inv256Base).eval env)
      (xHiS.map (SPoly.eval env)) (mapMacroRow (SPoly.eval env) wS)
      (mapShiftIn (SPoly.eval env) sInS) =
    coreChipV2Residuals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel
      (xHi.map GoldilocksExt5.toModel) (mapMacroRow GoldilocksExt5.toModel w)
      (mapShiftIn GoldilocksExt5.toModel sIn)
  rw [eval_const_eq_toModel_embed env inv2_32Base,
      eval_const_eq_toModel_embed env inv2Base,
      eval_const_eq_toModel_embed env inv256Base,
      hx, hRow, hShift]
  rfl

private theorem b2BoundaryWithPredResiduals_length {EF : Type} [FieldOps EF]
    (xHi : Array EF) (w : MacroRow EF) (sIn : ShiftIn EF) :
    (b2BoundaryWithPredResiduals xHi w sIn).length = 43 := by
  unfold b2BoundaryWithPredResiduals b2FinPredResiduals
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange, List.length_flatMap]
  have hmap :
      ((List.finRange 8).map fun j : Fin 8 =>
        (if j.val >= 4 then
          [selBInit w * eqLane ⟨0, by decide⟩ (xHi.getD 0 0) (xHi.getD 1 0) *
            (gD2 w j - fieldOfNat (ivByteNat 7 j)),
           selBInit w * eqLane ⟨1, by decide⟩ (xHi.getD 0 0) (xHi.getD 1 0) *
            (gD2 w j - fieldOfNat (ivByteNat 4 j)),
           selBInit w * eqLane ⟨2, by decide⟩ (xHi.getD 0 0) (xHi.getD 1 0) *
            (gD2 w j - fieldOfNat (ivByteNat 5 j)),
           selBInit w * eqLane ⟨3, by decide⟩ (xHi.getD 0 0) (xHi.getD 1 0) *
            (gD2 w j - (((1 : EF) - b2InitF0 w) * fieldOfNat (ivByteNat 6 j) +
              b2InitF0 w * fieldOfNat (255 - ivByteNat 6 j)))]
        else
          [selBInit w * eqLane ⟨0, by decide⟩ (xHi.getD 0 0) (xHi.getD 1 0) *
            (gD2 w j - fieldOfNat (ivByteNat 7 j)),
           selBInit w * eqLane ⟨2, by decide⟩ (xHi.getD 0 0) (xHi.getD 1 0) *
            (gD2 w j - fieldOfNat (ivByteNat 5 j)),
           selBInit w * eqLane ⟨3, by decide⟩ (xHi.getD 0 0) (xHi.getD 1 0) *
            (gD2 w j - (((1 : EF) - b2InitF0 w) * fieldOfNat (ivByteNat 6 j) +
              b2InitF0 w * fieldOfNat (255 - ivByteNat 6 j)))]).length) =
      (List.finRange 8).map (fun j : Fin 8 => if j.val >= 4 then 4 else 3) := by
    refine List.map_congr_left fun j _ => ?_
    split_ifs <;> rfl
  rw [hmap]
  decide

private theorem coreBlake2bAirResiduals_length {EF : Type} [FieldOps EF]
    (inv2_32 : EF) (xHi : Array EF) (w : MacroRow EF) (sIn : ShiftIn EF) :
    (coreBlake2bAirResiduals inv2_32 xHi w sIn).length = 86 := by
  unfold coreBlake2bAirResiduals coreGlobalSelectorResiduals coreSTSubSelectorResiduals
    gCallResiduals coreCarry4TableResiduals
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange, b2BoundaryWithPredResiduals_length]

private theorem cpuAluResiduals_length {EF : Type} [FieldOps EF] (w : MacroRow EF) :
    (cpuAluResiduals w).length = 68 := by
  unfold cpuAluResiduals
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange, List.length_flatMap]
  have h12 : ((List.finRange 4).map fun _ : Fin 4 => 3).sum = 12 := by decide
  rw [h12]

private theorem cpuMemExtResiduals_length {EF : Type} [FieldOps EF] (w : MacroRow EF) :
    (cpuMemExtResiduals w).length = 92 := by
  unfold cpuMemExtResiduals ext5FmaBankResiduals
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange, List.length_flatMap]
  have h10 : ((List.finRange 5).map fun _ : Fin 5 => 2).sum = 10 := by decide
  have h55 : ((List.finRange 5).map fun _ : Fin 5 => 11).sum = 55 := by decide
  rw [h10, h55]

private theorem cpuIoResiduals_length {EF : Type} [FieldOps EF] (w : MacroRow EF) :
    (cpuIoResiduals w).length = 16 := by
  unfold cpuIoResiduals
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange]

private theorem dPackResiduals_length {EF : Type} [FieldOps EF]
    (inv2 inv256 : EF) (w : MacroRow EF) :
    (dPackResiduals inv2 inv256 w).length = 30 := by
  unfold dPackResiduals dPackResidualsWith
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange]

private theorem dChainResiduals_length {EF : Type} [FieldOps EF] (w : MacroRow EF) :
    (dChainResiduals w).length = 32 := by
  unfold dChainResiduals dChainResidualsWith
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_flatMap]
  have h12 : ((List.finRange 6).map fun _ : Fin 6 => 2).sum = 12 := by decide
  rw [h12]

/-- Exact residual count of `coreChipV2Residuals` (`336` polynomials, independent of `xHi, w, sIn`). -/
theorem coreChipV2Residuals_length {EF : Type} [FieldOps EF]
    (inv2_32 inv2 inv256 : EF) (xHi : Array EF) (w : MacroRow EF) (sIn : ShiftIn EF) :
    (coreChipV2Residuals inv2_32 inv2 inv256 xHi w sIn).length = 336 := by
  unfold coreChipV2Residuals cpuSharedResiduals sRomResiduals sMemResiduals sMemResidualsWith
    dMerkleResiduals
  simp only [List.length_append, List.length_cons, List.length_nil,
    coreBlake2bAirResiduals_length, cpuAluResiduals_length, cpuMemExtResiduals_length,
    cpuIoResiduals_length, dPackResiduals_length, dChainResiduals_length]

end FieldOpsTransport

/-! ## 2. Certified `CoreChipAir` v2 Residual Checker (`checkCoreAirResidual`) -/

/-- Atom map for `CoreChipAir` v2 residuals:
- `DagReg.flat120 + i` (`0 ≤ i < 120`) ↦ variable `i`,
- `DagReg.zHi + j` (`0 ≤ j < mHi`) ↦ variable `120 + j`. -/
@[inline] def coreAirAtoms (mHi : Nat) (reg : Nat) : Option Nat :=
  if DagReg.flat120 ≤ reg && reg < DagReg.flat120 + 120 then
    some (reg - DagReg.flat120)
  else if DagReg.zHi ≤ reg && reg < DagReg.zHi + mHi then
    some (120 + (reg - DagReg.zHi))
  else
    none

/-- Symbolic `MacroRow SPoly` over variables `0..79` (`slot = 20 * bank + col`). -/
def coreAirMacroRowSPoly : MacroRow SPoly :=
  fun b c => SPoly.var (20 * b.val + c.val)

/-- Symbolic `ShiftIn SPoly` over variables `80..119` (`aIn, cIn, bIn, dIn, sGPrev, sBInitPrev`). -/
def coreAirShiftInSPoly : ShiftIn SPoly where
  aIn j := SPoly.var (80 + j.val)
  cIn j := SPoly.var (88 + j.val)
  bIn j := SPoly.var (96 + j.val)
  dIn j := SPoly.var (104 + j.val)
  sGPrev r := SPoly.var (112 + r.val)
  sBInitPrev r := SPoly.var (116 + r.val)

/-- Symbolic `xHi : Array SPoly` of length `mHi` over variables `120 .. 120 + mHi - 1`. -/
def coreAirXHiSPoly (mHi : Nat) : Array SPoly :=
  Array.ofFn (n := mHi) fun i => SPoly.var (120 + i.val)

/-- Expected 336 canonical `SPoly` residuals for `CoreChipAir` v2. -/
def coreAirSPolyResiduals (mHi : Nat) : List SPoly :=
  coreChipV2Residuals (SPoly.const inv2_32Base) (SPoly.const inv2Base) (SPoly.const inv256Base)
    (coreAirXHiSPoly mHi) coreAirMacroRowSPoly coreAirShiftInSPoly

/-- Static checker verifying that `airReg` in `idx` computes `evalCoreBankedAirResidual`
using a pre-built `DagIndex`:
1. Peels the 336-term `DagReg.zeta` power-weighted sum rooted at `airReg` via `peelPowerSum`.
2. Verifies all 336 peeled `LinTerm`s against `coreAirSPolyResiduals mHi` via `checkLinTermsSPolyEq`. -/
def checkCoreAirResidualIdx (mHi airReg : Nat) (idx : DagIndex) : Bool :=
  match peelPowerSum idx DagReg.zeta 336 airReg with
  | none => false
  | some terms =>
    checkLinTermsSPolyEq idx (coreAirAtoms mHi) 64 (terms.zip (coreAirSPolyResiduals mHi))

/-- Static checker verifying that `airReg` in `dag` computes `evalCoreBankedAirResidual`. -/
def checkCoreAirResidual (mHi airReg : Nat) (dag : Array DagEntry) : Bool :=
  checkCoreAirResidualIdx mHi airReg (DagIndex.build dag)

private noncomputable def coreAirEnv (regs : Nat → GoldilocksExt5) (v : Nat) : Fp5Model :=
  (regs (DagReg.flat120 + v)).toModel

private theorem coreAirAtoms_sound (mHi : Nat) (regs : Nat → GoldilocksExt5) :
    ∀ reg v, coreAirAtoms mHi reg = some v → coreAirEnv regs v = (regs reg).toModel := by
  intro reg v h
  unfold coreAirAtoms at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq] at h
    rw [← h]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    unfold coreAirEnv
    rw [Nat.add_sub_cancel' h1.1]
  · simp only [Option.some.injEq] at h
    rw [← h]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    unfold coreAirEnv
    have hreg : DagReg.flat120 + (120 + (reg - DagReg.zHi)) = reg := by
      simp only [DagReg.flat120, DagReg.zHi] at h2 ⊢
      omega
    rw [hreg]

private theorem w120_extract0_80_get {regs : Nat → GoldilocksExt5} {i : Nat} (hi : i < 80) :
    let w120 := Array.ofFn (n := 120) fun j => regs (DagReg.flat120 + j.val)
    (w120.extract 0 80)[i]! = regs (DagReg.flat120 + i) := by
  dsimp only
  have hsz : ((Array.ofFn (n := 120) fun j => regs (DagReg.flat120 + j.val)).extract 0 80).size = 80 := by
    simp
  rw [getElem!_pos _ i (by omega), Array.getElem_extract, Array.getElem_ofFn]
  simp

private theorem w120_extract80_120_get {regs : Nat → GoldilocksExt5} {i : Nat} (hi : i < 40) :
    let w120 := Array.ofFn (n := 120) fun j => regs (DagReg.flat120 + j.val)
    (w120.extract 80 120)[i]! = regs (DagReg.flat120 + (80 + i)) := by
  dsimp only
  have hsz : ((Array.ofFn (n := 120) fun j => regs (DagReg.flat120 + j.val)).extract 80 120).size = 40 := by
    simp
  rw [getElem!_pos _ i (by omega), Array.getElem_extract, Array.getElem_ofFn]

/-- Soundness of `checkCoreAirResidualIdx` over any `DagIndex`. -/
theorem checkCoreAirResidualIdx_sound {mHi airReg : Nat}
    {idx : DagIndex} {regs : Nat → GoldilocksExt5}
    (hchk : checkCoreAirResidualIdx mHi airReg idx = true)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    let w120 := Array.ofFn (n := 120) fun i => regs (DagReg.flat120 + i.val)
    let zHi := Array.ofFn (n := mHi) fun i => regs (DagReg.zHi + i.val)
    ∀ (wCur : MacroRow GoldilocksExt5) (wShift : ShiftIn GoldilocksExt5),
      macroRowOfArray (w120.extract 0 80) = some wCur →
      shiftInOfArray (w120.extract 80 120) = some wShift →
      regs airReg = evalCoreBankedAirResidual zHi wCur wShift (regs DagReg.zeta) := by
  dsimp only
  intro wCur wShift hCur hShift
  unfold checkCoreAirResidualIdx at hchk
  cases hpeel : peelPowerSum idx DagReg.zeta 336 airReg with
  | none => simp [hpeel] at hchk
  | some terms =>
    simp only [hpeel] at hchk
    have hEqPairs := checkLinTermsSPolyEq_sound hchk hs (coreAirAtoms_sound mHi regs)
    have hLenTerms : terms.length = 336 := (peelPowerSum_sound hpeel hs).1
    let zHi := Array.ofFn (n := mHi) fun i => regs (DagReg.zHi + i.val)
    let rs := coreChipV2Residuals inv2_32Ext5 inv2Ext5 inv256Ext5 zHi wCur wShift
    have hLenRs : rs.length = 336 := coreChipV2Residuals_length _ _ _ _ _ _
    have hLenExp : (coreAirSPolyResiduals mHi).length = 336 :=
      coreChipV2Residuals_length _ _ _ _ _ _
    -- Decode `wCur` and `wShift` entries back to `regs (DagReg.flat120 + _)`
    have hwCur : ∀ b c, wCur b c = regs (DagReg.flat120 + (20 * b.val + c.val)) := by
      unfold macroRowOfArray at hCur
      have hsz : ((Array.ofFn (n := 120) fun i => regs (DagReg.flat120 + i.val)).extract 0 80).size = 80 := by
        simp
      simp only [hsz, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hCur
      subst hCur
      intro b c
      exact w120_extract0_80_get (by omega)
    have hwShift :
        (∀ j, wShift.aIn j = regs (DagReg.flat120 + (80 + j.val))) ∧
        (∀ j, wShift.cIn j = regs (DagReg.flat120 + (88 + j.val))) ∧
        (∀ j, wShift.bIn j = regs (DagReg.flat120 + (96 + j.val))) ∧
        (∀ j, wShift.dIn j = regs (DagReg.flat120 + (104 + j.val))) ∧
        (∀ r, wShift.sGPrev r = regs (DagReg.flat120 + (112 + r.val))) ∧
        (∀ r, wShift.sBInitPrev r = regs (DagReg.flat120 + (116 + r.val))) := by
      unfold shiftInOfArray at hShift
      have hsz : ((Array.ofFn (n := 120) fun i => regs (DagReg.flat120 + i.val)).extract 80 120).size = 40 := by
        simp
      simp only [hsz, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hShift
      subst hShift
      refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun r => ?_, fun r => ?_⟩
      · dsimp only
        exact w120_extract80_120_get (regs := regs) (i := j.val) (by omega)
      · dsimp only
        rw [w120_extract80_120_get (regs := regs) (i := 8 + j.val) (by omega),
            show 80 + (8 + j.val) = 88 + j.val by omega]
      · dsimp only
        rw [w120_extract80_120_get (regs := regs) (i := 16 + j.val) (by omega),
            show 80 + (16 + j.val) = 96 + j.val by omega]
      · dsimp only
        rw [w120_extract80_120_get (regs := regs) (i := 24 + j.val) (by omega),
            show 80 + (24 + j.val) = 104 + j.val by omega]
      · dsimp only
        rw [w120_extract80_120_get (regs := regs) (i := 32 + r.val) (by omega),
            show 80 + (32 + r.val) = 112 + r.val by omega]
      · dsimp only
        rw [w120_extract80_120_get (regs := regs) (i := 36 + r.val) (by omega),
            show 80 + (36 + r.val) = 116 + r.val by omega]
    have hxMap : (coreAirXHiSPoly mHi).map (SPoly.eval (coreAirEnv regs)) =
        zHi.map GoldilocksExt5.toModel := by
      apply Array.ext
      · simp [coreAirXHiSPoly, zHi]
      · intro i hi1 hi2
        simp only [Array.getElem_map, coreAirXHiSPoly, zHi, Array.getElem_ofFn,
          SPoly.eval_var, coreAirEnv]
        have hidx : DagReg.flat120 + (120 + i) = DagReg.zHi + i := by
          simp only [DagReg.flat120, DagReg.zHi]; omega
        rw [hidx]
    have hMap : (coreAirSPolyResiduals mHi).map (SPoly.eval (coreAirEnv regs)) =
        rs.map GoldilocksExt5.toModel := by
      unfold coreAirSPolyResiduals
      exact coreChipV2Residuals_map (coreAirEnv regs)
        (coreAirXHiSPoly mHi) coreAirMacroRowSPoly coreAirShiftInSPoly
        zHi wCur wShift hxMap
        (fun b c => by simp [coreAirMacroRowSPoly, coreAirEnv, hwCur b c])
        (fun j => by simp [coreAirShiftInSPoly, coreAirEnv, hwShift.1 j])
        (fun j => by simp [coreAirShiftInSPoly, coreAirEnv, hwShift.2.1 j])
        (fun j => by simp [coreAirShiftInSPoly, coreAirEnv, hwShift.2.2.1 j])
        (fun j => by simp [coreAirShiftInSPoly, coreAirEnv, hwShift.2.2.2.1 j])
        (fun r => by simp [coreAirShiftInSPoly, coreAirEnv, hwShift.2.2.2.2.1 r])
        (fun r => by simp [coreAirShiftInSPoly, coreAirEnv, hwShift.2.2.2.2.2 r])
    unfold evalCoreBankedAirResidual
    refine peelPowerSum_foldResiduals_sound (rs := rs)
      (by simpa [hLenRs] using hpeel) hs ?_
    intro i hi1 hi2
    have hiExp : i < (coreAirSPolyResiduals mHi).length := by omega
    have hiZip : i < (terms.zip (coreAirSPolyResiduals mHi)).length := by
      rw [List.length_zip]; omega
    have hmem : (terms[i], (coreAirSPolyResiduals mHi)[i]) ∈
        terms.zip (coreAirSPolyResiduals mHi) := by
      have hget := List.getElem_mem hiZip
      simpa [List.getElem_zip] using hget
    have hterm := hEqPairs (terms[i], (coreAirSPolyResiduals mHi)[i]) hmem
    have hAt := congrArg (fun l => l[i]?) hMap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hiExp,
      List.getElem?_eq_getElem hi2, Option.map_some, Option.some.injEq] at hAt
    exact hterm.trans hAt

/-- Soundness of `checkCoreAirResidual` directly on `dag : Array DagEntry`. -/
theorem checkCoreAirResidual_sound {mHi airReg : Nat}
    {dag : Array DagEntry} {regs : Nat → GoldilocksExt5}
    (hchk : checkCoreAirResidual mHi airReg dag = true)
    (hs : WhirVerSchedule.DagSatisfied dag regs) :
    let w120 := Array.ofFn (n := 120) fun i => regs (DagReg.flat120 + i.val)
    let zHi := Array.ofFn (n := mHi) fun i => regs (DagReg.zHi + i.val)
    ∀ (wCur : MacroRow GoldilocksExt5) (wShift : ShiftIn GoldilocksExt5),
      macroRowOfArray (w120.extract 0 80) = some wCur →
      shiftInOfArray (w120.extract 80 120) = some wShift →
      regs airReg = evalCoreBankedAirResidual zHi wCur wShift (regs DagReg.zeta) :=
  checkCoreAirResidualIdx_sound hchk (by simpa [DagIndex.build_dag] using hs)

/-! ## 3. Top-Level `DagReg.outAirRhs` Peeler (`peelOutAirRhs` / `peelOutAirRhs_sound`) -/

/-- Registers peeled from `DagReg.outAirRhs`:
`regs DagReg.outAirRhs = eq(tauHi, zHi) * regs airReg + eq(rHiLu, zHi) * (lamNum * regs luNumReg + lamDen * regs luDenReg)`. -/
structure OutAirRhsRegs where
  airReg   : Nat
  luNumReg : Nat
  luDenReg : Nat
  deriving DecidableEq, Repr, Inhabited

@[inline] private def extractCoeffReg (idx : DagIndex) (coeffReg : Nat) (t : LinTerm) :
    Option Nat :=
  match t.toProd? idx with
  | none => none
  | some (a, b) =>
    if idx.reads a coeffReg then some b
    else if idx.reads b coeffReg then some a
    else none

private theorem extractCoeffReg_sound {idx : DagIndex} {coeffReg valReg : Nat} {t : LinTerm}
    {regs : Nat → GoldilocksExt5}
    (h : extractCoeffReg idx coeffReg t = some valReg)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    t.evalModel regs = (regs coeffReg).toModel * (regs valReg).toModel := by
  unfold extractCoeffReg at h
  cases hp : t.toProd? idx with
  | none => simp [hp] at h
  | some ab =>
    rcases ab with ⟨a, b⟩
    simp only [hp] at h
    split at h
    · rename_i ha
      cases h
      rw [t.toProd?_sound hp hs, idx.reads_toModel ha hs]
    · split at h
      · rename_i hb
        cases h
        rw [t.toProd?_sound hp hs, idx.reads_toModel hb hs, mul_comm]
      · cases h

private def peelAirTerm (idx : DagIndex) (mHi : Nat) (t : LinTerm) : Option Nat :=
  match t.toProd? idx with
  | none => none
  | some (a, b) =>
    if checkEqEvalAny idx DagReg.tauHi DagReg.zHi mHi a then some b
    else if checkEqEvalAny idx DagReg.tauHi DagReg.zHi mHi b then some a
    else none

private theorem peelAirTerm_sound {idx : DagIndex} {mHi airReg : Nat} {t : LinTerm}
    {regs : Nat → GoldilocksExt5}
    (h : peelAirTerm idx mHi t = some airReg)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∃ eqTauZ : GoldilocksExt5,
      eqEval (Array.ofFn (n := mHi) fun i => regs (DagReg.tauHi + i.val))
             (Array.ofFn (n := mHi) fun i => regs (DagReg.zHi + i.val)) = some eqTauZ ∧
      t.evalModel regs = eqTauZ.toModel * (regs airReg).toModel := by
  unfold peelAirTerm at h
  cases hp : t.toProd? idx with
  | none => simp [hp] at h
  | some ab =>
    rcases ab with ⟨a, b⟩
    simp only [hp] at h
    split at h
    · rename_i ha
      cases h
      obtain ⟨eqTauZ, heq, hreg⟩ := checkEqEvalAny_sound ha hs
      exact ⟨eqTauZ, heq, by rw [t.toProd?_sound hp hs, hreg]⟩
    · split at h
      · rename_i hb
        cases h
        obtain ⟨eqTauZ, heq, hreg⟩ := checkEqEvalAny_sound hb hs
        exact ⟨eqTauZ, heq, by rw [t.toProd?_sound hp hs, hreg, mul_comm]⟩
      · cases h

private def peelLuComb (idx : DagIndex) (combReg : Nat) : Option (Nat × Nat) :=
  match peelAddPair idx combReg with
  | none => none
  | some (s1, s2) =>
    match extractCoeffReg idx DagReg.lamNum s1, extractCoeffReg idx DagReg.lamDen s2 with
    | some rNum, some rDen => some (rNum, rDen)
    | _, _ =>
      match extractCoeffReg idx DagReg.lamNum s2, extractCoeffReg idx DagReg.lamDen s1 with
      | some rNum, some rDen => some (rNum, rDen)
      | _, _ => none

private theorem peelLuComb_sound {idx : DagIndex} {combReg rNum rDen : Nat}
    {regs : Nat → GoldilocksExt5}
    (h : peelLuComb idx combReg = some (rNum, rDen))
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    (regs combReg).toModel =
      (regs DagReg.lamNum).toModel * (regs rNum).toModel +
      (regs DagReg.lamDen).toModel * (regs rDen).toModel := by
  unfold peelLuComb at h
  cases hp : peelAddPair idx combReg with
  | none => simp [hp] at h
  | some s12 =>
    rcases s12 with ⟨s1, s2⟩
    simp only [hp] at h
    have hadd := peelAddPair_toModel hp hs
    cases h1 : extractCoeffReg idx DagReg.lamNum s1 with
    | some rn =>
      cases h2 : extractCoeffReg idx DagReg.lamDen s2 with
      | some rd =>
        simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [hadd, extractCoeffReg_sound h1 hs, extractCoeffReg_sound h2 hs]
      | none =>
        simp only [h1, h2] at h
        cases h3 : extractCoeffReg idx DagReg.lamNum s2 with
        | none => simp [h3] at h
        | some rn' =>
          cases h4 : extractCoeffReg idx DagReg.lamDen s1 with
          | none => simp [h3, h4] at h
          | some rd' =>
            simp only [h3, h4, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            rw [hadd, extractCoeffReg_sound h3 hs, extractCoeffReg_sound h4 hs, add_comm]
    | none =>
      simp only [h1] at h
      cases h3 : extractCoeffReg idx DagReg.lamNum s2 with
      | none => simp [h3] at h
      | some rn' =>
        cases h4 : extractCoeffReg idx DagReg.lamDen s1 with
        | none => simp [h3, h4] at h
        | some rd' =>
          simp only [h3, h4, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [hadd, extractCoeffReg_sound h3 hs, extractCoeffReg_sound h4 hs, add_comm]

private def peelLuTermOrder (idx : DagIndex) (mHi eqReg combReg : Nat) : Option (Nat × Nat) :=
  if checkEqEvalAny idx DagReg.rHiLu DagReg.zHi mHi eqReg then
    peelLuComb idx combReg
  else
    none

private theorem peelLuTermOrder_sound {idx : DagIndex} {mHi eqReg combReg rNum rDen : Nat}
    {regs : Nat → GoldilocksExt5}
    (h : peelLuTermOrder idx mHi eqReg combReg = some (rNum, rDen))
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∃ eqRluZ : GoldilocksExt5,
      eqEval (Array.ofFn (n := mHi) fun i => regs (DagReg.rHiLu + i.val))
             (Array.ofFn (n := mHi) fun i => regs (DagReg.zHi + i.val)) = some eqRluZ ∧
      (regs eqReg).toModel * (regs combReg).toModel =
        eqRluZ.toModel *
          ((regs DagReg.lamNum).toModel * (regs rNum).toModel +
           (regs DagReg.lamDen).toModel * (regs rDen).toModel) := by
  unfold peelLuTermOrder at h
  split at h
  · rename_i heqChk
    obtain ⟨eqRluZ, heq, hreg⟩ := checkEqEvalAny_sound heqChk hs
    exact ⟨eqRluZ, heq, by rw [hreg, peelLuComb_sound h hs]⟩
  · cases h

private def peelLuTerm (idx : DagIndex) (mHi : Nat) (t : LinTerm) : Option (Nat × Nat) :=
  match t.toProd? idx with
  | none => none
  | some (a, b) =>
    match peelLuTermOrder idx mHi a b with
    | some res => some res
    | none => peelLuTermOrder idx mHi b a

private theorem peelLuTerm_sound {idx : DagIndex} {mHi rNum rDen : Nat} {t : LinTerm}
    {regs : Nat → GoldilocksExt5}
    (h : peelLuTerm idx mHi t = some (rNum, rDen))
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∃ eqRluZ : GoldilocksExt5,
      eqEval (Array.ofFn (n := mHi) fun i => regs (DagReg.rHiLu + i.val))
             (Array.ofFn (n := mHi) fun i => regs (DagReg.zHi + i.val)) = some eqRluZ ∧
      t.evalModel regs =
        eqRluZ.toModel *
          ((regs DagReg.lamNum).toModel * (regs rNum).toModel +
           (regs DagReg.lamDen).toModel * (regs rDen).toModel) := by
  unfold peelLuTerm at h
  cases hp : t.toProd? idx with
  | none => simp [hp] at h
  | some ab =>
    rcases ab with ⟨a, b⟩
    simp only [hp] at h
    cases h1 : peelLuTermOrder idx mHi a b with
    | some res =>
      simp only [h1, Option.some.injEq] at h
      subst h
      obtain ⟨eqRluZ, heq, hprod⟩ := peelLuTermOrder_sound h1 hs
      exact ⟨eqRluZ, heq, (t.toProd?_sound hp hs).trans hprod⟩
    | none =>
      simp only [h1] at h
      obtain ⟨eqRluZ, heq, hprod⟩ := peelLuTermOrder_sound h hs
      exact ⟨eqRluZ, heq, ((t.toProd?_sound hp hs).trans (mul_comm _ _)).trans hprod⟩

private def peelOutAirRhsPair (idx : DagIndex) (mHi : Nat) (tAir tLu : LinTerm) :
    Option OutAirRhsRegs :=
  match peelAirTerm idx mHi tAir, peelLuTerm idx mHi tLu with
  | some airReg, some (luNumReg, luDenReg) => some { airReg, luNumReg, luDenReg }
  | _, _ => none

private theorem peelOutAirRhsPair_sound {idx : DagIndex} {mHi : Nat}
    {tAir tLu : LinTerm} {res : OutAirRhsRegs} {regs : Nat → GoldilocksExt5}
    (h : peelOutAirRhsPair idx mHi tAir tLu = some res)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    ∃ eqTauZ eqRluZ : GoldilocksExt5,
      eqEval (Array.ofFn (n := mHi) fun i => regs (DagReg.tauHi + i.val))
             (Array.ofFn (n := mHi) fun i => regs (DagReg.zHi + i.val)) = some eqTauZ ∧
      eqEval (Array.ofFn (n := mHi) fun i => regs (DagReg.rHiLu + i.val))
             (Array.ofFn (n := mHi) fun i => regs (DagReg.zHi + i.val)) = some eqRluZ ∧
      tAir.evalModel regs + tLu.evalModel regs =
        eqTauZ.toModel * (regs res.airReg).toModel +
        eqRluZ.toModel *
          ((regs DagReg.lamNum).toModel * (regs res.luNumReg).toModel +
           (regs DagReg.lamDen).toModel * (regs res.luDenReg).toModel) := by
  unfold peelOutAirRhsPair at h
  cases hA : peelAirTerm idx mHi tAir with
  | none => simp [hA] at h
  | some airReg =>
    cases hL : peelLuTerm idx mHi tLu with
    | none => simp [hA, hL] at h
    | some lr =>
      rcases lr with ⟨luNumReg, luDenReg⟩
      simp only [hA, hL, Option.some.injEq] at h
      subst h
      obtain ⟨eqTauZ, hEqT, hTA⟩ := peelAirTerm_sound hA hs
      obtain ⟨eqRluZ, hEqR, hTL⟩ := peelLuTerm_sound hL hs
      exact ⟨eqTauZ, eqRluZ, hEqT, hEqR, by rw [hTA, hTL]⟩

/-- Peel `DagReg.outAirRhs` in a pre-built `DagIndex`, checking `eq(tauHi, zHi)` and
`eq(rHiLu, zHi)` via `checkEqEvalAny` and returning `(airReg, luNumReg, luDenReg)`. -/
def peelOutAirRhsIdx (idx : DagIndex) (mHi : Nat) : Option OutAirRhsRegs :=
  match peelAddPair idx DagReg.outAirRhs with
  | none => none
  | some (t1, t2) =>
    match peelOutAirRhsPair idx mHi t1 t2 with
    | some res => some res
    | none => peelOutAirRhsPair idx mHi t2 t1

/-- Peel `DagReg.outAirRhs` directly from `dag : Array DagEntry`, checking both `eqEval` chains. -/
def peelOutAirRhs (mHi : Nat) (dag : Array DagEntry) : Option OutAirRhsRegs :=
  peelOutAirRhsIdx (DagIndex.build dag) mHi

/-- Soundness of `peelOutAirRhsIdx` over any `DagIndex`. -/
theorem peelOutAirRhsIdx_sound {idx : DagIndex} {mHi : Nat} {res : OutAirRhsRegs}
    {regs : Nat → GoldilocksExt5}
    (hpeel : peelOutAirRhsIdx idx mHi = some res)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    let zHi := Array.ofFn (n := mHi) fun i => regs (DagReg.zHi + i.val)
    let tauHi := Array.ofFn (n := mHi) fun i => regs (DagReg.tauHi + i.val)
    let rHiLu := Array.ofFn (n := mHi) fun i => regs (DagReg.rHiLu + i.val)
    ∃ eqTauZ eqRluZ : GoldilocksExt5,
      eqEval tauHi zHi = some eqTauZ ∧
      eqEval rHiLu zHi = some eqRluZ ∧
      regs DagReg.outAirRhs =
        (eqTauZ.mul (regs res.airReg)).add
          (eqRluZ.mul (((regs DagReg.lamNum).mul (regs res.luNumReg)).add
            ((regs DagReg.lamDen).mul (regs res.luDenReg)))) := by
  unfold peelOutAirRhsIdx at hpeel
  cases hp : peelAddPair idx DagReg.outAirRhs with
  | none => simp [hp] at hpeel
  | some t12 =>
    rcases t12 with ⟨t1, t2⟩
    simp only [hp] at hpeel
    have hadd := peelAddPair_toModel hp hs
    cases h1 : peelOutAirRhsPair idx mHi t1 t2 with
    | some r =>
      simp only [h1, Option.some.injEq] at hpeel
      subst hpeel
      obtain ⟨eqTauZ, eqRluZ, hEqT, hEqR, hSum⟩ := peelOutAirRhsPair_sound h1 hs
      refine ⟨eqTauZ, eqRluZ, hEqT, hEqR, toModel_injective ?_⟩
      simp only [ext5_toModel_add, ext5_toModel_mul]
      exact hadd.trans hSum
    | none =>
      simp only [h1] at hpeel
      obtain ⟨eqTauZ, eqRluZ, hEqT, hEqR, hSum⟩ := peelOutAirRhsPair_sound hpeel hs
      refine ⟨eqTauZ, eqRluZ, hEqT, hEqR, toModel_injective ?_⟩
      simp only [ext5_toModel_add, ext5_toModel_mul]
      exact (hadd.trans (add_comm _ _)).trans hSum

/-- Soundness of `peelOutAirRhs` directly on `dag : Array DagEntry`. -/
theorem peelOutAirRhs_sound {mHi : Nat} {dag : Array DagEntry} {res : OutAirRhsRegs}
    {regs : Nat → GoldilocksExt5}
    (hpeel : peelOutAirRhs mHi dag = some res)
    (hs : WhirVerSchedule.DagSatisfied dag regs) :
    let zHi := Array.ofFn (n := mHi) fun i => regs (DagReg.zHi + i.val)
    let tauHi := Array.ofFn (n := mHi) fun i => regs (DagReg.tauHi + i.val)
    let rHiLu := Array.ofFn (n := mHi) fun i => regs (DagReg.rHiLu + i.val)
    ∃ eqTauZ eqRluZ : GoldilocksExt5,
      eqEval tauHi zHi = some eqTauZ ∧
      eqEval rHiLu zHi = some eqRluZ ∧
      regs DagReg.outAirRhs =
        (eqTauZ.mul (regs res.airReg)).add
          (eqRluZ.mul (((regs DagReg.lamNum).mul (regs res.luNumReg)).add
            ((regs DagReg.lamDen).mul (regs res.luDenReg)))) :=
  peelOutAirRhsIdx_sound hpeel (by simpa [DagIndex.build_dag] using hs)

/-! ## 4. Compile-Time Axiom Guards -/

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.coreChipV2Residuals_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coreChipV2Residuals_map

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkCoreAirResidualIdx_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkCoreAirResidualIdx_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkCoreAirResidual_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkCoreAirResidual_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.peelOutAirRhsIdx_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms peelOutAirRhsIdx_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.peelOutAirRhs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms peelOutAirRhs_sound

end Cryptix.CertiWHIR.Exec.DagCheck
