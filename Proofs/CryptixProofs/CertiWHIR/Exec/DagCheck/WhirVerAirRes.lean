import CryptixProofs.CertiWHIR.Exec.DagCheck.Core

/-!
# Certified Static Checker for `WhirVerAir` Algebraic Residuals (`evalWhirVerBankedAirResidual`)

Statically verifies that a register `airReg` inside a compiled `WhirVerDag` (`Array DagEntry`)
computes `evalWhirVerBankedAirResidual zHi wCur wShift (regs DagReg.zeta)` — the `476`-term
`zeta`-power-weighted fold of `whirVerAirResiduals` — for ALL `regs : Nat → GoldilocksExt5`
satisfying `WhirVerSchedule.DagSatisfied dag regs`:

1. **`whirVerAirResiduals_map`:** Lightweight `FieldOpsHom` transport proving that evaluating
   `whirVerAirResiduals (EF := SPoly)` under `SPoly.eval env` equals
   `(whirVerAirResiduals (EF := GoldilocksExt5) ...).map GoldilocksExt5.toModel`.
2. **`whirVerAirResiduals_length`:** Exact residual count (`476`) across all 16 sub-chips.
3. **`checkWhirVerAirResidual` & `checkWhirVerAirResidualWithIndex`:** Peels the `476`-term
   `DagReg.zeta` power sum from `airReg` via `Core.peelPowerSum` and checks every peeled
   `LinTerm` against `whirVerAirResiduals (EF := SPoly)` in one shared `DagMemo` pass via
   `Core.checkLinTermsSPolyEq`.
4. **`checkWhirVerAirResidual_sound`:** Zero-`sorry`, standard-axioms-only soundness theorem
   yielding exact equality in `GoldilocksExt5` against `evalWhirVerBankedAirResidual`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.DagCheck

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.WhirVerSchedule

/-! ## 1. Lightweight `FieldOpsHom` Transport for `whirVerAirResiduals` -/

section FieldOpsHomTransport

/-- Lightweight ring homomorphism between two `FieldOps` carriers (ignoring `inv` and `beq`). -/
private structure FieldOpsHom (A B : Type) [FieldOps A] [FieldOps B] where
  toFun    : A → B
  map_zero : toFun 0 = 0
  map_one  : toFun 1 = 1
  map_add  : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_sub  : ∀ x y, toFun (x - y) = toFun x - toFun y
  map_mul  : ∀ x y, toFun (x * y) = toFun x * toFun y
  map_neg  : ∀ x, toFun (-x) = -toFun x

/-- Section-local `FieldOps` instance on `Fp5Model` (not exported, avoiding any instance diamond). -/
private noncomputable local instance instFp5ModelFieldOps : FieldOps Fp5Model where
  zero := (0 : Fp5Model)
  one := (1 : Fp5Model)
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg := (- ·)
  inv := Inv.inv
  beq := fun _ _ => false

/-- Pointwise map across a `MacroRow`. -/
@[inline] private def mapMacroRow {A B : Type} (f : A → B) (w : MacroRow A) : MacroRow B :=
  fun b c => f (w b c)

/-- Pointwise map across a `ShiftIn`. -/
@[inline] private def mapShiftIn {A B : Type} (f : A → B) (s : ShiftIn A) : ShiftIn B where
  aIn j := f (s.aIn j)
  cIn j := f (s.cIn j)
  bIn j := f (s.bIn j)
  dIn j := f (s.dIn j)
  sGPrev r := f (s.sGPrev r)
  sBInitPrev r := f (s.sBInitPrev r)

variable {A B : Type} [FieldOps A] [FieldOps B] (φ : FieldOpsHom A B)

private theorem FieldOpsHom.map_fieldOfNatBits (bits n : Nat) :
    φ.toFun (fieldOfNatBits (F := A) bits n) = fieldOfNatBits (F := B) bits n := by
  induction bits generalizing n with
  | zero => exact φ.map_zero
  | succ bits ih =>
    unfold fieldOfNatBits
    dsimp only
    split_ifs <;> simp only [φ.map_add, φ.map_one, ih]

private theorem FieldOpsHom.map_fieldOfNat (n : Nat) :
    φ.toFun (fieldOfNat (F := A) n) = fieldOfNat (F := B) n :=
  φ.map_fieldOfNatBits _ _

private theorem FieldOpsHom.map_array_getD_zero (arr : Array A) (k : Nat) :
    φ.toFun (arr.getD k 0) = (arr.map φ.toFun).getD k 0 := by
  simp only [Array.getD, Array.size_map]
  split_ifs with h
  · simp [Array.getElem_map]
  · exact φ.map_zero

private theorem FieldOpsHom.map_threeF :
    φ.toFun (threeF (EF := A)) = threeF (EF := B) := by
  unfold threeF; simp only [φ.map_add, φ.map_one]

private theorem FieldOpsHom.map_lo32 (u : Fin 8 → A) :
    φ.toFun (lo32 u) = lo32 (fun j => φ.toFun (u j)) := by
  unfold lo32; simp only [φ.map_add, φ.map_mul, φ.map_fieldOfNat]

private theorem FieldOpsHom.map_hi32 (u : Fin 8 → A) :
    φ.toFun (hi32 u) = hi32 (fun j => φ.toFun (u j)) := by
  unfold hi32; simp only [φ.map_add, φ.map_mul, φ.map_fieldOfNat]

private theorem FieldOpsHom.map_eqLane (l : Fin 4) (x0 x1 : A) :
    φ.toFun (eqLane l x0 x1) = eqLane l (φ.toFun x0) (φ.toFun x1) := by
  unfold eqLane
  dsimp only
  split_ifs <;> simp only [φ.map_mul, φ.map_sub, φ.map_one]

private theorem FieldOpsHom.map_selT (w : MacroRow A) :
    φ.toFun (selT w) = selT (mapMacroRow φ.toFun w) := by
  unfold selT; simp only [φ.map_sub, φ.map_one, mapMacroRow, selG, selBInit, selE, selBFin]

private theorem FieldOpsHom.map_selWhirVerSub (w : MacroRow A) (k : Fin 14) :
    φ.toFun (selWhirVerSub w k) = selWhirVerSub (mapMacroRow φ.toFun w) k := rfl

private theorem FieldOpsHom.map_selWhirVerSubSum (w : MacroRow A) :
    φ.toFun (selWhirVerSubSum w) = selWhirVerSubSum (mapMacroRow φ.toFun w) := by
  unfold selWhirVerSubSum; simp only [φ.map_add, mapMacroRow]

private theorem FieldOpsHom.map_selWhirVerLut (w : MacroRow A) :
    φ.toFun (selWhirVerLut w) = selWhirVerLut (mapMacroRow φ.toFun w) := by
  unfold selWhirVerLut; simp only [φ.map_sub, φ.map_one, φ.map_selWhirVerSubSum]

private theorem FieldOpsHom.map_ext5FmaBankResiduals (sE : A) (a b d out : Fin 5 → A) :
    (ext5FmaBankResiduals sE a b d out).map φ.toFun =
    ext5FmaBankResiduals (φ.toFun sE) (fun k => φ.toFun (a k)) (fun k => φ.toFun (b k))
      (fun k => φ.toFun (d k)) (fun k => φ.toFun (out k)) := by
  unfold ext5FmaBankResiduals
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul, φ.map_threeF]

private theorem FieldOpsHom.map_list_foldl_add {α : Type} (l : List α) (f : α → A) (init : A) :
    φ.toFun (l.foldl (fun acc x => acc + f x) init) =
    l.foldl (fun acc x => acc + φ.toFun (f x)) (φ.toFun init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih => simp only [List.foldl_cons, ih, φ.map_add]

private theorem FieldOpsHom.map_globalSelectorResiduals (w : MacroRow A) :
    (globalSelectorResiduals w).map φ.toFun =
    globalSelectorResiduals (mapMacroRow φ.toFun w) := by
  unfold globalSelectorResiduals
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one,
    selG, selBInit, selE, selBFin, mapMacroRow]

private theorem FieldOpsHom.map_whirVerSubSelectorResiduals (w : MacroRow A) :
    (whirVerSubSelectorResiduals w).map φ.toFun =
    whirVerSubSelectorResiduals (mapMacroRow φ.toFun w) := by
  unfold whirVerSubSelectorResiduals
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    φ.map_sub, φ.map_mul, φ.map_one, φ.map_selT, φ.map_selWhirVerSubSum, φ.map_selWhirVerSub]

private theorem FieldOpsHom.map_gCallResiduals (inv2_32 : A) (w : MacroRow A) (sIn : ShiftIn A) :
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
    simp only [φ.map_add, φ.map_sub, φ.map_mul, φ.map_lo32, φ.map_hi32]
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

private theorem FieldOpsHom.map_b2BoundaryWithPredResiduals
    (xHi : Array A) (w : MacroRow A) (sIn : ShiftIn A) :
    (b2BoundaryWithPredResiduals xHi w sIn).map φ.toFun =
    b2BoundaryWithPredResiduals (xHi.map φ.toFun) (mapMacroRow φ.toFun w) (mapShiftIn φ.toFun sIn) := by
  unfold b2BoundaryWithPredResiduals b2FinPredResiduals h0OfBits
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_flatMap,
    Function.comp_def, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, φ.map_fieldOfNat,
    φ.map_eqLane, φ.map_array_getD_zero]
  refine congrArg₂ (· ++ ·) rfl ?_
  refine List.flatMap_congr fun j _ => ?_
  split_ifs <;> simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul,
    φ.map_one, φ.map_fieldOfNat, φ.map_eqLane, φ.map_array_getD_zero] <;> rfl

private theorem FieldOpsHom.map_ext5DagResiduals (w : MacroRow A) :
    (ext5DagResiduals w).map φ.toFun = ext5DagResiduals (mapMacroRow φ.toFun w) := by
  unfold ext5DagResiduals
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap,
    φ.map_ext5FmaBankResiduals, φ.map_sub, φ.map_mul, φ.map_one,
    selE, ext5InvMode, ext5A, ext5B, ext5D, ext5Out, mapMacroRow]
  refine congrArg₂ List.append rfl ?_
  refine List.flatMap_congr fun r _ => ?_
  fin_cases r <;>
    simp only [beq_self_eq_true, show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
      show (3 == 0) = false from rfl, show (4 == 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, φ.map_one, φ.map_zero]

private theorem FieldOpsHom.map_whirVerCarry4TableResiduals (w : MacroRow A) :
    (whirVerCarry4TableResiduals w).map φ.toFun =
    whirVerCarry4TableResiduals (mapMacroRow φ.toFun w) := by
  unfold whirVerCarry4TableResiduals selWhirVerLutFull
  simp only [List.map_map, Function.comp_def, φ.map_sub, φ.map_mul, φ.map_one,
    φ.map_selT, φ.map_selWhirVerLut, mapMacroRow]

private theorem FieldOpsHom.map_whirVerFsmSharedResiduals (w : MacroRow A) :
    (whirVerFsmSharedResiduals w).map φ.toFun =
    whirVerFsmSharedResiduals (mapMacroRow φ.toFun w) := by
  unfold whirVerFsmSharedResiduals
  simp only [List.map_cons, φ.map_ext5FmaBankResiduals, φ.map_add, φ.map_sub, φ.map_mul,
    φ.map_fieldOfNat, φ.map_selT, φ.map_selWhirVerSub, mapMacroRow]

private theorem FieldOpsHom.map_fsmMathAResiduals (w : MacroRow A) :
    (fsmMathAResiduals w).map φ.toFun = fsmMathAResiduals (mapMacroRow φ.toFun w) := by
  unfold fsmMathAResiduals selFsmMathA
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_flatMap,
    Function.comp_def, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one,
    φ.map_fieldOfNat, φ.map_selT, φ.map_selWhirVerSub,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl,
    show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl,
    mapMacroRow]
  refine congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append rfl ?_) rfl) rfl
  refine List.flatMap_congr fun k _ => ?_
  fin_cases k <;>
    simp only [beq_self_eq_true, show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
      show (3 == 0) = false from rfl, show (4 == 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, φ.map_zero]

private theorem FieldOpsHom.map_fsmMathBResiduals (w : MacroRow A) :
    (fsmMathBResiduals w).map φ.toFun = fsmMathBResiduals (mapMacroRow φ.toFun w) := by
  unfold fsmMathBResiduals selFsmMathB
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_flatMap,
    Function.comp_def, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one,
    φ.map_fieldOfNat, φ.map_selT, φ.map_selWhirVerSub,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl,
    mapMacroRow]
  refine congrArg₂ List.append rfl ?_
  refine List.flatMap_congr fun k _ => ?_
  fin_cases k <;>
    simp only [beq_self_eq_true, show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
      show (3 == 0) = false from rfl, show (4 == 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, gt_iff_lt, Nat.not_lt_zero, Nat.zero_lt_succ,
      List.map_append, List.map_cons, List.map_nil,
      φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, φ.map_zero, φ.map_selT, φ.map_selWhirVerSub]

private theorem FieldOpsHom.map_fsmMerkleResiduals (w : MacroRow A) :
    (fsmMerkleResiduals w).map φ.toFun = fsmMerkleResiduals (mapMacroRow φ.toFun w) := by
  unfold fsmMerkleResiduals selFsmMerkle
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_flatMap,
    Function.comp_def, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one,
    φ.map_fieldOfNat, φ.map_selT, φ.map_selWhirVerSub,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl,
    mapMacroRow]
  refine congrArg₂ List.append (congrArg₂ List.append rfl ?_) rfl
  refine List.flatMap_congr fun k _ => ?_
  fin_cases k <;>
    simp only [beq_self_eq_true, show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
      show (3 == 0) = false from rfl, show (4 == 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, φ.map_one, φ.map_zero]

private theorem FieldOpsHom.map_fsmChOh (w : MacroRow A) (k : Fin 20) :
    φ.toFun (fsmChOh w k) = fsmChOh (mapMacroRow φ.toFun w) k := by
  unfold fsmChOh; split_ifs <;> rfl

private theorem FieldOpsHom.map_fsmChResiduals (w : MacroRow A) :
    (fsmChResiduals w).map φ.toFun = fsmChResiduals (mapMacroRow φ.toFun w) := by
  unfold fsmChResiduals selFsmCh
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, φ.map_zero, φ.map_fieldOfNat,
    φ.map_selT, φ.map_selWhirVerSub, φ.map_fsmChOh, φ.map_list_foldl_add, mapMacroRow]

private theorem FieldOpsHom.map_sDagAuthResiduals (w : MacroRow A) :
    (sDagAuthResiduals w).map φ.toFun = sDagAuthResiduals (mapMacroRow φ.toFun w) := by
  unfold sDagAuthResiduals selDagAuth
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one,
    φ.map_fieldOfNat, φ.map_lo32, φ.map_hi32, φ.map_selT, φ.map_selWhirVerSub, mapMacroRow]

private theorem FieldOpsHom.map_sMemResidualsWith (selM : A) (w : MacroRow A) :
    (sMemResidualsWith selM w).map φ.toFun =
    sMemResidualsWith (φ.toFun selM) (mapMacroRow φ.toFun w) := by
  unfold sMemResidualsWith
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul,
    φ.map_fieldOfNat, mapMacroRow]

private theorem FieldOpsHom.map_whirVerDMerkleResiduals (w : MacroRow A) :
    (whirVerDMerkleResiduals w).map φ.toFun = whirVerDMerkleResiduals (mapMacroRow φ.toFun w) := by
  unfold whirVerDMerkleResiduals
  simp only [List.map_cons, List.map_nil, φ.map_sub, φ.map_mul, φ.map_one,
    φ.map_selT, φ.map_selWhirVerSub, mapMacroRow]

private theorem FieldOpsHom.map_dPackResidualsWith (selDp inv2 inv256 : A) (w : MacroRow A) :
    (dPackResidualsWith selDp inv2 inv256 w).map φ.toFun =
    dPackResidualsWith (φ.toFun selDp) (φ.toFun inv2) (φ.toFun inv256) (mapMacroRow φ.toFun w) := by
  unfold dPackResidualsWith
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, φ.map_fieldOfNat,
    φ.map_lo32, φ.map_hi32, mapMacroRow]

private theorem FieldOpsHom.map_dChainResidualsWith (selDc : A) (w : MacroRow A) :
    (dChainResidualsWith selDc w).map φ.toFun =
    dChainResidualsWith (φ.toFun selDc) (mapMacroRow φ.toFun w) := by
  unfold dChainResidualsWith
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap,
    φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, φ.map_fieldOfNat, mapMacroRow]

/-- Universal `FieldOpsHom` transport across all 16 sub-chips of `whirVerAirResiduals`. -/
private theorem whirVerAirResiduals_mapHom
    (inv2_32 inv2 inv256 : A) (xHi : Array A) (w : MacroRow A) (sIn : ShiftIn A) :
    (whirVerAirResiduals inv2_32 inv2 inv256 xHi w sIn).map φ.toFun =
    whirVerAirResiduals (φ.toFun inv2_32) (φ.toFun inv2) (φ.toFun inv256)
      (xHi.map φ.toFun) (mapMacroRow φ.toFun w) (mapShiftIn φ.toFun sIn) := by
  unfold whirVerAirResiduals
  simp only [List.map_append,
    φ.map_globalSelectorResiduals, φ.map_whirVerSubSelectorResiduals,
    φ.map_gCallResiduals, φ.map_b2BoundaryWithPredResiduals, φ.map_ext5DagResiduals,
    φ.map_whirVerCarry4TableResiduals, φ.map_whirVerFsmSharedResiduals,
    φ.map_fsmMathAResiduals, φ.map_fsmMathBResiduals, φ.map_fsmMerkleResiduals,
    φ.map_fsmChResiduals, φ.map_sDagAuthResiduals, φ.map_sMemResidualsWith,
    φ.map_whirVerDMerkleResiduals, φ.map_dPackResidualsWith, φ.map_dChainResidualsWith,
    φ.map_mul, φ.map_selT, φ.map_selWhirVerSub]

private noncomputable def spolyEvalHom (env : Nat → Fp5Model) : FieldOpsHom SPoly Fp5Model where
  toFun    := SPoly.eval env
  map_zero := SPoly.eval_zero_inst env
  map_one  := SPoly.eval_one_inst env
  map_add  := SPoly.eval_add_inst env
  map_sub  := SPoly.eval_sub_inst env
  map_mul  := SPoly.eval_mul_inst env
  map_neg  := SPoly.eval_neg_inst env

private noncomputable def ext5ToModelHom : FieldOpsHom GoldilocksExt5 Fp5Model where
  toFun    := GoldilocksExt5.toModel
  map_zero := ext5_toModel_zero
  map_one  := ext5_toModel_one
  map_add  := ext5_toModel_add
  map_sub  := ext5_toModel_sub
  map_mul  := ext5_toModel_mul
  map_neg  := ext5_toModel_neg

private theorem whirVerAirResiduals_congr {EF : Type} [FieldOps EF]
    {a1 a2 b1 b2 c1 c2 : EF} {x1 x2 : Array EF} {w1 w2 : MacroRow EF} {s1 s2 : ShiftIn EF}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hx : x1 = x2) (hw : w1 = w2) (hs : s1 = s2) :
    whirVerAirResiduals a1 b1 c1 x1 w1 s1 = whirVerAirResiduals a2 b2 c2 x2 w2 s2 := by
  subst ha; subst hb; subst hc; subst hx; subst hw; subst hs; rfl

/-- `FieldOpsHom` transport theorem for `whirVerAirResiduals`: evaluating
`whirVerAirResiduals (EF := SPoly)` under `SPoly.eval env` equals
`(whirVerAirResiduals (EF := GoldilocksExt5) ...).map GoldilocksExt5.toModel` whenever all
inputs agree under `SPoly.eval env` vs. `GoldilocksExt5.toModel`. -/
theorem whirVerAirResiduals_map (env : Nat → Fp5Model)
    (inv2_32P inv2P inv256P : SPoly) (xHiP : Array SPoly)
    (wP : MacroRow SPoly) (sInP : ShiftIn SPoly)
    (inv2_32E inv2E inv256E : GoldilocksExt5) (xHiE : Array GoldilocksExt5)
    (wE : MacroRow GoldilocksExt5) (sInE : ShiftIn GoldilocksExt5)
    (hInv2_32 : inv2_32P.eval env = inv2_32E.toModel)
    (hInv2    : inv2P.eval env = inv2E.toModel)
    (hInv256  : inv256P.eval env = inv256E.toModel)
    (hXHi     : xHiP.map (SPoly.eval env) = xHiE.map GoldilocksExt5.toModel)
    (hW       : ∀ b c, (wP b c).eval env = (wE b c).toModel)
    (hAIn     : ∀ j, (sInP.aIn j).eval env = (sInE.aIn j).toModel)
    (hCIn     : ∀ j, (sInP.cIn j).eval env = (sInE.cIn j).toModel)
    (hBIn     : ∀ j, (sInP.bIn j).eval env = (sInE.bIn j).toModel)
    (hDIn     : ∀ j, (sInP.dIn j).eval env = (sInE.dIn j).toModel)
    (hSGPrev  : ∀ r, (sInP.sGPrev r).eval env = (sInE.sGPrev r).toModel)
    (hSBPrev  : ∀ r, (sInP.sBInitPrev r).eval env = (sInE.sBInitPrev r).toModel) :
    (whirVerAirResiduals inv2_32P inv2P inv256P xHiP wP sInP).map (SPoly.eval env) =
      (whirVerAirResiduals inv2_32E inv2E inv256E xHiE wE sInE).map GoldilocksExt5.toModel := by
  have hL := whirVerAirResiduals_mapHom (spolyEvalHom env)
    inv2_32P inv2P inv256P xHiP wP sInP
  have hR := whirVerAirResiduals_mapHom ext5ToModelHom
    inv2_32E inv2E inv256E xHiE wE sInE
  have hW' : mapMacroRow (spolyEvalHom env).toFun wP = mapMacroRow ext5ToModelHom.toFun wE := by
    funext b c; exact hW b c
  have hS' : mapShiftIn (spolyEvalHom env).toFun sInP = mapShiftIn ext5ToModelHom.toFun sInE := by
    cases sInP; cases sInE
    simp only [mapShiftIn, ShiftIn.mk.injEq]
    exact ⟨funext hAIn, funext hCIn, funext hBIn, funext hDIn, funext hSGPrev, funext hSBPrev⟩
  have hMid := whirVerAirResiduals_congr
    (show (spolyEvalHom env).toFun inv2_32P = ext5ToModelHom.toFun inv2_32E from hInv2_32)
    (show (spolyEvalHom env).toFun inv2P = ext5ToModelHom.toFun inv2E from hInv2)
    (show (spolyEvalHom env).toFun inv256P = ext5ToModelHom.toFun inv256E from hInv256)
    (show xHiP.map (spolyEvalHom env).toFun = xHiE.map ext5ToModelHom.toFun from hXHi)
    hW' hS'
  exact hL.trans (hMid.trans hR.symm)

/-- Exact residual count of `whirVerAirResiduals` (`476`, independent of `EF` and inputs). -/
def whirVerAirResidualCount : Nat := 476

/-- Local `FieldOps Unit` instance for zero-cost structural length verification. -/
private local instance instUnitFieldOps : FieldOps Unit where
  zero := ()
  one := ()
  add _ _ := ()
  sub _ _ := ()
  mul _ _ := ()
  neg _ := ()
  inv _ := ()
  beq _ _ := true

private def toUnitHom (EF : Type) [FieldOps EF] : FieldOpsHom EF Unit where
  toFun _ := ()
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_sub _ _ := rfl
  map_mul _ _ := rfl
  map_neg _ := rfl

private theorem b2BoundaryWithPredResiduals_unit_length (xHi : Array Unit)
    (w : MacroRow Unit) (sIn : ShiftIn Unit) :
    (b2BoundaryWithPredResiduals xHi w sIn).length = 43 := by
  unfold b2BoundaryWithPredResiduals b2FinPredResiduals
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange, List.length_flatMap, apply_ite List.length]
  decide

private theorem whirVerAirResiduals_unit_length (xHi : Array Unit)
    (w : MacroRow Unit) (sIn : ShiftIn Unit) :
    (whirVerAirResiduals () () () xHi w sIn).length = whirVerAirResidualCount := by
  have hw : w = fun _ _ => () := by funext b c; rfl
  have hs : sIn = ⟨fun _ => (), fun _ => (), fun _ => (), fun _ => (), fun _ => (), fun _ => ()⟩ := by
    cases sIn; rfl
  subst hw; subst hs
  unfold whirVerAirResiduals whirVerAirResidualCount
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_append, List.length_append, List.length_append,
    b2BoundaryWithPredResiduals_unit_length]
  decide

/-- Every instantiation of `whirVerAirResiduals` produces exactly `476` residuals. -/
theorem whirVerAirResiduals_length {EF : Type} [FieldOps EF]
    (inv2_32 inv2 inv256 : EF) (xHi : Array EF) (w : MacroRow EF) (sIn : ShiftIn EF) :
    (whirVerAirResiduals inv2_32 inv2 inv256 xHi w sIn).length = whirVerAirResidualCount := by
  have h := congrArg List.length
    (whirVerAirResiduals_mapHom (toUnitHom EF) inv2_32 inv2 inv256 xHi w sIn)
  rw [List.length_map, whirVerAirResiduals_unit_length] at h
  exact h

end FieldOpsHomTransport

/-! ## 2. Executable Symbolic Checker (`checkWhirVerAirResidual`) & Soundness -/

/-- Bounded-horizon evaluation fuel for `WhirVerAir` residual sub-DAGs
(production bridged DAGs have max residual sub-expression depth `23`). -/
def whirVerAirEvalFuel : Nat := 64

/-- Atom cut-point map for `WhirVerAir` residuals:
- `DagReg.flat120 + i` (`0 ≤ i < 120`) ↦ symbolic variable `i` (`wCur[0..79]`, `wShift[80..119]`),
- `DagReg.zHi + i` (`0 ≤ i < mHi`) ↦ symbolic variable `120 + i`
  (since `DagReg.zHi = DagReg.flat120 + 120`, these two ranges are contiguous and disjoint). -/
@[inline] def whirVerAirAtoms (mHi reg : Nat) : Option Nat :=
  if DagReg.flat120 ≤ reg && reg < DagReg.flat120 + 120 + mHi then
    some (reg - DagReg.flat120)
  else
    none

/-- Canonical `476`-element symbolic `SPoly` list for `whirVerAirResiduals` over `wCur[0..79]`,
`wShift[80..119]`, and `zHi[120..120+mHi-1]`. -/
def whirVerAirResidualsSPoly (mHi : Nat) : List SPoly :=
  let xHi : Array SPoly := Array.ofFn (n := mHi) fun i => SPoly.var (120 + i.val)
  let w : MacroRow SPoly := fun b c => SPoly.var (20 * b.val + c.val)
  let sIn : ShiftIn SPoly := {
    aIn := fun j => SPoly.var (80 + j.val)
    cIn := fun j => SPoly.var (88 + j.val)
    bIn := fun j => SPoly.var (96 + j.val)
    dIn := fun j => SPoly.var (104 + j.val)
    sGPrev := fun r => SPoly.var (112 + r.val)
    sBInitPrev := fun r => SPoly.var (116 + r.val)
  }
  whirVerAirResiduals (SPoly.const inv2_32Base) (SPoly.const inv2Base) (SPoly.const inv256Base)
    xHi w sIn

theorem whirVerAirResidualsSPoly_length (mHi : Nat) :
    (whirVerAirResidualsSPoly mHi).length = whirVerAirResidualCount :=
  whirVerAirResiduals_length _ _ _ _ _ _

/-- Verify against a pre-built `DagIndex` that `airReg` computes the `476`-term
`DagReg.zeta`-power-weighted fold of `whirVerAirResiduals`:
1. Peels the `476`-term power sum from `airReg` with base `DagReg.zeta` via `peelPowerSum`.
2. Checks all `476` peeled `LinTerm`s against `whirVerAirResidualsSPoly mHi` under a single
   shared `DagMemo` via `checkLinTermsSPolyEq`. -/
def checkWhirVerAirResidualWithIndex (idx : DagIndex) (mHi airReg : Nat) : Bool :=
  match peelPowerSum idx DagReg.zeta whirVerAirResidualCount airReg with
  | none => false
  | some terms =>
    let expected := whirVerAirResidualsSPoly mHi
    checkLinTermsSPolyEq idx (whirVerAirAtoms mHi) whirVerAirEvalFuel (terms.zip expected)

/-- Verify that `airReg` in `dag : Array DagEntry` computes
`evalWhirVerBankedAirResidual zHi wCur wShift (regs DagReg.zeta)`. -/
def checkWhirVerAirResidual (mHi airReg : Nat) (dag : Array DagEntry) : Bool :=
  checkWhirVerAirResidualWithIndex (DagIndex.build dag) mHi airReg

private theorem extract_flat120_getBang (regs : Nat → GoldilocksExt5)
    (start stop k : Nat) (hstop : stop ≤ 120) (hk : k < stop - start) :
    ((Array.ofFn (n := 120) fun i => regs (DagReg.flat120 + i.val)).extract start stop)[k]! =
      regs (DagReg.flat120 + (start + k)) := by
  have hsz : ((Array.ofFn (n := 120) fun i => regs (DagReg.flat120 + i.val)).extract start stop).size =
      stop - start := by
    simp [Array.size_extract, Nat.min_eq_left hstop]
  rw [getElem!_pos _ k (by rw [hsz]; exact hk), Array.getElem_extract, Array.getElem_ofFn]

private theorem eval_const_eq_toModel_embed (env : Nat → Fp5Model) (c : Goldilocks) :
    (SPoly.const c).eval env = (GoldilocksExt5.embed c).toModel := by
  rw [SPoly.eval_const, toModel_embed, Fp5Model.embedHom_apply]

/-- Soundness of `checkWhirVerAirResidualWithIndex` for an arbitrary `DagIndex`. -/
theorem checkWhirVerAirResidualWithIndex_sound {idx : DagIndex} {mHi airReg : Nat}
    {regs : Nat → GoldilocksExt5}
    (hchk : checkWhirVerAirResidualWithIndex idx mHi airReg = true)
    (hs : WhirVerSchedule.DagSatisfied idx.dag regs) :
    let w120 := Array.ofFn (n := 120) fun i => regs (DagReg.flat120 + i.val)
    let zHi := Array.ofFn (n := mHi) fun i => regs (DagReg.zHi + i.val)
    ∀ (wCur : MacroRow GoldilocksExt5) (wShift : ShiftIn GoldilocksExt5),
      macroRowOfArray (w120.extract 0 80) = some wCur →
      shiftInOfArray (w120.extract 80 120) = some wShift →
      regs airReg = evalWhirVerBankedAirResidual zHi wCur wShift (regs DagReg.zeta) := by
  intro w120 zHi wCur wShift hMacro hShift
  unfold checkWhirVerAirResidualWithIndex at hchk
  cases hpeel : peelPowerSum idx DagReg.zeta whirVerAirResidualCount airReg with
  | none => simp [hpeel] at hchk
  | some terms =>
    simp only [hpeel] at hchk
    let env : Nat → Fp5Model := fun v => (regs (DagReg.flat120 + v)).toModel
    have hatoms : ∀ reg v, whirVerAirAtoms mHi reg = some v → env v = (regs reg).toModel := by
      intro reg v ha
      unfold whirVerAirAtoms at ha
      split_ifs at ha with hcond
      · cases ha
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hreg : DagReg.flat120 + (reg - DagReg.flat120) = reg := Nat.add_sub_of_le hcond.1
        simp only [env, hreg]
    have hlin := checkLinTermsSPolyEq_sound hchk hs hatoms
    have hwSz : (w120.extract 0 80).size = 80 := by
      simp [w120, Array.size_extract]
    have hsSz : (w120.extract 80 120).size = 40 := by
      simp [w120, Array.size_extract]
    have hwEq : wCur = fun b c => (w120.extract 0 80)[20 * b.val + c.val]! := by
      unfold macroRowOfArray at hMacro
      simp only [hwSz, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hMacro
      exact hMacro.symm
    have hsEq : wShift =
        { aIn := fun j => (w120.extract 80 120)[j.val]!
          cIn := fun j => (w120.extract 80 120)[8 + j.val]!
          bIn := fun j => (w120.extract 80 120)[16 + j.val]!
          dIn := fun j => (w120.extract 80 120)[24 + j.val]!
          sGPrev := fun r => (w120.extract 80 120)[32 + r.val]!
          sBInitPrev := fun r => (w120.extract 80 120)[36 + r.val]! } := by
      unfold shiftInOfArray at hShift
      simp only [hsSz, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hShift
      exact hShift.symm
    have hXHi : (Array.ofFn (n := mHi) fun i => SPoly.var (120 + i.val)).map (SPoly.eval env) =
        zHi.map GoldilocksExt5.toModel := by
      apply Array.ext
      · simp [zHi]
      · intro i hi1 hi2
        have him : i < mHi := by simpa using hi1
        simp only [zHi, Array.getElem_map, Array.getElem_ofFn, SPoly.eval_var, env]
        have haddr : DagReg.flat120 + (120 + i) = DagReg.zHi + i := by
          unfold DagReg.flat120 DagReg.zHi; omega
        rw [haddr]
    have hW : ∀ (b : Fin 4) (c : Fin 20),
        (SPoly.var (20 * b.val + c.val)).eval env = (wCur b c).toModel := by
      intro b c
      rw [hwEq, SPoly.eval_var]
      dsimp only
      rw [extract_flat120_getBang regs 0 80 (20 * b.val + c.val)
        (by decide) (by omega), Nat.zero_add]
    have hShiftSlot : ∀ (off k : Nat) (hk : off + k < 40),
        (SPoly.var (80 + off + k)).eval env =
          ((w120.extract 80 120)[off + k]!).toModel := by
      intro off k hk
      rw [SPoly.eval_var, extract_flat120_getBang regs 80 120 (off + k)
        (by decide) (by omega)]
      simp only [env, Nat.add_assoc]
    have hMap : (whirVerAirResidualsSPoly mHi).map (SPoly.eval env) =
        (whirVerAirResiduals inv2_32Ext5 inv2Ext5 inv256Ext5 zHi wCur wShift).map
          GoldilocksExt5.toModel := by
      unfold whirVerAirResidualsSPoly
      exact whirVerAirResiduals_map env
        (SPoly.const inv2_32Base) (SPoly.const inv2Base) (SPoly.const inv256Base)
        (Array.ofFn (n := mHi) fun i => SPoly.var (120 + i.val))
        (fun b c => SPoly.var (20 * b.val + c.val))
        { aIn := fun j => SPoly.var (80 + j.val)
          cIn := fun j => SPoly.var (88 + j.val)
          bIn := fun j => SPoly.var (96 + j.val)
          dIn := fun j => SPoly.var (104 + j.val)
          sGPrev := fun r => SPoly.var (112 + r.val)
          sBInitPrev := fun r => SPoly.var (116 + r.val) }
        inv2_32Ext5 inv2Ext5 inv256Ext5 zHi wCur wShift
        (eval_const_eq_toModel_embed env inv2_32Base)
        (eval_const_eq_toModel_embed env inv2Base)
        (eval_const_eq_toModel_embed env inv256Base)
        hXHi hW
        (fun j => by rw [hsEq]; simpa using hShiftSlot 0 j.val (by omega))
        (fun j => by rw [hsEq]; simpa [Nat.add_assoc] using hShiftSlot 8 j.val (by omega))
        (fun j => by rw [hsEq]; simpa [Nat.add_assoc] using hShiftSlot 16 j.val (by omega))
        (fun j => by rw [hsEq]; simpa [Nat.add_assoc] using hShiftSlot 24 j.val (by omega))
        (fun r => by rw [hsEq]; simpa [Nat.add_assoc] using hShiftSlot 32 r.val (by omega))
        (fun r => by rw [hsEq]; simpa [Nat.add_assoc] using hShiftSlot 36 r.val (by omega))
    have hrsLen :
        (whirVerAirResiduals inv2_32Ext5 inv2Ext5 inv256Ext5 zHi wCur wShift).length =
          whirVerAirResidualCount :=
      whirVerAirResiduals_length _ _ _ _ _ _
    have hexpLen : (whirVerAirResidualsSPoly mHi).length = whirVerAirResidualCount :=
      whirVerAirResidualsSPoly_length mHi
    unfold evalWhirVerBankedAirResidual
    refine peelPowerSum_foldResiduals_sound (by rw [hrsLen]; exact hpeel) hs ?_
    intro i h1 h2
    have hiExp : i < (whirVerAirResidualsSPoly mHi).length := by omega
    have hiZip : i < (terms.zip (whirVerAirResidualsSPoly mHi)).length := by
      simp [List.length_zip, h1, hiExp]
    have hmem : (terms[i]'h1, (whirVerAirResidualsSPoly mHi)[i]'hiExp) ∈
        terms.zip (whirVerAirResidualsSPoly mHi) := by
      rw [← List.getElem_zip (i := i) (h := hiZip)]
      exact List.getElem_mem hiZip
    have hterm : terms[i].evalModel regs = ((whirVerAirResidualsSPoly mHi)[i]'hiExp).eval env :=
      hlin _ hmem
    have hmapI := congrArg (fun l => l[i]?) hMap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hiExp, List.getElem?_eq_getElem h2,
      Option.map_some, Option.some.injEq] at hmapI
    exact hterm.trans hmapI

/-- Main soundness theorem for `checkWhirVerAirResidual`:
whenever `checkWhirVerAirResidual mHi airReg dag = true` and `WhirVerSchedule.DagSatisfied dag regs`,
register `airReg` evaluates identically to `evalWhirVerBankedAirResidual zHi wCur wShift (regs DagReg.zeta)`. -/
theorem checkWhirVerAirResidual_sound {mHi airReg : Nat}
    {dag : Array DagEntry} {regs : Nat → GoldilocksExt5}
    (hchk : checkWhirVerAirResidual mHi airReg dag = true)
    (hs : WhirVerSchedule.DagSatisfied dag regs) :
    let w120 := Array.ofFn (n := 120) fun i => regs (DagReg.flat120 + i.val)
    let zHi := Array.ofFn (n := mHi) fun i => regs (DagReg.zHi + i.val)
    ∀ (wCur : MacroRow GoldilocksExt5) (wShift : ShiftIn GoldilocksExt5),
      macroRowOfArray (w120.extract 0 80) = some wCur →
      shiftInOfArray (w120.extract 80 120) = some wShift →
      regs airReg = evalWhirVerBankedAirResidual zHi wCur wShift (regs DagReg.zeta) :=
  checkWhirVerAirResidualWithIndex_sound hchk (by simpa [DagIndex.build_dag] using hs)

/-! ## 3. Axiom Hygiene Guards -/

section AxiomGuards

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.whirVerAirResiduals_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms whirVerAirResiduals_map

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.whirVerAirResiduals_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms whirVerAirResiduals_length

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkWhirVerAirResidualWithIndex_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkWhirVerAirResidualWithIndex_sound

/-- info: 'Cryptix.CertiWHIR.Exec.DagCheck.checkWhirVerAirResidual_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkWhirVerAirResidual_sound

end AxiomGuards

end Cryptix.CertiWHIR.Exec.DagCheck
