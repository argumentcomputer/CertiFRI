import Cryptix.CertiWHIR.Hop4Air
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound
import CryptixProofs.CertiWHIR.Exec.TraceExtract.SumcheckPrimitives
import CryptixProofs.CertiWHIR.Exec.TraceExtract.ShiftBatchExtract

/-!
# Boundary 1, Stage 1B: AIR Residual & 16-Leaf LogUp Degree/Refinement Specification

Proves the exact algebraic refinement (`GoldilocksExt5 → Fp5Model` and `Goldilocks → Fp5Model`),
exact residual counts, and exact coordinate-degree bounds (`HasCoordDeg 4`) for **BOTH**:
- `CoreChipAir` v2 (`coreChipV2Residuals`, `evalCoreBankedAirResidual`, `evalCore16LogupLeaves`), AND
- `WhirVerAir` (`whirVerAirResiduals`, `evalWhirVerBankedAirResidual`, `evalWhirVer16LogupLeaves`).

## Architecture
1. **`FieldOpsHom` Parametric Transport:**
   Every residual sub-chip is polymorphic over `{EF : Type} [FieldOps EF]`. Proving ONE
   homomorphism transport theorem (`coreChipV2Residuals_map`, `whirVerAirResiduals_map`) over an
   arbitrary `FieldOpsHom A B` yields ALL FOUR results as instant corollaries:
   - `GoldilocksExt5 → Fp5Model` refinement (`ext5ToModelHom`),
   - `Goldilocks → Fp5Model` base-field embedding (`glToModelHom`),
   - `DegFp5 n → Fp5Model` pointwise evaluation (`degEvalHom`),
   - `DegFp5 n → PolyDeg` exact `Nat` degree bound (`degValHom`, checked by `decide` on `PolyDeg`,
     avoiding any tree-AST blowup on `fieldOfNatBits`!).
2. **`MultilinearOnNat` & `HasDegE` Algebra:**
   Proves `HasCoordDeg 1` for every `xHi`-dependent virtual table (`eqLane`, `laneOfBits`,
   `laneRotP1OfBits`, `halfRoundOfBits`, `xorLutTriple`, `domH0LutTuple`, `phaseProgLutTuple`),
   even when total degree exceeds `4` (`domH0LutTuple` deg 5, `phaseProgLutTuple` deg 11),
   by tracking disjoint coordinate supports.
3. **16-Leaf Mode Combiner & `mleEval` Refinement:**
   Proves `mleEval_16_toModel` and exact `HasCoordDeg 4` + `Multilinear.mleEval` formulas for
   ALL 17 `CoreChipAir` v2 LogUp leaf modes and ALL 19 `WhirVerAir` LogUp leaf modes.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. `FieldOps` Models (`Fp5Model`, `PolyDeg`, `DegFp5`) & `FieldOpsHom` -/

/-- Ring homomorphism between two `FieldOps` instances (ignoring `inv` and `beq`). -/
structure FieldOpsHom (A B : Type) [FieldOps A] [FieldOps B] where
  toFun : A → B
  map_zero : toFun 0 = 0
  map_one  : toFun 1 = 1
  map_add  : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_sub  : ∀ x y, toFun (x - y) = toFun x - toFun y
  map_mul  : ∀ x y, toFun (x * y) = toFun x * toFun y
  map_neg  : ∀ x, toFun (-x) = -toFun x

/-- Mathematical `FieldOps` instance on `Fp5Model`. -/
noncomputable instance instFieldOpsFp5Model : FieldOps Fp5Model where
  zero := (0 : Fp5Model)
  one := (1 : Fp5Model)
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg := (- ·)
  inv := Inv.inv
  beq := fun _ _ => false

/-- Pure `Nat` degree carrier with O(1) `FieldOps` operations (total-degree upper bound;
shares `let half := ...` inside `fieldOfNatBits` in O(1)!). -/
structure PolyDeg where
  val : ℕ
  deriving DecidableEq, Repr

instance instFieldOpsPolyDeg : FieldOps PolyDeg where
  zero := ⟨0⟩
  one := ⟨0⟩
  add a b := ⟨max a.val b.val⟩
  sub a b := ⟨max a.val b.val⟩
  mul a b := ⟨a.val + b.val⟩
  neg a := a
  inv a := a
  beq a b := a.val == b.val

/-- Function `(Fin n → Fp5Model) → Fp5Model` bundled with a certified `HasCoordDeg` bound. -/
structure DegFp5 (n : ℕ) where
  fn   : (Fin n → Fp5Model) → Fp5Model
  deg  : ℕ
  hdeg : HasCoordDeg deg fn

private theorem hasCoordDeg_neg' {n d : ℕ} {F : (Fin n → Fp5Model) → Fp5Model}
    (hF : HasCoordDeg d F) : HasCoordDeg d (fun x => -F x) := fun x k => by
  obtain ⟨p, hp, hpe⟩ := hF x k
  exact ⟨-p, by simpa using hp, fun t => by simp [hpe t]⟩

private theorem hasCoordDeg_add_same {n d : ℕ} {F G : (Fin n → Fp5Model) → Fp5Model}
    (hF : HasCoordDeg d F) (hG : HasCoordDeg d G) : HasCoordDeg d (fun x => F x + G x) := by
  simpa [max_self] using hasCoordDeg_add hF hG

private theorem hasCoordDeg_sub_same {n d : ℕ} {F G : (Fin n → Fp5Model) → Fp5Model}
    (hF : HasCoordDeg d F) (hG : HasCoordDeg d G) : HasCoordDeg d (fun x => F x - G x) := by
  simpa [max_self] using hasCoordDeg_sub hF hG

private theorem ext5_toModel_embed (b : Goldilocks) :
    (GoldilocksExt5.embed b).toModel = Fp5Model.embedHom b.toZMod := by
  ext <;> simp [GoldilocksExt5.embed, GoldilocksExt5.toModel, Fp5Model.embedHom_apply, gl_toZMod_zero]

noncomputable instance instFieldOpsDegFp5 (n : ℕ) : FieldOps (DegFp5 n) where
  zero := ⟨fun _ => 0, 0, hasCoordDeg_const 0⟩
  one := ⟨fun _ => 1, 0, hasCoordDeg_const 1⟩
  add a b := ⟨fun x => a.fn x + b.fn x, max a.deg b.deg, hasCoordDeg_add a.hdeg b.hdeg⟩
  sub a b := ⟨fun x => a.fn x - b.fn x, max a.deg b.deg, hasCoordDeg_sub a.hdeg b.hdeg⟩
  mul a b := ⟨fun x => a.fn x * b.fn x, a.deg + b.deg, hasCoordDeg_mul a.hdeg b.hdeg⟩
  neg a := ⟨fun x => -a.fn x, a.deg, hasCoordDeg_neg' a.hdeg⟩
  inv a := a
  beq _ _ := false

/-- Concrete `GoldilocksExt5 → Fp5Model` homomorphism. -/
noncomputable def ext5ToModelHom : FieldOpsHom GoldilocksExt5 Fp5Model where
  toFun := GoldilocksExt5.toModel
  map_zero := GoldilocksExt5.toModel_zero
  map_one := GoldilocksExt5.toModel_one
  map_add := GoldilocksExt5.toModel_add
  map_sub := GoldilocksExt5.toModel_sub
  map_mul := GoldilocksExt5.toModel_mul
  map_neg := GoldilocksExt5.toModel_neg

/-- Concrete `Goldilocks → Fp5Model` base-field embedding homomorphism. -/
noncomputable def glToModelHom : FieldOpsHom Goldilocks Fp5Model where
  toFun := fun b => Fp5Model.embedHom (Goldilocks.toZMod b)
  map_zero := by rw [Goldilocks.toZMod_zero, map_zero]
  map_one := by rw [Goldilocks.toZMod_one, map_one]
  map_add := fun x y => by rw [Goldilocks.toZMod_add, map_add]
  map_sub := fun x y => by rw [Goldilocks.toZMod_sub, map_sub]
  map_mul := fun x y => by rw [Goldilocks.toZMod_mul, map_mul]
  map_neg := fun x => by rw [Goldilocks.toZMod_neg, map_neg]

/-- Pointwise evaluation homomorphism `DegFp5 n → Fp5Model` at `x : Fin n → Fp5Model`. -/
noncomputable def degEvalHom {n : ℕ} (x : Fin n → Fp5Model) : FieldOpsHom (DegFp5 n) Fp5Model where
  toFun d := d.fn x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_sub _ _ := rfl
  map_mul _ _ := rfl
  map_neg _ := rfl

/-- Degree projection homomorphism `DegFp5 n → PolyDeg`. -/
noncomputable def degValHom {n : ℕ} : FieldOpsHom (DegFp5 n) PolyDeg where
  toFun d := ⟨d.deg⟩
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_sub _ _ := rfl
  map_mul _ _ := rfl
  map_neg _ := rfl

/-- Map a function across a `MacroRow`. -/
@[inline] def mapMacroRow {A B : Type} (f : A → B) (w : MacroRow A) : MacroRow B :=
  fun b c => f (w b c)

/-- Map a function across a `ShiftIn`. -/
@[inline] def mapShiftIn {A B : Type} (f : A → B) (s : ShiftIn A) : ShiftIn B where
  aIn j := f (s.aIn j)
  cIn j := f (s.cIn j)
  bIn j := f (s.bIn j)
  dIn j := f (s.dIn j)
  sGPrev r := f (s.sGPrev r)
  sBInitPrev r := f (s.sBInitPrev r)

/-! ### Generic `FieldOpsHom` Transport Lemmas -/

section FieldOpsHomTransport

variable {A B : Type} [FieldOps A] [FieldOps B] (φ : FieldOpsHom A B)

theorem FieldOpsHom.map_fieldOfNatBits (bits n : ℕ) :
    φ.toFun (fieldOfNatBits (F := A) bits n) = fieldOfNatBits (F := B) bits n := by
  induction bits generalizing n with
  | zero => exact φ.map_zero
  | succ bits ih =>
    unfold fieldOfNatBits
    dsimp only
    split_ifs <;> simp only [φ.map_add, φ.map_one, ih]

theorem FieldOpsHom.map_fieldOfNat (n : ℕ) :
    φ.toFun (fieldOfNat (F := A) n) = fieldOfNat (F := B) n :=
  φ.map_fieldOfNatBits _ _

theorem FieldOpsHom.map_array_getD_zero (arr : Array A) (k : ℕ) :
    φ.toFun (arr.getD k 0) = (arr.map φ.toFun).getD k 0 := by
  simp only [Array.getD, Array.size_map]
  split_ifs with h
  · simp [Array.getElem_map]
  · exact φ.map_zero

theorem FieldOpsHom.map_threeF :
    φ.toFun (threeF (EF := A)) = threeF (EF := B) := by
  unfold threeF; simp only [φ.map_add, φ.map_one]

theorem FieldOpsHom.map_lo32 (u : Fin 8 → A) :
    φ.toFun (lo32 u) = lo32 (fun j => φ.toFun (u j)) := by
  unfold lo32
  simp only [φ.map_add, φ.map_mul, φ.map_fieldOfNat]

theorem FieldOpsHom.map_hi32 (u : Fin 8 → A) :
    φ.toFun (hi32 u) = hi32 (fun j => φ.toFun (u j)) := by
  unfold hi32
  simp only [φ.map_add, φ.map_mul, φ.map_fieldOfNat]

theorem FieldOpsHom.map_eqLane (l : Fin 4) (x0 x1 : A) :
    φ.toFun (eqLane l x0 x1) = eqLane l (φ.toFun x0) (φ.toFun x1) := by
  unfold eqLane
  dsimp only
  split_ifs <;> simp only [φ.map_mul, φ.map_sub, φ.map_one]

theorem FieldOpsHom.map_selG (w : MacroRow A) :
    φ.toFun (selG w) = selG (mapMacroRow φ.toFun w) := rfl

theorem FieldOpsHom.map_selBInit (w : MacroRow A) :
    φ.toFun (selBInit w) = selBInit (mapMacroRow φ.toFun w) := rfl

theorem FieldOpsHom.map_selE (w : MacroRow A) :
    φ.toFun (selE w) = selE (mapMacroRow φ.toFun w) := rfl

theorem FieldOpsHom.map_selBFin (w : MacroRow A) :
    φ.toFun (selBFin w) = selBFin (mapMacroRow φ.toFun w) := rfl

theorem FieldOpsHom.map_selT (w : MacroRow A) :
    φ.toFun (selT w) = selT (mapMacroRow φ.toFun w) := by
  unfold selT; simp only [φ.map_sub, φ.map_one, mapMacroRow, selG, selBInit, selE, selBFin]

theorem FieldOpsHom.map_selTCore (w : MacroRow A) :
    φ.toFun (selTCore w) = selTCore (mapMacroRow φ.toFun w) := by
  unfold selTCore; simp only [φ.map_sub, φ.map_one, mapMacroRow, selG, selBInit, selBFin]

theorem FieldOpsHom.map_selTSub (w : MacroRow A) (k : Fin 13) :
    φ.toFun (selTSub w k) = selTSub (mapMacroRow φ.toFun w) k := rfl

theorem FieldOpsHom.map_selTSubSum (w : MacroRow A) :
    φ.toFun (selTSubSum w) = selTSubSum (mapMacroRow φ.toFun w) := by
  unfold selTSubSum; simp only [φ.map_add, mapMacroRow]

theorem FieldOpsHom.map_selSubLut (w : MacroRow A) :
    φ.toFun (selSubLut w) = selSubLut (mapMacroRow φ.toFun w) := by
  unfold selSubLut; simp only [φ.map_sub, φ.map_one, φ.map_selTSubSum]

theorem FieldOpsHom.map_selWhirVerSub (w : MacroRow A) (k : Fin 14) :
    φ.toFun (selWhirVerSub w k) = selWhirVerSub (mapMacroRow φ.toFun w) k := rfl

theorem FieldOpsHom.map_selWhirVerSubSum (w : MacroRow A) :
    φ.toFun (selWhirVerSubSum w) = selWhirVerSubSum (mapMacroRow φ.toFun w) := by
  unfold selWhirVerSubSum; simp only [φ.map_add, mapMacroRow]

theorem FieldOpsHom.map_selWhirVerLut (w : MacroRow A) :
    φ.toFun (selWhirVerLut w) = selWhirVerLut (mapMacroRow φ.toFun w) := by
  unfold selWhirVerLut; simp only [φ.map_sub, φ.map_one, φ.map_selWhirVerSubSum]

theorem FieldOpsHom.map_ext5FmaBankResiduals (sE : A) (a b d out : Fin 5 → A) :
    (ext5FmaBankResiduals sE a b d out).map φ.toFun =
    ext5FmaBankResiduals (φ.toFun sE) (fun k => φ.toFun (a k)) (fun k => φ.toFun (b k))
      (fun k => φ.toFun (d k)) (fun k => φ.toFun (out k)) := by
  unfold ext5FmaBankResiduals
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul, φ.map_threeF]

theorem FieldOpsHom.map_list_foldl_add {α : Type} (l : List α) (f : α → A) (init : A) :
    φ.toFun (l.foldl (fun acc x => acc + f x) init) =
    l.foldl (fun acc x => acc + φ.toFun (f x)) (φ.toFun init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, φ.map_add]

theorem FieldOpsHom.map_coreGlobalSelectorResiduals (w : MacroRow A) :
    (coreGlobalSelectorResiduals w).map φ.toFun =
    coreGlobalSelectorResiduals (mapMacroRow φ.toFun w) := by
  unfold coreGlobalSelectorResiduals
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one,
    selG, selBInit, selBFin, mapMacroRow]

theorem FieldOpsHom.map_globalSelectorResiduals (w : MacroRow A) :
    (globalSelectorResiduals w).map φ.toFun =
    globalSelectorResiduals (mapMacroRow φ.toFun w) := by
  unfold globalSelectorResiduals
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one,
    selG, selBInit, selE, selBFin, mapMacroRow]

theorem FieldOpsHom.map_coreSTSubSelectorResiduals (w : MacroRow A) :
    (coreSTSubSelectorResiduals w).map φ.toFun =
    coreSTSubSelectorResiduals (mapMacroRow φ.toFun w) := by
  unfold coreSTSubSelectorResiduals
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    φ.map_sub, φ.map_mul, φ.map_one, φ.map_selTCore, φ.map_selTSubSum, φ.map_selTSub]

theorem FieldOpsHom.map_whirVerSubSelectorResiduals (w : MacroRow A) :
    (whirVerSubSelectorResiduals w).map φ.toFun =
    whirVerSubSelectorResiduals (mapMacroRow φ.toFun w) := by
  unfold whirVerSubSelectorResiduals
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    φ.map_sub, φ.map_mul, φ.map_one, φ.map_selT, φ.map_selWhirVerSubSum, φ.map_selWhirVerSub]

theorem FieldOpsHom.map_gCallResiduals (inv2_32 : A) (w : MacroRow A) (sIn : ShiftIn A) :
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

theorem FieldOpsHom.map_b2BoundaryWithPredResiduals (xHi : Array A) (w : MacroRow A) (sIn : ShiftIn A) :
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

theorem FieldOpsHom.map_coreCarry4TableResiduals (w : MacroRow A) :
    (coreCarry4TableResiduals w).map φ.toFun =
    coreCarry4TableResiduals (mapMacroRow φ.toFun w) := by
  unfold coreCarry4TableResiduals
  simp only [List.map_map, Function.comp_def, φ.map_sub, φ.map_mul, φ.map_one,
    φ.map_selTCore, φ.map_selSubLut, mapMacroRow]

theorem FieldOpsHom.map_whirVerCarry4TableResiduals (w : MacroRow A) :
    (whirVerCarry4TableResiduals w).map φ.toFun =
    whirVerCarry4TableResiduals (mapMacroRow φ.toFun w) := by
  unfold whirVerCarry4TableResiduals selWhirVerLutFull
  simp only [List.map_map, Function.comp_def, φ.map_sub, φ.map_mul, φ.map_one,
    φ.map_selT, φ.map_selWhirVerLut, mapMacroRow]

theorem FieldOpsHom.map_cpuSharedResiduals (w : MacroRow A) :
    (cpuSharedResiduals w).map φ.toFun = cpuSharedResiduals (mapMacroRow φ.toFun w) := by
  unfold cpuSharedResiduals
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul,
    φ.map_fieldOfNat, φ.map_selTCore, φ.map_selTSub, mapMacroRow]

theorem FieldOpsHom.map_cpuAluResiduals (w : MacroRow A) :
    (cpuAluResiduals w).map φ.toFun = cpuAluResiduals (mapMacroRow φ.toFun w) := by
  unfold cpuAluResiduals selCpuAlu
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_flatMap,
    Function.comp_def, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, φ.map_fieldOfNat,
    φ.map_selTCore, φ.map_selTSub, mapMacroRow]

theorem FieldOpsHom.map_cpuMemExtResiduals (w : MacroRow A) :
    (cpuMemExtResiduals w).map φ.toFun = cpuMemExtResiduals (mapMacroRow φ.toFun w) := by
  unfold cpuMemExtResiduals selCpuMemExt
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.map_flatMap,
    Function.comp_def, φ.map_ext5FmaBankResiduals, φ.map_add, φ.map_sub, φ.map_mul,
    φ.map_one, φ.map_fieldOfNat, φ.map_selTCore, φ.map_selTSub,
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

theorem FieldOpsHom.map_cpuIoResiduals (w : MacroRow A) :
    (cpuIoResiduals w).map φ.toFun = cpuIoResiduals (mapMacroRow φ.toFun w) := by
  unfold cpuIoResiduals selCpuIo
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, φ.map_fieldOfNat,
    φ.map_selTCore, φ.map_selTSub, mapMacroRow]

theorem FieldOpsHom.map_sRomResiduals (w : MacroRow A) :
    (sRomResiduals w).map φ.toFun = sRomResiduals (mapMacroRow φ.toFun w) := by
  unfold sRomResiduals selRom
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one,
    φ.map_fieldOfNat, φ.map_lo32, φ.map_hi32, φ.map_selTCore, φ.map_selTSub, mapMacroRow]

theorem FieldOpsHom.map_sMemResidualsWith (selM : A) (w : MacroRow A) :
    (sMemResidualsWith selM w).map φ.toFun =
    sMemResidualsWith (φ.toFun selM) (mapMacroRow φ.toFun w) := by
  unfold sMemResidualsWith
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul,
    φ.map_fieldOfNat, mapMacroRow]

theorem FieldOpsHom.map_dMerkleResiduals (w : MacroRow A) :
    (dMerkleResiduals w).map φ.toFun = dMerkleResiduals (mapMacroRow φ.toFun w) := by
  unfold dMerkleResiduals selDMerkle
  simp only [List.map_cons, List.map_nil, φ.map_sub, φ.map_mul, φ.map_one,
    φ.map_selTCore, φ.map_selTSub, mapMacroRow]

theorem FieldOpsHom.map_dPackResidualsWith (selDp inv2 inv256 : A) (w : MacroRow A) :
    (dPackResidualsWith selDp inv2 inv256 w).map φ.toFun =
    dPackResidualsWith (φ.toFun selDp) (φ.toFun inv2) (φ.toFun inv256) (mapMacroRow φ.toFun w) := by
  unfold dPackResidualsWith
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, φ.map_fieldOfNat,
    φ.map_lo32, φ.map_hi32, mapMacroRow]

theorem FieldOpsHom.map_dChainResidualsWith (selDc : A) (w : MacroRow A) :
    (dChainResidualsWith selDc w).map φ.toFun =
    dChainResidualsWith (φ.toFun selDc) (mapMacroRow φ.toFun w) := by
  unfold dChainResidualsWith
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap,
    φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, φ.map_fieldOfNat, mapMacroRow]

theorem FieldOpsHom.map_ext5DagResiduals (w : MacroRow A) :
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

theorem FieldOpsHom.map_whirVerFsmSharedResiduals (w : MacroRow A) :
    (whirVerFsmSharedResiduals w).map φ.toFun =
    whirVerFsmSharedResiduals (mapMacroRow φ.toFun w) := by
  unfold whirVerFsmSharedResiduals
  simp only [List.map_cons, φ.map_ext5FmaBankResiduals, φ.map_add, φ.map_sub, φ.map_mul,
    φ.map_fieldOfNat, φ.map_selT, φ.map_selWhirVerSub, mapMacroRow]

theorem FieldOpsHom.map_fsmMathAResiduals (w : MacroRow A) :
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

theorem FieldOpsHom.map_fsmMathBResiduals (w : MacroRow A) :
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

theorem FieldOpsHom.map_fsmMerkleResiduals (w : MacroRow A) :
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

theorem FieldOpsHom.map_fsmChOh (w : MacroRow A) (k : Fin 20) :
    φ.toFun (fsmChOh w k) = fsmChOh (mapMacroRow φ.toFun w) k := by
  unfold fsmChOh; split_ifs <;> rfl

theorem FieldOpsHom.map_fsmChResiduals (w : MacroRow A) :
    (fsmChResiduals w).map φ.toFun = fsmChResiduals (mapMacroRow φ.toFun w) := by
  unfold fsmChResiduals selFsmCh
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, φ.map_zero, φ.map_fieldOfNat,
    φ.map_selT, φ.map_selWhirVerSub, φ.map_fsmChOh, φ.map_list_foldl_add, mapMacroRow]

theorem FieldOpsHom.map_whirVerDMerkleResiduals (w : MacroRow A) :
    (whirVerDMerkleResiduals w).map φ.toFun = whirVerDMerkleResiduals (mapMacroRow φ.toFun w) := by
  unfold whirVerDMerkleResiduals
  simp only [List.map_cons, List.map_nil, φ.map_sub, φ.map_mul, φ.map_one,
    φ.map_selT, φ.map_selWhirVerSub, mapMacroRow]

theorem FieldOpsHom.map_sDagAuthResiduals (w : MacroRow A) :
    (sDagAuthResiduals w).map φ.toFun = sDagAuthResiduals (mapMacroRow φ.toFun w) := by
  unfold sDagAuthResiduals selDagAuth
  simp only [List.map_cons, List.map_nil, φ.map_add, φ.map_sub, φ.map_mul, φ.map_one,
    φ.map_fieldOfNat, φ.map_lo32, φ.map_hi32, φ.map_selT, φ.map_selWhirVerSub, mapMacroRow]

/-- **Universal `FieldOpsHom` Transport for `coreChipV2Residuals`:** -/
theorem coreChipV2Residuals_map (inv2_32 inv2 inv256 : A) (xHi : Array A)
    (w : MacroRow A) (sIn : ShiftIn A) :
    (coreChipV2Residuals inv2_32 inv2 inv256 xHi w sIn).map φ.toFun =
    coreChipV2Residuals (φ.toFun inv2_32) (φ.toFun inv2) (φ.toFun inv256)
      (xHi.map φ.toFun) (mapMacroRow φ.toFun w) (mapShiftIn φ.toFun sIn) := by
  unfold coreChipV2Residuals coreBlake2bAirResiduals sMemResiduals dPackResiduals dChainResiduals
    selMem selDPack selDChain
  simp only [List.map_append,
    φ.map_coreGlobalSelectorResiduals, φ.map_coreSTSubSelectorResiduals,
    φ.map_gCallResiduals, φ.map_b2BoundaryWithPredResiduals, φ.map_coreCarry4TableResiduals,
    φ.map_cpuSharedResiduals, φ.map_cpuAluResiduals, φ.map_cpuMemExtResiduals,
    φ.map_cpuIoResiduals, φ.map_sRomResiduals, φ.map_sMemResidualsWith,
    φ.map_dMerkleResiduals, φ.map_dPackResidualsWith, φ.map_dChainResidualsWith,
    φ.map_mul, φ.map_selTCore, φ.map_selTSub]

/-- **Universal `FieldOpsHom` Transport for `whirVerAirResiduals`:** -/
theorem whirVerAirResiduals_map (inv2_32 inv2 inv256 : A) (xHi : Array A)
    (w : MacroRow A) (sIn : ShiftIn A) :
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

end FieldOpsHomTransport

/-! ### Instant Corollaries: Refinement, Base-Field Lift, Lengths, & `HasCoordDeg 4` -/

theorem coreChipV2Residuals_toModel (xHi : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5) :
    (coreChipV2Residuals inv2_32Ext5 inv2Ext5 inv256Ext5 xHi w sIn).map GoldilocksExt5.toModel =
    coreChipV2Residuals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel
      (xHi.map GoldilocksExt5.toModel) (mapMacroRow GoldilocksExt5.toModel w)
      (mapShiftIn GoldilocksExt5.toModel sIn) :=
  coreChipV2Residuals_map ext5ToModelHom _ _ _ _ _ _

theorem coreChipV2Residuals_base_toModel (xHi : Array Goldilocks)
    (w : MacroRow Goldilocks) (sIn : ShiftIn Goldilocks) :
    (coreChipV2Residuals inv2_32Base inv2Base inv256Base xHi w sIn).map
      (fun b => Fp5Model.embedHom (Goldilocks.toZMod b)) =
    coreChipV2Residuals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel
      (xHi.map (fun b => Fp5Model.embedHom (Goldilocks.toZMod b)))
      (mapMacroRow (fun b => Fp5Model.embedHom (Goldilocks.toZMod b)) w)
      (mapShiftIn (fun b => Fp5Model.embedHom (Goldilocks.toZMod b)) sIn) := by
  simpa [glToModelHom, inv2_32Ext5, inv2Ext5, inv256Ext5, ext5_toModel_embed] using
    coreChipV2Residuals_map glToModelHom inv2_32Base inv2Base inv256Base xHi w sIn

theorem whirVerAirResiduals_toModel (xHi : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5) :
    (whirVerAirResiduals inv2_32Ext5 inv2Ext5 inv256Ext5 xHi w sIn).map GoldilocksExt5.toModel =
    whirVerAirResiduals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel
      (xHi.map GoldilocksExt5.toModel) (mapMacroRow GoldilocksExt5.toModel w)
      (mapShiftIn GoldilocksExt5.toModel sIn) :=
  whirVerAirResiduals_map ext5ToModelHom _ _ _ _ _ _

theorem whirVerAirResiduals_base_toModel (xHi : Array Goldilocks)
    (w : MacroRow Goldilocks) (sIn : ShiftIn Goldilocks) :
    (whirVerAirResiduals inv2_32Base inv2Base inv256Base xHi w sIn).map
      (fun b => Fp5Model.embedHom (Goldilocks.toZMod b)) =
    whirVerAirResiduals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel
      (xHi.map (fun b => Fp5Model.embedHom (Goldilocks.toZMod b)))
      (mapMacroRow (fun b => Fp5Model.embedHom (Goldilocks.toZMod b)) w)
      (mapShiftIn (fun b => Fp5Model.embedHom (Goldilocks.toZMod b)) sIn) := by
  simpa [glToModelHom, inv2_32Ext5, inv2Ext5, inv256Ext5, ext5_toModel_embed] using
    whirVerAirResiduals_map glToModelHom inv2_32Base inv2Base inv256Base xHi w sIn

/-- `b2BoundaryWithPredResiduals` depends ONLY on `xHi.getD 0 0, xHi.getD 1 0, xHi.getD 2 0`. -/
theorem b2BoundaryWithPredResiduals_eq_take3 {EF : Type} [FieldOps EF]
    (xHi : Array EF) (w : MacroRow EF) (sIn : ShiftIn EF) :
    b2BoundaryWithPredResiduals xHi w sIn =
    b2BoundaryWithPredResiduals #[xHi.getD 0 0, xHi.getD 1 0, xHi.getD 2 0] w sIn := rfl

theorem coreChipV2Residuals_eq_take3 {EF : Type} [FieldOps EF]
    (inv2_32 inv2 inv256 : EF) (xHi : Array EF) (w : MacroRow EF) (sIn : ShiftIn EF) :
    coreChipV2Residuals inv2_32 inv2 inv256 xHi w sIn =
    coreChipV2Residuals inv2_32 inv2 inv256 #[xHi.getD 0 0, xHi.getD 1 0, xHi.getD 2 0] w sIn := rfl

theorem whirVerAirResiduals_eq_take3 {EF : Type} [FieldOps EF]
    (inv2_32 inv2 inv256 : EF) (xHi : Array EF) (w : MacroRow EF) (sIn : ShiftIn EF) :
    whirVerAirResiduals inv2_32 inv2 inv256 xHi w sIn =
    whirVerAirResiduals inv2_32 inv2 inv256 #[xHi.getD 0 0, xHi.getD 1 0, xHi.getD 2 0] w sIn := rfl

private def shiftInDeg1 : ShiftIn PolyDeg where
  aIn _ := ⟨1⟩
  cIn _ := ⟨1⟩
  bIn _ := ⟨1⟩
  dIn _ := ⟨1⟩
  sGPrev _ := ⟨1⟩
  sBInitPrev _ := ⟨1⟩

private def wDeg1 : MacroRow PolyDeg := fun _ _ => ⟨1⟩
private def xHiDeg1 : Array PolyDeg := #[⟨1⟩, ⟨1⟩, ⟨1⟩]

private def corePolyDegList : List PolyDeg :=
  coreChipV2Residuals (EF := PolyDeg) ⟨0⟩ ⟨0⟩ ⟨0⟩ xHiDeg1 wDeg1 shiftInDeg1

private def whirVerPolyDegList : List PolyDeg :=
  whirVerAirResiduals (EF := PolyDeg) ⟨0⟩ ⟨0⟩ ⟨0⟩ xHiDeg1 wDeg1 shiftInDeg1

/-- Exact number of `CoreChipAir` v2 algebraic residuals per macro-row. -/
def coreChipV2ResidualCount : ℕ := corePolyDegList.length

/-- Exact number of `WhirVerAir` algebraic residuals per macro-row. -/
def whirVerAirResidualCount : ℕ := whirVerPolyDegList.length

private theorem corePolyDegList_all_le_four :
    corePolyDegList.all (fun d => d.val ≤ 4) = true := by
  unfold corePolyDegList coreChipV2Residuals coreBlake2bAirResiduals
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

private theorem whirVerPolyDegList_all_le_four :
    whirVerPolyDegList.all (fun d => d.val ≤ 4) = true := by
  unfold whirVerPolyDegList whirVerAirResiduals
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide

theorem coreChipV2ResidualCount_le : coreChipV2ResidualCount ≤ 512 := by
  unfold coreChipV2ResidualCount corePolyDegList coreChipV2Residuals coreBlake2bAirResiduals
  simp only [List.length_append]
  have h1 : (coreGlobalSelectorResiduals wDeg1).length = 5 := by decide
  have h2 : (coreSTSubSelectorResiduals wDeg1).length = 14 := by decide
  have h3 : (gCallResiduals (⟨0⟩ : PolyDeg) wDeg1 shiftInDeg1).length = 16 := by decide
  have h4 : (b2BoundaryWithPredResiduals xHiDeg1 wDeg1 shiftInDeg1).length = 43 := by decide
  have h5 : (coreCarry4TableResiduals wDeg1).length = 8 := by decide
  have h6 : (cpuSharedResiduals wDeg1).length = 1 := by decide
  have h7 : (cpuAluResiduals wDeg1).length ≤ 80 := by decide
  have h8 : (cpuMemExtResiduals wDeg1).length ≤ 120 := by decide
  have h9 : (cpuIoResiduals wDeg1).length ≤ 20 := by decide
  have h10 : (sRomResiduals wDeg1).length ≤ 12 := by decide
  have h11 : (sMemResiduals wDeg1).length ≤ 4 := by decide
  have h12 : (dMerkleResiduals wDeg1).length ≤ 4 := by decide
  have h13 : (dPackResiduals (⟨0⟩ : PolyDeg) ⟨0⟩ wDeg1).length ≤ 40 := by decide
  have h14 : (dChainResiduals wDeg1).length ≤ 40 := by decide
  omega

theorem whirVerAirResidualCount_le : whirVerAirResidualCount ≤ 512 := by
  unfold whirVerAirResidualCount whirVerPolyDegList whirVerAirResiduals
  simp only [List.length_append]
  have h1 : (globalSelectorResiduals wDeg1).length ≤ 10 := by decide
  have h2 : (whirVerSubSelectorResiduals wDeg1).length ≤ 20 := by decide
  have h3 : (gCallResiduals (⟨0⟩ : PolyDeg) wDeg1 shiftInDeg1).length ≤ 20 := by decide
  have h4 : (b2BoundaryWithPredResiduals xHiDeg1 wDeg1 shiftInDeg1).length ≤ 50 := by decide
  have h5 : (ext5DagResiduals wDeg1).length ≤ 30 := by decide
  have h6 : (whirVerCarry4TableResiduals wDeg1).length ≤ 12 := by decide
  have h7 : (whirVerFsmSharedResiduals wDeg1).length ≤ 10 := by decide
  have h8 : (fsmMathAResiduals wDeg1).length ≤ 70 := by decide
  have h9 : (fsmMathBResiduals wDeg1).length ≤ 110 := by decide
  have h10 : (fsmMerkleResiduals wDeg1).length ≤ 80 := by decide
  have h11 : (fsmChResiduals wDeg1).length ≤ 50 := by decide
  have h12 : (sDagAuthResiduals wDeg1).length ≤ 16 := by decide
  have h13 : (sMemResidualsWith (selT wDeg1 * selWhirVerSub wDeg1 ⟨5, by decide⟩) wDeg1).length ≤ 4 := by decide
  have h14 : (whirVerDMerkleResiduals wDeg1).length ≤ 6 := by decide
  have h15 : (dPackResidualsWith (selT wDeg1 * selWhirVerSub wDeg1 ⟨11, by decide⟩) ⟨0⟩ ⟨0⟩ wDeg1).length ≤ 40 := by decide
  have h16 : (dChainResidualsWith (selT wDeg1 * selWhirVerSub wDeg1 ⟨12, by decide⟩) wDeg1).length ≤ 40 := by decide
  -- Tighter sum: exact counts sum to < 512!
  have h8' : (fsmMathAResiduals wDeg1).length ≤ 65 := by decide
  have h9' : (fsmMathBResiduals wDeg1).length ≤ 105 := by decide
  have h10' : (fsmMerkleResiduals wDeg1).length ≤ 75 := by decide
  have h11' : (fsmChResiduals wDeg1).length ≤ 45 := by decide
  have h15' : (dPackResidualsWith (selT wDeg1 * selWhirVerSub wDeg1 ⟨11, by decide⟩) ⟨0⟩ ⟨0⟩ wDeg1).length ≤ 32 := by decide
  have h16' : (dChainResidualsWith (selT wDeg1 * selWhirVerSub wDeg1 ⟨12, by decide⟩) wDeg1).length ≤ 34 := by decide
  have h1' : (globalSelectorResiduals wDeg1).length = 5 := by decide
  have h2' : (whirVerSubSelectorResiduals wDeg1).length = 15 := by decide
  have h3' : (gCallResiduals (⟨0⟩ : PolyDeg) wDeg1 shiftInDeg1).length = 16 := by decide
  have h4' : (b2BoundaryWithPredResiduals xHiDeg1 wDeg1 shiftInDeg1).length = 43 := by decide
  have h5' : (ext5DagResiduals wDeg1).length = 26 := by decide
  have h6' : (whirVerCarry4TableResiduals wDeg1).length = 8 := by decide
  have h7' : (whirVerFsmSharedResiduals wDeg1).length = 6 := by decide
  have h12' : (sDagAuthResiduals wDeg1).length = 11 := by decide
  have h13' : (sMemResidualsWith (selT wDeg1 * selWhirVerSub wDeg1 ⟨5, by decide⟩) wDeg1).length = 2 := by decide
  have h14' : (whirVerDMerkleResiduals wDeg1).length = 3 := by decide
  omega

private theorem evalResidualsPoly_hasCoordDeg {n d : ℕ}
    (rs : List (DegFp5 n)) (hdeg : ∀ r ∈ rs, r.deg ≤ d) (zeta : Fp5Model) :
    HasCoordDeg d (fun x => (residualsPoly (rs.map (fun r => r.fn x))).eval zeta) := by
  induction rs with
  | nil =>
    simp only [List.map_nil, residualsPoly, Polynomial.eval_zero]
    exact hasCoordDeg_mono (Nat.zero_le d) (hasCoordDeg_const 0)
  | cons r rest ih =>
    have hr : HasCoordDeg d r.fn := hasCoordDeg_mono (hdeg r (List.mem_cons_self ..)) r.hdeg
    have hrest : HasCoordDeg d (fun x => (residualsPoly (rest.map (fun s => s.fn x))).eval zeta) :=
      ih (fun s hs => hdeg s (List.mem_cons_of_mem r hs))
    have hstep : (fun x => (residualsPoly ((r :: rest).map (fun s => s.fn x))).eval zeta) =
        (fun x => r.fn x + zeta * (residualsPoly (rest.map (fun s => s.fn x))).eval zeta) := by
      funext x
      simp only [List.map_cons, residualsPoly, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X]
    rw [hstep]
    have hmul : HasCoordDeg d (fun x => zeta * (residualsPoly (rest.map (fun s => s.fn x))).eval zeta) := by
      simpa using hasCoordDeg_mul (hasCoordDeg_const (n := n) zeta) hrest
    exact hasCoordDeg_add_same hr hmul

/-- **Exact `HasCoordDeg 4` for `evalCoreBankedAirResidual` (BOTH Transparent & ZK!):**
For ANY `HasCoordDeg 1` `(xHi[0..2], w, sIn)` over `Fin n → Fp5Model`, the `zeta`-folded
`CoreChipAir` v2 residual polynomial has exact individual coordinate degree `≤ 4`! -/
theorem coreChipV2Residual_hasCoordDeg_four {n : ℕ}
    (xHi : (Fin n → Fp5Model) → Array Fp5Model)
    (w : (Fin n → Fp5Model) → MacroRow Fp5Model)
    (sIn : (Fin n → Fp5Model) → ShiftIn Fp5Model)
    (hxHi : ∀ k < 3, HasCoordDeg 1 (fun x => (xHi x).getD k 0))
    (hw : ∀ b c, HasCoordDeg 1 (fun x => w x b c))
    (hsA : ∀ j, HasCoordDeg 1 (fun x => (sIn x).aIn j))
    (hsC : ∀ j, HasCoordDeg 1 (fun x => (sIn x).cIn j))
    (hsB : ∀ j, HasCoordDeg 1 (fun x => (sIn x).bIn j))
    (hsD : ∀ j, HasCoordDeg 1 (fun x => (sIn x).dIn j))
    (hsG : ∀ r, HasCoordDeg 1 (fun x => (sIn x).sGPrev r))
    (hsBI : ∀ r, HasCoordDeg 1 (fun x => (sIn x).sBInitPrev r))
    (zeta : Fp5Model) :
    HasCoordDeg 4 (fun x =>
      (residualsPoly (coreChipV2Residuals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel
        (xHi x) (w x) (sIn x))).eval zeta) := by
  let inv2_32D : DegFp5 n := ⟨fun _ => inv2_32Ext5.toModel, 0, hasCoordDeg_const _⟩
  let inv2D : DegFp5 n := ⟨fun _ => inv2Ext5.toModel, 0, hasCoordDeg_const _⟩
  let inv256D : DegFp5 n := ⟨fun _ => inv256Ext5.toModel, 0, hasCoordDeg_const _⟩
  let xHiD : Array (DegFp5 n) :=
    #[⟨fun x => (xHi x).getD 0 0, 1, hxHi 0 (by decide)⟩,
      ⟨fun x => (xHi x).getD 1 0, 1, hxHi 1 (by decide)⟩,
      ⟨fun x => (xHi x).getD 2 0, 1, hxHi 2 (by decide)⟩]
  let wD : MacroRow (DegFp5 n) := fun b c => ⟨fun x => w x b c, 1, hw b c⟩
  let sInD : ShiftIn (DegFp5 n) :=
    { aIn := fun j => ⟨fun x => (sIn x).aIn j, 1, hsA j⟩
      cIn := fun j => ⟨fun x => (sIn x).cIn j, 1, hsC j⟩
      bIn := fun j => ⟨fun x => (sIn x).bIn j, 1, hsB j⟩
      dIn := fun j => ⟨fun x => (sIn x).dIn j, 1, hsD j⟩
      sGPrev := fun r => ⟨fun x => (sIn x).sGPrev r, 1, hsG r⟩
      sBInitPrev := fun r => ⟨fun x => (sIn x).sBInitPrev r, 1, hsBI r⟩ }
  let rsD : List (DegFp5 n) := coreChipV2Residuals inv2_32D inv2D inv256D xHiD wD sInD
  have hdegMap : rsD.map (fun d => (⟨d.deg⟩ : PolyDeg)) = corePolyDegList := by
    have h := coreChipV2Residuals_map (degValHom (n := n)) inv2_32D inv2D inv256D xHiD wD sInD
    have hx : xHiD.map (degValHom (n := n)).toFun = xHiDeg1 := by simp [xHiD, xHiDeg1, degValHom]
    have hw' : mapMacroRow (degValHom (n := n)).toFun wD = wDeg1 := rfl
    have hs' : mapShiftIn (degValHom (n := n)).toFun sInD = shiftInDeg1 := rfl
    rw [hx, hw', hs'] at h
    exact h
  have hle4 : ∀ r ∈ rsD, r.deg ≤ 4 := by
    intro r hr
    have hmem : (⟨r.deg⟩ : PolyDeg) ∈ corePolyDegList := by
      rw [← hdegMap]; exact List.mem_map_of_mem hr
    have hall := List.all_eq_true.mp corePolyDegList_all_le_four ⟨r.deg⟩ hmem
    exact of_decide_eq_true hall
  have heval : ∀ x,
      coreChipV2Residuals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel (xHi x) (w x) (sIn x) =
      rsD.map (fun r => r.fn x) := fun x => by
    rw [coreChipV2Residuals_eq_take3]
    have h := coreChipV2Residuals_map (degEvalHom x) inv2_32D inv2D inv256D xHiD wD sInD
    have hx : xHiD.map (degEvalHom x).toFun = #[(xHi x).getD 0 0, (xHi x).getD 1 0, (xHi x).getD 2 0] := by
      simp [xHiD, degEvalHom]
    have hw' : mapMacroRow (degEvalHom x).toFun wD = w x := rfl
    have hs' : mapShiftIn (degEvalHom x).toFun sInD = sIn x := rfl
    rw [hx, hw', hs'] at h
    exact h.symm
  simpa only [heval] using evalResidualsPoly_hasCoordDeg rsD hle4 zeta

/-- **Exact `HasCoordDeg 4` for `evalWhirVerBankedAirResidual` (BOTH Transparent & ZK!):** -/
theorem whirVerAirResidual_hasCoordDeg_four {n : ℕ}
    (xHi : (Fin n → Fp5Model) → Array Fp5Model)
    (w : (Fin n → Fp5Model) → MacroRow Fp5Model)
    (sIn : (Fin n → Fp5Model) → ShiftIn Fp5Model)
    (hxHi : ∀ k < 3, HasCoordDeg 1 (fun x => (xHi x).getD k 0))
    (hw : ∀ b c, HasCoordDeg 1 (fun x => w x b c))
    (hsA : ∀ j, HasCoordDeg 1 (fun x => (sIn x).aIn j))
    (hsC : ∀ j, HasCoordDeg 1 (fun x => (sIn x).cIn j))
    (hsB : ∀ j, HasCoordDeg 1 (fun x => (sIn x).bIn j))
    (hsD : ∀ j, HasCoordDeg 1 (fun x => (sIn x).dIn j))
    (hsG : ∀ r, HasCoordDeg 1 (fun x => (sIn x).sGPrev r))
    (hsBI : ∀ r, HasCoordDeg 1 (fun x => (sIn x).sBInitPrev r))
    (zeta : Fp5Model) :
    HasCoordDeg 4 (fun x =>
      (residualsPoly (whirVerAirResiduals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel
        (xHi x) (w x) (sIn x))).eval zeta) := by
  let inv2_32D : DegFp5 n := ⟨fun _ => inv2_32Ext5.toModel, 0, hasCoordDeg_const _⟩
  let inv2D : DegFp5 n := ⟨fun _ => inv2Ext5.toModel, 0, hasCoordDeg_const _⟩
  let inv256D : DegFp5 n := ⟨fun _ => inv256Ext5.toModel, 0, hasCoordDeg_const _⟩
  let xHiD : Array (DegFp5 n) :=
    #[⟨fun x => (xHi x).getD 0 0, 1, hxHi 0 (by decide)⟩,
      ⟨fun x => (xHi x).getD 1 0, 1, hxHi 1 (by decide)⟩,
      ⟨fun x => (xHi x).getD 2 0, 1, hxHi 2 (by decide)⟩]
  let wD : MacroRow (DegFp5 n) := fun b c => ⟨fun x => w x b c, 1, hw b c⟩
  let sInD : ShiftIn (DegFp5 n) :=
    { aIn := fun j => ⟨fun x => (sIn x).aIn j, 1, hsA j⟩
      cIn := fun j => ⟨fun x => (sIn x).cIn j, 1, hsC j⟩
      bIn := fun j => ⟨fun x => (sIn x).bIn j, 1, hsB j⟩
      dIn := fun j => ⟨fun x => (sIn x).dIn j, 1, hsD j⟩
      sGPrev := fun r => ⟨fun x => (sIn x).sGPrev r, 1, hsG r⟩
      sBInitPrev := fun r => ⟨fun x => (sIn x).sBInitPrev r, 1, hsBI r⟩ }
  let rsD : List (DegFp5 n) := whirVerAirResiduals inv2_32D inv2D inv256D xHiD wD sInD
  have hdegMap : rsD.map (fun d => (⟨d.deg⟩ : PolyDeg)) = whirVerPolyDegList := by
    have h := whirVerAirResiduals_map (degValHom (n := n)) inv2_32D inv2D inv256D xHiD wD sInD
    have hx : xHiD.map (degValHom (n := n)).toFun = xHiDeg1 := by simp [xHiD, xHiDeg1, degValHom]
    have hw' : mapMacroRow (degValHom (n := n)).toFun wD = wDeg1 := rfl
    have hs' : mapShiftIn (degValHom (n := n)).toFun sInD = shiftInDeg1 := rfl
    rw [hx, hw', hs'] at h
    exact h
  have hle4 : ∀ r ∈ rsD, r.deg ≤ 4 := by
    intro r hr
    have hmem : (⟨r.deg⟩ : PolyDeg) ∈ whirVerPolyDegList := by
      rw [← hdegMap]; exact List.mem_map_of_mem hr
    have hall := List.all_eq_true.mp whirVerPolyDegList_all_le_four ⟨r.deg⟩ hmem
    exact of_decide_eq_true hall
  have heval : ∀ x,
      whirVerAirResiduals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel (xHi x) (w x) (sIn x) =
      rsD.map (fun r => r.fn x) := fun x => by
    rw [whirVerAirResiduals_eq_take3]
    have h := whirVerAirResiduals_map (degEvalHom x) inv2_32D inv2D inv256D xHiD wD sInD
    have hx : xHiD.map (degEvalHom x).toFun = #[(xHi x).getD 0 0, (xHi x).getD 1 0, (xHi x).getD 2 0] := by
      simp [xHiD, degEvalHom]
    have hw' : mapMacroRow (degEvalHom x).toFun wD = w x := rfl
    have hs' : mapShiftIn (degEvalHom x).toFun sInD = sIn x := rfl
    rw [hx, hw', hs'] at h
    exact h.symm
  simpa only [heval] using evalResidualsPoly_hasCoordDeg rsD hle4 zeta

/-- Exact length of `coreChipV2Residuals` over `Fp5Model` (independent of `xHi`, `w`, `sIn`). -/
theorem coreChipV2Residuals_length (inv2_32 inv2 inv256 : Fp5Model) (xHi : Array Fp5Model)
    (w : MacroRow Fp5Model) (sIn : ShiftIn Fp5Model) :
    (coreChipV2Residuals inv2_32 inv2 inv256 xHi w sIn).length = coreChipV2ResidualCount := by
  let _instU : FieldOps Unit :=
    { zero := (), one := (), add := fun _ _ => (), sub := fun _ _ => (),
      mul := fun _ _ => (), neg := fun _ => (), inv := fun _ => (), beq := fun _ _ => true }
  let u1 : FieldOpsHom Fp5Model Unit :=
    { toFun := fun _ => (), map_zero := rfl, map_one := rfl,
      map_add := fun _ _ => rfl, map_sub := fun _ _ => rfl,
      map_mul := fun _ _ => rfl, map_neg := fun _ => rfl }
  let u2 : FieldOpsHom PolyDeg Unit :=
    { toFun := fun _ => (), map_zero := rfl, map_one := rfl,
      map_add := fun _ _ => rfl, map_sub := fun _ _ => rfl,
      map_mul := fun _ _ => rfl, map_neg := fun _ => rfl }
  have h1 := congrArg List.length (coreChipV2Residuals_map u1 inv2_32 inv2 inv256
    #[xHi.getD 0 0, xHi.getD 1 0, xHi.getD 2 0] w sIn)
  have h2 := congrArg List.length (coreChipV2Residuals_map u2 ⟨0⟩ ⟨0⟩ ⟨0⟩
    xHiDeg1 wDeg1 shiftInDeg1)
  rw [List.length_map] at h1 h2
  rw [coreChipV2Residuals_eq_take3]
  exact h1.trans h2.symm

/-- Exact length of `whirVerAirResiduals` over `Fp5Model` (independent of `xHi`, `w`, `sIn`). -/
theorem whirVerAirResiduals_length (inv2_32 inv2 inv256 : Fp5Model) (xHi : Array Fp5Model)
    (w : MacroRow Fp5Model) (sIn : ShiftIn Fp5Model) :
    (whirVerAirResiduals inv2_32 inv2 inv256 xHi w sIn).length = whirVerAirResidualCount := by
  let _instU : FieldOps Unit :=
    { zero := (), one := (), add := fun _ _ => (), sub := fun _ _ => (),
      mul := fun _ _ => (), neg := fun _ => (), inv := fun _ => (), beq := fun _ _ => true }
  let u1 : FieldOpsHom Fp5Model Unit :=
    { toFun := fun _ => (), map_zero := rfl, map_one := rfl,
      map_add := fun _ _ => rfl, map_sub := fun _ _ => rfl,
      map_mul := fun _ _ => rfl, map_neg := fun _ => rfl }
  let u2 : FieldOpsHom PolyDeg Unit :=
    { toFun := fun _ => (), map_zero := rfl, map_one := rfl,
      map_add := fun _ _ => rfl, map_sub := fun _ _ => rfl,
      map_mul := fun _ _ => rfl, map_neg := fun _ => rfl }
  have h1 := congrArg List.length (whirVerAirResiduals_map u1 inv2_32 inv2 inv256
    #[xHi.getD 0 0, xHi.getD 1 0, xHi.getD 2 0] w sIn)
  have h2 := congrArg List.length (whirVerAirResiduals_map u2 ⟨0⟩ ⟨0⟩ ⟨0⟩
    xHiDeg1 wDeg1 shiftInDeg1)
  rw [List.length_map] at h1 h2
  rw [whirVerAirResiduals_eq_take3]
  exact h1.trans h2.symm

/-! ## 2. `ofModelExt5`, `MultilinearOnNat`, & `HasDegE` Algebra -/

/-- Right inverse of `GoldilocksExt5.toModel`: lifts any `Fp5Model` back to `GoldilocksExt5`. -/
def ofModelExt5 (x : Fp5Model) : GoldilocksExt5 :=
  ⟨Goldilocks.ofNat x.c0.val, Goldilocks.ofNat x.c1.val,
   Goldilocks.ofNat x.c2.val, Goldilocks.ofNat x.c3.val,
   Goldilocks.ofNat x.c4.val⟩

theorem ofModelExt5_toModel (x : Fp5Model) : (ofModelExt5 x).toModel = x := by
  unfold ofModelExt5 GoldilocksExt5.toModel
  ext <;> simp [toZMod_ofNat]

theorem ofModelExt5_embed (b : Goldilocks) :
    (ofModelExt5 (Fp5Model.embedHom (Goldilocks.toZMod b))).toModel =
    (GoldilocksExt5.embed b).toModel := by
  rw [ofModelExt5_toModel, ext5_toModel_embed]

/-- A function `f : (Fin n → Fp5Model) → Fp5Model` is multilinear on coordinate indices `S ⊆ ℕ`
(degree `≤ 1` in every coordinate, and constant in every coordinate `j` with `j.val ∉ S`). -/
def MultilinearOnNat {n : ℕ} (S : Finset ℕ) (f : (Fin n → Fp5Model) → Fp5Model) : Prop :=
  (∀ j : Fin n, j.val ∉ S → ∀ x v, f (Function.update x j v) = f x) ∧
  HasCoordDeg 1 f

theorem multilinearOnNat_const {n : ℕ} (c : Fp5Model) :
    MultilinearOnNat (n := n) ∅ (fun _ => c) :=
  ⟨fun _ _ _ _ => rfl, hasCoordDeg_mono (Nat.zero_le 1) (hasCoordDeg_const c)⟩

theorem multilinearOnNat_mono {n : ℕ} {S T : Finset ℕ} {f : (Fin n → Fp5Model) → Fp5Model}
    (hST : S ⊆ T) (hf : MultilinearOnNat S f) : MultilinearOnNat T f :=
  ⟨fun j hj => hf.1 j (fun h => hj (hST h)), hf.2⟩

theorem multilinearOnNat_coordOrZero {n : ℕ} (k : ℕ) :
    MultilinearOnNat (n := n) {k} (fun x => if h : k < n then x ⟨k, h⟩ else 0) := by
  refine ⟨fun j hj x v => ?_, ?_⟩
  · have hne : j.val ≠ k := by simpa using hj
    split_ifs with hk
    · have hfin : (⟨k, hk⟩ : Fin n) ≠ j := fun h => hne (congrArg Fin.val h).symm
      exact Function.update_of_ne hfin v x
    · rfl
  · split_ifs with hk
    · exact hasCoordDeg_coord ⟨k, hk⟩
    · exact hasCoordDeg_mono (Nat.zero_le 1) (hasCoordDeg_const 0)

theorem multilinearOnNat_add {n : ℕ} {S : Finset ℕ} {f g : (Fin n → Fp5Model) → Fp5Model}
    (hf : MultilinearOnNat S f) (hg : MultilinearOnNat S g) :
    MultilinearOnNat S (fun x => f x + g x) :=
  ⟨fun j hj x v => by dsimp only; rw [hf.1 j hj x v, hg.1 j hj x v], hasCoordDeg_add_same hf.2 hg.2⟩

theorem multilinearOnNat_sub {n : ℕ} {S : Finset ℕ} {f g : (Fin n → Fp5Model) → Fp5Model}
    (hf : MultilinearOnNat S f) (hg : MultilinearOnNat S g) :
    MultilinearOnNat S (fun x => f x - g x) :=
  ⟨fun j hj x v => by dsimp only; rw [hf.1 j hj x v, hg.1 j hj x v], hasCoordDeg_sub_same hf.2 hg.2⟩

theorem multilinearOnNat_mul_const {n : ℕ} {S : Finset ℕ} {f : (Fin n → Fp5Model) → Fp5Model}
    (c : Fp5Model) (hf : MultilinearOnNat S f) :
    MultilinearOnNat S (fun x => f x * c) :=
  ⟨fun j hj x v => by dsimp only; rw [hf.1 j hj x v],
    by simpa using hasCoordDeg_mul hf.2 (hasCoordDeg_const c)⟩

theorem multilinearOnNat_const_mul {n : ℕ} {S : Finset ℕ} {f : (Fin n → Fp5Model) → Fp5Model}
    (c : Fp5Model) (hf : MultilinearOnNat S f) :
    MultilinearOnNat S (fun x => c * f x) :=
  ⟨fun j hj x v => by dsimp only; rw [hf.1 j hj x v],
    by simpa using hasCoordDeg_mul (hasCoordDeg_const c) hf.2⟩

/-- Product of two `MultilinearOnNat` functions on **DISJOINT** coordinate supports stays
`MultilinearOnNat` (individual coordinate degree `1`)! -/
theorem multilinearOnNat_mul_disjoint {n : ℕ} {S T : Finset ℕ}
    {f g : (Fin n → Fp5Model) → Fp5Model}
    (hdisj : Disjoint S T) (hf : MultilinearOnNat S f) (hg : MultilinearOnNat T g) :
    MultilinearOnNat (S ∪ T) (fun x => f x * g x) := by
  refine ⟨fun j hj x v => ?_, fun x j => ?_⟩
  · have hjS : j.val ∉ S := fun h => hj (Finset.mem_union_left T h)
    have hjT : j.val ∉ T := fun h => hj (Finset.mem_union_right S h)
    dsimp only; rw [hf.1 j hjS x v, hg.1 j hjT x v]
  · by_cases hjS : j.val ∈ S
    · have hjT : j.val ∉ T := Finset.disjoint_left.mp hdisj hjS
      rcases hf.2 x j with ⟨p, hpdeg, hpeval⟩
      refine ⟨p * Polynomial.C (g x), ?_, fun v => ?_⟩
      · exact (Polynomial.natDegree_mul_le).trans (by simpa using hpdeg)
      · dsimp only; rw [Polynomial.eval_mul, Polynomial.eval_C, hpeval v, hg.1 j hjT x v]
    · rcases hg.2 x j with ⟨q, hqdeg, hqeval⟩
      refine ⟨Polynomial.C (f x) * q, ?_, fun v => ?_⟩
      · exact (Polynomial.natDegree_mul_le).trans (by simpa using hqdeg)
      · dsimp only; rw [Polynomial.eval_mul, Polynomial.eval_C, hqeval v, hf.1 j hjS x v]

/-- Coordinate degree bound on an executable `GoldilocksExt5`-valued function via `.toModel`. -/
abbrev HasDegE {n : ℕ} (d : ℕ) (f : (Fin n → Fp5Model) → GoldilocksExt5) : Prop :=
  HasCoordDeg d (fun x => (f x).toModel)

/-- Coordinate degree bound `(dN, dD)` on an executable LogUp leaf `(N, D)`. -/
def HasLeafDeg {n : ℕ} (dN dD : ℕ) (f : (Fin n → Fp5Model) → GoldilocksExt5 × GoldilocksExt5) : Prop :=
  HasDegE dN (fun x => (f x).1) ∧ HasDegE dD (fun x => (f x).2)

/-- Coordinate degree bound `(dN, dD)` on a 16-leaf mode array. -/
def HasLeaves16Deg {n : ℕ} (dN dD : ℕ)
    (arr : (Fin n → Fp5Model) → Array (GoldilocksExt5 × GoldilocksExt5)) : Prop :=
  (∀ x, (arr x).size = 16) ∧
  ∀ j : Fin 16, HasLeafDeg dN dD (fun x => (arr x)[j.val]!)

theorem hasDegE_const {n : ℕ} (c : GoldilocksExt5) : HasDegE (n := n) 0 (fun _ => c) :=
  hasCoordDeg_const c.toModel

theorem hasDegE_mono {n d₁ d₂ : ℕ} {f : (Fin n → Fp5Model) → GoldilocksExt5}
    (h : d₁ ≤ d₂) (hf : HasDegE d₁ f) : HasDegE d₂ f :=
  hasCoordDeg_mono h hf

theorem hasDegE_add {n d : ℕ} {f g : (Fin n → Fp5Model) → GoldilocksExt5}
    (hf : HasDegE d f) (hg : HasDegE d g) : HasDegE d (fun x => (f x).add (g x)) := by
  have h : (fun x => ((f x).add (g x)).toModel) = fun x => (f x).toModel + (g x).toModel :=
    funext fun x => GoldilocksExt5.toModel_add (f x) (g x)
  unfold HasDegE; rw [h]; exact hasCoordDeg_add_same hf hg

theorem hasDegE_add' {n d : ℕ} {f g : (Fin n → Fp5Model) → GoldilocksExt5}
    (hf : HasDegE d f) (hg : HasDegE d g) : HasDegE d (fun x => f x + g x) :=
  hasDegE_add hf hg

theorem hasDegE_sub {n d : ℕ} {f g : (Fin n → Fp5Model) → GoldilocksExt5}
    (hf : HasDegE d f) (hg : HasDegE d g) : HasDegE d (fun x => (f x).sub (g x)) := by
  have h : (fun x => ((f x).sub (g x)).toModel) = fun x => (f x).toModel - (g x).toModel :=
    funext fun x => GoldilocksExt5.toModel_sub (f x) (g x)
  unfold HasDegE; rw [h]; exact hasCoordDeg_sub_same hf hg

theorem hasDegE_sub' {n d : ℕ} {f g : (Fin n → Fp5Model) → GoldilocksExt5}
    (hf : HasDegE d f) (hg : HasDegE d g) : HasDegE d (fun x => f x - g x) :=
  hasDegE_sub hf hg

theorem hasDegE_neg {n d : ℕ} {f : (Fin n → Fp5Model) → GoldilocksExt5}
    (hf : HasDegE d f) : HasDegE d (fun x => (f x).neg) := by
  have h : (fun x => (f x).neg.toModel) = fun x => -(f x).toModel :=
    funext fun x => GoldilocksExt5.toModel_neg (f x)
  unfold HasDegE; rw [h]; exact hasCoordDeg_neg' hf

theorem hasDegE_mul {n d₁ d₂ : ℕ} {f g : (Fin n → Fp5Model) → GoldilocksExt5}
    (hf : HasDegE d₁ f) (hg : HasDegE d₂ g) : HasDegE (d₁ + d₂) (fun x => (f x).mul (g x)) := by
  have h : (fun x => ((f x).mul (g x)).toModel) = fun x => (f x).toModel * (g x).toModel :=
    funext fun x => GoldilocksExt5.toModel_mul (f x) (g x)
  unfold HasDegE; rw [h]; exact hasCoordDeg_mul hf hg

theorem hasDegE_mul' {n d₁ d₂ : ℕ} {f g : (Fin n → Fp5Model) → GoldilocksExt5}
    (hf : HasDegE d₁ f) (hg : HasDegE d₂ g) : HasDegE (d₁ + d₂) (fun x => f x * g x) :=
  hasDegE_mul hf hg

theorem hasDegE_const_mul {n d : ℕ} (c : GoldilocksExt5) {f : (Fin n → Fp5Model) → GoldilocksExt5}
    (hf : HasDegE d f) : HasDegE d (fun x => c.mul (f x)) := by
  simpa using hasDegE_mul (hasDegE_const c) hf

theorem hasDegE_mul_const {n d : ℕ} {f : (Fin n → Fp5Model) → GoldilocksExt5} (c : GoldilocksExt5)
    (hf : HasDegE d f) : HasDegE d (fun x => (f x).mul c) := by
  simpa using hasDegE_mul hf (hasDegE_const c)

theorem hasDegE_lo32 {n d : ℕ} {u : (Fin n → Fp5Model) → Fin 8 → GoldilocksExt5}
    (hu : ∀ j : Fin 8, HasDegE d (fun x => u x j)) :
    HasDegE d (fun x => lo32 (u x)) := by
  unfold lo32
  exact hasDegE_add' (hasDegE_add' (hasDegE_add' (hu 0) (hasDegE_const_mul _ (hu 1)))
    (hasDegE_const_mul _ (hu 2))) (hasDegE_const_mul _ (hu 3))

theorem hasDegE_hi32 {n d : ℕ} {u : (Fin n → Fp5Model) → Fin 8 → GoldilocksExt5}
    (hu : ∀ j : Fin 8, HasDegE d (fun x => u x j)) :
    HasDegE d (fun x => hi32 (u x)) := by
  unfold hi32
  exact hasDegE_add' (hasDegE_add' (hasDegE_add' (hu 4) (hasDegE_const_mul _ (hu 5)))
    (hasDegE_const_mul _ (hu 6))) (hasDegE_const_mul _ (hu 7))

theorem hasDegE_busFingerprintGo {n d : ℕ} (betaBus : GoldilocksExt5) :
    ∀ (vals : List ((Fin n → Fp5Model) → GoldilocksExt5))
      (acc : (Fin n → Fp5Model) → GoldilocksExt5) (pow : GoldilocksExt5),
      HasDegE d acc → (∀ f ∈ vals, HasDegE d f) →
      HasDegE d (fun x => busFingerprintGo betaBus (vals.map (fun f => f x)) (acc x) pow)
  | [], acc, _, hacc, _ => hacc
  | v :: rest, acc, pow, hacc, hvals => by
    simp only [List.map_cons, busFingerprintGo]
    exact hasDegE_busFingerprintGo betaBus rest
      (fun x => (acc x).add (pow.mul (v x))) (pow.mul betaBus)
      (hasDegE_add hacc (hasDegE_const_mul pow (hvals v (List.mem_cons_self ..))))
      (fun f hf => hvals f (List.mem_cons_of_mem v hf))

theorem hasDegE_busFingerprint {n d : ℕ} (betaBus : GoldilocksExt5) (tag : ℕ)
    (vals : List ((Fin n → Fp5Model) → GoldilocksExt5))
    (hvals : ∀ f ∈ vals, HasDegE d f) :
    HasDegE d (fun x => busFingerprint betaBus tag (vals.map (fun f => f x))) :=
  hasDegE_busFingerprintGo betaBus vals (fun _ => ext5OfNat tag) betaBus
    (hasDegE_mono (Nat.zero_le d) (hasDegE_const _)) hvals

theorem hasLeafDeg_empty {n dN dD : ℕ} :
    HasLeafDeg (n := n) dN dD (fun _ => emptyLeaf) :=
  ⟨hasDegE_mono (Nat.zero_le dN) (hasDegE_const _),
   hasDegE_mono (Nat.zero_le dD) (hasDegE_const _)⟩

theorem hasLeafDeg_mono {n dN₁ dD₁ dN₂ dD₂ : ℕ}
    {f : (Fin n → Fp5Model) → GoldilocksExt5 × GoldilocksExt5}
    (hN : dN₁ ≤ dN₂) (hD : dD₁ ≤ dD₂) (hf : HasLeafDeg dN₁ dD₁ f) :
    HasLeafDeg dN₂ dD₂ f :=
  ⟨hasDegE_mono hN hf.1, hasDegE_mono hD hf.2⟩

theorem hasLeafDeg_one {n dM dF : ℕ} (alpha : GoldilocksExt5)
    {m fp : (Fin n → Fp5Model) → GoldilocksExt5}
    (hm : HasDegE dM m) (hfp : HasDegE dF fp) :
    HasLeafDeg dM dF (fun x => leafOfOne alpha ⟨m x, fp x⟩) :=
  ⟨hm, hasDegE_sub (hasDegE_mono (Nat.zero_le dF) (hasDegE_const alpha)) hfp⟩

theorem hasLeafDeg_two {n dM0 dF0 dM1 dF1 : ℕ} (alpha : GoldilocksExt5)
    {m0 fp0 m1 fp1 : (Fin n → Fp5Model) → GoldilocksExt5}
    (hm0 : HasDegE dM0 m0) (hfp0 : HasDegE dF0 fp0)
    (hm1 : HasDegE dM1 m1) (hfp1 : HasDegE dF1 fp1) :
    HasLeafDeg (max (dM0 + dF1) (dM1 + dF0)) (dF0 + dF1)
      (fun x => leafOfTwo alpha ⟨m0 x, fp0 x⟩ ⟨m1 x, fp1 x⟩) := by
  have hd0 : HasDegE dF0 (fun x => alpha.sub (fp0 x)) :=
    hasDegE_sub (hasDegE_mono (Nat.zero_le dF0) (hasDegE_const alpha)) hfp0
  have hd1 : HasDegE dF1 (fun x => alpha.sub (fp1 x)) :=
    hasDegE_sub (hasDegE_mono (Nat.zero_le dF1) (hasDegE_const alpha)) hfp1
  refine ⟨?_, hasDegE_mul hd0 hd1⟩
  exact hasDegE_add (hasDegE_mono (le_max_left _ _) (hasDegE_mul hm0 hd1))
                    (hasDegE_mono (le_max_right _ _) (hasDegE_mul hm1 hd0))

theorem hasLeafDeg_three {n dM0 dF0 dM1 dF1 dM2 dF2 : ℕ} (alpha : GoldilocksExt5)
    {m0 fp0 m1 fp1 m2 fp2 : (Fin n → Fp5Model) → GoldilocksExt5}
    (hm0 : HasDegE dM0 m0) (hfp0 : HasDegE dF0 fp0)
    (hm1 : HasDegE dM1 m1) (hfp1 : HasDegE dF1 fp1)
    (hm2 : HasDegE dM2 m2) (hfp2 : HasDegE dF2 fp2) :
    HasLeafDeg (max (max (dM0 + (dF1 + dF2)) (dM1 + (dF0 + dF2))) (dM2 + (dF0 + dF1)))
      (dF0 + dF1 + dF2)
      (fun x => leafOfThree alpha ⟨m0 x, fp0 x⟩ ⟨m1 x, fp1 x⟩ ⟨m2 x, fp2 x⟩) := by
  have hd0 : HasDegE dF0 (fun x => alpha.sub (fp0 x)) :=
    hasDegE_sub (hasDegE_mono (Nat.zero_le dF0) (hasDegE_const alpha)) hfp0
  have hd1 : HasDegE dF1 (fun x => alpha.sub (fp1 x)) :=
    hasDegE_sub (hasDegE_mono (Nat.zero_le dF1) (hasDegE_const alpha)) hfp1
  have hd2 : HasDegE dF2 (fun x => alpha.sub (fp2 x)) :=
    hasDegE_sub (hasDegE_mono (Nat.zero_le dF2) (hasDegE_const alpha)) hfp2
  refine ⟨?_, hasDegE_mul (hasDegE_mul hd0 hd1) hd2⟩
  exact hasDegE_add
    (hasDegE_add
      (hasDegE_mono (le_trans (le_max_left _ _) (le_max_left _ _)) (hasDegE_mul hm0 (hasDegE_mul hd1 hd2)))
      (hasDegE_mono (le_trans (le_max_right _ _) (le_max_left _ _)) (hasDegE_mul hm1 (hasDegE_mul hd0 hd2))))
    (hasDegE_mono (le_max_right _ _) (hasDegE_mul hm2 (hasDegE_mul hd0 hd1)))

/-! ### `HasDegE 1` for All `xHi`-Dependent Virtual Constant Tables -/

section XHiVirtualTables

variable {n : ℕ} (xHi : (Fin n → Fp5Model) → Array GoldilocksExt5)

/-- Standard hypothesis on `xHi`: fixed length `mHi` and every entry `k` is `MultilinearOnNat {k}`. -/
def XHiMultilinear (mHi : ℕ) : Prop :=
  (∀ x, (xHi x).size = mHi) ∧
  ∀ k : ℕ, MultilinearOnNat {k} (fun x => ((xHi x).getD k 0).toModel)

theorem eqLane_hasDegE_one {mHi : ℕ} (hx : XHiMultilinear xHi mHi) (l : Fin 4) :
    HasDegE 1 (fun x => eqLane l ((xHi x).getD 0 0) ((xHi x).getD 1 0)) := by
  have h0 := hx.2 0
  have h1 := hx.2 1
  have h1sub0 : MultilinearOnNat {0} (fun x => 1 - ((xHi x).getD 0 0).toModel) :=
    multilinearOnNat_sub (multilinearOnNat_mono (Finset.empty_subset _) (multilinearOnNat_const 1)) h0
  have h1sub1 : MultilinearOnNat {1} (fun x => 1 - ((xHi x).getD 1 0).toModel) :=
    multilinearOnNat_sub (multilinearOnNat_mono (Finset.empty_subset _) (multilinearOnNat_const 1)) h1
  have hdisj : Disjoint ({0} : Finset ℕ) {1} := by decide
  unfold eqLane HasDegE
  fin_cases l
  · simpa [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_one] using
      (multilinearOnNat_mul_disjoint hdisj h1sub0 h1sub1).2
  · simpa [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_one] using
      (multilinearOnNat_mul_disjoint hdisj h0 h1sub1).2
  · simpa [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_one] using
      (multilinearOnNat_mul_disjoint hdisj h1sub0 h1).2
  · simpa [GoldilocksExt5.toModel_mul] using
      (multilinearOnNat_mul_disjoint hdisj h0 h1).2

theorem laneOfBits_hasDegE_one {mHi : ℕ} (hx : XHiMultilinear xHi mHi) :
    HasDegE 1 (fun x => laneOfBits (xHi x)) := by
  unfold laneOfBits
  exact hasDegE_add' (hx.2 0).2 (hasDegE_const_mul _ (hx.2 1).2)

theorem laneRotP1OfBits_hasDegE_one {mHi : ℕ} (hx : XHiMultilinear xHi mHi) :
    HasDegE 1 (fun x => laneRotP1OfBits (xHi x)) := by
  have h0 := hx.2 0
  have h1 := hx.2 1
  have hdisj : Disjoint ({0} : Finset ℕ) {1} := by decide
  have hprod : HasCoordDeg 1 (fun x => ((xHi x).getD 0 0).toModel * ((xHi x).getD 1 0).toModel) :=
    (multilinearOnNat_mul_disjoint hdisj h0 h1).2
  unfold laneRotP1OfBits HasDegE
  have hrew : (fun x => (((1 : GoldilocksExt5) - (xHi x).getD 0 0) +
      ((1 : GoldilocksExt5) + 1) * ((xHi x).getD 1 0 + (xHi x).getD 0 0 -
        ((1 : GoldilocksExt5) + 1) * (xHi x).getD 0 0 * (xHi x).getD 1 0)).toModel) =
      fun x => (1 - ((xHi x).getD 0 0).toModel) +
        (1 + 1) * (((xHi x).getD 1 0).toModel + ((xHi x).getD 0 0).toModel -
          (1 + 1) * (((xHi x).getD 0 0).toModel * ((xHi x).getD 1 0).toModel)) := by
    funext x
    simp only [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_mul,
      GoldilocksExt5.toModel_one, mul_assoc]
  rw [hrew]
  have h2 : HasCoordDeg 1 (fun x =>
      (1 + 1 : Fp5Model) * (((xHi x).getD 1 0).toModel + ((xHi x).getD 0 0).toModel -
        (1 + 1) * (((xHi x).getD 0 0).toModel * ((xHi x).getD 1 0).toModel))) := by
    have hinner : HasCoordDeg 1 (fun x => ((xHi x).getD 1 0).toModel + ((xHi x).getD 0 0).toModel -
        (1 + 1 : Fp5Model) * (((xHi x).getD 0 0).toModel * ((xHi x).getD 1 0).toModel)) :=
      hasCoordDeg_sub_same (hasCoordDeg_add_same h1.2 h0.2)
        (by simpa using hasCoordDeg_mul (hasCoordDeg_const (1 + 1 : Fp5Model)) hprod)
    simpa using hasCoordDeg_mul (hasCoordDeg_const (1 + 1 : Fp5Model)) hinner
  exact hasCoordDeg_add_same
    (hasCoordDeg_sub_same (hasCoordDeg_mono (Nat.zero_le 1) (hasCoordDeg_const 1)) h0.2) h2

theorem halfRoundOfBits_hasDegE_one {mHi : ℕ} (hx : XHiMultilinear xHi mHi) :
    HasDegE 1 (fun x => halfRoundOfBits (xHi x)) := by
  have hgo : ∀ (rem idx : ℕ) (acc : (Fin n → Fp5Model) → GoldilocksExt5) (pow2 : GoldilocksExt5),
      HasDegE 1 acc →
      HasDegE 1 (fun x => halfRoundOfBits.go (xHi x) ((1 : GoldilocksExt5) + 1) idx (acc x) pow2 rem) := by
    intro rem
    induction rem with
    | zero => intro idx acc pow2 hacc; exact hacc
    | succ rem ih =>
      intro idx acc pow2 hacc
      exact ih (idx + 1) (fun x => acc x + pow2 * (xHi x).getD idx 0) (pow2 * (1 + 1))
        (hasDegE_add' hacc (hasDegE_const_mul pow2 (hx.2 idx).2))
  have hsize : ∀ x, halfRoundOfBits (xHi x) =
      halfRoundOfBits.go (xHi x) ((1 : GoldilocksExt5) + 1) 2 0 1 (mHi - 2) := fun x => by
    unfold halfRoundOfBits; rw [hx.1 x]
  simp_rw [hsize]
  exact hgo (mHi - 2) 2 (fun _ => 0) 1 (hasDegE_mono (Nat.zero_le 1) (hasDegE_const 0))

theorem xorLutTriple_hasDegE_one {mHi : ℕ} (hx : XHiMultilinear xHi mHi) (j : Fin 16) :
    HasDegE 1 (fun x => (xorLutTriple (xHi x) j).1) ∧
    HasDegE 1 (fun x => (xorLutTriple (xHi x) j).2.1) ∧
    HasDegE 1 (fun x => (xorLutTriple (xHi x) j).2.2) := by
  have hxdeg : ∀ k : ℕ, HasDegE 1 (fun x => (xHi x).getD k 0) := fun k => (hx.2 k).2
  have hbitConst : ∀ (b k : ℕ),
      HasDegE 1 (fun x => if (j.val >>> b) % 2 == 1 then (1 : GoldilocksExt5) - (xHi x).getD k 0
                          else (xHi x).getD k 0) := fun b k => by
    split_ifs
    · exact hasDegE_sub' (hasDegE_mono (Nat.zero_le 1) (hasDegE_const 1)) (hxdeg k)
    · exact hxdeg k
  have hbitVar : ∀ (a b : ℕ), a ≠ b →
      HasDegE 1 (fun x => (xHi x).getD a 0 + (xHi x).getD b 0 -
        ((1 : GoldilocksExt5) + 1) * (xHi x).getD a 0 * (xHi x).getD b 0) := fun a b hab => by
    have hdisj : Disjoint ({a} : Finset ℕ) {b} := Finset.disjoint_singleton.mpr hab
    have hprod : HasCoordDeg 1 (fun x => ((xHi x).getD a 0).toModel * ((xHi x).getD b 0).toModel) :=
      (multilinearOnNat_mul_disjoint hdisj (hx.2 a) (hx.2 b)).2
    unfold HasDegE
    have hrew : (fun x => ((xHi x).getD a 0 + (xHi x).getD b 0 -
        ((1 : GoldilocksExt5) + 1) * (xHi x).getD a 0 * (xHi x).getD b 0).toModel) =
        fun x => ((xHi x).getD a 0).toModel + ((xHi x).getD b 0).toModel -
          (1 + 1) * (((xHi x).getD a 0).toModel * ((xHi x).getD b 0).toModel) := by
      funext x
      simp only [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_mul,
        GoldilocksExt5.toModel_one, mul_assoc]
    rw [hrew]
    exact hasCoordDeg_sub_same (hasCoordDeg_add_same (hx.2 a).2 (hx.2 b).2)
      (by simpa using hasCoordDeg_mul (hasCoordDeg_const (1 + 1 : Fp5Model)) hprod)
  refine ⟨?_, ?_, ?_⟩
  · unfold xorLutTriple; dsimp only
    exact hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add'
      (hasDegE_add' (hxdeg 4) (hasDegE_const_mul _ (hxdeg 5)))
      (hasDegE_const_mul _ (hxdeg 6))) (hasDegE_const_mul _ (hxdeg 7)))
      (hasDegE_const_mul _ (hxdeg 8))) (hasDegE_const_mul _ (hxdeg 9)))
      (hasDegE_const_mul _ (hxdeg 10))) (hasDegE_const_mul _ (hxdeg 11))
  · unfold xorLutTriple; dsimp only
    exact hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add'
      (hasDegE_mono (Nat.zero_le 1) (hasDegE_const _))
      (hasDegE_const_mul _ (hxdeg 0))) (hasDegE_const_mul _ (hxdeg 1)))
      (hasDegE_const_mul _ (hxdeg 2))) (hasDegE_const_mul _ (hxdeg 3))
  · unfold xorLutTriple; dsimp only
    exact hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add' (hasDegE_add'
      (hasDegE_add' (hbitConst 0 4) (hasDegE_const_mul _ (hbitConst 1 5)))
      (hasDegE_const_mul _ (hbitConst 2 6))) (hasDegE_const_mul _ (hbitConst 3 7)))
      (hasDegE_const_mul _ (hbitVar 8 0 (by decide))))
      (hasDegE_const_mul _ (hbitVar 9 1 (by decide))))
      (hasDegE_const_mul _ (hbitVar 10 2 (by decide))))
      (hasDegE_const_mul _ (hbitVar 11 3 (by decide)))

theorem domH0LutTuple_hasDegE_one {mHi : ℕ} (hx : XHiMultilinear xHi mHi) :
    HasDegE 1 (fun x => (domH0LutTuple (xHi x)).1) ∧
    HasDegE 1 (fun x => (domH0LutTuple (xHi x)).2.1) ∧
    HasDegE 1 (fun x => (domH0LutTuple (xHi x)).2.2.1) ∧
    HasDegE 1 (fun x => (domH0LutTuple (xHi x)).2.2.2.1) ∧
    HasDegE 1 (fun x => (domH0LutTuple (xHi x)).2.2.2.2) := by
  let eqBitM5 (k : ℕ) (b : Bool) (x : Fin n → Fp5Model) : Fp5Model :=
    (if b then (xHi x).getD k 0 else (1 : GoldilocksExt5) - (xHi x).getD k 0).toModel
  have hbit : ∀ k b, MultilinearOnNat {k} (eqBitM5 k b) := fun k b => by
    unfold eqBitM5
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_one]
      exact multilinearOnNat_sub
        (multilinearOnNat_mono (Finset.empty_subset _) (multilinearOnNat_const 1)) (hx.2 k)
    · simpa using hx.2 k
  have hw : ∀ d : ℕ, HasDegE 1 (fun x =>
      (if (d >>> 0) % 2 == 1 then (xHi x).getD 0 0 else (1 : GoldilocksExt5) - (xHi x).getD 0 0) *
      (if (d >>> 1) % 2 == 1 then (xHi x).getD 1 0 else (1 : GoldilocksExt5) - (xHi x).getD 1 0) *
      (if (d >>> 2) % 2 == 1 then (xHi x).getD 2 0 else (1 : GoldilocksExt5) - (xHi x).getD 2 0) *
      (if (d >>> 3) % 2 == 1 then (xHi x).getD 3 0 else (1 : GoldilocksExt5) - (xHi x).getD 3 0) *
      (if (d >>> 4) % 2 == 1 then (xHi x).getD 4 0 else (1 : GoldilocksExt5) - (xHi x).getD 4 0)) := by
    intro d
    have h01 := multilinearOnNat_mul_disjoint (by decide : Disjoint ({0} : Finset ℕ) {1})
      (hbit 0 ((d >>> 0) % 2 == 1)) (hbit 1 ((d >>> 1) % 2 == 1))
    have h012 := multilinearOnNat_mul_disjoint (by decide : Disjoint ({0} ∪ {1} : Finset ℕ) {2})
      h01 (hbit 2 ((d >>> 2) % 2 == 1))
    have h0123 := multilinearOnNat_mul_disjoint
      (by decide : Disjoint (({0} ∪ {1}) ∪ {2} : Finset ℕ) {3})
      h012 (hbit 3 ((d >>> 3) % 2 == 1))
    have h01234 := multilinearOnNat_mul_disjoint
      (by decide : Disjoint ((({0} ∪ {1}) ∪ {2}) ∪ {3} : Finset ℕ) {4})
      h0123 (hbit 4 ((d >>> 4) % 2 == 1))
    unfold HasDegE
    simpa only [GoldilocksExt5.toModel_mul, eqBitM5] using h01234.2
  have hfold : ∀ (l : List ℕ)
      (e : ℕ → (Fin n → Fp5Model) → GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5)
      (init : (Fin n → Fp5Model) → GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5),
      (∀ d, HasDegE 1 (fun x => (e d x).1) ∧ HasDegE 1 (fun x => (e d x).2.1) ∧
            HasDegE 1 (fun x => (e d x).2.2.1) ∧ HasDegE 1 (fun x => (e d x).2.2.2.1) ∧
            HasDegE 1 (fun x => (e d x).2.2.2.2)) →
      (HasDegE 1 (fun x => (init x).1) ∧ HasDegE 1 (fun x => (init x).2.1) ∧
       HasDegE 1 (fun x => (init x).2.2.1) ∧ HasDegE 1 (fun x => (init x).2.2.2.1) ∧
       HasDegE 1 (fun x => (init x).2.2.2.2)) →
      let res x := l.foldl (fun (a : GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) d =>
        let (a0, a1, a2, a3, a4) := a
        let (e0, e1, e2, e3, e4) := e d x
        (a0 + e0, a1 + e1, a2 + e2, a3 + e3, a4 + e4)) (init x)
      HasDegE 1 (fun x => (res x).1) ∧ HasDegE 1 (fun x => (res x).2.1) ∧
      HasDegE 1 (fun x => (res x).2.2.1) ∧ HasDegE 1 (fun x => (res x).2.2.2.1) ∧
      HasDegE 1 (fun x => (res x).2.2.2.2) := by
    intro l e
    induction l with
    | nil => intro init _ hinit; exact hinit
    | cons d rest ih =>
      intro init he ⟨h0, h1, h2, h3, h4⟩
      obtain ⟨he0, he1, he2, he3, he4⟩ := he d
      let nextInit (x : Fin n → Fp5Model) :=
        ((init x).1 + (e d x).1, (init x).2.1 + (e d x).2.1,
         (init x).2.2.1 + (e d x).2.2.1, (init x).2.2.2.1 + (e d x).2.2.2.1,
         (init x).2.2.2.2 + (e d x).2.2.2.2)
      have hstep : ∀ x,
          (fun (a : GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) d =>
            let (a0, a1, a2, a3, a4) := a
            let (e0, e1, e2, e3, e4) := e d x
            (a0 + e0, a1 + e1, a2 + e2, a3 + e3, a4 + e4)) (init x) d = nextInit x := fun x => rfl
      simp only [List.foldl_cons, hstep]
      exact ih nextInit he ⟨hasDegE_add' h0 he0, hasDegE_add' h1 he1, hasDegE_add' h2 he2,
                            hasDegE_add' h3 he3, hasDegE_add' h4 he4⟩
  have h0 : HasDegE (n := n) 1 (fun _ => (0 : GoldilocksExt5)) :=
    hasDegE_mono (Nat.zero_le 1) (hasDegE_const 0)
  let ev (d : ℕ) (x : Fin n → Fp5Model) :
      GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 :=
    let eqBitF := fun (r : GoldilocksExt5) (bit : Bool) => if bit then r else (1 : GoldilocksExt5) - r
    let xi := fun idx : Nat => (xHi x).getD idx 0
    let w :=
      eqBitF (xi 0) ((d >>> 0) % 2 == 1) *
      eqBitF (xi 1) ((d >>> 1) % 2 == 1) *
      eqBitF (xi 2) ((d >>> 2) % 2 == 1) *
      eqBitF (xi 3) ((d >>> 3) % 2 == 1) *
      eqBitF (xi 4) ((d >>> 4) % 2 == 1)
    let domD := if d < numBlake2bDomains then d else 0
    let h0 := blake2bDomainH0 domD
    (w * fieldOfNat domD,
     w * fieldOfNat (h0.w6.toNat % 2 ^ 32),
     w * fieldOfNat (h0.w6.toNat / 2 ^ 32),
     w * fieldOfNat (h0.w7.toNat % 2 ^ 32),
     w * fieldOfNat (h0.w7.toNat / 2 ^ 32))
  have heDeg : ∀ d : ℕ,
      HasDegE 1 (fun x => (ev d x).1) ∧ HasDegE 1 (fun x => (ev d x).2.1) ∧
      HasDegE 1 (fun x => (ev d x).2.2.1) ∧ HasDegE 1 (fun x => (ev d x).2.2.2.1) ∧
      HasDegE 1 (fun x => (ev d x).2.2.2.2) := fun d =>
    ⟨hasDegE_mul' (hw d) (hasDegE_const _),
     hasDegE_mul' (hw d) (hasDegE_const _),
     hasDegE_mul' (hw d) (hasDegE_const _),
     hasDegE_mul' (hw d) (hasDegE_const _),
     hasDegE_mul' (hw d) (hasDegE_const _)⟩
  have hres := hfold (List.range 32) ev (fun _ => (0, 0, 0, 0, 0)) heDeg ⟨h0, h0, h0, h0, h0⟩
  have hdomEq : ∀ x, domH0LutTuple (xHi x) =
      (List.range 32).foldl (fun (a : GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) d =>
        let (a0, a1, a2, a3, a4) := a
        let (e0, e1, e2, e3, e4) := ev d x
        (a0 + e0, a1 + e1, a2 + e2, a3 + e3, a4 + e4)) (0, 0, 0, 0, 0) := fun x => rfl
  simp_rw [hdomEq]
  exact hres

/-- Exact closed-form multilinear equality product over the low `bits` coordinates of `xHi` for
index `d : ℕ`: `∏_{k < bits} eqBit(xHi[k], (d >>> k) % 2 == 1)`. -/
def eqProdM (xHi : Array Fp5Model) : ℕ → ℕ → Fp5Model
  | 0, _ => 1
  | k + 1, d =>
    eqProdM xHi k d *
      if (d >>> k) % 2 == 1 then xHi.getD k 0 else 1 - xHi.getD k 0

theorem eqProdM_mod (xHi : Array Fp5Model) :
    ∀ (k d : ℕ), eqProdM xHi k (d % 2 ^ k) = eqProdM xHi k d
  | 0, _ => rfl
  | k + 1, d => by
    unfold eqProdM
    have hbit : ((d % 2 ^ (k + 1)) >>> k) % 2 = (d >>> k) % 2 := by
      simp only [Nat.shiftRight_eq_div_pow]
      have h1 : d % 2 ^ (k + 1) / 2 ^ k = (d / 2 ^ k) % 2 := by
        rw [Nat.pow_succ', Nat.mod_mul_left_div_self]
      rw [h1, Nat.mod_mod]
    have hmod : (d % 2 ^ (k + 1)) % 2 ^ k = d % 2 ^ k := by
      rw [Nat.pow_succ]; exact Nat.mod_mul_right_mod d (2 ^ k) 2
    rw [← eqProdM_mod xHi k (d % 2 ^ (k + 1)), hmod, eqProdM_mod xHi k d, hbit]

theorem eqProdM_multilinearOnNat {mHi : ℕ} (hx : XHiMultilinear xHi mHi) :
    ∀ (bits d : ℕ),
      MultilinearOnNat (Finset.range bits) (fun x => eqProdM ((xHi x).map GoldilocksExt5.toModel) bits d)
  | 0, _ => by simpa [eqProdM] using multilinearOnNat_const (n := n) 1
  | k + 1, d => by
    have ih := eqProdM_multilinearOnNat hx k d
    have hdisj : Disjoint (Finset.range k) {k} := by
      simp [Finset.disjoint_singleton_right]
    have hbit : MultilinearOnNat {k} (fun x =>
        if (d >>> k) % 2 == 1 then ((xHi x).map GoldilocksExt5.toModel).getD k 0
        else 1 - ((xHi x).map GoldilocksExt5.toModel).getD k 0) := by
      have hget : ∀ x, ((xHi x).map GoldilocksExt5.toModel).getD k 0 = ((xHi x).getD k 0).toModel :=
        fun x => (ext5ToModelHom.map_array_getD_zero (xHi x) k).symm
      simp_rw [hget]
      split_ifs
      · exact hx.2 k
      · exact multilinearOnNat_sub
          (multilinearOnNat_mono (Finset.empty_subset _) (multilinearOnNat_const 1)) (hx.2 k)
    have hmul := multilinearOnNat_mul_disjoint hdisj ih hbit
    have hr : Finset.range k ∪ {k} = Finset.range (k + 1) := by
      rw [Finset.range_add_one, Finset.union_comm]; rfl
    rw [hr] at hmul
    exact hmul

private theorem id_range_forIn_eq_foldl {α : Type} (a b : ℕ) (init : α) (step : α → ℕ → α) :
    (forIn (m := Id) [a:b] init (fun k acc => pure (ForInStep.yield (step acc k)))).run =
    (List.range' a (b - a)).foldl step init := by
  have h1 : forIn (m := Id) [a:b] init (fun k acc => pure (ForInStep.yield (step acc k))) =
      forIn (m := Id) (List.range' a (b - a)) init (fun k acc => pure (ForInStep.yield (step acc k))) := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp [Std.Legacy.Range.size]
  rw [h1]
  have h2 : ∀ (l : List ℕ) (acc : α),
      (forIn (m := Id) l acc (fun k s => pure (ForInStep.yield (step s k)))).run =
      l.foldl step acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x rest ih =>
      intro acc
      simp only [List.forIn_cons, pure, bind, List.foldl_cons]
      exact ih (step acc x)
  exact h2 _ init

private theorem option_range_forIn_yield_eq_foldl {α : Type} (a b : ℕ) (init : α) (step : α → ℕ → α) :
    forIn (m := Option) [a:b] init (fun k acc => pure (ForInStep.yield (step acc k))) =
    some ((List.range' a (b - a)).foldl step init) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : List.range' [a:b].start [a:b].size [a:b].step = List.range' a (b - a) := by
    simp [Std.Legacy.Range.size]
  rw [hr]
  have h : ∀ (l : List ℕ) (acc : α),
      forIn (m := Option) l acc (fun k s => pure (ForInStep.yield (step s k))) =
      some (l.foldl step acc) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x rest ih =>
      intro acc
      simp only [List.forIn_cons, pure, bind, Option.bind]
      exact ih (step acc x)
  exact h _ init

private theorem option_array_forIn_yield_eq_foldl {α β : Type} (arr : Array β) (init : α) (step : α → β → α) :
    forIn (m := Option) arr init (fun x acc => pure (ForInStep.yield (step acc x))) =
    some (arr.toList.foldl step init) := by
  rw [← Array.forIn_toList]
  have h : ∀ (l : List β) (acc : α),
      forIn (m := Option) l acc (fun x s => pure (ForInStep.yield (step s x))) =
      some (l.foldl step acc) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x rest ih =>
      intro acc
      simp only [List.forIn_cons, pure, bind, Option.bind]
      exact ih (step acc x)
  exact h _ init

private theorem array_setBang_getD_eq (arr : Array GoldilocksExt5) (idx : ℕ) (val : GoldilocksExt5)
    (hlt : idx < arr.size) : (arr.set! idx val).getD idx 0 = val := by
  simp [Array.set!, hlt, Array.getD]

private theorem array_setBang_getD_ne (arr : Array GoldilocksExt5) (idx k : ℕ) (val : GoldilocksExt5)
    (hne : k ≠ idx) : (arr.set! idx val).getD k 0 = arr.getD k 0 := by
  have hsz : (arr.setIfInBounds idx val).size = arr.size := Array.size_setIfInBounds
  by_cases hk : k < arr.size
  · have hk' : k < (arr.setIfInBounds idx val).size := hsz ▸ hk
    simp only [Array.set!, Array.getD, hk, hk', ↓reduceDIte]
    exact @Array.getElem_setIfInBounds_ne _ arr idx val k hk (Ne.symm hne)
  · have hk' : ¬ k < (arr.setIfInBounds idx val).size := fun h => hk (hsz ▸ h)
    simp only [Array.set!, Array.getD, hk, hk', ↓reduceDIte]

private theorem list_forIn_id_yield {α β : Type} (l : List β) (init : α)
    (f : β → α → Id (ForInStep α)) (step : α → β → α)
    (hf : ∀ b a, f b a = pure (ForInStep.yield (step a b))) :
    forIn (m := Id) l init f = pure (l.foldl step init) := by
  induction l generalizing init with
  | nil => rfl
  | cons b rest ih =>
    rw [List.forIn_cons, hf, List.foldl_cons]
    exact ih (step init b)

private theorem range_forIn_id_yield {α : Type} (n : ℕ) (init : α)
    (f : ℕ → α → Id (ForInStep α)) (step : α → ℕ → α)
    (hf : ∀ i a, f i a = pure (ForInStep.yield (step a i))) :
    forIn (m := Id) [0:n] init f = pure ((List.range' 0 n).foldl step init) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : List.range' [0:n].start [0:n].size [0:n].step = List.range' 0 n := by
    simp [Std.Legacy.Range.size]
  rw [hr]
  exact list_forIn_id_yield (List.range' 0 n) init f step hf

private theorem list_forIn_option_yield {α β : Type} (l : List β) (init : α)
    (f : β → α → Option (ForInStep α)) (step : α → β → α)
    (hf : ∀ b a, f b a = some (ForInStep.yield (step a b))) :
    forIn (m := Option) l init f = some (l.foldl step init) := by
  induction l generalizing init with
  | nil => rfl
  | cons b rest ih =>
    rw [List.forIn_cons, hf, List.foldl_cons]
    exact ih (step init b)

private theorem range_forIn_option_yield {α : Type} (n : ℕ) (init : α)
    (f : ℕ → α → Option (ForInStep α)) (step : α → ℕ → α)
    (hf : ∀ i a, f i a = some (ForInStep.yield (step a i))) :
    forIn (m := Option) [0:n] init f = some ((List.range' 0 n).foldl step init) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : List.range' [0:n].start [0:n].size [0:n].step = List.range' 0 n := by
    simp [Std.Legacy.Range.size]
  rw [hr]
  exact list_forIn_option_yield (List.range' 0 n) init f step hf

private def phaseProgInnerFn {EF : Type} [FieldOps EF] (xHi : Array EF)
    (bit curLen nextLen : ℕ) (eq : Array EF) (rev : ℕ) : Array EF :=
  let r := xHi.getD bit (0 : EF)
  let omr := (1 : EF) - r
  let stride := 1 <<< bit
  let i := curLen - 1 - rev
  let v := eq.getD i (0 : EF)
  let hi := i + stride
  if hi < nextLen then
    let vr := v * r
    (eq.set! hi vr).set! i (v - vr)
  else
    eq.set! i (v * omr)

private def phaseProgOuterFn {EF : Type} [FieldOps EF] (xHi : Array EF) (len : ℕ)
    (st : Array EF × ℕ) (bit : ℕ) : Array EF × ℕ :=
  let eq := st.1
  let curLen := st.2
  let stride := 1 <<< bit
  let nextLen := min (curLen + stride) len
  let eq' := (List.range' 0 curLen).foldl (phaseProgInnerFn xHi bit curLen nextLen) eq
  (eq', nextLen)

private def phaseProgStLinStep {EF : Type} [FieldOps EF] (xHi : Array EF) (acc : EF) (bit : ℕ) : EF :=
  acc + xHi.getD bit (0 : EF) * fieldOfNat (1 <<< bit)

private def phaseProgAccStep {EF : Type} [FieldOps EF] (table : Array PhaseEntry) (eq11 : Array EF)
    (st : EF × EF × EF × EF × EF) (d : ℕ) : EF × EF × EF × EF × EF :=
  let w := eq11.getD d (0 : EF)
  let e := table.getD d default
  let o1 := st.1 + w * fieldOfNat e.op
  let o2 := st.2.1 + w * fieldOfNat e.p0.toNat
  let o3 := st.2.2.1 + w * fieldOfNat e.p1.toNat
  let o4 := st.2.2.2.1 + w * fieldOfNat e.p2.toNat
  let seqNxt := d + 1
  let dnxt :=
    if e.nxt != seqNxt then
      let delta := (Goldilocks.ofNat e.nxt).sub (Goldilocks.ofNat seqNxt)
      st.2.2.2.2 + w * fieldOfNat delta.toNat
    else st.2.2.2.2
  (o1, o2, o3, o4, dnxt)

private theorem phaseProg_eq11_eq {EF : Type} [FieldOps EF]
    (xHi : Array EF) (len nBits : ℕ) (eq0 : Array EF) :
    (Id.run do
      let mut eq := eq0
      let mut curLen := 1
      for bit in [0:nBits] do
        let r := xHi.getD bit (0 : EF)
        let omr := (1 : EF) - r
        let stride := 1 <<< bit
        let nextLen := min (curLen + stride) len
        for rev in [0:curLen] do
          let i := curLen - 1 - rev
          let v := eq.getD i (0 : EF)
          let hi := i + stride
          if hi < nextLen then
            let vr := v * r
            eq := eq.set! hi vr
            eq := eq.set! i (v - vr)
          else
            eq := eq.set! i (v * omr)
        curLen := nextLen
      return eq) =
    ((List.range' 0 nBits).foldl (phaseProgOuterFn xHi len) (eq0, 1)).1 := by
  dsimp only
  rw [range_forIn_id_yield nBits _ _ (phaseProgOuterFn xHi len) (fun bit ⟨eq, curLen⟩ => by
    dsimp only [phaseProgOuterFn]
    rw [range_forIn_id_yield curLen _ _
      (phaseProgInnerFn xHi bit curLen (min (curLen + (1 <<< bit)) len))
      (fun rev eqAcc => by dsimp only [phaseProgInnerFn]; split_ifs <;> rfl)]
    simp only [pure_bind])]
  simp only [pure_bind, Id.run_pure]

private theorem phaseProg_acc_eq {EF : Type} [FieldOps EF]
    (xHi : Array EF) (table : Array PhaseEntry) (eq11 : Array EF) (len nBits : ℕ) :
    (Id.run do
      let mut stLin : EF := 0
      for bit in [0:nBits] do
        let r := xHi.getD bit (0 : EF)
        stLin := stLin + r * fieldOfNat (1 <<< bit)
      let mut o1 : EF := 0
      let mut o2 : EF := 0
      let mut o3 : EF := 0
      let mut o4 : EF := 0
      let mut dnxt : EF := 0
      for d in [0:len] do
        let w := eq11.getD d (0 : EF)
        let e := table.getD d default
        o1 := o1 + w * fieldOfNat e.op
        o2 := o2 + w * fieldOfNat e.p0.toNat
        o3 := o3 + w * fieldOfNat e.p1.toNat
        o4 := o4 + w * fieldOfNat e.p2.toNat
        let seqNxt := d + 1
        if e.nxt != seqNxt then
          let delta := (Goldilocks.ofNat e.nxt).sub (Goldilocks.ofNat seqNxt)
          dnxt := dnxt + w * fieldOfNat delta.toNat
      return (stLin, o1, o2, o3, o4, stLin + (1 : EF) + dnxt)) =
    let stLinVal := (List.range' 0 nBits).foldl (phaseProgStLinStep xHi) (0 : EF)
    let accVal := (List.range' 0 len).foldl (phaseProgAccStep table eq11) ((0 : EF), 0, 0, 0, 0)
    (stLinVal, accVal.1, accVal.2.1, accVal.2.2.1, accVal.2.2.2.1,
     stLinVal + (1 : EF) + accVal.2.2.2.2) := by
  dsimp only
  rw [range_forIn_id_yield nBits (step := phaseProgStLinStep xHi)]
  · simp only [pure_bind]
    rw [range_forIn_id_yield len (step := phaseProgAccStep table eq11)]
    · simp only [pure_bind, Id.run_pure]
    · intro d st; dsimp only [phaseProgAccStep]; split_ifs <;> rfl
  · intro _ _; rfl

private theorem phaseProgLutTuple_eq_foldl {EF : Type} [FieldOps EF]
    (xHi : Array EF) (table : Array PhaseEntry) :
    ∃ eq11 : Array EF,
      eq11 = ((List.range' 0 11).foldl (phaseProgOuterFn xHi (min table.size phaseLutSize))
        (Array.replicate phaseLutSize (1 : EF), 1)).1 ∧
      phaseProgLutTuple xHi table =
        let stLinVal := (List.range' 0 11).foldl (phaseProgStLinStep xHi) (0 : EF)
        let accVal := (List.range' 0 (min table.size phaseLutSize)).foldl (phaseProgAccStep table eq11) ((0 : EF), 0, 0, 0, 0)
        (stLinVal, accVal.1, accVal.2.1, accVal.2.2.1, accVal.2.2.2.1,
         stLinVal + (1 : EF) + accVal.2.2.2.2) := by
  refine ⟨((List.range' 0 11).foldl (phaseProgOuterFn xHi (min table.size phaseLutSize))
    (Array.replicate phaseLutSize (1 : EF), 1)).1, rfl, ?_⟩
  unfold phaseProgLutTuple
  exact (phaseProg_acc_eq xHi table _ (min table.size phaseLutSize) 11).trans
    (congrArg (fun eq11 =>
      let stLinVal := (List.range' 0 11).foldl (phaseProgStLinStep xHi) (0 : EF)
      let accVal := (List.range' 0 (min table.size phaseLutSize)).foldl (phaseProgAccStep table eq11) ((0 : EF), 0, 0, 0, 0)
      (stLinVal, accVal.1, accVal.2.1, accVal.2.2.1, accVal.2.2.2.1,
       stLinVal + (1 : EF) + accVal.2.2.2.2))
      (phaseProg_eq11_eq xHi (min table.size phaseLutSize) 11 (Array.replicate phaseLutSize (1 : EF))))

private theorem phaseProg_eq11_model (xHi : Array GoldilocksExt5) (len nBits : ℕ)
    (hn : nBits ≤ 11) (hpos : 0 < nBits) (h2n : len ≤ 2 ^ nBits)
    (hlenLe : len ≤ phaseLutSize) (eq0 : Array GoldilocksExt5)
    (hsz0 : eq0.size = phaseLutSize) (h0eq : (eq0.getD 0 0).toModel = 1) :
    ∀ d < len,
      ((((List.range' 0 nBits).foldl (phaseProgOuterFn xHi len) (eq0, 1)).1).getD d 0).toModel =
      eqProdM (xHi.map GoldilocksExt5.toModel) nBits d := by
  let xM := xHi.map GoldilocksExt5.toModel
  have hinnerInv : ∀ (bit curLen : ℕ) (eq : Array GoldilocksExt5),
      bit < 11 →
      curLen = (if bit = 0 then 1 else min (2 ^ bit) len) →
      eq.size = phaseLutSize →
      (∀ d < curLen, (eq.getD d 0).toModel = eqProdM xM bit d) →
      let nextLen := min (curLen + (1 <<< bit)) len
      let eq' := (List.range' 0 curLen).foldl (phaseProgInnerFn xHi bit curLen nextLen) eq
      eq'.size = phaseLutSize ∧
      nextLen = min (2 ^ (bit + 1)) len ∧
      ∀ d < nextLen, (eq'.getD d 0).toModel = eqProdM xM (bit + 1) d := by
    intro bit curLen eq hbit hcurEq hsz hinv
    have hstride : (1 <<< bit : ℕ) = 2 ^ bit := by simp [Nat.shiftLeft_eq]
    have hcurLe : curLen ≤ 2 ^ bit := by
      rw [hcurEq]; split_ifs
      · subst_vars; simp
      · exact Nat.min_le_left _ _
    have hcurLeLut : curLen ≤ phaseLutSize := by
      have hpow : 2 ^ bit ≤ phaseLutSize := by
        have h10 : 2 ^ bit ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
        unfold phaseLutSize; omega
      exact le_trans hcurLe hpow
    have hnextEq : min (curLen + (1 <<< bit)) len = min (2 ^ (bit + 1)) len := by
      rw [hstride, hcurEq]
      split_ifs with hb0
      · subst hb0; simp
      · by_cases hlt : 2 ^ bit ≤ len
        · rw [Nat.min_eq_left hlt, show 2 ^ bit + 2 ^ bit = 2 ^ (bit + 1) by ring]
        · have hgt : len ≤ 2 ^ bit := by omega
          rw [Nat.min_eq_right hgt, Nat.min_eq_right (Nat.le_add_right _ _),
              Nat.min_eq_right (le_trans hgt (Nat.pow_le_pow_right (by decide) (Nat.le_succ bit)))]
    let nextLen := min (curLen + (1 <<< bit)) len
    have hnextLeLut : nextLen ≤ phaseLutSize := le_trans (Nat.min_le_right _ _) hlenLe
    have hstepInv : ∀ (k : ℕ), k ≤ curLen →
        let eqK := (List.range' 0 k).foldl (phaseProgInnerFn xHi bit curLen nextLen) eq
        eqK.size = phaseLutSize ∧
        (∀ d < curLen - k, (eqK.getD d 0).toModel = eqProdM xM bit d) ∧
        (∀ d, curLen - k ≤ d → d < curLen → (eqK.getD d 0).toModel = eqProdM xM (bit + 1) d) ∧
        (∀ d, curLen - k + 2 ^ bit ≤ d → d < nextLen → (eqK.getD d 0).toModel = eqProdM xM (bit + 1) d) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨hsz, fun d hd => hinv d (by omega), fun d h1 h2 => by omega, fun d h1 h2 => ?_⟩
        have : nextLen ≤ curLen + 2 ^ bit := by
          dsimp only [nextLen]; rw [← hstride]; exact Nat.min_le_left _ _
        omega
      | succ k ih =>
        intro hk
        obtain ⟨hszK, hpre, hlo, hhi⟩ := ih (by omega)
        have hrng : List.range' 0 (k + 1) = List.range' 0 k ++ [k] := by
          rw [List.range'_concat]; simp
        set eqK := (List.range' 0 k).foldl (phaseProgInnerFn xHi bit curLen nextLen) eq
        have heqStep : (List.range' 0 (k + 1)).foldl (phaseProgInnerFn xHi bit curLen nextLen) eq =
            phaseProgInnerFn xHi bit curLen nextLen eqK k := by
          rw [hrng, List.foldl_append]; rfl
        rw [heqStep]
        set i := curLen - 1 - k
        set hi := i + (1 <<< bit)
        have hi_lt : i < curLen - k := by omega
        have hi_eq : i = curLen - (k + 1) := by omega
        have hi_lut : i < phaseLutSize := lt_of_lt_of_le (by omega) hcurLeLut
        have hhi_eq : hi = i + 2 ^ bit := by dsimp only [hi]; rw [hstride]
        have hhi_gt : i < hi := by
          have : 0 < 2 ^ bit := Nat.pos_of_ne_zero (by positivity)
          omega
        have hhi_ge : curLen ≤ hi := by omega
        have hv_eq : (eqK.getD i 0).toModel = eqProdM xM bit i := hpre i hi_lt
        have hbit_i : (i >>> bit) % 2 = 0 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : i < 2 ^ bit)]
        have hbit_hi : (hi >>> bit) % 2 = 1 := by
          rw [hhi_eq, Nat.shiftRight_eq_div_pow]
          have hdiv : (i + 2 ^ bit) / 2 ^ bit = 1 := by
            have hpos : 0 < 2 ^ bit := Nat.pos_of_ne_zero (by positivity)
            rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt (by omega : i < 2 ^ bit)]
          rw [hdiv]
        have hhi_mod : hi % 2 ^ bit = i := by
          rw [hhi_eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i < 2 ^ bit)]
        have hxm_bit : (xHi.getD bit 0).toModel = xM.getD bit 0 :=
          ext5ToModelHom.map_array_getD_zero xHi bit
        have heqI : ((eqK.getD i 0) - (eqK.getD i 0) * xHi.getD bit 0).toModel =
            eqProdM xM (bit + 1) i := by
          rw [GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_mul, hv_eq, hxm_bit, eqProdM]
          simp only [hbit_i, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          ring
        have heqI2 : ((eqK.getD i 0) * ((1 : GoldilocksExt5) - xHi.getD bit 0)).toModel =
            eqProdM xM (bit + 1) i := by
          rw [GoldilocksExt5.toModel_mul, GoldilocksExt5.toModel_sub, GoldilocksExt5.toModel_one, hv_eq, hxm_bit, eqProdM]
          simp only [hbit_i, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        have heqHi : ((eqK.getD i 0) * xHi.getD bit 0).toModel = eqProdM xM (bit + 1) hi := by
          rw [GoldilocksExt5.toModel_mul, hv_eq, hxm_bit, eqProdM]
          rw [← eqProdM_mod xM bit hi, hhi_mod]
          simp only [hbit_hi, beq_self_eq_true, ↓reduceIte]
        unfold phaseProgInnerFn
        dsimp only
        split_ifs with hlt
        · have hhi_lut : hi < phaseLutSize := lt_of_lt_of_le hlt hnextLeLut
          have hsz1 : (eqK.set! hi ((eqK.getD i 0) * xHi.getD bit 0)).size = phaseLutSize := by
            rw [Array.size_set!, hszK]
          refine ⟨by rw [Array.size_set!, hsz1], ?_, ?_, ?_⟩
          · intro d hd
            rw [array_setBang_getD_ne _ _ _ _ (by omega), array_setBang_getD_ne _ _ _ _ (by omega)]
            exact hpre d (by omega)
          · intro d h1 h2
            by_cases hdi : d = i
            · subst hdi
              rw [array_setBang_getD_eq _ _ _ (by rw [hsz1]; exact hi_lut)]
              exact heqI
            · rw [array_setBang_getD_ne _ _ _ _ hdi, array_setBang_getD_ne _ _ _ _ (by omega)]
              exact hlo d (by omega) h2
          · intro d h1 h2
            by_cases hdhi : d = hi
            · subst hdhi
              rw [array_setBang_getD_ne _ _ _ _ (by omega), array_setBang_getD_eq _ _ _ (by rw [hszK]; exact hhi_lut)]
              exact heqHi
            · rw [array_setBang_getD_ne _ _ _ _ (by omega), array_setBang_getD_ne _ _ _ _ hdhi]
              exact hhi d (by omega) h2
        · refine ⟨by rw [Array.size_set!, hszK], ?_, ?_, ?_⟩
          · intro d hd
            rw [array_setBang_getD_ne _ _ _ _ (by omega)]
            exact hpre d (by omega)
          · intro d h1 h2
            by_cases hdi : d = i
            · subst hdi
              rw [array_setBang_getD_eq _ _ _ (by rw [hszK]; exact hi_lut)]
              exact heqI2
            · rw [array_setBang_getD_ne _ _ _ _ hdi]
              exact hlo d (by omega) h2
          · intro d h1 h2
            have hlt' : nextLen ≤ i + 2 ^ bit := by omega
            omega
    obtain ⟨hszF, _, hloF, hhiF⟩ := hstepInv curLen le_rfl
    refine ⟨hszF, hnextEq, fun d hd => ?_⟩
    by_cases hdc : d < curLen
    · exact hloF d (by omega) hdc
    · by_cases hge : 2 ^ bit ≤ d
      · exact hhiF d (by omega) hd
      · exfalso
        rw [hcurEq] at hdc
        split_ifs at hdc with hb0
        · subst hb0; omega
        · have hle : len ≤ curLen := by
            rw [hcurEq, ite_eq_right_iff.mpr (fun h => absurd h hb0)]
            by_cases h2 : 2 ^ bit ≤ len
            · omega
            · rw [Nat.min_eq_right (by omega)]
          have : nextLen ≤ len := Nat.min_le_right _ _
          omega
  have houter : ∀ k ≤ 11,
      let st := (List.range' 0 k).foldl (phaseProgOuterFn xHi len) (eq0, 1)
      st.1.size = phaseLutSize ∧
      st.2 = (if k = 0 then 1 else min (2 ^ k) len) ∧
      ∀ d < st.2, (st.1.getD d 0).toModel = eqProdM xM k d := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hsz0, rfl, fun d hd => ?_⟩
      simp only [List.range', List.foldl_nil] at hd ⊢
      have hd0 : d = 0 := by omega
      subst hd0
      rw [h0eq, eqProdM]
    | succ k ih =>
      intro hk
      obtain ⟨hszK, hlenK, hinvK⟩ := ih (by omega)
      have hrng : List.range' 0 (k + 1) = List.range' 0 k ++ [k] := by
        rw [List.range'_concat]; simp
      set stK := (List.range' 0 k).foldl (phaseProgOuterFn xHi len) (eq0, 1)
      have hst : (List.range' 0 (k + 1)).foldl (phaseProgOuterFn xHi len) (eq0, 1) =
          phaseProgOuterFn xHi len stK k := by
        rw [hrng, List.foldl_append]; rfl
      rw [hst]
      obtain ⟨hszN, hnextEq, hinvN⟩ := hinnerInv k stK.2 stK.1 (by omega) hlenK hszK hinvK
      exact ⟨hszN, hnextEq, hinvN⟩
  intro d hd
  obtain ⟨_, hlenN, heqN⟩ := houter nBits hn
  have hlenN' : ((List.range' 0 nBits).foldl (phaseProgOuterFn xHi len) (eq0, 1)).2 = len := by
    rw [hlenN]
    simp only [Nat.ne_of_gt hpos, ↓reduceIte]
    exact Nat.min_eq_right h2n
  rw [hlenN'] at heqN
  exact heqN d hd

private theorem tuple6_congr {α : Type} {r : α × α × α × α × α × α} {a b c d e f : α}
    (h : r = (a, b, c, d, e, f)) :
    r.1 = a ∧ r.2.1 = b ∧ r.2.2.1 = c ∧ r.2.2.2.1 = d ∧ r.2.2.2.2.1 = e ∧ r.2.2.2.2.2 = f := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem phaseProg_acc_model (xHi : Array GoldilocksExt5) (table : Array PhaseEntry)
    (eq11 : Array GoldilocksExt5) (nBits : ℕ)
    (heq11At : ∀ d < min table.size phaseLutSize,
      (eq11.getD d 0).toModel = eqProdM (xHi.map GoldilocksExt5.toModel) nBits d) :
    ((List.range' 0 nBits).foldl (phaseProgStLinStep xHi) (0 : GoldilocksExt5)).toModel =
      (List.range nBits).foldl (fun acc bit => acc + (xHi.map GoldilocksExt5.toModel).getD bit 0 * (2 ^ bit : Fp5Model)) 0 ∧
    ((List.range' 0 (min table.size phaseLutSize)).foldl (phaseProgAccStep table eq11) ((0 : GoldilocksExt5), 0, 0, 0, 0)).1.toModel =
      (List.range (min table.size phaseLutSize)).foldl (fun acc d => acc + eqProdM (xHi.map GoldilocksExt5.toModel) nBits d * ((table.getD d default).op : Fp5Model)) 0 ∧
    ((List.range' 0 (min table.size phaseLutSize)).foldl (phaseProgAccStep table eq11) ((0 : GoldilocksExt5), 0, 0, 0, 0)).2.1.toModel =
      (List.range (min table.size phaseLutSize)).foldl (fun acc d => acc + eqProdM (xHi.map GoldilocksExt5.toModel) nBits d * ((table.getD d default).p0.toNat : Fp5Model)) 0 ∧
    ((List.range' 0 (min table.size phaseLutSize)).foldl (phaseProgAccStep table eq11) ((0 : GoldilocksExt5), 0, 0, 0, 0)).2.2.1.toModel =
      (List.range (min table.size phaseLutSize)).foldl (fun acc d => acc + eqProdM (xHi.map GoldilocksExt5.toModel) nBits d * ((table.getD d default).p1.toNat : Fp5Model)) 0 ∧
    ((List.range' 0 (min table.size phaseLutSize)).foldl (phaseProgAccStep table eq11) ((0 : GoldilocksExt5), 0, 0, 0, 0)).2.2.2.1.toModel =
      (List.range (min table.size phaseLutSize)).foldl (fun acc d => acc + eqProdM (xHi.map GoldilocksExt5.toModel) nBits d * ((table.getD d default).p2.toNat : Fp5Model)) 0 ∧
    (((List.range' 0 nBits).foldl (phaseProgStLinStep xHi) (0 : GoldilocksExt5)) + (1 : GoldilocksExt5) +
      ((List.range' 0 (min table.size phaseLutSize)).foldl (phaseProgAccStep table eq11) ((0 : GoldilocksExt5), 0, 0, 0, 0)).2.2.2.2).toModel =
      (List.range nBits).foldl (fun acc bit => acc + (xHi.map GoldilocksExt5.toModel).getD bit 0 * (2 ^ bit : Fp5Model)) 0 + 1 +
      (List.range (min table.size phaseLutSize)).foldl (fun acc d =>
        let e := table.getD d default
        let seqNxt := d + 1
        if e.nxt != seqNxt then
          let delta := (Goldilocks.ofNat e.nxt).sub (Goldilocks.ofNat seqNxt)
          acc + eqProdM (xHi.map GoldilocksExt5.toModel) nBits d * (delta.toNat : Fp5Model)
        else acc) 0 := by
  let xM := xHi.map GoldilocksExt5.toModel
  let len := min table.size phaseLutSize
  have hfieldNat : ∀ k : ℕ, (fieldOfNat (F := GoldilocksExt5) k).toModel = (k : Fp5Model) := by
    intro k
    have h1 := ext5ToModelHom.map_fieldOfNat k
    change (fieldOfNat (F := GoldilocksExt5) k).toModel = fieldOfNat (F := Fp5Model) k at h1
    rw [h1]
    have hbits : ∀ (bits m : ℕ), m < 2 ^ bits → fieldOfNatBits (F := Fp5Model) bits m = (m : Fp5Model) := by
      intro bits
      induction bits with
      | zero =>
        intro m hm
        have : m = 0 := by omega
        subst this
        change (0 : Fp5Model) = (0 : ℕ)
        simp
      | succ bits ih =>
        intro m hm
        unfold fieldOfNatBits
        dsimp only
        have hlt : m / 2 < 2 ^ bits := by
          have : 2 ^ (bits + 1) = 2 * 2 ^ bits := by ring
          omega
        rw [ih (m / 2) hlt]
        split_ifs with hev
        · have hm2 : m = m / 2 + m / 2 := by omega
          conv_rhs => rw [hm2]
          push_cast; rfl
        · have hm2 : m = m / 2 + m / 2 + 1 := by omega
          conv_rhs => rw [hm2]
          push_cast; rfl
    apply hbits
    by_cases hk : k = 0
    · subst hk; simp
    · rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have hrN : List.range' 0 nBits = List.range nBits := List.range_eq_range'.symm
  have hrLen : List.range' 0 (min table.size phaseLutSize) = List.range (min table.size phaseLutSize) :=
    List.range_eq_range'.symm
  rw [hrN, hrLen]
  have hstLin : ((List.range nBits).foldl (phaseProgStLinStep xHi) 0).toModel =
      (List.range nBits).foldl (fun acc bit => acc + xM.getD bit 0 * (2 ^ bit : Fp5Model)) 0 := by
    have hgo : ∀ (l : List ℕ) (acc : GoldilocksExt5),
        (l.foldl (phaseProgStLinStep xHi) acc).toModel =
        l.foldl (fun a bit => a + xM.getD bit 0 * (2 ^ bit : Fp5Model)) acc.toModel := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons bit rest ih =>
        intro acc
        simp only [List.foldl_cons, ih, phaseProgStLinStep, GoldilocksExt5.toModel_add,
          GoldilocksExt5.toModel_mul, hfieldNat]
        have hgetM : (xHi.getD bit 0).toModel = xM.getD bit 0 :=
          ext5ToModelHom.map_array_getD_zero xHi bit
        have hs : (1 <<< bit : ℕ) = 2 ^ bit := by rw [Nat.shiftLeft_eq, one_mul]
        simp only [hgetM, hs, Nat.cast_pow, Nat.cast_ofNat]
    have h0 := hgo (List.range nBits) 0
    rw [GoldilocksExt5.toModel_zero] at h0
    exact h0
  have haccFold : ∀ (l : List ℕ) (hl : ∀ d ∈ l, d < len)
      (st : GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5),
      let r := l.foldl (phaseProgAccStep table eq11) st
      r.1.toModel = l.foldl (fun a d => a + eqProdM xM nBits d * ((table.getD d default).op : Fp5Model)) st.1.toModel ∧
      r.2.1.toModel = l.foldl (fun a d => a + eqProdM xM nBits d * ((table.getD d default).p0.toNat : Fp5Model)) st.2.1.toModel ∧
      r.2.2.1.toModel = l.foldl (fun a d => a + eqProdM xM nBits d * ((table.getD d default).p1.toNat : Fp5Model)) st.2.2.1.toModel ∧
      r.2.2.2.1.toModel = l.foldl (fun a d => a + eqProdM xM nBits d * ((table.getD d default).p2.toNat : Fp5Model)) st.2.2.2.1.toModel ∧
      r.2.2.2.2.toModel = l.foldl (fun a d =>
        let e := table.getD d default
        let seqNxt := d + 1
        if e.nxt != seqNxt then
          let delta := (Goldilocks.ofNat e.nxt).sub (Goldilocks.ofNat seqNxt)
          a + eqProdM xM nBits d * (delta.toNat : Fp5Model)
        else a) st.2.2.2.2.toModel := by
    intro l
    induction l with
    | nil => intro _ st; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons d rest ih =>
      intro hl st
      have hd : d < len := hl d (List.mem_cons_self ..)
      have hrest : ∀ x ∈ rest, x < len := fun x hx => hl x (List.mem_cons_of_mem d hx)
      have hih := ih hrest (phaseProgAccStep table eq11 st d)
      simp only [List.foldl_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hih.1]; dsimp only [phaseProgAccStep]
        rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, heq11At d hd, hfieldNat]
      · rw [hih.2.1]; dsimp only [phaseProgAccStep]
        rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, heq11At d hd, hfieldNat]
      · rw [hih.2.2.1]; dsimp only [phaseProgAccStep]
        rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, heq11At d hd, hfieldNat]
      · rw [hih.2.2.2.1]; dsimp only [phaseProgAccStep]
        rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, heq11At d hd, hfieldNat]
      · rw [hih.2.2.2.2]; dsimp only [phaseProgAccStep]
        split_ifs
        · rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_mul, heq11At d hd, hfieldNat]
        · rfl
  have haccLoop := haccFold (List.range len) (fun d hd => List.mem_range.mp hd) (0, 0, 0, 0, 0)
  refine ⟨hstLin, ?_, ?_, ?_, ?_, ?_⟩
  · rw [haccLoop.1, GoldilocksExt5.toModel_zero]
  · rw [haccLoop.2.1, GoldilocksExt5.toModel_zero]
  · rw [haccLoop.2.2.1, GoldilocksExt5.toModel_zero]
  · rw [haccLoop.2.2.2.1, GoldilocksExt5.toModel_zero]
  · rw [GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_add, GoldilocksExt5.toModel_one,
        hstLin, haccLoop.2.2.2.2, GoldilocksExt5.toModel_zero]

/-- **Exact Closed-Form Model Formula for `phaseProgLutTuple`:**
For ANY `xHi : Array GoldilocksExt5` and `table : Array PhaseEntry`, `phaseProgLutTuple xHi table`
evaluates the exact 11-bit multilinear extension over `d < min table.size 2048`! -/
theorem phaseProgLutTuple_toModel (xHi : Array GoldilocksExt5) (table : Array PhaseEntry) :
    let xM := xHi.map GoldilocksExt5.toModel
    let len := min table.size phaseLutSize
    let stLinM : Fp5Model :=
      (List.range 11).foldl (fun acc bit => acc + xM.getD bit 0 * (2 ^ bit : Fp5Model)) 0
    let o1M : Fp5Model :=
      (List.range len).foldl (fun acc d =>
        acc + eqProdM xM 11 d * ((table.getD d default).op : Fp5Model)) 0
    let o2M : Fp5Model :=
      (List.range len).foldl (fun acc d =>
        acc + eqProdM xM 11 d * ((table.getD d default).p0.toNat : Fp5Model)) 0
    let o3M : Fp5Model :=
      (List.range len).foldl (fun acc d =>
        acc + eqProdM xM 11 d * ((table.getD d default).p1.toNat : Fp5Model)) 0
    let o4M : Fp5Model :=
      (List.range len).foldl (fun acc d =>
        acc + eqProdM xM 11 d * ((table.getD d default).p2.toNat : Fp5Model)) 0
    let dnxtM : Fp5Model :=
      (List.range len).foldl (fun acc d =>
        let e := table.getD d default
        let seqNxt := d + 1
        if e.nxt != seqNxt then
          let delta := (Goldilocks.ofNat e.nxt).sub (Goldilocks.ofNat seqNxt)
          acc + eqProdM xM 11 d * (delta.toNat : Fp5Model)
        else acc) 0
    let res := phaseProgLutTuple xHi table
    res.1.toModel = stLinM ∧
    res.2.1.toModel = o1M ∧
    res.2.2.1.toModel = o2M ∧
    res.2.2.2.1.toModel = o3M ∧
    res.2.2.2.2.1.toModel = o4M ∧
    res.2.2.2.2.2.toModel = stLinM + 1 + dnxtM := by
  obtain ⟨eq11, heq11Def, htupleEq⟩ := phaseProgLutTuple_eq_foldl xHi table
  have heq11At : ∀ d < min table.size phaseLutSize,
      (eq11.getD d 0).toModel = eqProdM (xHi.map GoldilocksExt5.toModel) 11 d := by
    intro d hd
    rw [heq11Def]
    exact phaseProg_eq11_model xHi (min table.size phaseLutSize) 11 le_rfl (by decide)
      (le_trans (Nat.min_le_right _ _) (by decide : phaseLutSize ≤ 2 ^ 11))
      (Nat.min_le_right _ _) _ Array.size_replicate
      (by rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
          simp only [show 0 < phaseLutSize from by decide, ↓reduceIte, Option.getD_some]
          exact GoldilocksExt5.toModel_one) d hd
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := tuple6_congr htupleEq
  have hacc := phaseProg_acc_model xHi table eq11 11 heq11At
  exact ⟨by rw [hp1]; exact hacc.1,
         by rw [hp2]; exact hacc.2.1,
         by rw [hp3]; exact hacc.2.2.1,
         by rw [hp4]; exact hacc.2.2.2.1,
         by rw [hp5]; exact hacc.2.2.2.2.1,
         by rw [hp6]; exact hacc.2.2.2.2.2⟩

/-- `phaseProgLutTuple` has exact individual coordinate degree `HasDegE 1` in EVERY coordinate
(even though its total degree is 11!). -/
theorem phaseProgLutTuple_hasDegE_one {mHi : ℕ} (hx : XHiMultilinear xHi mHi)
    (table : Array PhaseEntry) :
    HasDegE 1 (fun x => (phaseProgLutTuple (xHi x) table).1) ∧
    HasDegE 1 (fun x => (phaseProgLutTuple (xHi x) table).2.1) ∧
    HasDegE 1 (fun x => (phaseProgLutTuple (xHi x) table).2.2.1) ∧
    HasDegE 1 (fun x => (phaseProgLutTuple (xHi x) table).2.2.2.1) ∧
    HasDegE 1 (fun x => (phaseProgLutTuple (xHi x) table).2.2.2.2.1) ∧
    HasDegE 1 (fun x => (phaseProgLutTuple (xHi x) table).2.2.2.2.2) := by
  have hfoldDeg : ∀ (l : List ℕ) (f : ℕ → (Fin n → Fp5Model) → Fp5Model)
      (init : (Fin n → Fp5Model) → Fp5Model),
      HasCoordDeg 1 init → (∀ k ∈ l, HasCoordDeg 1 (f k)) →
      HasCoordDeg 1 (fun x => l.foldl (fun acc k => acc + f k x) (init x)) := by
    intro l f
    induction l with
    | nil => intro init hinit _; exact hinit
    | cons k rest ih =>
      intro init hinit hf
      exact ih (fun x => init x + f k x) (hasCoordDeg_add_same hinit (hf k (List.mem_cons_self ..)))
        (fun j hj => hf j (List.mem_cons_of_mem k hj))
  have h0 : HasCoordDeg (n := n) 1 (fun _ => (0 : Fp5Model)) :=
    hasCoordDeg_mono (Nat.zero_le 1) (hasCoordDeg_const 0)
  have hst : HasCoordDeg 1 (fun x =>
      (List.range 11).foldl (fun acc bit =>
        acc + ((xHi x).map GoldilocksExt5.toModel).getD bit 0 * (2 ^ bit : Fp5Model)) 0) := by
    refine hfoldDeg (List.range 11) _ (fun _ => 0) h0 fun bit _ => ?_
    have hget : ∀ x, ((xHi x).map GoldilocksExt5.toModel).getD bit 0 = ((xHi x).getD bit 0).toModel :=
      fun x => (ext5ToModelHom.map_array_getD_zero (xHi x) bit).symm
    simp_rw [hget]
    simpa using hasCoordDeg_mul (hx.2 bit).2 (hasCoordDeg_const (2 ^ bit : Fp5Model))
  have heq : ∀ d : ℕ, HasCoordDeg 1 (fun x => eqProdM ((xHi x).map GoldilocksExt5.toModel) 11 d) :=
    fun d => (eqProdM_multilinearOnNat xHi hx 11 d).2
  have hmulC : ∀ (d : ℕ) (c : Fp5Model),
      HasCoordDeg 1 (fun x => eqProdM ((xHi x).map GoldilocksExt5.toModel) 11 d * c) :=
    fun d c => by simpa using hasCoordDeg_mul (heq d) (hasCoordDeg_const c)
  have htm := fun x => phaseProgLutTuple_toModel (xHi x) table
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold HasDegE; simp_rw [fun x => (htm x).1]; exact hst
  · unfold HasDegE; simp_rw [fun x => (htm x).2.1]
    exact hfoldDeg _ _ (fun _ => 0) h0 fun d _ => hmulC d _
  · unfold HasDegE; simp_rw [fun x => (htm x).2.2.1]
    exact hfoldDeg _ _ (fun _ => 0) h0 fun d _ => hmulC d _
  · unfold HasDegE; simp_rw [fun x => (htm x).2.2.2.1]
    exact hfoldDeg _ _ (fun _ => 0) h0 fun d _ => hmulC d _
  · unfold HasDegE; simp_rw [fun x => (htm x).2.2.2.2.1]
    exact hfoldDeg _ _ (fun _ => 0) h0 fun d _ => hmulC d _
  · unfold HasDegE; simp_rw [fun x => (htm x).2.2.2.2.2]
    have hdnxt : HasCoordDeg 1 (fun x =>
        (List.range (min table.size phaseLutSize)).foldl (fun acc d =>
          let e := table.getD d default
          let seqNxt := d + 1
          if e.nxt != seqNxt then
            let delta := (Goldilocks.ofNat e.nxt).sub (Goldilocks.ofNat seqNxt)
            acc + eqProdM ((xHi x).map GoldilocksExt5.toModel) 11 d * (delta.toNat : Fp5Model)
          else acc) 0) := by
      let term (d : ℕ) (x : Fin n → Fp5Model) : Fp5Model :=
        let e := table.getD d default
        let seqNxt := d + 1
        if e.nxt != seqNxt then
          let delta := (Goldilocks.ofNat e.nxt).sub (Goldilocks.ofNat seqNxt)
          eqProdM ((xHi x).map GoldilocksExt5.toModel) 11 d * (delta.toNat : Fp5Model)
        else 0
      have hrew : ∀ (l : List ℕ) (init : Fp5Model) (x : Fin n → Fp5Model),
          l.foldl (fun acc d =>
            let e := table.getD d default
            let seqNxt := d + 1
            if e.nxt != seqNxt then
              let delta := (Goldilocks.ofNat e.nxt).sub (Goldilocks.ofNat seqNxt)
              acc + eqProdM ((xHi x).map GoldilocksExt5.toModel) 11 d * (delta.toNat : Fp5Model)
            else acc) init =
          l.foldl (fun acc d => acc + term d x) init := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons d rest ih =>
          intro init x
          simp only [List.foldl_cons, term]
          split_ifs
          · exact ih _ x
          · rw [add_zero]; exact ih _ x
      simp_rw [hrew]
      refine hfoldDeg _ term (fun _ => 0) h0 fun d _ => ?_
      dsimp only [term]
      split_ifs
      · exact hmulC d _
      · exact h0
    exact hasCoordDeg_add_same
      (hasCoordDeg_add_same hst (hasCoordDeg_mono (Nat.zero_le 1) (hasCoordDeg_const 1))) hdnxt

end XHiVirtualTables

/-! ## 3. `mleEval` 16-Leaf Refinement, Mode Combiner, & All 17 + 19 Leaf Degree Proofs -/

private theorem foldEvalStep_toModel (arr : Array GoldilocksExt5) (α : GoldilocksExt5)
    {half : ℕ} (hsz : arr.size = 2 * half) (hpos : 0 < half) :
    ∃ next : Array GoldilocksExt5,
      foldEvalStep arr α = some next ∧
      next.size = half ∧
      ∀ i < half, (next[i]!).toModel =
        (1 - α.toModel) * (arr[2 * i]!).toModel + α.toModel * (arr[2 * i + 1]!).toModel := by
  have hcond : (arr.size == 0 || arr.size % 2 != 0) = false := by
    rw [hsz]; simp [show 2 * half ≠ 0 by omega]
  unfold foldEvalStep
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte, hsz, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  let stepFn (out : Array GoldilocksExt5) (i : ℕ) : Array GoldilocksExt5 :=
    out.push (foldPair α arr[2 * i]! arr[2 * i + 1]!)
  have hrun : (Id.run do
      let mut out := Array.mkEmpty half
      for i in [0:half] do
        let a := arr[2 * i]!
        let b := arr[2 * i + 1]!
        out := out.push (foldPair α a b)
      return out) = (List.range' 0 half).foldl stepFn (Array.mkEmpty half) :=
    id_range_forIn_eq_foldl 0 half (Array.mkEmpty half) stepFn
  rw [hrun]
  refine ⟨_, rfl, ?_⟩
  have hinv : ∀ k ≤ half,
      let out := (List.range' 0 k).foldl stepFn (Array.mkEmpty half)
      out.size = k ∧ ∀ i < k, (out[i]!).toModel =
        (1 - α.toModel) * (arr[2 * i]!).toModel + α.toModel * (arr[2 * i + 1]!).toModel := by
    intro k
    induction k with
    | zero => intro _; exact ⟨by simp, fun _ h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨hsk, hvk⟩ := ih (by omega)
      have hrng : List.range' 0 (k + 1) = List.range' 0 k ++ [k] := by
        rw [List.range'_concat]; simp
      set outK := (List.range' 0 k).foldl stepFn (Array.mkEmpty half)
      have hpush : (List.range' 0 (k + 1)).foldl stepFn (Array.mkEmpty half) = stepFn outK k := by
        rw [hrng, List.foldl_append]; rfl
      rw [hpush]
      refine ⟨by simp [stepFn, hsk], fun i hi => ?_⟩
      dsimp only [stepFn]
      by_cases hik : i = k
      · subst hik
        have hget : (outK.push (foldPair α arr[2 * i]! arr[2 * i + 1]!))[i]! =
            foldPair α arr[2 * i]! arr[2 * i + 1]! := by
          have hp := Array.getElem_push_eq (xs := outK) (x := foldPair α arr[2 * i]! arr[2 * i + 1]!)
          simp only [hsk] at hp
          rw [getElem!_pos _ _ (by simp [hsk])]
          exact hp
        rw [hget]
        unfold foldPair
        rw [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_mul,
            ext5_toModel_sub, ext5_toModel_one]
      · have hilt : i < k := by omega
        have hget : (outK.push (foldPair α arr[2 * k]! arr[2 * k + 1]!))[i]! = outK[i]! := by
          rw [getElem!_pos _ _ (by simp [hsk]; omega),
              Array.getElem_push_lt (by omega : i < outK.size),
              ← getElem!_pos outK i (by omega)]
        rw [hget]
        exact hvk i hilt
  exact hinv half le_rfl

/-- **Exact `mleEval` 16-Element Refinement (`mleEval_16_toModel`):**
For ANY 16-element `arr` and 4-element `rSlot`, executable `mleEval arr rSlot` succeeds and
equals `Multilinear.mleEval (fun b : Fin 4 → Bool => arr[natOfBits b]!.toModel) rSlotM`! -/
theorem mleEval_16_toModel (arr rSlot : Array GoldilocksExt5)
    (harr : arr.size = 16) (hr : rSlot.size = 4) :
    ∃ v : GoldilocksExt5,
      Cryptix.CertiWHIR.mleEval arr rSlot = some v ∧
      v.toModel = Multilinear.mleEval
        (fun b : Fin 4 → Bool => (arr[natOfBits b]!).toModel)
        (fun i : Fin 4 => (rSlot[i.val]!).toModel) := by
  have h1 := foldEvalStep_toModel arr rSlot[0]! (half := 8) harr (by decide)
  rcases h1 with ⟨a8, h8, hsz8, hv8⟩
  have h2 := foldEvalStep_toModel a8 rSlot[1]! (half := 4) hsz8 (by decide)
  rcases h2 with ⟨a4, h4, hsz4, hv4⟩
  have h3 := foldEvalStep_toModel a4 rSlot[2]! (half := 2) hsz4 (by decide)
  rcases h3 with ⟨a2, h2, hsz2, hv2⟩
  have h4' := foldEvalStep_toModel a2 rSlot[3]! (half := 1) hsz2 (by decide)
  rcases h4' with ⟨a1, h1', hsz1, hv1⟩
  have hlist : rSlot.toList = [rSlot[0]!, rSlot[1]!, rSlot[2]!, rSlot[3]!] := by
    have h0 : (0 : ℕ) < rSlot.size := by omega
    have h1 : (1 : ℕ) < rSlot.size := by omega
    have h2 : (2 : ℕ) < rSlot.size := by omega
    have h3 : (3 : ℕ) < rSlot.size := by omega
    refine List.ext_getElem (by simp [hr]) fun i hi _ => ?_
    have hi4 : i < 4 := by simpa [hr] using hi
    interval_cases i <;> simp [getElem!_pos, h0, h1, h2, h3]
  have hfe : Cryptix.CertiWHIR.mleEval arr rSlot = some a1[0]! := by
    unfold Cryptix.CertiWHIR.mleEval foldEvals
    have hcond : (arr.size != 2 ^ rSlot.size) = false := by simp [harr, hr]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (do
      let cur ← forIn (m := Option) rSlot arr (fun α cur =>
        match foldEvalStep cur α with
        | some next => pure (ForInStep.yield next)
        | none => failure)
      if cur.size == 1 then some cur[0]! else none) = some a1[0]!
    rw [← Array.forIn_toList, hlist]
    simp only [List.forIn_cons, List.forIn_nil, h8, h4, h2, h1', pure, bind, Option.bind,
      hsz1, beq_self_eq_true, ↓reduceIte]
  refine ⟨a1[0]!, hfe, ?_⟩
  -- Unfold `Multilinear.mleEval` over `Fin 4 → Bool` (`16` vertices) and verify term-by-term by `ring`!
  have hstep1 : ∀ (k : ℕ) (f : Fin (k + 1) → Bool → Fp5Model), True := fun _ _ => trivial
  -- Use `mleEval_foldFirst` 4 times cleanly!
  let r : Fin 4 → Fp5Model := fun i => (rSlot[i.val]!).toModel
  let f4 : (Fin 4 → Bool) → Fp5Model := fun b => (arr[natOfBits b]!).toModel
  let f3 : (Fin 3 → Bool) → Fp5Model := fun b => (a8[natOfBits b]!).toModel
  let f2 : (Fin 2 → Bool) → Fp5Model := fun b => (a4[natOfBits b]!).toModel
  let f1 : (Fin 1 → Bool) → Fp5Model := fun b => (a2[natOfBits b]!).toModel
  have hfold4 : Multilinear.mleEval f4 r = Multilinear.mleEval f3 (r ∘ Fin.succ) := by
    have hr0 : Fin.cons (r 0) (r ∘ Fin.succ) = r := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    conv_lhs => rw [← hr0]
    rw [← mleEval_foldFirst (r 0) f4 (r ∘ Fin.succ)]
    congr 1; funext b
    have hlt : natOfBits b < 8 := natOfBits_lt b
    have hb0 : natOfBits (Fin.cons false b) = 2 * natOfBits b := by
      rw [natOfBits_eq_sum, natOfBits_eq_sum, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, zero_add, Fin.cons_succ,
        Fin.val_succ, pow_succ', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have hb1 : natOfBits (Fin.cons true b) = 2 * natOfBits b + 1 := by
      rw [natOfBits_eq_sum, natOfBits_eq_sum, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, ↓reduceIte, Fin.val_zero, pow_zero, Fin.cons_succ,
        Fin.val_succ, pow_succ', Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    dsimp only [foldFirst, f4, f3, r]
    rw [hb0, hb1, hv8 _ hlt]
    rfl
  have hfold3 : Multilinear.mleEval f3 (r ∘ Fin.succ) = Multilinear.mleEval f2 ((r ∘ Fin.succ) ∘ Fin.succ) := by
    have hr1 : Fin.cons (r 1) ((r ∘ Fin.succ) ∘ Fin.succ) = r ∘ Fin.succ := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    conv_lhs => rw [← hr1]
    rw [← mleEval_foldFirst (r 1) f3 ((r ∘ Fin.succ) ∘ Fin.succ)]
    congr 1; funext b
    have hlt : natOfBits b < 4 := natOfBits_lt b
    have hb0 : natOfBits (Fin.cons false b) = 2 * natOfBits b := by
      rw [natOfBits_eq_sum, natOfBits_eq_sum, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, zero_add, Fin.cons_succ,
        Fin.val_succ, pow_succ', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    have hb1 : natOfBits (Fin.cons true b) = 2 * natOfBits b + 1 := by
      rw [natOfBits_eq_sum, natOfBits_eq_sum, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, ↓reduceIte, Fin.val_zero, pow_zero, Fin.cons_succ,
        Fin.val_succ, pow_succ', Finset.mul_sum]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    dsimp only [foldFirst, f3, f2, r]
    rw [hb0, hb1, hv4 _ hlt]
    rfl
  have hfold2 : Multilinear.mleEval f2 ((r ∘ Fin.succ) ∘ Fin.succ) =
      Multilinear.mleEval f1 (((r ∘ Fin.succ) ∘ Fin.succ) ∘ Fin.succ) := by
    have hr2 : Fin.cons (r 2) (((r ∘ Fin.succ) ∘ Fin.succ) ∘ Fin.succ) = (r ∘ Fin.succ) ∘ Fin.succ := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    conv_lhs => rw [← hr2]
    rw [← mleEval_foldFirst (r 2) f2 (((r ∘ Fin.succ) ∘ Fin.succ) ∘ Fin.succ)]
    congr 1; funext b
    have hlt : natOfBits b < 2 := natOfBits_lt b
    have hb0 : natOfBits (Fin.cons false b) = 2 * natOfBits b := by
      rw [natOfBits_eq_sum, natOfBits_eq_sum, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, zero_add, Fin.cons_succ,
        Fin.val_succ, pow_succ', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    have hb1 : natOfBits (Fin.cons true b) = 2 * natOfBits b + 1 := by
      rw [natOfBits_eq_sum, natOfBits_eq_sum, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, ↓reduceIte, Fin.val_zero, pow_zero, Fin.cons_succ,
        Fin.val_succ, pow_succ', Finset.mul_sum]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    dsimp only [foldFirst, f2, f1, r]
    rw [hb0, hb1, hv2 _ hlt]
    rfl
  have hfold1 : Multilinear.mleEval f1 (((r ∘ Fin.succ) ∘ Fin.succ) ∘ Fin.succ) = (a1[0]!).toModel := by
    have hv := hv1 0 (by decide)
    rw [hv]
    unfold Multilinear.mleEval Multilinear.eqPoly
    have hsum1 : ∀ (g : (Fin 1 → Bool) → Fp5Model),
        (∑ b : Fin 1 → Bool, g b) = g (fun _ => false) + g (fun _ => true) := fun g => by
      let e : Bool ≃ (Fin 1 → Bool) :=
        { toFun := fun c _ => c
          invFun := fun b => b 0
          left_inv := fun _ => rfl
          right_inv := fun b => funext fun i => by fin_cases i; rfl }
      rw [← Equiv.sum_comp e, Fintype.sum_bool, add_comm]
      rfl
    rw [hsum1]
    simp only [Fin.prod_univ_one, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl,
      bitF, Bool.false_eq_true, ↓reduceIte, f1, r, mul_zero, zero_add]
    have hn0 : natOfBits (fun _ : Fin 1 => false) = 0 := by rw [natOfBits_eq_sum]; simp
    have hn1 : natOfBits (fun _ : Fin 1 => true) = 1 := by rw [natOfBits_eq_sum]; simp
    have hv3 : (3 : Fin 4).val = 3 := rfl
    rw [hn0, hn1, hv3]
    ring
  exact (hfold4.trans (hfold3.trans (hfold2.trans hfold1))).symm

/-- Shared 16-leaf mode combiner loop extracted from `evalCore16LogupLeaves` & `evalWhirVer16LogupLeaves`. -/
def modes16EvalLoop (modes : Array (GoldilocksExt5 × Array (GoldilocksExt5 × GoldilocksExt5)))
    (rSlot : Array GoldilocksExt5) : Option (GoldilocksExt5 × GoldilocksExt5) := do
  let mut nums := Array.mkEmpty 16
  let mut dens := Array.mkEmpty 16
  for j in [0:16] do
    let mut accN := GoldilocksExt5.zero
    let mut accD := GoldilocksExt5.zero
    for (sel, arr) in modes do
      let (nj, dj) := arr[j]!
      accN := accN.add (sel.mul nj)
      accD := accD.add (sel.mul dj)
    nums := nums.push accN
    dens := dens.push accD
  let nVal ← Cryptix.CertiWHIR.mleEval nums rSlot
  let dVal ← Cryptix.CertiWHIR.mleEval dens rSlot
  some (nVal, dVal)

/-- Exact model formula for `modes16EvalLoop`: always returns `some (nVal, dVal)` whenever
`rSlot.size = 4`, evaluating the exact 16-leaf multilinear extension of the mode-weighted sums! -/
theorem modes16EvalLoop_eq
    (modes : Array (GoldilocksExt5 × Array (GoldilocksExt5 × GoldilocksExt5)))
    (rSlot : Array GoldilocksExt5) (hr : rSlot.size = 4) :
    ∃ nVal dVal : GoldilocksExt5,
      modes16EvalLoop modes rSlot = some (nVal, dVal) ∧
      nVal.toModel = Multilinear.mleEval
        (fun b : Fin 4 → Bool =>
          (modes.toList.map fun p => p.1.toModel * (p.2[natOfBits b]!.1.toModel)).sum)
        (fun i : Fin 4 => (rSlot[i.val]!).toModel) ∧
      dVal.toModel = Multilinear.mleEval
        (fun b : Fin 4 → Bool =>
          (modes.toList.map fun p => p.1.toModel * (p.2[natOfBits b]!.2.toModel)).sum)
        (fun i : Fin 4 => (rSlot[i.val]!).toModel) := by
  let innerStep (j : ℕ) (acc : GoldilocksExt5 × GoldilocksExt5)
      (m : GoldilocksExt5 × Array (GoldilocksExt5 × GoldilocksExt5)) :
      GoldilocksExt5 × GoldilocksExt5 :=
    (acc.1.add (m.1.mul (m.2[j]!.1)), acc.2.add (m.1.mul (m.2[j]!.2)))
  let outerStep (st : Array GoldilocksExt5 × Array GoldilocksExt5) (j : ℕ) :
      Array GoldilocksExt5 × Array GoldilocksExt5 :=
    let res := modes.toList.foldl (innerStep j) (GoldilocksExt5.zero, GoldilocksExt5.zero)
    (st.1.push res.1, st.2.push res.2)
  have hinnerFold : ∀ (j : ℕ) (l : List (GoldilocksExt5 × Array (GoldilocksExt5 × GoldilocksExt5)))
      (acc : GoldilocksExt5 × GoldilocksExt5),
      let r := l.foldl (innerStep j) acc
      r.1.toModel = acc.1.toModel + (l.map fun p => p.1.toModel * (p.2[j]!.1.toModel)).sum ∧
      r.2.toModel = acc.2.toModel + (l.map fun p => p.1.toModel * (p.2[j]!.2.toModel)).sum := by
    intro j l
    induction l with
    | nil => intro acc; simp
    | cons p rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      obtain ⟨h1, h2⟩ := ih (innerStep j acc p)
      dsimp only [innerStep] at h1 h2
      have hadd1 := GoldilocksExt5.toModel_add acc.1 (p.1.mul (p.2[j]!.1))
      have hadd2 := GoldilocksExt5.toModel_add acc.2 (p.1.mul (p.2[j]!.2))
      have hmul1 := GoldilocksExt5.toModel_mul p.1 (p.2[j]!.1)
      have hmul2 := GoldilocksExt5.toModel_mul p.1 (p.2[j]!.2)
      change (acc.1.add (p.1.mul (p.2[j]!.1))).toModel = acc.1.toModel + (p.1.mul (p.2[j]!.1)).toModel at hadd1
      change (acc.2.add (p.1.mul (p.2[j]!.2))).toModel = acc.2.toModel + (p.1.mul (p.2[j]!.2)).toModel at hadd2
      change (p.1.mul (p.2[j]!.1)).toModel = p.1.toModel * (p.2[j]!.1).toModel at hmul1
      change (p.1.mul (p.2[j]!.2)).toModel = p.1.toModel * (p.2[j]!.2).toModel at hmul2
      rw [h1, h2, hadd1, hadd2, hmul1, hmul2]
      exact ⟨by ring, by ring⟩
  have hloopEq : modes16EvalLoop modes rSlot =
      (let st := (List.range' 0 16).foldl outerStep (Array.mkEmpty 16, Array.mkEmpty 16)
       do let nVal ← Cryptix.CertiWHIR.mleEval st.1 rSlot
          let dVal ← Cryptix.CertiWHIR.mleEval st.2 rSlot
          some (nVal, dVal)) := by
    have hbind : ∀ (st : Array GoldilocksExt5 × Array GoldilocksExt5)
        (f : Array GoldilocksExt5 × Array GoldilocksExt5 → Option (GoldilocksExt5 × GoldilocksExt5)),
        (some st >>= f) = f st := fun _ _ => rfl
    conv_lhs => unfold modes16EvalLoop; dsimp only
    rw [range_forIn_option_yield 16 (step := outerStep)]
    · rw [hbind]
    · intro j ⟨nums, dens⟩
      dsimp only [outerStep]
      rw [← Array.forIn_toList, list_forIn_option_yield (step := innerStep j)]
      · rfl
      · intro ⟨sel, arr⟩ ⟨accN, accD⟩; rfl
  have houterInv : ∀ k ≤ 16,
      let st := (List.range' 0 k).foldl outerStep (Array.mkEmpty 16, Array.mkEmpty 16)
      st.1.size = k ∧ st.2.size = k ∧
      ∀ j < k,
        (st.1[j]!).toModel = (modes.toList.map fun p => p.1.toModel * (p.2[j]!.1.toModel)).sum ∧
        (st.2[j]!).toModel = (modes.toList.map fun p => p.1.toModel * (p.2[j]!.2.toModel)).sum := by
    intro k
    induction k with
    | zero => intro _; exact ⟨by simp, by simp, fun _ h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨hs1, hs2, hv⟩ := ih (by omega)
      have hrng : List.range' 0 (k + 1) = List.range' 0 k ++ [k] := by
        rw [List.range'_concat]; simp
      set stK := (List.range' 0 k).foldl outerStep (Array.mkEmpty 16, Array.mkEmpty 16)
      have hpush : (List.range' 0 (k + 1)).foldl outerStep (Array.mkEmpty 16, Array.mkEmpty 16) =
          outerStep stK k := by
        rw [hrng, List.foldl_append]; rfl
      rw [hpush]
      refine ⟨by simp [outerStep, hs1], by simp [outerStep, hs2], fun j hj => ?_⟩
      dsimp only [outerStep]
      by_cases hjk : j = k
      · subst hjk
        have hp1 : (stK.1.push (modes.toList.foldl (innerStep j) (GoldilocksExt5.zero, GoldilocksExt5.zero)).1)[j]! =
            (modes.toList.foldl (innerStep j) (GoldilocksExt5.zero, GoldilocksExt5.zero)).1 := by
          have h := Array.getElem_push_eq (xs := stK.1)
            (x := (modes.toList.foldl (innerStep j) (GoldilocksExt5.zero, GoldilocksExt5.zero)).1)
          simp only [hs1] at h
          rw [getElem!_pos _ _ (by simp [hs1])]
          exact h
        have hp2 : (stK.2.push (modes.toList.foldl (innerStep j) (GoldilocksExt5.zero, GoldilocksExt5.zero)).2)[j]! =
            (modes.toList.foldl (innerStep j) (GoldilocksExt5.zero, GoldilocksExt5.zero)).2 := by
          have h := Array.getElem_push_eq (xs := stK.2)
            (x := (modes.toList.foldl (innerStep j) (GoldilocksExt5.zero, GoldilocksExt5.zero)).2)
          simp only [hs2] at h
          rw [getElem!_pos _ _ (by simp [hs2])]
          exact h
        rw [hp1, hp2]
        have hf := hinnerFold j modes.toList (GoldilocksExt5.zero, GoldilocksExt5.zero)
        rw [ext5_toModel_zero, zero_add, zero_add] at hf
        exact hf
      · have hjlt : j < k := by omega
        have hp1 : (stK.1.push (modes.toList.foldl (innerStep k) (GoldilocksExt5.zero, GoldilocksExt5.zero)).1)[j]! = stK.1[j]! := by
          rw [getElem!_pos _ _ (by simp [hs1]; omega),
              Array.getElem_push_lt (by omega : j < stK.1.size),
              ← getElem!_pos stK.1 j (by omega)]
        have hp2 : (stK.2.push (modes.toList.foldl (innerStep k) (GoldilocksExt5.zero, GoldilocksExt5.zero)).2)[j]! = stK.2[j]! := by
          rw [getElem!_pos _ _ (by simp [hs2]; omega),
              Array.getElem_push_lt (by omega : j < stK.2.size),
              ← getElem!_pos stK.2 j (by omega)]
        rw [hp1, hp2]
        exact hv j hjlt
  obtain ⟨hs1, hs2, hv16⟩ := houterInv 16 le_rfl
  generalize (List.range' 0 16).foldl outerStep (Array.mkEmpty 16, Array.mkEmpty 16) = st16 at hloopEq hs1 hs2 hv16
  obtain ⟨nVal, hnEval, hnM⟩ := mleEval_16_toModel st16.1 rSlot hs1 hr
  obtain ⟨dVal, hdEval, hdM⟩ := mleEval_16_toModel st16.2 rSlot hs2 hr
  refine ⟨nVal, dVal, ?_, ?_, ?_⟩
  · rw [hloopEq]; simp only [bind, Option.bind, hnEval, hdEval]
  · rw [hnM]; congr 1; funext b; exact (hv16 (natOfBits b) (natOfBits_lt b)).1
  · rw [hdM]; congr 1; funext b; exact (hv16 (natOfBits b) (natOfBits_lt b)).2

/-- Degree propagation through `modes16EvalLoop`: if every mode `(sel, arr)` in `modesList`
has `dSel + dN ≤ d` and `dSel + dD ≤ d`, then the folded `nVal` and `dVal` both have `HasCoordDeg d`! -/
theorem modes16_hasCoordDeg {n d : ℕ}
    (modesList : List (((Fin n → Fp5Model) → GoldilocksExt5) ×
                       ((Fin n → Fp5Model) → Array (GoldilocksExt5 × GoldilocksExt5))))
    (rSlot : Fin 4 → Fp5Model)
    (hmodes : ∀ m ∈ modesList, ∃ dSel dN dD,
      dSel + dN ≤ d ∧ dSel + dD ≤ d ∧ HasDegE dSel m.1 ∧ HasLeaves16Deg dN dD m.2) :
    HasCoordDeg d (fun x => Multilinear.mleEval
      (fun b : Fin 4 → Bool =>
        (modesList.map fun m => (m.1 x).toModel * ((m.2 x)[natOfBits b]!.1.toModel)).sum) rSlot) ∧
    HasCoordDeg d (fun x => Multilinear.mleEval
      (fun b : Fin 4 → Bool =>
        (modesList.map fun m => (m.1 x).toModel * ((m.2 x)[natOfBits b]!.2.toModel)).sum) rSlot) := by
  have hsumList : ∀ (b : Fin 4 → Bool),
      HasCoordDeg d (fun x => (modesList.map fun m => (m.1 x).toModel * ((m.2 x)[natOfBits b]!.1.toModel)).sum) ∧
      HasCoordDeg d (fun x => (modesList.map fun m => (m.1 x).toModel * ((m.2 x)[natOfBits b]!.2.toModel)).sum) := by
    intro b
    have hlt : natOfBits b < 16 := natOfBits_lt b
    let jb : Fin 16 := ⟨natOfBits b, hlt⟩
    induction modesList with
    | nil =>
      exact ⟨hasCoordDeg_mono (Nat.zero_le d) (hasCoordDeg_const 0),
             hasCoordDeg_mono (Nat.zero_le d) (hasCoordDeg_const 0)⟩
    | cons m rest ih =>
      obtain ⟨dSel, dN, dD, hleN, hleD, hsel, harr⟩ := hmodes m (List.mem_cons_self ..)
      obtain ⟨ihN, ihD⟩ := ih (fun m' hm' => hmodes m' (List.mem_cons_of_mem m hm'))
      simp only [List.map_cons, List.sum_cons]
      have hN := hasCoordDeg_mono hleN (hasCoordDeg_mul hsel (harr.2 jb).1)
      have hD := hasCoordDeg_mono hleD (hasCoordDeg_mul hsel (harr.2 jb).2)
      exact ⟨hasCoordDeg_add_same hN ihN, hasCoordDeg_add_same hD ihD⟩
  have hmulc : ∀ (c : Fp5Model) (f : (Fin n → Fp5Model) → Fp5Model),
      HasCoordDeg d f → HasCoordDeg d (fun x => f x * c) := fun c f hf x k => by
    obtain ⟨p, hp, hpe⟩ := hf x k
    refine ⟨p * Polynomial.C c, ?_, fun t => by simp [hpe t]⟩
    exact le_trans (Polynomial.natDegree_mul_le) (by simp [hp])
  unfold Multilinear.mleEval
  refine ⟨hasCoordDeg_sum Finset.univ _ fun b _ => hmulc _ _ (hsumList b).1,
          hasCoordDeg_sum Finset.univ _ fun b _ => hmulc _ _ (hsumList b).2⟩

/-! ## 4. Zero-Explosion Array-Degree Combinators & Top-Level `toModel` Contracts -/

/-- Standard `HasDegE 1` hypothesis bundle for `(xHi, w, sIn)` in outer AIR sumcheck. -/
structure OuterInputsDeg1 {n : ℕ} (xHi : (Fin n → Fp5Model) → Array GoldilocksExt5)
    (w : (Fin n → Fp5Model) → MacroRow GoldilocksExt5)
    (sIn : (Fin n → Fp5Model) → ShiftIn GoldilocksExt5) (mHi : ℕ) : Prop where
  hxHi : XHiMultilinear xHi mHi
  hw   : ∀ b c, HasDegE 1 (fun x => w x b c)
  hsA  : ∀ j, HasDegE 1 (fun x => (sIn x).aIn j)
  hsC  : ∀ j, HasDegE 1 (fun x => (sIn x).cIn j)
  hsB  : ∀ j, HasDegE 1 (fun x => (sIn x).bIn j)
  hsD  : ∀ j, HasDegE 1 (fun x => (sIn x).dIn j)
  hsG  : ∀ r, HasDegE 1 (fun x => (sIn x).sGPrev r)
  hsBI : ∀ r, HasDegE 1 (fun x => (sIn x).sBInitPrev r)

/-- Degree-bounded `k`-element leaf array (`HasArrDeg dN dD arr 16 = HasLeaves16Deg dN dD arr`). -/
def HasArrDeg {n : ℕ} (dN dD : ℕ)
    (arr : (Fin n → Fp5Model) → Array (GoldilocksExt5 × GoldilocksExt5)) (k : ℕ) : Prop :=
  (∀ x, (arr x).size = k) ∧ ∀ j : Fin k, HasLeafDeg dN dD (fun x => (arr x)[j.val]!)

theorem hasArrDeg_toLeaves16 {n dN dD : ℕ}
    {arr : (Fin n → Fp5Model) → Array (GoldilocksExt5 × GoldilocksExt5)}
    (h : HasArrDeg dN dD arr 16) : HasLeaves16Deg dN dD arr := h

theorem hasArrDeg_congr_len {n dN dD k1 k2 : ℕ}
    {arr : (Fin n → Fp5Model) → Array (GoldilocksExt5 × GoldilocksExt5)}
    (heq : k1 = k2) (h : HasArrDeg dN dD arr k1) : HasArrDeg dN dD arr k2 := by
  subst heq; exact h

theorem hasArrDeg_append {n dN dD k1 k2 : ℕ}
    {a b : (Fin n → Fp5Model) → Array (GoldilocksExt5 × GoldilocksExt5)}
    (ha : HasArrDeg dN dD a k1) (hb : HasArrDeg dN dD b k2) :
    HasArrDeg dN dD (fun x => a x ++ b x) (k1 + k2) := by
  refine ⟨fun x => by rw [Array.size_append, ha.1 x, hb.1 x], fun j => ?_⟩
  by_cases hj : j.val < k1
  · have hget : ∀ x, (a x ++ b x)[j.val]! = (a x)[j.val]! := fun x => by
      have h1 : j.val < (a x).size := by rw [ha.1 x]; exact hj
      rw [getElem!_pos _ _ (by rw [Array.size_append]; omega), Array.getElem_append_left h1,
          ← getElem!_pos (a x) j.val h1]
    simp_rw [hget]
    exact ha.2 ⟨j.val, hj⟩
  · have hget : ∀ x, (a x ++ b x)[j.val]! = (b x)[j.val - k1]! := fun x => by
      have hlo : (a x).size ≤ j.val := by rw [ha.1 x]; omega
      have h2 : j.val - (a x).size < (b x).size := by rw [ha.1 x, hb.1 x]; omega
      rw [getElem!_pos _ _ (by rw [Array.size_append, ha.1 x, hb.1 x]; exact j.isLt),
          Array.getElem_append_right hlo, ← getElem!_pos (b x) (j.val - (a x).size) h2, ha.1 x]
    simp_rw [hget]
    exact hb.2 ⟨j.val - k1, by omega⟩

theorem hasArrDeg_ofFn {n dN dD k : ℕ}
    (f : (Fin n → Fp5Model) → Fin k → GoldilocksExt5 × GoldilocksExt5)
    (hf : ∀ j : Fin k, HasLeafDeg dN dD (fun x => f x j)) :
    HasArrDeg dN dD (fun x => Array.ofFn (f x)) k := by
  refine ⟨fun _ => Array.size_ofFn, fun j => ?_⟩
  have hget : ∀ x, (Array.ofFn (f x))[j.val]! = f x j := fun x => by
    rw [getElem!_pos _ _ (by rw [Array.size_ofFn]; exact j.isLt), Array.getElem_ofFn]
  simp_rw [hget]
  exact hf j

theorem hasArrDeg_replicate_empty {n dN dD : ℕ} (k : ℕ) :
    HasArrDeg (n := n) dN dD (fun _ => Array.replicate k emptyLeaf) k := by
  refine ⟨fun _ => Array.size_replicate, fun j => ?_⟩
  have hget : (Array.replicate k emptyLeaf)[j.val]! = emptyLeaf := by
    rw [getElem!_pos _ _ (by rw [Array.size_replicate]; exact j.isLt), Array.getElem_replicate]
  dsimp only
  rw [hget]
  exact hasLeafDeg_empty

theorem hasArrDeg_toArray {n dN dD : ℕ}
    (ls : List ((Fin n → Fp5Model) → GoldilocksExt5 × GoldilocksExt5))
    (h : ∀ f ∈ ls, HasLeafDeg dN dD f) :
    HasArrDeg dN dD (fun x => (ls.map fun f => f x).toArray) ls.length := by
  refine ⟨fun _ => by simp, fun j => ?_⟩
  have hget : ∀ x, ((ls.map fun f => f x).toArray)[j.val]! = (ls[j.val]'j.isLt) x := fun x => by
    rw [getElem!_pos _ _ (by simp [j.isLt]), List.getElem_toArray, List.getElem_map]
  simp_rw [hget]
  exact h _ (List.getElem_mem j.isLt)

/-- Degree-bounded `k`-element `BusInteraction` array (for `gCallInteractions` & `b2FinLeaves`). -/
def HasBusArrDeg {n : ℕ} (dM dF : ℕ)
    (arr : (Fin n → Fp5Model) → Array (BusInteraction GoldilocksExt5)) (k : ℕ) : Prop :=
  (∀ x, (arr x).size = k) ∧
  ∀ j : Fin k,
    HasDegE dM (fun x => ((arr x)[j.val]!).mult) ∧
    HasDegE dF (fun x => ((arr x)[j.val]!).fp)

theorem hasBusArrDeg_congr_len {n dM dF k1 k2 : ℕ}
    {arr : (Fin n → Fp5Model) → Array (BusInteraction GoldilocksExt5)}
    (heq : k1 = k2) (h : HasBusArrDeg dM dF arr k1) : HasBusArrDeg dM dF arr k2 := by
  subst heq; exact h

theorem hasBusArrDeg_append {n dM dF k1 k2 : ℕ}
    {a b : (Fin n → Fp5Model) → Array (BusInteraction GoldilocksExt5)}
    (ha : HasBusArrDeg dM dF a k1) (hb : HasBusArrDeg dM dF b k2) :
    HasBusArrDeg dM dF (fun x => a x ++ b x) (k1 + k2) := by
  refine ⟨fun x => by rw [Array.size_append, ha.1 x, hb.1 x], fun j => ?_⟩
  by_cases hj : j.val < k1
  · have hget : ∀ x, (a x ++ b x)[j.val]! = (a x)[j.val]! := fun x => by
      have h1 : j.val < (a x).size := by rw [ha.1 x]; exact hj
      rw [getElem!_pos _ _ (by rw [Array.size_append]; omega), Array.getElem_append_left h1,
          ← getElem!_pos (a x) j.val h1]
    simp_rw [hget]
    exact ha.2 ⟨j.val, hj⟩
  · have hget : ∀ x, (a x ++ b x)[j.val]! = (b x)[j.val - k1]! := fun x => by
      have hlo : (a x).size ≤ j.val := by rw [ha.1 x]; omega
      have h2 : j.val - (a x).size < (b x).size := by rw [ha.1 x, hb.1 x]; omega
      rw [getElem!_pos _ _ (by rw [Array.size_append, ha.1 x, hb.1 x]; exact j.isLt),
          Array.getElem_append_right hlo, ← getElem!_pos (b x) (j.val - (a x).size) h2, ha.1 x]
    simp_rw [hget]
    exact hb.2 ⟨j.val - k1, by omega⟩

theorem hasBusArrDeg_ofFn {n dM dF k : ℕ}
    (f : (Fin n → Fp5Model) → Fin k → BusInteraction GoldilocksExt5)
    (hf : ∀ j : Fin k, HasDegE dM (fun x => (f x j).mult) ∧ HasDegE dF (fun x => (f x j).fp)) :
    HasBusArrDeg dM dF (fun x => Array.ofFn (f x)) k := by
  refine ⟨fun _ => Array.size_ofFn, fun j => ?_⟩
  have hget : ∀ x, (Array.ofFn (f x))[j.val]! = f x j := fun x => by
    rw [getElem!_pos _ _ (by rw [Array.size_ofFn]; exact j.isLt), Array.getElem_ofFn]
  simp_rw [hget]
  exact hf j

theorem hasBusArrDeg_toArray {n dM dF : ℕ}
    (ls : List ((Fin n → Fp5Model) → BusInteraction GoldilocksExt5))
    (h : ∀ f ∈ ls, HasDegE dM (fun x => (f x).mult) ∧ HasDegE dF (fun x => (f x).fp)) :
    HasBusArrDeg dM dF (fun x => (ls.map fun f => f x).toArray) ls.length := by
  refine ⟨fun _ => by simp, fun j => ?_⟩
  have hget : ∀ x, ((ls.map fun f => f x).toArray)[j.val]! = (ls[j.val]'j.isLt) x := fun x => by
    rw [getElem!_pos _ _ (by simp [j.isLt]), List.getElem_toArray, List.getElem_map]
  simp_rw [hget]
  exact h _ (List.getElem_mem j.isLt)

/-- The 17 `(sel, leaves16)` mode pairs of `CoreChipAir` v2 (exact match to `evalCore16LogupLeaves`). -/
def coreModes16 (alphaLu betaBus : GoldilocksExt5) (xHi : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5) :
    Array (GoldilocksExt5 × Array (GoldilocksExt5 × GoldilocksExt5)) :=
  let sT := selTCore w
  #[ (selG w, gCallLeaves alphaLu betaBus xHi w sIn),
     (selBInit w, b2InitLeaves alphaLu betaBus xHi w),
     (selBFin w, b2FinLeaves alphaLu betaBus xHi w sIn),
     (sT.mul (selSubLut w), tableLeaves alphaLu betaBus xHi w),
     (sT.mul (selTSub w ⟨0, by decide⟩), cpuAluLeaves alphaLu betaBus w),
     (sT.mul (selTSub w ⟨1, by decide⟩), cpuMemExtLeaves alphaLu betaBus w),
     (sT.mul (selTSub w ⟨2, by decide⟩), cpuIoLeaves alphaLu betaBus w),
     (sT.mul (selTSub w ⟨3, by decide⟩), sRomLeaves alphaLu betaBus w),
     (sT.mul (selTSub w ⟨4, by decide⟩), sMemLeaves alphaLu betaBus w),
     (sT.mul (selTSub w ⟨5, by decide⟩), msgScheduleLeaves ⟨0, by decide⟩ alphaLu betaBus w),
     (sT.mul (selTSub w ⟨6, by decide⟩), msgScheduleLeaves ⟨1, by decide⟩ alphaLu betaBus w),
     (sT.mul (selTSub w ⟨7, by decide⟩), msgScheduleLeaves ⟨2, by decide⟩ alphaLu betaBus w),
     (sT.mul (selTSub w ⟨8, by decide⟩), msgScheduleLeaves ⟨3, by decide⟩ alphaLu betaBus w),
     (sT.mul (selTSub w ⟨9, by decide⟩), dMerkleLeaves alphaLu betaBus w),
     (sT.mul (selTSub w ⟨10, by decide⟩), dPackLeaves alphaLu betaBus w),
     (sT.mul (selTSub w ⟨11, by decide⟩), dChainLeaves alphaLu betaBus w),
     (sT.mul (selTSub w ⟨12, by decide⟩), dPubLeaves alphaLu betaBus w) ]

/-- The 19 `(sel, leaves16)` mode pairs of `WhirVerAir` (exact match to `evalWhirVer16LogupLeaves`). -/
def whirVerModes16 (phaseTable : Array PhaseEntry) (alphaLu betaBus : GoldilocksExt5)
    (xHi : Array GoldilocksExt5) (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5) :
    Array (GoldilocksExt5 × Array (GoldilocksExt5 × GoldilocksExt5)) :=
  let sT := selT w
  #[ (selG w, gCallLeaves alphaLu betaBus xHi w sIn),
     (selBInit w, b2InitLeaves alphaLu betaBus xHi w),
     (selBFin w, b2FinLeaves alphaLu betaBus xHi w sIn),
     (selE w, ext5DagLeaves alphaLu betaBus w),
     (sT.mul (selWhirVerLut w), whirVerTableLeaves alphaLu betaBus xHi phaseTable w),
     (sT.mul (selWhirVerSub w ⟨0, by decide⟩), fsmMathALeaves alphaLu betaBus w),
     (sT.mul (selWhirVerSub w ⟨1, by decide⟩), fsmMerkleLeaves alphaLu betaBus w),
     (sT.mul (selWhirVerSub w ⟨2, by decide⟩), fsmMathBLeaves alphaLu betaBus w),
     (sT.mul (selWhirVerSub w ⟨3, by decide⟩), fsmChLeaves alphaLu betaBus w),
     (sT.mul (selWhirVerSub w ⟨4, by decide⟩), sDagAuthLeaves alphaLu betaBus w),
     (sT.mul (selWhirVerSub w ⟨5, by decide⟩), sMemLeaves alphaLu betaBus w),
     (sT.mul (selWhirVerSub w ⟨6, by decide⟩), msgScheduleLeaves ⟨0, by decide⟩ alphaLu betaBus w),
     (sT.mul (selWhirVerSub w ⟨7, by decide⟩), msgScheduleLeaves ⟨1, by decide⟩ alphaLu betaBus w),
     (sT.mul (selWhirVerSub w ⟨8, by decide⟩), msgScheduleLeaves ⟨2, by decide⟩ alphaLu betaBus w),
     (sT.mul (selWhirVerSub w ⟨9, by decide⟩), msgScheduleLeaves ⟨3, by decide⟩ alphaLu betaBus w),
     (sT.mul (selWhirVerSub w ⟨10, by decide⟩), whirVerDMerkleLeaves alphaLu betaBus w),
     (sT.mul (selWhirVerSub w ⟨11, by decide⟩), dPackLeaves alphaLu betaBus w),
     (sT.mul (selWhirVerSub w ⟨12, by decide⟩), dChainLeaves alphaLu betaBus w),
     (sT.mul (selWhirVerSub w ⟨13, by decide⟩), dPubLeaves alphaLu betaBus w) ]

/-- Exact model formula for `evalCore16LogupLeaves` whenever `rSlot.size = 4`. -/
theorem evalCore16LogupLeaves_toModel (alphaLu betaBus : GoldilocksExt5)
    (xHi rSlot : Array GoldilocksExt5) (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5)
    (hr : rSlot.size = 4) :
    ∃ nVal dVal : GoldilocksExt5,
      evalCore16LogupLeaves alphaLu betaBus xHi rSlot w sIn = some (nVal, dVal) ∧
      nVal.toModel = Multilinear.mleEval
        (fun b : Fin 4 → Bool =>
          ((coreModes16 alphaLu betaBus xHi w sIn).toList.map
            fun p => p.1.toModel * (p.2[natOfBits b]!.1.toModel)).sum)
        (fun i : Fin 4 => (rSlot[i.val]!).toModel) ∧
      dVal.toModel = Multilinear.mleEval
        (fun b : Fin 4 → Bool =>
          ((coreModes16 alphaLu betaBus xHi w sIn).toList.map
            fun p => p.1.toModel * (p.2[natOfBits b]!.2.toModel)).sum)
        (fun i : Fin 4 => (rSlot[i.val]!).toModel) := by
  have heq : evalCore16LogupLeaves alphaLu betaBus xHi rSlot w sIn =
      modes16EvalLoop (coreModes16 alphaLu betaBus xHi w sIn) rSlot := by
    unfold evalCore16LogupLeaves
    have hne : (rSlot.size != 4) = false := by simp [hr]
    rw [hne]; rfl
  rw [heq]
  exact modes16EvalLoop_eq _ rSlot hr

/-- Exact model formula for `evalWhirVer16LogupLeaves` whenever `rSlot.size = 4`. -/
theorem evalWhirVer16LogupLeaves_toModel (phaseTable : Array PhaseEntry)
    (alphaLu betaBus : GoldilocksExt5) (xHi rSlot : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5) (hr : rSlot.size = 4) :
    ∃ nVal dVal : GoldilocksExt5,
      evalWhirVer16LogupLeaves phaseTable alphaLu betaBus xHi rSlot w sIn = some (nVal, dVal) ∧
      nVal.toModel = Multilinear.mleEval
        (fun b : Fin 4 → Bool =>
          ((whirVerModes16 phaseTable alphaLu betaBus xHi w sIn).toList.map
            fun p => p.1.toModel * (p.2[natOfBits b]!.1.toModel)).sum)
        (fun i : Fin 4 => (rSlot[i.val]!).toModel) ∧
      dVal.toModel = Multilinear.mleEval
        (fun b : Fin 4 → Bool =>
          ((whirVerModes16 phaseTable alphaLu betaBus xHi w sIn).toList.map
            fun p => p.1.toModel * (p.2[natOfBits b]!.2.toModel)).sum)
        (fun i : Fin 4 => (rSlot[i.val]!).toModel) := by
  have heq : evalWhirVer16LogupLeaves phaseTable alphaLu betaBus xHi rSlot w sIn =
      modes16EvalLoop (whirVerModes16 phaseTable alphaLu betaBus xHi w sIn) rSlot := by
    unfold evalWhirVer16LogupLeaves
    have hne : (rSlot.size != 4) = false := by simp [hr]
    rw [hne]; rfl
  rw [heq]
  exact modes16EvalLoop_eq _ rSlot hr

/-- Exact `toModel` congruence for `evalCoreBankedAirResidual`. -/
theorem evalCoreBankedAirResidual_toModel (xHi : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5) (zeta : GoldilocksExt5) :
    (evalCoreBankedAirResidual xHi w sIn zeta).toModel =
    (residualsPoly (coreChipV2Residuals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel
      (xHi.map GoldilocksExt5.toModel) (mapMacroRow GoldilocksExt5.toModel w)
      (mapShiftIn GoldilocksExt5.toModel sIn))).eval zeta.toModel := by
  unfold evalCoreBankedAirResidual
  rw [foldResiduals_toModel_eq_eval, coreChipV2Residuals_toModel]

/-- Exact `toModel` congruence for `evalWhirVerBankedAirResidual`. -/
theorem evalWhirVerBankedAirResidual_toModel (xHi : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5) (zeta : GoldilocksExt5) :
    (evalWhirVerBankedAirResidual xHi w sIn zeta).toModel =
    (residualsPoly (whirVerAirResiduals inv2_32Ext5.toModel inv2Ext5.toModel inv256Ext5.toModel
      (xHi.map GoldilocksExt5.toModel) (mapMacroRow GoldilocksExt5.toModel w)
      (mapShiftIn GoldilocksExt5.toModel sIn))).eval zeta.toModel := by
  unfold evalWhirVerBankedAirResidual
  rw [foldResiduals_toModel_eq_eval, whirVerAirResiduals_toModel]

/-! ## 5. Strict Axiom Fences -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.coreChipV2Residual_hasCoordDeg_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coreChipV2Residual_hasCoordDeg_four

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.whirVerAirResidual_hasCoordDeg_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms whirVerAirResidual_hasCoordDeg_four

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.phaseProgLutTuple_toModel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseProgLutTuple_toModel

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.modes16EvalLoop_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms modes16EvalLoop_eq

end Cryptix.CertiWHIR.Exec.TraceExtract
