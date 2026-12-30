import CryptixProofs.CertiWHIR.Exec.TraceExtract.GkrExtract

/-!
# Boundary 1, Stage 1E: Concrete 16-Leaf LogUp → `Model.Balanced` Bus Extraction

Bridges the GKR root equation (`GkrExtract.gkr_root_implies_balanced`) and exact residual vanishing
(`OuterAirExtract`) to exact **`Cryptix.CertiFRI.Stark.Model.Balanced`** over purely data-driven
base-field bus multisets (`GlBusItem := Goldilocks × ℕ × List Goldilocks`) for:
1. **`CoreChipAir` v2 Transparent** (`coreChipV2_gkr_logup_extract_transparent` — all 17 modes,
   `≤ 35` items/row, tuple width `≤ 12`),
2. **`WhirVerAir` Transparent** (`whirVer_gkr_logup_extract_transparent` — all 19 modes,
   `≤ 35` items/row, tuple width `≤ 17`),
3. **`WhirVerAir` Hiding ZK** (`whirVer_gkr_logup_extract_zk` — all 19 modes, ZERO `den0 ≠ 0` gap!).

Every bus item in `coreTraceBusItems W` and `whirVerTraceBusItems phaseTable W` depends **ONLY**
on the committed base-field trace `W` (and `phaseTable`), with ZERO dependence on `(alphaLu, betaBus)`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
  Cryptix.CertiWHIR.Exec.Refines
open scoped BigOperators

/-! ## 1. Base-Field Bus Items (`GlBusItem`), `glM` Bridge & `LeafMatchesBus` Combinators -/

/-- Pure data-driven base-field LogUp bus item `(mult, tag, vals)` over `Goldilocks`. -/
abbrev GlBusItem := Goldilocks × ℕ × List Goldilocks

/-- Canonical embedding `Goldilocks → Fp5Model`. -/
noncomputable abbrev glM (x : Goldilocks) : Fp5Model :=
  Fp5Model.embedHom (Goldilocks.toZMod x)

/-- Embed a base-field `GlBusItem` into `Model.Balanced`'s `Fp5Model × List Fp5Model` carrier. -/
noncomputable def GlBusItem.toModel (it : GlBusItem) : Fp5Model × List Fp5Model :=
  (glM it.1, (it.2.1 : Fp5Model) :: it.2.2.map glM)

theorem glM_injective {a b : Goldilocks} (h : glM a = glM b) : a = b := by
  have hz : Goldilocks.toZMod a = Goldilocks.toZMod b := by
    have hc0 := congrArg Fp5Model.c0 h
    simpa [glM, Fp5Model.embedHom_apply] using hc0
  exact toZMod_injective hz

theorem glM_zero : glM Goldilocks.zero = 0 := glToModelHom.map_zero
theorem glM_zero' : glM (0 : Goldilocks) = 0 := glToModelHom.map_zero
theorem glM_one : glM Goldilocks.one = 1 := glToModelHom.map_one
theorem glM_one' : glM (1 : Goldilocks) = 1 := glToModelHom.map_one
theorem glM_add (a b : Goldilocks) : glM (a + b) = glM a + glM b := glToModelHom.map_add a b
theorem glM_sub (a b : Goldilocks) : glM (a - b) = glM a - glM b := glToModelHom.map_sub a b
theorem glM_mul (a b : Goldilocks) : glM (a * b) = glM a * glM b := glToModelHom.map_mul a b
theorem glM_neg (a : Goldilocks) : glM (-a) = -glM a := glToModelHom.map_neg a

theorem ext5_toModel_embed_gl (b : Goldilocks) :
    (GoldilocksExt5.embed b).toModel = glM b := by
  ext <;> simp [GoldilocksExt5.embed, GoldilocksExt5.toModel, glM, Fp5Model.embedHom_apply, gl_toZMod_zero]

theorem glM_ofNat (n : ℕ) : glM (Goldilocks.ofNat n) = (n : Fp5Model) := by
  rw [← ext5_toModel_embed_gl (Goldilocks.ofNat n)]
  exact toModel_ext5OfNat n

theorem ext5_toModel_ext5OfNat_gl (n : ℕ) :
    (ext5OfNat n).toModel = glM (Goldilocks.ofNat n) := by
  unfold ext5OfNat; exact ext5_toModel_embed_gl _

theorem ext5_toModel_inv2_gl : inv2Ext5.toModel = glM inv2Base := ext5_toModel_embed_gl _
theorem ext5_toModel_inv2_32_gl : inv2_32Ext5.toModel = glM inv2_32Base := ext5_toModel_embed_gl _
theorem ext5_toModel_ivByte_gl (w j : Fin 8) : (ivByteExt5 w j).toModel = glM (ivByteBase w j) :=
  ext5_toModel_embed_gl _

theorem ext5_toModel_zero_gl : GoldilocksExt5.zero.toModel = glM (0 : Goldilocks) := by
  rw [ext5_toModel_zero, glM_zero']

theorem ext5_toModel_one_gl : GoldilocksExt5.one.toModel = glM (1 : Goldilocks) := by
  rw [ext5_toModel_one, glM_one']

theorem ext5_toModel_add_gl {a b : GoldilocksExt5} {ga gb : Goldilocks}
    (ha : a.toModel = glM ga) (hb : b.toModel = glM gb) :
    (a.add b).toModel = glM (ga + gb) := by
  rw [ext5_toModel_add, ha, hb, glM_add]

theorem ext5_toModel_sub_gl {a b : GoldilocksExt5} {ga gb : Goldilocks}
    (ha : a.toModel = glM ga) (hb : b.toModel = glM gb) :
    (a.sub b).toModel = glM (ga - gb) := by
  rw [ext5_toModel_sub, ha, hb, glM_sub]

theorem ext5_toModel_mul_gl {a b : GoldilocksExt5} {ga gb : Goldilocks}
    (ha : a.toModel = glM ga) (hb : b.toModel = glM gb) :
    (a.mul b).toModel = glM (ga * gb) := by
  rw [ext5_toModel_mul, ha, hb, glM_mul]

theorem ext5_toModel_neg_gl {a : GoldilocksExt5} {ga : Goldilocks}
    (ha : a.toModel = glM ga) :
    a.neg.toModel = glM (-ga) := by
  rw [ext5_toModel_neg, ha, glM_neg]

-- Compact local aliases for O(1) zero-simp proof terms
abbrev mE {b : Goldilocks} : (GoldilocksExt5.embed b).toModel = glM b := ext5_toModel_embed_gl b
abbrev m0 : GoldilocksExt5.zero.toModel = glM (0 : Goldilocks) := ext5_toModel_zero_gl
abbrev m1 : GoldilocksExt5.one.toModel = glM (1 : Goldilocks) := ext5_toModel_one_gl
abbrev mN (n : ℕ) : (ext5OfNat n).toModel = glM (Goldilocks.ofNat n) := ext5_toModel_ext5OfNat_gl n
abbrev mAdd := @ext5_toModel_add_gl
abbrev mSub := @ext5_toModel_sub_gl
abbrev mMul := @ext5_toModel_mul_gl
abbrev mNeg := @ext5_toModel_neg_gl

/-! ### `FieldOpsHom` Bridge for Polymorphic Leaf Helpers (`lo32`, `hi32`, `xHi` Tables) -/

private theorem FieldOpsHom.map_b2InitTLo32 {A B : Type} [FieldOps A] [FieldOps B]
    (φ : FieldOpsHom A B) (w : MacroRow A) :
    φ.toFun (b2InitTLo32 w) = b2InitTLo32 (mapMacroRow φ.toFun w) := by
  unfold b2InitTLo32; simp only [φ.map_add, φ.map_mul, φ.map_fieldOfNat, mapMacroRow]

private theorem FieldOpsHom.map_laneOfBits {A B : Type} [FieldOps A] [FieldOps B]
    (φ : FieldOpsHom A B) (xHi : Array A) :
    φ.toFun (laneOfBits xHi) = laneOfBits (xHi.map φ.toFun) := by
  unfold laneOfBits; simp only [φ.map_add, φ.map_mul, φ.map_one, φ.map_array_getD_zero]

private theorem FieldOpsHom.map_laneRotP1OfBits {A B : Type} [FieldOps A] [FieldOps B]
    (φ : FieldOpsHom A B) (xHi : Array A) :
    φ.toFun (laneRotP1OfBits xHi) = laneRotP1OfBits (xHi.map φ.toFun) := by
  unfold laneRotP1OfBits; simp only [φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, φ.map_array_getD_zero]

private theorem FieldOpsHom.map_halfRoundOfBits {A B : Type} [FieldOps A] [FieldOps B]
    (φ : FieldOpsHom A B) (xHi : Array A) :
    φ.toFun (halfRoundOfBits xHi) = halfRoundOfBits (xHi.map φ.toFun) := by
  unfold halfRoundOfBits; rw [Array.size_map]
  have hgo : ∀ (rem idx : ℕ) (acc pow2 : A),
      φ.toFun (halfRoundOfBits.go xHi ((1 : A) + 1) idx acc pow2 rem) =
      halfRoundOfBits.go (xHi.map φ.toFun) ((1 : B) + 1) idx (φ.toFun acc) (φ.toFun pow2) rem := by
    intro rem
    induction rem with
    | zero => intro _ _ _; rfl
    | succ rem ih =>
      intro idx acc pow2; unfold halfRoundOfBits.go
      rw [ih, φ.map_add, φ.map_mul, φ.map_mul, φ.map_add, φ.map_one, φ.map_array_getD_zero]
  rw [hgo, φ.map_zero, φ.map_one]

private theorem FieldOpsHom.map_xorLutTriple {A B : Type} [FieldOps A] [FieldOps B]
    (φ : FieldOpsHom A B) (xHi : Array A) (j : Fin 16) :
    let tA := xorLutTriple xHi j
    let tB := xorLutTriple (xHi.map φ.toFun) j
    φ.toFun tA.1 = tB.1 ∧ φ.toFun tA.2.1 = tB.2.1 ∧ φ.toFun tA.2.2 = tB.2.2 := by
  have hbc : ∀ k idx : ℕ,
      φ.toFun (if (j.val >>> k) % 2 == 1 then (1 : A) - xHi.getD idx 0 else xHi.getD idx 0) =
      (if (j.val >>> k) % 2 == 1 then (1 : B) - (xHi.map φ.toFun).getD idx 0 else (xHi.map φ.toFun).getD idx 0) :=
    fun k idx => by
      split_ifs
      · rw [φ.map_sub, φ.map_one, φ.map_array_getD_zero]
      · exact φ.map_array_getD_zero xHi idx
  unfold xorLutTriple; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [φ.map_add, φ.map_mul, φ.map_fieldOfNat, φ.map_array_getD_zero]
  · simp only [φ.map_add, φ.map_mul, φ.map_fieldOfNat, φ.map_array_getD_zero]
  · simp only [φ.map_add, φ.map_sub, φ.map_mul, φ.map_one, φ.map_fieldOfNat, φ.map_array_getD_zero, hbc]

private theorem FieldOpsHom.map_domH0LutTuple {A B : Type} [FieldOps A] [FieldOps B]
    (φ : FieldOpsHom A B) (xHi : Array A) :
    let tA := domH0LutTuple xHi
    let tB := domH0LutTuple (xHi.map φ.toFun)
    φ.toFun tA.1 = tB.1 ∧ φ.toFun tA.2.1 = tB.2.1 ∧
    φ.toFun tA.2.2.1 = tB.2.2.1 ∧ φ.toFun tA.2.2.2.1 = tB.2.2.2.1 ∧
    φ.toFun tA.2.2.2.2 = tB.2.2.2.2 := by
  have hbit : ∀ (idx : ℕ) (bit : Bool),
      φ.toFun (if bit then xHi.getD idx 0 else (1 : A) - xHi.getD idx 0) =
      if bit then (xHi.map φ.toFun).getD idx 0 else (1 : B) - (xHi.map φ.toFun).getD idx 0 := by
    intro idx bit; cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, φ.map_sub, φ.map_one, φ.map_array_getD_zero]
    · simp only [↓reduceIte, φ.map_array_getD_zero]
  let fA (acc : A × A × A × A × A) (d : ℕ) : A × A × A × A × A :=
    let w :=
      (if (d >>> 0) % 2 == 1 then xHi.getD 0 0 else 1 - xHi.getD 0 0) *
      (if (d >>> 1) % 2 == 1 then xHi.getD 1 0 else 1 - xHi.getD 1 0) *
      (if (d >>> 2) % 2 == 1 then xHi.getD 2 0 else 1 - xHi.getD 2 0) *
      (if (d >>> 3) % 2 == 1 then xHi.getD 3 0 else 1 - xHi.getD 3 0) *
      (if (d >>> 4) % 2 == 1 then xHi.getD 4 0 else 1 - xHi.getD 4 0)
    let domD := if d < numBlake2bDomains then d else 0
    let h0 := blake2bDomainH0 domD
    (acc.1 + w * fieldOfNat domD, acc.2.1 + w * fieldOfNat (h0.w6.toNat % 2 ^ 32),
     acc.2.2.1 + w * fieldOfNat (h0.w6.toNat / 2 ^ 32),
     acc.2.2.2.1 + w * fieldOfNat (h0.w7.toNat % 2 ^ 32),
     acc.2.2.2.2 + w * fieldOfNat (h0.w7.toNat / 2 ^ 32))
  let fB (acc : B × B × B × B × B) (d : ℕ) : B × B × B × B × B :=
    let w :=
      (if (d >>> 0) % 2 == 1 then (xHi.map φ.toFun).getD 0 0 else 1 - (xHi.map φ.toFun).getD 0 0) *
      (if (d >>> 1) % 2 == 1 then (xHi.map φ.toFun).getD 1 0 else 1 - (xHi.map φ.toFun).getD 1 0) *
      (if (d >>> 2) % 2 == 1 then (xHi.map φ.toFun).getD 2 0 else 1 - (xHi.map φ.toFun).getD 2 0) *
      (if (d >>> 3) % 2 == 1 then (xHi.map φ.toFun).getD 3 0 else 1 - (xHi.map φ.toFun).getD 3 0) *
      (if (d >>> 4) % 2 == 1 then (xHi.map φ.toFun).getD 4 0 else 1 - (xHi.map φ.toFun).getD 4 0)
    let domD := if d < numBlake2bDomains then d else 0
    let h0 := blake2bDomainH0 domD
    (acc.1 + w * fieldOfNat domD, acc.2.1 + w * fieldOfNat (h0.w6.toNat % 2 ^ 32),
     acc.2.2.1 + w * fieldOfNat (h0.w6.toNat / 2 ^ 32),
     acc.2.2.2.1 + w * fieldOfNat (h0.w7.toNat % 2 ^ 32),
     acc.2.2.2.2 + w * fieldOfNat (h0.w7.toNat / 2 ^ 32))
  let map5 (p : A × A × A × A × A) : B × B × B × B × B :=
    (φ.toFun p.1, φ.toFun p.2.1, φ.toFun p.2.2.1, φ.toFun p.2.2.2.1, φ.toFun p.2.2.2.2)
  have hstep : ∀ acc d, map5 (fA acc d) = fB (map5 acc) d := fun acc d => by
    simp only [map5, fA, fB, φ.map_add, φ.map_mul, φ.map_fieldOfNat, hbit]
  have hfold : ∀ (l : List ℕ) acc, map5 (l.foldl fA acc) = l.foldl fB (map5 acc) := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons d tl ih => intro acc; simp only [List.foldl_cons, ih, hstep]
  have h0 : map5 (0, 0, 0, 0, 0) = (0, 0, 0, 0, 0) := by simp only [map5, φ.map_zero]
  have hres : map5 (domH0LutTuple xHi) = domH0LutTuple (xHi.map φ.toFun) := by
    change map5 ((List.range 32).foldl fA (0, 0, 0, 0, 0)) = (List.range 32).foldl fB (0, 0, 0, 0, 0)
    rw [hfold, h0]
  exact ⟨congrArg Prod.fst hres, congrArg (fun p => p.2.1) hres, congrArg (fun p => p.2.2.1) hres,
         congrArg (fun p => p.2.2.2.1) hres, congrArg (fun p => p.2.2.2.2) hres⟩

theorem mapMacroRow_embed_toModel (w : MacroRow Goldilocks) :
    mapMacroRow ext5ToModelHom.toFun (mapMacroRow GoldilocksExt5.embed w) =
    mapMacroRow glToModelHom.toFun w := by
  funext b c; exact ext5_toModel_embed_gl (w b c)

private theorem mapShiftIn_embed_toModel (sIn : ShiftIn Goldilocks) :
    mapShiftIn ext5ToModelHom.toFun (embedShiftIn sIn) =
    mapShiftIn glToModelHom.toFun sIn := by
  cases sIn; unfold mapShiftIn embedShiftIn
  simp only [ShiftIn.mk.injEq]
  exact ⟨funext fun _ => ext5_toModel_embed_gl _, funext fun _ => ext5_toModel_embed_gl _,
         funext fun _ => ext5_toModel_embed_gl _, funext fun _ => ext5_toModel_embed_gl _,
         funext fun _ => ext5_toModel_embed_gl _, funext fun _ => ext5_toModel_embed_gl _⟩

theorem lo32_embed_toModel (u : Fin 8 → Goldilocks) :
    (lo32 (fun j => GoldilocksExt5.embed (u j))).toModel = glM (lo32 u) := by
  change ext5ToModelHom.toFun (lo32 (fun j => GoldilocksExt5.embed (u j))) = glToModelHom.toFun (lo32 u)
  rw [ext5ToModelHom.map_lo32, glToModelHom.map_lo32]
  exact congrArg lo32 (funext fun j => ext5_toModel_embed_gl (u j))

theorem hi32_embed_toModel (u : Fin 8 → Goldilocks) :
    (hi32 (fun j => GoldilocksExt5.embed (u j))).toModel = glM (hi32 u) := by
  change ext5ToModelHom.toFun (hi32 (fun j => GoldilocksExt5.embed (u j))) = glToModelHom.toFun (hi32 u)
  rw [ext5ToModelHom.map_hi32, glToModelHom.map_hi32]
  exact congrArg hi32 (funext fun j => ext5_toModel_embed_gl (u j))

theorem b2InitTLo32_embed_toModel (w : MacroRow Goldilocks) :
    (b2InitTLo32 (mapMacroRow GoldilocksExt5.embed w)).toModel = glM (b2InitTLo32 w) := by
  change ext5ToModelHom.toFun _ = glToModelHom.toFun _
  rw [ext5ToModelHom.map_b2InitTLo32, glToModelHom.map_b2InitTLo32, mapMacroRow_embed_toModel]

theorem computeGCarries_embed_toModel (w : MacroRow Goldilocks) (sIn : ShiftIn Goldilocks) :
    let cE := computeGCarries inv2_32Ext5 (mapMacroRow GoldilocksExt5.embed w) (embedShiftIn sIn)
    let cG := computeGCarries inv2_32Base w sIn
    cE.cLo1.toModel = glM cG.cLo1 ∧ cE.cHi1.toModel = glM cG.cHi1 ∧
    cE.cLo3.toModel = glM cG.cLo3 ∧ cE.cHi3.toModel = glM cG.cHi3 := by
  have hhom : ∀ {A B : Type} [FieldOps A] [FieldOps B] (φ : FieldOpsHom A B)
      (inv : A) (w0 : MacroRow A) (s0 : ShiftIn A),
      let cA := computeGCarries inv w0 s0
      let cB := computeGCarries (φ.toFun inv) (mapMacroRow φ.toFun w0) (mapShiftIn φ.toFun s0)
      φ.toFun cA.cLo1 = cB.cLo1 ∧ φ.toFun cA.cHi1 = cB.cHi1 ∧
      φ.toFun cA.cLo3 = cB.cLo3 ∧ φ.toFun cA.cHi3 = cB.cHi3 := by
    intro A B _ _ φ inv w0 s0
    unfold computeGCarries; dsimp only
    exact ⟨by simp only [φ.map_mul, φ.map_sub, φ.map_add, φ.map_lo32]; rfl,
           by simp only [φ.map_mul, φ.map_sub, φ.map_add, φ.map_lo32, φ.map_hi32]; rfl,
           by simp only [φ.map_mul, φ.map_sub, φ.map_add, φ.map_lo32]; rfl,
           by simp only [φ.map_mul, φ.map_sub, φ.map_add, φ.map_lo32, φ.map_hi32]; rfl⟩
  have hE := hhom ext5ToModelHom inv2_32Ext5 (mapMacroRow GoldilocksExt5.embed w) (embedShiftIn sIn)
  have hG := hhom glToModelHom inv2_32Base w sIn
  have hinv : ext5ToModelHom.toFun inv2_32Ext5 = glToModelHom.toFun inv2_32Base := ext5_toModel_inv2_32_gl
  rw [hinv, mapMacroRow_embed_toModel, mapShiftIn_embed_toModel] at hE
  exact ⟨hE.1.trans hG.1.symm, hE.2.1.trans hG.2.1.symm, hE.2.2.1.trans hG.2.2.1.symm, hE.2.2.2.trans hG.2.2.2.symm⟩

theorem gSplitT_embed_toModel (w : MacroRow Goldilocks) (j : Fin 8) :
    (gSplitT (mapMacroRow GoldilocksExt5.embed w) j).toModel = glM (gSplitT w j) := by
  unfold gSplitT; split_ifs <;> exact ext5_toModel_embed_gl _

theorem fsmChOh_embed_toModel (w : MacroRow Goldilocks) (k : Fin 20) :
    (fsmChOh (mapMacroRow GoldilocksExt5.embed w) k).toModel = glM (fsmChOh w k) := by
  unfold fsmChOh; split_ifs <;> exact ext5_toModel_embed_gl _

theorem xHiOfFp5_bool_getD {n : ℕ} (b : Fin n → Bool) (k : ℕ) :
    ((xHiOfFp5 (fun i => bitF (b i))).getD k 0).toModel = glM ((xHiOfBool b).getD k 0) := by
  have h1 := ext5ToModelHom.map_array_getD_zero (xHiOfFp5 (fun i => bitF (b i))) k
  have h2 := glToModelHom.map_array_getD_zero (xHiOfBool b) k
  change ext5ToModelHom.toFun _ = glToModelHom.toFun _
  rw [h1, h2]
  have hm : (xHiOfFp5 (fun i => bitF (b i))).map ext5ToModelHom.toFun =
      (xHiOfBool b).map glToModelHom.toFun := xHiOfFp5_bool_toModel b
  rw [hm]

theorem eqLane_bool_toModel {n : ℕ} (b : Fin n → Bool) (l : Fin 4) :
    (eqLane l ((xHiOfFp5 (fun i => bitF (b i))).getD 0 0)
              ((xHiOfFp5 (fun i => bitF (b i))).getD 1 0)).toModel =
    glM (eqLane l ((xHiOfBool b).getD 0 0) ((xHiOfBool b).getD 1 0)) := by
  change ext5ToModelHom.toFun _ = glToModelHom.toFun _
  rw [ext5ToModelHom.map_eqLane, glToModelHom.map_eqLane]
  exact congrArg₂ (eqLane l) (xHiOfFp5_bool_getD b 0) (xHiOfFp5_bool_getD b 1)

theorem laneOfBits_bool_toModel {n : ℕ} (b : Fin n → Bool) :
    (laneOfBits (xHiOfFp5 (fun i => bitF (b i)))).toModel = glM (laneOfBits (xHiOfBool b)) := by
  change ext5ToModelHom.toFun _ = glToModelHom.toFun _
  rw [ext5ToModelHom.map_laneOfBits, glToModelHom.map_laneOfBits]
  exact congrArg laneOfBits (xHiOfFp5_bool_toModel b)

theorem laneRotP1OfBits_bool_toModel {n : ℕ} (b : Fin n → Bool) :
    (laneRotP1OfBits (xHiOfFp5 (fun i => bitF (b i)))).toModel = glM (laneRotP1OfBits (xHiOfBool b)) := by
  change ext5ToModelHom.toFun _ = glToModelHom.toFun _
  rw [ext5ToModelHom.map_laneRotP1OfBits, glToModelHom.map_laneRotP1OfBits]
  exact congrArg laneRotP1OfBits (xHiOfFp5_bool_toModel b)

theorem halfRoundOfBits_bool_toModel {n : ℕ} (b : Fin n → Bool) :
    (halfRoundOfBits (xHiOfFp5 (fun i => bitF (b i)))).toModel = glM (halfRoundOfBits (xHiOfBool b)) := by
  change ext5ToModelHom.toFun _ = glToModelHom.toFun _
  rw [ext5ToModelHom.map_halfRoundOfBits, glToModelHom.map_halfRoundOfBits]
  exact congrArg halfRoundOfBits (xHiOfFp5_bool_toModel b)

theorem xorLutTriple_bool_toModel {n : ℕ} (b : Fin n → Bool) (j : Fin 16) :
    let tE := xorLutTriple (xHiOfFp5 (fun i => bitF (b i))) j
    let tG := xorLutTriple (xHiOfBool b) j
    tE.1.toModel = glM tG.1 ∧ tE.2.1.toModel = glM tG.2.1 ∧ tE.2.2.toModel = glM tG.2.2 := by
  have hE := ext5ToModelHom.map_xorLutTriple (xHiOfFp5 (fun i => bitF (b i))) j
  have hG := glToModelHom.map_xorLutTriple (xHiOfBool b) j
  have hm : (xHiOfFp5 (fun i => bitF (b i))).map ext5ToModelHom.toFun =
      (xHiOfBool b).map glToModelHom.toFun := xHiOfFp5_bool_toModel b
  rw [hm] at hE
  exact ⟨hE.1.trans hG.1.symm, hE.2.1.trans hG.2.1.symm, hE.2.2.trans hG.2.2.symm⟩

theorem domH0LutTuple_bool_toModel {n : ℕ} (b : Fin n → Bool) :
    let tE := domH0LutTuple (xHiOfFp5 (fun i => bitF (b i)))
    let tG := domH0LutTuple (xHiOfBool b)
    tE.1.toModel = glM tG.1 ∧ tE.2.1.toModel = glM tG.2.1 ∧
    tE.2.2.1.toModel = glM tG.2.2.1 ∧ tE.2.2.2.1.toModel = glM tG.2.2.2.1 ∧
    tE.2.2.2.2.toModel = glM tG.2.2.2.2 := by
  have hE := ext5ToModelHom.map_domH0LutTuple (xHiOfFp5 (fun i => bitF (b i)))
  have hG := glToModelHom.map_domH0LutTuple (xHiOfBool b)
  have hm : (xHiOfFp5 (fun i => bitF (b i))).map ext5ToModelHom.toFun =
      (xHiOfBool b).map glToModelHom.toFun := xHiOfFp5_bool_toModel b
  rw [hm] at hE
  exact ⟨hE.1.trans hG.1.symm, hE.2.1.trans hG.2.1.symm, hE.2.2.1.trans hG.2.2.1.symm,
         hE.2.2.2.1.trans hG.2.2.2.1.symm, hE.2.2.2.2.trans hG.2.2.2.2.symm⟩

/-- Concrete base-field `PhaseProgLut(2048)` entry at macro-row index `g : ℕ`:
- if `d = g % 2048 < min phaseTable.size 2048`, emits `(d, e.op, e.p0, e.p1, e.p2, e.nxt)` for `e = phaseTable[d]!`;
- otherwise emits padding `(d, 0, 0, 0, 0, d + 1)`. -/
def phaseProgEntryAt (g : ℕ) (table : Array PhaseEntry) :
    Goldilocks × Goldilocks × Goldilocks × Goldilocks × Goldilocks × Goldilocks :=
  let d := g % phaseLutSize
  if d < min table.size phaseLutSize then
    let e := table.getD d default
    (Goldilocks.ofNat d, Goldilocks.ofNat e.op, e.p0, e.p1, e.p2, Goldilocks.ofNat e.nxt)
  else
    (Goldilocks.ofNat d, 0, 0, 0, 0, Goldilocks.ofNat (d + 1))

private theorem bitF_eq_testBit_natOfBits {n : ℕ} (b : Fin n → Bool) (k : ℕ) :
    ((xHiOfFp5 (fun i => bitF (b i))).map GoldilocksExt5.toModel).getD k 0 =
    if (natOfBits b).testBit k then (1 : Fp5Model) else 0 := by
  have hx := xHiOfFp5_bool_toModel b
  rw [hx, Array.getD_eq_getD_getElem?]
  have hsz : ((xHiOfBool b).map (fun x => Fp5Model.embedHom (Goldilocks.toZMod x))).size = n := by
    simp [xHiOfBool]
  by_cases hk : k < n
  · rw [Array.getElem?_eq_getElem (by omega), Option.getD_some, Array.getElem_map]
    have htb : (natOfBits b).testBit k = b ⟨k, hk⟩ := by
      have h1 := congrFun (bitsOfNat_natOfBits b) ⟨k, hk⟩
      simpa [bitsOfNat] using h1
    rw [htb]
    unfold xHiOfBool
    simp only [Array.getElem_ofFn]
    cases b ⟨k, hk⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact glM_zero
    · simp only [↓reduceIte]; exact glM_one
  · rw [Array.getElem?_eq_none (by omega), Option.getD_none]
    have hlt : natOfBits b < 2 ^ k :=
      lt_of_lt_of_le (natOfBits_lt b) (Nat.pow_le_pow_right (n := 2) (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]; rfl

private theorem eqProdM_bool_eq {n : ℕ} (b : Fin n → Bool) (k d : ℕ) (hd : d < 2 ^ k) :
    eqProdM ((xHiOfFp5 (fun i => bitF (b i))).map GoldilocksExt5.toModel) k d =
    if d = natOfBits b % 2 ^ k then (1 : Fp5Model) else 0 := by
  set xM := (xHiOfFp5 (fun i => bitF (b i))).map GoldilocksExt5.toModel
  have hgo : ∀ m : ℕ, eqProdM xM m d =
      if ∀ j < m, d.testBit j = (natOfBits b).testBit j then (1 : Fp5Model) else 0 := by
    intro m
    induction m with
    | zero => simp [eqProdM]
    | succ m ih =>
      have hstep : eqProdM xM (m + 1) d = eqProdM xM m d *
          (if (d >>> m) % 2 == 1 then xM.getD m 0 else 1 - xM.getD m 0) := rfl
      rw [hstep, ih, show xM.getD m 0 = if (natOfBits b).testBit m then (1 : Fp5Model) else 0 from
        bitF_eq_testBit_natOfBits b m]
      have hbit : ((d >>> m) % 2 == 1) = d.testBit m := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
        by_cases h : d / 2 ^ m % 2 = 1 <;> simp [h]
      rw [hbit]
      by_cases hall : ∀ j < m, d.testBit j = (natOfBits b).testBit j
      · simp only [eq_true hall, ↓reduceIte, one_mul]
        have hiff : (∀ j < m + 1, d.testBit j = (natOfBits b).testBit j) ↔
            (d.testBit m = (natOfBits b).testBit m) :=
          ⟨fun h => h m (Nat.lt_succ_self m), fun hm j hj =>
            if hjm : j < m then hall j hjm else (show j = m by omega) ▸ hm⟩
        rw [show (if ∀ j < m + 1, d.testBit j = (natOfBits b).testBit j then (1 : Fp5Model) else 0) =
            if d.testBit m = (natOfBits b).testBit m then 1 else 0 from by simp only [hiff]]
        cases hdM : d.testBit m <;> cases hbM : (natOfBits b).testBit m <;> simp
      · simp only [eq_false hall, ↓reduceIte, zero_mul]
        have hnot : ¬ ∀ j < m + 1, d.testBit j = (natOfBits b).testBit j :=
          fun h => hall fun j hj => h j (Nat.lt_succ_of_lt hj)
        simp only [eq_false hnot, ↓reduceIte]
  rw [hgo k]
  have hiff : (∀ j < k, d.testBit j = (natOfBits b).testBit j) ↔ d = natOfBits b % 2 ^ k := by
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_mod_two_pow]
      by_cases hj : j < k
      · simp [hj, h j hj]
      · have hlt : d < 2 ^ j :=
          lt_of_lt_of_le hd (Nat.pow_le_pow_right (n := 2) (by decide) (by omega))
        simp [hj, Nat.testBit_lt_two_pow hlt]
    · intro heq j hj
      rw [heq, Nat.testBit_mod_two_pow]; simp [hj]
  simp [hiff]

private theorem foldl_range_eq_single {len target : ℕ} (f : ℕ → Fp5Model) :
    (List.range len).foldl (fun acc d => acc + (if d = target then (1 : Fp5Model) else 0) * f d) 0 =
    if target < len then f target else 0 := by
  have hgen : ∀ n : ℕ,
      (List.range n).foldl (fun acc d => acc + (if d = target then (1 : Fp5Model) else 0) * f d) 0 =
      if target < n then f target else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      by_cases hlt : target < n
      · have hne : n ≠ target := by omega
        have hlt' : target < n + 1 := by omega
        simp [hlt, hne, hlt']
      · by_cases heq : n = target
        · subst heq; simp
        · have hlt' : ¬ target < n + 1 := by omega
          simp [hlt, heq, hlt']
  exact hgen len

private theorem foldl_range_eq_single_of_eq {len target : ℕ} (p f : ℕ → Fp5Model)
    (hp : ∀ d ∈ List.range len, p d = if d = target then (1 : Fp5Model) else 0) :
    (List.range len).foldl (fun acc d => acc + p d * f d) 0 =
    if target < len then f target else 0 := by
  have hcongr : ∀ (l : List ℕ) (init : Fp5Model),
      (∀ d ∈ l, p d = if d = target then (1 : Fp5Model) else 0) →
      l.foldl (fun acc d => acc + p d * f d) init =
      l.foldl (fun acc d => acc + (if d = target then (1 : Fp5Model) else 0) * f d) init := by
    intro l
    induction l with
    | nil => intro init _; rfl
    | cons a tl ih =>
      intro init hl
      simp only [List.foldl_cons, hl a List.mem_cons_self]
      exact ih _ fun d hd => hl d (List.mem_cons_of_mem a hd)
  rw [hcongr _ 0 hp, foldl_range_eq_single]

private theorem foldl_ite_add_mul {α : Type*} (l : List α) (cond : α → Bool)
    (p g : α → Fp5Model) (init : Fp5Model) :
    l.foldl (fun acc d => if cond d then acc + p d * g d else acc) init =
    l.foldl (fun acc d => acc + p d * (if cond d then g d else 0)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    cases cond a
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]; exact ih _
    · simp only [↓reduceIte]; exact ih _

private theorem glM_ofNat_toNat (x : Goldilocks) : (x.toNat : Fp5Model) = glM x := by
  unfold glM
  rw [← map_natCast Fp5Model.embedHom, gl_toNat_eq_toZMod_val, ZMod.natCast_zmod_val]

/-- **Exact Boolean Evaluation of `phaseProgLutTuple`:**
For ALL `m` and ANY Boolean row `b : Fin m → Bool`, `phaseProgLutTuple (xHiOfFp5 (bitF ∘ b)) table`
evaluates directly to `phaseProgEntryAt (natOfBits b) table`! -/
theorem phaseProgLutTuple_bool_toModel {n : ℕ} (b : Fin n → Bool) (table : Array PhaseEntry) :
    let tE := phaseProgLutTuple (xHiOfFp5 (fun i => bitF (b i))) table
    let tG := phaseProgEntryAt (natOfBits b) table
    tE.1.toModel = glM tG.1 ∧ tE.2.1.toModel = glM tG.2.1 ∧
    tE.2.2.1.toModel = glM tG.2.2.1 ∧ tE.2.2.2.1.toModel = glM tG.2.2.2.1 ∧
    tE.2.2.2.2.1.toModel = glM tG.2.2.2.2.1 ∧ tE.2.2.2.2.2.toModel = glM tG.2.2.2.2.2 := by
  have hm := phaseProgLutTuple_toModel (xHiOfFp5 (fun i => bitF (b i))) table
  set xM := (xHiOfFp5 (fun i => bitF (b i))).map GoldilocksExt5.toModel
  have h2048 : phaseLutSize = 2 ^ 11 := by decide
  set d0 := natOfBits b % phaseLutSize
  set len := min table.size phaseLutSize
  have hlenLe : len ≤ 2 ^ 11 := by
    have h1 : len ≤ phaseLutSize := Nat.min_le_right table.size phaseLutSize
    omega
  have hst : (List.range 11).foldl (fun acc bit => acc + xM.getD bit 0 * (2 ^ bit : Fp5Model)) 0 =
      (d0 : Fp5Model) := by
    have hgo : ∀ k : ℕ,
        (List.range k).foldl (fun acc bit => acc + xM.getD bit 0 * (2 ^ bit : Fp5Model)) 0 =
        ((natOfBits b % 2 ^ k : ℕ) : Fp5Model) := by
      intro k
      induction k with
      | zero => simp [Nat.mod_one]
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
            show xM.getD k 0 = if (natOfBits b).testBit k then (1 : Fp5Model) else 0 from
              bitF_eq_testBit_natOfBits b k]
        have hmod : natOfBits b % 2 ^ (k + 1) =
            natOfBits b % 2 ^ k + (if (natOfBits b).testBit k then 1 else 0) * 2 ^ k := by
          have hb : (natOfBits b / 2 ^ k) % 2 = if (natOfBits b).testBit k then 1 else 0 := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hlt2 := Nat.mod_lt (natOfBits b / 2 ^ k) (by decide : 0 < 2)
            by_cases h1 : (natOfBits b / 2 ^ k) % 2 = 1
            · simp [h1]
            · simp [h1]; omega
          have h1 := Nat.div_add_mod (natOfBits b) (2 ^ k)
          have h2 := Nat.div_add_mod (natOfBits b / 2 ^ k) 2
          have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
          have hbit2 : (natOfBits b / 2 ^ k) % 2 = 0 ∨ (natOfBits b / 2 ^ k) % 2 = 1 := by
            have := Nat.mod_lt (natOfBits b / 2 ^ k) (by decide : 0 < 2); omega
          have hlt_rem : natOfBits b % 2 ^ k + (natOfBits b / 2 ^ k) % 2 * 2 ^ k < 2 ^ (k + 1) := by
            have ha := Nat.mod_lt (natOfBits b) (Nat.two_pow_pos k)
            rw [hpow]
            rcases hbit2 with h0 | h0 <;> rw [h0] <;> omega
          have hdecomp : natOfBits b = (natOfBits b % 2 ^ k + (natOfBits b / 2 ^ k) % 2 * 2 ^ k) +
              2 ^ (k + 1) * (natOfBits b / 2 ^ k / 2) := by
            calc natOfBits b
                = 2 ^ k * (natOfBits b / 2 ^ k) + natOfBits b % 2 ^ k := h1.symm
              _ = 2 ^ k * (2 * (natOfBits b / 2 ^ k / 2) + (natOfBits b / 2 ^ k) % 2) +
                    natOfBits b % 2 ^ k := by rw [h2]
              _ = (natOfBits b % 2 ^ k + (natOfBits b / 2 ^ k) % 2 * 2 ^ k) +
                    2 ^ (k + 1) * (natOfBits b / 2 ^ k / 2) := by rw [hpow]; ring
          rw [← hb]
          calc natOfBits b % 2 ^ (k + 1)
              = (natOfBits b % 2 ^ k + (natOfBits b / 2 ^ k) % 2 * 2 ^ k) % 2 ^ (k + 1) := by
                  conv_lhs => rw [hdecomp]
                  rw [Nat.add_mul_mod_self_left]
            _ = natOfBits b % 2 ^ k + (natOfBits b / 2 ^ k) % 2 * 2 ^ k := Nat.mod_eq_of_lt hlt_rem
        rw [hmod]; split_ifs <;> push_cast <;> ring
    have h11 := hgo 11
    have hd0 : natOfBits b % 2 ^ 11 = d0 := by simp only [d0, h2048]
    rw [hd0] at h11
    exact h11
  have heqAt : ∀ d ∈ List.range len, eqProdM xM 11 d = if d = d0 then (1 : Fp5Model) else 0 := fun d hd => by
    have hdLt : d < 2 ^ 11 := lt_of_lt_of_le (List.mem_range.mp hd) hlenLe
    have hq := eqProdM_bool_eq b 11 d hdLt
    have hd0 : natOfBits b % 2 ^ 11 = d0 := by simp only [d0, h2048]
    rw [hd0] at hq
    exact hq
  have hfoldCon : ∀ (f : ℕ → Fp5Model),
      (List.range len).foldl (fun acc d => acc + eqProdM xM 11 d * f d) 0 =
      if d0 < len then f d0 else 0 := fun f =>
    foldl_range_eq_single_of_eq (fun d => eqProdM xM 11 d) f heqAt
  have hglNat : ∀ x : Goldilocks, (x.toNat : Fp5Model) = glM x := glM_ofNat_toNat
  have hdnxt : (List.range len).foldl (fun acc d =>
      let e := table.getD d default
      let seqNxt := d + 1
      if e.nxt != seqNxt then
        let delta := (Goldilocks.ofNat e.nxt).sub (Goldilocks.ofNat seqNxt)
        acc + eqProdM xM 11 d * (delta.toNat : Fp5Model)
      else acc) 0 =
      if d0 < len then
        ((Goldilocks.ofNat (table.getD d0 default).nxt).toNat : Fp5Model) - ((d0 + 1 : ℕ) : Fp5Model)
      else 0 := by
    let cond (d : ℕ) : Bool := (table.getD d default).nxt != d + 1
    let gVal (d : ℕ) : Fp5Model := (((Goldilocks.ofNat (table.getD d default).nxt).sub (Goldilocks.ofNat (d + 1))).toNat : Fp5Model)
    rw [foldl_ite_add_mul (List.range len) cond (fun d => eqProdM xM 11 d) gVal 0,
        hfoldCon (fun d => if cond d then gVal d else 0)]
    by_cases hlt : d0 < len
    · simp only [hlt, ↓reduceIte]
      by_cases hne : cond d0 = true
      · simp only [hne, ↓reduceIte, gVal, hglNat]
        change glM (Goldilocks.ofNat (table.getD d0 default).nxt - Goldilocks.ofNat (d0 + 1)) = _
        rw [glM_sub, glM_ofNat, glM_ofNat]
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have heq : (table.getD d0 default).nxt = d0 + 1 := by
          dsimp only [cond] at hne; simpa [bne_iff_ne] using hne
        rw [heq, hglNat, glM_ofNat, sub_self]
    · simp only [hlt, ↓reduceIte]
  rcases hm with ⟨h1, h2, h3, h4, h5, h6⟩
  change (phaseProgLutTuple (xHiOfFp5 (fun i => bitF (b i))) table).1.toModel =
    (List.range 11).foldl (fun acc bit => acc + xM.getD bit 0 * (2 ^ bit : Fp5Model)) 0 at h1
  change (phaseProgLutTuple (xHiOfFp5 (fun i => bitF (b i))) table).2.1.toModel =
    (List.range len).foldl (fun acc d => acc + eqProdM xM 11 d * ((table.getD d default).op : Fp5Model)) 0 at h2
  change (phaseProgLutTuple (xHiOfFp5 (fun i => bitF (b i))) table).2.2.1.toModel =
    (List.range len).foldl (fun acc d => acc + eqProdM xM 11 d * ((table.getD d default).p0.toNat : Fp5Model)) 0 at h3
  change (phaseProgLutTuple (xHiOfFp5 (fun i => bitF (b i))) table).2.2.2.1.toModel =
    (List.range len).foldl (fun acc d => acc + eqProdM xM 11 d * ((table.getD d default).p1.toNat : Fp5Model)) 0 at h4
  change (phaseProgLutTuple (xHiOfFp5 (fun i => bitF (b i))) table).2.2.2.2.1.toModel =
    (List.range len).foldl (fun acc d => acc + eqProdM xM 11 d * ((table.getD d default).p2.toNat : Fp5Model)) 0 at h5
  change (phaseProgLutTuple (xHiOfFp5 (fun i => bitF (b i))) table).2.2.2.2.2.toModel =
    (List.range 11).foldl (fun acc bit => acc + xM.getD bit 0 * (2 ^ bit : Fp5Model)) 0 + 1 +
    (List.range len).foldl (fun acc d =>
      let e := table.getD d default
      let seqNxt := d + 1
      if e.nxt != seqNxt then
        let delta := (Goldilocks.ofNat e.nxt).sub (Goldilocks.ofNat seqNxt)
        acc + eqProdM xM 11 d * (delta.toNat : Fp5Model)
      else acc) 0 at h6
  rw [hst] at h1 h6
  rw [hfoldCon (fun d => ((table.getD d default).op : Fp5Model))] at h2
  rw [hfoldCon (fun d => ((table.getD d default).p0.toNat : Fp5Model))] at h3
  rw [hfoldCon (fun d => ((table.getD d default).p1.toNat : Fp5Model))] at h4
  rw [hfoldCon (fun d => ((table.getD d default).p2.toNat : Fp5Model))] at h5
  rw [hdnxt] at h6
  unfold phaseProgEntryAt
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  by_cases hlt : d0 < len
  · simp only [hlt, ↓reduceIte] at h2 h3 h4 h5 h6
    have hlt' : natOfBits b % phaseLutSize < min table.size phaseLutSize := hlt
    simp only [hlt', ↓reduceIte]
    refine ⟨by rw [h1, glM_ofNat], by rw [h2, glM_ofNat], by rw [h3, hglNat],
      by rw [h4, hglNat], by rw [h5, hglNat], ?_⟩
    rw [h6, hglNat, glM_ofNat]; push_cast; ring
  · simp only [hlt, ↓reduceIte] at h2 h3 h4 h5 h6
    have hlt' : ¬ natOfBits b % phaseLutSize < min table.size phaseLutSize := hlt
    simp only [hlt', ↓reduceIte]
    refine ⟨by rw [h1, glM_ofNat], by rw [h2, glM_zero'], by rw [h3, glM_zero'],
      by rw [h4, glM_zero'], by rw [h5, glM_zero'], ?_⟩
    rw [h6, glM_ofNat]; push_cast; ring

/-! ### `InterMatches`, Zero-Simp `im1`..`im16`, `LeafMatchesBus` & `ArrayMatchesBus` -/

/-- Executable `BusInteraction GoldilocksExt5` matches pure base-field `GlBusItem` under `betaBus`. -/
def InterMatches (betaBus : GoldilocksExt5) (inter : BusInteraction GoldilocksExt5)
    (it : GlBusItem) : Prop :=
  inter.mult.toModel = glM it.1 ∧
  inter.fp.toModel = (fpPoly it.toModel.2).eval betaBus.toModel

theorem interMatches_of_vals (betaBus : GoldilocksExt5) (m : GoldilocksExt5) (mGl : Goldilocks)
    (tag : ℕ) (vals : List GoldilocksExt5) (valsGl : List Goldilocks)
    (hm : m.toModel = glM mGl) (hv : vals.map GoldilocksExt5.toModel = valsGl.map glM) :
    InterMatches betaBus ⟨m, busFingerprint betaBus tag vals⟩ (mGl, tag, valsGl) := by
  refine ⟨hm, ?_⟩
  rw [busFingerprint_toModel_eq_fpPoly, hv]; rfl

theorem im1 {β m gM tag v0 g0} (hm : m.toModel = glM gM) (h0 : v0.toModel = glM g0) :
    InterMatches β ⟨m, busFingerprint β tag [v0]⟩ (gM, tag, [g0]) :=
  interMatches_of_vals β m gM tag [v0] [g0] hm (by simp only [List.map_cons, List.map_nil, h0])

theorem im2 {β m gM tag v0 v1 g0 g1} (hm : m.toModel = glM gM)
    (h0 : v0.toModel = glM g0) (h1 : v1.toModel = glM g1) :
    InterMatches β ⟨m, busFingerprint β tag [v0, v1]⟩ (gM, tag, [g0, g1]) :=
  interMatches_of_vals β m gM tag [v0, v1] [g0, g1] hm (by simp only [List.map_cons, List.map_nil, h0, h1])

theorem im3 {β m gM tag v0 v1 v2 g0 g1 g2} (hm : m.toModel = glM gM)
    (h0 : v0.toModel = glM g0) (h1 : v1.toModel = glM g1) (h2 : v2.toModel = glM g2) :
    InterMatches β ⟨m, busFingerprint β tag [v0, v1, v2]⟩ (gM, tag, [g0, g1, g2]) :=
  interMatches_of_vals β m gM tag [v0, v1, v2] [g0, g1, g2] hm
    (by simp only [List.map_cons, List.map_nil, h0, h1, h2])

theorem im4 {β m gM tag v0 v1 v2 v3 g0 g1 g2 g3} (hm : m.toModel = glM gM)
    (h0 : v0.toModel = glM g0) (h1 : v1.toModel = glM g1) (h2 : v2.toModel = glM g2)
    (h3 : v3.toModel = glM g3) :
    InterMatches β ⟨m, busFingerprint β tag [v0, v1, v2, v3]⟩ (gM, tag, [g0, g1, g2, g3]) :=
  interMatches_of_vals β m gM tag [v0, v1, v2, v3] [g0, g1, g2, g3] hm
    (by simp only [List.map_cons, List.map_nil, h0, h1, h2, h3])

theorem im5 {β m gM tag v0 v1 v2 v3 v4 g0 g1 g2 g3 g4} (hm : m.toModel = glM gM)
    (h0 : v0.toModel = glM g0) (h1 : v1.toModel = glM g1) (h2 : v2.toModel = glM g2)
    (h3 : v3.toModel = glM g3) (h4 : v4.toModel = glM g4) :
    InterMatches β ⟨m, busFingerprint β tag [v0, v1, v2, v3, v4]⟩ (gM, tag, [g0, g1, g2, g3, g4]) :=
  interMatches_of_vals β m gM tag [v0, v1, v2, v3, v4] [g0, g1, g2, g3, g4] hm
    (by simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4])

theorem im6 {β m gM tag v0 v1 v2 v3 v4 v5 g0 g1 g2 g3 g4 g5} (hm : m.toModel = glM gM)
    (h0 : v0.toModel = glM g0) (h1 : v1.toModel = glM g1) (h2 : v2.toModel = glM g2)
    (h3 : v3.toModel = glM g3) (h4 : v4.toModel = glM g4) (h5 : v5.toModel = glM g5) :
    InterMatches β ⟨m, busFingerprint β tag [v0, v1, v2, v3, v4, v5]⟩ (gM, tag, [g0, g1, g2, g3, g4, g5]) :=
  interMatches_of_vals β m gM tag [v0, v1, v2, v3, v4, v5] [g0, g1, g2, g3, g4, g5] hm
    (by simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5])

theorem im7 {β m gM tag v0 v1 v2 v3 v4 v5 v6 g0 g1 g2 g3 g4 g5 g6} (hm : m.toModel = glM gM)
    (h0 : v0.toModel = glM g0) (h1 : v1.toModel = glM g1) (h2 : v2.toModel = glM g2)
    (h3 : v3.toModel = glM g3) (h4 : v4.toModel = glM g4) (h5 : v5.toModel = glM g5)
    (h6 : v6.toModel = glM g6) :
    InterMatches β ⟨m, busFingerprint β tag [v0, v1, v2, v3, v4, v5, v6]⟩ (gM, tag, [g0, g1, g2, g3, g4, g5, g6]) :=
  interMatches_of_vals β m gM tag [v0, v1, v2, v3, v4, v5, v6] [g0, g1, g2, g3, g4, g5, g6] hm
    (by simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6])

theorem im11 {β m gM tag v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10}
    (hm : m.toModel = glM gM) (h0 : v0.toModel = glM g0) (h1 : v1.toModel = glM g1)
    (h2 : v2.toModel = glM g2) (h3 : v3.toModel = glM g3) (h4 : v4.toModel = glM g4)
    (h5 : v5.toModel = glM g5) (h6 : v6.toModel = glM g6) (h7 : v7.toModel = glM g7)
    (h8 : v8.toModel = glM g8) (h9 : v9.toModel = glM g9) (h10 : v10.toModel = glM g10) :
    InterMatches β ⟨m, busFingerprint β tag [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]⟩
      (gM, tag, [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10]) :=
  interMatches_of_vals β m gM tag [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
    [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10] hm
    (by simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])

theorem im16 {β m gM tag v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15}
    (hm : m.toModel = glM gM) (h0 : v0.toModel = glM g0) (h1 : v1.toModel = glM g1)
    (h2 : v2.toModel = glM g2) (h3 : v3.toModel = glM g3) (h4 : v4.toModel = glM g4)
    (h5 : v5.toModel = glM g5) (h6 : v6.toModel = glM g6) (h7 : v7.toModel = glM g7)
    (h8 : v8.toModel = glM g8) (h9 : v9.toModel = glM g9) (h10 : v10.toModel = glM g10)
    (h11 : v11.toModel = glM g11) (h12 : v12.toModel = glM g12) (h13 : v13.toModel = glM g13)
    (h14 : v14.toModel = glM g14) (h15 : v15.toModel = glM g15) :
    InterMatches β ⟨m, busFingerprint β tag [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]⟩
      (gM, tag, [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]) :=
  interMatches_of_vals β m gM tag
    [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
    [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15] hm
    (by simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15])

/-- Single rational LogUp leaf `(N, D)` matches `items : List GlBusItem` under `(α, β)`. -/
def LeafMatchesBus (α β : GoldilocksExt5) (leaf : GoldilocksExt5 × GoldilocksExt5)
    (items : List GlBusItem) : Prop :=
  (∀ it ∈ items, α.toModel - (fpPoly it.toModel.2).eval β.toModel ≠ 0) →
    leaf.2.toModel ≠ 0 ∧
    leaf.1.toModel / leaf.2.toModel =
      (items.map fun it => it.toModel.1 / (α.toModel - (fpPoly it.toModel.2).eval β.toModel)).sum

theorem leafMatches_empty (α β : GoldilocksExt5) :
    LeafMatchesBus α β emptyLeaf [] := fun _ => by
  simp [emptyLeaf, ext5_toModel_zero, ext5_toModel_one]

theorem leafMatches_one (α β : GoldilocksExt5) {i0 : BusInteraction GoldilocksExt5} {it0 : GlBusItem}
    (h0 : InterMatches β i0 it0) :
    LeafMatchesBus α β (leafOfOne α i0) [it0] := fun hne => by
  have hd0 : α.toModel - (fpPoly it0.toModel.2).eval β.toModel ≠ 0 := hne it0 List.mem_cons_self
  have hden : (α.sub i0.fp).toModel = α.toModel - (fpPoly it0.toModel.2).eval β.toModel := by
    rw [ext5_toModel_sub, h0.2]
  have hm0 : it0.toModel.1 = glM it0.1 := rfl
  unfold leafOfOne
  refine ⟨by rw [hden]; exact hd0, ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hm0]
  rw [h0.1, hden]

theorem leafMatches_two (α β : GoldilocksExt5) {i0 i1 : BusInteraction GoldilocksExt5}
    {it0 it1 : GlBusItem} (h0 : InterMatches β i0 it0) (h1 : InterMatches β i1 it1) :
    LeafMatchesBus α β (leafOfTwo α i0 i1) [it0, it1] := fun hne => by
  have hd0 : α.toModel - (fpPoly it0.toModel.2).eval β.toModel ≠ 0 := hne it0 List.mem_cons_self
  have hd1 : α.toModel - (fpPoly it1.toModel.2).eval β.toModel ≠ 0 :=
    hne it1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hden0 : (α.sub i0.fp).toModel = α.toModel - (fpPoly it0.toModel.2).eval β.toModel := by
    rw [ext5_toModel_sub, h0.2]
  have hden1 : (α.sub i1.fp).toModel = α.toModel - (fpPoly it1.toModel.2).eval β.toModel := by
    rw [ext5_toModel_sub, h1.2]
  have hm0 : it0.toModel.1 = glM it0.1 := rfl
  have hm1 : it1.toModel.1 = glM it1.1 := rfl
  unfold leafOfTwo
  have hden : ((α.sub i0.fp).mul (α.sub i1.fp)).toModel ≠ 0 := by
    rw [ext5_toModel_mul, hden0, hden1]; exact mul_ne_zero hd0 hd1
  refine ⟨hden, ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hm0, hm1,
    ext5_toModel_add, ext5_toModel_mul, h0.1, h1.1, hden0, hden1]
  field_simp [hd0, hd1]

theorem leafMatches_three (α β : GoldilocksExt5) {i0 i1 i2 : BusInteraction GoldilocksExt5}
    {it0 it1 it2 : GlBusItem}
    (h0 : InterMatches β i0 it0) (h1 : InterMatches β i1 it1) (h2 : InterMatches β i2 it2) :
    LeafMatchesBus α β (leafOfThree α i0 i1 i2) [it0, it1, it2] := fun hne => by
  have hd0 : α.toModel - (fpPoly it0.toModel.2).eval β.toModel ≠ 0 := hne it0 List.mem_cons_self
  have hd1 : α.toModel - (fpPoly it1.toModel.2).eval β.toModel ≠ 0 :=
    hne it1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hd2 : α.toModel - (fpPoly it2.toModel.2).eval β.toModel ≠ 0 :=
    hne it2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hden0 : (α.sub i0.fp).toModel = α.toModel - (fpPoly it0.toModel.2).eval β.toModel := by
    rw [ext5_toModel_sub, h0.2]
  have hden1 : (α.sub i1.fp).toModel = α.toModel - (fpPoly it1.toModel.2).eval β.toModel := by
    rw [ext5_toModel_sub, h1.2]
  have hden2 : (α.sub i2.fp).toModel = α.toModel - (fpPoly it2.toModel.2).eval β.toModel := by
    rw [ext5_toModel_sub, h2.2]
  have hm0 : it0.toModel.1 = glM it0.1 := rfl
  have hm1 : it1.toModel.1 = glM it1.1 := rfl
  have hm2 : it2.toModel.1 = glM it2.1 := rfl
  unfold leafOfThree
  have hden : (((α.sub i0.fp).mul (α.sub i1.fp)).mul (α.sub i2.fp)).toModel ≠ 0 := by
    rw [ext5_toModel_mul, ext5_toModel_mul, hden0, hden1, hden2]
    exact mul_ne_zero (mul_ne_zero hd0 hd1) hd2
  refine ⟨hden, ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hm0, hm1, hm2,
    ext5_toModel_add, ext5_toModel_mul, h0.1, h1.1, h2.1, hden0, hden1, hden2]
  field_simp [hd0, hd1, hd2]
  ring

/-- Array of `n` rational LogUp leaves `(N_j, D_j)` matching `items : List GlBusItem` under `(α, β)`. -/
structure ArrayMatchesBus (α β : GoldilocksExt5) (arr : Array (GoldilocksExt5 × GoldilocksExt5))
    (n : ℕ) (items : List GlBusItem) : Prop where
  size_eq : arr.size = n
  sum_eq  : (∀ it ∈ items, α.toModel - (fpPoly it.toModel.2).eval β.toModel ≠ 0) →
    (∀ j < n, arr[j]!.2.toModel ≠ 0) ∧
    (∑ j : Fin n, arr[j.val]!.1.toModel / arr[j.val]!.2.toModel) =
      (items.map fun it => it.toModel.1 / (α.toModel - (fpPoly it.toModel.2).eval β.toModel)).sum

theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List Fp5Model) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem arrayMatches_replicate_empty (α β : GoldilocksExt5) (k : ℕ) :
    ArrayMatchesBus α β (Array.replicate k emptyLeaf) k [] := by
  refine ⟨Array.size_replicate, fun _ => ⟨fun j hj => ?_, ?_⟩⟩
  · rw [getElem!_pos _ j (by simp [hj]), Array.getElem_replicate]
    exact (leafMatches_empty α β (by simp)).1
  · simp only [List.map_nil, List.sum_nil]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [getElem!_pos _ j.val (by simp [j.isLt]), Array.getElem_replicate]
    exact (leafMatches_empty α β (by simp)).2

theorem arrayMatches_singleton (α β : GoldilocksExt5) {l : GoldilocksExt5 × GoldilocksExt5}
    {its : List GlBusItem} (hl : LeafMatchesBus α β l its) :
    ArrayMatchesBus α β #[l] 1 its := by
  refine ⟨rfl, fun hne => ?_⟩
  obtain ⟨hd, hq⟩ := hl hne
  refine ⟨fun j hj => ?_, ?_⟩
  · have hj0 : j = 0 := by omega
    subst hj0
    exact hd
  · rw [Fin.sum_univ_one]
    exact hq

theorem arrayMatches_append (α β : GoldilocksExt5)
    {a b : Array (GoldilocksExt5 × GoldilocksExt5)} {n1 n2 : ℕ} {i1 i2 : List GlBusItem}
    (ha : ArrayMatchesBus α β a n1 i1) (hb : ArrayMatchesBus α β b n2 i2) :
    ArrayMatchesBus α β (a ++ b) (n1 + n2) (i1 ++ i2) := by
  have haSz := ha.size_eq; have hbSz := hb.size_eq
  refine ⟨by rw [Array.size_append, haSz, hbSz], fun hne => ?_⟩
  obtain ⟨hda, hqa⟩ := ha.sum_eq fun it hit => hne it (List.mem_append_left _ hit)
  obtain ⟨hdb, hqb⟩ := hb.sum_eq fun it hit => hne it (List.mem_append_right _ hit)
  have hgetL : ∀ j (hj : j < n1), (a ++ b)[j]! = a[j]! := fun j hj => by
    rw [getElem!_pos (a ++ b) j (by rw [Array.size_append, haSz, hbSz]; omega),
        Array.getElem_append_left (by omega), ← getElem!_pos a j (by omega)]
  have hgetR : ∀ j (hj : j < n2), (a ++ b)[n1 + j]! = b[j]! := fun j hj => by
    rw [getElem!_pos (a ++ b) (n1 + j) (by rw [Array.size_append, haSz, hbSz]; omega),
        Array.getElem_append_right (by omega)]
    have hidx : n1 + j - a.size = j := by omega
    simp only [hidx]
    exact (getElem!_pos b j (by omega)).symm
  refine ⟨fun j hj => ?_, ?_⟩
  · by_cases h1 : j < n1
    · rw [hgetL j h1]; exact hda j h1
    · have h2 : j - n1 < n2 := by omega
      have heq : n1 + (j - n1) = j := by omega
      rw [← heq, hgetR (j - n1) h2]; exact hdb (j - n1) h2
  · rw [Fin.sum_univ_add, List.map_append, List.sum_append, ← hqa, ← hqb]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ => by rw [Fin.val_castAdd, hgetL j.val j.isLt])
      (Finset.sum_congr rfl fun j _ => by rw [Fin.val_natAdd, hgetR j.val j.isLt])

theorem arrayMatches_ofFn (α β : GoldilocksExt5) (n : ℕ)
    (f : Fin n → GoldilocksExt5 × GoldilocksExt5) (its : Fin n → List GlBusItem)
    (hf : ∀ j : Fin n, LeafMatchesBus α β (f j) (its j)) :
    ArrayMatchesBus α β (Array.ofFn f) n ((List.finRange n).flatMap its) := by
  refine ⟨Array.size_ofFn, fun hne => ?_⟩
  have hAt : ∀ j : Fin n, (f j).2.toModel ≠ 0 ∧
      (f j).1.toModel / (f j).2.toModel =
        ((its j).map fun it => it.toModel.1 / (α.toModel - (fpPoly it.toModel.2).eval β.toModel)).sum :=
    fun j => hf j fun it hit => hne it (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hit⟩)
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [getElem!_pos _ j (by simp [hj]), Array.getElem_ofFn]; exact (hAt ⟨j, hj⟩).1
  · rw [List.map_flatMap, list_sum_flatMap]
    have hsum : ∑ j : Fin n, (Array.ofFn f)[j.val]!.1.toModel / (Array.ofFn f)[j.val]!.2.toModel =
        ∑ j : Fin n, ((its j).map fun it => it.toModel.1 / (α.toModel - (fpPoly it.toModel.2).eval β.toModel)).sum :=
      Finset.sum_congr rfl fun j _ => by
        rw [getElem!_pos _ j.val (by simp [j.isLt]), Array.getElem_ofFn]; exact (hAt j).2
    rw [hsum, Fin.sum_univ_def]

theorem arrayMatches_congr_len (α β : GoldilocksExt5) {arr : Array (GoldilocksExt5 × GoldilocksExt5)}
    {n1 n2 : ℕ} {its : List GlBusItem} (hn : n1 = n2) (h : ArrayMatchesBus α β arr n1 its) :
    ArrayMatchesBus α β arr n2 its := hn ▸ h

theorem arrayMatches_eq (α β : GoldilocksExt5) {arr : Array (GoldilocksExt5 × GoldilocksExt5)}
    {n1 n2 : ℕ} {i1 i2 : List GlBusItem}
    (h : ArrayMatchesBus α β arr n1 i1) (hn : n1 = n2) (hi : i1 = i2) :
    ArrayMatchesBus α β arr n2 i2 := hn ▸ hi ▸ h

theorem am_arr2 {α β l0 l1 i0 i1}
    (h0 : LeafMatchesBus α β l0 i0) (h1 : LeafMatchesBus α β l1 i1) :
    ArrayMatchesBus α β #[l0, l1] 2 (i0 ++ i1) :=
  arrayMatches_append α β (arrayMatches_singleton α β h0) (arrayMatches_singleton α β h1)

theorem am_arr3 {α β l0 l1 l2 i0 i1 i2}
    (h0 : LeafMatchesBus α β l0 i0) (h1 : LeafMatchesBus α β l1 i1) (h2 : LeafMatchesBus α β l2 i2) :
    ArrayMatchesBus α β #[l0, l1, l2] 3 (i0 ++ i1 ++ i2) :=
  arrayMatches_append α β (am_arr2 h0 h1) (arrayMatches_singleton α β h2)

theorem am_arr4 {α β l0 l1 l2 l3 i0 i1 i2 i3}
    (h0 : LeafMatchesBus α β l0 i0) (h1 : LeafMatchesBus α β l1 i1)
    (h2 : LeafMatchesBus α β l2 i2) (h3 : LeafMatchesBus α β l3 i3) :
    ArrayMatchesBus α β #[l0, l1, l2, l3] 4 (i0 ++ i1 ++ i2 ++ i3) :=
  arrayMatches_append α β (am_arr3 h0 h1 h2) (arrayMatches_singleton α β h3)

theorem am_arr5 {α β l0 l1 l2 l3 l4 i0 i1 i2 i3 i4}
    (h0 : LeafMatchesBus α β l0 i0) (h1 : LeafMatchesBus α β l1 i1)
    (h2 : LeafMatchesBus α β l2 i2) (h3 : LeafMatchesBus α β l3 i3) (h4 : LeafMatchesBus α β l4 i4) :
    ArrayMatchesBus α β #[l0, l1, l2, l3, l4] 5 (i0 ++ i1 ++ i2 ++ i3 ++ i4) :=
  arrayMatches_append α β (am_arr4 h0 h1 h2 h3) (arrayMatches_singleton α β h4)

theorem am_arr8 {α β l0 l1 l2 l3 l4 l5 l6 l7 i0 i1 i2 i3 i4 i5 i6 i7}
    (h0 : LeafMatchesBus α β l0 i0) (h1 : LeafMatchesBus α β l1 i1)
    (h2 : LeafMatchesBus α β l2 i2) (h3 : LeafMatchesBus α β l3 i3)
    (h4 : LeafMatchesBus α β l4 i4) (h5 : LeafMatchesBus α β l5 i5)
    (h6 : LeafMatchesBus α β l6 i6) (h7 : LeafMatchesBus α β l7 i7) :
    ArrayMatchesBus α β #[l0, l1, l2, l3, l4, l5, l6, l7] 8
      (i0 ++ i1 ++ i2 ++ i3 ++ i4 ++ i5 ++ i6 ++ i7) :=
  arrayMatches_append α β (arrayMatches_append α β (arrayMatches_append α β (am_arr5 h0 h1 h2 h3 h4)
    (arrayMatches_singleton α β h5)) (arrayMatches_singleton α β h6)) (arrayMatches_singleton α β h7)

theorem am_arr12 {α β l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11}
    (h0 : LeafMatchesBus α β l0 i0) (h1 : LeafMatchesBus α β l1 i1)
    (h2 : LeafMatchesBus α β l2 i2) (h3 : LeafMatchesBus α β l3 i3)
    (h4 : LeafMatchesBus α β l4 i4) (h5 : LeafMatchesBus α β l5 i5)
    (h6 : LeafMatchesBus α β l6 i6) (h7 : LeafMatchesBus α β l7 i7)
    (h8 : LeafMatchesBus α β l8 i8) (h9 : LeafMatchesBus α β l9 i9)
    (h10 : LeafMatchesBus α β l10 i10) (h11 : LeafMatchesBus α β l11 i11) :
    ArrayMatchesBus α β #[l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11] 12
      (i0 ++ i1 ++ i2 ++ i3 ++ i4 ++ i5 ++ i6 ++ i7 ++ i8 ++ i9 ++ i10 ++ i11) :=
  arrayMatches_append α β (arrayMatches_append α β (arrayMatches_append α β (arrayMatches_append α β
    (am_arr8 h0 h1 h2 h3 h4 h5 h6 h7)
    (arrayMatches_singleton α β h8)) (arrayMatches_singleton α β h9))
    (arrayMatches_singleton α β h10)) (arrayMatches_singleton α β h11)

/-- Interaction-array bridge for `gCallLeaves` (`34`) and `b2FinLeaves` (`32`), matching a `List GlBusItem` directly! -/
structure BusArrMatchesL (β : GoldilocksExt5) (arr : Array (BusInteraction GoldilocksExt5))
    (n : ℕ) (items : List GlBusItem) : Prop where
  size_eq : arr.size = n
  len_eq  : items.length = n
  at_eq   : ∀ j : Fin n, InterMatches β arr[j.val]! items[j.val]!

private theorem busArrMatchesL_ofFn (β : GoldilocksExt5) (n : ℕ)
    (f : Fin n → BusInteraction GoldilocksExt5) (g : Fin n → GlBusItem)
    (hf : ∀ j : Fin n, InterMatches β (f j) (g j)) :
    BusArrMatchesL β (Array.ofFn f) n ((List.finRange n).map g) :=
  ⟨Array.size_ofFn, by simp, fun j => by
    rw [getElem!_pos _ j.val (by simp [j.isLt]), Array.getElem_ofFn,
        getElem!_pos _ j.val (by simp [j.isLt]), List.getElem_map, List.getElem_finRange]
    exact hf j⟩

private theorem busArrMatchesL_append (β : GoldilocksExt5)
    {a b : Array (BusInteraction GoldilocksExt5)} {n1 n2 : ℕ} {i1 i2 : List GlBusItem}
    (ha : BusArrMatchesL β a n1 i1) (hb : BusArrMatchesL β b n2 i2) :
    BusArrMatchesL β (a ++ b) (n1 + n2) (i1 ++ i2) := by
  have haSz := ha.size_eq; have hbSz := hb.size_eq
  have haLen := ha.len_eq; have hbLen := hb.len_eq
  refine ⟨by rw [Array.size_append, haSz, hbSz], by rw [List.length_append, haLen, hbLen], fun j => ?_⟩
  by_cases h : j.val < n1
  · rw [getElem!_pos (a ++ b) j.val (by rw [Array.size_append, haSz, hbSz]; omega),
        Array.getElem_append_left (by omega), ← getElem!_pos a j.val (by omega),
        getElem!_pos (i1 ++ i2) j.val (by rw [List.length_append, haLen, hbLen]; omega),
        List.getElem_append_left (by omega), ← getElem!_pos i1 j.val (by omega)]
    exact ha.at_eq ⟨j.val, h⟩
  · rw [getElem!_pos (a ++ b) j.val (by rw [Array.size_append, haSz, hbSz]; omega),
        Array.getElem_append_right (by omega),
        getElem!_pos (i1 ++ i2) j.val (by rw [List.length_append, haLen, hbLen]; omega),
        List.getElem_append_right (by omega)]
    have h1 : j.val - a.size = j.val - n1 := by omega
    have h2 : j.val - i1.length = j.val - n1 := by omega
    simp only [h1, h2]
    rw [← getElem!_pos b (j.val - n1) (by omega), ← getElem!_pos i2 (j.val - n1) (by omega)]
    exact hb.at_eq ⟨j.val - n1, by omega⟩

private theorem busArrMatchesL_pair (β : GoldilocksExt5)
    {x0 x1 : BusInteraction GoldilocksExt5} {i0 i1 : GlBusItem}
    (h0 : InterMatches β x0 i0) (h1 : InterMatches β x1 i1) :
    BusArrMatchesL β #[x0, x1] 2 [i0, i1] :=
  ⟨rfl, rfl, fun j => by fin_cases j <;> assumption⟩

private theorem list_finRange_34_eq (l : List GlBusItem) (hl : l.length = 34) :
    ((List.finRange 13).flatMap fun j => [l[2 * j.val]!, l[2 * j.val + 1]!]) ++
    [l[26]!, l[27]!, l[28]!] ++ [l[29]!, l[30]!, l[31]!] ++ [l[32]!, l[33]!] = l := by
  have hmap : ((List.finRange 13).flatMap fun j => [l[2 * j.val]!, l[2 * j.val + 1]!]) ++
      [l[26]!, l[27]!, l[28]!] ++ [l[29]!, l[30]!, l[31]!] ++ [l[32]!, l[33]!] =
      (List.finRange 34).map (fun k => l[k.val]!) := by
    simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, Fin.val_zero, Fin.val_succ]
  rw [hmap]
  apply List.ext_getElem (by simp [hl])
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
  rw [getElem!_pos l i hi2]

private theorem list_finRange_32_eq (l : List GlBusItem) (hl : l.length = 32) :
    ((List.finRange 13).flatMap fun j => [l[2 * j.val]!, l[2 * j.val + 1]!]) ++
    [l[26]!, l[27]!, l[28]!] ++ [l[29]!, l[30]!, l[31]!] = l := by
  have hmap : ((List.finRange 13).flatMap fun j => [l[2 * j.val]!, l[2 * j.val + 1]!]) ++
      [l[26]!, l[27]!, l[28]!] ++ [l[29]!, l[30]!, l[31]!] =
      (List.finRange 32).map (fun k => l[k.val]!) := by
    simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, Fin.val_zero, Fin.val_succ]
  rw [hmap]
  apply List.ext_getElem (by simp [hl])
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
  rw [getElem!_pos l i hi2]

private theorem pack34_matches (α β : GoldilocksExt5)
    {xs : Array (BusInteraction GoldilocksExt5)} {its : List GlBusItem}
    (hxs : BusArrMatchesL β xs 34 its) :
    ArrayMatchesBus α β
      ((Array.ofFn (n := 13) fun j => leafOfTwo α xs[2 * j.val]! xs[2 * j.val + 1]!) ++
       #[leafOfThree α xs[26]! xs[27]! xs[28]!,
         leafOfThree α xs[29]! xs[30]! xs[31]!,
         leafOfTwo α xs[32]! xs[33]!])
      16 its := by
  have h13 := arrayMatches_ofFn α β 13
    (fun j => leafOfTwo α xs[2 * j.val]! xs[2 * j.val + 1]!)
    (fun j => [its[2 * j.val]!, its[2 * j.val + 1]!])
    (fun j => leafMatches_two α β (hxs.at_eq ⟨2 * j.val, by omega⟩) (hxs.at_eq ⟨2 * j.val + 1, by omega⟩))
  have h3 := am_arr3
    (leafMatches_three α β (hxs.at_eq ⟨26, by decide⟩) (hxs.at_eq ⟨27, by decide⟩) (hxs.at_eq ⟨28, by decide⟩))
    (leafMatches_three α β (hxs.at_eq ⟨29, by decide⟩) (hxs.at_eq ⟨30, by decide⟩) (hxs.at_eq ⟨31, by decide⟩))
    (leafMatches_two α β (hxs.at_eq ⟨32, by decide⟩) (hxs.at_eq ⟨33, by decide⟩))
  have hcat := arrayMatches_congr_len α β (n2 := 16) (by decide) (arrayMatches_append α β h13 h3)
  rw [← list_finRange_34_eq its hxs.len_eq]
  simpa only [List.append_assoc] using hcat

private theorem pack32_plus1_matches (α β : GoldilocksExt5)
    {xs : Array (BusInteraction GoldilocksExt5)} {its i15 : List GlBusItem}
    {l15 : GoldilocksExt5 × GoldilocksExt5}
    (hxs : BusArrMatchesL β xs 32 its) (hl15 : LeafMatchesBus α β l15 i15) :
    ArrayMatchesBus α β
      ((Array.ofFn (n := 13) fun j => leafOfTwo α xs[2 * j.val]! xs[2 * j.val + 1]!) ++
       #[leafOfThree α xs[26]! xs[27]! xs[28]!,
         leafOfThree α xs[29]! xs[30]! xs[31]!, l15])
      16 (its ++ i15) := by
  have h13 := arrayMatches_ofFn α β 13
    (fun j => leafOfTwo α xs[2 * j.val]! xs[2 * j.val + 1]!)
    (fun j => [its[2 * j.val]!, its[2 * j.val + 1]!])
    (fun j => leafMatches_two α β (hxs.at_eq ⟨2 * j.val, by omega⟩) (hxs.at_eq ⟨2 * j.val + 1, by omega⟩))
  have h3 := am_arr3
    (leafMatches_three α β (hxs.at_eq ⟨26, by decide⟩) (hxs.at_eq ⟨27, by decide⟩) (hxs.at_eq ⟨28, by decide⟩))
    (leafMatches_three α β (hxs.at_eq ⟨29, by decide⟩) (hxs.at_eq ⟨30, by decide⟩) (hxs.at_eq ⟨31, by decide⟩))
    hl15
  have hcat := arrayMatches_congr_len α β (n2 := 16) (by decide) (arrayMatches_append α β h13 h3)
  rw [← list_finRange_32_eq its hxs.len_eq]
  simpa only [List.append_assoc] using hcat

/-! ## 2. Pure Base-Field Bus Item Definitions & 16-Leaf Matching (All 22 Modes) -/

/-- Pure base-field bus items for `s_G` (`34` items, width `≤ 6`). -/
def gCallBusItems (xHi : Array Goldilocks) (w : MacroRow Goldilocks) (sIn : ShiftIn Goldilocks) :
    List GlBusItem :=
  let c128 : Goldilocks := Goldilocks.ofNat 128
  let cs := computeGCarries inv2_32Base w sIn
  let step1 : List GlBusItem := (List.finRange 8).map fun j =>
    (1, tagXor, [sIn.dIn j, gA1 w j, gD1 w ⟨(j.val + 4) % 8, Nat.mod_lt _ (by decide)⟩])
  let step2 : List GlBusItem := (List.finRange 8).map fun j =>
    (1, tagXor, [sIn.bIn j, gC1 w j, gB1 w ⟨(j.val + 5) % 8, Nat.mod_lt _ (by decide)⟩])
  let step3 : List GlBusItem := (List.finRange 8).map fun j =>
    (1, tagXor, [gD1 w j, gA2 w j, gD2 w ⟨(j.val + 6) % 8, Nat.mod_lt _ (by decide)⟩])
  let step4 : List GlBusItem := (List.finRange 8).map fun j =>
    let jPrev : Fin 8 := ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩
    let wj := (gB2 w j - gSplitT w jPrev) * inv2Base + c128 * gSplitT w j
    (1, tagXor, [gB1 w j, gC2 w j, wj])
  step1 ++ step2 ++ step3 ++ step4 ++
    [(1, tagCarry4, [cs.cLo1, cs.cHi1, cs.cLo3, cs.cHi3]),
     (1, tagMsgPair, [halfRoundOfBits xHi, laneOfBits xHi, gXLo w, gXHi w, gYLo w, gYHi w])]

theorem gCallBusItems_bounds (xHi : Array Goldilocks) (w : MacroRow Goldilocks) (sIn : ShiftIn Goldilocks) :
    (gCallBusItems xHi w sIn).length ≤ 35 ∧ ∀ it ∈ gCallBusItems xHi w sIn, it.2.2.length ≤ 11 := by
  unfold gCallBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl) <;> simp

theorem gCallLeaves_matches {n : ℕ} (alphaLu betaBus : GoldilocksExt5)
    (b : Fin n → Bool) (w : MacroRow Goldilocks) (sIn : ShiftIn Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (gCallLeaves alphaLu betaBus (xHiOfFp5 (fun i => bitF (b i)))
        (mapMacroRow GoldilocksExt5.embed w) (embedShiftIn sIn))
      16 (gCallBusItems (xHiOfBool b) w sIn) := by
  have hc := computeGCarries_embed_toModel w sIn
  unfold gCallLeaves gCallInteractions gCallBusItems
  refine pack34_matches alphaLu betaBus
    (busArrMatchesL_append betaBus (busArrMatchesL_append betaBus
      (busArrMatchesL_append betaBus (busArrMatchesL_append betaBus
        (busArrMatchesL_ofFn betaBus 8 _ _ fun _ => im3 m1 mE mE mE)
        (busArrMatchesL_ofFn betaBus 8 _ _ fun _ => im3 m1 mE mE mE))
        (busArrMatchesL_ofFn betaBus 8 _ _ fun _ => im3 m1 mE mE mE))
        (busArrMatchesL_ofFn betaBus 8 _ _ fun j => im3 m1 mE mE
          (mAdd (mMul (mSub mE (gSplitT_embed_toModel w _)) ext5_toModel_inv2_gl)
            (mMul (mN 128) (gSplitT_embed_toModel w j)))))
      (busArrMatchesL_pair betaBus
        (im4 m1 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
        (im6 m1 (halfRoundOfBits_bool_toModel b) (laneOfBits_bool_toModel b) mE mE mE mE)))

/-- Pure base-field bus items for `s_B_init` (`16` items, width `≤ 7`). -/
def b2InitBusItems (xHi : Array Goldilocks) (w : MacroRow Goldilocks) : List GlBusItem :=
  let hInit := halfRoundOfBits xHi
  let lane := laneOfBits xHi
  let laneP1 := laneRotP1OfBits xHi
  let eL1 := eqLane ⟨1, by decide⟩ (xHi.getD 0 0) (xHi.getD 1 0)
  let tLo32 := b2InitTLo32 w
  let f0 := b2InitF0 w
  let a2s : List GlBusItem := (List.finRange 4).flatMap fun k =>
    [(1, tagXor, [gA2 w ⟨2 * k.val, by omega⟩, 0, gA2 w ⟨2 * k.val, by omega⟩]),
     (1, tagXor, [gA2 w ⟨2 * k.val + 1, by omega⟩, 0, gA2 w ⟨2 * k.val + 1, by omega⟩])]
  let iv4s : List GlBusItem := (List.finRange 4).flatMap fun k =>
    [(eL1, tagXor, [ivByteBase 4 ⟨k.val, by omega⟩, b2InitTLoByte w k, gD2 w ⟨k.val, by omega⟩])]
  a2s ++ iv4s ++
    [(1, tagB2In, [hInit, lane, 0, lo32 (gA2 w), hi32 (gA2 w), tLo32, f0]),
     (1, tagB2In, [hInit, laneP1, 1, lo32 (gB2 w), hi32 (gB2 w), tLo32, f0]),
     (-1, tagB2HCarry, [hInit, lane, 0, lo32 (gA2 w), hi32 (gA2 w)]),
     (-1, tagB2HCarry, [hInit, laneP1, 1, lo32 (gB2 w), hi32 (gB2 w)])]

theorem b2InitBusItems_bounds (xHi : Array Goldilocks) (w : MacroRow Goldilocks) :
    (b2InitBusItems xHi w).length ≤ 35 ∧ ∀ it ∈ b2InitBusItems xHi w, it.2.2.length ≤ 11 := by
  unfold b2InitBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ((⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩) | (rfl | rfl | rfl | rfl)) <;> simp

theorem b2InitLeaves_matches {n : ℕ} (alphaLu betaBus : GoldilocksExt5)
    (b : Fin n → Bool) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (b2InitLeaves alphaLu betaBus (xHiOfFp5 (fun i => bitF (b i))) (mapMacroRow GoldilocksExt5.embed w))
      16 (b2InitBusItems (xHiOfBool b) w) := by
  unfold b2InitLeaves b2InitBusItems
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_append alphaLu betaBus
        (arrayMatches_append alphaLu betaBus
          (arrayMatches_ofFn alphaLu betaBus 4 _ _ fun _ =>
            leafMatches_two alphaLu betaBus (im3 m1 mE m0 mE) (im3 m1 mE m0 mE))
          (arrayMatches_ofFn alphaLu betaBus 4 _ _ fun _ =>
            leafMatches_one alphaLu betaBus (im3 (eqLane_bool_toModel b ⟨1, by decide⟩) (ext5_toModel_ivByte_gl _ _) mE mE)))
        (am_arr2
          (leafMatches_two alphaLu betaBus
            (im7 m1 (halfRoundOfBits_bool_toModel b) (laneOfBits_bool_toModel b) m0
              (lo32_embed_toModel (gA2 w)) (hi32_embed_toModel (gA2 w)) (b2InitTLo32_embed_toModel w) mE)
            (im7 m1 (halfRoundOfBits_bool_toModel b) (laneRotP1OfBits_bool_toModel b) m1
              (lo32_embed_toModel (gB2 w)) (hi32_embed_toModel (gB2 w)) (b2InitTLo32_embed_toModel w) mE))
          (leafMatches_two alphaLu betaBus
            (im5 (mNeg m1) (halfRoundOfBits_bool_toModel b) (laneOfBits_bool_toModel b) m0
              (lo32_embed_toModel (gA2 w)) (hi32_embed_toModel (gA2 w)))
            (im5 (mNeg m1) (halfRoundOfBits_bool_toModel b) (laneRotP1OfBits_bool_toModel b) m1
              (lo32_embed_toModel (gB2 w)) (hi32_embed_toModel (gB2 w))))))
      (arrayMatches_replicate_empty alphaLu betaBus 6))
    (by decide) (by simp only [List.append_nil, List.cons_append, List.nil_append, List.append_assoc]; rfl)

/-- Pure base-field bus items for `s_B_fin` (`35` items, width `≤ 6`). -/
def b2FinBusItems (xHi : Array Goldilocks) (w : MacroRow Goldilocks) (sIn : ShiftIn Goldilocks) :
    List GlBusItem :=
  let hInit := halfRoundOfBits xHi - Goldilocks.ofNat 25
  let lane := laneOfBits xHi
  let x0 : List GlBusItem := (List.finRange 8).map fun j => (1, tagXor, [sIn.aIn j, sIn.cIn j, b2FinT0 w j])
  let x1 : List GlBusItem := (List.finRange 8).map fun j => (1, tagXor, [sIn.bIn j, sIn.dIn j, b2FinT1 w j])
  let x2 : List GlBusItem := (List.finRange 8).map fun j => (1, tagXor, [b2FinHInLo w j, b2FinT0 w j, b2FinHOutLo w j])
  let x3 : List GlBusItem := (List.finRange 8).map fun j => (1, tagXor, [b2FinHInHi w j, b2FinT1 w j, b2FinHOutHi w j])
  x0 ++ x1 ++ x2 ++ x3 ++
    [(1, tagB2HCarry, [hInit, lane, 0, lo32 (b2FinHInLo w), hi32 (b2FinHInLo w)]),
     (1, tagB2HCarry, [hInit, lane, 1, lo32 (b2FinHInHi w), hi32 (b2FinHInHi w)]),
     (-(w 0 17), tagB2Out, [hInit, lane, lo32 (b2FinHOutLo w), hi32 (b2FinHOutLo w),
       lo32 (b2FinHOutHi w), hi32 (b2FinHOutHi w)])]

theorem b2FinBusItems_bounds (xHi : Array Goldilocks) (w : MacroRow Goldilocks) (sIn : ShiftIn Goldilocks) :
    (b2FinBusItems xHi w sIn).length ≤ 35 ∧ ∀ it ∈ b2FinBusItems xHi w sIn, it.2.2.length ≤ 11 := by
  unfold b2FinBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | (rfl | rfl | rfl) <;> simp

theorem b2FinLeaves_matches {n : ℕ} (alphaLu betaBus : GoldilocksExt5)
    (b : Fin n → Bool) (w : MacroRow Goldilocks) (sIn : ShiftIn Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (b2FinLeaves alphaLu betaBus (xHiOfFp5 (fun i => bitF (b i)))
        (mapMacroRow GoldilocksExt5.embed w) (embedShiftIn sIn))
      16 (b2FinBusItems (xHiOfBool b) w sIn) := by
  unfold b2FinLeaves b2FinBusItems
  have hhInit := mSub (halfRoundOfBits_bool_toModel b) (mN 25)
  refine pack32_plus1_matches alphaLu betaBus
    (busArrMatchesL_append betaBus (busArrMatchesL_append betaBus (busArrMatchesL_append betaBus
      (busArrMatchesL_ofFn betaBus 8 _ _ fun _ => im3 m1 mE mE mE)
      (busArrMatchesL_ofFn betaBus 8 _ _ fun _ => im3 m1 mE mE mE))
      (busArrMatchesL_ofFn betaBus 8 _ _ fun _ => im3 m1 mE mE mE))
      (busArrMatchesL_ofFn betaBus 8 _ _ fun _ => im3 m1 mE mE mE))
    (leafMatches_three alphaLu betaBus
      (im5 m1 hhInit (laneOfBits_bool_toModel b) m0 (lo32_embed_toModel (b2FinHInLo w)) (hi32_embed_toModel (b2FinHInLo w)))
      (im5 m1 hhInit (laneOfBits_bool_toModel b) m1 (lo32_embed_toModel (b2FinHInHi w)) (hi32_embed_toModel (b2FinHInHi w)))
      (im6 (mNeg mE) hhInit (laneOfBits_bool_toModel b) (lo32_embed_toModel (b2FinHOutLo w))
        (hi32_embed_toModel (b2FinHOutLo w)) (lo32_embed_toModel (b2FinHOutHi w)) (hi32_embed_toModel (b2FinHOutHi w))))

/-- Pure base-field bus items for `s_E` (`WhirVerAir` `ext5DagLeaves`, `15` items, width `≤ 6`). -/
def ext5DagBusItems (w : MacroRow Goldilocks) : List GlBusItem :=
  let invM := ext5InvMode w
  let norm := (1 : Goldilocks) - invM
  let ov (r : Fin 5) := norm * w 0 ⟨15 + r.val, by omega⟩ + invM * w 0 ⟨5 + r.val, by omega⟩
  let bank0 : List GlBusItem :=
    [(1, tagExt5Bus, [w 3 3, w 0 0, w 0 1, w 0 2, w 0 3, w 0 4]),
     (norm, tagExt5Bus, [w 3 6, w 0 5, w 0 6, w 0 7, w 0 8, w 0 9]),
     (norm, tagExt5Bus, [w 3 9, w 0 10, w 0 11, w 0 12, w 0 13, w 0 14]),
     (-(w 3 0), tagExt5Bus, [w 3 12, ov 0, ov 1, ov 2, ov 3, ov 4])]
  let bankK (k : Fin 2) : List GlBusItem :=
    let bk : Fin 4 := ⟨k.val + 1, by omega⟩
    [(norm, tagExt5Bus, [w 3 ⟨4 + k.val, by omega⟩, w bk 0, w bk 1, w bk 2, w bk 3, w bk 4]),
     (norm, tagExt5Bus, [w 3 ⟨7 + k.val, by omega⟩, w bk 5, w bk 6, w bk 7, w bk 8, w bk 9]),
     (norm, tagExt5Bus, [w 3 ⟨10 + k.val, by omega⟩, w bk 10, w bk 11, w bk 12, w bk 13, w bk 14]),
     (-(norm * w 3 ⟨k.val + 1, by omega⟩), tagExt5Bus,
       [w 3 ⟨13 + k.val, by omega⟩, w bk 15, w bk 16, w bk 17, w bk 18, w bk 19])]
  let tdOp0 := norm * w 3 9 + invM * Goldilocks.ofNat dagInvSentinel
  let tbOp0 := norm * w 3 6
  bank0 ++ bankK 0 ++ bankK 1 ++
    [(1, tagDagOp, [w 3 3, tbOp0, tdOp0, w 3 12]),
     (norm, tagDagOp, [w 3 4, w 3 7, w 3 10, w 3 13]),
     (norm, tagDagOp, [w 3 5, w 3 8, w 3 11, w 3 14])]

theorem ext5DagBusItems_bounds (w : MacroRow Goldilocks) :
    (ext5DagBusItems w).length ≤ 35 ∧ ∀ it ∈ ext5DagBusItems w, it.2.2.length ≤ 16 := by
  unfold ext5DagBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl) <;> simp

theorem ext5DagLeaves_matches (alphaLu betaBus : GoldilocksExt5) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (ext5DagLeaves alphaLu betaBus (mapMacroRow GoldilocksExt5.embed w))
      16 (ext5DagBusItems w) := by
  unfold ext5DagLeaves ext5DagBusItems
  have hnorm : (GoldilocksExt5.one.sub (ext5InvMode (mapMacroRow GoldilocksExt5.embed w))).toModel =
      glM ((1 : Goldilocks) - ext5InvMode w) := mSub m1 mE
  have hov : ∀ r : Fin 5,
      (((GoldilocksExt5.one.sub (ext5InvMode (mapMacroRow GoldilocksExt5.embed w))).mul
          (mapMacroRow GoldilocksExt5.embed w 0 ⟨15 + r.val, by omega⟩)).add
       ((ext5InvMode (mapMacroRow GoldilocksExt5.embed w)).mul
          (mapMacroRow GoldilocksExt5.embed w 0 ⟨5 + r.val, by omega⟩))).toModel =
      glM (((1 : Goldilocks) - ext5InvMode w) * w 0 ⟨15 + r.val, by omega⟩ +
        ext5InvMode w * w 0 ⟨5 + r.val, by omega⟩) := fun _ => mAdd (mMul hnorm mE) (mMul mE mE)
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_append alphaLu betaBus
        (arrayMatches_append alphaLu betaBus
          (arrayMatches_append alphaLu betaBus
            (am_arr2
              (leafMatches_two alphaLu betaBus (im6 m1 mE mE mE mE mE mE) (im6 hnorm mE mE mE mE mE mE))
              (leafMatches_two alphaLu betaBus (im6 hnorm mE mE mE mE mE mE)
                (im6 (mNeg mE) mE (hov 0) (hov 1) (hov 2) (hov 3) (hov 4))))
            (am_arr2
              (leafMatches_two alphaLu betaBus (im6 hnorm mE mE mE mE mE mE) (im6 hnorm mE mE mE mE mE mE))
              (leafMatches_two alphaLu betaBus (im6 hnorm mE mE mE mE mE mE) (im6 (mNeg (mMul hnorm mE)) mE mE mE mE mE mE))))
          (am_arr2
            (leafMatches_two alphaLu betaBus (im6 hnorm mE mE mE mE mE mE) (im6 hnorm mE mE mE mE mE mE))
            (leafMatches_two alphaLu betaBus (im6 hnorm mE mE mE mE mE mE) (im6 (mNeg (mMul hnorm mE)) mE mE mE mE mE mE))))
        (am_arr3
          (leafMatches_one alphaLu betaBus (im4 m1 mE (mMul hnorm mE) (mAdd (mMul hnorm mE) (mMul mE (mN dagInvSentinel))) mE))
          (leafMatches_one alphaLu betaBus (im4 hnorm mE mE mE mE))
          (leafMatches_one alphaLu betaBus (im4 hnorm mE mE mE mE))))
      (arrayMatches_replicate_empty alphaLu betaBus 7))
    (by decide) (by simp only [List.append_nil, List.cons_append, List.nil_append]; rfl)

/-- Pure base-field bus items for `CoreChipAir` v2 `s_Lut` (`tableLeaves`, `18` items, width `≤ 6`). -/
def tableBusItems (xHi : Array Goldilocks) (w : MacroRow Goldilocks) : List GlBusItem :=
  let mkXor (j : Fin 16) : GlBusItem :=
    let (u, v, wv) := xorLutTriple xHi j
    (-(w 0 ⟨j.val, by omega⟩), tagXor, [u, v, wv])
  let first14 : List GlBusItem := (List.finRange 14).flatMap fun j => [mkXor ⟨j.val, by omega⟩]
  let (domId, h6Lo, h6Hi, h7Lo, h7Hi) := domH0LutTuple xHi
  let domIt : GlBusItem := (-(w 1 9), tagV7Circ, [0, domId, h6Lo, h6Hi, h7Lo, h7Hi])
  let c4It : GlBusItem := (-(w 1 8), tagCarry4, [w 1 0 + w 1 1, w 1 2 + w 1 3, w 1 4 + w 1 5, w 1 6 + w 1 7])
  first14 ++ [mkXor ⟨14, by decide⟩, domIt, mkXor ⟨15, by decide⟩, c4It]

theorem tableBusItems_bounds (xHi : Array Goldilocks) (w : MacroRow Goldilocks) :
    (tableBusItems xHi w).length ≤ 35 ∧ ∀ it ∈ tableBusItems xHi w, it.2.2.length ≤ 11 := by
  unfold tableBusItems
  refine ⟨by simp, fun it hit => ?_⟩
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ⟨_, _, rfl⟩ | (rfl | rfl | rfl | rfl) <;> simp

theorem tableLeaves_matches {n : ℕ} (alphaLu betaBus : GoldilocksExt5)
    (b : Fin n → Bool) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (tableLeaves alphaLu betaBus (xHiOfFp5 (fun i => bitF (b i))) (mapMacroRow GoldilocksExt5.embed w))
      16 (tableBusItems (xHiOfBool b) w) := by
  have hxor : ∀ j : Fin 16,
      InterMatches betaBus
        ⟨(mapMacroRow GoldilocksExt5.embed w 0 ⟨j.val, by omega⟩).neg,
          busFingerprint betaBus tagXor
            [(xorLutTriple (xHiOfFp5 (fun i => bitF (b i))) j).1,
             (xorLutTriple (xHiOfFp5 (fun i => bitF (b i))) j).2.1,
             (xorLutTriple (xHiOfFp5 (fun i => bitF (b i))) j).2.2]⟩
        (-(w 0 ⟨j.val, by omega⟩), tagXor,
          [(xorLutTriple (xHiOfBool b) j).1, (xorLutTriple (xHiOfBool b) j).2.1,
           (xorLutTriple (xHiOfBool b) j).2.2]) := fun j => by
    have ht := xorLutTriple_bool_toModel b j
    exact im3 (mNeg mE) ht.1 ht.2.1 ht.2.2
  have hdom := domH0LutTuple_bool_toModel b
  unfold tableLeaves tableBusItems
  exact arrayMatches_eq alphaLu betaBus
    (arrayMatches_append alphaLu betaBus
      (arrayMatches_ofFn alphaLu betaBus 14 _ _ fun j =>
        leafMatches_one alphaLu betaBus (hxor ⟨j.val, by omega⟩))
      (am_arr2
        (leafMatches_two alphaLu betaBus (hxor ⟨14, by decide⟩)
          (im6 (mNeg mE) m0 hdom.1 hdom.2.1 hdom.2.2.1 hdom.2.2.2.1 hdom.2.2.2.2))
        (leafMatches_two alphaLu betaBus (hxor ⟨15, by decide⟩)
          (im4 (mNeg mE) (mAdd mE mE) (mAdd mE mE) (mAdd mE mE) (mAdd mE mE)))))
    (by decide) (by simp only [List.cons_append, List.nil_append])

/-- Pure base-field bus items for `WhirVerAir` `s_Lut` (`whirVerTableLeaves`, `19` items, width `≤ 6`). -/
def whirVerTableBusItems (g : ℕ) (xHi : Array Goldilocks) (phaseTable : Array PhaseEntry)
    (w : MacroRow Goldilocks) : List GlBusItem :=
  let (pSt, pOp, pP0, pP1, pP2, pNxt) := phaseProgEntryAt g phaseTable
  tableBusItems xHi w ++ [(-(w 1 11), tagPhaseCfg, [pSt, pOp, pP0, pP1, pP2, pNxt])]

theorem whirVerTableBusItems_bounds (g : ℕ) (xHi : Array Goldilocks) (phaseTable : Array PhaseEntry)
    (w : MacroRow Goldilocks) :
    (whirVerTableBusItems g xHi phaseTable w).length ≤ 35 ∧
    ∀ it ∈ whirVerTableBusItems g xHi phaseTable w, it.2.2.length ≤ 16 := by
  unfold whirVerTableBusItems
  have hb := tableBusItems_bounds xHi w
  have hlen18 : (tableBusItems xHi w).length = 18 := by unfold tableBusItems; simp
  refine ⟨by rw [List.length_append, hlen18]; simp, fun it hit => ?_⟩
  rcases List.mem_append.mp hit with h1 | h2
  · exact le_trans (hb.2 it h1) (by decide)
  · simp only [List.mem_singleton] at h2; subst h2; simp

private theorem tableLeaves_at12 (alphaLu betaBus : GoldilocksExt5)
    (xHi : Array GoldilocksExt5) (w : MacroRow GoldilocksExt5) :
    (tableLeaves alphaLu betaBus xHi w)[12]! =
      leafOfOne alphaLu
        ⟨(w 0 12).neg, busFingerprint betaBus tagXor
          [(xorLutTriple xHi ⟨12, by decide⟩).1, (xorLutTriple xHi ⟨12, by decide⟩).2.1,
           (xorLutTriple xHi ⟨12, by decide⟩).2.2]⟩ := by
  unfold tableLeaves
  dsimp only
  rw [getElem!_pos _ 12 (by simp), Array.getElem_append_left (by simp), Array.getElem_ofFn]
  rfl

private theorem whirVerTableLeaves_eq_set (alphaLu betaBus : GoldilocksExt5)
    (xHi : Array GoldilocksExt5) (phaseTable : Array PhaseEntry) (w : MacroRow GoldilocksExt5) :
    whirVerTableLeaves alphaLu betaBus xHi phaseTable w =
    (tableLeaves alphaLu betaBus xHi w).set! 12
      (leafOfTwo alphaLu
        ⟨(w 0 12).neg, busFingerprint betaBus tagXor
          [(xorLutTriple xHi ⟨12, by decide⟩).1, (xorLutTriple xHi ⟨12, by decide⟩).2.1,
           (xorLutTriple xHi ⟨12, by decide⟩).2.2]⟩
        ⟨(w 1 11).neg, busFingerprint betaBus tagPhaseCfg
          [(phaseProgLutTuple xHi phaseTable).1, (phaseProgLutTuple xHi phaseTable).2.1,
           (phaseProgLutTuple xHi phaseTable).2.2.1, (phaseProgLutTuple xHi phaseTable).2.2.2.1,
           (phaseProgLutTuple xHi phaseTable).2.2.2.2.1, (phaseProgLutTuple xHi phaseTable).2.2.2.2.2]⟩) := by
  unfold whirVerTableLeaves
  rcases xorLutTriple xHi ⟨12, by decide⟩ with ⟨u12, v12, w12⟩
  rcases phaseProgLutTuple xHi phaseTable with ⟨pSt, pOp, pP0, pP1, pP2, pNxt⟩
  rfl

theorem whirVerTableLeaves_matches {n : ℕ} (alphaLu betaBus : GoldilocksExt5)
    (b : Fin n → Bool) (phaseTable : Array PhaseEntry) (w : MacroRow Goldilocks) :
    ArrayMatchesBus alphaLu betaBus
      (whirVerTableLeaves alphaLu betaBus (xHiOfFp5 (fun i => bitF (b i))) phaseTable
        (mapMacroRow GoldilocksExt5.embed w))
      16 (whirVerTableBusItems (natOfBits b) (xHiOfBool b) phaseTable w) := by
  set xHiE := xHiOfFp5 (fun i => bitF (b i))
  set wE := mapMacroRow GoldilocksExt5.embed w
  have hbase := tableLeaves_matches alphaLu betaBus b w
  have hph := phaseProgLutTuple_bool_toModel b phaseTable
  have hxt := xorLutTriple_bool_toModel b ⟨12, by decide⟩
  set base := tableLeaves alphaLu betaBus xHiE wE
  set iXor12 : BusInteraction GoldilocksExt5 :=
    ⟨(wE 0 12).neg, busFingerprint betaBus tagXor
      [(xorLutTriple xHiE ⟨12, by decide⟩).1, (xorLutTriple xHiE ⟨12, by decide⟩).2.1,
       (xorLutTriple xHiE ⟨12, by decide⟩).2.2]⟩
  set iPh : BusInteraction GoldilocksExt5 :=
    ⟨(wE 1 11).neg, busFingerprint betaBus tagPhaseCfg
      [(phaseProgLutTuple xHiE phaseTable).1, (phaseProgLutTuple xHiE phaseTable).2.1,
       (phaseProgLutTuple xHiE phaseTable).2.2.1, (phaseProgLutTuple xHiE phaseTable).2.2.2.1,
       (phaseProgLutTuple xHiE phaseTable).2.2.2.2.1, (phaseProgLutTuple xHiE phaseTable).2.2.2.2.2]⟩
  set new12 := leafOfTwo alphaLu iXor12 iPh
  have hEqArr : whirVerTableLeaves alphaLu betaBus xHiE phaseTable wE = base.set! 12 new12 :=
    whirVerTableLeaves_eq_set alphaLu betaBus xHiE phaseTable wE
  rw [hEqArr]
  have hbaseSz : base.size = 16 := hbase.size_eq
  have h12base : base[12]! = leafOfOne alphaLu iXor12 := tableLeaves_at12 alphaLu betaBus xHiE wE
  have hXorM : InterMatches betaBus iXor12
      (-(w 0 12), tagXor,
        [(xorLutTriple (xHiOfBool b) ⟨12, by decide⟩).1,
         (xorLutTriple (xHiOfBool b) ⟨12, by decide⟩).2.1,
         (xorLutTriple (xHiOfBool b) ⟨12, by decide⟩).2.2]) :=
    im3 (mNeg mE) hxt.1 hxt.2.1 hxt.2.2
  set eP := phaseProgEntryAt (natOfBits b) phaseTable
  set phIt : GlBusItem := (-(w 1 11), tagPhaseCfg, [eP.1, eP.2.1, eP.2.2.1, eP.2.2.2.1, eP.2.2.2.2.1, eP.2.2.2.2.2])
  have hPhM : InterMatches betaBus iPh phIt :=
    im6 (mNeg mE) hph.1 hph.2.1 hph.2.2.1 hph.2.2.2.1 hph.2.2.2.2.1 hph.2.2.2.2.2
  have hXorIn : (-(w 0 12), tagXor,
      [(xorLutTriple (xHiOfBool b) ⟨12, by decide⟩).1,
       (xorLutTriple (xHiOfBool b) ⟨12, by decide⟩).2.1,
       (xorLutTriple (xHiOfBool b) ⟨12, by decide⟩).2.2]) ∈ tableBusItems (xHiOfBool b) w := by
    unfold tableBusItems
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨12, by decide⟩, List.mem_finRange _, List.mem_cons_self⟩)
  refine ⟨by rw [Array.size_set!, hbaseSz], fun hne => ?_⟩
  have hneBase : ∀ it ∈ tableBusItems (xHiOfBool b) w,
      alphaLu.toModel - (fpPoly it.toModel.2).eval betaBus.toModel ≠ 0 :=
    fun it hit => hne it (List.mem_append_left _ hit)
  have hnePh : alphaLu.toModel - (fpPoly phIt.toModel.2).eval betaBus.toModel ≠ 0 :=
    hne phIt (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨hdBase, hsumBase⟩ := hbase.sum_eq hneBase
  have hL12New := leafMatches_two alphaLu betaBus hXorM hPhM (by
    intro it hit
    rcases List.mem_cons.mp hit with rfl | h2
    · exact hneBase _ hXorIn
    · rw [List.mem_singleton.mp h2]; exact hnePh)
  have hL12Old := leafMatches_one alphaLu betaBus hXorM (by
    intro it hit; rw [List.mem_singleton.mp hit]; exact hneBase _ hXorIn)
  have hsetPos : ∀ (j : ℕ), j < 16 → (base.set! 12 new12)[j]! = if j = 12 then new12 else base[j]! := fun j hj => by
    rw [Array.set!_eq_setIfInBounds, getElem!_pos _ j (by simp [hbaseSz, hj]),
        Array.getElem_setIfInBounds]
    by_cases heq : j = 12
    · subst heq; simp
    · have hne : ¬ (12 = j) := Ne.symm heq
      simp only [heq, hne, ↓reduceIte]
      exact (getElem!_pos base j (by rw [hbaseSz]; exact hj)).symm
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hsetPos j hj]; split_ifs
    · exact hL12New.1
    · exact hdBase j hj
  · let idx12 : Fin 16 := ⟨12, by decide⟩
    have hsplit : ∀ f : Fin 16 → Fp5Model,
        (∑ j : Fin 16, f j) = f idx12 + ∑ j ∈ Finset.univ.erase idx12, f j :=
      fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ idx12)).symm
    rw [hsplit (fun j => (base.set! 12 new12)[j.val]!.1.toModel / (base.set! 12 new12)[j.val]!.2.toModel)]
    have hrest : ∑ j ∈ Finset.univ.erase idx12,
          (base.set! 12 new12)[j.val]!.1.toModel / (base.set! 12 new12)[j.val]!.2.toModel =
        ∑ j ∈ Finset.univ.erase idx12, base[j.val]!.1.toModel / base[j.val]!.2.toModel :=
      Finset.sum_congr rfl fun j hj => by
        have hne12 : j.val ≠ 12 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp only [hsetPos j.val j.isLt, hne12, ↓reduceIte]
    rw [hrest, hsetPos 12 (by decide)]
    simp only [↓reduceIte]
    have hrest2 : ∑ j ∈ Finset.univ.erase idx12, base[j.val]!.1.toModel / base[j.val]!.2.toModel =
        (∑ j : Fin 16, base[j.val]!.1.toModel / base[j.val]!.2.toModel) -
        base[12]!.1.toModel / base[12]!.2.toModel := by
      have := hsplit (fun j => base[j.val]!.1.toModel / base[j.val]!.2.toModel)
      linear_combination -this
    rw [hrest2, hsumBase, h12base, hL12New.2, hL12Old.2]
    unfold whirVerTableBusItems
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    ring


end Cryptix.CertiWHIR.Exec.TraceExtract
