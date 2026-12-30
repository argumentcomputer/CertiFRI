import CryptixProofs.CertiWHIR.Exec.TraceExtract.LogUpLeafChips

/-!
# Boundary 1, Stage 1E-c: Selector One-Hot Collapse & `Model.Balanced` Extraction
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

/-! ## 3. Exact 17-Mode (`CoreChipAir` v2) & 19-Mode (`WhirVerAir`) Selector One-Hot Collapse -/

/-- The 17 mutually exclusive macro-row modes of `CoreChipAir` v2. -/
inductive CoreRowMode where
  | sG | sBInit | sBFin | sLut
  | sCpuAlu | sCpuMemExt | sCpuIo | sRom | sMem
  | sM0 | sM1 | sM2 | sM3
  | dMerkle | dPack | dChain | dPub
  deriving DecidableEq, Repr

/-- Decidable mode classification of a base-field `CoreChipAir` v2 macro-row `w`. -/
def coreRowModeOf (w : MacroRow Goldilocks) : CoreRowMode :=
  if selG w == 1 then .sG
  else if selBInit w == 1 then .sBInit
  else if selBFin w == 1 then .sBFin
  else if selTSub w ⟨0, by decide⟩ == 1 then .sCpuAlu
  else if selTSub w ⟨1, by decide⟩ == 1 then .sCpuMemExt
  else if selTSub w ⟨2, by decide⟩ == 1 then .sCpuIo
  else if selTSub w ⟨3, by decide⟩ == 1 then .sRom
  else if selTSub w ⟨4, by decide⟩ == 1 then .sMem
  else if selTSub w ⟨5, by decide⟩ == 1 then .sM0
  else if selTSub w ⟨6, by decide⟩ == 1 then .sM1
  else if selTSub w ⟨7, by decide⟩ == 1 then .sM2
  else if selTSub w ⟨8, by decide⟩ == 1 then .sM3
  else if selTSub w ⟨9, by decide⟩ == 1 then .dMerkle
  else if selTSub w ⟨10, by decide⟩ == 1 then .dPack
  else if selTSub w ⟨11, by decide⟩ == 1 then .dChain
  else if selTSub w ⟨12, by decide⟩ == 1 then .dPub
  else .sLut

/-- Pure data-driven `CoreChipAir` v2 bus items emitted by macro-row `g`. -/
def coreRowBusItems {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (g : Fin (2 ^ (m - 2))) : List GlBusItem :=
  let w := W g
  let xHi := xHiOfBool (bitsOfNat (m - 2) g.val)
  let sIn := traceShiftIn W g
  match coreRowModeOf w with
  | .sG => gCallBusItems xHi w sIn
  | .sBInit => b2InitBusItems xHi w
  | .sBFin => b2FinBusItems xHi w sIn
  | .sLut => tableBusItems xHi w
  | .sCpuAlu => cpuAluBusItems w
  | .sCpuMemExt => cpuMemExtBusItems w
  | .sCpuIo => cpuIoBusItems w
  | .sRom => sRomBusItems w
  | .sMem => sMemBusItems w
  | .sM0 => msgScheduleBusItems ⟨0, by decide⟩ w
  | .sM1 => msgScheduleBusItems ⟨1, by decide⟩ w
  | .sM2 => msgScheduleBusItems ⟨2, by decide⟩ w
  | .sM3 => msgScheduleBusItems ⟨3, by decide⟩ w
  | .dMerkle => dMerkleBusItems w
  | .dPack => dPackBusItems w
  | .dChain => dChainBusItems w
  | .dPub => dPubBusItems w

/-- All pure base-field `CoreChipAir` v2 bus items across the entire trace `W`. -/
def coreTraceBusItems {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) : List GlBusItem :=
  (List.finRange (2 ^ (m - 2))).flatMap (coreRowBusItems W)

theorem coreRowBusItems_bounds {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (g : Fin (2 ^ (m - 2))) :
    (coreRowBusItems W g).length ≤ 35 ∧ ∀ it ∈ coreRowBusItems W g, it.2.2.length ≤ 11 := by
  unfold coreRowBusItems
  dsimp only
  cases coreRowModeOf (W g)
  · exact gCallBusItems_bounds _ _ _
  · exact b2InitBusItems_bounds _ _
  · exact b2FinBusItems_bounds _ _ _
  · exact tableBusItems_bounds _ _
  · exact cpuAluBusItems_bounds _
  · exact cpuMemExtBusItems_bounds _
  · exact cpuIoBusItems_bounds _
  · exact sRomBusItems_bounds _
  · exact sMemBusItems_bounds _
  · exact msgScheduleBusItems_bounds _ _
  · exact msgScheduleBusItems_bounds _ _
  · exact msgScheduleBusItems_bounds _ _
  · exact msgScheduleBusItems_bounds _ _
  · exact dMerkleBusItems_bounds _
  · exact dPackBusItems_bounds _
  · exact dChainBusItems_bounds _
  · exact dPubBusItems_bounds _

theorem coreTraceBusItems_bounds {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) :
    (coreTraceBusItems W).length ≤ 35 * 2 ^ (m - 2) ∧
    ∀ it ∈ (coreTraceBusItems W).map GlBusItem.toModel, it.2.length ≤ 12 := by
  refine ⟨?_, ?_⟩
  · unfold coreTraceBusItems
    have hlen : ∀ l : List (Fin (2 ^ (m - 2))),
        (l.flatMap (coreRowBusItems W)).length ≤ 35 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons g rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hg := (coreRowBusItems_bounds W g).1
        omega
    simpa [List.length_finRange] using hlen (List.finRange (2 ^ (m - 2)))
  · intro it hit
    rcases List.mem_map.mp hit with ⟨gIt, hgIt, rfl⟩
    rcases List.mem_flatMap.mp hgIt with ⟨g, _, hmem⟩
    have hw := (coreRowBusItems_bounds W g).2 gIt hmem
    simp [GlBusItem.toModel]; omega

/-- The 19 mutually exclusive macro-row modes of `WhirVerAir`. -/
inductive WhirVerRowMode where
  | sG | sBInit | sBFin | sE | sLut
  | sFsmMathA | sFsmMerkle | sFsmMathB | sFsmCh | sDagAuth | sMem
  | sM0 | sM1 | sM2 | sM3
  | dMerkle | dPack | dChain | dPub
  deriving DecidableEq, Repr

/-- Decidable mode classification of a base-field `WhirVerAir` macro-row `w`. -/
def whirVerRowModeOf (w : MacroRow Goldilocks) : WhirVerRowMode :=
  if selG w == 1 then .sG
  else if selBInit w == 1 then .sBInit
  else if selBFin w == 1 then .sBFin
  else if selE w == 1 then .sE
  else if selWhirVerSub w ⟨0, by decide⟩ == 1 then .sFsmMathA
  else if selWhirVerSub w ⟨1, by decide⟩ == 1 then .sFsmMerkle
  else if selWhirVerSub w ⟨2, by decide⟩ == 1 then .sFsmMathB
  else if selWhirVerSub w ⟨3, by decide⟩ == 1 then .sFsmCh
  else if selWhirVerSub w ⟨4, by decide⟩ == 1 then .sDagAuth
  else if selWhirVerSub w ⟨5, by decide⟩ == 1 then .sMem
  else if selWhirVerSub w ⟨6, by decide⟩ == 1 then .sM0
  else if selWhirVerSub w ⟨7, by decide⟩ == 1 then .sM1
  else if selWhirVerSub w ⟨8, by decide⟩ == 1 then .sM2
  else if selWhirVerSub w ⟨9, by decide⟩ == 1 then .sM3
  else if selWhirVerSub w ⟨10, by decide⟩ == 1 then .dMerkle
  else if selWhirVerSub w ⟨11, by decide⟩ == 1 then .dPack
  else if selWhirVerSub w ⟨12, by decide⟩ == 1 then .dChain
  else if selWhirVerSub w ⟨13, by decide⟩ == 1 then .dPub
  else .sLut

/-- Pure data-driven `WhirVerAir` bus items emitted by macro-row `g`. -/
def whirVerRowBusItems {m : ℕ} (phaseTable : Array PhaseEntry)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) (g : Fin (2 ^ (m - 2))) : List GlBusItem :=
  let w := W g
  let xHi := xHiOfBool (bitsOfNat (m - 2) g.val)
  let sIn := traceShiftIn W g
  match whirVerRowModeOf w with
  | .sG => gCallBusItems xHi w sIn
  | .sBInit => b2InitBusItems xHi w
  | .sBFin => b2FinBusItems xHi w sIn
  | .sE => ext5DagBusItems w
  | .sLut => whirVerTableBusItems g.val xHi phaseTable w
  | .sFsmMathA => fsmMathABusItems w
  | .sFsmMerkle => fsmMerkleBusItems w
  | .sFsmMathB => fsmMathBBusItems w
  | .sFsmCh => fsmChBusItems w
  | .sDagAuth => sDagAuthBusItems w
  | .sMem => sMemBusItems w
  | .sM0 => msgScheduleBusItems ⟨0, by decide⟩ w
  | .sM1 => msgScheduleBusItems ⟨1, by decide⟩ w
  | .sM2 => msgScheduleBusItems ⟨2, by decide⟩ w
  | .sM3 => msgScheduleBusItems ⟨3, by decide⟩ w
  | .dMerkle => whirVerDMerkleBusItems w
  | .dPack => dPackBusItems w
  | .dChain => dChainBusItems w
  | .dPub => dPubBusItems w

/-- All pure base-field `WhirVerAir` bus items across the entire trace `W`. -/
def whirVerTraceBusItems {m : ℕ} (phaseTable : Array PhaseEntry)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) : List GlBusItem :=
  (List.finRange (2 ^ (m - 2))).flatMap (whirVerRowBusItems phaseTable W)

theorem whirVerRowBusItems_bounds {m : ℕ} (phaseTable : Array PhaseEntry)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) (g : Fin (2 ^ (m - 2))) :
    (whirVerRowBusItems phaseTable W g).length ≤ 35 ∧
    ∀ it ∈ whirVerRowBusItems phaseTable W g, it.2.2.length ≤ 16 := by
  unfold whirVerRowBusItems
  dsimp only
  have lift11 : ∀ {l : List GlBusItem}, (l.length ≤ 35 ∧ ∀ it ∈ l, it.2.2.length ≤ 11) →
      l.length ≤ 35 ∧ ∀ it ∈ l, it.2.2.length ≤ 16 := fun h => ⟨h.1, fun it hi => le_trans (h.2 it hi) (by decide)⟩
  cases whirVerRowModeOf (W g)
  · exact lift11 (gCallBusItems_bounds _ _ _)
  · exact lift11 (b2InitBusItems_bounds _ _)
  · exact lift11 (b2FinBusItems_bounds _ _ _)
  · exact ext5DagBusItems_bounds _
  · exact whirVerTableBusItems_bounds _ _ _ _
  · exact fsmMathABusItems_bounds _
  · exact fsmMerkleBusItems_bounds _
  · exact fsmMathBBusItems_bounds _
  · exact fsmChBusItems_bounds _
  · exact sDagAuthBusItems_bounds _
  · exact lift11 (sMemBusItems_bounds _)
  · exact lift11 (msgScheduleBusItems_bounds _ _)
  · exact lift11 (msgScheduleBusItems_bounds _ _)
  · exact lift11 (msgScheduleBusItems_bounds _ _)
  · exact lift11 (msgScheduleBusItems_bounds _ _)
  · exact whirVerDMerkleBusItems_bounds _
  · exact lift11 (dPackBusItems_bounds _)
  · exact lift11 (dChainBusItems_bounds _)
  · exact lift11 (dPubBusItems_bounds _)

theorem whirVerTraceBusItems_bounds {m : ℕ} (phaseTable : Array PhaseEntry)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks) :
    (whirVerTraceBusItems phaseTable W).length ≤ 35 * 2 ^ (m - 2) ∧
    ∀ it ∈ (whirVerTraceBusItems phaseTable W).map GlBusItem.toModel, it.2.length ≤ 17 := by
  refine ⟨?_, ?_⟩
  · unfold whirVerTraceBusItems
    have hlen : ∀ l : List (Fin (2 ^ (m - 2))),
        (l.flatMap (whirVerRowBusItems phaseTable W)).length ≤ 35 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons g rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hg := (whirVerRowBusItems_bounds phaseTable W g).1
        omega
    simpa [List.length_finRange] using hlen (List.finRange (2 ^ (m - 2)))
  · intro it hit
    rcases List.mem_map.mp hit with ⟨gIt, hgIt, rfl⟩
    rcases List.mem_flatMap.mp hgIt with ⟨g, _, hmem⟩
    have hw := (whirVerRowBusItems_bounds phaseTable W g).2 gIt hmem
    simp [GlBusItem.toModel]; omega

/-! ### Exact Selector Partition & Multiplexed Leaf Collapse -/

private theorem gl_zero_ne_one : (0 : Goldilocks) ≠ (1 : Goldilocks) := by decide

private theorem sum_mode_oneHot (ms : List (GoldilocksExt5 × Array (GoldilocksExt5 × GoldilocksExt5)))
    (k : ℕ) (hk : k < ms.length)
    (hone : (ms[k]'hk).1.toModel = 1)
    (hzero : ∀ i (hi : i < ms.length), i ≠ k → (ms[i]'hi).1.toModel = 0)
    (f : Array (GoldilocksExt5 × GoldilocksExt5) → Fp5Model) :
    (ms.map fun p => p.1.toModel * f p.2).sum = f (ms[k]'hk).2 := by
  induction ms generalizing k with
  | nil => cases hk
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hone ⊢
      rw [hone, one_mul]
      have hrest0 : (rest.map fun q => q.1.toModel * f q.2).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
        have hz := hzero (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_ne_zero j)
        simp only [List.getElem_cons_succ] at hz
        rw [hz, zero_mul]
      rw [hrest0, add_zero]
    | succ k' =>
      have hz0 := hzero 0 (Nat.zero_lt_succ _) (Nat.succ_ne_zero k').symm
      simp only [List.getElem_cons_zero] at hz0
      rw [hz0, zero_mul, zero_add]
      exact ih k' (Nat.lt_of_succ_lt_succ hk) hone (fun i hi hne =>
        hzero (i + 1) (Nat.succ_lt_succ hi) (fun h => hne (Nat.succ.inj h)))

def CoreRowMode.idx : CoreRowMode → ℕ
  | .sG => 0 | .sBInit => 1 | .sBFin => 2 | .sLut => 3
  | .sCpuAlu => 4 | .sCpuMemExt => 5 | .sCpuIo => 6 | .sRom => 7 | .sMem => 8
  | .sM0 => 9 | .sM1 => 10 | .sM2 => 11 | .sM3 => 12
  | .dMerkle => 13 | .dPack => 14 | .dChain => 15 | .dPub => 16

theorem CoreRowMode.idx_lt (m : CoreRowMode) : m.idx < 17 := by
  cases m <;> decide

theorem coreSelector_oneHot (w : MacroRow Goldilocks)
    (hglob : ∀ r ∈ coreGlobalSelectorResiduals w, r = Goldilocks.zero)
    (hsub : ∀ r ∈ coreSTSubSelectorResiduals w, r = Goldilocks.zero) :
    let wE := mapMacroRow GoldilocksExt5.embed w
    let sels : List GoldilocksExt5 :=
      [ selG wE, selBInit wE, selBFin wE,
        (selTCore wE).mul (selSubLut wE),
        (selTCore wE).mul (selTSub wE ⟨0, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨1, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨2, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨3, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨4, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨5, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨6, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨7, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨8, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨9, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨10, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨11, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨12, by decide⟩) ]
    have hk : (coreRowModeOf w).idx < sels.length := CoreRowMode.idx_lt _
    (sels[(coreRowModeOf w).idx]'hk).toModel = 1 ∧
    ∀ i (hi : i < sels.length), i ≠ (coreRowModeOf w).idx → (sels[i]'hi).toModel = 0 := by
  have hw18 : w 3 18 = 0 := hglob _ (by simp [coreGlobalSelectorResiduals])
  have hsE0 : selE w = 0 := hw18
  have hglob5 : ∀ r ∈ globalSelectorResiduals w, r = Goldilocks.zero := by
    intro r hr
    simp only [globalSelectorResiduals, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hglob _ (by simp [coreGlobalSelectorResiduals])
    · exact hglob _ (by simp [coreGlobalSelectorResiduals])
    · rw [hsE0]; apply toZMod_injective; simp [Goldilocks.toZMod_mul, Goldilocks.toZMod_zero, gl_toZMod_zero]
    · exact hglob _ (by simp [coreGlobalSelectorResiduals])
    · have h5 : (selG w + selBInit w + selBFin w) * (selG w + selBInit w + selBFin w - 1) = Goldilocks.zero :=
        hglob _ (by simp [coreGlobalSelectorResiduals])
      have h5m := congrArg glM h5
      apply glM_injective
      rw [hsE0]
      simp only [glM_mul, glM_add, glM_sub, glM_zero', glM_one', glM_zero, add_zero] at h5m ⊢
      exact h5m
  have hsTCoreEq : selTCore w = selT w := by
    unfold selTCore selT; rw [hsE0]
    apply toZMod_injective; simp [Goldilocks.toZMod_sub, Goldilocks.toZMod_zero]
  have hsubOld : ∀ r ∈ sTSubSelectorResiduals w, r = Goldilocks.zero := by
    intro r hr
    unfold sTSubSelectorResiduals at hr
    rcases List.mem_cons.mp hr with rfl | hmem
    · rw [← hsTCoreEq]; exact hsub _ (by unfold coreSTSubSelectorResiduals; exact List.mem_append_right _ List.mem_cons_self)
    · rcases List.mem_map.mp hmem with ⟨k, hk, rfl⟩
      rw [← hsTCoreEq]; exact hsub _ (by unfold coreSTSubSelectorResiduals; exact List.mem_append_left _ (List.mem_map.mpr ⟨k, hk, rfl⟩))
  have hmE : ∀ x : Goldilocks, (GoldilocksExt5.embed x).toModel = glM x := ext5_toModel_embed_gl
  have hTCoreM : (selTCore (mapMacroRow GoldilocksExt5.embed w)).toModel = glM (selTCore w) := by
    change ext5ToModelHom.toFun (selTCore (mapMacroRow GoldilocksExt5.embed w)) = glToModelHom.toFun (selTCore w)
    rw [ext5ToModelHom.map_selTCore, glToModelHom.map_selTCore, mapMacroRow_embed_toModel]
  have hLutM : (selSubLut (mapMacroRow GoldilocksExt5.embed w)).toModel = glM (selSubLut w) := by
    change ext5ToModelHom.toFun (selSubLut (mapMacroRow GoldilocksExt5.embed w)) = glToModelHom.toFun (selSubLut w)
    rw [ext5ToModelHom.map_selSubLut, glToModelHom.map_selSubLut, mapMacroRow_embed_toModel]
  have hmul0 : ∀ (a b : GoldilocksExt5), a.toModel = 0 ∨ b.toModel = 0 → (a.mul b).toModel = 0 := by
    intro a b h; rw [ext5_toModel_mul]; rcases h with h | h <;> simp [h]
  have hmul1 : ∀ (a b : GoldilocksExt5), a.toModel = 1 → b.toModel = 1 → (a.mul b).toModel = 1 := by
    intro a b ha hb; rw [ext5_toModel_mul, ha, hb, mul_one]
  let wE := mapMacroRow GoldilocksExt5.embed w
  have hGM : (selG wE).toModel = glM (selG w) := hmE (selG w)
  have hBIM : (selBInit wE).toModel = glM (selBInit w) := hmE (selBInit w)
  have hBFM : (selBFin wE).toModel = glM (selBFin w) := hmE (selBFin w)
  have hSubM : ∀ j : Fin 13, (selTSub wE j).toModel = glM (selTSub w j) := fun j => hmE (selTSub w j)
  let sels : List GoldilocksExt5 :=
    [ selG wE, selBInit wE, selBFin wE, (selTCore wE).mul (selSubLut wE),
      (selTCore wE).mul (selTSub wE ⟨0, by decide⟩), (selTCore wE).mul (selTSub wE ⟨1, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨2, by decide⟩), (selTCore wE).mul (selTSub wE ⟨3, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨4, by decide⟩), (selTCore wE).mul (selTSub wE ⟨5, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨6, by decide⟩), (selTCore wE).mul (selTSub wE ⟨7, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨8, by decide⟩), (selTCore wE).mul (selTSub wE ⟨9, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨10, by decide⟩), (selTCore wE).mul (selTSub wE ⟨11, by decide⟩),
      (selTCore wE).mul (selTSub wE ⟨12, by decide⟩) ]
  have hselsLen : sels.length = 17 := rfl
  have hselsSub : ∀ (j : Fin 13) (hj : 4 + j.val < sels.length),
      sels[4 + j.val]'hj = (selTCore wE).mul (selTSub wE j) := fun j _ => by fin_cases j <;> rfl
  rcases globalSelector_partition w hglob5 with
    ⟨hG, hBI, _, hBF, hT⟩ | ⟨hG, hBI, _, hBF, hT⟩ | ⟨_, _, hE1, _, _⟩ | ⟨hG, hBI, _, hBF, hT⟩ | ⟨hG, hBI, _, hBF, hT⟩
  · have hmode : coreRowModeOf w = .sG := by unfold coreRowModeOf; simp [hG]
    have hT0 : (selTCore wE).toModel = 0 := by rw [hTCoreM, hsTCoreEq, hT, glM_zero']
    change (sels[(coreRowModeOf w).idx]'(CoreRowMode.idx_lt _)).toModel = 1 ∧ _
    simp only [hmode, CoreRowMode.idx]
    refine ⟨by change (selG wE).toModel = 1; rw [hGM, hG, glM_one'], fun i hi hne => ?_⟩
    by_cases hi4 : i < 4
    · match i with
      | 0 => exact absurd rfl hne
      | 1 => change (selBInit wE).toModel = 0; rw [hBIM, hBI, glM_zero']
      | 2 => change (selBFin wE).toModel = 0; rw [hBFM, hBF, glM_zero']
      | 3 => exact hmul0 _ _ (Or.inl hT0)
      | _ + 4 => omega
    · have hi17 : i < 17 := hselsLen ▸ hi
      have hjLt : i - 4 < 13 := by omega
      let j : Fin 13 := ⟨i - 4, hjLt⟩
      have hij : i = 4 + j.val := by dsimp [j]; omega
      have hat : sels[i]'hi = (selTCore wE).mul (selTSub wE j) := by
        have := hselsSub j (by rw [hselsLen]; omega); simp only [← hij] at this; exact this
      rw [hat]; exact hmul0 _ _ (Or.inl hT0)
  · have hmode : coreRowModeOf w = .sBInit := by unfold coreRowModeOf; simp [hG, hBI, gl_zero_ne_one]
    have hT0 : (selTCore wE).toModel = 0 := by rw [hTCoreM, hsTCoreEq, hT, glM_zero']
    change (sels[(coreRowModeOf w).idx]'(CoreRowMode.idx_lt _)).toModel = 1 ∧ _
    simp only [hmode, CoreRowMode.idx]
    refine ⟨by change (selBInit wE).toModel = 1; rw [hBIM, hBI, glM_one'], fun i hi hne => ?_⟩
    by_cases hi4 : i < 4
    · match i with
      | 0 => change (selG wE).toModel = 0; rw [hGM, hG, glM_zero']
      | 1 => exact absurd rfl hne
      | 2 => change (selBFin wE).toModel = 0; rw [hBFM, hBF, glM_zero']
      | 3 => exact hmul0 _ _ (Or.inl hT0)
      | _ + 4 => omega
    · have hi17 : i < 17 := hselsLen ▸ hi
      have hjLt : i - 4 < 13 := by omega
      let j : Fin 13 := ⟨i - 4, hjLt⟩
      have hij : i = 4 + j.val := by dsimp [j]; omega
      have hat : sels[i]'hi = (selTCore wE).mul (selTSub wE j) := by
        have := hselsSub j (by rw [hselsLen]; omega); simp only [← hij] at this; exact this
      rw [hat]; exact hmul0 _ _ (Or.inl hT0)
  · exact absurd (hsE0.symm.trans hE1) gl_zero_ne_one
  · have hmode : coreRowModeOf w = .sBFin := by unfold coreRowModeOf; simp [hG, hBI, hBF, gl_zero_ne_one]
    have hT0 : (selTCore wE).toModel = 0 := by rw [hTCoreM, hsTCoreEq, hT, glM_zero']
    change (sels[(coreRowModeOf w).idx]'(CoreRowMode.idx_lt _)).toModel = 1 ∧ _
    simp only [hmode, CoreRowMode.idx]
    refine ⟨by change (selBFin wE).toModel = 1; rw [hBFM, hBF, glM_one'], fun i hi hne => ?_⟩
    by_cases hi4 : i < 4
    · match i with
      | 0 => change (selG wE).toModel = 0; rw [hGM, hG, glM_zero']
      | 1 => change (selBInit wE).toModel = 0; rw [hBIM, hBI, glM_zero']
      | 2 => exact absurd rfl hne
      | 3 => exact hmul0 _ _ (Or.inl hT0)
      | _ + 4 => omega
    · have hi17 : i < 17 := hselsLen ▸ hi
      have hjLt : i - 4 < 13 := by omega
      let j : Fin 13 := ⟨i - 4, hjLt⟩
      have hij : i = 4 + j.val := by dsimp [j]; omega
      have hat : sels[i]'hi = (selTCore wE).mul (selTSub wE j) := by
        have := hselsSub j (by rw [hselsLen]; omega); simp only [← hij] at this; exact this
      rw [hat]; exact hmul0 _ _ (Or.inl hT0)
  · have hT1 : (selTCore wE).toModel = 1 := by rw [hTCoreM, hsTCoreEq, hT, glM_one']
    rcases sTSubSelector_partition w hT hsubOld with ⟨hLut1, hall0⟩ | ⟨hLut0, k0, ⟨hk0, hother0⟩, _⟩
    · have hmode : coreRowModeOf w = .sLut := by unfold coreRowModeOf; simp [hG, hBI, hBF, hall0, gl_zero_ne_one]
      change (sels[(coreRowModeOf w).idx]'(CoreRowMode.idx_lt _)).toModel = 1 ∧ _
      simp only [hmode, CoreRowMode.idx]
      refine ⟨hmul1 _ _ hT1 (by rw [hLutM, hLut1, glM_one']), fun i hi hne => ?_⟩
      by_cases hi4 : i < 4
      · match i with
        | 0 => change (selG wE).toModel = 0; rw [hGM, hG, glM_zero']
        | 1 => change (selBInit wE).toModel = 0; rw [hBIM, hBI, glM_zero']
        | 2 => change (selBFin wE).toModel = 0; rw [hBFM, hBF, glM_zero']
        | 3 => exact absurd rfl hne
        | _ + 4 => omega
      · have hi17 : i < 17 := hselsLen ▸ hi
        have hjLt : i - 4 < 13 := by omega
        let j : Fin 13 := ⟨i - 4, hjLt⟩
        have hij : i = 4 + j.val := by dsimp [j]; omega
        have hat : sels[i]'hi = (selTCore wE).mul (selTSub wE j) := by
          have := hselsSub j (by rw [hselsLen]; omega); simp only [← hij] at this; exact this
        rw [hat]; exact hmul0 _ _ (Or.inr (by rw [hSubM j, hall0 j, glM_zero']))
    · have hLutM0 : (selSubLut wE).toModel = 0 := by rw [hLutM, hLut0, glM_zero']
      have hsub1 : (selTSub wE k0).toModel = 1 := by rw [hSubM k0, hk0, glM_one']
      have hsub0 : ∀ j : Fin 13, j ≠ k0 → (selTSub wE j).toModel = 0 := fun j hj => by
        rw [hSubM j, hother0 j hj, glM_zero']
      have hsubEq : ∀ j : Fin 13, (selTSub w j == 1) = decide (j = k0) := fun j => by
        by_cases hj : j = k0
        · subst hj; simp [hk0]
        · simp [hother0 j hj, hj, gl_zero_ne_one]
      let modeOfSub : Fin 13 → CoreRowMode
        | ⟨0, _⟩ => .sCpuAlu | ⟨1, _⟩ => .sCpuMemExt | ⟨2, _⟩ => .sCpuIo
        | ⟨3, _⟩ => .sRom | ⟨4, _⟩ => .sMem | ⟨5, _⟩ => .sM0 | ⟨6, _⟩ => .sM1
        | ⟨7, _⟩ => .sM2 | ⟨8, _⟩ => .sM3 | ⟨9, _⟩ => .dMerkle | ⟨10, _⟩ => .dPack
        | ⟨11, _⟩ => .dChain | ⟨_, _⟩ => .dPub
      have hidxSub : (modeOfSub k0).idx = 4 + k0.val := by fin_cases k0 <;> rfl
      have hmode : coreRowModeOf w = modeOfSub k0 := by
        fin_cases k0 <;>
          (unfold coreRowModeOf; simp only [hG, hBI, hBF, hsubEq, gl_zero_ne_one, beq_iff_eq,
            decide_eq_true_eq, ↓reduceIte]; rfl)
      change (sels[(coreRowModeOf w).idx]'(CoreRowMode.idx_lt _)).toModel = 1 ∧ _
      simp only [hmode, hidxSub]
      refine ⟨by rw [hselsSub k0]; exact hmul1 _ _ hT1 hsub1, fun i hi hne => ?_⟩
      by_cases hi4 : i < 4
      · match i with
        | 0 => change (selG wE).toModel = 0; rw [hGM, hG, glM_zero']
        | 1 => change (selBInit wE).toModel = 0; rw [hBIM, hBI, glM_zero']
        | 2 => change (selBFin wE).toModel = 0; rw [hBFM, hBF, glM_zero']
        | 3 => exact hmul0 _ _ (Or.inr hLutM0)
        | _ + 4 => omega
      · have hi17 : i < 17 := hselsLen ▸ hi
        have hjLt : i - 4 < 13 := by omega
        let j : Fin 13 := ⟨i - 4, hjLt⟩
        have hij : i = 4 + j.val := by dsimp [j]; omega
        have hjne : j ≠ k0 := fun h => hne (by rw [hij, h])
        have hat : sels[i]'hi = (selTCore wE).mul (selTSub wE j) := by
          have := hselsSub j (by rw [hselsLen]; omega); simp only [← hij] at this; exact this
        rw [hat]; exact hmul0 _ _ (Or.inr (hsub0 j hjne))

def WhirVerRowMode.idx : WhirVerRowMode → ℕ
  | .sG => 0 | .sBInit => 1 | .sBFin => 2 | .sE => 3 | .sLut => 4
  | .sFsmMathA => 5 | .sFsmMerkle => 6 | .sFsmMathB => 7 | .sFsmCh => 8
  | .sDagAuth => 9 | .sMem => 10
  | .sM0 => 11 | .sM1 => 12 | .sM2 => 13 | .sM3 => 14
  | .dMerkle => 15 | .dPack => 16 | .dChain => 17 | .dPub => 18

theorem WhirVerRowMode.idx_lt (m : WhirVerRowMode) : m.idx < 19 := by
  cases m <;> decide

theorem whirVerSelector_oneHot (w : MacroRow Goldilocks)
    (hglob : ∀ r ∈ globalSelectorResiduals w, r = Goldilocks.zero)
    (hsub : ∀ r ∈ whirVerSubSelectorResiduals w, r = Goldilocks.zero) :
    let wE := mapMacroRow GoldilocksExt5.embed w
    let sels : List GoldilocksExt5 :=
      [ selG wE, selBInit wE, selBFin wE, selE wE,
        (selT wE).mul (selWhirVerLut wE),
        (selT wE).mul (selWhirVerSub wE ⟨0, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨1, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨2, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨3, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨4, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨5, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨6, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨7, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨8, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨9, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨10, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨11, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨12, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨13, by decide⟩) ]
    have hk : (whirVerRowModeOf w).idx < sels.length := WhirVerRowMode.idx_lt _
    (sels[(whirVerRowModeOf w).idx]'hk).toModel = 1 ∧
    ∀ i (hi : i < sels.length), i ≠ (whirVerRowModeOf w).idx → (sels[i]'hi).toModel = 0 := by
  have hmE : ∀ x : Goldilocks, (GoldilocksExt5.embed x).toModel = glM x := ext5_toModel_embed_gl
  have hTM : (selT (mapMacroRow GoldilocksExt5.embed w)).toModel = glM (selT w) := by
    change ext5ToModelHom.toFun (selT (mapMacroRow GoldilocksExt5.embed w)) = glToModelHom.toFun (selT w)
    rw [ext5ToModelHom.map_selT, glToModelHom.map_selT, mapMacroRow_embed_toModel]
  have hLutM : (selWhirVerLut (mapMacroRow GoldilocksExt5.embed w)).toModel = glM (selWhirVerLut w) := by
    change ext5ToModelHom.toFun (selWhirVerLut (mapMacroRow GoldilocksExt5.embed w)) = glToModelHom.toFun (selWhirVerLut w)
    rw [ext5ToModelHom.map_selWhirVerLut, glToModelHom.map_selWhirVerLut, mapMacroRow_embed_toModel]
  have hmul0 : ∀ (a b : GoldilocksExt5), a.toModel = 0 ∨ b.toModel = 0 → (a.mul b).toModel = 0 := by
    intro a b h; rw [ext5_toModel_mul]; rcases h with h | h <;> simp [h]
  have hmul1 : ∀ (a b : GoldilocksExt5), a.toModel = 1 → b.toModel = 1 → (a.mul b).toModel = 1 := by
    intro a b ha hb; rw [ext5_toModel_mul, ha, hb, mul_one]
  let wE := mapMacroRow GoldilocksExt5.embed w
  have hGM : (selG wE).toModel = glM (selG w) := hmE (selG w)
  have hBIM : (selBInit wE).toModel = glM (selBInit w) := hmE (selBInit w)
  have hBFM : (selBFin wE).toModel = glM (selBFin w) := hmE (selBFin w)
  have hEM : (selE wE).toModel = glM (selE w) := hmE (selE w)
  have hSubM : ∀ j : Fin 14, (selWhirVerSub wE j).toModel = glM (selWhirVerSub w j) := fun j => hmE (selWhirVerSub w j)
  let sels : List GoldilocksExt5 :=
    [ selG wE, selBInit wE, selBFin wE, selE wE, (selT wE).mul (selWhirVerLut wE),
      (selT wE).mul (selWhirVerSub wE ⟨0, by decide⟩), (selT wE).mul (selWhirVerSub wE ⟨1, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨2, by decide⟩), (selT wE).mul (selWhirVerSub wE ⟨3, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨4, by decide⟩), (selT wE).mul (selWhirVerSub wE ⟨5, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨6, by decide⟩), (selT wE).mul (selWhirVerSub wE ⟨7, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨8, by decide⟩), (selT wE).mul (selWhirVerSub wE ⟨9, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨10, by decide⟩), (selT wE).mul (selWhirVerSub wE ⟨11, by decide⟩),
      (selT wE).mul (selWhirVerSub wE ⟨12, by decide⟩), (selT wE).mul (selWhirVerSub wE ⟨13, by decide⟩) ]
  have hselsLen : sels.length = 19 := rfl
  have hselsSub : ∀ (j : Fin 14) (hj : 5 + j.val < sels.length),
      sels[5 + j.val]'hj = (selT wE).mul (selWhirVerSub wE j) := fun j _ => by fin_cases j <;> rfl
  rcases globalSelector_partition w hglob with
    ⟨hG, hBI, hE, hBF, hT⟩ | ⟨hG, hBI, hE, hBF, hT⟩ | ⟨hG, hBI, hE, hBF, hT⟩ | ⟨hG, hBI, hE, hBF, hT⟩ | ⟨hG, hBI, hE, hBF, hT⟩
  · have hmode : whirVerRowModeOf w = .sG := by unfold whirVerRowModeOf; simp [hG]
    have hT0 : (selT wE).toModel = 0 := by rw [hTM, hT, glM_zero']
    change (sels[(whirVerRowModeOf w).idx]'(WhirVerRowMode.idx_lt _)).toModel = 1 ∧ _
    simp only [hmode, WhirVerRowMode.idx]
    refine ⟨by change (selG wE).toModel = 1; rw [hGM, hG, glM_one'], fun i hi hne => ?_⟩
    by_cases hi5 : i < 5
    · match i with
      | 0 => exact absurd rfl hne
      | 1 => change (selBInit wE).toModel = 0; rw [hBIM, hBI, glM_zero']
      | 2 => change (selBFin wE).toModel = 0; rw [hBFM, hBF, glM_zero']
      | 3 => change (selE wE).toModel = 0; rw [hEM, hE, glM_zero']
      | 4 => exact hmul0 _ _ (Or.inl hT0)
      | _ + 5 => omega
    · have hi19 : i < 19 := hselsLen ▸ hi
      have hjLt : i - 5 < 14 := by omega
      let j : Fin 14 := ⟨i - 5, hjLt⟩
      have hij : i = 5 + j.val := by dsimp [j]; omega
      have hat : sels[i]'hi = (selT wE).mul (selWhirVerSub wE j) := by
        have := hselsSub j (by rw [hselsLen]; omega); simp only [← hij] at this; exact this
      rw [hat]; exact hmul0 _ _ (Or.inl hT0)
  · have hmode : whirVerRowModeOf w = .sBInit := by unfold whirVerRowModeOf; simp [hG, hBI, gl_zero_ne_one]
    have hT0 : (selT wE).toModel = 0 := by rw [hTM, hT, glM_zero']
    change (sels[(whirVerRowModeOf w).idx]'(WhirVerRowMode.idx_lt _)).toModel = 1 ∧ _
    simp only [hmode, WhirVerRowMode.idx]
    refine ⟨by change (selBInit wE).toModel = 1; rw [hBIM, hBI, glM_one'], fun i hi hne => ?_⟩
    by_cases hi5 : i < 5
    · match i with
      | 0 => change (selG wE).toModel = 0; rw [hGM, hG, glM_zero']
      | 1 => exact absurd rfl hne
      | 2 => change (selBFin wE).toModel = 0; rw [hBFM, hBF, glM_zero']
      | 3 => change (selE wE).toModel = 0; rw [hEM, hE, glM_zero']
      | 4 => exact hmul0 _ _ (Or.inl hT0)
      | _ + 5 => omega
    · have hi19 : i < 19 := hselsLen ▸ hi
      have hjLt : i - 5 < 14 := by omega
      let j : Fin 14 := ⟨i - 5, hjLt⟩
      have hij : i = 5 + j.val := by dsimp [j]; omega
      have hat : sels[i]'hi = (selT wE).mul (selWhirVerSub wE j) := by
        have := hselsSub j (by rw [hselsLen]; omega); simp only [← hij] at this; exact this
      rw [hat]; exact hmul0 _ _ (Or.inl hT0)
  · have hmode : whirVerRowModeOf w = .sE := by unfold whirVerRowModeOf; simp [hG, hBI, hBF, hE, gl_zero_ne_one]
    have hT0 : (selT wE).toModel = 0 := by rw [hTM, hT, glM_zero']
    change (sels[(whirVerRowModeOf w).idx]'(WhirVerRowMode.idx_lt _)).toModel = 1 ∧ _
    simp only [hmode, WhirVerRowMode.idx]
    refine ⟨by change (selE wE).toModel = 1; rw [hEM, hE, glM_one'], fun i hi hne => ?_⟩
    by_cases hi5 : i < 5
    · match i with
      | 0 => change (selG wE).toModel = 0; rw [hGM, hG, glM_zero']
      | 1 => change (selBInit wE).toModel = 0; rw [hBIM, hBI, glM_zero']
      | 2 => change (selBFin wE).toModel = 0; rw [hBFM, hBF, glM_zero']
      | 3 => exact absurd rfl hne
      | 4 => exact hmul0 _ _ (Or.inl hT0)
      | _ + 5 => omega
    · have hi19 : i < 19 := hselsLen ▸ hi
      have hjLt : i - 5 < 14 := by omega
      let j : Fin 14 := ⟨i - 5, hjLt⟩
      have hij : i = 5 + j.val := by dsimp [j]; omega
      have hat : sels[i]'hi = (selT wE).mul (selWhirVerSub wE j) := by
        have := hselsSub j (by rw [hselsLen]; omega); simp only [← hij] at this; exact this
      rw [hat]; exact hmul0 _ _ (Or.inl hT0)
  · have hmode : whirVerRowModeOf w = .sBFin := by unfold whirVerRowModeOf; simp [hG, hBI, hBF, gl_zero_ne_one]
    have hT0 : (selT wE).toModel = 0 := by rw [hTM, hT, glM_zero']
    change (sels[(whirVerRowModeOf w).idx]'(WhirVerRowMode.idx_lt _)).toModel = 1 ∧ _
    simp only [hmode, WhirVerRowMode.idx]
    refine ⟨by change (selBFin wE).toModel = 1; rw [hBFM, hBF, glM_one'], fun i hi hne => ?_⟩
    by_cases hi5 : i < 5
    · match i with
      | 0 => change (selG wE).toModel = 0; rw [hGM, hG, glM_zero']
      | 1 => change (selBInit wE).toModel = 0; rw [hBIM, hBI, glM_zero']
      | 2 => exact absurd rfl hne
      | 3 => change (selE wE).toModel = 0; rw [hEM, hE, glM_zero']
      | 4 => exact hmul0 _ _ (Or.inl hT0)
      | _ + 5 => omega
    · have hi19 : i < 19 := hselsLen ▸ hi
      have hjLt : i - 5 < 14 := by omega
      let j : Fin 14 := ⟨i - 5, hjLt⟩
      have hij : i = 5 + j.val := by dsimp [j]; omega
      have hat : sels[i]'hi = (selT wE).mul (selWhirVerSub wE j) := by
        have := hselsSub j (by rw [hselsLen]; omega); simp only [← hij] at this; exact this
      rw [hat]; exact hmul0 _ _ (Or.inl hT0)
  · have hT1 : (selT wE).toModel = 1 := by rw [hTM, hT, glM_one']
    rcases whirVerSubSelector_sound w hT hsub with ⟨hall0, hLut1⟩ | ⟨k0, hk0, hother0, hLut0⟩
    · have hmode : whirVerRowModeOf w = .sLut := by
        unfold whirVerRowModeOf; simp [hG, hBI, hBF, hE, hall0, gl_zero_ne_one]
      change (sels[(whirVerRowModeOf w).idx]'(WhirVerRowMode.idx_lt _)).toModel = 1 ∧ _
      simp only [hmode, WhirVerRowMode.idx]
      refine ⟨hmul1 _ _ hT1 (by rw [hLutM, hLut1, glM_one']), fun i hi hne => ?_⟩
      by_cases hi5 : i < 5
      · match i with
        | 0 => change (selG wE).toModel = 0; rw [hGM, hG, glM_zero']
        | 1 => change (selBInit wE).toModel = 0; rw [hBIM, hBI, glM_zero']
        | 2 => change (selBFin wE).toModel = 0; rw [hBFM, hBF, glM_zero']
        | 3 => change (selE wE).toModel = 0; rw [hEM, hE, glM_zero']
        | 4 => exact absurd rfl hne
        | _ + 5 => omega
      · have hi19 : i < 19 := hselsLen ▸ hi
        have hjLt : i - 5 < 14 := by omega
        let j : Fin 14 := ⟨i - 5, hjLt⟩
        have hij : i = 5 + j.val := by dsimp [j]; omega
        have hat : sels[i]'hi = (selT wE).mul (selWhirVerSub wE j) := by
          have := hselsSub j (by rw [hselsLen]; omega); simp only [← hij] at this; exact this
        rw [hat]; exact hmul0 _ _ (Or.inr (by rw [hSubM j, hall0 j, glM_zero']))
    · have hLutM0 : (selWhirVerLut wE).toModel = 0 := by rw [hLutM, hLut0, glM_zero']
      have hsub1 : (selWhirVerSub wE k0).toModel = 1 := by rw [hSubM k0, hk0, glM_one']
      have hsub0 : ∀ j : Fin 14, j ≠ k0 → (selWhirVerSub wE j).toModel = 0 := fun j hj => by
        rw [hSubM j, hother0 j hj, glM_zero']
      have hsubEq : ∀ j : Fin 14, (selWhirVerSub w j == 1) = decide (j = k0) := fun j => by
        by_cases hj : j = k0
        · subst hj; simp [hk0]
        · simp [hother0 j hj, hj, gl_zero_ne_one]
      let modeOfSub : Fin 14 → WhirVerRowMode
        | ⟨0, _⟩ => .sFsmMathA | ⟨1, _⟩ => .sFsmMerkle | ⟨2, _⟩ => .sFsmMathB
        | ⟨3, _⟩ => .sFsmCh | ⟨4, _⟩ => .sDagAuth | ⟨5, _⟩ => .sMem
        | ⟨6, _⟩ => .sM0 | ⟨7, _⟩ => .sM1 | ⟨8, _⟩ => .sM2 | ⟨9, _⟩ => .sM3
        | ⟨10, _⟩ => .dMerkle | ⟨11, _⟩ => .dPack | ⟨12, _⟩ => .dChain | ⟨_, _⟩ => .dPub
      have hidxSub : (modeOfSub k0).idx = 5 + k0.val := by fin_cases k0 <;> rfl
      have hmode : whirVerRowModeOf w = modeOfSub k0 := by
        fin_cases k0 <;>
          (unfold whirVerRowModeOf; simp only [hG, hBI, hBF, hE, hsubEq, gl_zero_ne_one, beq_iff_eq,
            decide_eq_true_eq, ↓reduceIte]; rfl)
      change (sels[(whirVerRowModeOf w).idx]'(WhirVerRowMode.idx_lt _)).toModel = 1 ∧ _
      simp only [hmode, hidxSub]
      refine ⟨by rw [hselsSub k0]; exact hmul1 _ _ hT1 hsub1, fun i hi hne => ?_⟩
      by_cases hi5 : i < 5
      · match i with
        | 0 => change (selG wE).toModel = 0; rw [hGM, hG, glM_zero']
        | 1 => change (selBInit wE).toModel = 0; rw [hBIM, hBI, glM_zero']
        | 2 => change (selBFin wE).toModel = 0; rw [hBFM, hBF, glM_zero']
        | 3 => change (selE wE).toModel = 0; rw [hEM, hE, glM_zero']
        | 4 => exact hmul0 _ _ (Or.inr hLutM0)
        | _ + 5 => omega
      · have hi19 : i < 19 := hselsLen ▸ hi
        have hjLt : i - 5 < 14 := by omega
        let j : Fin 14 := ⟨i - 5, hjLt⟩
        have hij : i = 5 + j.val := by dsimp [j]; omega
        have hjne : j ≠ k0 := fun h => hne (by rw [hij, h])
        have hat : sels[i]'hi = (selT wE).mul (selWhirVerSub wE j) := by
          have := hselsSub j (by rw [hselsLen]; omega); simp only [← hij] at this; exact this
        rw [hat]; exact hmul0 _ _ (Or.inr (hsub0 j hjne))

/-! ## 4. Hypercube Leaf-Sum Bridge & Complete `Model.Balanced` Extraction Theorems -/

private theorem bitsOfNat_equiv_sum {k : ℕ} (f : Fin (2 ^ k) → Fp5Model) :
    (∑ b : Fin k → Bool, f ⟨natOfBits b, natOfBits_lt b⟩) = ∑ g : Fin (2 ^ k), f g := by
  let e : (Fin k → Bool) ≃ Fin (2 ^ k) :=
    { toFun := fun b => ⟨natOfBits b, natOfBits_lt b⟩
      invFun := fun g => bitsOfNat k g.val
      left_inv := bitsOfNat_natOfBits
      right_inv := fun g => Fin.ext (natOfBits_bitsOfNat g.isLt) }
  exact Fintype.sum_equiv e (fun b => f (e b)) f (fun _ => rfl)

private theorem sum_mode_oneHot_fst
    (ms : List (GoldilocksExt5 × Array (GoldilocksExt5 × GoldilocksExt5)))
    (sels : List GoldilocksExt5) (hfst : ms.map Prod.fst = sels)
    (k : ℕ) (hkS : k < sels.length) (hkM : k < ms.length)
    (hone : (sels[k]'hkS).toModel = 1)
    (hzero : ∀ i (hi : i < sels.length), i ≠ k → (sels[i]'hi).toModel = 0)
    (f : Array (GoldilocksExt5 × GoldilocksExt5) → Fp5Model) :
    (ms.map fun p => p.1.toModel * f p.2).sum = f (ms[k]'hkM).2 := by
  refine sum_mode_oneHot ms k hkM ?_ ?_ f
  · have h1 : (ms.map Prod.fst)[k]'(by simp [hkM]) = (ms[k]'hkM).1 := List.getElem_map Prod.fst
    have h2 : (ms.map Prod.fst)[k]'(by simp [hkM]) = sels[k]'hkS := by simp only [hfst]
    rw [← h1, h2]; exact hone
  · intro i hi hne
    have h1 : (ms.map Prod.fst)[i]'(by simp [hi]) = (ms[i]'hi).1 := List.getElem_map Prod.fst
    have hiS : i < sels.length := by rw [← hfst, List.length_map]; exact hi
    have h2 : (ms.map Prod.fst)[i]'(by simp [hi]) = sels[i]'hiS := by simp only [hfst]
    rw [← h1, h2]; exact hzero i hiS hne

private theorem coreModes16_fst (alphaLu betaBus : GoldilocksExt5)
    (xHi : Array GoldilocksExt5) (wE : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5) :
    (coreModes16 alphaLu betaBus xHi wE sIn).toList.map Prod.fst =
      [ selG wE, selBInit wE, selBFin wE,
        (selTCore wE).mul (selSubLut wE),
        (selTCore wE).mul (selTSub wE ⟨0, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨1, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨2, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨3, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨4, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨5, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨6, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨7, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨8, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨9, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨10, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨11, by decide⟩),
        (selTCore wE).mul (selTSub wE ⟨12, by decide⟩) ] := by
  unfold coreModes16; rfl

private theorem whirVerModes16_fst (phaseTable : Array PhaseEntry) (alphaLu betaBus : GoldilocksExt5)
    (xHi : Array GoldilocksExt5) (wE : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5) :
    (whirVerModes16 phaseTable alphaLu betaBus xHi wE sIn).toList.map Prod.fst =
      [ selG wE, selBInit wE, selBFin wE, selE wE,
        (selT wE).mul (selWhirVerLut wE),
        (selT wE).mul (selWhirVerSub wE ⟨0, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨1, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨2, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨3, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨4, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨5, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨6, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨7, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨8, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨9, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨10, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨11, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨12, by decide⟩),
        (selT wE).mul (selWhirVerSub wE ⟨13, by decide⟩) ] := by
  unfold whirVerModes16; rfl

private theorem whirVerModes16_at (phaseTable : Array PhaseEntry) (alphaLu betaBus : GoldilocksExt5)
    (xHi : Array GoldilocksExt5) (wE : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5)
    (mode : WhirVerRowMode) :
    (whirVerModes16 phaseTable alphaLu betaBus xHi wE sIn).toList[mode.idx]?.map Prod.snd =
      some (match mode with
      | .sG => gCallLeaves alphaLu betaBus xHi wE sIn
      | .sBInit => b2InitLeaves alphaLu betaBus xHi wE
      | .sBFin => b2FinLeaves alphaLu betaBus xHi wE sIn
      | .sE => ext5DagLeaves alphaLu betaBus wE
      | .sLut => whirVerTableLeaves alphaLu betaBus xHi phaseTable wE
      | .sFsmMathA => fsmMathALeaves alphaLu betaBus wE
      | .sFsmMerkle => fsmMerkleLeaves alphaLu betaBus wE
      | .sFsmMathB => fsmMathBLeaves alphaLu betaBus wE
      | .sFsmCh => fsmChLeaves alphaLu betaBus wE
      | .sDagAuth => sDagAuthLeaves alphaLu betaBus wE
      | .sMem => sMemLeaves alphaLu betaBus wE
      | .sM0 => msgScheduleLeaves ⟨0, by decide⟩ alphaLu betaBus wE
      | .sM1 => msgScheduleLeaves ⟨1, by decide⟩ alphaLu betaBus wE
      | .sM2 => msgScheduleLeaves ⟨2, by decide⟩ alphaLu betaBus wE
      | .sM3 => msgScheduleLeaves ⟨3, by decide⟩ alphaLu betaBus wE
      | .dMerkle => whirVerDMerkleLeaves alphaLu betaBus wE
      | .dPack => dPackLeaves alphaLu betaBus wE
      | .dChain => dChainLeaves alphaLu betaBus wE
      | .dPub => dPubLeaves alphaLu betaBus wE) := by
  unfold whirVerModes16
  cases mode <;>
    simp only [WhirVerRowMode.idx, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.map_some]

/-- **Row-Level `CoreChipAir` v2 16-Leaf Rational Sum Theorem:** -/
theorem coreRow_leaves_ratSum {m : ℕ}
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (alphaLu betaBus : GoldilocksExt5)
    (hres : ∀ g : Fin (2 ^ (m - 2)),
      ∀ r ∈ coreChipV2Residuals inv2_32Base inv2Base inv256Base
        (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g), r = Goldilocks.zero)
    (bHi : Fin (m - 2) → Bool)
    (hne : ∀ it ∈ coreRowBusItems W ⟨natOfBits bHi, natOfBits_lt bHi⟩,
      alphaLu.toModel - (fpPoly it.toModel.2).eval betaBus.toModel ≠ 0) :
    (∀ bSlot : Fin 4 → Bool, coreLeafDenTable alphaLu betaBus W bHi bSlot ≠ 0) ∧
    (∑ bSlot : Fin 4 → Bool,
      coreLeafNumTable alphaLu betaBus W bHi bSlot /
      coreLeafDenTable alphaLu betaBus W bHi bSlot) =
    ((coreRowBusItems W ⟨natOfBits bHi, natOfBits_lt bHi⟩).map
      fun it => it.toModel.1 / (alphaLu.toModel - (fpPoly it.toModel.2).eval betaBus.toModel)).sum := by
  set g : Fin (2 ^ (m - 2)) := ⟨natOfBits bHi, natOfBits_lt bHi⟩
  have hbg : bitsOfNat (m - 2) g.val = bHi := bitsOfNat_natOfBits bHi
  have hglob : ∀ r ∈ coreGlobalSelectorResiduals (W g), r = Goldilocks.zero := fun r hr =>
    hres g r (by unfold coreChipV2Residuals coreBlake2bAirResiduals; simp [hr])
  have hsub : ∀ r ∈ coreSTSubSelectorResiduals (W g), r = Goldilocks.zero := fun r hr =>
    hres g r (by unfold coreChipV2Residuals coreBlake2bAirResiduals; simp [hr])
  obtain ⟨hone, hzero⟩ := coreSelector_oneHot (W g) hglob hsub
  set ms := (coreModes16 alphaLu betaBus (xHiOfFp5 (fun i => bitF (bHi i)))
    (mapMacroRow GoldilocksExt5.embed (W g)) (embedShiftIn (traceShiftIn W g))).toList
  have hfst := coreModes16_fst alphaLu betaBus (xHiOfFp5 (fun i => bitF (bHi i)))
    (mapMacroRow GoldilocksExt5.embed (W g)) (embedShiftIn (traceShiftIn W g))
  have hmsLen : ms.length = 17 := by
    have := congrArg List.length hfst; simpa [ms] using this
  have hkMs : (coreRowModeOf (W g)).idx < ms.length := by rw [hmsLen]; exact CoreRowMode.idx_lt _
  have hnum : ∀ bSlot : Fin 4 → Bool,
      coreLeafNumTable alphaLu betaBus W bHi bSlot =
      ((ms[(coreRowModeOf (W g)).idx]'hkMs).2[natOfBits bSlot]!.1.toModel) := fun bSlot =>
    sum_mode_oneHot_fst ms _ hfst (coreRowModeOf (W g)).idx (CoreRowMode.idx_lt _) hkMs hone hzero
      (fun arr => arr[natOfBits bSlot]!.1.toModel)
  have hden : ∀ bSlot : Fin 4 → Bool,
      coreLeafDenTable alphaLu betaBus W bHi bSlot =
      ((ms[(coreRowModeOf (W g)).idx]'hkMs).2[natOfBits bSlot]!.2.toModel) := fun bSlot =>
    sum_mode_oneHot_fst ms _ hfst (coreRowModeOf (W g)).idx (CoreRowMode.idx_lt _) hkMs hone hzero
      (fun arr => arr[natOfBits bSlot]!.2.toModel)
  have hmatch : ArrayMatchesBus alphaLu betaBus (ms[(coreRowModeOf (W g)).idx]'hkMs).2 16
      (coreRowBusItems W g) := by
    unfold coreRowBusItems
    rw [hbg]
    dsimp only
    generalize coreRowModeOf (W g) = mode at hkMs ⊢
    cases mode
    · exact gCallLeaves_matches alphaLu betaBus bHi (W g) (traceShiftIn W g)
    · exact b2InitLeaves_matches alphaLu betaBus bHi (W g)
    · exact b2FinLeaves_matches alphaLu betaBus bHi (W g) (traceShiftIn W g)
    · exact tableLeaves_matches alphaLu betaBus bHi (W g)
    · exact cpuAluLeaves_matches alphaLu betaBus (W g)
    · exact cpuMemExtLeaves_matches alphaLu betaBus (W g)
    · exact cpuIoLeaves_matches alphaLu betaBus (W g)
    · exact sRomLeaves_matches alphaLu betaBus (W g)
    · exact sMemLeaves_matches alphaLu betaBus (W g)
    · exact msgScheduleLeaves_matches ⟨0, by decide⟩ alphaLu betaBus (W g)
    · exact msgScheduleLeaves_matches ⟨1, by decide⟩ alphaLu betaBus (W g)
    · exact msgScheduleLeaves_matches ⟨2, by decide⟩ alphaLu betaBus (W g)
    · exact msgScheduleLeaves_matches ⟨3, by decide⟩ alphaLu betaBus (W g)
    · exact dMerkleLeaves_matches alphaLu betaBus (W g)
    · exact dPackLeaves_matches alphaLu betaBus (W g)
    · exact dChainLeaves_matches alphaLu betaBus (W g)
    · exact dPubLeaves_matches alphaLu betaBus (W g)
  obtain ⟨hd, hsum⟩ := hmatch.sum_eq hne
  refine ⟨fun bSlot => by rw [hden bSlot]; exact hd (natOfBits bSlot) (natOfBits_lt bSlot), ?_⟩
  have hrew : (∑ bSlot : Fin 4 → Bool,
        coreLeafNumTable alphaLu betaBus W bHi bSlot / coreLeafDenTable alphaLu betaBus W bHi bSlot) =
      ∑ j : Fin 16, (ms[(coreRowModeOf (W g)).idx]'hkMs).2[j.val]!.1.toModel /
        (ms[(coreRowModeOf (W g)).idx]'hkMs).2[j.val]!.2.toModel := by
    have h1 : (∑ bSlot : Fin 4 → Bool,
          coreLeafNumTable alphaLu betaBus W bHi bSlot / coreLeafDenTable alphaLu betaBus W bHi bSlot) =
        ∑ bSlot : Fin 4 → Bool,
          (ms[(coreRowModeOf (W g)).idx]'hkMs).2[natOfBits bSlot]!.1.toModel /
          (ms[(coreRowModeOf (W g)).idx]'hkMs).2[natOfBits bSlot]!.2.toModel :=
      Finset.sum_congr rfl fun bSlot _ => by rw [hnum bSlot, hden bSlot]
    rw [h1]
    exact bitsOfNat_equiv_sum (k := 4) fun j =>
      (ms[(coreRowModeOf (W g)).idx]'hkMs).2[j.val]!.1.toModel /
      (ms[(coreRowModeOf (W g)).idx]'hkMs).2[j.val]!.2.toModel
  rw [hrew, hsum]

/-- **Row-Level `WhirVerAir` 16-Leaf Rational Sum Theorem:** -/
theorem whirVerRow_leaves_ratSum {m : ℕ} (phaseTable : Array PhaseEntry)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (alphaLu betaBus : GoldilocksExt5)
    (hres : ∀ g : Fin (2 ^ (m - 2)),
      ∀ r ∈ whirVerAirResiduals inv2_32Base inv2Base inv256Base
        (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g), r = Goldilocks.zero)
    (bHi : Fin (m - 2) → Bool)
    (hne : ∀ it ∈ whirVerRowBusItems phaseTable W ⟨natOfBits bHi, natOfBits_lt bHi⟩,
      alphaLu.toModel - (fpPoly it.toModel.2).eval betaBus.toModel ≠ 0) :
    (∀ bSlot : Fin 4 → Bool, whirVerLeafDenTable phaseTable alphaLu betaBus W bHi bSlot ≠ 0) ∧
    (∑ bSlot : Fin 4 → Bool,
      whirVerLeafNumTable phaseTable alphaLu betaBus W bHi bSlot /
      whirVerLeafDenTable phaseTable alphaLu betaBus W bHi bSlot) =
    ((whirVerRowBusItems phaseTable W ⟨natOfBits bHi, natOfBits_lt bHi⟩).map
      fun it => it.toModel.1 / (alphaLu.toModel - (fpPoly it.toModel.2).eval betaBus.toModel)).sum := by
  set g : Fin (2 ^ (m - 2)) := ⟨natOfBits bHi, natOfBits_lt bHi⟩
  have hbg : bitsOfNat (m - 2) g.val = bHi := bitsOfNat_natOfBits bHi
  have hglob : ∀ r ∈ globalSelectorResiduals (W g), r = Goldilocks.zero := fun r hr =>
    hres g r (by unfold whirVerAirResiduals; simp [hr])
  have hsub : ∀ r ∈ whirVerSubSelectorResiduals (W g), r = Goldilocks.zero := fun r hr =>
    hres g r (by unfold whirVerAirResiduals; simp [hr])
  obtain ⟨hone, hzero⟩ := whirVerSelector_oneHot (W g) hglob hsub
  set ms := (whirVerModes16 phaseTable alphaLu betaBus (xHiOfFp5 (fun i => bitF (bHi i)))
    (mapMacroRow GoldilocksExt5.embed (W g)) (embedShiftIn (traceShiftIn W g))).toList
  have hfst := whirVerModes16_fst phaseTable alphaLu betaBus (xHiOfFp5 (fun i => bitF (bHi i)))
    (mapMacroRow GoldilocksExt5.embed (W g)) (embedShiftIn (traceShiftIn W g))
  have hmsLen : ms.length = 19 := by
    have := congrArg List.length hfst; simpa [ms] using this
  have hkMs : (whirVerRowModeOf (W g)).idx < ms.length := by rw [hmsLen]; exact WhirVerRowMode.idx_lt _
  have hnum : ∀ bSlot : Fin 4 → Bool,
      whirVerLeafNumTable phaseTable alphaLu betaBus W bHi bSlot =
      ((ms[(whirVerRowModeOf (W g)).idx]'hkMs).2[natOfBits bSlot]!.1.toModel) := fun bSlot =>
    sum_mode_oneHot_fst ms _ hfst (whirVerRowModeOf (W g)).idx (WhirVerRowMode.idx_lt _) hkMs hone hzero
      (fun arr => arr[natOfBits bSlot]!.1.toModel)
  have hden : ∀ bSlot : Fin 4 → Bool,
      whirVerLeafDenTable phaseTable alphaLu betaBus W bHi bSlot =
      ((ms[(whirVerRowModeOf (W g)).idx]'hkMs).2[natOfBits bSlot]!.2.toModel) := fun bSlot =>
    sum_mode_oneHot_fst ms _ hfst (whirVerRowModeOf (W g)).idx (WhirVerRowMode.idx_lt _) hkMs hone hzero
      (fun arr => arr[natOfBits bSlot]!.2.toModel)
  have hmatch : ArrayMatchesBus alphaLu betaBus (ms[(whirVerRowModeOf (W g)).idx]'hkMs).2 16
      (whirVerRowBusItems phaseTable W g) := by
    have hms2 := whirVerModes16_at phaseTable alphaLu betaBus (xHiOfFp5 (fun i => bitF (bHi i)))
      (mapMacroRow GoldilocksExt5.embed (W g)) (embedShiftIn (traceShiftIn W g)) (whirVerRowModeOf (W g))
    change ms[(whirVerRowModeOf (W g)).idx]?.map Prod.snd = _ at hms2
    rw [List.getElem?_eq_getElem hkMs, Option.map_some, Option.some.injEq] at hms2
    rw [hms2]
    unfold whirVerRowBusItems
    rw [hbg]
    dsimp only
    cases whirVerRowModeOf (W g)
    · exact gCallLeaves_matches alphaLu betaBus bHi (W g) (traceShiftIn W g)
    · exact b2InitLeaves_matches alphaLu betaBus bHi (W g)
    · exact b2FinLeaves_matches alphaLu betaBus bHi (W g) (traceShiftIn W g)
    · exact ext5DagLeaves_matches alphaLu betaBus (W g)
    · have hgval : g.val = natOfBits bHi := rfl
      rw [hgval]
      exact whirVerTableLeaves_matches alphaLu betaBus bHi phaseTable (W g)
    · exact fsmMathALeaves_matches alphaLu betaBus (W g)
    · exact fsmMerkleLeaves_matches alphaLu betaBus (W g)
    · exact fsmMathBLeaves_matches alphaLu betaBus (W g)
    · exact fsmChLeaves_matches alphaLu betaBus (W g)
    · exact sDagAuthLeaves_matches alphaLu betaBus (W g)
    · exact sMemLeaves_matches alphaLu betaBus (W g)
    · exact msgScheduleLeaves_matches ⟨0, by decide⟩ alphaLu betaBus (W g)
    · exact msgScheduleLeaves_matches ⟨1, by decide⟩ alphaLu betaBus (W g)
    · exact msgScheduleLeaves_matches ⟨2, by decide⟩ alphaLu betaBus (W g)
    · exact msgScheduleLeaves_matches ⟨3, by decide⟩ alphaLu betaBus (W g)
    · exact whirVerDMerkleLeaves_matches alphaLu betaBus (W g)
    · exact dPackLeaves_matches alphaLu betaBus (W g)
    · exact dChainLeaves_matches alphaLu betaBus (W g)
    · exact dPubLeaves_matches alphaLu betaBus (W g)
  obtain ⟨hd, hsum⟩ := hmatch.sum_eq hne
  refine ⟨fun bSlot => by rw [hden bSlot]; exact hd (natOfBits bSlot) (natOfBits_lt bSlot), ?_⟩
  have hrew : (∑ bSlot : Fin 4 → Bool,
        whirVerLeafNumTable phaseTable alphaLu betaBus W bHi bSlot /
        whirVerLeafDenTable phaseTable alphaLu betaBus W bHi bSlot) =
      ∑ j : Fin 16, (ms[(whirVerRowModeOf (W g)).idx]'hkMs).2[j.val]!.1.toModel /
        (ms[(whirVerRowModeOf (W g)).idx]'hkMs).2[j.val]!.2.toModel := by
    have h1 : (∑ bSlot : Fin 4 → Bool,
          whirVerLeafNumTable phaseTable alphaLu betaBus W bHi bSlot /
          whirVerLeafDenTable phaseTable alphaLu betaBus W bHi bSlot) =
        ∑ bSlot : Fin 4 → Bool,
          (ms[(whirVerRowModeOf (W g)).idx]'hkMs).2[natOfBits bSlot]!.1.toModel /
          (ms[(whirVerRowModeOf (W g)).idx]'hkMs).2[natOfBits bSlot]!.2.toModel :=
      Finset.sum_congr rfl fun bSlot _ => by rw [hnum bSlot, hden bSlot]
    rw [h1]
    exact bitsOfNat_equiv_sum (k := 4) fun j =>
      (ms[(whirVerRowModeOf (W g)).idx]'hkMs).2[j.val]!.1.toModel /
      (ms[(whirVerRowModeOf (W g)).idx]'hkMs).2[j.val]!.2.toModel
  rw [hrew, hsum]

private theorem traceBus_ratSum_bridge {m : ℕ} (hm : 2 ≤ m)
    (leafN leafD : (Fin (m - 2) → Bool) → (Fin 4 → Bool) → Fp5Model)
    (rowItems : Fin (2 ^ (m - 2)) → List GlBusItem)
    (alphaLu betaBus : GoldilocksExt5)
    (hrow : ∀ bHi : Fin (m - 2) → Bool,
      (∀ it ∈ rowItems ⟨natOfBits bHi, natOfBits_lt bHi⟩,
        alphaLu.toModel - (fpPoly it.toModel.2).eval betaBus.toModel ≠ 0) →
      (∀ bSlot : Fin 4 → Bool, leafD bHi bSlot ≠ 0) ∧
      (∑ bSlot : Fin 4 → Bool, leafN bHi bSlot / leafD bHi bSlot) =
        ((rowItems ⟨natOfBits bHi, natOfBits_lt bHi⟩).map
          fun it => it.toModel.1 / (alphaLu.toModel - (fpPoly it.toModel.2).eval betaBus.toModel)).sum)
    (hne : ∀ it ∈ ((List.finRange (2 ^ (m - 2))).flatMap rowItems).map GlBusItem.toModel,
      alphaLu.toModel - (fpPoly it.2).eval betaBus.toModel ≠ 0) :
    (∀ b : Fin (m + 2) → Bool, flattenLeafTable hm leafD b ≠ 0) ∧
    (∑ b : Fin (m + 2) → Bool, flattenLeafTable hm leafN b / flattenLeafTable hm leafD b) =
      ((((List.finRange (2 ^ (m - 2))).flatMap rowItems).map GlBusItem.toModel).map
        fun it => it.1 / (alphaLu.toModel - (fpPoly it.2).eval betaBus.toModel)).sum := by
  have hrowNe : ∀ bHi : Fin (m - 2) → Bool,
      ∀ it ∈ rowItems ⟨natOfBits bHi, natOfBits_lt bHi⟩,
        alphaLu.toModel - (fpPoly it.toModel.2).eval betaBus.toModel ≠ 0 :=
    fun bHi it hit => hne it.toModel (List.mem_map.mpr
      ⟨it, List.mem_flatMap.mpr ⟨⟨natOfBits bHi, natOfBits_lt bHi⟩, List.mem_finRange _, hit⟩, rfl⟩)
  refine ⟨fun b => ?_, ?_⟩
  · exact (hrow _ (hrowNe _)).1 _
  · rw [show (∑ b : Fin (m + 2) → Bool, flattenLeafTable hm leafN b / flattenLeafTable hm leafD b) =
        ∑ b : Fin (m + 2) → Bool, flattenLeafTable hm (fun bHi bSlot => leafN bHi bSlot / leafD bHi bSlot) b from rfl,
      flattenLeafTable_sum hm (fun bHi bSlot => leafN bHi bSlot / leafD bHi bSlot)]
    have h1 : (∑ bHi : Fin (m - 2) → Bool, ∑ bSlot : Fin 4 → Bool, leafN bHi bSlot / leafD bHi bSlot) =
        ∑ bHi : Fin (m - 2) → Bool,
          ((rowItems ⟨natOfBits bHi, natOfBits_lt bHi⟩).map
            fun it => it.toModel.1 / (alphaLu.toModel - (fpPoly it.toModel.2).eval betaBus.toModel)).sum :=
      Finset.sum_congr rfl fun bHi _ => (hrow bHi (hrowNe bHi)).2
    rw [h1, bitsOfNat_equiv_sum (k := m - 2) (fun g =>
      ((rowItems g).map fun it => it.toModel.1 / (alphaLu.toModel - (fpPoly it.toModel.2).eval betaBus.toModel)).sum)]
    rw [List.map_map, List.map_flatMap, list_sum_flatMap, Fin.sum_univ_def]
    rfl

/-- **Complete `CoreChipAir` v2 Transparent GKR + LogUp → `Model.Balanced` Extraction Theorem:** -/
theorem coreChipV2_gkr_logup_extract_transparent {m : ℕ} (hm : 5 ≤ m)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (alphaLu betaBus pubRat den0 vNum vDen : GoldilocksExt5)
    (signedPubEntries : Array SignedPubEntry)
    (rLu : Array GoldilocksExt5) (hrLu : rLu.size = m + 2)
    (hpubRat : computeSignedPubRat alphaLu betaBus signedPubEntries = some pubRat)
    (hdenNe : den0 ≠ GoldilocksExt5.zero)
    (chain : GkrTransChain 0 (gkrLayerSchedule (m + 2)).toList #[] (pubRat.mul den0) den0 rLu vNum vDen)
    (hres : ∀ g : Fin (2 ^ (m - 2)),
      ∀ r ∈ coreChipV2Residuals inv2_32Base inv2Base inv256Base
        (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g), r = Goldilocks.zero)
    (hvN : vNum.toModel = Multilinear.mleEval
      (fun bHi => Multilinear.mleEval (coreLeafNumTable alphaLu betaBus W bHi)
        (fun i : Fin 4 => ((rLu.extract 0 4)[i.val]!).toModel))
      (Qrom.arrayToFinExt5 (m - 2) (rLu.extract 4 rLu.size)))
    (hvD : vDen.toModel = Multilinear.mleEval
      (fun bHi => Multilinear.mleEval (coreLeafDenTable alphaLu betaBus W bHi)
        (fun i : Fin 4 => ((rLu.extract 0 4)[i.val]!).toModel))
      (Qrom.arrayToFinExt5 (m - 2) (rLu.extract 4 rLu.size)))
    (hnoGkr : ¬ BadGkrTransChain chain
      (castCube (by simp [(gkrLayerSchedule_valid (m + 2)).2]) (flattenLeafTable (by omega) (coreLeafNumTable alphaLu betaBus W)))
      (castCube (by simp [(gkrLayerSchedule_valid (m + 2)).2]) (flattenLeafTable (by omega) (coreLeafDenTable alphaLu betaBus W))))
    (hnoAlpha : ¬ BadLogUpAlpha ((coreTraceBusItems W).map GlBusItem.toModel ++ negSignedPubBusItems signedPubEntries) alphaLu.toModel)
    (hnoBeta : ¬ BadLogUpBeta ((coreTraceBusItems W).map GlBusItem.toModel ++ negSignedPubBusItems signedPubEntries) alphaLu.toModel betaBus.toModel) :
    Cryptix.CertiFRI.Stark.Model.Balanced
      ((coreTraceBusItems W).map GlBusItem.toModel ++ negSignedPubBusItems signedPubEntries) := by
  have hm2 : 2 ≤ m := by omega
  have hLN : vNum.toModel = Multilinear.mleEval (flattenLeafTable hm2 (coreLeafNumTable alphaLu betaBus W))
      (Qrom.arrayToFinExt5 (m + 2) rLu) := by
    rw [hvN, flattenLeafTable_mleEval hm2 _ rLu hrLu]
  have hLD : vDen.toModel = Multilinear.mleEval (flattenLeafTable hm2 (coreLeafDenTable alphaLu betaBus W))
      (Qrom.arrayToFinExt5 (m + 2) rLu) := by
    rw [hvD, flattenLeafTable_mleEval hm2 _ rLu hrLu]
  obtain ⟨hroot, _⟩ := gkrTrans_extract_root hdenNe chain _ _ hLN hLD hnoGkr
  exact gkr_root_implies_balanced _ _ ((coreTraceBusItems W).map GlBusItem.toModel) signedPubEntries
    alphaLu betaBus pubRat hpubRat
    (traceBus_ratSum_bridge hm2 _ _ (coreRowBusItems W) alphaLu betaBus
      (coreRow_leaves_ratSum W alphaLu betaBus hres))
    hroot hnoAlpha hnoBeta

/-- **Complete `WhirVerAir` Transparent GKR + LogUp → `Model.Balanced` Extraction Theorem:** -/
theorem whirVer_gkr_logup_extract_transparent {m : ℕ} (hm : 5 ≤ m)
    (phaseTable : Array PhaseEntry)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (alphaLu betaBus pubRat den0 vNum vDen : GoldilocksExt5)
    (signedPubEntries : Array SignedPubEntry)
    (rLu : Array GoldilocksExt5) (hrLu : rLu.size = m + 2)
    (hpubRat : computeSignedPubRat alphaLu betaBus signedPubEntries = some pubRat)
    (hdenNe : den0 ≠ GoldilocksExt5.zero)
    (chain : GkrTransChain 0 (gkrLayerSchedule (m + 2)).toList #[] (pubRat.mul den0) den0 rLu vNum vDen)
    (hres : ∀ g : Fin (2 ^ (m - 2)),
      ∀ r ∈ whirVerAirResiduals inv2_32Base inv2Base inv256Base
        (xHiOfBool (bitsOfNat (m - 2) g.val)) (W g) (traceShiftIn W g), r = Goldilocks.zero)
    (hvN : vNum.toModel = Multilinear.mleEval
      (fun bHi => Multilinear.mleEval (whirVerLeafNumTable phaseTable alphaLu betaBus W bHi)
        (fun i : Fin 4 => ((rLu.extract 0 4)[i.val]!).toModel))
      (Qrom.arrayToFinExt5 (m - 2) (rLu.extract 4 rLu.size)))
    (hvD : vDen.toModel = Multilinear.mleEval
      (fun bHi => Multilinear.mleEval (whirVerLeafDenTable phaseTable alphaLu betaBus W bHi)
        (fun i : Fin 4 => ((rLu.extract 0 4)[i.val]!).toModel))
      (Qrom.arrayToFinExt5 (m - 2) (rLu.extract 4 rLu.size)))
    (hnoGkr : ¬ BadGkrTransChain chain
      (castCube (by simp [(gkrLayerSchedule_valid (m + 2)).2]) (flattenLeafTable (by omega) (whirVerLeafNumTable phaseTable alphaLu betaBus W)))
      (castCube (by simp [(gkrLayerSchedule_valid (m + 2)).2]) (flattenLeafTable (by omega) (whirVerLeafDenTable phaseTable alphaLu betaBus W))))
    (hnoAlpha : ¬ BadLogUpAlpha ((whirVerTraceBusItems phaseTable W).map GlBusItem.toModel ++ negSignedPubBusItems signedPubEntries) alphaLu.toModel)
    (hnoBeta : ¬ BadLogUpBeta ((whirVerTraceBusItems phaseTable W).map GlBusItem.toModel ++ negSignedPubBusItems signedPubEntries) alphaLu.toModel betaBus.toModel) :
    Cryptix.CertiFRI.Stark.Model.Balanced
      ((whirVerTraceBusItems phaseTable W).map GlBusItem.toModel ++ negSignedPubBusItems signedPubEntries) := by
  have hm2 : 2 ≤ m := by omega
  have hLN : vNum.toModel = Multilinear.mleEval (flattenLeafTable hm2 (whirVerLeafNumTable phaseTable alphaLu betaBus W))
      (Qrom.arrayToFinExt5 (m + 2) rLu) := by
    rw [hvN, flattenLeafTable_mleEval hm2 _ rLu hrLu]
  have hLD : vDen.toModel = Multilinear.mleEval (flattenLeafTable hm2 (whirVerLeafDenTable phaseTable alphaLu betaBus W))
      (Qrom.arrayToFinExt5 (m + 2) rLu) := by
    rw [hvD, flattenLeafTable_mleEval hm2 _ rLu hrLu]
  obtain ⟨hroot, _⟩ := gkrTrans_extract_root hdenNe chain _ _ hLN hLD hnoGkr
  exact gkr_root_implies_balanced _ _ ((whirVerTraceBusItems phaseTable W).map GlBusItem.toModel) signedPubEntries
    alphaLu betaBus pubRat hpubRat
    (traceBus_ratSum_bridge hm2 _ _ (whirVerRowBusItems phaseTable W) alphaLu betaBus
      (whirVerRow_leaves_ratSum phaseTable W alphaLu betaBus hres))
    hroot hnoAlpha hnoBeta

/-- **Complete `WhirVerAir` Hiding ZK GKR + LogUp → `Model.Balanced` Extraction Theorem:** -/
theorem whirVer_gkr_logup_extract_zk {m : ℕ} (hm : 5 ≤ m)
    (phaseTable : Array PhaseEntry)
    (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (g : Nat → Fp5Model)
    (alphaLu betaBus pubRat y0 vDen0 yFinal vNum vDen lamNum lamDen offsetAir : GoldilocksExt5)
    (signedPubEntries : Array SignedPubEntry)
    (rLu zAirExt : Array GoldilocksExt5) (maskEvalAir offsetSh : GoldilocksExt5)
    (zShExt : Array GoldilocksExt5) (maskEvalSh : GoldilocksExt5)
    (records : Array GkrZkLayerRecord)
    (hrLu : rLu.size = m + 2)
    (hpubRat : computeSignedPubRat alphaLu betaBus signedPubEntries = some pubRat)
    (hy0Ne1 : y0 ≠ GoldilocksExt5.one)
    (hrecsSz : records.size = (gkrLayerSchedule (m + 2)).size)
    (hrecsSpec : ∀ i < records.size,
      records[i]!.spec = (gkrLayerSchedule (m + 2))[i]! ∧ records[i]!.uL.size = records[i]!.spec.bitDepth)
    (hdiscs0 : ∀ d ∈ hop4ZkMaskDiscrepancies g (Hop4ZkMaskLayout.build m) pubRat records rLu yFinal
      lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh, d = 0)
    (chain : GkrZkChain 0 0 (gkrLayerSchedule (m + 2)).toList records.toList #[] y0
      (pubRat.mul vDen0) vDen0 rLu yFinal vNum vDen)
    (hres : ∀ idx : Fin (2 ^ (m - 2)),
      ∀ r ∈ whirVerAirResiduals inv2_32Base inv2Base inv256Base
        (xHiOfBool (bitsOfNat (m - 2) idx.val)) (W idx) (traceShiftIn W idx), r = Goldilocks.zero)
    (hvN : vNum.toModel - yFinal.toModel * gkrSpillRNum g (Hop4ZkMaskLayout.build m) records.size pubRat rLu =
      (1 - yFinal.toModel) * Multilinear.mleEval
        (fun bHi => Multilinear.mleEval (whirVerLeafNumTable phaseTable alphaLu betaBus W bHi)
          (fun i : Fin 4 => ((rLu.extract 0 4)[i.val]!).toModel))
        (Qrom.arrayToFinExt5 (m - 2) (rLu.extract 4 rLu.size)))
    (hvD : vDen.toModel - yFinal.toModel * gkrSpillRDen g (Hop4ZkMaskLayout.build m) records.size rLu =
      (1 - yFinal.toModel) * Multilinear.mleEval
        (fun bHi => Multilinear.mleEval (whirVerLeafDenTable phaseTable alphaLu betaBus W bHi)
          (fun i : Fin 4 => ((rLu.extract 0 4)[i.val]!).toModel))
        (Qrom.arrayToFinExt5 (m - 2) (rLu.extract 4 rLu.size)))
    (hnoGkr : ¬ BadGkrZkChain g (Hop4ZkMaskLayout.build m) pubRat chain
      (castCube (by simp [(gkrLayerSchedule_valid (m + 2)).2]) (flattenLeafTable (by omega) (whirVerLeafNumTable phaseTable alphaLu betaBus W)))
      (castCube (by simp [(gkrLayerSchedule_valid (m + 2)).2]) (flattenLeafTable (by omega) (whirVerLeafDenTable phaseTable alphaLu betaBus W))))
    (hnoAlpha : ¬ BadLogUpAlpha ((whirVerTraceBusItems phaseTable W).map GlBusItem.toModel ++ negSignedPubBusItems signedPubEntries) alphaLu.toModel)
    (hnoBeta : ¬ BadLogUpBeta ((whirVerTraceBusItems phaseTable W).map GlBusItem.toModel ++ negSignedPubBusItems signedPubEntries) alphaLu.toModel betaBus.toModel) :
    Cryptix.CertiFRI.Stark.Model.Balanced
      ((whirVerTraceBusItems phaseTable W).map GlBusItem.toModel ++ negSignedPubBusItems signedPubEntries) := by
  have hm2 : 2 ≤ m := by omega
  have hLN : vNum.toModel - yFinal.toModel * gkrSpillRNum g (Hop4ZkMaskLayout.build m) records.size pubRat rLu =
      (1 - yFinal.toModel) * Multilinear.mleEval (flattenLeafTable hm2 (whirVerLeafNumTable phaseTable alphaLu betaBus W))
        (Qrom.arrayToFinExt5 (m + 2) rLu) := by
    rw [hvN, flattenLeafTable_mleEval hm2 _ rLu hrLu]
  have hLD : vDen.toModel - yFinal.toModel * gkrSpillRDen g (Hop4ZkMaskLayout.build m) records.size rLu =
      (1 - yFinal.toModel) * Multilinear.mleEval (flattenLeafTable hm2 (whirVerLeafDenTable phaseTable alphaLu betaBus W))
        (Qrom.arrayToFinExt5 (m + 2) rLu) := by
    rw [hvD, flattenLeafTable_mleEval hm2 _ rLu hrLu]
  have hroot := gkrZk_extract_root hm hy0Ne1 ⟨hrecsSz, fun k hk => (hrecsSpec k hk).1⟩
    hdiscs0 chain _ _ hLN hLD hnoGkr
  exact gkr_root_implies_balanced _ _ ((whirVerTraceBusItems phaseTable W).map GlBusItem.toModel) signedPubEntries
    alphaLu betaBus pubRat hpubRat
    (traceBus_ratSum_bridge hm2 _ _ (whirVerRowBusItems phaseTable W) alphaLu betaBus
      (whirVerRow_leaves_ratSum phaseTable W alphaLu betaBus hres))
    hroot hnoAlpha hnoBeta

/-! ## 5. Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.coreChipV2_gkr_logup_extract_transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coreChipV2_gkr_logup_extract_transparent

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.whirVer_gkr_logup_extract_transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms whirVer_gkr_logup_extract_transparent

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.whirVer_gkr_logup_extract_zk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms whirVer_gkr_logup_extract_zk

end Cryptix.CertiWHIR.Exec.TraceExtract
