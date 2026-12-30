import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.WhirBody
import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.ProdTables
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound

/-!
# Concrete `WhirVerTables` FSM Schedule Soundness (`WhirVerScheduleSound`)

Instantiates our compositional Hoare-logic verification of `runWhirVerFsm` across ALL **9**
production `prodWhirVerConfigFor` configurations in `Cryptix.CertiWHIR.WhirVerTables` (compiled
with `H4MemLayout.safe256`, `maxQueries = 256`):
- **3 Direct `Hop 4` / `Hop 4a` configs** (`viaM24Bridge = false`, `Shards1` / `Shards5` / `Shards8`),
  verifying `Hop 3` transparent `CoreChipAir` v2 (`verifyBoundHop3TransparentForProgWith` + `hop3VkDigest64`),
- **6 Bridged `Hop 4b` configs** (`viaM24Bridge = true`, `Shards1` / `Shards5` / `Shards8` × `v7J` / `cdhz25`),
  verifying `Hop 4a` `m = 24` transparent `WhirVerAir` (`verifyBoundHop4TransparentForWhirVerWith` + `hop4aVkDigest64`),

and plugs them directly into `Hop4AirSound.hop4_air_implies_verifyBoundHop3Transparent`,
`Hop4AirSound.hop4_air_implies_verifyTransparentMulti`, and
`Hop4AirSound.hop4_bridge_zk_implies_verifyTransparentMulti` — ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms, and **ZERO `NoLeafAlias` hypothesis**!

## Explicit Soundness Boundaries & Remaining Hypotheses
Every production theorem in this module discharges `cfg.phaseTable` schedule soundness AND
`NoLeafAlias` unconditionally (via `noLeafAlias_of_ge_256` on `H4MemLayout.safe256`). The
remaining explicit proof boundaries are:
1. **DAG Oracle Authentication (`DirectHop3DagSpec` / `BridgedHop4aDagSpec`):** `runWhirVerFsm`
   reads `tape.dagRegs` via `OP_CH_DAG_POP`, which is authenticated in `WhirVerAir` by `s_DagAuth`
   + `cfg.innerDagDigest64` rather than by `cfg.phaseTable` alone; this contract is parameterized
   explicitly via `DirectHop3DagSpec` / `BridgedHop4aDagSpec` (and `hDagAll` / `hDag4a` / `hDag4b`
   in the `Hop4AirSound` compositions).
2. **Program Config Validity (`hcfgValid : hop3Cfg.isValid = true`):** required by
   `verifyBoundHop3TransparentForProgWith` for the inner `Hop 3` program configuration `hop3Cfg`
   (while `prodWhirVerConfigFor_isValid` discharges `cfg4a.isValid = true` automatically for all 6
   bridged configs).
3. **Trace Extraction (`hExtract4a`, bridged 2-hop corollary only):** Boundary 2B bridge converting
   an accepted `Hop 4a` transparent proof (`verifyBoundHop4TransparentForWhirVerWith`) into a
   `WhirVerAirTrace` for `cfg4a`.
4. **Execution-Scoped Rejection-Sampling Non-Exhaustion (`¬ ChStuckOnTape tape`):**
   `Verify.lean::chSampleBaseAuxWith` caps rejection sampling at `64` consecutive non-canonical
   `u64` draws whereas `emitSubChSampExt5` loops until a canonical `< Goldilocks.P64` draw.
   `ChStuckOnTape tape` requires a handle `h` in the execution's own `tape.b2Table` matching a real
   `BLAKE2b-512` `.whirSqueeze` output `whirSqueezeDigest st rnd ctr` such that ALL `56` 64-bit
   output words across `7` consecutive squeeze blocks `ctr + 0 .. ctr + 6` are non-canonical
   (`≥ Goldilocks.P64`, probability `≈ 2^{-1792}` under uniform `BLAKE2b-512` outputs). Section 6
   proves kernel-checked non-vacuity witnesses (`nonvacuous_not_chStuckOnTape` and
   `nonvacuous_not_chStuckOnTape_realBlake2b`) with ZERO axioms.
5. **Historical P0-2 Audit Regression Witness (`audit_p0_2_prod160_alias_gap`):** preserved in
   Section 5 documenting the earlier `prod160` (`maxQueries = 160 < 256`) leaf-table aliasing
   window resolved by upgrading `WhirVerTables.lean` to `H4MemLayout.safe256`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerScheduleSound

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.WhirVerTables
  Cryptix.CertiWHIR.Exec.Hop4AirSound
  Cryptix.CertiWHIR.Exec.WhirVerSchedule

/-! ## 1. Production `ScheduleParamsValid` & `WhirVerConfig.isValid` -/

private theorem pushU64LE_size (bs : ByteArray) (v : UInt64) :
    (pushU64LE bs v).size = bs.size + 8 := by
  unfold pushU64LE ByteArray.size ByteArray.push
  simp only [Array.size_push]

private theorem encodeSeedHeader_size (p : WhirParams) (hm : p.mode = .transparent) :
    p.encodeSeedHeader.size = 84 + 8 * p.queries.length := by
  unfold WhirParams.encodeSeedHeader
  have hfold : ∀ (qs : List Nat) (acc : ByteArray),
      (qs.foldl (fun a q => pushU64LE a q.toUInt64) acc).size = acc.size + 8 * qs.length := by
    intro qs; induction qs with
    | nil => intro acc; simp
    | cons _ tl ih =>
      intro acc; rw [List.foldl_cons, ih, pushU64LE_size, List.length_cons]; omega
  rw [hfold, pushU64LE_size, pushU64LE_size, pushU64LE_size, pushU64LE_size, pushU64LE_size,
    pushU64LE_size, pushU64LE_size, pushU64LE_size, pushU64LE_size, pushU64LE_size, hm]
  have h4 : WhirMode.transparent.headerPrefix.size = 4 := rfl
  rw [h4]

/-- All 3 production direct `Hop 3` schedules (`Shards1` / `Shards5` / `Shards8`) satisfy
every arithmetic and shape invariant of `ScheduleParamsValid`. -/
theorem prodDirect_paramsValid (tier : Hop3Tier) :
    ScheduleParamsValid (prodSpDirect tier) := by
  cases tier with
  | s1 =>
    refine ⟨rfl, by decide, rfl, rfl, rfl, by decide,
      by rw [encodeSeedHeader_size _ rfl]; decide,
      by rw [encodeSeedHeader_size _ rfl]; decide,
      by unfold ScheduleParams.vkPrefixLen ScheduleParams.seedHdrLen; rw [encodeSeedHeader_size _ rfl]; decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      ?_, ?_, by decide⟩
    · intro r hr
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
        change r < 5 at hr; omega
      rcases hr' with rfl | rfl | rfl | rfl | rfl
      · exact ⟨65, rfl, by decide, by decide⟩
      · exact ⟨49, rfl, by decide, by decide⟩
      · exact ⟨41, rfl, by decide, by decide⟩
      · exact ⟨35, rfl, by decide, by decide⟩
      · exact ⟨32, rfl, by decide, by decide⟩
    · intro r hr
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
        change r < 5 at hr; omega
      rcases hr' with rfl | rfl | rfl | rfl | rfl <;> decide
  | s5 =>
    refine ⟨rfl, by decide, rfl, rfl, rfl, by decide,
      by rw [encodeSeedHeader_size _ rfl]; decide,
      by rw [encodeSeedHeader_size _ rfl]; decide,
      by unfold ScheduleParams.vkPrefixLen ScheduleParams.seedHdrLen; rw [encodeSeedHeader_size _ rfl]; decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      ?_, ?_, by decide⟩
    · intro r hr
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
        change r < 6 at hr; omega
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨101, rfl, by decide, by decide⟩
      · exact ⟨69, rfl, by decide, by decide⟩
      · exact ⟨54, rfl, by decide, by decide⟩
      · exact ⟨44, rfl, by decide, by decide⟩
      · exact ⟨38, rfl, by decide, by decide⟩
      · exact ⟨33, rfl, by decide, by decide⟩
    · intro r hr
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
        change r < 6 at hr; omega
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | s8 =>
    refine ⟨rfl, by decide, rfl, rfl, rfl, by decide,
      by rw [encodeSeedHeader_size _ rfl]; decide,
      by rw [encodeSeedHeader_size _ rfl]; decide,
      by unfold ScheduleParams.vkPrefixLen ScheduleParams.seedHdrLen; rw [encodeSeedHeader_size _ rfl]; decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      ?_, ?_, by decide⟩
    · intro r hr
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
        change r < 6 at hr; omega
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨103, rfl, by decide, by decide⟩
      · exact ⟨70, rfl, by decide, by decide⟩
      · exact ⟨54, rfl, by decide, by decide⟩
      · exact ⟨45, rfl, by decide, by decide⟩
      · exact ⟨38, rfl, by decide, by decide⟩
      · exact ⟨34, rfl, by decide, by decide⟩
    · intro r hr
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
        change r < 6 at hr; omega
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- All 6 production bridged `Hop 4b → Hop 4a` schedules (`Shards1`/`Shards5`/`Shards8` ×
`v7J`/`cdhz25`) satisfy every arithmetic and shape invariant of `ScheduleParamsValid`. -/
theorem prodBridged_paramsValid (tier : Hop3Tier) (preset : Hop4Preset) :
    ScheduleParamsValid (prodSpBridged tier preset) := by
  cases tier <;> cases preset <;>
  · refine ⟨rfl, by decide, rfl, rfl, rfl, by decide,
      by rw [encodeSeedHeader_size _ rfl]; decide,
      by rw [encodeSeedHeader_size _ rfl]; decide,
      by unfold ScheduleParams.vkPrefixLen ScheduleParams.seedHdrLen; rw [encodeSeedHeader_size _ rfl]; decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      ?_, ?_, by decide⟩
    · intro r hr
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
        change r < 5 at hr; omega
      rcases hr' with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨_, rfl, by decide, by decide⟩
    · intro r hr
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
        change r < 5 at hr; omega
      rcases hr' with rfl | rfl | rfl | rfl | rfl <;> decide

theorem prodWhirVerConfigFor_memSize_direct (tier : Hop3Tier) (preset : Hop4Preset) :
    (prodWhirVerConfigFor false tier preset).memSize = (prodSpDirect tier).memSize := by
  cases tier <;> rfl

theorem prodWhirVerConfigFor_memSize_bridged (tier : Hop3Tier) (preset : Hop4Preset) :
    (prodWhirVerConfigFor true tier preset).memSize = (prodSpBridged tier preset).memSize := by
  cases tier <;> cases preset <;> rfl

/-- All 9 production `prodWhirVerConfigFor` configurations satisfy `WhirVerConfig.isValid = true`. -/
theorem prodWhirVerConfigFor_isValid (viaM24Bridge : Bool) (tier : Hop3Tier) (preset : Hop4Preset) :
    (prodWhirVerConfigFor viaM24Bridge tier preset).isValid = true := by
  cases viaM24Bridge <;> cases tier <;> cases preset <;>
    simp [prodWhirVerConfigFor, WhirVerConfig.isValid,
      hop4DirectConfig_s1, hop4DirectConfig_s5, hop4DirectConfig_s8,
      hop4BridgedConfig_s1_v7J, hop4BridgedConfig_s1_cdhz25,
      hop4BridgedConfig_s5_v7J, hop4BridgedConfig_s5_cdhz25,
      hop4BridgedConfig_s8_v7J, hop4BridgedConfig_s8_cdhz25,
      whirVerPhaseTable_direct_s1_size, whirVerPhaseTable_direct_s5_size,
      whirVerPhaseTable_direct_s8_size, whirVerPhaseTable_bridged_s1_v7J_size,
      fsmHaltSentinel, pcHaltSentinel, phaseLutSize]

/-! ## 2. Unconditional Alias-Free Schedule Soundness for `safe256` (`256 ≤ maxQueries`) -/

/-- **Unconditional `NoLeafAlias`-Free Direct Schedule Soundness (`256 ≤ sp.L.maxQueries`):**
Discharges `NoLeafAlias` unconditionally from the FSM's own `splitModeByte` checks via
`noLeafAlias_of_ge_256` — ZERO leaf-aliasing hypothesis required! -/
theorem safe256_direct_schedule_sound {table : Array PhaseEntry} {sp : ScheduleParams}
    {hop3Cfg : CoreProgramConfig} {innerVk claim hop3Vk : Digest64}
    {tape : FsmTape} {maxSteps : Nat}
    (hs : ScheduleSlices table sp (SubPc.ofOffset 0))
    (hdirect : sp.isBridged = false)
    (h256 : 256 ≤ sp.L.maxQueries)
    (hv : ScheduleParamsValid sp)
    (hcfgValid : hop3Cfg.isValid = true)
    (hdag : DirectHop3DagSpec hop3Cfg sp.p innerVk claim tape.dagRegs)
    (hrun : runWhirVerFsm table (hop4PubIoMap innerVk claim hop3Vk) sp.memSize maxSteps tape = some true) :
    hop3VkDigest64 sp.p innerVk = hop3Vk ∧
    (ChStuckOnTape tape ∨
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg sp.p innerVk claim hop3Env = true) := by
  have hpcs : SubPc.ofOffset 0 = SubPc.ofOffset sp.off := by unfold ScheduleParams.off; rw [hdirect]; rfl
  exact direct_schedule_sound hs hpcs hdirect hv hcfgValid rfl hdag
    (noLeafAlias_of_ge_256 hs hpcs h256) hrun

/-- **Unconditional `NoLeafAlias`-Free Bridged Schedule Soundness (`256 ≤ sp.L.maxQueries`):**
Discharges `NoLeafAlias` unconditionally from the FSM's own `splitModeByte` checks via
`noLeafAlias_of_ge_256` — ZERO leaf-aliasing hypothesis required! -/
theorem safe256_bridged_schedule_sound {table : Array PhaseEntry} {sp : ScheduleParams}
    {preset : Hop4Preset} {cfg4a : WhirVerConfig}
    {innerVk claim hop3Vk hop4aVk : Digest64} {tape : FsmTape} {maxSteps : Nat}
    (hs : ScheduleSlices table sp (SubPc.ofOffset 6))
    (hbridged : sp.isBridged = true)
    (hpEq : sp.p = hop4M24TransParams preset)
    (h256 : 256 ≤ sp.L.maxQueries)
    (hv : ScheduleParamsValid sp)
    (hcfgValid : cfg4a.isValid = true)
    (hdag : BridgedHop4aDagSpec cfg4a sp.p innerVk claim hop3Vk tape.dagRegs)
    (hrun : runWhirVerFsm table (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk)) sp.memSize maxSteps tape = some true) :
    hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
    (ChStuckOnTape tape ∨
      ∃ hop4aEnv : ByteArray,
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
          (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true) := by
  have hpcs : SubPc.ofOffset 6 = SubPc.ofOffset sp.off := by unfold ScheduleParams.off; rw [hbridged]; rfl
  exact bridged_schedule_sound hs hpcs hbridged hpEq hv hcfgValid rfl hdag
    (noLeafAlias_of_ge_256 hs hpcs h256) hrun

/-! ## 3. Concrete Production Schedule Soundness (`Hop 4a` Direct & `Hop 4b` Bridged, ZERO `NoLeafAlias`) -/

/-- **Production Direct `Hop 4` / `Hop 4a` Schedule Soundness (All 3 `Hop3Tier` Configs):**
Instantiates `safe256_direct_schedule_sound` on the concrete kernel-checked `WhirVerTables`
schedule `prodWhirVerConfigFor false tier preset` (`direct_s1`, `direct_s5`, `direct_s8`) with
`NoLeafAlias` discharged unconditionally! -/
theorem prodDirect_schedule_sound (tier : Hop3Tier) (preset : Hop4Preset)
    {hop3Cfg : CoreProgramConfig} {innerVk claim hop3Vk : Digest64}
    {tape : FsmTape} {maxSteps : Nat}
    (hcfgValid : hop3Cfg.isValid = true)
    (hdag : DirectHop3DagSpec hop3Cfg (hop3TierParams tier) innerVk claim tape.dagRegs)
    (hrun : runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable
      (hop4PubIoMap innerVk claim hop3Vk)
      (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true) :
    hop3VkDigest64 (hop3TierParams tier) innerVk = hop3Vk ∧
    (ChStuckOnTape tape ∨
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg
          (hop3TierParams tier) innerVk claim hop3Env = true) := by
  have hp : (prodSpDirect tier).p = hop3TierParams tier := by cases tier <;> rfl
  have hdir : (prodSpDirect tier).isBridged = false := by cases tier <;> rfl
  have h256 : 256 ≤ (prodSpDirect tier).L.maxQueries := by cases tier <;> decide
  rw [prodWhirVerConfigFor_memSize_direct tier preset] at hrun
  rw [← hp] at hdag ⊢
  exact safe256_direct_schedule_sound (sp := prodSpDirect tier)
    (prodDirect_slices tier preset) hdir h256
    (prodDirect_paramsValid tier) hcfgValid hdag hrun

/-- **`hScheduleSound` / `h4aSound` Discharged for All 3 Direct `WhirVerTables` Configs
(ZERO `NoLeafAlias`, conditioned on execution-scoped `¬ ChStuckOnTape tape`).** -/
theorem prodDirect_hScheduleSound (tier : Hop3Tier) (preset : Hop4Preset)
    {hop3Cfg : CoreProgramConfig} {innerVk claim hop3Vk : Digest64}
    {tape : FsmTape} {maxSteps : Nat}
    (hnoChStuck : ¬ ChStuckOnTape tape)
    (hcfgValid : hop3Cfg.isValid = true)
    (hdag : DirectHop3DagSpec hop3Cfg (hop3TierParams tier) innerVk claim tape.dagRegs)
    (hrun : runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable
      (hop4PubIoMap innerVk claim hop3Vk)
      (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true) :
    hop3VkDigest64 (hop3TierParams tier) innerVk = hop3Vk ∧
    ∃ hop3Env : ByteArray,
      verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg
        (hop3TierParams tier) innerVk claim hop3Env = true := by
  obtain ⟨hvk, hdisj⟩ := prodDirect_schedule_sound tier preset hcfgValid hdag hrun
  exact ⟨hvk, hdisj.resolve_left hnoChStuck⟩

/-- **Production Bridged `Hop 4b` Schedule Soundness (All 6 `(Hop3Tier, Hop4Preset)` Configs):**
Instantiates `safe256_bridged_schedule_sound` on the concrete kernel-checked `WhirVerTables`
schedule `prodWhirVerConfigFor true tier preset` (`bridged_{s1,s5,s8}_{v7J,cdhz25}`), proving both
`hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk` and `verifyBoundHop4TransparentForWhirVerWith`
acceptance for `cfg4a := prodWhirVerConfigFor false tier preset` with `NoLeafAlias` discharged
unconditionally! -/
theorem prodBridged_schedule_sound (tier : Hop3Tier) (preset : Hop4Preset)
    {innerVk claim hop3Vk hop4aVk : Digest64}
    {tape : FsmTape} {maxSteps : Nat}
    (hdag : BridgedHop4aDagSpec (prodWhirVerConfigFor false tier preset)
      (hop4M24TransParams preset) innerVk claim hop3Vk tape.dagRegs)
    (hrun : runWhirVerFsm (prodWhirVerConfigFor true tier preset).phaseTable
      (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk))
      (prodWhirVerConfigFor true tier preset).memSize maxSteps tape = some true) :
    hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
    (ChStuckOnTape tape ∨
      ∃ hop4aEnv : ByteArray,
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle
          (prodWhirVerConfigFor false tier preset)
          (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true) := by
  have hp : (prodSpBridged tier preset).p = hop4M24TransParams preset := rfl
  have hbr : (prodSpBridged tier preset).isBridged = true := rfl
  have h256 : 256 ≤ (prodSpBridged tier preset).L.maxQueries := Nat.le_refl 256
  rw [prodWhirVerConfigFor_memSize_bridged tier preset] at hrun
  exact safe256_bridged_schedule_sound (sp := prodSpBridged tier preset)
    (prodBridged_slices tier preset) hbr hp h256
    (prodBridged_paramsValid tier preset)
    (prodWhirVerConfigFor_isValid false tier preset) hdag hrun

/-- **`h4bSound` Discharged for All 6 Bridged `WhirVerTables` Configs
(ZERO `NoLeafAlias`, conditioned on execution-scoped `¬ ChStuckOnTape tape`).** -/
theorem prodBridged_h4bSound (tier : Hop3Tier) (preset : Hop4Preset)
    {innerVk claim hop3Vk hop4aVk : Digest64}
    {tape : FsmTape} {maxSteps : Nat}
    (hnoChStuck : ¬ ChStuckOnTape tape)
    (hdag : BridgedHop4aDagSpec (prodWhirVerConfigFor false tier preset)
      (hop4M24TransParams preset) innerVk claim hop3Vk tape.dagRegs)
    (hrun : runWhirVerFsm (prodWhirVerConfigFor true tier preset).phaseTable
      (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk))
      (prodWhirVerConfigFor true tier preset).memSize maxSteps tape = some true) :
    hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
    ∃ hop4aEnv : ByteArray,
      verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle
        (prodWhirVerConfigFor false tier preset)
        (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true := by
  obtain ⟨hvk, hdisj⟩ := prodBridged_schedule_sound tier preset hdag hrun
  exact ⟨hvk, hdisj.resolve_left hnoChStuck⟩

/-! ## 4. Direct End-to-End Composition with `Hop4AirSound` (Discharging `hScheduleSound` / `h4aSound` / `h4bSound`) -/

/-- **Concrete `Hop 4` / `Hop 4a` `WhirVerAirTrace` → Unpacked `Hop 3` Transparent Soundness:**
Plugs `prodDirect_hScheduleSound` directly into `Hop4AirSound.hop4_air_implies_verifyBoundHop3Transparent`,
eliminating `hScheduleSound` AND `NoLeafAlias` for ALL 3 production `Hop3Tier` tables.
Remaining explicit boundaries: `hcfgValid`, `hDagAll` (DAG oracle auth), and `hnoChStuckAll`
(execution-scoped rejection-sampling non-exhaustion on accepting tapes). -/
theorem prodDirect_hop4_air_implies_verifyBoundHop3Transparent
    (tier : Hop3Tier) (preset : Hop4Preset)
    {hop3Cfg : CoreProgramConfig} {innerVk claim hop3Vk : Digest64}
    (T : WhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk) (prodWhirVerConfigFor false tier preset))
    (hcfgValid : hop3Cfg.isValid = true)
    (hnoChStuckAll : ∀ tape maxSteps,
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable
        (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      ¬ ChStuckOnTape tape)
    (hDagAll : ∀ tape maxSteps,
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable
        (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      DirectHop3DagSpec hop3Cfg (hop3TierParams tier) innerVk claim tape.dagRegs) :
    hop3VkDigest64 (hop3TierParams tier) innerVk = hop3Vk ∧
    ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
      verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg
        (hop3TierParams tier) innerVk claim hop3Env = true ∧
      unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
      verifyAirSectionTransparentWith blake2bWhirOracle (hop3TierParams tier)
        (hop3PubIoBytes innerVk claim)
        (hop3SignedPubEntries hop3Cfg innerVk claim) airSection = some outer ∧
      extractWhirRoot0 whirBody = some outer.root0 ∧
      Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle
        (hop3TierParams tier) outer.zWhir outer.targets whirBody = true :=
  hop4_air_implies_verifyBoundHop3Transparent (H := blake2bWhirOracle)
    (hop3Params := hop3TierParams tier) (hop3Cfg := hop3Cfg) T
    (fun tape maxSteps hrun =>
      prodDirect_hScheduleSound tier preset (hnoChStuckAll tape maxSteps hrun) hcfgValid
        (hDagAll tape maxSteps hrun) hrun)

/-- **Concrete `Hop 4` / `Hop 4a` `WhirVerAirTrace` → `Cryptix.CertiWHIR.verifyTransparentMulti`:**
Plugs `prodDirect_hScheduleSound` directly into `Hop4AirSound.hop4_air_implies_verifyTransparentMulti`
for ALL 3 production `Hop3Tier` tables with ZERO `NoLeafAlias` hypothesis.
Remaining explicit boundaries: `hcfgValid`, `hDagAll`, and `hnoChStuckAll`. -/
theorem prodDirect_hop4_air_implies_verifyTransparentMulti
    (tier : Hop3Tier) (preset : Hop4Preset)
    {hop3Cfg : CoreProgramConfig} {innerVk claim hop3Vk : Digest64}
    (T : WhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk) (prodWhirVerConfigFor false tier preset))
    (hcfgValid : hop3Cfg.isValid = true)
    (hnoChStuckAll : ∀ tape maxSteps,
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable
        (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      ¬ ChStuckOnTape tape)
    (hDagAll : ∀ tape maxSteps,
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable
        (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      DirectHop3DagSpec hop3Cfg (hop3TierParams tier) innerVk claim tape.dagRegs) :
    hop3VkDigest64 (hop3TierParams tier) innerVk = hop3Vk ∧
    ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
      Cryptix.CertiWHIR.verifyTransparentMulti (hop3TierParams tier) zWhir targets hop3Body = true :=
  hop4_air_implies_verifyTransparentMulti (hop3Params := hop3TierParams tier) (hop3Cfg := hop3Cfg) T
    (fun tape maxSteps hrun =>
      prodDirect_hScheduleSound tier preset (hnoChStuckAll tape maxSteps hrun) hcfgValid
        (hDagAll tape maxSteps hrun) hrun)

/-- **Concrete 2-Hop Bridge Soundness (`Hop 4b m_4=23 ZK → Hop 4a m=24 Trans → Hop 3`):**
Plugs BOTH `prodBridged_h4bSound` (all 6 bridged configs) AND `prodDirect_hScheduleSound` (all 3
direct configs) directly into `Hop4AirSound.hop4_bridge_zk_implies_verifyTransparentMulti` with
ZERO `NoLeafAlias` hypothesis.
Remaining explicit boundaries: `hcfgValid`, Boundary 2B trace-extraction bridge `hExtract4a`,
DAG oracle auth (`hDag4b`, `hDag4a`), and execution-scoped `¬ ChStuckOnTape` (`hnoChStuck4b`,
`hnoChStuck4a`). -/
theorem prodBridge_hop4_zk_implies_verifyTransparentMulti
    (tier : Hop3Tier) (preset : Hop4Preset)
    {hop3Cfg : CoreProgramConfig} {innerVk claim hop3Vk hop4aVk : Digest64}
    (T4b : WhirVerAirTrace (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk))
      (prodWhirVerConfigFor true tier preset))
    (hcfgValid : hop3Cfg.isValid = true)
    (hExtract4a : ∀ hop4aEnv : ByteArray,
      verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle
        (prodWhirVerConfigFor false tier preset)
        (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true →
      Nonempty (WhirVerAirTrace (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset)))
    (hnoChStuck4b : ∀ tape maxSteps,
      runWhirVerFsm (prodWhirVerConfigFor true tier preset).phaseTable
        (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk))
        (prodWhirVerConfigFor true tier preset).memSize maxSteps tape = some true →
      ¬ ChStuckOnTape tape)
    (hnoChStuck4a : ∀ tape maxSteps,
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable
        (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      ¬ ChStuckOnTape tape)
    (hDag4b : ∀ tape maxSteps,
      runWhirVerFsm (prodWhirVerConfigFor true tier preset).phaseTable
        (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk))
        (prodWhirVerConfigFor true tier preset).memSize maxSteps tape = some true →
      BridgedHop4aDagSpec (prodWhirVerConfigFor false tier preset)
        (hop4M24TransParams preset) innerVk claim hop3Vk tape.dagRegs)
    (hDag4a : ∀ tape maxSteps,
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable
        (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      DirectHop3DagSpec hop3Cfg (hop3TierParams tier) innerVk claim tape.dagRegs) :
    hop3VkDigest64 (hop3TierParams tier) innerVk = hop3Vk ∧
    hop4aVkDigest64 preset innerVk hop3Vk = hop4aVk ∧
    (∃ hop4aEnv : ByteArray,
      verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle
        (prodWhirVerConfigFor false tier preset)
        (hop4M24TransParams preset) innerVk claim hop3Vk hop4aEnv = true) ∧
    ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
      Cryptix.CertiWHIR.verifyTransparentMulti (hop3TierParams tier) zWhir targets hop3Body = true := by
  have h4aSound : ∀ tape maxSteps,
      runWhirVerFsm (prodWhirVerConfigFor false tier preset).phaseTable
        (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false tier preset).memSize maxSteps tape = some true →
      hop3VkDigest64 (hop3TierParams tier) innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg
          (hop3TierParams tier) innerVk claim hop3Env = true :=
    fun tape maxSteps hrun =>
      prodDirect_hScheduleSound tier preset (hnoChStuck4a tape maxSteps hrun) hcfgValid
        (hDag4a tape maxSteps hrun) hrun
  exact hop4_bridge_zk_implies_verifyTransparentMulti (preset := preset)
    (hop3Params := hop3TierParams tier) (hop3Cfg := hop3Cfg)
    (cfg4b := prodWhirVerConfigFor true tier preset)
    (cfg4a := prodWhirVerConfigFor false tier preset) T4b
    (fun tape maxSteps hrun => by
      obtain ⟨h4avk, hop4aEnv, h4aAcc⟩ :=
        prodBridged_h4bSound tier preset (hnoChStuck4b tape maxSteps hrun)
          (hDag4b tape maxSteps hrun) hrun
      obtain ⟨T4a⟩ := hExtract4a hop4aEnv h4aAcc
      obtain ⟨h3vk, _, _, _, _⟩ := hop4_air_implies_verifyTransparentMulti T4a h4aSound
      exact ⟨h3vk, h4avk, hop4aEnv, T4a, h4aAcc⟩)
    h4aSound

/-! ## 5. Historical Audit Regression Witness for P0-2 (`prod160` vs `safe256`) -/

/-- **Historical P0-2 Audit Finding Witness (Fixed in `WhirVerTables.lean` via `H4MemLayout.safe256`):**
In the earlier `H4MemLayout.prod160` layout (`maxQueries = 160`), `leafTag`, `leafFv`, `leafY`,
and `nodes` were laid out consecutively with stride `160 < 256`, allowing a witness `nUnique` or
`map_s` in `160..255` to pass `emitPhase3d`/`emitPhase3f`'s `< 256` `splitModeByte` check while
aliasing adjacent arrays. All 9 production `WhirVerTables` configs now use `H4MemLayout.safe256`
(`256 ≤ maxQueries`), discharging `NoLeafAlias` unconditionally (`noLeafAlias_of_ge_256`). -/
theorem audit_p0_2_prod160_alias_gap :
    H4MemLayout.prod160.maxQueries = 160 ∧
    160 < 256 ∧
    H4MemLayout.prod160.leafTag + 160 = H4MemLayout.prod160.leafFv ∧
    H4MemLayout.prod160.leafFv + 160 = H4MemLayout.prod160.leafY ∧
    H4MemLayout.prod160.leafY + 160 = H4MemLayout.prod160.nodes ∧
    256 ≤ H4MemLayout.safe256.maxQueries := by
  decide

/-! ## 6. Kernel-Checked Non-Vacuity Witnesses for `¬ ChStuckOnTape` (Zero Axioms) -/

/-- General sufficient condition for `¬ ChStuckOnTape tape`: if every handle in `tape.b2Table`
contains at least one canonical Goldilocks word (`< Goldilocks.P64`), then `ChStuckOnTape tape`
is strictly `False`. -/
theorem not_chStuckOnTape_of_canonical_words {tape : FsmTape}
    (hcan : ∀ idx : Nat, ∃ i < 8,
      (Goldilocks.ofCanonical? (digestWord (tape.b2Table idx) i)).isSome = true) :
    ¬ ChStuckOnTape tape := by
  rintro ⟨h, _, _, _, _, hAll, _⟩
  rcases hcan h with ⟨i, hi, hisSome⟩
  rw [hAll i hi] at hisSome
  cases hisSome

private def zeroDigest64 : Digest64 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Concrete zero-initialized `FsmTape` witness proving `¬ ChStuckOnTape` is genuinely
satisfiable (non-vacuous), with only standard Lean axioms! -/
theorem nonvacuous_not_chStuckOnTape :
    ∃ tape : FsmTape, ¬ ChStuckOnTape tape := by
  refine ⟨{
    witScalar := fun _ => Goldilocks.zero
    witSib    := fun _ _ => Goldilocks.zero
    packTable := fun _ => (0, 0)
    b2Table   := fun _ => zeroDigest64
    dagRegs   := fun _ => GoldilocksExt5.zero
    invWit    := fun _ => GoldilocksExt5.zero
  }, not_chStuckOnTape_of_canonical_words fun _ => ⟨0, by decide, by dsimp only; decide⟩⟩

/-- Concrete `FsmTape` holding a REAL `BLAKE2b-512` `.whirSqueeze` challenger block
(`whirSqueezeDigest zeroDigest64 0 0`) at production start handle `11336` (and `zeroDigest64`
elsewhere), proving `¬ ChStuckOnTape` directly in the Lean kernel (ZERO `native_decide`)! -/
theorem nonvacuous_not_chStuckOnTape_realBlake2b :
    let dReal := whirSqueezeDigest zeroDigest64 0 0
    let tape : FsmTape := {
      witScalar := fun _ => Goldilocks.zero
      witSib    := fun _ _ => Goldilocks.zero
      packTable := fun _ => (0, 0)
      b2Table   := fun h => if h == 11336 then dReal else zeroDigest64
      dagRegs   := fun _ => GoldilocksExt5.zero
      invWit    := fun _ => GoldilocksExt5.zero
    }
    tape.b2Table 11336 = whirSqueezeDigest zeroDigest64 0 0 ∧
    ¬ ChStuckOnTape tape := by
  refine ⟨rfl, not_chStuckOnTape_of_canonical_words fun idx => ?_⟩
  dsimp only
  cases h : (idx == 11336) with
  | false => exact ⟨0, by decide, by decide⟩
  | true => exact ⟨0, by decide, by decide +kernel⟩

/-! ## 7. Kernel Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.WhirVerScheduleSound.prodDirect_schedule_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms prodDirect_schedule_sound

/--
info: 'Cryptix.CertiWHIR.Exec.WhirVerScheduleSound.prodBridged_schedule_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms prodBridged_schedule_sound

/--
info: 'Cryptix.CertiWHIR.Exec.WhirVerScheduleSound.safe256_direct_schedule_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms safe256_direct_schedule_sound

/--
info: 'Cryptix.CertiWHIR.Exec.WhirVerScheduleSound.safe256_bridged_schedule_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms safe256_bridged_schedule_sound

/--
info: 'Cryptix.CertiWHIR.Exec.WhirVerScheduleSound.prodDirect_hop4_air_implies_verifyBoundHop3Transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms prodDirect_hop4_air_implies_verifyBoundHop3Transparent

/--
info: 'Cryptix.CertiWHIR.Exec.WhirVerScheduleSound.prodDirect_hop4_air_implies_verifyTransparentMulti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms prodDirect_hop4_air_implies_verifyTransparentMulti

/--
info: 'Cryptix.CertiWHIR.Exec.WhirVerScheduleSound.prodBridge_hop4_zk_implies_verifyTransparentMulti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms prodBridge_hop4_zk_implies_verifyTransparentMulti

/-- info: 'Cryptix.CertiWHIR.Exec.WhirVerScheduleSound.audit_p0_2_prod160_alias_gap' does not depend on any axioms -/
#guard_msgs in #print axioms audit_p0_2_prod160_alias_gap

/--
info: 'Cryptix.CertiWHIR.Exec.WhirVerScheduleSound.not_chStuckOnTape_of_canonical_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms not_chStuckOnTape_of_canonical_words

/--
info: 'Cryptix.CertiWHIR.Exec.WhirVerScheduleSound.nonvacuous_not_chStuckOnTape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms nonvacuous_not_chStuckOnTape

/--
info: 'Cryptix.CertiWHIR.Exec.WhirVerScheduleSound.nonvacuous_not_chStuckOnTape_realBlake2b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms nonvacuous_not_chStuckOnTape_realBlake2b

end Cryptix.CertiWHIR.Exec.WhirVerScheduleSound
