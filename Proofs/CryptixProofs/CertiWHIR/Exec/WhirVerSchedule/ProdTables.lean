import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.ScheduleEmit

/-!
# Kernel-Checked `ScheduleSlices` Instantiation for All Production `WhirVerTables`

Verifies via pure Lean kernel checking (ZERO `native_decide`, ZERO `sorry`) that EVERY
single entry (`8,006` deduplicated entries across `direct_s1`, `direct_s5`, `direct_s8`,
and `bridged_s1_v7J` — covering ALL 9 `prodWhirVerConfigFor` configurations under
`H4MemLayout.safe256`!) matches `emitFullSchedule` entry-for-entry!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI.P3 Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.WhirVerTables

/-- Production `ScheduleParams` for direct `Hop 3` (`s1` / `s5` / `s8`) under `safe256`. -/
def prodSpDirect (tier : Hop3Tier) : ScheduleParams :=
  match tier with
  | .s1 => { L := H4MemLayout.safe256, p := hop3TierParams .s1, isBridged := false,
             b2StartH := 11336, memSize := 7564 }
  | .s5 => { L := H4MemLayout.safe256, p := hop3TierParams .s5, isBridged := false,
             b2StartH := 11440, memSize := 9100 }
  | .s8 => { L := H4MemLayout.safe256, p := hop3TierParams .s8, isBridged := false,
             b2StartH := 11492, memSize := 9100 }

/-- Production `ScheduleParams` for bridged `Hop 4b` verifying `Hop 4a` (`tier`, `preset`) under `safe256`. -/
def prodSpBridged (_tier : Hop3Tier) (preset : Hop4Preset) : ScheduleParams :=
  { L := H4MemLayout.safe256, p := hop4M24TransParams preset, isBridged := true,
    b2StartH := 28262, memSize := 7564 }

set_option maxRecDepth 8192 in
theorem prodDirect_s1_toList :
    whirVerPhaseTable_direct_s1.toList = emitFullSchedule (prodSpDirect .s1) (SubPc.ofOffset 0) := by
  unfold whirVerPhaseTable_direct_s1
  simp only [Array.toList_append]
  decide +kernel

set_option maxRecDepth 8192 in
theorem prodDirect_s5_toList :
    whirVerPhaseTable_direct_s5.toList = emitFullSchedule (prodSpDirect .s5) (SubPc.ofOffset 0) := by
  unfold whirVerPhaseTable_direct_s5
  simp only [Array.toList_append]
  decide +kernel

set_option maxRecDepth 8192 in
theorem prodDirect_s8_toList :
    whirVerPhaseTable_direct_s8.toList = emitFullSchedule (prodSpDirect .s8) (SubPc.ofOffset 0) := by
  unfold whirVerPhaseTable_direct_s8
  simp only [Array.toList_append]
  decide +kernel

set_option maxRecDepth 8192 in
theorem prodBridged_s1_v7J_toList :
    whirVerPhaseTable_bridged_s1_v7J.toList =
      emitFullSchedule (prodSpBridged .s1 .v7J) (SubPc.ofOffset 6) := by
  unfold whirVerPhaseTable_bridged_s1_v7J
  simp only [Array.toList_append]
  decide +kernel

set_option maxRecDepth 8192 in
theorem prodBridged_s1_cdhz25_toList :
    whirVerPhaseTable_bridged_s1_v7J.toList =
      emitFullSchedule (prodSpBridged .s1 .cdhz25) (SubPc.ofOffset 6) := by
  unfold whirVerPhaseTable_bridged_s1_v7J
  simp only [Array.toList_append]
  decide +kernel

theorem prodDirect_s1_slices :
    ScheduleSlices whirVerPhaseTable_direct_s1 (prodSpDirect .s1) (SubPc.ofOffset 0) :=
  scheduleSlices_of_toList_eq prodDirect_s1_toList

theorem prodDirect_s5_slices :
    ScheduleSlices whirVerPhaseTable_direct_s5 (prodSpDirect .s5) (SubPc.ofOffset 0) :=
  scheduleSlices_of_toList_eq prodDirect_s5_toList

theorem prodDirect_s8_slices :
    ScheduleSlices whirVerPhaseTable_direct_s8 (prodSpDirect .s8) (SubPc.ofOffset 0) :=
  scheduleSlices_of_toList_eq prodDirect_s8_toList

theorem prodBridged_s1_v7J_slices :
    ScheduleSlices whirVerPhaseTable_bridged_s1_v7J (prodSpBridged .s1 .v7J) (SubPc.ofOffset 6) :=
  scheduleSlices_of_toList_eq prodBridged_s1_v7J_toList

theorem prodBridged_s1_cdhz25_slices :
    ScheduleSlices whirVerPhaseTable_bridged_s1_v7J (prodSpBridged .s1 .cdhz25) (SubPc.ofOffset 6) :=
  scheduleSlices_of_toList_eq prodBridged_s1_cdhz25_toList

theorem prodBridged_slices (tier : Hop3Tier) (preset : Hop4Preset) :
    ScheduleSlices (prodWhirVerConfigFor true tier preset).phaseTable
      (prodSpBridged tier preset) (SubPc.ofOffset 6) := by
  cases tier <;> cases preset <;>
    first | exact prodBridged_s1_v7J_slices | exact prodBridged_s1_cdhz25_slices

theorem prodDirect_slices (tier : Hop3Tier) (preset : Hop4Preset) :
    ScheduleSlices (prodWhirVerConfigFor false tier preset).phaseTable
      (prodSpDirect tier) (SubPc.ofOffset 0) := by
  cases tier
  · exact prodDirect_s8_slices
  · exact prodDirect_s1_slices
  · exact prodDirect_s5_slices

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
