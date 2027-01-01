import CryptixProofs.CertiWHIR.Exec.TraceExtract.BusAuthDag
import CryptixProofs.CertiWHIR.Exec.Hop3AirSound
import Cryptix.CertiWHIR.Hop3Pins

/-!
# Boundary 1, Stage 1G: Complete `Hop 3` `CoreChipAir` v2 Trace Extraction

Closes the ENTIRE `Hop 3` (`F9 04` transparent `CoreChipAir` v2) verifier-acceptance →
concrete `ChronCoreChipAirV2Trace` → `runMicroVm = some true` → `BatchVerifierV7` chain,
**100% parametric over arbitrary well-formed guest Micro-VM programs `prog : Array VmInstr`**!

1. **`ChronCoreChipAirV2Trace` & `chron_microVm_air_sound`:**
   Refines `CoreChipAirV2Trace.mem_consistent` with chronological step ordering
   (`hist.length = u.step ∧ ∀ k < hist.length, hist[k] ∈ cpuRows ∧ hist[k].1.step = k`)
   and proves `∃ tape steps, runMicroVm prog pubIo cfg.memSize (steps + 1) tape = some true`
   reusing `Hop4AirSound.{sCpuAlu_row_sound, sCpuMemExt_row_sound, sCpuIo_row_sound, dag_flow_extract_path}`.
2. **`coreAirBusCtx_extract_trace`:**
   From ANY `C : CoreAirBusCtx m W (hop3SignedPubEntries cfg innerVk claim)` with `cfg.isValid = true`,
   `coreProgOk prog`, `cfg.romLen = prog.size`, `cfg.progRomDigest64 = progRomDigest64 prog`, and
   `¬ BadCoreRomHash W prog`, constructs a concrete `ChronCoreChipAirV2Trace prog (hop3PubIoMap innerVk claim) cfg`!
3. **`extract_coreChipAirV2Trace_of_verifyBoundHop3` & `verifyBoundHop3_implies_runMicroVm`:**
   Wires `verifyBoundHop3TransparentForProgWith_binds_root0_and_whir` +
   `extract_baseField_trace_transparent` + `verifyAirSectionTransparentWithSpec_unpack` +
   `verifyGkrLogupTransparentWith_unpack` + `shiftBatch_extract_transparent` +
   `coreChipV2_outer_air_extract_transparent` + `coreChipV2_gkr_logup_extract_transparent` +
   `coreAirBusCtx_extract_trace` + `chron_microVm_air_sound`!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.TraceExtract

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.Merkle.Blake2b8Way
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Hop3AirSound
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
open scoped BigOperators

/-! ## 1. Chronological `ChronCoreChipAirV2Trace` & `chron_microVm_air_sound` -/

/-- Chronologically ordered `CoreChipAir` v2 execution trace bundle for `(prog, pubIo, cfg)`.
Identical to `Hop4AirSound.CoreChipAirV2Trace` except `mem_consistent` states chronological
step order (`hist.length = u.step ∧ ∀ k < hist.length, hist[k] ∈ cpuRows ∧ hist[k].1.step = k`),
which is genuinely satisfied by every offline-RAM trace and directly implies `runMicroVm = some true`. -/
structure ChronCoreChipAirV2Trace (prog : Array VmInstr) (pubIo : PubIoMap) (cfg : CoreProgramConfig) where
  cfgValid  : cfg.isValid = true
  progLenEq : prog.size = cfg.romLen
  packTable : Nat → UInt64 × UInt64
  b2Table   : Nat → Digest64
  cpuRows   : List (CpuExecVertex × CpuExecVertex × MacroRow Goldilocks)
  cpuRows_valid : ∀ entry ∈ cpuRows,
    let (u, v, w) := entry
    u.pc < prog.size ∧ u.step < 2 ^ 24 ∧
    (∀ r ∈ cpuSharedResiduals w, r = Goldilocks.zero) ∧
    (∀ r ∈ cpuAluResiduals w, r = Goldilocks.zero) ∧
    (∀ r ∈ cpuMemExtResiduals w, r = Goldilocks.zero) ∧
    (∀ r ∈ cpuIoResiduals w, r = Goldilocks.zero) ∧
    w 1 0 = Goldilocks.ofNat u.step ∧ w 1 1 = Goldilocks.ofNat u.pc ∧
    w 1 2 = u.r0 ∧ w 1 3 = u.r1 ∧ w 1 4 = u.r2 ∧ w 1 5 = u.r3 ∧
    (let ins := prog[u.pc]!
     w 1 15 = Goldilocks.ofNat ins.op ∧ w 1 16 = Goldilocks.ofNat ins.a0 ∧
     w 1 17 = Goldilocks.ofNat ins.a1 ∧ w 1 18 = Goldilocks.ofNat ins.a2 ∧
     w 1 19 = ins.imm ∧ ins.op < 256 ∧ ins.a0 < 256 ∧ ins.a1 < 256 ∧ ins.a2 < 256) ∧
    v.pc < Goldilocks.order ∧ v.step < Goldilocks.order ∧
    w 1 6 = Goldilocks.ofNat v.pc ∧
    w 1 7 = v.r0 ∧ w 1 8 = v.r1 ∧ w 1 9 = v.r2 ∧ w 1 10 = v.r3 ∧
    w 1 11 = Goldilocks.ofNat v.step ∧
    ((selCpuAlu w = 1 ∧ selCpuMemExt w = 0 ∧ selCpuIo w = 0 ∧
      u.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ ∧
      v.e = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ ∧
      (w 0 16 = 1 → prog[u.pc]!.a1 < 2 ∧ prog[u.pc]!.a2 < 2)) ∨
     (selCpuMemExt w = 1 ∧ selCpuAlu w = 0 ∧ selCpuIo w = 0 ∧
      u.e = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ ∧
      v.e = ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ ∧
      ((w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
        (w 1 3 + w 1 19).toNat < cfg.memSize ∧
        ∃ dt0 dt1 dt2 : Nat, dt0 < 256 ∧ dt1 < 256 ∧ dt2 < 256 ∧
          w 2 6 = Goldilocks.ofNat dt0 ∧ w 2 7 = Goldilocks.ofNat dt1 ∧
          w 2 8 = Goldilocks.ofNat dt2 ∧ (w 2 5).toNat ≤ 2 ^ 24)) ∨
     (selCpuIo w = 1 ∧ selCpuAlu w = 0 ∧ selCpuMemExt w = 0 ∧
      u.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ ∧
      v.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ ∧
      ((w 2 0 = 1 → pubIo (w 1 3 + w 1 19).toNat = some (w 1 7, w 1 8, w 1 9, w 1 10)) ∧
       (w 2 1 = 1 → prog[u.pc]!.a1 < 2 ∧ (w 1 3).toNat < 2 ^ 32 ∧ (w 1 4).toNat < 2 ∧
         (prog[u.pc]!.a1 = 1 → (w 1 5).toNat < numBlake2bDomains) ∧
         b2Table (w 1 2).toNat =
           Blake2b.compress (if prog[u.pc]!.a1 = 1 then blake2bDomainH0 (w 1 5).toNat else b2Table (w 1 5).toNat)
             (packTableBlock packTable (w 1 2).toNat)
             (w 1 3).toNat.toUInt64 0 (w 1 4 == Goldilocks.one)) ∧
       (w 2 2 = 1 → prog[u.pc]!.a1 < 2 ∧
         b2Table (w 1 2).toNat =
           (if prog[u.pc]!.a1 = 0 then Blake2bDomain.whirNode else Blake2bDomain.v7MerkleCompress).compressPair
             (b2Table (w 1 3).toNat) (b2Table (w 1 4).toNat)) ∧
       (w 2 3 = 1 → packTable (w 1 2).toNat = ((w 1 3).toNat.toUInt64, (w 1 4).toNat.toUInt64)) ∧
       (w 2 4 = 1 → (w 1 2).toNat < 2 ^ 32 ∧ (w 1 3).toNat < 2 ^ 32 ∧
         (w 1 4).toNat < 2 ^ 32 ∧ (w 1 5).toNat < 2 ^ 32 ∧
         packTable (w 0 0).toNat =
           ((w 1 2).toNat.toUInt64 ||| ((w 1 3).toNat.toUInt64 <<< 32),
            (w 1 4).toNat.toUInt64 ||| ((w 1 5).toNat.toUInt64 <<< 32))) ∧
       (w 2 5 = 1 →
         let d := b2Table (w 1 3).toNat
         packTable (w 1 2).toNat = (d.w0, d.w1) ∧
         packTable ((w 1 2).toNat + 1) = (d.w2, d.w3) ∧
         packTable ((w 1 2).toNat + 2) = (d.w4, d.w5) ∧
         packTable ((w 1 2).toNat + 3) = (d.w6, d.w7)) ∧
       (w 2 6 = 1 → prog[u.pc]!.a1 < 4 ∧
         digest64LaneLimbs (b2Table (w 1 2).toNat) prog[u.pc]!.a1 = (w 1 7, w 1 8, w 1 9, w 1 10)) ∧
       (w 2 7 = 1 →
         (prog[u.pc]!.a1 = 1 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 2 ^ 32) ∧
           w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 2 ^ 32)) ∨
         (prog[u.pc]!.a1 = 2 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 256) ∧
           w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 256)) ∨
         (prog[u.pc]!.a1 = 3 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 2) ∧
           w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 2))))))
  cpu_flow_init : edgeNetFlow (cpuRows.map fun e => (e.1, e.2.1)) CpuExecVertex.init = 1
  cpu_flow_halt : edgeNetFlow (cpuRows.map fun e => (e.1, e.2.1)) CpuExecVertex.halt = -1
  cpu_flow_mid  : ∀ x, x ≠ CpuExecVertex.init → x ≠ CpuExecVertex.halt →
    edgeNetFlow (cpuRows.map fun e => (e.1, e.2.1)) x = 0
  mem_consistent : ∀ (hist : List (CpuExecVertex × CpuExecVertex × MacroRow Goldilocks))
      (u v : CpuExecVertex) (w : MacroRow Goldilocks),
      (u, v, w) ∈ cpuRows →
      selCpuMemExt w = 1 →
      (w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
      hist.length = u.step →
      (∀ k (hk : k < hist.length), (hist[k]'hk) ∈ cpuRows ∧ (hist[k]'hk).1.step = k) →
      let memAt (a : Nat) : GoldilocksExt5 :=
        hist.foldl (fun acc e =>
          if selCpuMemExt e.2.2 == 1 && e.2.2 2 10 == 1 && (e.2.2 1 3 + e.2.2 1 19).toNat == a then
            e.1.e
          else acc) GoldilocksExt5.zero
      ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ = memAt (w 1 3 + w 1 19).toNat

private theorem vmStep_tape_congr_c {pubIo : PubIoMap} {memSize : Nat} {t1 t2 : VmTape}
    {ins : VmInstr} {st : VmState}
    (hs : t1.witScalar st.step = t2.witScalar st.step)
    (he : t1.witExt5 st.step = t2.witExt5 st.step)
    (hp : t1.packTable = t2.packTable) (hb : t1.b2Table = t2.b2Table) :
    vmStep pubIo memSize t1 ins st = vmStep pubIo memSize t2 ins st := by
  unfold vmStep; rw [hs, he, hp, hb]

private theorem vmStep_alu_pc_lt_c {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {ins : VmInstr} {st stNext : VmState}
    (hop : ins.op < 9) (hst : st.step < 2 ^ 24) (hpc : st.pc < pcHaltSentinel)
    (hvm : vmStep pubIo memSize tape ins st = some (Sum.inr stNext)) :
    stNext.pc < Goldilocks.order := by
  have hord65 : pcHaltSentinel + 1 < Goldilocks.order := by unfold pcHaltSentinel Goldilocks.order; omega
  unfold vmStep at hvm
  simp only [not_le.mpr hst, ↓reduceIte] at hvm
  have hop_cases : ins.op = 0 ∨ ins.op = 1 ∨ ins.op = 2 ∨ ins.op = 3 ∨
      ins.op = 4 ∨ ins.op = 5 ∨ ins.op = 6 ∨ ins.op = 7 ∨ ins.op = 8 := by omega
  rcases hop_cases with h | h | h | h | h | h | h | h | h
  · simp only [h] at hvm; by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega
  · simp only [h] at hvm; by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega
  · simp only [h] at hvm; by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega
  · simp only [h] at hvm; by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm
      rcases (by omega : ins.a0 = 0 ∨ ins.a0 = 1 ∨ ins.a0 = 2 ∨ ins.a0 = 3) with h0 | h1 | h2 | h3
      · rw [h0]; simp only [VmState.setReg]; omega
      · rw [h1]; simp only [VmState.setReg]; omega
      · rw [h2]; simp only [VmState.setReg]; omega
      · rw [h3]; simp only [VmState.setReg]; omega
  · simp only [h] at hvm; by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; split
      · exact Goldilocks.toNat_lt_order _
      · omega
  · simp only [h] at hvm; by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; split
      · exact Goldilocks.toNat_lt_order _
      · omega
  · simp only [h] at hvm
    by_cases ha : (decide (ins.a0 ≥ 4) || decide (ins.a1 ≥ 2) || decide (ins.a2 ≥ 2)) = true <;>
      simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; split
      · exact Goldilocks.toNat_lt_order _
      · exact Goldilocks.toNat_lt_order _
  · simp only [h] at hvm; by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega
  · simp only [h] at hvm; by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega

private theorem vmStep_memExt_pc_c {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {ins : VmInstr} {st stNext : VmState}
    (h10 : 10 ≤ ins.op) (h18 : ins.op < 18) (hst : st.step < 2 ^ 24)
    (hvm : vmStep pubIo memSize tape ins st = some (Sum.inr stNext)) :
    stNext.pc = st.pc + 1 := by
  unfold vmStep at hvm
  simp only [not_le.mpr hst, ↓reduceIte] at hvm
  have hop_cases : ins.op = 10 ∨ ins.op = 11 ∨ ins.op = 12 ∨ ins.op = 13 ∨
      ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16 ∨ ins.op = 17 := by omega
  rcases hop_cases with h | h | h | h | h | h | h | h
  all_goals
    simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · first
      | (by_cases h2 : (st.r1.add ins.imm).toNat ≥ memSize <;> simp only [h2, ↓reduceIte] at hvm
         · cases hvm
         · cases Option.some.inj hvm; rfl)
      | (cases Option.some.inj hvm; rfl)

private theorem vmStep_io_pc_c {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {ins : VmInstr} {st stNext : VmState}
    (h18 : 18 ≤ ins.op) (h26 : ins.op < 26) (hst : st.step < 2 ^ 24)
    (hvm : vmStep pubIo memSize tape ins st = some (Sum.inr stNext)) :
    stNext.pc = st.pc + 1 := by
  unfold vmStep at hvm
  simp only [not_le.mpr hst, ↓reduceIte] at hvm
  have hop_cases : ins.op = 18 ∨ ins.op = 19 ∨ ins.op = 20 ∨ ins.op = 21 ∨
      ins.op = 22 ∨ ins.op = 23 ∨ ins.op = 24 ∨ ins.op = 25 := by omega
  rcases hop_cases with h | h | h | h | h | h | h | h
  · simp only [h] at hvm
    cases hio : pubIo (st.r1.add ins.imm).toNat <;> rw [hio] at hvm
    · cases hvm
    · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    split at hvm
    · cases hvm
    · split at hvm
      · cases hvm
      · split at hvm
        · split at hvm
          · cases Option.some.inj hvm; rfl
          · cases hvm
        · split at hvm
          · cases Option.some.inj hvm; rfl
          · cases hvm
  · simp only [h] at hvm
    by_cases h1 : ins.a1 ≥ 2 <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · split at hvm
      · split at hvm
        · cases Option.some.inj hvm; rfl
        · cases hvm
      · split at hvm
        · cases Option.some.inj hvm; rfl
        · cases hvm
  · simp only [h] at hvm; split at hvm; · cases Option.some.inj hvm; rfl
    · cases hvm
  · simp only [h] at hvm; split at hvm; · cases hvm
    · split at hvm; · cases Option.some.inj hvm; rfl
      · cases hvm
  · simp only [h] at hvm; split at hvm; · cases Option.some.inj hvm; rfl
    · cases hvm
  · simp only [h] at hvm; by_cases h1 : ins.a1 ≥ 4 <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    match ha : ins.a1 with
    | 1 | 2 | 3 => simp only [ha] at hvm; cases Option.some.inj hvm; rfl
    | 0 | _ + 4 => simp only [ha] at hvm; cases hvm

private def chronMicroVmPrefix (path : List CpuExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) : List (CpuExecVertex × CpuExecVertex × MacroRow Goldilocks) :=
  (List.range i).map fun k =>
    (path.getD k CpuExecVertex.init, path.getD (k + 1) CpuExecVertex.halt, rowAt k)

private def chronMicroVmMemAfter (path : List CpuExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) (a : Nat) : GoldilocksExt5 :=
  (chronMicroVmPrefix path rowAt i).foldl (fun acc e =>
    if selCpuMemExt e.2.2 == 1 && e.2.2 2 10 == 1 && (e.2.2 1 3 + e.2.2 1 19).toNat == a then
      e.1.e
    else acc) GoldilocksExt5.zero

private theorem chronMicroVmMemAfter_succ (path : List CpuExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) (hi : i < path.length) :
    chronMicroVmMemAfter path rowAt (i + 1) = fun a =>
      if selCpuMemExt (rowAt i) == 1 && (rowAt i) 2 10 == 1 &&
          ((rowAt i) 1 3 + (rowAt i) 1 19).toNat == a then
        path[i]'hi |>.e
      else chronMicroVmMemAfter path rowAt i a := by
  funext a
  have hpre : chronMicroVmPrefix path rowAt (i + 1) =
      chronMicroVmPrefix path rowAt i ++
        [(path.getD i CpuExecVertex.init, path.getD (i + 1) CpuExecVertex.halt, rowAt i)] := by
    unfold chronMicroVmPrefix
    rw [List.range_succ, List.map_append, List.map_singleton]
  unfold chronMicroVmMemAfter
  rw [hpre, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getD_eq_getElem path CpuExecVertex.init hi]

private theorem chron_microVm_run_from {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
    {tape : VmTape} {path : List CpuExecVertex} {memAt : Nat → Nat → GoldilocksExt5}
    (hpc_ok : ∀ (i : Nat) (hi : i + 1 < path.length), path[i].pc < prog.size)
    (hpathLast : ∀ (hi : path.length - 1 < path.length),
      path[path.length - 1]'hi = CpuExecVertex.halt)
    (hstep_sim : ∀ (i : Nat) (hi : i + 1 < path.length),
      (∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) →
      let u := path[i]
      let stCur : VmState :=
        { step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3,
          e := u.e, mem := memAt i }
      vmStep pubIo memSize tape prog[u.pc]! stCur = some (Sum.inl true) ∨
      (path[i + 1].step = i + 1 ∧
       vmStep pubIo memSize tape prog[u.pc]! stCur = some (Sum.inr
         { step := path[i + 1].step, pc := path[i + 1].pc,
           r0 := path[i + 1].r0, r1 := path[i + 1].r1, r2 := path[i + 1].r2, r3 := path[i + 1].r3,
           e := path[i + 1].e, mem := memAt (i + 1) }))) :
    ∀ (rem i : Nat) (hi : i + 2 + rem = path.length),
      (∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) →
      runMicroVmFuel prog pubIo memSize tape (rem + 1)
        { step := (path[i]'(by omega)).step, pc := (path[i]'(by omega)).pc,
          r0 := (path[i]'(by omega)).r0, r1 := (path[i]'(by omega)).r1,
          r2 := (path[i]'(by omega)).r2, r3 := (path[i]'(by omega)).r3,
          e := (path[i]'(by omega)).e, mem := memAt i } = some true := by
  intro rem
  induction rem with
  | zero =>
    intro i hi hsteps
    have hpc_lt : (path[i]'(by omega)).pc < prog.size := hpc_ok i (by omega)
    have hget : prog[(path[i]'(by omega)).pc]? = some (prog[(path[i]'(by omega)).pc]!) := by
      rw [Array.getElem?_eq_getElem hpc_lt, getElem!_pos]
    rcases hstep_sim i (by omega) hsteps with hhalt | ⟨hst_nxt, _⟩
    · unfold runMicroVmFuel; rw [hget]; dsimp only; rw [hhalt]
    · exfalso
      have hl : (path[i + 1]'(by omega)).step = 0 := by
        have h1 : path[i + 1]'(by omega) = path[path.length - 1]'(by omega) := by congr 1; omega
        rw [h1, hpathLast (by omega)]; rfl
      omega
  | succ rem ih =>
    intro i hi hsteps
    have hpc_lt : (path[i]'(by omega)).pc < prog.size := hpc_ok i (by omega)
    have hget : prog[(path[i]'(by omega)).pc]? = some (prog[(path[i]'(by omega)).pc]!) := by
      rw [Array.getElem?_eq_getElem hpc_lt, getElem!_pos]
    rcases hstep_sim i (by omega) hsteps with hhalt | ⟨hst_nxt, hnext⟩
    · unfold runMicroVmFuel; rw [hget]; dsimp only; rw [hhalt]
    · unfold runMicroVmFuel; rw [hget]; dsimp only; rw [hnext]; dsimp only
      exact ih (i + 1) (by omega) fun k hk =>
        if hki : k ≤ i then hsteps k hki else by
          have : k = i + 1 := by omega
          subst this; exact hst_nxt

/-- **Chronological `CoreChipAir` v2 Soundness Theorem (`chron_microVm_air_sound`):**
Every `ChronCoreChipAirV2Trace prog pubIo cfg` unconditionally implies accepting Micro-VM execution:
`∃ (tape : VmTape) (steps : Nat), runMicroVm prog pubIo cfg.memSize (steps + 1) tape = some true`! -/
theorem chron_microVm_air_sound {prog : Array VmInstr} {pubIo : PubIoMap} {cfg : CoreProgramConfig}
    (T : ChronCoreChipAirV2Trace prog pubIo cfg) :
    ∃ (tape : VmTape) (steps : Nat),
      runMicroVm prog pubIo cfg.memSize (steps + 1) tape = some true := by
  have hcfgLen : cfg.romLen < pcHaltSentinel := by
    have h := T.cfgValid
    unfold CoreProgramConfig.isValid at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  have hord256 : 256 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hord65 : pcHaltSentinel + 1 < Goldilocks.order := by unfold pcHaltSentinel Goldilocks.order; omega
  have h0ne1 : ((0 : Goldilocks) == 1) = false := beq_false_of_ne (by decide)
  have h1eq1 : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
  let edges := T.cpuRows.map fun e => (e.1, e.2.1)
  have hnosink : ∀ e ∈ edges, e.1 ≠ CpuExecVertex.halt := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hmem, rfl⟩
    have hpc := (T.cpuRows_valid _ hmem).1
    intro heq
    have hpc_eq : u.pc = pcHaltSentinel := congrArg CpuExecVertex.pc heq
    rw [T.progLenEq] at hpc; omega
  have hne : CpuExecVertex.init ≠ CpuExecVertex.halt := by
    intro h; have := congrArg CpuExecVertex.pc h
    dsimp [CpuExecVertex.init, CpuExecVertex.halt, pcHaltSentinel] at this; omega
  obtain ⟨path, hhead, hlast, hpath⟩ :=
    dag_flow_extract_path edges.length edges CpuExecVertex.init CpuExecVertex.halt
      (le_refl _) hne hnosink T.cpu_flow_init T.cpu_flow_halt T.cpu_flow_mid
  classical
  have hrow_ex : ∀ (i : Nat) (hi : i + 1 < path.length),
      ∃ w : MacroRow Goldilocks, (path[i], path[i + 1], w) ∈ T.cpuRows := by
    intro i hi
    rcases List.mem_map.mp (hpath i hi) with ⟨⟨u, v, w⟩, hmem, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨w, hmem⟩
  let rowAt (i : Nat) : MacroRow Goldilocks :=
    if hi : i + 1 < path.length then Classical.choose (hrow_ex i hi)
    else fun _ _ => 0
  have hrowAt_mem : ∀ (i : Nat) (hi : i + 1 < path.length),
      (path[i], path[i + 1], rowAt i) ∈ T.cpuRows := fun i hi => by
    simp only [rowAt, hi, ↓reduceDIte]
    exact Classical.choose_spec (hrow_ex i hi)
  let tape : VmTape :=
    { witScalar := fun s => (rowAt s) 1 7
      witExt5   := fun s => ⟨(rowAt s) 0 5, (rowAt s) 0 6, (rowAt s) 0 7, (rowAt s) 0 8, (rowAt s) 0 9⟩
      packTable := T.packTable
      b2Table   := T.b2Table }
  have hlen_ge2 : 2 ≤ path.length := by
    cases path with
    | nil => simp at hhead
    | cons p0 ps =>
      cases ps with
      | nil => exact absurd ((Option.some.inj hhead).symm.trans (Option.some.inj hlast)) hne
      | cons _ _ => simp
  have hpath0 : path[0]'(by omega) = CpuExecVertex.init := by
    cases path with
    | nil => simp at hhead
    | cons p0 ps => exact Option.some.inj hhead
  have hpathLast : ∀ (hi : path.length - 1 < path.length),
      path[path.length - 1]'hi = CpuExecVertex.halt := fun hi => by
    have h1 : path.getLast? = some (path[path.length - 1]'hi) := by
      rw [List.getLast?_eq_getElem?]; simp [List.getElem?_eq_getElem hi]
    exact Option.some.inj (h1.symm.trans hlast)
  have hstep_sim : ∀ (i : Nat) (hi : i + 1 < path.length),
      (∀ k (hk : k ≤ i), (path[k]'(by omega)).step = k) →
      let u := path[i]
      let stCur : VmState :=
        { step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3,
          e := u.e, mem := chronMicroVmMemAfter path rowAt i }
      vmStep pubIo cfg.memSize tape prog[u.pc]! stCur = some (Sum.inl true) ∨
      (path[i + 1].step = i + 1 ∧
       vmStep pubIo cfg.memSize tape prog[u.pc]! stCur = some (Sum.inr
         { step := path[i + 1].step, pc := path[i + 1].pc,
           r0 := path[i + 1].r0, r1 := path[i + 1].r1, r2 := path[i + 1].r2, r3 := path[i + 1].r3,
           e := path[i + 1].e, mem := chronMicroVmMemAfter path rowAt (i + 1) })) := by
    intro i hi hsteps
    have hord256 : 256 < Goldilocks.order := by unfold Goldilocks.order; decide
    have hmem_i := hrowAt_mem i hi
    obtain ⟨hpc_lt, hst_lt, _, hAluR, hMeR, hIoR, hwSt, hwPc, hwr0, hwr1, hwr2, hwr3,
      ⟨hwOp, hwA0, hwA1, hwA2, hwImm, hop_lt256, ha0_lt256, ha1_lt, ha2_lt⟩,
      hvPc_lt, hvSt_lt, hwPcN, hwr0N, hwr1N, hwr2N, hwr3N, hwStN, hchip⟩ := T.cpuRows_valid _ hmem_i
    have hi_step : path[i].step = i := hsteps i (le_refl i)
    have hpc_halt : path[i].pc < pcHaltSentinel := by rw [T.progLenEq] at hpc_lt; omega
    set ins := prog[path[i].pc]!
    have hins_eq : ins = { op := ins.op, a0 := ins.a0, a1 := ins.a1, a2 := ins.a2, imm := (rowAt i) 1 19 } := by
      have hmk : ∀ x : VmInstr, (rowAt i) 1 19 = x.imm →
          x = { op := x.op, a0 := x.a0, a1 := x.a1, a2 := x.a2, imm := (rowAt i) 1 19 } :=
        fun ⟨_, _, _, _, _⟩ h => congrArg _ h.symm
      exact hmk ins hwImm
    rcases hchip with ⟨hsAlu, hsMe0, _, hue, hve, hjmp⟩ |
                      ⟨hsMe, _, _, hue, hve, hmePre⟩ |
                      ⟨hsIo, _, hsMe0, hue, hve, hioRpc⟩
    · have hmem_same : chronMicroVmMemAfter path rowAt (i + 1) = chronMicroVmMemAfter path rowAt i := by
        rw [chronMicroVmMemAfter_succ path rowAt i (by omega)]
        funext a; rw [hsMe0]; simp only [h0ne1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨op, a0, hop_lt, ha0_lt, hwOp', hwA0', hstep_alu⟩ :=
        sCpuAlu_row_sound (rowAt i) hsAlu hAluR path[i].step path[i].pc hst_lt hpc_halt
          hwSt hwPc ins.a1 ins.a2 ha1_lt ha2_lt hwA1 hwA2 hjmp
          pubIo cfg.memSize (chronMicroVmMemAfter path rowAt i) tape.packTable tape.b2Table
      have hop_eq : ins.op = op := gl_ofNat_inj_of_lt (by omega) (by omega) (hwOp.symm.trans hwOp')
      have ha0_eq : ins.a0 = a0 := gl_ofNat_inj_of_lt (by omega) (by omega) (hwA0.symm.trans hwA0')
      have hins_match : ins = { op, a0, a1 := ins.a1, a2 := ins.a2, imm := (rowAt i) 1 19 } := by
        rw [hins_eq, hop_eq, ha0_eq]
      have hstCur_eq :
          ({ step := path[i].step, pc := path[i].pc, r0 := path[i].r0, r1 := path[i].r1,
             r2 := path[i].r2, r3 := path[i].r3, e := path[i].e, mem := chronMicroVmMemAfter path rowAt i } : VmState) =
          { step := path[i].step, pc := path[i].pc, r0 := (rowAt i) 1 2, r1 := (rowAt i) 1 3,
            r2 := (rowAt i) 1 4, r3 := (rowAt i) 1 5,
            e := ⟨(rowAt i) 0 0, (rowAt i) 0 1, (rowAt i) 0 2, (rowAt i) 0 3, (rowAt i) 0 4⟩,
            mem := chronMicroVmMemAfter path rowAt i } := by
        rw [← hwr0, ← hwr1, ← hwr2, ← hwr3, hue]
      have htp := vmStep_tape_congr_c (pubIo := pubIo) (memSize := cfg.memSize)
        (t1 := tape)
        (t2 := { witScalar := fun _ => (rowAt i) 1 7,
                 witExt5 := fun _ => ⟨(rowAt i) 0 5, (rowAt i) 0 6, (rowAt i) 0 7, (rowAt i) 0 8, (rowAt i) 0 9⟩,
                 packTable := tape.packTable, b2Table := tape.b2Table })
        (ins := { op, a0, a1 := ins.a1, a2 := ins.a2, imm := (rowAt i) 1 19 })
        (st := { step := path[i].step, pc := path[i].pc, r0 := (rowAt i) 1 2, r1 := (rowAt i) 1 3,
                 r2 := (rowAt i) 1 4, r3 := (rowAt i) 1 5,
                 e := ⟨(rowAt i) 0 0, (rowAt i) 0 1, (rowAt i) 0 2, (rowAt i) 0 3, (rowAt i) 0 4⟩,
                 mem := chronMicroVmMemAfter path rowAt i })
        (by dsimp only [tape]; rw [hi_step]) (by dsimp only [tape]; rw [hi_step]) rfl rfl
      rcases hstep_alu with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hhalt⟩ |
                            ⟨hop_lt9, hstInc, stNext, hvm, hstN_eq, hpcN_eq, hr0N_eq, hr1N_eq, hr2N_eq, hr3N_eq, heN_eq, hmemN_eq⟩
      · left; change vmStep pubIo cfg.memSize tape ins _ = _; rw [hins_match, hstCur_eq, htp]; exact hhalt
      · right
        have hvstep : path[i + 1].step = i + 1 := by
          have := gl_ofNat_inj_of_lt hvSt_lt (by omega) (hwStN.symm.trans hstInc); omega
        have hstNext_pc_lt : stNext.pc < Goldilocks.order := vmStep_alu_pc_lt_c hop_lt9 hst_lt hpc_halt hvm
        have hvpc : path[i + 1].pc = stNext.pc := gl_ofNat_inj_of_lt hvPc_lt hstNext_pc_lt (hwPcN.symm.trans hpcN_eq)
        refine ⟨hvstep, ?_⟩
        change vmStep pubIo cfg.memSize tape ins _ = _; rw [hins_match, hstCur_eq, htp, hvm]; congr 2
        cases stNext; dsimp only at hstN_eq hvpc hr0N_eq hr1N_eq hr2N_eq hr3N_eq heN_eq hmemN_eq
        rw [VmState.mk.injEq]
        exact ⟨by omega, hvpc.symm, hr0N_eq.symm.trans hwr0N, hr1N_eq.symm.trans hwr1N,
          hr2N_eq.symm.trans hwr2N, hr3N_eq.symm.trans hwr3N, heN_eq.trans hve.symm, hmemN_eq.trans hmem_same.symm⟩
    · right
      have hMemOk : ((rowAt i) 2 9 + (rowAt i) 2 10 + (rowAt i) 2 11 + (rowAt i) 2 12 + (rowAt i) 2 13 = 1) →
          ((rowAt i) 1 3 + (rowAt i) 1 19).toNat < cfg.memSize ∧
          chronMicroVmMemAfter path rowAt i ((rowAt i) 1 3 + (rowAt i) 1 19).toNat =
            ⟨(rowAt i) 0 5, (rowAt i) 0 6, (rowAt i) 0 7, (rowAt i) 0 8, (rowAt i) 0 9⟩ := fun hEn => by
        refine ⟨(hmePre hEn).1, ?_⟩
        exact (T.mem_consistent (chronMicroVmPrefix path rowAt i) path[i] path[i + 1] (rowAt i) hmem_i hsMe hEn
          (by simp [chronMicroVmPrefix, hi_step])
          (fun k hk => by
            have hki : k < i := by simp [chronMicroVmPrefix] at hk; exact hk
            have hk1 : k + 1 < path.length := by omega
            simp only [chronMicroVmPrefix, List.getElem_map, List.getElem_range,
              List.getD_eq_getElem _ _ (by omega : k < path.length), List.getD_eq_getElem _ _ hk1]
            exact ⟨hrowAt_mem k hk1, hsteps k (by omega)⟩)).symm
      obtain ⟨op, a0, a1, hop10, hop18, ha0_lt, ha1_lt2, hwOp', hwA0', hwA1', hme1_eq, _, stNext,
        hvm, hstN_eq, hstInc, hpcN_eq, hr0N_eq, hr1N_eq, hr2N_eq, hr3N_eq, heN_eq, hwr11, hne11⟩ :=
        sCpuMemExt_row_sound (rowAt i) hsMe hMeR path[i].step path[i].pc hst_lt hpc_halt
          hwSt hwPc ins.a2 pubIo cfg.memSize (chronMicroVmMemAfter path rowAt i) hMemOk
          (fun hEn => (hmePre hEn).2) tape
      have hop_eq : ins.op = op := gl_ofNat_inj_of_lt (by omega) (by omega) (hwOp.symm.trans hwOp')
      have ha0_eq : ins.a0 = a0 := gl_ofNat_inj_of_lt (by omega) (by omega) (hwA0.symm.trans hwA0')
      have ha1_eq : ins.a1 = a1 := gl_ofNat_inj_of_lt (by omega) (by omega) (hwA1.symm.trans hwA1')
      have hins_match : ins = { op, a0, a1, a2 := ins.a2, imm := (rowAt i) 1 19 } := by
        rw [hins_eq, hop_eq, ha0_eq, ha1_eq]
      have hstCur_eq :
          ({ step := path[i].step, pc := path[i].pc, r0 := path[i].r0, r1 := path[i].r1,
             r2 := path[i].r2, r3 := path[i].r3, e := path[i].e, mem := chronMicroVmMemAfter path rowAt i } : VmState) =
          { step := path[i].step, pc := path[i].pc, r0 := (rowAt i) 1 2, r1 := (rowAt i) 1 3,
            r2 := (rowAt i) 1 4, r3 := (rowAt i) 1 5,
            e := ⟨(rowAt i) 2 0, (rowAt i) 2 1, (rowAt i) 2 2, (rowAt i) 2 3, (rowAt i) 2 4⟩,
            mem := chronMicroVmMemAfter path rowAt i } := by
        rw [← hwr0, ← hwr1, ← hwr2, ← hwr3, hue]
      have hvstep : path[i + 1].step = i + 1 := by
        have := gl_ofNat_inj_of_lt hvSt_lt (by omega) (hwStN.symm.trans hstInc); omega
      have hpcNext_eq : stNext.pc = path[i].pc + 1 := vmStep_memExt_pc_c hop10 hop18 hst_lt hvm
      have hvpc : path[i + 1].pc = stNext.pc := gl_ofNat_inj_of_lt hvPc_lt (by omega) (hwPcN.symm.trans hpcN_eq)
      have hmem_match : stNext.mem = chronMicroVmMemAfter path rowAt (i + 1) := by
        rw [chronMicroVmMemAfter_succ path rowAt i (by omega)]
        by_cases h11 : op = 11
        · rw [hwr11 h11]
          have hme1_1 : (rowAt i) 2 10 = 1 := by simp only [h11, ↓reduceIte] at hme1_eq; exact hme1_eq
          funext a; rw [hsMe, hme1_1, hue]
          by_cases ha : a = ((rowAt i) 1 3 + (rowAt i) 1 19).toNat
          · simp only [h1eq1, Bool.true_and, beq_iff_eq.mpr ha, beq_iff_eq.mpr ha.symm, ↓reduceIte]
          · simp only [h1eq1, Bool.true_and, beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha),
              Bool.false_eq_true, ↓reduceIte]
        · rw [hne11 h11]
          have hme1_0 : (rowAt i) 2 10 = 0 := by simp only [h11, ↓reduceIte] at hme1_eq; exact hme1_eq
          funext a; rw [hme1_0]
          simp only [h0ne1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hvstep, ?_⟩
      change vmStep pubIo cfg.memSize tape ins _ = _; rw [hins_match, hstCur_eq, hvm]; congr 2
      cases stNext; dsimp only at hstN_eq hvpc hr0N_eq hr1N_eq hr2N_eq hr3N_eq heN_eq hmem_match
      rw [VmState.mk.injEq]
      exact ⟨by omega, hvpc.symm, hr0N_eq.symm.trans hwr0N, hr1N_eq.symm.trans hwr1N,
        hr2N_eq.symm.trans hwr2N, hr3N_eq.symm.trans hwr3N, heN_eq.trans hve.symm, hmem_match⟩
    · right
      have hmem_same : chronMicroVmMemAfter path rowAt (i + 1) = chronMicroVmMemAfter path rowAt i := by
        rw [chronMicroVmMemAfter_succ path rowAt i (by omega)]
        funext a; rw [hsMe0]; simp only [h0ne1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨op, hop18, hop26, hwOp', stNext, hvm, hstN_eq, hstInc, hpcN_eq,
        hr0N_eq, hr1N_eq, hr2N_eq, hr3N_eq, heN_eq, hmemN_eq⟩ :=
        sCpuIo_row_sound (rowAt i) hsIo hIoR path[i].step path[i].pc ins.a0 ins.a1 ins.a2 hst_lt
          hwSt hwPc hwA1 pubIo cfg.memSize (chronMicroVmMemAfter path rowAt i) tape hioRpc
      have hop_eq : ins.op = op := gl_ofNat_inj_of_lt (by omega) (by omega) (hwOp.symm.trans hwOp')
      have hins_match : ins = { op, a0 := ins.a0, a1 := ins.a1, a2 := ins.a2, imm := (rowAt i) 1 19 } := by
        rw [hins_eq, hop_eq]
      have hstCur_eq :
          ({ step := path[i].step, pc := path[i].pc, r0 := path[i].r0, r1 := path[i].r1,
             r2 := path[i].r2, r3 := path[i].r3, e := path[i].e, mem := chronMicroVmMemAfter path rowAt i } : VmState) =
          { step := path[i].step, pc := path[i].pc, r0 := (rowAt i) 1 2, r1 := (rowAt i) 1 3,
            r2 := (rowAt i) 1 4, r3 := (rowAt i) 1 5,
            e := ⟨(rowAt i) 0 0, (rowAt i) 0 1, (rowAt i) 0 2, (rowAt i) 0 3, (rowAt i) 0 4⟩,
            mem := chronMicroVmMemAfter path rowAt i } := by
        rw [← hwr0, ← hwr1, ← hwr2, ← hwr3, hue]
      have hvstep : path[i + 1].step = i + 1 := by
        have := gl_ofNat_inj_of_lt hvSt_lt (by omega) (hwStN.symm.trans hstInc); omega
      have hpcNext_eq : stNext.pc = path[i].pc + 1 := vmStep_io_pc_c hop18 hop26 hst_lt hvm
      have hvpc : path[i + 1].pc = stNext.pc := gl_ofNat_inj_of_lt hvPc_lt (by omega) (hwPcN.symm.trans hpcN_eq)
      refine ⟨hvstep, ?_⟩
      change vmStep pubIo cfg.memSize tape ins _ = _; rw [hins_match, hstCur_eq, hvm]; congr 2
      cases stNext; dsimp only at hstN_eq hvpc hr0N_eq hr1N_eq hr2N_eq hr3N_eq heN_eq hmemN_eq
      rw [VmState.mk.injEq]
      exact ⟨by omega, hvpc.symm, hr0N_eq.symm.trans hwr0N, hr1N_eq.symm.trans hwr1N,
        hr2N_eq.symm.trans hwr2N, hr3N_eq.symm.trans hwr3N, heN_eq.trans hve.symm, hmemN_eq.trans hmem_same.symm⟩
  refine ⟨tape, path.length - 2, ?_⟩
  unfold runMicroVm
  have h0 := chron_microVm_run_from (fun i hi => (T.cpuRows_valid _ (hrowAt_mem i hi)).1)
    hpathLast hstep_sim (path.length - 2) 0 (by omega) (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rw [hpath0]; rfl)
  have hst0 :
      ({ step := (path[0]'(by omega)).step, pc := (path[0]'(by omega)).pc,
         r0 := (path[0]'(by omega)).r0, r1 := (path[0]'(by omega)).r1,
         r2 := (path[0]'(by omega)).r2, r3 := (path[0]'(by omega)).r3,
         e := (path[0]'(by omega)).e, mem := chronMicroVmMemAfter path rowAt 0 } : VmState) = VmState.init := by
    rw [hpath0]
    have hm0 : chronMicroVmMemAfter path rowAt 0 = fun _ => GoldilocksExt5.zero := by funext a; rfl
    rw [hm0]; rfl
  rw [hst0] at h0
  exact h0

/-- **Chronological `Hop 3` → `BatchVerifierV7` Compositional Soundness (Option 1A `DOM_V7_VK_AUTH`):**
Direct counterpart of `Hop3AirSound.hop3_air_implies_batch_v7_accept` taking `ChronCoreChipAirV2Trace`. -/
theorem chron_hop3_air_implies_batch_v7_accept
    {prog : Array VmInstr} {cfg : CoreProgramConfig} {innerVk claim : Digest64}
    (T : ChronCoreChipAirV2Trace prog (hop3PubIoMap innerVk claim) cfg)
    (hProgSound : ∀ tape maxSteps,
      runMicroVm prog (hop3PubIoMap innerVk claim) cfg.memSize maxSteps tape = some true →
      isPinnedAggregationVk innerVk = true ∧
      ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
        (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
          v7InputMmcs.MultiProof v7FriMmcs.MultiProof),
        v7VkAuthDigest64 sys vkMeta = innerVk ∧
        verifyBatchV7Core sys (v7VkDigest64 sys vkMeta) claim pb = true) :
    isPinnedAggregationVk innerVk = true ∧
    ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
      (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
        v7InputMmcs.MultiProof v7FriMmcs.MultiProof),
      v7VkAuthDigest64 sys vkMeta = innerVk ∧
      meetsCdhz25FloorHop3 0 sys.fri = true ∧
      1 ≤ pb.batch.preamble.headers.size ∧
      pb.batch.preamble.headers.size ≤ hop3MaxShards ∧
      Admissible.fixedActiveOk sys pb.batch.preamble = true ∧
      v7ClaimDigest64 (v7BatchClaims pb) = claim ∧
      v7PowWitnessesCanonical sys.fri pb = true ∧
      verifyBatchPinned (decide (1 < sys.fri.maxLogArity))
        v7InputMmcs v7FriMmcs v7BatchChallenger
        (v7BatchInit (v7BatchSeedBytes 0 sys.fri) (v7VkDigest64 sys vkMeta)) sys pb = true ∧
      verifyBatchV7Core sys (v7VkDigest64 sys vkMeta) claim pb = true := by
  obtain ⟨tape, steps, hrun⟩ := chron_microVm_air_sound T
  obtain ⟨hPin, sys, vkMeta, pb, hVk, hCore⟩ := hProgSound tape (steps + 1) hrun
  have hUnp := hCore
  unfold verifyBatchV7Core at hUnp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hUnp
  obtain ⟨⟨⟨⟨⟨hFri, hSh0, hSh8⟩, hFixed⟩, hClm⟩, hPow⟩, hPinned⟩ := hUnp
  exact ⟨hPin, sys, vkMeta, pb, hVk, hFri, hSh0, hSh8, hFixed, hClm, hPow, hPinned, hCore⟩

/-! ## 2. `CoreAirBusCtx` → Concrete `ChronCoreChipAirV2Trace` Extraction -/

/-- Parametric well-formedness predicate for any guest Micro-VM program `prog : Array VmInstr`:
extends `progWellFormed` (`0 < size`, `8 ∣ size`, `size < 65535`, all `op, a0, a1, a2 < 256`)
with static operand-mode invariants on `OP_JMP` (`op = 6 → a1 < 2 ∧ a2 < 2`) and `OP_SPLIT_U64`
(`op = 25 → a1 ∈ {1, 2, 3}`). -/
def coreProgOk (prog : Array VmInstr) : Prop :=
  progWellFormed prog ∧
  (∀ i (hi : i < prog.size), (prog[i]'hi).op = 6 → (prog[i]'hi).a1 < 2 ∧ (prog[i]'hi).a2 < 2) ∧
  (∀ i (hi : i < prog.size), (prog[i]'hi).op = 25 →
    (prog[i]'hi).a1 = 1 ∨ (prog[i]'hi).a1 = 2 ∨ (prog[i]'hi).a1 = 3)

/-- Extract the optional `(u, v, W g)` CPU execution edge from macro-row `g`. -/
def coreCpuEdge {m : ℕ} (W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks)
    (g : Fin (2 ^ (m - 2))) : Option (CpuExecVertex × CpuExecVertex × MacroRow Goldilocks) :=
  let w := W g
  match coreRowModeOf w with
  | .sCpuAlu =>
    some ({ step := (w 1 0).toNat, pc := (w 1 1).toNat, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
            e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ },
          { step := (w 1 11).toNat, pc := (w 1 6).toNat, r0 := w 1 7, r1 := w 1 8, r2 := w 1 9, r3 := w 1 10,
            e := ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ }, w)
  | .sCpuMemExt =>
    some ({ step := (w 1 0).toNat, pc := (w 1 1).toNat, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
            e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ },
          { step := (w 1 11).toNat, pc := (w 1 6).toNat, r0 := w 1 7, r1 := w 1 8, r2 := w 1 9, r3 := w 1 10,
            e := ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ }, w)
  | .sCpuIo =>
    some ({ step := (w 1 0).toNat, pc := (w 1 1).toNat, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
            e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ },
          { step := (w 1 11).toNat, pc := (w 1 6).toNat, r0 := w 1 7, r1 := w 1 8, r2 := w 1 9, r3 := w 1 10,
            e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ }, w)
  | _ => none

/-- Canonical `11`-element `TAG_CPU_EXEC` tuple encoding of a `CpuExecVertex`. -/
def cpuVertexVals (x : CpuExecVertex) : List Goldilocks :=
  [Goldilocks.ofNat x.step, Goldilocks.ofNat x.pc, x.r0, x.r1, x.r2, x.r3,
   x.e.c0, x.e.c1, x.e.c2, x.e.c3, x.e.c4]

private theorem cpuVertexVals_inj {x y : CpuExecVertex}
    (hxS : x.step < Goldilocks.order) (hxP : x.pc < Goldilocks.order)
    (hyS : y.step < Goldilocks.order) (hyP : y.pc < Goldilocks.order)
    (heq : cpuVertexVals x = cpuVertexVals y) : x = y := by
  unfold cpuVertexVals at heq
  rcases List.cons.inj heq with ⟨es, heq⟩
  rcases List.cons.inj heq with ⟨ep, heq⟩
  rcases List.cons.inj heq with ⟨e0, heq⟩
  rcases List.cons.inj heq with ⟨e1, heq⟩
  rcases List.cons.inj heq with ⟨e2, heq⟩
  rcases List.cons.inj heq with ⟨e3, heq⟩
  rcases List.cons.inj heq with ⟨ec0, heq⟩
  rcases List.cons.inj heq with ⟨ec1, heq⟩
  rcases List.cons.inj heq with ⟨ec2, heq⟩
  rcases List.cons.inj heq with ⟨ec3, heq⟩
  rcases List.cons.inj heq with ⟨ec4, _⟩
  cases x with | mk xs xp xr0 xr1 xr2 xr3 xe =>
  cases y with | mk ys yp yr0 yr1 yr2 yr3 ye =>
  cases xe; cases ye
  dsimp only at hxS hxP hyS hyP es ep e0 e1 e2 e3 ec0 ec1 ec2 ec3 ec4
  have hs := gl_ofNat_inj_of_lt hxS hyS es
  have hp := gl_ofNat_inj_of_lt hxP hyP ep
  subst hs; subst hp; subst e0; subst e1; subst e2; subst e3
  subst ec0; subst ec1; subst ec2; subst ec3; subst ec4; rfl

private theorem coreCpuEdge_lt {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {g : Fin (2 ^ (m - 2))} {u v : CpuExecVertex} {w : MacroRow Goldilocks}
    (h : coreCpuEdge W g = some (u, v, w)) :
    u.step < Goldilocks.order ∧ u.pc < Goldilocks.order ∧
    v.step < Goldilocks.order ∧ v.pc < Goldilocks.order ∧ w = W g := by
  unfold coreCpuEdge at h; dsimp only at h
  cases hmd : coreRowModeOf (W g) <;> rw [hmd] at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨Goldilocks.toNat_lt_order _, Goldilocks.toNat_lt_order _,
      Goldilocks.toNat_lt_order _, Goldilocks.toNat_lt_order _, rfl⟩

theorem glNetFlowInt_cons (it : GlBusItem) (l : List GlBusItem) (tag : ℕ) (vals : List Goldilocks) :
    glNetFlowInt (it :: l) tag vals =
      (if it.2.1 = tag ∧ it.2.2 = vals then glSignInt it.1 else 0) + glNetFlowInt l tag vals := by
  unfold glNetFlowInt; simp only [List.filter_cons]
  by_cases h1 : it.2.1 = tag <;> by_cases h2 : it.2.2 = vals <;> simp [h1, h2]

private theorem glNetFlowInt_append (l1 l2 : List GlBusItem) (tag : ℕ) (vals : List Goldilocks) :
    glNetFlowInt (l1 ++ l2) tag vals = glNetFlowInt l1 tag vals + glNetFlowInt l2 tag vals := by
  unfold glNetFlowInt; simp [List.filter_append, List.map_append, List.sum_append]

private theorem glNetFlowInt_flatMap {α : Type*} (l : List α) (f : α → List GlBusItem)
    (tag : ℕ) (vals : List Goldilocks) :
    glNetFlowInt (l.flatMap f) tag vals = (l.map fun a => glNetFlowInt (f a) tag vals).sum := by
  induction l with
  | nil => simp [glNetFlowInt]
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, glNetFlowInt_append, ih]

private theorem glNetFlowInt_eq_zero_of_all_ne_tag {l : List GlBusItem} {tag : ℕ}
    {vals : List Goldilocks} (hne : ∀ it ∈ l, it.2.1 ≠ tag) :
    glNetFlowInt l tag vals = 0 := by
  unfold glNetFlowInt
  have hnil : (l.filter fun it => decide (it.2.1 = tag ∧ it.2.2 = vals)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro it hit; simp [hne it hit]
  rw [hnil]; rfl

private theorem glSignInt_one : glSignInt (1 : Goldilocks) = 1 := rfl
private theorem glSignInt_neg_one : glSignInt (-1 : Goldilocks) = -1 := by decide
private theorem glSignInt_zero : glSignInt (0 : Goldilocks) = 0 := by decide

private theorem gl_toZMod_eq_natCast_toNat (x : Goldilocks) :
    x.toZMod = (x.toNat : GoldilocksField) := by
  conv_lhs => rw [← gl_toNat_ofNat_self x]
  exact toZMod_ofNat x.toNat

private theorem list_sum_ite_one {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.map fun a => if P a then (1 : ℤ) else 0).sum = ((l.filter fun a => decide (P a)).length : ℤ) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    by_cases h : P a
    · simp [h]; omega
    · simp [h]

private theorem gl_two_item_flow (P Q : Prop) [Decidable P] [Decidable Q] (a b : GlBusItem)
    (ha : glSignInt a.1 = 1) (hb : glSignInt b.1 = -1) :
    ((if decide P = true then a :: (if decide Q = true then [b] else [])
      else if decide Q = true then [b] else []).map fun it => glSignInt it.1).sum =
    (if P then (1 : ℤ) else 0) - (if Q then (1 : ℤ) else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, ha, hb]

/-- `TAG_CPU_EXEC` balance on `CoreAirBusCtx`: net flow is `+1` at `init`, `-1` at `halt`, `0` elsewhere! -/
private theorem core_cpuExec_flow_sound {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : CoreProgramConfig} {innerVk claim : Digest64}
    (C : CoreAirBusCtx m W (hop3SignedPubEntries cfg innerVk claim)) :
    let cpuRows := (List.finRange (2 ^ (m - 2))).filterMap (coreCpuEdge W)
    let edges := cpuRows.map fun e => (e.1, e.2.1)
    edgeNetFlow edges CpuExecVertex.init = 1 ∧
    edgeNetFlow edges CpuExecVertex.halt = -1 ∧
    (∀ x, x ≠ CpuExecVertex.init → x ≠ CpuExecVertex.halt → edgeNetFlow edges x = 0) := by
  let cpuRows := (List.finRange (2 ^ (m - 2))).filterMap (coreCpuEdge W)
  let edges := cpuRows.map fun e => (e.1, e.2.1)
  have hUnit : ∀ it ∈ coreTraceBusItems W ++ negSignedPubGlItems (hop3SignedPubEntries cfg innerVk claim),
      it.2.1 = tagCpuExec → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := by
    intro it hit htag
    rcases List.mem_append.mp hit with hTr | hPub
    · rcases List.mem_flatMap.mp hTr with ⟨g, _, hmem⟩
      have hsh : ∀ eC eN, it ∈ cpuSharedBusItems (W g) eC eN → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := fun eC eN hm => by
        unfold cpuSharedBusItems at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        all_goals (exfalso; dsimp only at htag; exact absurd htag (by decide))
      unfold coreRowBusItems at hmem; dsimp only at hmem
      cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hmem
      · exfalso; exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hmem htag
      · exact hsh _ _ hmem
      · unfold cpuMemExtBusItems at hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hsh _ _ h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
      · unfold cpuIoBusItems at hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hsh _ _ h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at htag; exact absurd htag (by decide))
      · exfalso; exact glBusInTags_ne (sRomBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (sMemBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (dChainBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (dPubBusItems_inTags _) (by decide) hmem htag
    · unfold negSignedPubGlItems at hPub
      rcases List.mem_map.mp hPub with ⟨e, he, rfl⟩
      rcases (hop3SignedPubEntries_isBaseField cfg innerVk claim e he).1 with h1 | hm1
      · right; right; simp [signedPubEntryToGl, h1]
      · right; left; simp [signedPubEntryToGl, hm1]
  have hMain : ∀ x : CpuExecVertex,
      edgeNetFlow edges x =
        (if x = CpuExecVertex.init then (1 : ℤ) else 0) -
        (if x = CpuExecVertex.halt then (1 : ℤ) else 0) := by
    intro x
    by_cases hlt : x.step < Goldilocks.order ∧ x.pc < Goldilocks.order
    · have h0 := glBus_netFlowInt_eq_zero C.hwt C.hBal C.bus_length_lt tagCpuExec (by decide)
        (cpuVertexVals x) rfl (fun it hit ht _ => hUnit it hit ht)
      rw [glNetFlowInt_append] at h0; unfold coreTraceBusItems at h0; rw [glNetFlowInt_flatMap] at h0
      -- Public boundary contribution to `TAG_CPU_EXEC`: `+1` at `init`, `-1` at `halt`, `0` elsewhere!
      have hpub : glNetFlowInt (negSignedPubGlItems (hop3SignedPubEntries cfg innerVk claim)) tagCpuExec (cpuVertexVals x) =
          (if x = CpuExecVertex.init then (1 : ℤ) else 0) -
          (if x = CpuExecVertex.halt then (1 : ℤ) else 0) := by
        unfold hop3SignedPubEntries microVmBoundaryEntries
        simp only [negSignedPubGlItems, Array.toList_append, List.map_append, glNetFlowInt_append]
        have hdig0 : ∀ base d, glNetFlowInt ((digest64SignedPubEntries base d).toList.map signedPubEntryToGl)
            tagCpuExec (cpuVertexVals x) = 0 := fun base d => by
          rw [show (digest64SignedPubEntries base d).toList.map signedPubEntryToGl =
              negSignedPubGlItems (digest64SignedPubEntries base d) from rfl,
              glNetFlowInt_eq_zero_of_all_ne_tag]
          intro it hit; unfold negSignedPubGlItems digest64SignedPubEntries at hit
          rcases List.mem_map.mp hit with ⟨e, he, rfl⟩
          rw [Array.toList_map] at he; rcases List.mem_map.mp he with ⟨_, _, rfl⟩
          dsimp only [signedPubEntryToGl]; decide
        rw [hdig0 0 innerVk, hdig0 4 claim, hdig0 romIoBaseFixed cfg.progRomDigest64,
            zero_add, zero_add, zero_add]
        simp only [List.map_cons, List.map_nil, signedPubEntryToGl, ext5OfNat,
          GoldilocksExt5.zero, GoldilocksExt5.embed]
        unfold glNetFlowInt
        simp only [List.filter_cons, List.filter_nil,
          show tagPubIo ≠ tagCpuExec by decide, show tagRomChain ≠ tagCpuExec by decide,
          show tagMemInit ≠ tagCpuExec by decide,
          false_and, decide_false, Bool.false_eq_true, ↓reduceIte, true_and]
        have hI : [Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero,
            Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero] =
            cpuVertexVals x ↔ x = CpuExecVertex.init := by
          constructor
          · intro h
            exact (cpuVertexVals_inj (x := CpuExecVertex.init)
              (by unfold CpuExecVertex.init Goldilocks.order; decide)
              (by unfold CpuExecVertex.init Goldilocks.order; decide) hlt.1 hlt.2 h).symm
          · intro h; subst h; rfl
        have hH : [Goldilocks.zero, Goldilocks.ofNat pcHaltSentinel, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero,
            Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero] =
            cpuVertexVals x ↔ x = CpuExecVertex.halt := by
          constructor
          · intro h
            exact (cpuVertexVals_inj (x := CpuExecVertex.halt)
              (by unfold CpuExecVertex.halt Goldilocks.order; decide)
              (by unfold CpuExecVertex.halt pcHaltSentinel Goldilocks.order; decide) hlt.1 hlt.2 h).symm
          · intro h; subst h; rfl
        have h1 : glSignInt (if (-1 : Goldilocks) = 1 then -1 else 1) = 1 := by decide
        simp only [hI, hH]
        exact gl_two_item_flow (x = CpuExecVertex.init) (x = CpuExecVertex.halt) _ _ h1 glSignInt_neg_one
      -- Trace row contribution: `glNetFlowInt (coreRowBusItems W g) = (if v = x then 1 else 0) - (if u = x then 1 else 0)`!
      have hrow : ∀ g : Fin (2 ^ (m - 2)),
          glNetFlowInt (coreRowBusItems W g) tagCpuExec (cpuVertexVals x) =
          match coreCpuEdge W g with
          | some (u, v, _) => (if v = x then (1 : ℤ) else 0) - (if u = x then (1 : ℤ) else 0)
          | none => 0 := fun g => by
        have hother : ∀ {l : List GlBusItem}, (∀ it ∈ l, it.2.1 ≠ tagCpuExec) →
            glNetFlowInt l tagCpuExec (cpuVertexVals x) = 0 := fun hne => glNetFlowInt_eq_zero_of_all_ne_tag hne
        have hshared : ∀ (eC eN : Fin 5 → Goldilocks),
            let u : CpuExecVertex := CpuExecVertex.mk (W g 1 0).toNat (W g 1 1).toNat
              (W g 1 2) (W g 1 3) (W g 1 4) (W g 1 5) ⟨eC 0, eC 1, eC 2, eC 3, eC 4⟩
            let v : CpuExecVertex := CpuExecVertex.mk (W g 1 11).toNat (W g 1 6).toNat
              (W g 1 7) (W g 1 8) (W g 1 9) (W g 1 10) ⟨eN 0, eN 1, eN 2, eN 3, eN 4⟩
            glNetFlowInt (cpuSharedBusItems (W g) eC eN) tagCpuExec (cpuVertexVals x) =
              (if v = x then (1 : ℤ) else 0) - (if u = x then (1 : ℤ) else 0) := fun eC eN => by
          intro u v
          have huV : [W g 1 0, W g 1 1, W g 1 2, W g 1 3, W g 1 4, W g 1 5, eC 0, eC 1, eC 2, eC 3, eC 4] =
              cpuVertexVals u := by
            unfold cpuVertexVals; dsimp only [u]; rw [gl_toNat_ofNat_self, gl_toNat_ofNat_self]
          have hvV : [W g 1 11, W g 1 6, W g 1 7, W g 1 8, W g 1 9, W g 1 10, eN 0, eN 1, eN 2, eN 3, eN 4] =
              cpuVertexVals v := by
            unfold cpuVertexVals; dsimp only [v]; rw [gl_toNat_ofNat_self, gl_toNat_ofNat_self]
          have huIff : cpuVertexVals u = cpuVertexVals x ↔ u = x :=
            ⟨cpuVertexVals_inj (Goldilocks.toNat_lt_order _) (Goldilocks.toNat_lt_order _) hlt.1 hlt.2,
             fun h => h ▸ rfl⟩
          have hvIff : cpuVertexVals v = cpuVertexVals x ↔ v = x :=
            ⟨cpuVertexVals_inj (Goldilocks.toNat_lt_order _) (Goldilocks.toNat_lt_order _) hlt.1 hlt.2,
             fun h => h ▸ rfl⟩
          unfold cpuSharedBusItems glNetFlowInt
          rw [huV, hvV]
          simp only [List.filter_cons, List.filter_nil,
            show tagRom ≠ tagCpuExec by decide, show tagXor ≠ tagCpuExec by decide,
            false_and, decide_false, Bool.false_eq_true, ↓reduceIte, true_and, huIff, hvIff]
          by_cases cu : u = x <;> by_cases cv : v = x <;> simp [cu, cv, glSignInt_one, glSignInt_neg_one]
        unfold coreRowBusItems coreCpuEdge; dsimp only
        cases hmd : coreRowModeOf (W g)
        · exact hother (fun _ hi => glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hi)
        · exact hshared _ _
        · unfold cpuMemExtBusItems; rw [glNetFlowInt_append, hshared]
          rw [hother (fun it hi => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)), add_zero]
          rfl
        · unfold cpuIoBusItems; rw [glNetFlowInt_append, hshared]
          rw [hother (fun it hi => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)), add_zero]
          rfl
        · exact hother (fun _ hi => glBusInTags_ne (sRomBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (sMemBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (dPackBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (dChainBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (dPubBusItems_inTags _) (by decide) hi)
      have hsum : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.map fun g => glNetFlowInt (coreRowBusItems W g) tagCpuExec (cpuVertexVals x)).sum =
          -edgeNetFlow ((l.filterMap (coreCpuEdge W)).map fun e => (e.1, e.2.1)) x := by
        intro l; induction l with
        | nil => simp [edgeNetFlow]
        | cons g tl ih =>
          simp only [List.map_cons, List.sum_cons, List.filterMap_cons, hrow g, ih]
          cases hce : coreCpuEdge W g with
          | none => simp
          | some e =>
            rcases e with ⟨u, v, w⟩
            simp only [List.map_cons, edgeNetFlow, List.filter_cons]
            by_cases cu : u = x <;> by_cases cv : v = x <;> simp [cu, cv] <;> omega
      rw [hsum, hpub] at h0
      dsimp only [edges, cpuRows]; omega
    · -- `x.step ≥ Goldilocks.order ∨ x.pc ≥ Goldilocks.order`: no edge touches `x`, `x ≠ init`, `x ≠ halt`!
      have hni : x ≠ CpuExecVertex.init := fun h => hlt ⟨by rw [h]; unfold Goldilocks.order; decide,
        by rw [h]; unfold Goldilocks.order; decide⟩
      have hnh : x ≠ CpuExecVertex.halt := fun h => hlt ⟨by rw [h]; unfold CpuExecVertex.halt Goldilocks.order; decide,
        by rw [h]; unfold CpuExecVertex.halt pcHaltSentinel Goldilocks.order; decide⟩
      simp only [hni, hnh, ↓reduceIte, sub_self]
      have hf1 : (edges.filter fun e => decide (e.1 = x)) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; simp only [decide_eq_true_eq]
        rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hmem, rfl⟩
        rcases List.mem_filterMap.mp hmem with ⟨g, _, hce⟩
        have hl := coreCpuEdge_lt hce
        intro hux; exact hlt ⟨hux ▸ hl.1, hux ▸ hl.2.1⟩
      have hf2 : (edges.filter fun e => decide (e.2 = x)) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; simp only [decide_eq_true_eq]
        rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hmem, rfl⟩
        rcases List.mem_filterMap.mp hmem with ⟨g, _, hce⟩
        have hl := coreCpuEdge_lt hce
        intro hvx; exact hlt ⟨hvx ▸ hl.2.2.1, hvx ▸ hl.2.2.2.1⟩
      unfold edgeNetFlow; rw [hf1, hf2]; rfl
  have hneIH : CpuExecVertex.init ≠ CpuExecVertex.halt := fun h => by
    have := congrArg CpuExecVertex.pc h
    dsimp [CpuExecVertex.init, CpuExecVertex.halt, pcHaltSentinel] at this; omega
  refine ⟨by simpa [hneIH] using hMain CpuExecVertex.init,
    by simpa [hneIH.symm] using hMain CpuExecVertex.halt,
    fun x h1 h2 => by simpa [h1, h2] using hMain x⟩

/-- `TAG_MEM_INIT` + `s_Mem` unique chain `0 → cfg.memSize` on `CoreAirBusCtx`. -/
private theorem core_sMem_unique_chain {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : CoreProgramConfig} {innerVk claim : Digest64}
    (C : CoreAirBusCtx m W (hop3SignedPubEntries cfg innerVk claim))
    (hValid : cfg.isValid = true) :
    (∀ g : Fin (2 ^ (m - 2)), coreRowModeOf (W g) = .sMem →
      (W g 0 0).toNat < 65536 ∧ (W g 0 3).toNat < 2 ^ 24) ∧
    (∀ a : ℕ,
      ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (coreRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a)).length =
      if a < cfg.memSize then 1 else 0) := by
  have hMemPos : 0 < cfg.memSize := by
    unfold CoreProgramConfig.isValid at hValid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid; omega
  have hMemLe : cfg.memSize ≤ 65536 := by
    unfold CoreProgramConfig.isValid at hValid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid; exact hValid.2
  have hFields : ∀ g : Fin (2 ^ (m - 2)), coreRowModeOf (W g) = .sMem →
      (W g 0 0).toNat < 65536 ∧ (W g 0 3).toNat < 2 ^ 24 := fun g hg => by
    have hx : ∀ col : Fin 20, col = 1 ∨ col = 2 ∨ col = 4 ∨ col = 5 ∨ col = 6 → (W g 0 col).toNat < 256 := fun col hc => by
      have hm : (1, tagXor, [W g 0 col, 0, W g 0 col]) ∈ coreTraceBusItems W :=
        List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
          unfold coreRowBusItems; dsimp only; rw [hg]; unfold sMemBusItems
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp⟩
      exact (C.hXorSound hm).1
    have hsm := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hg
    have hs := sMemResidualsWith_sound (W g) hsm (C.hSMemRes g)
      (W g 0 1).toNat (W g 0 2).toNat (W g 0 4).toNat (W g 0 5).toNat (W g 0 6).toNat
      (hx 1 (Or.inl rfl)) (hx 2 (Or.inr (Or.inl rfl))) (hx 4 (Or.inr (Or.inr (Or.inl rfl))))
      (hx 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (hx 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      (gl_toNat_ofNat_self _).symm (gl_toNat_ofNat_self _).symm (gl_toNat_ofNat_self _).symm
      (gl_toNat_ofNat_self _).symm (gl_toNat_ofNat_self _).symm
    rw [hs.2.2.1, hs.2.2.2,
        gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega),
        gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
    exact ⟨hs.1, hs.2.1⟩
  refine ⟨hFields, ?_⟩
  let edges : List (ℕ × ℕ) :=
    ((List.finRange (2 ^ (m - 2))).filter fun g => decide (coreRowModeOf (W g) = .sMem)).map
      fun g => ((W g 0 0).toNat, (W g 0 0).toNat + 1)
  have hUnitMemInit : ∀ it ∈ coreTraceBusItems W ++ negSignedPubGlItems (hop3SignedPubEntries cfg innerVk claim),
      it.2.1 = tagMemInit → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := by
    intro it hit htag
    rcases List.mem_append.mp hit with hTr | hPub
    · rcases List.mem_flatMap.mp hTr with ⟨g, _, hmem⟩
      unfold coreRowBusItems at hmem; dsimp only at hmem
      cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hmem
      · exfalso; exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (sRomBusItems_inTags _) (by decide) hmem htag
      · unfold sMemBusItems at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        all_goals (exfalso; dsimp only at htag; exact absurd htag (by decide))
      · exfalso; exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (dChainBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (dPubBusItems_inTags _) (by decide) hmem htag
    · unfold negSignedPubGlItems at hPub
      rcases List.mem_map.mp hPub with ⟨e, he, rfl⟩
      rcases (hop3SignedPubEntries_isBaseField cfg innerVk claim e he).1 with h1 | hm1
      · right; right; simp [signedPubEntryToGl, h1]
      · right; left; simp [signedPubEntryToGl, hm1]
  have hFlow : ∀ v : ℕ,
      edgeNetFlow edges v =
        (if v = 0 then (1 : ℤ) else 0) - (if v = cfg.memSize then (1 : ℤ) else 0) := by
    intro v
    by_cases hv : v ≤ 65536
    · have hvOrd : v < Goldilocks.order := by unfold Goldilocks.order; omega
      have h0 := glBus_netFlowInt_eq_zero C.hwt C.hBal C.bus_length_lt tagMemInit (by decide)
        [Goldilocks.ofNat v] rfl (fun it hit ht _ => hUnitMemInit it hit ht)
      rw [glNetFlowInt_append] at h0; unfold coreTraceBusItems at h0; rw [glNetFlowInt_flatMap] at h0
      have hpub : glNetFlowInt (negSignedPubGlItems (hop3SignedPubEntries cfg innerVk claim))
          tagMemInit [Goldilocks.ofNat v] =
          (if v = 0 then (1 : ℤ) else 0) - (if v = cfg.memSize then (1 : ℤ) else 0) := by
        unfold hop3SignedPubEntries microVmBoundaryEntries
        simp only [negSignedPubGlItems, Array.toList_append, List.map_append, glNetFlowInt_append]
        have hdig0 : ∀ base d, glNetFlowInt ((digest64SignedPubEntries base d).toList.map signedPubEntryToGl)
            tagMemInit [Goldilocks.ofNat v] = 0 := fun base d => by
          rw [show (digest64SignedPubEntries base d).toList.map signedPubEntryToGl =
              negSignedPubGlItems (digest64SignedPubEntries base d) from rfl,
              glNetFlowInt_eq_zero_of_all_ne_tag]
          intro it hit; unfold negSignedPubGlItems digest64SignedPubEntries at hit
          rcases List.mem_map.mp hit with ⟨e, he, rfl⟩
          rw [Array.toList_map] at he; rcases List.mem_map.mp he with ⟨_, _, rfl⟩
          dsimp only [signedPubEntryToGl]; decide
        rw [hdig0 0 innerVk, hdig0 4 claim, hdig0 romIoBaseFixed cfg.progRomDigest64,
            zero_add, zero_add, zero_add]
        simp only [List.map_cons, List.map_nil, signedPubEntryToGl, ext5OfNat,
          GoldilocksExt5.zero, GoldilocksExt5.embed]
        unfold glNetFlowInt
        simp only [List.filter_cons, List.filter_nil,
          show tagPubIo ≠ tagMemInit by decide, show tagCpuExec ≠ tagMemInit by decide,
          show tagRomChain ≠ tagMemInit by decide,
          false_and, decide_false, Bool.false_eq_true, ↓reduceIte, true_and]
        have hI0 : [Goldilocks.zero] = [Goldilocks.ofNat v] ↔ v = 0 :=
          ⟨fun h => (gl_ofNat_inj_of_lt (a := 0) (by unfold Goldilocks.order; decide) hvOrd (List.cons.inj h).1).symm,
           fun h => by subst h; rfl⟩
        have hIM : [Goldilocks.ofNat cfg.memSize] = [Goldilocks.ofNat v] ↔ v = cfg.memSize :=
          ⟨fun h => (gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega) hvOrd (List.cons.inj h).1).symm,
           fun h => by subst h; rfl⟩
        have h1 : glSignInt (if (-1 : Goldilocks) = 1 then -1 else 1) = 1 := by decide
        simp only [hI0, hIM]
        exact gl_two_item_flow (v = 0) (v = cfg.memSize) _ _ h1 glSignInt_neg_one
      have hrow : ∀ g : Fin (2 ^ (m - 2)),
          glNetFlowInt (coreRowBusItems W g) tagMemInit [Goldilocks.ofNat v] =
          if coreRowModeOf (W g) = .sMem then
            (if (W g 0 0).toNat + 1 = v then (1 : ℤ) else 0) - (if (W g 0 0).toNat = v then (1 : ℤ) else 0)
          else 0 := fun g => by
        have hother : ∀ {l : List GlBusItem}, (∀ it ∈ l, it.2.1 ≠ tagMemInit) →
            glNetFlowInt l tagMemInit [Goldilocks.ofNat v] = 0 := fun hne => glNetFlowInt_eq_zero_of_all_ne_tag hne
        unfold coreRowBusItems; dsimp only
        cases hmd : coreRowModeOf (W g)
        · exact hother (fun _ hi => glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (cpuMemExtBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (sRomBusItems_inTags _) (by decide) hi)
        · simp only [↓reduceIte]; unfold sMemBusItems glNetFlowInt
          simp only [List.filter_cons, List.filter_nil,
            show tagMem ≠ tagMemInit by decide, show tagXor ≠ tagMemInit by decide,
            false_and, decide_false, Bool.false_eq_true, ↓reduceIte, true_and]
          have haLt := (hFields g hmd).1
          have haEq : [W g 0 0] = [Goldilocks.ofNat v] ↔ (W g 0 0).toNat = v := by
            simp only [List.cons.injEq, and_true]
            constructor
            · intro h; conv_lhs at h => rw [← gl_toNat_ofNat_self (W g 0 0)]
              exact gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega) hvOrd h
            · intro h; rw [← h, gl_toNat_ofNat_self]
          have ha1Eq : [W g 0 0 + 1] = [Goldilocks.ofNat v] ↔ (W g 0 0).toNat + 1 = v := by
            have hadd : W g 0 0 + 1 = Goldilocks.ofNat ((W g 0 0).toNat + 1) := toZMod_injective (by
              rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat,
                  gl_toZMod_eq_natCast_toNat (W g 0 0)]; push_cast; rfl)
            rw [hadd]; simp only [List.cons.injEq, and_true]
            exact ⟨gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega) hvOrd, fun h => h ▸ rfl⟩
          by_cases c1 : (W g 0 0).toNat = v <;> by_cases c2 : (W g 0 0).toNat + 1 = v <;>
            simp [haEq, ha1Eq, c1, c2, glSignInt_one, glSignInt_neg_one]
        · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (dPackBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (dChainBusItems_inTags _) (by decide) hi)
        · exact hother (fun _ hi => glBusInTags_ne (dPubBusItems_inTags _) (by decide) hi)
      have hsum : ∀ l : List (Fin (2 ^ (m - 2))),
          (l.map fun g => glNetFlowInt (coreRowBusItems W g) tagMemInit [Goldilocks.ofNat v]).sum =
          -edgeNetFlow ((l.filter fun g => decide (coreRowModeOf (W g) = .sMem)).map
            fun g => ((W g 0 0).toNat, (W g 0 0).toNat + 1)) v := by
        intro l; induction l with
        | nil => simp [edgeNetFlow]
        | cons g tl ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, hrow g, ih]
          by_cases hm : coreRowModeOf (W g) = .sMem
          · simp only [hm, decide_true, ↓reduceIte, List.map_cons, edgeNetFlow, List.filter_cons]
            by_cases c1 : (W g 0 0).toNat = v <;> by_cases c2 : (W g 0 0).toNat + 1 = v <;>
              simp [c1, c2] <;> omega
          · simp [hm]
      rw [hsum, hpub] at h0; dsimp only [edges]; omega
    · have h0 : v ≠ 0 := by omega
      have hM : v ≠ cfg.memSize := by omega
      simp only [h0, hM, ↓reduceIte, sub_self]
      have hf1 : (edges.filter fun e => decide (e.1 = v)) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; simp only [decide_eq_true_eq]
        rcases List.mem_map.mp he with ⟨g, hg, rfl⟩
        have := (hFields g (of_decide_eq_true (List.mem_filter.mp hg).2)).1; omega
      have hf2 : (edges.filter fun e => decide (e.2 = v)) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; simp only [decide_eq_true_eq]
        rcases List.mem_map.mp he with ⟨g, hg, rfl⟩
        have := (hFields g (of_decide_eq_true (List.mem_filter.mp hg).2)).1; omega
      unfold edgeNetFlow; rw [hf1, hf2]; rfl
  have huniq := dag_flow_unique_chain (edges := edges) (N := cfg.memSize) hMemPos
    (fun e he => by rcases List.mem_map.mp he with ⟨_, _, rfl⟩; rfl)
    (by simpa [hMemPos.ne] using hFlow 0)
    (by simpa [hMemPos.ne'] using hFlow cfg.memSize)
    (fun x h1 h2 => by simpa [h1, h2] using hFlow x)
  intro a
  have hmapF : ∀ l : List (Fin (2 ^ (m - 2))),
      (((l.filter fun g => decide (coreRowModeOf (W g) = .sMem)).map fun g => ((W g 0 0).toNat, (W g 0 0).toNat + 1)).filter
        fun e => decide (e.1 = a)).length =
      (l.filter fun g => decide (coreRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a)).length := by
    intro l; induction l with
    | nil => rfl
    | cons g tl ih =>
      simp only [List.filter_cons]
      by_cases hm : coreRowModeOf (W g) = .sMem
      · by_cases ha : (W g 0 0).toNat = a
        · simp [hm, ha, ih]
        · simp [hm, ha, ih]
      · simp [hm, ih]
  rw [← hmapF]
  exact huniq a

/-- Shared helper: in `offline_ram_mem_sound`, foldl over ALL accesses equals foldl over WRITES ONLY
whenever every non-write access sets `newV = oldV`! -/
theorem replay_reads_noop {V : Type*} (v0 : V) (N : ℕ)
    (hasAcc isWr : Fin N → Bool) (addr : Fin N → ℕ) (oldV newV : Fin N → V)
    (hWrSub : ∀ s : Fin N, isWr s = true → hasAcc s = true)
    (hReadKeep : ∀ s : Fin N, hasAcc s = true → isWr s = false → newV s = oldV s)
    (hOldEq : ∀ s : Fin N, hasAcc s = true →
      oldV s = (List.finRange s.val).foldl (fun acc k =>
        let sk : Fin N := ⟨k.val, lt_trans k.isLt s.isLt⟩
        if hasAcc sk && addr sk == addr s then newV sk else acc) v0) :
    ∀ (n : ℕ) (hn : n ≤ N) (a : ℕ),
      (List.finRange n).foldl (fun acc k =>
        let sk : Fin N := ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
        if hasAcc sk && addr sk == a then newV sk else acc) v0 =
      (List.finRange n).foldl (fun acc k =>
        let sk : Fin N := ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
        if isWr sk && addr sk == a then newV sk else acc) v0 := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro hn a
    have hstep : ∀ (f : Fin N → Bool),
        (List.finRange (n + 1)).foldl (fun acc k =>
          let sk : Fin N := ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
          if f sk && addr sk == a then newV sk else acc) v0 =
        let sn : Fin N := ⟨n, by omega⟩
        let prev := (List.finRange n).foldl (fun acc k =>
          let sk : Fin N := ⟨k.val, lt_of_lt_of_le k.isLt (by omega)⟩
          if f sk && addr sk == a then newV sk else acc) v0
        if f sn && addr sn == a then newV sn else prev := fun f => by
      have hmap : ∀ m : ℕ, ((List.finRange m).map Fin.val) = List.range m := fun m =>
        List.ext_getElem (by simp) fun i _ _ => by simp
      have hconv : ∀ (m : ℕ) (hm : m ≤ N),
          (List.finRange m).foldl (fun acc k =>
            let sk : Fin N := ⟨k.val, lt_of_lt_of_le k.isLt hm⟩
            if f sk && addr sk == a then newV sk else acc) v0 =
          (List.range m).foldl (fun acc k =>
            if hk : k < N then if f ⟨k, hk⟩ && addr ⟨k, hk⟩ == a then newV ⟨k, hk⟩ else acc else acc) v0 := fun m hm => by
        rw [← hmap m, List.foldl_map]
        have hgen : ∀ (l : List (Fin m)) (init : V),
            l.foldl (fun acc k =>
              let sk : Fin N := ⟨k.val, lt_of_lt_of_le k.isLt hm⟩
              if f sk && addr sk == a then newV sk else acc) init =
            l.foldl (fun acc k =>
              if hk : k.val < N then if f ⟨k.val, hk⟩ && addr ⟨k.val, hk⟩ == a then newV ⟨k.val, hk⟩ else acc else acc) init := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons k tl ihl =>
            intro init; simp only [List.foldl_cons, lt_of_lt_of_le k.isLt hm, ↓reduceDIte]; exact ihl _
        exact hgen (List.finRange m) v0
      rw [hconv (n + 1) hn, hconv n (by omega), List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [show n < N by omega, ↓reduceDIte]
    rw [hstep hasAcc, hstep isWr]
    dsimp only
    rw [ih (by omega) a]
    cases hacc : hasAcc ⟨n, by omega⟩
    · have hwr0 : isWr ⟨n, by omega⟩ = false := by
        cases hw : isWr ⟨n, by omega⟩
        · rfl
        · have := hWrSub ⟨n, by omega⟩ hw; rw [hacc] at this; cases this
      simp [hwr0]
    · cases hwr : isWr ⟨n, by omega⟩
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        by_cases ha : addr ⟨n, by omega⟩ = a
        · simp only [beq_iff_eq.mpr ha, ↓reduceIte]
          rw [hReadKeep ⟨n, by omega⟩ hacc hwr, hOldEq ⟨n, by omega⟩ hacc, ha, ih (by omega) a]
        · simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte]
      · simp

/-- Per-row `s_CPU` validation + step progression + `s_CpuIo` RPC extraction on `CoreAirBusCtx`. -/
private theorem core_cpuRow_base_and_rpc {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : CoreProgramConfig} {innerVk claim : Digest64}
    (C : CoreAirBusCtx m W (hop3SignedPubEntries cfg innerVk claim))
    (prog : Array VmInstr) (hProgOk : coreProgOk prog)
    (hCfgLen : cfg.romLen = prog.size)
    (hCfgDig : cfg.progRomDigest64 = progRomDigest64 prog)
    (hNoColl : ¬ BadCoreRomHash W prog)
    {g : Fin (2 ^ (m - 2))} {u v : CpuExecVertex} {w : MacroRow Goldilocks}
    (hce : coreCpuEdge W g = some (u, v, w)) :
    u.pc < prog.size ∧ u.step < 2 ^ 24 ∧ w = W g ∧
    (v = CpuExecVertex.halt ∨ v.step = u.step + 1) ∧
    (∀ r ∈ cpuSharedResiduals w, r = Goldilocks.zero) ∧
    (∀ r ∈ cpuAluResiduals w, r = Goldilocks.zero) ∧
    (∀ r ∈ cpuMemExtResiduals w, r = Goldilocks.zero) ∧
    (∀ r ∈ cpuIoResiduals w, r = Goldilocks.zero) ∧
    w 1 0 = Goldilocks.ofNat u.step ∧ w 1 1 = Goldilocks.ofNat u.pc ∧
    w 1 2 = u.r0 ∧ w 1 3 = u.r1 ∧ w 1 4 = u.r2 ∧ w 1 5 = u.r3 ∧
    (let ins := prog[u.pc]!
     w 1 15 = Goldilocks.ofNat ins.op ∧ w 1 16 = Goldilocks.ofNat ins.a0 ∧
     w 1 17 = Goldilocks.ofNat ins.a1 ∧ w 1 18 = Goldilocks.ofNat ins.a2 ∧
     w 1 19 = ins.imm ∧ ins.op < 256 ∧ ins.a0 < 256 ∧ ins.a1 < 256 ∧ ins.a2 < 256) ∧
    v.pc < Goldilocks.order ∧ v.step < Goldilocks.order ∧
    w 1 6 = Goldilocks.ofNat v.pc ∧
    w 1 7 = v.r0 ∧ w 1 8 = v.r1 ∧ w 1 9 = v.r2 ∧ w 1 10 = v.r3 ∧
    w 1 11 = Goldilocks.ofNat v.step ∧
    ((selCpuAlu w = 1 ∧ selCpuMemExt w = 0 ∧ selCpuIo w = 0 ∧
      u.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ ∧
      v.e = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ ∧
      (w 0 16 = 1 → prog[u.pc]!.a1 < 2 ∧ prog[u.pc]!.a2 < 2)) ∨
     (selCpuMemExt w = 1 ∧ selCpuAlu w = 0 ∧ selCpuIo w = 0 ∧
      u.e = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩ ∧
      v.e = ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩ ∧
      ((w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
        ∃ dt0 dt1 dt2 : Nat, dt0 < 256 ∧ dt1 < 256 ∧ dt2 < 256 ∧
          w 2 6 = Goldilocks.ofNat dt0 ∧ w 2 7 = Goldilocks.ofNat dt1 ∧ w 2 8 = Goldilocks.ofNat dt2)) ∨
     (selCpuIo w = 1 ∧ selCpuAlu w = 0 ∧ selCpuMemExt w = 0 ∧
      u.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ ∧
      v.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩ ∧
      (let pt := packTableOfTrace W (fun g' => C.toSharedBlake2b.isSM g' 0)
       let bt := b2TableOfTrace W
       (w 2 0 = 1 → hop3PubIoMap innerVk claim (w 1 3 + w 1 19).toNat = some (w 1 7, w 1 8, w 1 9, w 1 10)) ∧
       (w 2 1 = 1 → prog[u.pc]!.a1 < 2 ∧ (w 1 3).toNat < 2 ^ 32 ∧ (w 1 4).toNat < 2 ∧
         (prog[u.pc]!.a1 = 1 → (w 1 5).toNat < numBlake2bDomains) ∧
         bt (w 1 2).toNat =
           Blake2b.compress (if prog[u.pc]!.a1 = 1 then blake2bDomainH0 (w 1 5).toNat else bt (w 1 5).toNat)
             (packTableBlock pt (w 1 2).toNat)
             (w 1 3).toNat.toUInt64 0 (w 1 4 == Goldilocks.one)) ∧
       (w 2 2 = 1 → prog[u.pc]!.a1 < 2 ∧
         bt (w 1 2).toNat =
           (if prog[u.pc]!.a1 = 0 then Blake2bDomain.whirNode else Blake2bDomain.v7MerkleCompress).compressPair
             (bt (w 1 3).toNat) (bt (w 1 4).toNat)) ∧
       (w 2 3 = 1 → pt (w 1 2).toNat = ((w 1 3).toNat.toUInt64, (w 1 4).toNat.toUInt64)) ∧
       (w 2 4 = 1 → (w 1 2).toNat < 2 ^ 32 ∧ (w 1 3).toNat < 2 ^ 32 ∧
         (w 1 4).toNat < 2 ^ 32 ∧ (w 1 5).toNat < 2 ^ 32 ∧
         pt (w 0 0).toNat =
           ((w 1 2).toNat.toUInt64 ||| ((w 1 3).toNat.toUInt64 <<< 32),
            (w 1 4).toNat.toUInt64 ||| ((w 1 5).toNat.toUInt64 <<< 32))) ∧
       (w 2 5 = 1 →
         let d := bt (w 1 3).toNat
         pt (w 1 2).toNat = (d.w0, d.w1) ∧
         pt ((w 1 2).toNat + 1) = (d.w2, d.w3) ∧
         pt ((w 1 2).toNat + 2) = (d.w4, d.w5) ∧
         pt ((w 1 2).toNat + 3) = (d.w6, d.w7)) ∧
       (w 2 6 = 1 → prog[u.pc]!.a1 < 4 ∧
         digest64LaneLimbs (bt (w 1 2).toNat) prog[u.pc]!.a1 = (w 1 7, w 1 8, w 1 9, w 1 10)) ∧
       (w 2 7 = 1 →
         (prog[u.pc]!.a1 = 1 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 2 ^ 32) ∧
           w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 2 ^ 32)) ∨
         (prog[u.pc]!.a1 = 2 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 256) ∧
           w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 256)) ∨
         (prog[u.pc]!.a1 = 3 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 2) ∧
           w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 2)))))) := by
  have hRomPub := C.tagRom_and_pubIo_sound prog hProgOk.1 hCfgLen hCfgDig hNoColl
  have hSel0 : ∀ {x : Goldilocks}, (x = 0 ∨ x = 1) → x ≠ 1 → x = 0 := fun h hne => h.resolve_right hne
  have hmi := C.mode_iff g
  have hSelAlu01 : selCpuAlu (W g) = 0 ∨ selCpuAlu (W g) = 1 := by
    have hoh := coreSelector_oneHot (W g) (C.hGlobRes g) (C.hSubRes g)
    by_cases hmd : coreRowModeOf (W g) = .sCpuAlu
    · exact Or.inr (hmi.2.2.2.2.2.2.2.2.2.1.mpr hmd)
    · have hne : (4 : ℕ) ≠ (coreRowModeOf (W g)).idx := by revert hmd; cases coreRowModeOf (W g) <;> decide
      have h0 := hoh.2 4 (by simp) hne
      have hTC : (selTCore (mapMacroRow GoldilocksExt5.embed (W g))).toModel = glM (selTCore (W g)) := by
        change ext5ToModelHom.toFun _ = glToModelHom.toFun _; rw [ext5ToModelHom.map_selTCore, glToModelHom.map_selTCore, mapMacroRow_embed_toModel]
      change ((selTCore (mapMacroRow GoldilocksExt5.embed (W g))).mul (selTSub (mapMacroRow GoldilocksExt5.embed (W g)) 0)).toModel = 0 at h0
      rw [ext5_toModel_mul, hTC, show selTSub (mapMacroRow GoldilocksExt5.embed (W g)) 0 = GoldilocksExt5.embed (selTSub (W g) 0) from rfl,
          ext5_toModel_embed_gl, ← glM_mul] at h0
      exact Or.inl (glM_injective (h0.trans glM_zero'.symm))
  have hSelMe01 : selCpuMemExt (W g) = 0 ∨ selCpuMemExt (W g) = 1 := by
    have hoh := coreSelector_oneHot (W g) (C.hGlobRes g) (C.hSubRes g)
    by_cases hmd : coreRowModeOf (W g) = .sCpuMemExt
    · exact Or.inr (hmi.2.2.2.2.2.2.2.2.2.2.1.mpr hmd)
    · have hne : (5 : ℕ) ≠ (coreRowModeOf (W g)).idx := by revert hmd; cases coreRowModeOf (W g) <;> decide
      have h0 := hoh.2 5 (by simp) hne
      have hTC : (selTCore (mapMacroRow GoldilocksExt5.embed (W g))).toModel = glM (selTCore (W g)) := by
        change ext5ToModelHom.toFun _ = glToModelHom.toFun _; rw [ext5ToModelHom.map_selTCore, glToModelHom.map_selTCore, mapMacroRow_embed_toModel]
      change ((selTCore (mapMacroRow GoldilocksExt5.embed (W g))).mul (selTSub (mapMacroRow GoldilocksExt5.embed (W g)) 1)).toModel = 0 at h0
      rw [ext5_toModel_mul, hTC, show selTSub (mapMacroRow GoldilocksExt5.embed (W g)) 1 = GoldilocksExt5.embed (selTSub (W g) 1) from rfl,
          ext5_toModel_embed_gl, ← glM_mul] at h0
      exact Or.inl (glM_injective (h0.trans glM_zero'.symm))
  have hSelIo01 : selCpuIo (W g) = 0 ∨ selCpuIo (W g) = 1 := by
    have hoh := coreSelector_oneHot (W g) (C.hGlobRes g) (C.hSubRes g)
    by_cases hmd : coreRowModeOf (W g) = .sCpuIo
    · exact Or.inr (hmi.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd)
    · have hne : (6 : ℕ) ≠ (coreRowModeOf (W g)).idx := by revert hmd; cases coreRowModeOf (W g) <;> decide
      have h0 := hoh.2 6 (by simp) hne
      have hTC : (selTCore (mapMacroRow GoldilocksExt5.embed (W g))).toModel = glM (selTCore (W g)) := by
        change ext5ToModelHom.toFun _ = glToModelHom.toFun _; rw [ext5ToModelHom.map_selTCore, glToModelHom.map_selTCore, mapMacroRow_embed_toModel]
      change ((selTCore (mapMacroRow GoldilocksExt5.embed (W g))).mul (selTSub (mapMacroRow GoldilocksExt5.embed (W g)) 2)).toModel = 0 at h0
      rw [ext5_toModel_mul, hTC, show selTSub (mapMacroRow GoldilocksExt5.embed (W g)) 2 = GoldilocksExt5.embed (selTSub (W g) 2) from rfl,
          ext5_toModel_embed_gl, ← glM_mul] at h0
      exact Or.inl (glM_injective (h0.trans glM_zero'.symm))
  -- Helper: extract `step < 2^24` and `TAG_ROM` bindings whenever `coreRowModeOf (W g)` is one of the 3 CPU modes!
  have hCpuCommon : (coreRowModeOf (W g) = .sCpuAlu ∨ coreRowModeOf (W g) = .sCpuMemExt ∨ coreRowModeOf (W g) = .sCpuIo) →
      (W g 1 0).toNat < 2 ^ 24 ∧
      ∃ hpc : (W g 1 1).toNat < prog.size,
        W g 1 15 = Goldilocks.ofNat (prog[(W g 1 1).toNat]'hpc).op ∧
        W g 1 16 = Goldilocks.ofNat (prog[(W g 1 1).toNat]'hpc).a0 ∧
        W g 1 17 = Goldilocks.ofNat (prog[(W g 1 1).toNat]'hpc).a1 ∧
        W g 1 18 = Goldilocks.ofNat (prog[(W g 1 1).toNat]'hpc).a2 ∧
        W g 1 19 = (prog[(W g 1 1).toNat]'hpc).imm := fun hcpu => by
    have hInTr : ∀ (c : Goldilocks) (t : ℕ) (vs : List Goldilocks),
        (∀ eC eN, (c, t, vs) ∈ cpuSharedBusItems (W g) eC eN) →
        (c, t, vs) ∈ coreTraceBusItems W := fun c t vs hall =>
      List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        rcases hcpu with h | h | h
        · unfold coreRowBusItems; dsimp only; rw [h]; exact hall _ _
        · unfold coreRowBusItems; dsimp only; rw [h]; exact List.mem_append_left _ (hall _ _)
        · unfold coreRowBusItems; dsimp only; rw [h]; exact List.mem_append_left _ (hall _ _)⟩
    have hb12 : (W g 1 12).toNat < 256 :=
      (C.hXorSound (hInTr 1 tagXor [W g 1 12, 0, W g 1 12] fun _ _ => by simp [cpuSharedBusItems])).1
    have hb13 : (W g 1 13).toNat < 256 :=
      (C.hXorSound (hInTr 1 tagXor [W g 1 13, 0, W g 1 13] fun _ _ => by simp [cpuSharedBusItems])).1
    have hb14 : (W g 1 14).toNat < 256 :=
      (C.hXorSound (hInTr 1 tagXor [W g 1 14, 0, W g 1 14] fun _ _ => by simp [cpuSharedBusItems])).1
    have hSelCpu1 : selTCore (W g) * (selTSub (W g) ⟨0, by decide⟩ + selTSub (W g) ⟨1, by decide⟩ + selTSub (W g) ⟨2, by decide⟩) = 1 := by
      have hdist : selTCore (W g) * (selTSub (W g) ⟨0, by decide⟩ + selTSub (W g) ⟨1, by decide⟩ + selTSub (W g) ⟨2, by decide⟩) =
          selCpuAlu (W g) + selCpuMemExt (W g) + selCpuIo (W g) := toZMod_injective (by
        unfold selCpuAlu selCpuMemExt selCpuIo
        simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_mul]; ring)
      rw [hdist]
      rcases hcpu with h | h | h
      · have h1 := hmi.2.2.2.2.2.2.2.2.2.1.mpr h
        have h2 := hSel0 hSelMe01 (fun hc => by have := hmi.2.2.2.2.2.2.2.2.2.2.1.mp hc; rw [h] at this; cases this)
        have h3 := hSel0 hSelIo01 (fun hc => by have := hmi.2.2.2.2.2.2.2.2.2.2.2.1.mp hc; rw [h] at this; cases this)
        rw [h1, h2, h3]; decide
      · have h1 := hSel0 hSelAlu01 (fun hc => by have := hmi.2.2.2.2.2.2.2.2.2.1.mp hc; rw [h] at this; cases this)
        have h2 := hmi.2.2.2.2.2.2.2.2.2.2.1.mpr h
        have h3 := hSel0 hSelIo01 (fun hc => by have := hmi.2.2.2.2.2.2.2.2.2.2.2.1.mp hc; rw [h] at this; cases this)
        rw [h1, h2, h3]; decide
      · have h1 := hSel0 hSelAlu01 (fun hc => by have := hmi.2.2.2.2.2.2.2.2.2.1.mp hc; rw [h] at this; cases this)
        have h2 := hSel0 hSelMe01 (fun hc => by have := hmi.2.2.2.2.2.2.2.2.2.2.1.mp hc; rw [h] at this; cases this)
        have h3 := hmi.2.2.2.2.2.2.2.2.2.2.2.1.mpr h
        rw [h1, h2, h3]; decide
    have hStRes : selTCore (W g) * (selTSub (W g) ⟨0, by decide⟩ + selTSub (W g) ⟨1, by decide⟩ + selTSub (W g) ⟨2, by decide⟩) *
        (W g 1 0 - (W g 1 12 + fieldOfNat 256 * W g 1 13 + fieldOfNat 65536 * W g 1 14)) = Goldilocks.zero :=
      C.hCpuSharedRes g _ (by unfold cpuSharedResiduals; exact List.mem_cons_self)
    have hStEq : W g 1 0 = Goldilocks.ofNat ((W g 1 12).toNat + 256 * (W g 1 13).toNat + 65536 * (W g 1 14).toNat) := by
      have hs := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hSelCpu1 hStRes)
      apply toZMod_injective
      rw [hs, Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul,
          toZMod_fieldOfNat, toZMod_fieldOfNat, toZMod_ofNat,
          gl_toZMod_eq_natCast_toNat (W g 1 12), gl_toZMod_eq_natCast_toNat (W g 1 13), gl_toZMod_eq_natCast_toNat (W g 1 14)]
      push_cast; ring
    have hStLt : (W g 1 0).toNat < 2 ^ 24 := by
      rw [hStEq, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]; omega
    have hRom := hRomPub.2 (hInTr 1 tagRom [W g 1 1, W g 1 15, W g 1 16, W g 1 17, W g 1 18, W g 1 19]
      fun _ _ => by simp [cpuSharedBusItems])
    exact ⟨hStLt, hRom⟩
  unfold coreCpuEdge at hce; dsimp only at hce
  cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hce <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hce
  · -- `.sCpuAlu`
    rcases hce with ⟨rfl, rfl, rfl⟩
    obtain ⟨hStLt, hpcLt, hop, ha0, ha1, ha2, himm⟩ := hCpuCommon (Or.inl hmd)
    have hAlu1 := hmi.2.2.2.2.2.2.2.2.2.1.mpr hmd
    have hMe0 := hSel0 hSelMe01 (fun hc => by have := hmi.2.2.2.2.2.2.2.2.2.2.1.mp hc; rw [hmd] at this; cases this)
    have hIo0 := hSel0 hSelIo01 (fun hc => by have := hmi.2.2.2.2.2.2.2.2.2.2.2.1.mp hc; rw [hmd] at this; cases this)
    have hInsWf := hProgOk.1.2.2.2 (W g 1 1).toNat hpcLt
    have hget! : prog[(W g 1 1).toNat]! = prog[(W g 1 1).toNat]'hpcLt := getElem!_pos prog _ hpcLt
    have hAluOhBool : ∀ k : Fin 10, W g 0 ⟨10 + k.val, by omega⟩ = 0 ∨ W g 0 ⟨10 + k.val, by omega⟩ = 1 := fun k => by
      have hr : selCpuAlu (W g) * W g 0 ⟨10 + k.val, by omega⟩ * (W g 0 ⟨10 + k.val, by omega⟩ - 1) = Goldilocks.zero :=
        C.hCpuAluRes g _ (by
          unfold cpuAluResiduals
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))))))))))
      exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hAlu1 (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
    have hAluSum1 : W g 0 10 + W g 0 11 + W g 0 12 + W g 0 13 + W g 0 14 +
        W g 0 15 + W g 0 16 + W g 0 17 + W g 0 18 + W g 0 19 = 1 :=
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hAlu1 (C.hCpuAluRes g _ (by
        unfold cpuAluResiduals; simp [List.mem_append])))
    have hStepProg : (CpuExecVertex.mk (W g 1 11).toNat (W g 1 6).toNat (W g 1 7) (W g 1 8)
        (W g 1 9) (W g 1 10) ⟨W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9⟩) =
        CpuExecVertex.halt ∨ (W g 1 11).toNat = (W g 1 0).toNat + 1 := by
      have h9B : W g 0 19 = 0 ∨ W g 0 19 = 1 := hAluOhBool ⟨9, by decide⟩
      rcases h9B with h90 | h91
      · right
        have hr : selCpuAlu (W g) * ((1 : Goldilocks) - W g 0 19) * (W g 1 11 - (W g 1 0 + 1)) = Goldilocks.zero :=
          C.hCpuAluRes g _ (by unfold cpuAluResiduals; simp [List.mem_append])
        have h1m0 : (1 : Goldilocks) - W g 0 19 = 1 := by rw [h90]; decide
        have heq := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h1m0 (gl_mul_eq_zero_of_one hAlu1 (toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))))
        have h11 : W g 1 11 = Goldilocks.ofNat ((W g 1 0).toNat + 1) := toZMod_injective (by
          rw [heq, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat,
              gl_toZMod_eq_natCast_toNat (W g 1 0)]; push_cast; rfl)
        rw [h11, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
      · left
        have hPcH : W g 1 6 = fieldOfNat pcHaltSentinel := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one h91 (gl_mul_eq_zero_of_one hAlu1 (toZMod_injective (by
          have hr : selCpuAlu (W g) * W g 0 19 * (W g 1 6 - fieldOfNat pcHaltSentinel) = Goldilocks.zero :=
            C.hCpuAluRes g _ (by unfold cpuAluResiduals; simp [List.mem_append])
          have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))))
        have hStH : W g 1 11 = 0 := gl_mul_eq_zero_of_one h91 (gl_mul_eq_zero_of_one hAlu1 (toZMod_injective (by
          have hr : selCpuAlu (W g) * W g 0 19 * W g 1 11 = Goldilocks.zero :=
            C.hCpuAluRes g _ (by unfold cpuAluResiduals; simp [List.mem_append])
          have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
        have hRH : ∀ k : Fin 4, W g 1 ⟨7 + k.val, by omega⟩ = 0 := fun k =>
          gl_mul_eq_zero_of_one h91 (gl_mul_eq_zero_of_one hAlu1 (toZMod_injective (by
            have hr : selCpuAlu (W g) * W g 0 19 * W g 1 ⟨7 + k.val, by omega⟩ = Goldilocks.zero :=
              C.hCpuAluRes g _ (by
                unfold cpuAluResiduals
                exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)))
            have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
        have hEH : ∀ k : Fin 5, W g 0 ⟨5 + k.val, by omega⟩ = 0 := fun k =>
          gl_mul_eq_zero_of_one h91 (gl_mul_eq_zero_of_one hAlu1 (toZMod_injective (by
            have hr : selCpuAlu (W g) * W g 0 19 * W g 0 ⟨5 + k.val, by omega⟩ = Goldilocks.zero :=
              C.hCpuAluRes g _ (by
                unfold cpuAluResiduals
                exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
            have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
        have hPcNat : (W g 1 6).toNat = pcHaltSentinel := by
          rw [hPcH, gl_toNat_eq_toZMod_val, toZMod_fieldOfNat, ZMod.val_natCast_of_lt (by unfold pcHaltSentinel Goldilocks.order; decide)]
        have hStNat : (W g 1 11).toNat = 0 := by rw [hStH]; rfl
        have hr0 : W g 1 7 = 0 := hRH 0; have hr1 : W g 1 8 = 0 := hRH 1
        have hr2 : W g 1 9 = 0 := hRH 2; have hr3 : W g 1 10 = 0 := hRH 3
        have he0 : W g 0 5 = 0 := hEH 0; have he1 : W g 0 6 = 0 := hEH 1
        have he2 : W g 0 7 = 0 := hEH 2; have he3 : W g 0 8 = 0 := hEH 3; have he4 : W g 0 9 = 0 := hEH 4
        rw [hStNat, hPcNat, hr0, hr1, hr2, hr3, he0, he1, he2, he3, he4]; rfl
    have hJmp : W g 0 16 = 1 → prog[(W g 1 1).toNat]!.a1 < 2 ∧ prog[(W g 1 1).toNat]!.a2 < 2 := fun h16 => by
      have hother0 : ∀ k : Fin 10, k.val ≠ 6 → W g 0 ⟨10 + k.val, by omega⟩ = 0 := fun k hne => by
        by_contra hnz
        have hk1 : W g 0 ⟨10 + k.val, by omega⟩ = 1 := (hAluOhBool k).resolve_left hnz
        have h01 : ∀ j : Fin 10, (W g 0 ⟨10 + j.val, by omega⟩).toNat ≤ 1 := fun j => by
          rcases hAluOhBool j with h | h <;> (rw [h]; decide)
        have hsumZ := congrArg Goldilocks.toZMod hAluSum1
        simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_one] at hsumZ
        simp only [gl_toZMod_eq_natCast_toNat] at hsumZ
        have hsumN : (W g 0 10).toNat + (W g 0 11).toNat + (W g 0 12).toNat + (W g 0 13).toNat +
            (W g 0 14).toNat + (W g 0 15).toNat + (W g 0 16).toNat + (W g 0 17).toNat +
            (W g 0 18).toNat + (W g 0 19).toNat = 1 := by
          have h10 : ∀ j : Fin 10, (W g 0 ⟨10 + j.val, by omega⟩).toNat ≤ 1 := h01
          have hltO : (W g 0 10).toNat + (W g 0 11).toNat + (W g 0 12).toNat + (W g 0 13).toNat +
              (W g 0 14).toNat + (W g 0 15).toNat + (W g 0 16).toNat + (W g 0 17).toNat +
              (W g 0 18).toNat + (W g 0 19).toNat < Goldilocks.order := by
            have u0 : (W g 0 10).toNat ≤ 1 := h10 0; have u1 : (W g 0 11).toNat ≤ 1 := h10 1
            have u2 : (W g 0 12).toNat ≤ 1 := h10 2; have u3 : (W g 0 13).toNat ≤ 1 := h10 3
            have u4 : (W g 0 14).toNat ≤ 1 := h10 4; have u5 : (W g 0 15).toNat ≤ 1 := h10 5
            have u6 : (W g 0 16).toNat ≤ 1 := h10 6; have u7 : (W g 0 17).toNat ≤ 1 := h10 7
            have u8 : (W g 0 18).toNat ≤ 1 := h10 8; have u9 : (W g 0 19).toNat ≤ 1 := h10 9
            unfold Goldilocks.order; omega
          have hcast : (((W g 0 10).toNat + (W g 0 11).toNat + (W g 0 12).toNat + (W g 0 13).toNat +
              (W g 0 14).toNat + (W g 0 15).toNat + (W g 0 16).toNat + (W g 0 17).toNat +
              (W g 0 18).toNat + (W g 0 19).toNat : ℕ) : GoldilocksField) = ((1 : ℕ) : GoldilocksField) := by
            simp only [Nat.cast_add, Nat.cast_one]; exact hsumZ
          have hval := congrArg ZMod.val hcast
          rw [ZMod.val_natCast_of_lt hltO, ZMod.val_natCast_of_lt (by unfold Goldilocks.order; decide)] at hval
          exact hval
        have h16N : (W g 0 16).toNat = 1 := by rw [h16]; rfl
        have hkN : (W g 0 ⟨10 + k.val, by omega⟩).toNat = 1 := by rw [hk1]; rfl
        rcases k with ⟨kv, hkv⟩
        interval_cases kv
        · change (W g 0 10).toNat = 1 at hkN; omega
        · change (W g 0 11).toNat = 1 at hkN; omega
        · change (W g 0 12).toNat = 1 at hkN; omega
        · change (W g 0 13).toNat = 1 at hkN; omega
        · change (W g 0 14).toNat = 1 at hkN; omega
        · change (W g 0 15).toNat = 1 at hkN; omega
        · exact absurd rfl hne
        · change (W g 0 17).toNat = 1 at hkN; omega
        · change (W g 0 18).toNat = 1 at hkN; omega
        · change (W g 0 19).toNat = 1 at hkN; omega
      have hopEq6 : W g 1 15 = Goldilocks.ofNat 6 := by
        have hr : selCpuAlu (W g) * (W g 1 15 - (W g 0 11 + fieldOfNat 2 * W g 0 12 + fieldOfNat 3 * W g 0 13 +
            fieldOfNat 4 * W g 0 14 + fieldOfNat 5 * W g 0 15 + fieldOfNat 6 * W g 0 16 +
            fieldOfNat 7 * W g 0 17 + fieldOfNat 8 * W g 0 18 + fieldOfNat 9 * W g 0 19)) = Goldilocks.zero :=
          C.hCpuAluRes g _ (by unfold cpuAluResiduals; simp [List.mem_append])
        have heq := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hAlu1 hr)
        have hz1 : W g 0 11 = 0 := hother0 1 (by decide)
        have hz2 : W g 0 12 = 0 := hother0 2 (by decide)
        have hz3 : W g 0 13 = 0 := hother0 3 (by decide)
        have hz4 : W g 0 14 = 0 := hother0 4 (by decide)
        have hz5 : W g 0 15 = 0 := hother0 5 (by decide)
        have hz7 : W g 0 17 = 0 := hother0 7 (by decide)
        have hz8 : W g 0 18 = 0 := hother0 8 (by decide)
        have hz9 : W g 0 19 = 0 := hother0 9 (by decide)
        rw [heq, hz1, hz2, hz3, hz4, hz5, h16, hz7, hz8, hz9]
        apply toZMod_injective
        simp [Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_zero,
          Goldilocks.toZMod_one, toZMod_fieldOfNat, toZMod_ofNat]
      have hop6 : (prog[(W g 1 1).toNat]'hpcLt).op = 6 :=
        gl_ofNat_inj_of_lt (by have := hInsWf.1; unfold Goldilocks.order; omega)
          (by unfold Goldilocks.order; decide) (hop.symm.trans hopEq6)
      rw [hget!]; exact hProgOk.2.1 _ hpcLt hop6
    refine ⟨hpcLt, hStLt, rfl, hStepProg, C.hCpuSharedRes g, C.hCpuAluRes g, C.hCpuMemExtRes g, C.hCpuIoRes g,
      (gl_toNat_ofNat_self _).symm, (gl_toNat_ofNat_self _).symm, rfl, rfl, rfl, rfl,
      ⟨by rw [hget!]; exact hop, by rw [hget!]; exact ha0, by rw [hget!]; exact ha1,
       by rw [hget!]; exact ha2, by rw [hget!]; exact himm,
       by rw [hget!]; exact hInsWf.1, by rw [hget!]; exact hInsWf.2.1,
       by rw [hget!]; exact hInsWf.2.2.1, by rw [hget!]; exact hInsWf.2.2.2⟩,
      Goldilocks.toNat_lt_order _, Goldilocks.toNat_lt_order _,
      (gl_toNat_ofNat_self _).symm, rfl, rfl, rfl, rfl, (gl_toNat_ofNat_self _).symm,
      Or.inl ⟨hAlu1, hMe0, hIo0, rfl, rfl, hJmp⟩⟩
  · -- `.sCpuMemExt`
    rcases hce with ⟨rfl, rfl, rfl⟩
    obtain ⟨hStLt, hpcLt, hop, ha0, ha1, ha2, himm⟩ := hCpuCommon (Or.inr (Or.inl hmd))
    have hMe1 := hmi.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
    have hAlu0 := hSel0 hSelAlu01 (fun hc => by have := hmi.2.2.2.2.2.2.2.2.2.1.mp hc; rw [hmd] at this; cases this)
    have hIo0 := hSel0 hSelIo01 (fun hc => by have := hmi.2.2.2.2.2.2.2.2.2.2.2.1.mp hc; rw [hmd] at this; cases this)
    have hInsWf := hProgOk.1.2.2.2 (W g 1 1).toNat hpcLt
    have hget! : prog[(W g 1 1).toNat]! = prog[(W g 1 1).toNat]'hpcLt := getElem!_pos prog _ hpcLt
    have hStepInc : (W g 1 11).toNat = (W g 1 0).toNat + 1 := by
      have hr : selCpuMemExt (W g) * (W g 1 11 - (W g 1 0 + 1)) = Goldilocks.zero :=
        C.hCpuMemExtRes g _ (by unfold cpuMemExtResiduals; simp [List.mem_append])
      have heq := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hMe1 hr)
      have h11 : W g 1 11 = Goldilocks.ofNat ((W g 1 0).toNat + 1) := toZMod_injective (by
        rw [heq, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat,
            gl_toZMod_eq_natCast_toNat (W g 1 0)]; push_cast; rfl)
      rw [h11, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
    have hDt : (W g 2 9 + W g 2 10 + W g 2 11 + W g 2 12 + W g 2 13 = 1) →
        ∃ dt0 dt1 dt2 : Nat, dt0 < 256 ∧ dt1 < 256 ∧ dt2 < 256 ∧
          W g 2 6 = Goldilocks.ofNat dt0 ∧ W g 2 7 = Goldilocks.ofNat dt1 ∧ W g 2 8 = Goldilocks.ofNat dt2 := fun hEn => by
      have hEnAssoc : W g 2 9 + W g 2 10 + W g 2 11 + (W g 2 12 + W g 2 13) = 1 := by
        rw [← hEn]; apply toZMod_injective; simp only [Goldilocks.toZMod_add]; ring
      have hxb : ∀ col : Fin 20, col = 6 ∨ col = 7 ∨ col = 8 → (W g 2 col).toNat < 256 := fun col hc => by
        have hm : (1, tagXor, [W g 2 col, 0, W g 2 col]) ∈ coreTraceBusItems W :=
          List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
            unfold coreRowBusItems; dsimp only; rw [hmd]; unfold cpuMemExtBusItems
            refine List.mem_append_right _ ?_
            have hEn' : W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
                W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
                (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩) = 1 := hEnAssoc
            dsimp only; rw [hEn']
            rcases hc with rfl | rfl | rfl <;> simp⟩
        exact (C.hXorSound hm).1
      exact ⟨(W g 2 6).toNat, (W g 2 7).toNat, (W g 2 8).toNat,
        hxb 6 (Or.inl rfl), hxb 7 (Or.inr (Or.inl rfl)), hxb 8 (Or.inr (Or.inr rfl)),
        (gl_toNat_ofNat_self _).symm, (gl_toNat_ofNat_self _).symm, (gl_toNat_ofNat_self _).symm⟩
    refine ⟨hpcLt, hStLt, rfl, Or.inr hStepInc, C.hCpuSharedRes g, C.hCpuAluRes g, C.hCpuMemExtRes g, C.hCpuIoRes g,
      (gl_toNat_ofNat_self _).symm, (gl_toNat_ofNat_self _).symm, rfl, rfl, rfl, rfl,
      ⟨by rw [hget!]; exact hop, by rw [hget!]; exact ha0, by rw [hget!]; exact ha1,
       by rw [hget!]; exact ha2, by rw [hget!]; exact himm,
       by rw [hget!]; exact hInsWf.1, by rw [hget!]; exact hInsWf.2.1,
       by rw [hget!]; exact hInsWf.2.2.1, by rw [hget!]; exact hInsWf.2.2.2⟩,
      Goldilocks.toNat_lt_order _, Goldilocks.toNat_lt_order _,
      (gl_toNat_ofNat_self _).symm, rfl, rfl, rfl, rfl, (gl_toNat_ofNat_self _).symm,
      Or.inr (Or.inl ⟨hMe1, hAlu0, hIo0, rfl, rfl, hDt⟩)⟩
  · -- `.sCpuIo`
    rcases hce with ⟨rfl, rfl, rfl⟩
    obtain ⟨hStLt, hpcLt, hop, ha0, ha1, ha2, himm⟩ := hCpuCommon (Or.inr (Or.inr hmd))
    have hIo1 := hmi.2.2.2.2.2.2.2.2.2.2.2.1.mpr hmd
    have hAlu0 := hSel0 hSelAlu01 (fun hc => by have := hmi.2.2.2.2.2.2.2.2.2.1.mp hc; rw [hmd] at this; cases this)
    have hMe0 := hSel0 hSelMe01 (fun hc => by have := hmi.2.2.2.2.2.2.2.2.2.2.1.mp hc; rw [hmd] at this; cases this)
    have hInsWf := hProgOk.1.2.2.2 (W g 1 1).toNat hpcLt
    have hget! : prog[(W g 1 1).toNat]! = prog[(W g 1 1).toNat]'hpcLt := getElem!_pos prog _ hpcLt
    have hStepInc : (W g 1 11).toNat = (W g 1 0).toNat + 1 := by
      have hr : selCpuIo (W g) * (W g 1 11 - (W g 1 0 + 1)) = Goldilocks.zero :=
        C.hCpuIoRes g _ (by unfold cpuIoResiduals; simp [List.mem_append])
      have heq := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hIo1 hr)
      have h11 : W g 1 11 = Goldilocks.ofNat ((W g 1 0).toNat + 1) := toZMod_injective (by
        rw [heq, Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat,
            gl_toZMod_eq_natCast_toNat (W g 1 0)]; push_cast; rfl)
      rw [h11, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
    have ha1Nat : (W g 1 17).toNat = prog[(W g 1 1).toNat]!.a1 := by
      rw [hget!, ha1, gl_ofNat_toNat_eq_of_lt (by have := hInsWf.2.2.1; unfold Goldilocks.order; omega)]
    let S := C.toSharedCoproc
    have hIoItem : ∀ it ∈ [(W g 2 0, tagPubIo, [W g 1 3 + W g 1 19, W g 1 7, W g 1 8, W g 1 9, W g 1 10]),
        (W g 2 1, tagB2Call, [W g 1 0, W g 1 2, W g 1 3, W g 1 4, W g 1 17, W g 1 5]),
        (W g 2 2, tagB2MerkleCall, [W g 1 0, W g 1 2, W g 1 3, W g 1 4, W g 1 17]),
        (W g 2 3, tagPackCall, [W g 1 0, 0, W g 1 3, W g 1 4, W g 1 2, 0, 0]),
        (W g 2 4, tagPackCall, [W g 1 0, Goldilocks.ofNat 4, W g 1 2, W g 1 3, W g 1 4, W g 1 5, W g 0 0]),
        (W g 2 5, tagPackCall, [W g 1 0, Goldilocks.ofNat 5, W g 1 2, W g 1 3, 0, 0, 0]),
        (W g 2 6, tagB2Out, [W g 1 2, W g 1 17, W g 1 7, W g 1 8, W g 1 9, W g 1 10]),
        (W g 2 7, tagPackCall, [W g 1 0, W g 1 17, W g 1 2, 0, W g 1 7, W g 1 8, 0])],
        it ∈ coreTraceBusItems W := fun it hit =>
      List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        unfold coreRowBusItems; dsimp only; rw [hmd]; exact List.mem_append_right _ hit⟩
    refine ⟨hpcLt, hStLt, rfl, Or.inr hStepInc, C.hCpuSharedRes g, C.hCpuAluRes g, C.hCpuMemExtRes g, C.hCpuIoRes g,
      (gl_toNat_ofNat_self _).symm, (gl_toNat_ofNat_self _).symm, rfl, rfl, rfl, rfl,
      ⟨by rw [hget!]; exact hop, by rw [hget!]; exact ha0, by rw [hget!]; exact ha1,
       by rw [hget!]; exact ha2, by rw [hget!]; exact himm,
       by rw [hget!]; exact hInsWf.1, by rw [hget!]; exact hInsWf.2.1,
       by rw [hget!]; exact hInsWf.2.2.1, by rw [hget!]; exact hInsWf.2.2.2⟩,
      Goldilocks.toNat_lt_order _, Goldilocks.toNat_lt_order _,
      (gl_toNat_ofNat_self _).symm, rfl, rfl, rfl, rfl, (gl_toNat_ofNat_self _).symm,
      Or.inr (Or.inr ⟨hIo1, hAlu0, hMe0, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)⟩
    · intro h0
      exact hRomPub.1 g hmd _ _ _ _ _ (by
        unfold coreRowBusItems; dsimp only; rw [hmd]; unfold cpuIoBusItems
        rw [← h0]; exact List.mem_append_right _ List.mem_cons_self)
    · intro h1
      have hbc := S.tagB2Call_sound (by
        have hm := hIoItem (W g 2 1, tagB2Call, [W g 1 0, W g 1 2, W g 1 3, W g 1 4, W g 1 17, W g 1 5]) (by simp)
        rw [h1] at hm; exact hm)
      rw [ha1Nat] at hbc; exact hbc
    · intro h2
      have hmc := C.tagB2MerkleCall_sound (by
        have hm := hIoItem (W g 2 2, tagB2MerkleCall, [W g 1 0, W g 1 2, W g 1 3, W g 1 4, W g 1 17]) (by simp)
        rw [h2] at hm; exact hm)
      rw [ha1Nat] at hmc; exact hmc
    · intro h3
      have hpc := S.tagPackCall_sound (by
        have hm := hIoItem (W g 2 3, tagPackCall, [W g 1 0, 0, W g 1 3, W g 1 4, W g 1 2, 0, 0]) (by simp)
        rw [h3] at hm; exact hm)
      rcases hpc with ⟨_, _, _, _, _, hEq⟩ | ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨hM, _⟩
      · exact hEq
      all_goals exact absurd hM (by decide)
    · intro h4
      have hpc := S.tagPackCall_sound (by
        have hm := hIoItem (W g 2 4, tagPackCall, [W g 1 0, Goldilocks.ofNat 4, W g 1 2, W g 1 3, W g 1 4, W g 1 5, W g 0 0]) (by simp)
        rw [h4] at hm; exact hm)
      rcases hpc with ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨_, h0, h1, h2, h3, _, hEq⟩ | ⟨hM, _⟩
      · exact absurd hM (by decide)
      · exact absurd hM (by decide)
      · exact absurd hM (by decide)
      · exact absurd hM (by decide)
      · exact ⟨h0, h1, h2, h3, hEq⟩
      · exact absurd hM (by decide)
    · intro h5
      have hpc := S.tagPackCall_sound (by
        have hm := hIoItem (W g 2 5, tagPackCall, [W g 1 0, Goldilocks.ofNat 5, W g 1 2, W g 1 3, 0, 0, 0]) (by simp)
        rw [h5] at hm; exact hm)
      rcases hpc with ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨_, _, _, _, _, hEq⟩
      · exact absurd hM (by decide)
      · exact absurd hM (by decide)
      · exact absurd hM (by decide)
      · exact absurd hM (by decide)
      · exact absurd hM (by decide)
      · exact hEq
    · intro h6
      have hbo := C.toSharedBlake2b.tagB2Out_sound (by
        have hm := hIoItem (W g 2 6, tagB2Out, [W g 1 2, W g 1 17, W g 1 7, W g 1 8, W g 1 9, W g 1 10]) (by simp)
        rw [h6] at hm; exact hm)
      rw [ha1Nat] at hbo; exact ⟨hbo.1, hbo.2.2.2.2.2.2.2⟩
    · intro h7
      have hpc := S.tagPackCall_sound (by
        have hm := hIoItem (W g 2 7, tagPackCall, [W g 1 0, W g 1 17, W g 1 2, 0, W g 1 7, W g 1 8, 0]) (by simp)
        rw [h7] at hm; exact hm)
      have ha1Eq : ∀ k : ℕ, k < 6 → W g 1 17 = Goldilocks.ofNat k → prog[(W g 1 1).toNat]!.a1 = k := fun k hk h => by
        rw [← ha1Nat, h, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
      -- `cpuIoResiduals` enforces `op = 25` when `w 2 7 = 1`, and `coreProgOk` guarantees `a1 ∈ {1, 2, 3}`!
      have hIoOhBool : ∀ k : Fin 8, W g 2 ⟨k.val, by omega⟩ = 0 ∨ W g 2 ⟨k.val, by omega⟩ = 1 := fun k => by
        have hr : selCpuIo (W g) * W g 2 ⟨k.val, by omega⟩ * (W g 2 ⟨k.val, by omega⟩ - 1) = Goldilocks.zero :=
          C.hCpuIoRes g _ (by
            unfold cpuIoResiduals
            exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
        exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hIo1 (toZMod_injective (by
          have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
      have hIoSum1 : W g 2 0 + W g 2 1 + W g 2 2 + W g 2 3 + W g 2 4 + W g 2 5 + W g 2 6 + W g 2 7 = 1 :=
        gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hIo1 (C.hCpuIoRes g _ (by
          unfold cpuIoResiduals; simp [List.mem_append])))
      have hIoOther0 : ∀ k : Fin 8, k.val ≠ 7 → W g 2 ⟨k.val, by omega⟩ = 0 := fun k hne => by
        by_contra hnz
        have hk1 : W g 2 ⟨k.val, by omega⟩ = 1 := (hIoOhBool k).resolve_left hnz
        have h01 : ∀ j : Fin 8, (W g 2 ⟨j.val, by omega⟩).toNat ≤ 1 := fun j => by
          rcases hIoOhBool j with h | h <;> (rw [h]; decide)
        have hsumZ := congrArg Goldilocks.toZMod hIoSum1
        simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_one] at hsumZ
        simp only [gl_toZMod_eq_natCast_toNat] at hsumZ
        have hltO : (W g 2 0).toNat + (W g 2 1).toNat + (W g 2 2).toNat + (W g 2 3).toNat +
            (W g 2 4).toNat + (W g 2 5).toNat + (W g 2 6).toNat + (W g 2 7).toNat < Goldilocks.order := by
          have u0 : (W g 2 0).toNat ≤ 1 := h01 0; have u1 : (W g 2 1).toNat ≤ 1 := h01 1
          have u2 : (W g 2 2).toNat ≤ 1 := h01 2; have u3 : (W g 2 3).toNat ≤ 1 := h01 3
          have u4 : (W g 2 4).toNat ≤ 1 := h01 4; have u5 : (W g 2 5).toNat ≤ 1 := h01 5
          have u6 : (W g 2 6).toNat ≤ 1 := h01 6; have u7 : (W g 2 7).toNat ≤ 1 := h01 7
          unfold Goldilocks.order; omega
        have hcast : (((W g 2 0).toNat + (W g 2 1).toNat + (W g 2 2).toNat + (W g 2 3).toNat +
            (W g 2 4).toNat + (W g 2 5).toNat + (W g 2 6).toNat + (W g 2 7).toNat : ℕ) : GoldilocksField) =
            ((1 : ℕ) : GoldilocksField) := by simp only [Nat.cast_add, Nat.cast_one]; exact hsumZ
        have hsumN : (W g 2 0).toNat + (W g 2 1).toNat + (W g 2 2).toNat + (W g 2 3).toNat +
            (W g 2 4).toNat + (W g 2 5).toNat + (W g 2 6).toNat + (W g 2 7).toNat = 1 := by
          have hv := congrArg ZMod.val hcast
          rw [ZMod.val_natCast_of_lt hltO, ZMod.val_natCast_of_lt (by unfold Goldilocks.order; decide)] at hv
          exact hv
        have h7N : (W g 2 7).toNat = 1 := by rw [h7]; rfl
        have hkN : (W g 2 ⟨k.val, by omega⟩).toNat = 1 := by rw [hk1]; rfl
        rcases k with ⟨kv, hkv⟩
        interval_cases kv
        · change (W g 2 0).toNat = 1 at hkN; omega
        · change (W g 2 1).toNat = 1 at hkN; omega
        · change (W g 2 2).toNat = 1 at hkN; omega
        · change (W g 2 3).toNat = 1 at hkN; omega
        · change (W g 2 4).toNat = 1 at hkN; omega
        · change (W g 2 5).toNat = 1 at hkN; omega
        · change (W g 2 6).toNat = 1 at hkN; omega
        · exact absurd rfl hne
      have hopEq25 : W g 1 15 = Goldilocks.ofNat 25 := by
        have hr : selCpuIo (W g) * (W g 1 15 - (fieldOfNat 18 + W g 2 1 + fieldOfNat 2 * W g 2 2 +
            fieldOfNat 3 * W g 2 3 + fieldOfNat 4 * W g 2 4 + fieldOfNat 5 * W g 2 5 +
            fieldOfNat 6 * W g 2 6 + fieldOfNat 7 * W g 2 7)) = Goldilocks.zero :=
          C.hCpuIoRes g _ (by unfold cpuIoResiduals; simp [List.mem_append])
        have heq := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hIo1 hr)
        have z1 : W g 2 1 = 0 := hIoOther0 1 (by decide); have z2 : W g 2 2 = 0 := hIoOther0 2 (by decide)
        have z3 : W g 2 3 = 0 := hIoOther0 3 (by decide); have z4 : W g 2 4 = 0 := hIoOther0 4 (by decide)
        have z5 : W g 2 5 = 0 := hIoOther0 5 (by decide); have z6 : W g 2 6 = 0 := hIoOther0 6 (by decide)
        rw [heq, z1, z2, z3, z4, z5, z6, h7]; decide
      have hop25 : (prog[(W g 1 1).toNat]'hpcLt).op = 25 :=
        gl_ofNat_inj_of_lt (by have := hInsWf.1; unfold Goldilocks.order; omega)
          (by unfold Goldilocks.order; decide) (hop.symm.trans hopEq25)
      have ha1_123 : W g 1 17 = Goldilocks.ofNat 1 ∨ W g 1 17 = Goldilocks.ofNat 2 ∨ W g 1 17 = Goldilocks.ofNat 3 := by
        rcases hProgOk.2.2 _ hpcLt hop25 with h | h | h
        · exact Or.inl (ha1.trans (by rw [h]))
        · exact Or.inr (Or.inl (ha1.trans (by rw [h])))
        · exact Or.inr (Or.inr (ha1.trans (by rw [h])))
      rcases hpc with ⟨hM, _⟩ | ⟨hM, _, _, h0, h1⟩ | ⟨hM, _, _, h0, h1⟩ | ⟨hM, _, _, h0, h1⟩ | ⟨hM, _⟩ | ⟨hM, _⟩
      · rcases ha1_123 with h | h | h <;> rw [h] at hM <;> exact absurd hM (by decide)
      · exact Or.inl ⟨ha1Eq 1 (by decide) hM, h0, h1⟩
      · exact Or.inr (Or.inl ⟨ha1Eq 2 (by decide) hM, h0, h1⟩)
      · exact Or.inr (Or.inr ⟨ha1Eq 3 (by decide) hM, h0, h1⟩)
      · rcases ha1_123 with h | h | h <;> rw [h] at hM <;> exact absurd hM (by decide)
      · rcases ha1_123 with h | h | h <;> rw [h] at hM <;> exact absurd hM (by decide)

/-- Offline RAM (`TAG_MEM`) soundness on `CoreAirBusCtx`:
every active `s_CpuMemExt` row satisfies `addr < cfg.memSize`, `(W g 2 5).toNat ≤ 2 ^ 24`,
and chronological `mem_consistent`! -/
private theorem core_offline_ram_sound {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : CoreProgramConfig} {innerVk claim : Digest64}
    (C : CoreAirBusCtx m W (hop3SignedPubEntries cfg innerVk claim))
    (hValid : cfg.isValid = true)
    (prog : Array VmInstr) (hProgOk : coreProgOk prog)
    (hCfgLen : cfg.romLen = prog.size)
    (hCfgDig : cfg.progRomDigest64 = progRomDigest64 prog)
    (hNoColl : ¬ BadCoreRomHash W prog) :
    let cpuRows := (List.finRange (2 ^ (m - 2))).filterMap (coreCpuEdge W)
    (∀ entry ∈ cpuRows,
      let (_, _, w) := entry
      selCpuMemExt w = 1 → (w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
      (w 1 3 + w 1 19).toNat < cfg.memSize ∧ (w 2 5).toNat ≤ 2 ^ 24) ∧
    (∀ (hist : List (CpuExecVertex × CpuExecVertex × MacroRow Goldilocks))
        (u v : CpuExecVertex) (w : MacroRow Goldilocks),
        (u, v, w) ∈ cpuRows →
        selCpuMemExt w = 1 →
        (w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
        hist.length = u.step →
        (∀ k (hk : k < hist.length), (hist[k]'hk) ∈ cpuRows ∧ (hist[k]'hk).1.step = k) →
        let memAt (a : Nat) : GoldilocksExt5 :=
          hist.foldl (fun acc e =>
            if selCpuMemExt e.2.2 == 1 && e.2.2 2 10 == 1 && (e.2.2 1 3 + e.2.2 1 19).toNat == a then
              e.1.e
            else acc) GoldilocksExt5.zero
        ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ = memAt (w 1 3 + w 1 19).toNat) := by
  classical
  let cpuRows := (List.finRange (2 ^ (m - 2))).filterMap (coreCpuEdge W)
  let edges := cpuRows.map fun e => (e.1, e.2.1)
  have hFlow := core_cpuExec_flow_sound C
  have hSMem := core_sMem_unique_chain C hValid
  have hMemPos : 0 < cfg.memSize := by
    unfold CoreProgramConfig.isValid at hValid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid; omega
  have hMemLe : cfg.memSize ≤ 65536 := by
    unfold CoreProgramConfig.isValid at hValid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid; exact hValid.2
  have hRomLt : prog.size < pcHaltSentinel := hProgOk.1.2.2.1
  -- Step 1: Apply `dag_flow_zero_ghost_exec` so EVERY CPU row has a UNIQUE step `s < N`!
  have hEdgeValid : ∀ e ∈ edges, e.1 ≠ CpuExecVertex.halt ∧
      (e.2 = CpuExecVertex.halt ∨ e.2.step = e.1.step + 1) := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hmem, rfl⟩
    rcases List.mem_filterMap.mp hmem with ⟨g, _, hce⟩
    have hb := core_cpuRow_base_and_rpc C prog hProgOk hCfgLen hCfgDig hNoColl hce
    refine ⟨fun h => by have hp := congrArg CpuExecVertex.pc h; dsimp [CpuExecVertex.halt] at hp; omega, hb.2.2.2.1⟩
  have hneIH : CpuExecVertex.init ≠ CpuExecVertex.halt := fun h => by
    have := congrArg CpuExecVertex.pc h; dsimp [CpuExecVertex.init, CpuExecVertex.halt, pcHaltSentinel] at this; omega
  obtain ⟨path, h2, hP0, hPLast, hPStep, hPerm⟩ :=
    dag_flow_zero_ghost_exec CpuExecVertex.step CpuExecVertex.init CpuExecVertex.halt
      hneIH rfl edges hEdgeValid hFlow.1 hFlow.2.1 hFlow.2.2
  let N := cpuRows.length
  have hN : N = path.length - 1 := by
    have h1 := hPerm.length_eq; simp only [edges, List.length_map, List.length_finRange] at h1; exact h1
  -- Exact count of CPU rows at step `s`: `1` for `s < N`, `0` for `s ≥ N`!
  have hStepCnt : ∀ s : ℕ,
      ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (∃ e, coreCpuEdge W g = some e ∧ e.1.step = s)).length =
      if s < N then 1 else 0 := fun s => by
    have hfm : ∀ l : List (Fin (2 ^ (m - 2))),
        (l.filter fun g => decide (∃ e, coreCpuEdge W g = some e ∧ e.1.step = s)).length =
        (((l.filterMap (coreCpuEdge W)).map fun e => (e.1, e.2.1)).filter fun e => decide (e.1.step = s)).length := by
      intro l; induction l with
      | nil => rfl
      | cons g tl ih =>
        simp only [List.filter_cons, List.filterMap_cons]
        cases hce : coreCpuEdge W g with
        | none =>
          simp only [reduceCtorEq, false_and, exists_false, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
        | some e =>
          by_cases hs : e.1.step = s <;>
            simp only [Option.some.injEq, exists_eq_left', hs, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte, List.map_cons, List.filter_cons, List.length_cons, ih]
    rw [hfm, (hPerm.filter _).length_eq, List.filter_map, List.length_map]
    by_cases hs : s < N
    · simp only [hs, ↓reduceIte]
      have hsP : s < path.length - 1 := by omega
      have hfeq : ((List.finRange (path.length - 1)).filter fun k : Fin (path.length - 1) =>
          decide ((path[k.val]'(by omega)).step = s)) = [⟨s, hsP⟩] := by
        have hnd : (((List.finRange (path.length - 1)).filter fun k : Fin (path.length - 1) =>
            decide ((path[k.val]'(by omega)).step = s))).Nodup := (List.nodup_finRange _).filter _
        have hmem : (⟨s, hsP⟩ : Fin (path.length - 1)) ∈ (List.finRange (path.length - 1)).filter
            fun k => decide ((path[k.val]'(by omega)).step = s) :=
          List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (hPStep s (by omega))⟩
        have hall : ∀ x ∈ (List.finRange (path.length - 1)).filter
            fun k => decide ((path[k.val]'(by omega)).step = s), x = ⟨s, hsP⟩ := fun x hx => by
          have hsx := of_decide_eq_true (List.mem_filter.mp hx).2
          have hxlt := x.isLt
          have hstepX := hPStep x.val (by omega)
          rw [hstepX] at hsx
          exact Fin.ext hsx
        cases hL : (List.finRange (path.length - 1)).filter fun k => decide ((path[k.val]'(by omega)).step = s) with
        | nil => rw [hL] at hmem; cases hmem
        | cons a tl =>
          rw [hL] at hnd hall
          have ha := hall a List.mem_cons_self; subst ha
          cases tl with
          | nil => rfl
          | cons b tl' =>
            have hb := hall b (List.mem_cons_of_mem _ List.mem_cons_self); subst hb
            exact absurd List.mem_cons_self (List.nodup_cons.mp hnd).1
      dsimp only [Function.comp_def]
      rw [hfeq]; rfl
    · simp only [hs, ↓reduceIte]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro k _; simp only [Function.comp_def, decide_eq_true_eq]
      have hklt := k.isLt
      rw [hPStep k.val (by omega)]; omega
  -- Unique `g` per step `s : Fin N`, and unique `s_Mem` row `gM a` per `a : Fin cfg.memSize`!
  have hStepEx : ∀ s : Fin N, ∃ g : Fin (2 ^ (m - 2)), ∃ e, coreCpuEdge W g = some e ∧ e.1.step = s.val := fun s => by
    have hpos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (∃ e, coreCpuEdge W g = some e ∧ e.1.step = s.val)).length := by
      rw [hStepCnt s.val]; simp [s.isLt]
    obtain ⟨g, hg⟩ := List.length_pos_iff_exists_mem.mp hpos
    exact ⟨g, of_decide_eq_true (List.mem_filter.mp hg).2⟩
  let gStep (s : Fin N) : Fin (2 ^ (m - 2)) := Classical.choose (hStepEx s)
  have hgStepSpec : ∀ s : Fin N, ∃ e, coreCpuEdge W (gStep s) = some e ∧ e.1.step = s.val :=
    fun s => Classical.choose_spec (hStepEx s)
  have hgStepUniq : ∀ (g : Fin (2 ^ (m - 2))) (e), coreCpuEdge W g = some e →
      ∃ hs : e.1.step < N, g = gStep ⟨e.1.step, hs⟩ := fun g e hce => by
    have hpos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g' =>
        decide (∃ e', coreCpuEdge W g' = some e' ∧ e'.1.step = e.1.step)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange g, decide_eq_true ⟨e, hce, rfl⟩⟩)
    have hs : e.1.step < N := by by_contra hge; rw [hStepCnt e.1.step, ite_eq_right hge] at hpos; omega
    have h1 := hStepCnt e.1.step; simp only [hs, ↓reduceIte] at h1
    rcases List.length_eq_one_iff.mp h1 with ⟨x, hx⟩
    have hm1 : g ∈ (List.finRange (2 ^ (m - 2))).filter fun g' =>
        decide (∃ e', coreCpuEdge W g' = some e' ∧ e'.1.step = e.1.step) :=
      List.mem_filter.mpr ⟨List.mem_finRange g, decide_eq_true ⟨e, hce, rfl⟩⟩
    have hm2 : gStep ⟨e.1.step, hs⟩ ∈ (List.finRange (2 ^ (m - 2))).filter fun g' =>
        decide (∃ e', coreCpuEdge W g' = some e' ∧ e'.1.step = e.1.step) :=
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (hgStepSpec ⟨e.1.step, hs⟩)⟩
    rw [hx, List.mem_singleton] at hm1 hm2
    exact ⟨hs, hm1.trans hm2.symm⟩
  have hRowOfStep_unique : ∀ (e : CpuExecVertex × CpuExecVertex × MacroRow Goldilocks),
      e ∈ cpuRows → ∀ (hs : e.1.step < N),
        coreCpuEdge W (gStep ⟨e.1.step, hs⟩) = some e := fun e he hs => by
    rcases List.mem_filterMap.mp he with ⟨g, _, hce⟩
    obtain ⟨_, hgeq⟩ := hgStepUniq g e hce
    rwa [← hgeq]
  have hSMemEx : ∀ a : Fin cfg.memSize, ∃ g : Fin (2 ^ (m - 2)), coreRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a.val := fun a => by
    have hpos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g =>
        decide (coreRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a.val)).length := by
      rw [hSMem.2 a.val]; simp [a.isLt]
    obtain ⟨g, hg⟩ := List.length_pos_iff_exists_mem.mp hpos
    exact ⟨g, of_decide_eq_true (List.mem_filter.mp hg).2⟩
  let gMem (a : Fin cfg.memSize) : Fin (2 ^ (m - 2)) := Classical.choose (hSMemEx a)
  have hgMemSpec : ∀ a : Fin cfg.memSize, coreRowModeOf (W (gMem a)) = .sMem ∧ (W (gMem a) 0 0).toNat = a.val :=
    fun a => Classical.choose_spec (hSMemEx a)
  -- Helper: on every `.sCpuMemExt` row `g`, `meOh` is one-hot, so `cMemEn ∈ {0, 1}` and `cMemWr ∈ {0, 1}` and `cMemWr = 1 → cMemEn = 1`!
  let cMemEnOf (w : MacroRow Goldilocks) : Goldilocks := w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13
  have hMeOhSpec : ∀ g : Fin (2 ^ (m - 2)), coreRowModeOf (W g) = .sCpuMemExt →
      (cMemEnOf (W g) = 0 ∨ cMemEnOf (W g) = 1) ∧
      (W g 2 10 = 0 ∨ W g 2 10 = 1) ∧
      (W g 2 10 = 1 → cMemEnOf (W g) = 1) ∧
      (cMemEnOf (W g) = W g 2 9 + W g 2 10 + W g 2 11 + (W g 2 12 + W g 2 13)) := fun g hg => by
    have hMe1 := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.1.mpr hg
    have hB : ∀ k : Fin 8, W g 2 ⟨9 + k.val, by omega⟩ = 0 ∨ W g 2 ⟨9 + k.val, by omega⟩ = 1 := fun k => by
      have hr : selCpuMemExt (W g) * W g 2 ⟨9 + k.val, by omega⟩ * (W g 2 ⟨9 + k.val, by omega⟩ - 1) = Goldilocks.zero :=
        C.hCpuMemExtRes g _ (by
          unfold cpuMemExtResiduals
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))))
      exact gl_mul_sub_one_eq_zero (gl_mul_eq_zero_of_one hMe1 (toZMod_injective (by
        have hz := congrArg Goldilocks.toZMod hr; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz)))
    have hSum1 : W g 2 9 + W g 2 10 + W g 2 11 + W g 2 12 + W g 2 13 + W g 2 14 + W g 2 15 + W g 2 16 = 1 :=
      gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hMe1 (C.hCpuMemExtRes g _ (by
        unfold cpuMemExtResiduals; simp [List.mem_append])))
    have hSumN : (W g 2 9).toNat + (W g 2 10).toNat + (W g 2 11).toNat + (W g 2 12).toNat +
        (W g 2 13).toNat + (W g 2 14).toNat + (W g 2 15).toNat + (W g 2 16).toNat = 1 := by
      have h01 : ∀ k : Fin 8, (W g 2 ⟨9 + k.val, by omega⟩).toNat ≤ 1 := fun k => by
        rcases hB k with h | h <;> (rw [h]; decide)
      have hltO : (W g 2 9).toNat + (W g 2 10).toNat + (W g 2 11).toNat + (W g 2 12).toNat +
          (W g 2 13).toNat + (W g 2 14).toNat + (W g 2 15).toNat + (W g 2 16).toNat < Goldilocks.order := by
        have h9 : (W g 2 9).toNat ≤ 1 := h01 0; have h10 : (W g 2 10).toNat ≤ 1 := h01 1
        have h11 : (W g 2 11).toNat ≤ 1 := h01 2; have h12 : (W g 2 12).toNat ≤ 1 := h01 3
        have h13 : (W g 2 13).toNat ≤ 1 := h01 4; have h14 : (W g 2 14).toNat ≤ 1 := h01 5
        have h15 : (W g 2 15).toNat ≤ 1 := h01 6; have h16 : (W g 2 16).toNat ≤ 1 := h01 7
        unfold Goldilocks.order; omega
      have hcast : (((W g 2 9).toNat + (W g 2 10).toNat + (W g 2 11).toNat + (W g 2 12).toNat +
          (W g 2 13).toNat + (W g 2 14).toNat + (W g 2 15).toNat + (W g 2 16).toNat : ℕ) : GoldilocksField) =
          ((1 : ℕ) : GoldilocksField) := by
        have hz := congrArg Goldilocks.toZMod hSum1
        simp only [Goldilocks.toZMod_add, Goldilocks.toZMod_one] at hz
        simp only [gl_toZMod_eq_natCast_toNat] at hz
        simp only [Nat.cast_add, Nat.cast_one]; exact hz
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt hltO, ZMod.val_natCast_of_lt (by unfold Goldilocks.order; decide)] at hv; exact hv
    have hAssoc : cMemEnOf (W g) = W g 2 9 + W g 2 10 + W g 2 11 + (W g 2 12 + W g 2 13) :=
      toZMod_injective (by dsimp only [cMemEnOf]; simp only [Goldilocks.toZMod_add, add_assoc])
    have hEn01 : cMemEnOf (W g) = 0 ∨ cMemEnOf (W g) = 1 := by
      have hN : cMemEnOf (W g) = Goldilocks.ofNat ((W g 2 9).toNat + (W g 2 10).toNat +
          (W g 2 11).toNat + (W g 2 12).toNat + (W g 2 13).toNat) := toZMod_injective (by
        dsimp only [cMemEnOf]
        simp only [Goldilocks.toZMod_add, toZMod_ofNat, Nat.cast_add]
        simp only [gl_toZMod_eq_natCast_toNat])
      rw [hN]
      have hle : (W g 2 9).toNat + (W g 2 10).toNat + (W g 2 11).toNat + (W g 2 12).toNat + (W g 2 13).toNat ≤ 1 := by omega
      have h01' : (W g 2 9).toNat + (W g 2 10).toNat + (W g 2 11).toNat + (W g 2 12).toNat + (W g 2 13).toNat = 0 ∨
          (W g 2 9).toNat + (W g 2 10).toNat + (W g 2 11).toNat + (W g 2 12).toNat + (W g 2 13).toNat = 1 := by omega
      rcases h01' with h0 | h1
      · exact Or.inl (by rw [h0]; rfl)
      · exact Or.inr (by rw [h1]; rfl)
    refine ⟨hEn01, hB ⟨1, by decide⟩, fun h10 => ?_, hAssoc⟩
    have h10N : (W g 2 10).toNat = 1 := by rw [h10]; rfl
    have hN : cMemEnOf (W g) = Goldilocks.ofNat ((W g 2 9).toNat + (W g 2 10).toNat +
        (W g 2 11).toNat + (W g 2 12).toNat + (W g 2 13).toNat) := toZMod_injective (by
      dsimp only [cMemEnOf]
      simp only [Goldilocks.toZMod_add, toZMod_ofNat, Nat.cast_add]
      simp only [gl_toZMod_eq_natCast_toNat])
    rw [hN, show (W g 2 9).toNat + (W g 2 10).toNat + (W g 2 11).toNat + (W g 2 12).toNat + (W g 2 13).toNat = 1 by omega]; rfl
  -- Step 2: Prove EVERY active `s_CpuMemExt` row has `(W g 2 5).toNat ≤ (W g 1 0).toNat` (and hence `≤ 2^24`)!
  have hPrevTsLe : ∀ g : Fin (2 ^ (m - 2)), coreRowModeOf (W g) = .sCpuMemExt → cMemEnOf (W g) = 1 →
      (W g 2 5).toNat ≤ (W g 1 0).toNat ∧ (W g 2 5).toNat ≤ 2 ^ 24 := fun g hg hEn => by
    obtain ⟨w, hce⟩ : ∃ e, coreCpuEdge W g = some e := ⟨_, by unfold coreCpuEdge; dsimp only; rw [hg]⟩
    have hBase := core_cpuRow_base_and_rpc C prog hProgOk hCfgLen hCfgDig hNoColl hce
    have hStepEq : w.1.step = (W g 1 0).toNat := by
      unfold coreCpuEdge at hce; dsimp only at hce; rw [hg] at hce; cases Option.some.inj hce; rfl
    have hStLt : (W g 1 0).toNat < 2 ^ 24 := hStepEq ▸ hBase.2.1
    -- Match `(-1, tagMem, [addr, W g 2 5, fb])` to a `+1` `tagMem` producer to prove `(W g 2 5).toNat ≤ 2^24`!
    have hNegMem : (-1, tagMem, [W g 1 3 + W g 1 19, W g 2 5, W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9]) ∈
        coreTraceBusItems W :=
      List.mem_flatMap.mpr ⟨g, List.mem_finRange g, by
        unfold coreRowBusItems; dsimp only; rw [hg]; unfold cpuMemExtBusItems
        have hEn' : W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
            W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
            (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩) = 1 := by
          change W g 2 9 + W g 2 10 + W g 2 11 + (W g 2 12 + W g 2 13) = 1
          rw [← (hMeOhSpec g hg).2.2.2, hEn]
        refine List.mem_append_right _ ?_
        dsimp only; rw [hEn']; exact List.mem_cons_self⟩
    have hm1_ne0 : (-1 : Goldilocks) ≠ 0 := by decide
    have hm1_neg : -(-1 : Goldilocks) = 1 := by decide
    obtain ⟨itP, _, htagP, hvalsP, gP, htsP⟩ :=
      glBus_exists_server_of_const_client C.hwt C.hBal tagMem (by decide)
        [W g 1 3 + W g 1 19, W g 2 5, W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9] rfl (-1 : Goldilocks) hm1_ne0
        (fun it => ∃ g' : Fin (2 ^ (m - 2)), ((it.2.2[1]?.map Goldilocks.toNat).getD (2 ^ 24 + 1)) ≤ 2 ^ 24)
        (Or.inr (by rw [hm1_neg, show (1 : Goldilocks).toNat = 1 by decide, one_mul]; exact C.bus_length_lt))
        ⟨_, List.mem_append_left _ hNegMem, rfl, rfl, rfl⟩
        (fun it hit htag _ => by
          rcases List.mem_append.mp hit with htr | hpub
          · rcases List.mem_flatMap.mp htr with ⟨g', _, hm⟩
            unfold coreRowBusItems at hm; dsimp only at hm
            cases hmd' : coreRowModeOf (W g') <;> rw [hmd'] at hm
            · exact absurd htag (glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hm)
            · exact absurd htag (glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hm)
            · exact absurd htag (glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hm)
            · exact absurd htag (glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hm)
            · exact absurd htag (glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hm)
            · unfold cpuMemExtBusItems at hm
              rcases List.mem_append.mp hm with hS | hR
              · exact absurd htag (glBusInTags_ne (cpuSharedBusItems_inTags _ _ _) (by decide) hS)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
                have hme' := hMeOhSpec g' hmd'
                have hme'Eq : W g' 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g' 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
                    W g' 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
                    (W g' 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g' 2 ⟨9 + (4 : Fin 8).val, by omega⟩) = cMemEnOf (W g') :=
                  hme'.2.2.2.symm
                rcases hR with rfl | rfl | rfl | rfl | rfl | rfl
                · rcases hme'.1 with h0 | h1
                  · refine Or.inr (Or.inl ?_)
                    change -(W g' 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g' 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
                      W g' 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
                      (W g' 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g' 2 ⟨9 + (4 : Fin 8).val, by omega⟩)) = 0
                    rw [hme'Eq, h0]; decide
                  · refine Or.inl ?_
                    change -(W g' 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g' 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
                      W g' 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
                      (W g' 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g' 2 ⟨9 + (4 : Fin 8).val, by omega⟩)) = -1
                    rw [hme'Eq, h1]
                · obtain ⟨w', hce'⟩ : ∃ e, coreCpuEdge W g' = some e := ⟨_, by unfold coreCpuEdge; dsimp only; rw [hmd']⟩
                  have hStEq' : w'.1.step = (W g' 1 0).toNat := by
                    unfold coreCpuEdge at hce'; dsimp only at hce'; rw [hmd'] at hce'; cases Option.some.inj hce'; rfl
                  have hSt' : (W g' 1 0).toNat < 2 ^ 24 :=
                    hStEq' ▸ (core_cpuRow_base_and_rpc C prog hProgOk hCfgLen hCfgDig hNoColl hce').2.1
                  have hts' : (W g' 1 0 + 1).toNat = (W g' 1 0).toNat + 1 := by
                    have he : W g' 1 0 + 1 = Goldilocks.ofNat ((W g' 1 0).toNat + 1) := toZMod_injective (by
                      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, gl_toZMod_eq_natCast_toNat]
                      simp only [Nat.cast_add, Nat.cast_one])
                    rw [he, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
                  exact Or.inr (Or.inr ⟨g', by simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some]; rw [hts']; omega⟩)
                · obtain ⟨w', hce'⟩ : ∃ e, coreCpuEdge W g' = some e := ⟨_, by unfold coreCpuEdge; dsimp only; rw [hmd']⟩
                  have hStEq' : w'.1.step = (W g' 1 0).toNat := by
                    unfold coreCpuEdge at hce'; dsimp only at hce'; rw [hmd'] at hce'; cases Option.some.inj hce'; rfl
                  have hSt' : (W g' 1 0).toNat < 2 ^ 24 :=
                    hStEq' ▸ (core_cpuRow_base_and_rpc C prog hProgOk hCfgLen hCfgDig hNoColl hce').2.1
                  have hts' : (W g' 1 0 + 1).toNat = (W g' 1 0).toNat + 1 := by
                    have he : W g' 1 0 + 1 = Goldilocks.ofNat ((W g' 1 0).toNat + 1) := toZMod_injective (by
                      rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, gl_toZMod_eq_natCast_toNat]
                      simp only [Nat.cast_add, Nat.cast_one])
                    rw [he, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
                  exact Or.inr (Or.inr ⟨g', by simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some]; rw [hts']; omega⟩)
                all_goals (dsimp only at htag; exact absurd htag (by decide))
            · exact absurd htag (glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hm)
            · exact absurd htag (glBusInTags_ne (sRomBusItems_inTags _) (by decide) hm)
            · unfold sMemBusItems at hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · dsimp only at htag; exact absurd htag (by decide)
              · dsimp only at htag; exact absurd htag (by decide)
              · exact Or.inr (Or.inr ⟨g', by simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some]; decide⟩)
              · exact Or.inl rfl
              all_goals (dsimp only at htag; exact absurd htag (by decide))
            · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
            · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
            · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
            · exact absurd htag (glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hm)
            · exact absurd htag (glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hm)
            · exact absurd htag (glBusInTags_ne (dPackBusItems_inTags _) (by decide) hm)
            · exact absurd htag (glBusInTags_ne (dChainBusItems_inTags _) (by decide) hm)
            · exact absurd htag (glBusInTags_ne (dPubBusItems_inTags _) (by decide) hm)
          · rcases C.pubItems_tag hpub with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide))
    rw [hvalsP] at htsP
    have hprev24 : (W g 2 5).toNat ≤ 2 ^ 24 := by simpa using htsP
    -- Now `cpuMemExtResiduals` gives `step - prevTs = dt < 2^24` in `ZMod p`, so `prevTs ≤ step`!
    have hMe1 := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.1.mpr hg
    have hwEq : w.2.2 = W g := (coreCpuEdge_lt hce).2.2.2.2
    have hDisj := hBase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hwEq] at hDisj
    have hDt := (hDisj.resolve_left
      (fun h => by have := h.2.1; rw [hMe1] at this; exact absurd this (by decide))).resolve_right
      (fun h => by have := h.2.2.1; rw [hMe1] at this; exact absurd this (by decide))
    obtain ⟨dt0, dt1, dt2, h0, h1, h2, e6, e7, e8⟩ := hDt.2.2.2.2.2 hEn
    have hrDt : selCpuMemExt (W g) * cMemEnOf (W g) *
        ((W g 1 0 - W g 2 5) - (W g 2 6 + fieldOfNat 256 * W g 2 7 + fieldOfNat 65536 * W g 2 8)) = Goldilocks.zero :=
      C.hCpuMemExtRes g _ (by
        unfold cpuMemExtResiduals
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have hDiffEq := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one hEn (gl_mul_eq_zero_of_one hMe1 (toZMod_injective (by
      have hz := congrArg Goldilocks.toZMod hrDt; simpa [Goldilocks.toZMod_mul, mul_assoc] using hz))))
    have hCastEq : ((W g 1 0).toNat : GoldilocksField) =
        (((W g 2 5).toNat + (dt0 + 256 * dt1 + 65536 * dt2) : ℕ) : GoldilocksField) := by
      have hz := congrArg Goldilocks.toZMod hDiffEq
      rw [Goldilocks.toZMod_sub, Goldilocks.toZMod_add, Goldilocks.toZMod_add, Goldilocks.toZMod_mul, Goldilocks.toZMod_mul,
          e6, e7, e8, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat, toZMod_fieldOfNat, toZMod_fieldOfNat,
          gl_toZMod_eq_natCast_toNat (W g 1 0), gl_toZMod_eq_natCast_toNat (W g 2 5)] at hz
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linear_combination hz
    have hNatEq := congrArg ZMod.val hCastEq
    rw [ZMod.val_natCast_of_lt (by unfold Goldilocks.order; omega),
        ZMod.val_natCast_of_lt (by unfold Goldilocks.order; omega)] at hNatEq
    exact ⟨by omega, hprev24⟩
  -- Step 3: Set up `offline_ram_mem_sound` on `N` steps and `cfg.memSize` cells!
  let hasAcc : Fin N → Bool := fun s =>
    decide (coreRowModeOf (W (gStep s)) = .sCpuMemExt ∧ cMemEnOf (W (gStep s)) = 1)
  let isWr : Fin N → Bool := fun s =>
    decide (coreRowModeOf (W (gStep s)) = .sCpuMemExt ∧ W (gStep s) 2 10 = 1)
  let addr : Fin N → ℕ := fun s => (W (gStep s) 1 3 + W (gStep s) 1 19).toNat
  let prevTs : Fin N → ℕ := fun s => (W (gStep s) 2 5).toNat
  let oldV : Fin N → GoldilocksExt5 := fun s =>
    ⟨W (gStep s) 0 5, W (gStep s) 0 6, W (gStep s) 0 7, W (gStep s) 0 8, W (gStep s) 0 9⟩
  let newV : Fin N → GoldilocksExt5 := fun s =>
    if W (gStep s) 2 10 = 1 then
      ⟨W (gStep s) 2 0, W (gStep s) 2 1, W (gStep s) 2 2, W (gStep s) 2 3, W (gStep s) 2 4⟩
    else oldV s
  let finalTs : Fin cfg.memSize → ℕ := fun a => (W (gMem a) 0 3).toNat
  let finalV : Fin cfg.memSize → GoldilocksExt5 := fun a =>
    ⟨W (gMem a) 0 7, W (gMem a) 0 8, W (gMem a) 0 9, W (gMem a) 0 10, W (gMem a) 0 11⟩
  have hStepVal : ∀ s : Fin N, (W (gStep s) 1 0).toNat = s.val := fun s => by
    obtain ⟨e, hce, hs⟩ := hgStepSpec s
    unfold coreCpuEdge at hce; dsimp only at hce
    cases hmd : coreRowModeOf (W (gStep s)) <;> rw [hmd] at hce <;>
      simp only [Option.some.injEq, reduceCtorEq] at hce
    all_goals (subst hce; exact hs)
  have hprevLeS : ∀ s : Fin N, hasAcc s = true → prevTs s ≤ s.val := fun s hs => by
    obtain ⟨hmd, hEn⟩ := of_decide_eq_true hs
    rw [← hStepVal s]; exact (hPrevTsLe (gStep s) hmd hEn).1
  -- Prove exact `TAG_MEM` multiset balance equation at every `(a, ts, v)`!
  have hUnitMem : ∀ it ∈ coreTraceBusItems W ++ negSignedPubGlItems (hop3SignedPubEntries cfg innerVk claim),
      it.2.1 = tagMem → it.1 = 0 ∨ it.1 = 1 ∨ it.1 = -1 := by
    intro it hit htag
    rcases List.mem_append.mp hit with hTr | hPub
    · rcases List.mem_flatMap.mp hTr with ⟨g, _, hmem⟩
      unfold coreRowBusItems at hmem; dsimp only at hmem
      cases hmd : coreRowModeOf (W g) <;> rw [hmd] at hmem
      · exfalso; exact glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hmem htag
      · unfold cpuMemExtBusItems at hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exfalso; exact glBusInTags_ne (cpuSharedBusItems_inTags _ _ _) (by decide) h1 htag
        · have hme := hMeOhSpec g hmd
          have hmeEq : W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
              W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
              (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩) = cMemEnOf (W g) :=
            hme.2.2.2.symm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
          · change -(W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
              W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
              (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩)) = 0 ∨ _
            rw [hmeEq]
            rcases hme.1 with h0 | h1
            · left; rw [h0]; decide
            · right; right; rw [h1]
          · change (W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
              W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
              (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩)) - W g 2 10 = 0 ∨ _
            rw [hmeEq]
            rcases hme.1 with h0 | h1
            · have hw0 : W g 2 10 = 0 := hme.2.1.resolve_right fun h => by
                have := hme.2.2.1 h; rw [h0] at this; exact absurd this (by decide)
              left; rw [h0, hw0]; decide
            · rcases hme.2.1 with hw0 | hw1
              · right; left; change cMemEnOf (W g) - W g 2 10 = 1; rw [h1, hw0]; decide
              · left; rw [h1, hw1]; decide
          · change W g 2 10 = 0 ∨ W g 2 10 = 1 ∨ W g 2 10 = -1
            rcases hme.2.1 with hw0 | hw1
            · left; exact hw0
            · right; left; exact hw1
          all_goals (exfalso; dsimp only at htag; exact absurd htag (by decide))
      · exfalso; exact glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (sRomBusItems_inTags _) (by decide) hmem htag
      · unfold sMemBusItems at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exfalso; dsimp only at htag; exact absurd htag (by decide)
        · exfalso; dsimp only at htag; exact absurd htag (by decide)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        all_goals (exfalso; dsimp only at htag; exact absurd htag (by decide))
      · exfalso; exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (dPackBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (dChainBusItems_inTags _) (by decide) hmem htag
      · exfalso; exact glBusInTags_ne (dPubBusItems_inTags _) (by decide) hmem htag
    · exfalso; rcases C.pubItems_tag hPub with h | h | h | h <;> rw [h] at htag <;> exact absurd htag (by decide)
  have hMemBal : ∀ (a ts : ℕ) (v : GoldilocksExt5),
      ((if a < cfg.memSize ∧ ts = 0 ∧ v = GoldilocksExt5.zero then (1 : ℕ) else 0) +
       ((List.finRange N).filter fun s =>
         decide (hasAcc s = true ∧ addr s = a ∧ s.val + 1 = ts ∧ newV s = v)).length) =
      (((List.finRange cfg.memSize).filter fun m =>
         decide (m.val = a ∧ finalTs m = ts ∧ finalV m = v)).length +
       ((List.finRange N).filter fun s =>
         decide (hasAcc s = true ∧ addr s = a ∧ prevTs s = ts ∧ oldV s = v)).length) := by
    intro a ts v
    by_cases hOrd : a < Goldilocks.order ∧ ts < Goldilocks.order
    · let tup : List Goldilocks := [Goldilocks.ofNat a, Goldilocks.ofNat ts, v.c0, v.c1, v.c2, v.c3, v.c4]
      have h0 := glBus_netFlowInt_eq_zero C.hwt C.hBal C.bus_length_lt tagMem (by decide)
        tup rfl (fun it hit ht _ => hUnitMem it hit ht)
      rw [glNetFlowInt_append] at h0; unfold coreTraceBusItems at h0; rw [glNetFlowInt_flatMap] at h0
      have hpub0 : glNetFlowInt (negSignedPubGlItems (hop3SignedPubEntries cfg innerVk claim)) tagMem tup = 0 :=
        glNetFlowInt_eq_zero_of_all_ne_tag fun it hit => by
          rcases C.pubItems_tag hit with h | h | h | h <;> rw [h] <;> decide
      rw [hpub0, add_zero] at h0
      have hTupEq : ∀ (ag tsg : Goldilocks) (e : GoldilocksExt5),
          [ag, tsg, e.c0, e.c1, e.c2, e.c3, e.c4] = tup ↔
          ag.toNat = a ∧ tsg.toNat = ts ∧ e = v := fun ag tsg e => by
        dsimp only [tup]
        simp only [List.cons.injEq, and_true]
        constructor
        · rintro ⟨ha, ht, e0, e1, e2, e3, e4⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [← gl_toNat_ofNat_self ag] at ha; exact gl_ofNat_inj_of_lt (Goldilocks.toNat_lt_order _) hOrd.1 ha
          · rw [← gl_toNat_ofNat_self tsg] at ht; exact gl_ofNat_inj_of_lt (Goldilocks.toNat_lt_order _) hOrd.2 ht
          · cases e; cases v; simp_all
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨(gl_toNat_ofNat_self ag).symm, (gl_toNat_ofNat_self tsg).symm, rfl, rfl, rfl, rfl, rfl⟩
      have hRowFlow : ∀ g : Fin (2 ^ (m - 2)),
          glNetFlowInt (coreRowBusItems W g) tagMem tup =
          (if coreRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v then (1 : ℤ) else 0) -
          (if coreRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
              (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v then (1 : ℤ) else 0) +
          (if coreRowModeOf (W g) = .sCpuMemExt ∧ cMemEnOf (W g) = 1 ∧ (W g 1 3 + W g 1 19).toNat = a ∧
              (W g 1 0).toNat + 1 = ts ∧
              (if W g 2 10 = 1 then (⟨W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4⟩ : GoldilocksExt5)
               else ⟨W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9⟩) = v then (1 : ℤ) else 0) -
          (if coreRowModeOf (W g) = .sCpuMemExt ∧ cMemEnOf (W g) = 1 ∧ (W g 1 3 + W g 1 19).toNat = a ∧
              (W g 2 5).toNat = ts ∧ (⟨W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9⟩ : GoldilocksExt5) = v then (1 : ℤ) else 0) := fun g => by
        have hother : ∀ {l : List GlBusItem}, (∀ it ∈ l, it.2.1 ≠ tagMem) →
            glNetFlowInt l tagMem tup = 0 := fun hne => glNetFlowInt_eq_zero_of_all_ne_tag hne
        unfold coreRowBusItems; dsimp only
        cases hmd : coreRowModeOf (W g)
        · simp [hother (fun _ hi => glBusInTags_ne (gCallBusItems_inTags _ _ _) (by decide) hi)]
        · simp [hother (fun _ hi => glBusInTags_ne (b2InitBusItems_inTags _ _) (by decide) hi)]
        · simp [hother (fun _ hi => glBusInTags_ne (b2FinBusItems_inTags _ _ _) (by decide) hi)]
        · simp [hother (fun _ hi => glBusInTags_ne (tableBusItems_inTags _ _) (by decide) hi)]
        · simp [hother (fun _ hi => glBusInTags_ne (cpuAluBusItems_inTags _) (by decide) hi)]
        · -- `.sCpuMemExt`
          unfold cpuMemExtBusItems; rw [glNetFlowInt_append]
          rw [hother (fun _ hi => glBusInTags_ne (cpuSharedBusItems_inTags _ _ _) (by decide) hi), zero_add]
          have hme := hMeOhSpec g hmd
          obtain ⟨w, hce⟩ : ∃ e, coreCpuEdge W g = some e := ⟨_, by unfold coreCpuEdge; dsimp only; rw [hmd]⟩
          have hStepEq : w.1.step = (W g 1 0).toNat := by
            unfold coreCpuEdge at hce; dsimp only at hce; rw [hmd] at hce; cases Option.some.inj hce; rfl
          have hStLt : (W g 1 0).toNat < 2 ^ 24 :=
            hStepEq ▸ (core_cpuRow_base_and_rpc C prog hProgOk hCfgLen hCfgDig hNoColl hce).2.1
          have hTs1 : (W g 1 0 + 1).toNat = (W g 1 0).toNat + 1 := by
            have he : W g 1 0 + 1 = Goldilocks.ofNat ((W g 1 0).toNat + 1) := toZMod_injective (by
              rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, toZMod_ofNat, gl_toZMod_eq_natCast_toNat]
              simp only [Nat.cast_add, Nat.cast_one])
            rw [he, gl_ofNat_toNat_eq_of_lt (by unfold Goldilocks.order; omega)]
          have hmeEq : W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
              W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
              (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩) = cMemEnOf (W g) :=
            hme.2.2.2.symm
          have hTailEq : glNetFlowInt
              [(-(W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
                  W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
                  (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩)), tagMem,
                  [W g 1 3 + W g 1 19, W g 2 5, W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9]),
               ((W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
                  W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
                  (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩)) - W g 2 10, tagMem,
                  [W g 1 3 + W g 1 19, W g 1 0 + 1, W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9]),
               (W g 2 10, tagMem, [W g 1 3 + W g 1 19, W g 1 0 + 1, W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4]),
               (W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
                  W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
                  (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩), tagXor, [W g 2 6, 0, W g 2 6]),
               (W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
                  W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
                  (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩), tagXor, [W g 2 7, 0, W g 2 7]),
               (W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
                  W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
                  (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩), tagXor, [W g 2 8, 0, W g 2 8])]
              tagMem tup =
              glNetFlowInt
              [(-(cMemEnOf (W g)), tagMem, [W g 1 3 + W g 1 19, W g 2 5, W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9]),
               (cMemEnOf (W g) - W g 2 10, tagMem, [W g 1 3 + W g 1 19, W g 1 0 + 1, W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9]),
               (W g 2 10, tagMem, [W g 1 3 + W g 1 19, W g 1 0 + 1, W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4]),
               (cMemEnOf (W g), tagXor, [W g 2 6, 0, W g 2 6]),
               (cMemEnOf (W g), tagXor, [W g 2 7, 0, W g 2 7]),
               (cMemEnOf (W g), tagXor, [W g 2 8, 0, W g 2 8])]
              tagMem tup := by rw [hmeEq]
          change glNetFlowInt
              [(-(W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
                  W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
                  (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩)), tagMem,
                  [W g 1 3 + W g 1 19, W g 2 5, W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9]),
               ((W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
                  W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
                  (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩)) - W g 2 10, tagMem,
                  [W g 1 3 + W g 1 19, W g 1 0 + 1, W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9]),
               (W g 2 10, tagMem, [W g 1 3 + W g 1 19, W g 1 0 + 1, W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4]),
               (W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
                  W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
                  (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩), tagXor, [W g 2 6, 0, W g 2 6]),
               (W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
                  W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
                  (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩), tagXor, [W g 2 7, 0, W g 2 7]),
               (W g 2 ⟨9 + (0 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (1 : Fin 8).val, by omega⟩ +
                  W g 2 ⟨9 + (2 : Fin 8).val, by omega⟩ +
                  (W g 2 ⟨9 + (3 : Fin 8).val, by omega⟩ + W g 2 ⟨9 + (4 : Fin 8).val, by omega⟩), tagXor, [W g 2 8, 0, W g 2 8])]
              tagMem tup = _
          rw [hTailEq]
          rcases hme.1 with hEn0 | hEn1
          · have hWr0 : W g 2 10 = 0 := by
              rcases hme.2.1 with h0 | h1; exact h0
              exfalso; have := hme.2.2.1 h1; rw [hEn0] at this; exact absurd this (by decide)
            rw [hEn0, hWr0]; unfold glNetFlowInt
            simp only [show -(0 : Goldilocks) = 0 by decide, show (0 : Goldilocks) - 0 = 0 by decide,
              show ((0 : Goldilocks) = 1) = False by decide, reduceCtorEq, false_and, and_false,
              ↓reduceIte, add_zero, sub_zero]
            apply List.sum_eq_zero; intro x hx
            rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩
            have h1 := (List.mem_filter.mp hit).1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact glSignInt_zero
          · rw [hEn1]
            have hT1 := hTupEq (W g 1 3 + W g 1 19) (W g 2 5) ⟨W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9⟩
            have hT2 := hTupEq (W g 1 3 + W g 1 19) (W g 1 0 + 1) ⟨W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9⟩
            have hT3 := hTupEq (W g 1 3 + W g 1 19) (W g 1 0 + 1) ⟨W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4⟩
            rw [hTs1] at hT2 hT3
            have hNegAdd : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
                (if P then (-1 : ℤ) else 0) + (if Q then (1 : ℤ) else 0) =
                (if Q then (1 : ℤ) else 0) - (if P then (1 : ℤ) else 0) := by
              intro P Q _ _; by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]
            rcases hme.2.1 with hWr0 | hWr1
            · rw [hWr0]
              simp only [glNetFlowInt_cons, show glNetFlowInt [] tagMem tup = 0 from rfl,
                show tagXor ≠ tagMem by decide, show (1 : Goldilocks) - 0 = 1 by decide,
                show ((0 : Goldilocks) = 1) = False by decide, reduceCtorEq, false_and, true_and,
                glSignInt_one, glSignInt_neg_one, glSignInt_zero, ite_self, ↓reduceIte,
                add_zero, zero_add, sub_zero, hT1, hT2]
              exact hNegAdd _ _
            · rw [hWr1]
              simp only [glNetFlowInt_cons, show glNetFlowInt [] tagMem tup = 0 from rfl,
                show tagXor ≠ tagMem by decide, show (1 : Goldilocks) - 1 = 0 by decide,
                reduceCtorEq, false_and, true_and,
                glSignInt_one, glSignInt_neg_one, glSignInt_zero, ite_self, ↓reduceIte,
                add_zero, zero_add, sub_zero, hT1, hT3]
              exact hNegAdd _ _
        · simp [hother (fun _ hi => glBusInTags_ne (cpuIoBusItems_inTags _) (by decide) hi)]
        · simp [hother (fun _ hi => glBusInTags_ne (sRomBusItems_inTags _) (by decide) hi)]
        · -- `.sMem`
          unfold sMemBusItems glNetFlowInt
          have hT0 := hTupEq (W g 0 0) 0 GoldilocksExt5.zero
          have hTF := hTupEq (W g 0 0) (W g 0 3) ⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩
          change [W g 0 0, 0, 0, 0, 0, 0, 0] = tup ↔ (W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v at hT0
          simp only [List.filter_cons, List.filter_nil,
            show tagMemInit ≠ tagMem by decide, show tagXor ≠ tagMem by decide, false_and, decide_false,
            Bool.false_eq_true, ↓reduceIte, true_and, hT0, hTF, reduceCtorEq, add_zero, sub_zero]
          exact gl_two_item_flow
            ((W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v)
            ((W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧ (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v)
            _ _ glSignInt_one glSignInt_neg_one
        · simp [hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]
        · simp [hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]
        · simp [hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]
        · simp [hother (fun _ hi => glBusInTags_ne (msgScheduleBusItems_inTags _ _) (by decide) hi)]
        · simp [hother (fun _ hi => glBusInTags_ne (dMerkleBusItems_inTags _) (by decide) hi)]
        · simp [hother (fun _ hi => glBusInTags_ne (dPackBusItems_inTags _) (by decide) hi)]
        · simp [hother (fun _ hi => glBusInTags_ne (dChainBusItems_inTags _) (by decide) hi)]
        · simp [hother (fun _ hi => glBusInTags_ne (dPubBusItems_inTags _) (by decide) hi)]
      have hSumAll : ∀ (l : List (Fin (2 ^ (m - 2)))),
          (l.map fun g => glNetFlowInt (coreRowBusItems W g) tagMem tup).sum =
          ((l.filter fun g => decide (coreRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v)).length : ℤ) -
          ((l.filter fun g => decide (coreRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
              (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v)).length : ℤ) +
          ((l.filter fun g => decide (coreRowModeOf (W g) = .sCpuMemExt ∧ cMemEnOf (W g) = 1 ∧ (W g 1 3 + W g 1 19).toNat = a ∧
              (W g 1 0).toNat + 1 = ts ∧
              (if W g 2 10 = 1 then (⟨W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4⟩ : GoldilocksExt5)
               else ⟨W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9⟩) = v)).length : ℤ) -
          ((l.filter fun g => decide (coreRowModeOf (W g) = .sCpuMemExt ∧ cMemEnOf (W g) = 1 ∧ (W g 1 3 + W g 1 19).toNat = a ∧
              (W g 2 5).toNat = ts ∧ (⟨W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9⟩ : GoldilocksExt5) = v)).length : ℤ) := by
        intro l
        simp_rw [hRowFlow, ← list_sum_ite_one l]
        induction l with
        | nil => simp
        | cons g tl ih => simp only [List.map_cons, List.sum_cons]; omega
      rw [hSumAll] at h0
      -- Biject the 4 filtered trace counts with the 4 `Fin cfg.memSize` / `Fin N` counts!
      have hC1 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (coreRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ 0 = ts ∧ GoldilocksExt5.zero = v)).length =
          if a < cfg.memSize ∧ ts = 0 ∧ v = GoldilocksExt5.zero then 1 else 0 := by
        by_cases htv : ts = 0 ∧ v = GoldilocksExt5.zero
        · rcases htv with ⟨rfl, rfl⟩
          simp only [and_true]
          exact hSMem.2 a
        · simp only [show ¬(a < cfg.memSize ∧ ts = 0 ∧ v = GoldilocksExt5.zero) from fun h => htv h.2, ↓reduceIte]
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro g _; simp only [decide_eq_true_eq]; rintro ⟨_, _, h1, h2⟩; exact htv ⟨h1.symm, h2.symm⟩
      have hC2 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (coreRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
            (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v)).length =
          ((List.finRange cfg.memSize).filter fun m =>
            decide (m.val = a ∧ finalTs m = ts ∧ finalV m = v)).length := by
        by_cases ha : a < cfg.memSize
        · have h1 := hSMem.2 a; simp only [ha, ↓reduceIte] at h1
          rcases List.length_eq_one_iff.mp h1 with ⟨g0, hg0⟩
          have hmemG0 : gMem ⟨a, ha⟩ = g0 := by
            have hm : gMem ⟨a, ha⟩ ∈ (List.finRange (2 ^ (m - 2))).filter fun g =>
                decide (coreRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a) :=
              List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (hgMemSpec ⟨a, ha⟩)⟩
            rw [hg0, List.mem_singleton] at hm; exact hm
          have hL : ((List.finRange (2 ^ (m - 2))).filter fun g =>
              decide (coreRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
                (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v)) =
              ((List.finRange (2 ^ (m - 2))).filter fun g => decide (coreRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a)).filter
                fun g => decide ((W g 0 3).toNat = ts ∧ (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v) := by
            rw [List.filter_filter]; refine List.filter_congr fun g _ => ?_
            apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h3, h4⟩, ⟨h1, h2⟩⟩, fun ⟨⟨h3, h4⟩, ⟨h1, h2⟩⟩ => ⟨h1, h2, h3, h4⟩⟩
          have hR : ((List.finRange cfg.memSize).filter fun m => decide (m.val = a ∧ finalTs m = ts ∧ finalV m = v)) =
              ((List.finRange cfg.memSize).filter fun m => decide (m.val = a)).filter
                fun m => decide (finalTs m = ts ∧ finalV m = v) := by
            rw [List.filter_filter]; refine List.filter_congr fun m _ => ?_
            apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩
          have hfa : (List.finRange cfg.memSize).filter (fun m : Fin cfg.memSize => decide (m.val = a)) = [⟨a, ha⟩] := by
            have hnd := (List.nodup_finRange cfg.memSize).filter (fun m : Fin cfg.memSize => decide (m.val = a))
            have hmem : (⟨a, ha⟩ : Fin cfg.memSize) ∈
                (List.finRange cfg.memSize).filter (fun m : Fin cfg.memSize => decide (m.val = a)) :=
              List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true rfl⟩
            cases hLs : (List.finRange cfg.memSize).filter (fun m : Fin cfg.memSize => decide (m.val = a)) with
            | nil => rw [hLs] at hmem; cases hmem
            | cons x tl =>
              have hxMem : x ∈ (List.finRange cfg.memSize).filter (fun m : Fin cfg.memSize => decide (m.val = a)) := by
                rw [hLs]; exact List.mem_cons_self
              have hx : x = ⟨a, ha⟩ := Fin.ext (of_decide_eq_true (List.mem_filter.mp hxMem).2)
              subst hx; cases tl with
              | nil => rfl
              | cons y tl' =>
                have hyMem : y ∈ (List.finRange cfg.memSize).filter (fun m : Fin cfg.memSize => decide (m.val = a)) := by
                  rw [hLs]; exact List.mem_cons_of_mem _ List.mem_cons_self
                have hy : y = ⟨a, ha⟩ := Fin.ext (of_decide_eq_true (List.mem_filter.mp hyMem).2)
                subst hy; rw [hLs] at hnd; exact absurd List.mem_cons_self (List.nodup_cons.mp hnd).1
          rw [hL, hg0, ← hmemG0, List.filter_cons, List.filter_nil, hR, hfa, List.filter_cons, List.filter_nil]
          by_cases hc : (W (gMem ⟨a, ha⟩) 0 3).toNat = ts ∧
              (⟨W (gMem ⟨a, ha⟩) 0 7, W (gMem ⟨a, ha⟩) 0 8, W (gMem ⟨a, ha⟩) 0 9,
                W (gMem ⟨a, ha⟩) 0 10, W (gMem ⟨a, ha⟩) 0 11⟩ : GoldilocksExt5) = v <;>
            simp [hc, finalTs, finalV]
        · have h0L : ((List.finRange (2 ^ (m - 2))).filter fun g =>
              decide (coreRowModeOf (W g) = .sMem ∧ (W g 0 0).toNat = a ∧ (W g 0 3).toNat = ts ∧
                (⟨W g 0 7, W g 0 8, W g 0 9, W g 0 10, W g 0 11⟩ : GoldilocksExt5) = v)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro g _; simp only [decide_eq_true_eq]; rintro ⟨h1, h2, _, _⟩
            have hpos : 0 < ((List.finRange (2 ^ (m - 2))).filter fun g' =>
                decide (coreRowModeOf (W g') = .sMem ∧ (W g' 0 0).toNat = a)).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange g, decide_eq_true ⟨h1, h2⟩⟩)
            rw [hSMem.2 a] at hpos; simp only [ha, ↓reduceIte] at hpos; omega
          have h0R : ((List.finRange cfg.memSize).filter fun m =>
              decide (m.val = a ∧ finalTs m = ts ∧ finalV m = v)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro m _; simp only [decide_eq_true_eq]; rintro ⟨h1, _, _⟩; omega
          rw [h0L, h0R]
      -- Biject `Fin (2^(m-2))` filtered `sCpuMemExt` rows with `Fin N` via `gStep`!
      have hBij : ∀ (f : Fin (2 ^ (m - 2)) → Bool),
          (∀ g, f g = true → coreRowModeOf (W g) = .sCpuMemExt) →
          ((List.finRange (2 ^ (m - 2))).filter f).length =
          ((List.finRange N).filter fun s => f (gStep s)).length := by
        intro f hf
        have hinj : ∀ s1 s2 : Fin N, gStep s1 = gStep s2 → s1 = s2 := fun s1 s2 h =>
          Fin.ext (by rw [← hStepVal s1, ← hStepVal s2, h])
        have hperm : ((List.finRange (2 ^ (m - 2))).filter f).Perm
            (((List.finRange N).filter fun s => f (gStep s)).map gStep) := by
          refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
            (((List.nodup_finRange _).filter _).map hinj)).mpr fun g => ?_
          simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_map]
          constructor
          · intro hpg
            have hmd := hf g hpg
            obtain ⟨e, hce⟩ : ∃ e, coreCpuEdge W g = some e := ⟨_, by unfold coreCpuEdge; dsimp only; rw [hmd]⟩
            obtain ⟨hs, hgeq⟩ := hgStepUniq g e hce
            exact ⟨⟨e.1.step, hs⟩, hgeq ▸ hpg, hgeq.symm⟩
          · rintro ⟨s, hps, rfl⟩; exact hps
        rw [hperm.length_eq, List.length_map]
      have hC3 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (coreRowModeOf (W g) = .sCpuMemExt ∧ cMemEnOf (W g) = 1 ∧ (W g 1 3 + W g 1 19).toNat = a ∧
            (W g 1 0).toNat + 1 = ts ∧
            (if W g 2 10 = 1 then (⟨W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4⟩ : GoldilocksExt5)
             else ⟨W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9⟩) = v)).length =
          ((List.finRange N).filter fun s =>
            decide (hasAcc s = true ∧ addr s = a ∧ s.val + 1 = ts ∧ newV s = v)).length := by
        refine (hBij (fun g =>
          decide (coreRowModeOf (W g) = .sCpuMemExt ∧ cMemEnOf (W g) = 1 ∧ (W g 1 3 + W g 1 19).toNat = a ∧
            (W g 1 0).toNat + 1 = ts ∧
            (if W g 2 10 = 1 then (⟨W g 2 0, W g 2 1, W g 2 2, W g 2 3, W g 2 4⟩ : GoldilocksExt5)
             else ⟨W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9⟩) = v)) (fun _ h => (of_decide_eq_true h).1)).trans ?_
        exact congrArg List.length (List.filter_congr fun s _ => by
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, hasAcc, addr, newV, oldV, hStepVal s, and_assoc])
      have hC4 : ((List.finRange (2 ^ (m - 2))).filter fun g =>
          decide (coreRowModeOf (W g) = .sCpuMemExt ∧ cMemEnOf (W g) = 1 ∧ (W g 1 3 + W g 1 19).toNat = a ∧
            (W g 2 5).toNat = ts ∧ (⟨W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9⟩ : GoldilocksExt5) = v)).length =
          ((List.finRange N).filter fun s =>
            decide (hasAcc s = true ∧ addr s = a ∧ prevTs s = ts ∧ oldV s = v)).length := by
        refine (hBij (fun g =>
          decide (coreRowModeOf (W g) = .sCpuMemExt ∧ cMemEnOf (W g) = 1 ∧ (W g 1 3 + W g 1 19).toNat = a ∧
            (W g 2 5).toNat = ts ∧ (⟨W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9⟩ : GoldilocksExt5) = v))
          (fun _ h => (of_decide_eq_true h).1)).trans ?_
        exact congrArg List.length (List.filter_congr fun s _ => by
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, hasAcc, addr, prevTs, oldV, and_assoc])
      rw [hC1, hC2, hC3, hC4] at h0
      omega
    · -- `a ≥ Goldilocks.order ∨ ts ≥ Goldilocks.order`: ALL 4 counts are `0`!
      have h1 : (if a < cfg.memSize ∧ ts = 0 ∧ v = GoldilocksExt5.zero then (1 : ℕ) else 0) = 0 := by
        split_ifs with h; · exfalso; exact hOrd ⟨by unfold Goldilocks.order; omega, by rw [h.2.1]; unfold Goldilocks.order; decide⟩
        · rfl
      have h2 : ((List.finRange N).filter fun s =>
          decide (hasAcc s = true ∧ addr s = a ∧ s.val + 1 = ts ∧ newV s = v)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro s _; simp only [decide_eq_true_eq]; rintro ⟨hs, ha, hts, _⟩
        have hmd := (of_decide_eq_true hs).1
        obtain ⟨e, hce⟩ : ∃ e, coreCpuEdge W (gStep s) = some e := ⟨_, by unfold coreCpuEdge; dsimp only; rw [hmd]⟩
        have hStepEq : e.1.step = (W (gStep s) 1 0).toNat := by
          unfold coreCpuEdge at hce; dsimp only at hce; rw [hmd] at hce; cases Option.some.inj hce; rfl
        have hStLt : s.val < 2 ^ 24 := by
          rw [← hStepVal s, ← hStepEq]
          exact (core_cpuRow_base_and_rpc C prog hProgOk hCfgLen hCfgDig hNoColl hce).2.1
        exact hOrd ⟨ha ▸ Goldilocks.toNat_lt_order _, by unfold Goldilocks.order; omega⟩
      have h3 : ((List.finRange cfg.memSize).filter fun m =>
          decide (m.val = a ∧ finalTs m = ts ∧ finalV m = v)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro m _; simp only [decide_eq_true_eq]; rintro ⟨ha, hts, _⟩
        exact hOrd ⟨by unfold Goldilocks.order; omega, hts ▸ Goldilocks.toNat_lt_order _⟩
      have h4 : ((List.finRange N).filter fun s =>
          decide (hasAcc s = true ∧ addr s = a ∧ prevTs s = ts ∧ oldV s = v)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro s _; simp only [decide_eq_true_eq]; rintro ⟨_, ha, hts, _⟩
        exact hOrd ⟨ha ▸ Goldilocks.toNat_lt_order _, hts ▸ Goldilocks.toNat_lt_order _⟩
      rw [h1, h2, h3, h4]
  -- Step 4: Invoke `offline_ram_mem_sound` + `replay_reads_noop`!
  obtain ⟨hAddrLt, hOldEq⟩ :=
    offline_ram_mem_sound GoldilocksExt5.zero cfg.memSize N hasAcc addr prevTs oldV newV
      hprevLeS finalTs finalV hMemBal
  have hWrSub : ∀ s : Fin N, isWr s = true → hasAcc s = true := fun s hw => by
    obtain ⟨hmd, h10⟩ := of_decide_eq_true hw
    exact decide_eq_true ⟨hmd, (hMeOhSpec (gStep s) hmd).2.2.1 h10⟩
  have hReadKeep : ∀ s : Fin N, hasAcc s = true → isWr s = false → newV s = oldV s := fun s hs hnw => by
    have hmd := (of_decide_eq_true hs).1
    have hne10 : W (gStep s) 2 10 ≠ 1 := fun h10 => by
      have : isWr s = true := decide_eq_true ⟨hmd, h10⟩; rw [hnw] at this; cases this
    simp [newV, hne10]
  have hNoop := replay_reads_noop GoldilocksExt5.zero N hasAcc isWr addr oldV newV hWrSub hReadKeep hOldEq
  refine ⟨?_, ?_⟩
  · intro entry hmem hsMe hEn
    rcases entry with ⟨u, v, w⟩
    rcases List.mem_filterMap.mp hmem with ⟨g, _, hce⟩
    have hwEq := (coreCpuEdge_lt hce).2.2.2.2; subst hwEq
    have hmd : coreRowModeOf (W g) = .sCpuMemExt := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.1.mp hsMe
    obtain ⟨hs, hgeq⟩ := hgStepUniq g _ hce
    have hacc : hasAcc ⟨u.step, hs⟩ = true := decide_eq_true ⟨hgeq ▸ hmd, hgeq ▸ hEn⟩
    have hlt := hAddrLt ⟨u.step, hs⟩ hacc
    dsimp only [addr] at hlt; rw [← hgeq] at hlt
    exact ⟨hlt, (hPrevTsLe g hmd hEn).2⟩
  · intro hist u v w hmem hsMe hEn hlen hhist
    rcases List.mem_filterMap.mp hmem with ⟨g, _, hce⟩
    have hwEq := (coreCpuEdge_lt hce).2.2.2.2; subst hwEq
    have hmd : coreRowModeOf (W g) = .sCpuMemExt := (C.mode_iff g).2.2.2.2.2.2.2.2.2.2.1.mp hsMe
    obtain ⟨hs, hgeq⟩ := hgStepUniq g _ hce
    have hacc : hasAcc ⟨u.step, hs⟩ = true := decide_eq_true ⟨hgeq ▸ hmd, hgeq ▸ hEn⟩
    have hAddrG : addr ⟨u.step, hs⟩ = (W g 1 3 + W g 1 19).toNat := by dsimp only [addr]; rw [← hgeq]
    have hOldG : oldV ⟨u.step, hs⟩ = ⟨W g 0 5, W g 0 6, W g 0 7, W g 0 8, W g 0 9⟩ := by dsimp only [oldV]; rw [← hgeq]
    have hold := hOldEq ⟨u.step, hs⟩ hacc
    rw [hNoop u.step (le_of_lt hs) (addr ⟨u.step, hs⟩), hAddrG, hOldG] at hold
    rw [hold]
    -- Show `hist = (List.finRange u.step).map (fun k => unique row at step k)`!
    have hElem : ∀ (k : Fin u.step),
        let sk : Fin N := ⟨k.val, lt_trans k.isLt hs⟩
        let e := hist[k.val]'(by omega)
        (if isWr sk && addr sk == (W g 1 3 + W g 1 19).toNat then newV sk else GoldilocksExt5.zero) =
          (if selCpuMemExt e.2.2 == 1 && e.2.2 2 10 == 1 && (e.2.2 1 3 + e.2.2 1 19).toNat == (W g 1 3 + W g 1 19).toNat then
            e.1.e else GoldilocksExt5.zero) ∧
        (isWr sk = (selCpuMemExt e.2.2 == 1 && e.2.2 2 10 == 1)) ∧
        (addr sk = (e.2.2 1 3 + e.2.2 1 19).toNat) ∧
        (isWr sk = true → newV sk = e.1.e) := fun k => by
      have hk := hhist k.val (by omega)
      have hceK := hRowOfStep_unique (hist[k.val]'(by omega)) hk.1 (by rw [hk.2]; exact lt_trans k.isLt hs)
      have hkStep : (hist[k.val]'(by omega)).1.step = k.val := hk.2
      have hfinEq : (⟨k.val, lt_trans k.isLt hs⟩ : Fin N) =
          ⟨(hist[k.val]'(by omega)).1.step, by rw [hk.2]; exact lt_trans k.isLt hs⟩ := Fin.ext hkStep.symm
      have hceK' : coreCpuEdge W (gStep ⟨k.val, lt_trans k.isLt hs⟩) = some (hist[k.val]'(by omega)) := by
        rw [hfinEq]; exact hceK
      have hwK : (hist[k.val]'(by omega)).2.2 = W (gStep ⟨k.val, lt_trans k.isLt hs⟩) :=
        (coreCpuEdge_lt hceK').2.2.2.2
      have hIsWr : isWr ⟨k.val, lt_trans k.isLt hs⟩ =
          (selCpuMemExt (hist[k.val]'(by omega)).2.2 == 1 && (hist[k.val]'(by omega)).2.2 2 10 == 1) := by
        rw [hwK]
        apply Bool.eq_iff_iff.mpr
        simp only [isWr, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
          (C.mode_iff (gStep ⟨k.val, lt_trans k.isLt hs⟩)).2.2.2.2.2.2.2.2.2.2.1]
      have hAd : addr ⟨k.val, lt_trans k.isLt hs⟩ =
          ((hist[k.val]'(by omega)).2.2 1 3 + (hist[k.val]'(by omega)).2.2 1 19).toNat := by
        dsimp only [addr]; rw [hwK]
      have hNv : isWr ⟨k.val, lt_trans k.isLt hs⟩ = true → newV ⟨k.val, lt_trans k.isLt hs⟩ = (hist[k.val]'(by omega)).1.e := fun hw => by
        obtain ⟨hmdK, h10K⟩ := of_decide_eq_true hw
        dsimp only [newV]; simp only [h10K, ↓reduceIte]
        unfold coreCpuEdge at hceK'; dsimp only at hceK'; rw [hmdK] at hceK'
        have := Option.some.inj hceK'; rw [← this]
      refine ⟨?_, hIsWr, hAd, hNv⟩
      rw [← hIsWr, ← hAd]
      cases hw : isWr ⟨k.val, lt_trans k.isLt hs⟩
      · simp
      · simp only [Bool.true_and, hNv hw]
    -- Conclude equality of the two `foldl`s over `List.finRange u.step` vs `hist`!
    have hHistEq : hist = (List.finRange u.step).map fun k : Fin u.step => hist[k.val]'(by omega) :=
      List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => by simp
    let stepFn : GoldilocksExt5 → (CpuExecVertex × CpuExecVertex × MacroRow Goldilocks) → GoldilocksExt5 :=
      fun acc e =>
        if selCpuMemExt e.2.2 == 1 && e.2.2 2 10 == 1 && (e.2.2 1 3 + e.2.2 1 19).toNat == (W g 1 3 + W g 1 19).toNat then
          e.1.e else acc
    have hRhsFold : hist.foldl stepFn GoldilocksExt5.zero =
        (List.finRange u.step).foldl (fun acc k => stepFn acc (hist[k.val]'(by omega))) GoldilocksExt5.zero := by
      have h1 : ∀ (l : List (Fin u.step)) (init : GoldilocksExt5),
          (l.map fun k : Fin u.step => hist[k.val]'(by omega)).foldl stepFn init =
          l.foldl (fun acc k => stepFn acc (hist[k.val]'(by omega))) init := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a tl ih => intro init; exact ih (stepFn init (hist[a.val]'(by omega)))
      exact (congrArg (List.foldl stepFn GoldilocksExt5.zero) hHistEq).trans (h1 _ _)
    dsimp only
    change _ = hist.foldl stepFn GoldilocksExt5.zero
    rw [hRhsFold]
    have hFoldEq : ∀ (l : List (Fin u.step)) (init : GoldilocksExt5),
        l.foldl (fun acc k =>
          let sk : Fin N := ⟨k.val, lt_trans k.isLt hs⟩
          if isWr sk && addr sk == (W g 1 3 + W g 1 19).toNat then newV sk else acc) init =
        l.foldl (fun acc k => stepFn acc (hist[k.val]'(by omega))) init := by
      intro l; induction l with
      | nil => intro _; simp only [List.foldl_nil]
      | cons k tl ih =>
        intro init
        simp only [List.foldl_cons]
        have hk := hElem k
        have hstepEq : (let sk : Fin N := ⟨k.val, lt_trans k.isLt hs⟩
            if isWr sk && addr sk == (W g 1 3 + W g 1 19).toNat then newV sk else init) =
            stepFn init (hist[k.val]'(by omega)) := by
          dsimp only [stepFn]; rw [← hk.2.1, ← hk.2.2.1]
          cases hw : isWr ⟨k.val, lt_trans k.isLt hs⟩
          · rw [Bool.false_and]; rfl
          · rw [Bool.true_and, hk.2.2.2 hw]
        rw [hstepEq]; exact ih _
    exact hFoldEq (List.finRange u.step) GoldilocksExt5.zero

/-- **Master `CoreAirBusCtx` → Concrete `ChronCoreChipAirV2Trace` Extraction Theorem:** -/
noncomputable def coreAirBusCtx_extract_trace {m : ℕ} {W : Fin (2 ^ (m - 2)) → MacroRow Goldilocks}
    {cfg : CoreProgramConfig} {innerVk claim : Digest64}
    (C : CoreAirBusCtx m W (hop3SignedPubEntries cfg innerVk claim))
    (hValid : cfg.isValid = true)
    (prog : Array VmInstr) (hProgOk : coreProgOk prog)
    (hCfgLen : cfg.romLen = prog.size)
    (hCfgDig : cfg.progRomDigest64 = progRomDigest64 prog)
    (hNoColl : ¬ BadCoreRomHash W prog) :
    ChronCoreChipAirV2Trace prog (hop3PubIoMap innerVk claim) cfg where
  cfgValid := hValid
  progLenEq := hCfgLen.symm
  packTable := packTableOfTrace W (fun g => C.toSharedBlake2b.isSM g 0)
  b2Table := b2TableOfTrace W
  cpuRows := (List.finRange (2 ^ (m - 2))).filterMap (coreCpuEdge W)
  cpuRows_valid := fun entry hmem => by
    rcases entry with ⟨u, v, w⟩
    rcases List.mem_filterMap.mp hmem with ⟨g, _, hce⟩
    have hb := core_cpuRow_base_and_rpc C prog hProgOk hCfgLen hCfgDig hNoColl hce
    have hram := (core_offline_ram_sound C hValid prog hProgOk hCfgLen hCfgDig hNoColl).1
    refine ⟨hb.1, hb.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
    rcases hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with hAlu | ⟨hMe1, hA0, hI0, hu, hv, hDt⟩ | hIo
    · exact Or.inl hAlu
    · refine Or.inr (Or.inl ⟨hMe1, hA0, hI0, hu, hv, fun hEn => ?_⟩)
      have hba := hram (u, v, w) hmem hMe1 hEn
      obtain ⟨dt0, dt1, dt2, h0, h1, h2, e6, e7, e8⟩ := hDt hEn
      exact ⟨hba.1, dt0, dt1, dt2, h0, h1, h2, e6, e7, e8, hba.2⟩
    · exact Or.inr (Or.inr hIo)
  cpu_flow_init := (core_cpuExec_flow_sound C).1
  cpu_flow_halt := (core_cpuExec_flow_sound C).2.1
  cpu_flow_mid := (core_cpuExec_flow_sound C).2.2
  mem_consistent := (core_offline_ram_sound C hValid prog hProgOk hCfgLen hCfgDig hNoColl).2

/-! ## 3. End-to-End `Hop 3` Verifier Acceptance → Concrete `ChronCoreChipAirV2Trace` & `runMicroVm` -/

/-- Explicit quantified non-WHIR bad event for a transparent `Hop 3` `CoreChipAir` v2 transcript
`(W, airWit, gkrChain)`: union of `BadShiftBatchTrans`, `BadOuterAirTrans`, `BadGkrTransChain`,
`BadLogUpAlpha`, `BadLogUpBeta`, and `BadCoreRomHash`. -/
def BadCoreAirTransTranscript {H : WhirHashOracle} {p : WhirParams}
    {cfg : CoreProgramConfig} {innerVk claim : Digest64} {outer : OuterAirTransparentResult}
    (prog : Array VmInstr)
    (W : Fin (2 ^ (p.logNumRows - 2)) → MacroRow Goldilocks)
    (wit : AirSectionTransWitness H evalCoreBankedAirResidual evalCore16LogupLeaves
      p (hop3PubIoBytes innerVk claim) (hop3SignedPubEntries cfg innerVk claim) outer)
    (den0 : GoldilocksExt5)
    (chain : GkrTransChain 0 (gkrLayerSchedule (p.logNumRows + 2)).toList
      #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen) : Prop :=
  BadShiftBatchTrans wit.hm W (macroRowToModel wit.wCur) (shiftInToModel wit.wShift)
    (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.zHi)
    wit.z0.toModel wit.z1.toModel wit.muA.toModel wit.muB.toModel wit.muC.toModel wit.muD.toModel
    wit.gammaSh.toModel wit.trSh ∨
  BadOuterAirTrans coreChipV2ResidualCount
    (coreAirEvalFn W wit.zeta)
    (coreLeafNumFn W wit.alphaLu wit.betaBus (wit.rLu.extract 0 4))
    (coreLeafDenFn W wit.alphaLu wit.betaBus (wit.rLu.extract 0 4))
    (coreResRowsFn W)
    wit.vNum.toModel wit.vDen.toModel
    (Qrom.arrayToFinExt5 (p.logNumRows - 2) (wit.rLu.extract 4 wit.rLu.size))
    (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.tauHi)
    wit.zeta.toModel wit.lamNum.toModel wit.lamDen.toModel wit.trAir ∨
  BadGkrTransChain chain
    (castCube (by simp [(gkrLayerSchedule_valid (p.logNumRows + 2)).2])
      (flattenLeafTable (by have := wit.hm; omega) (coreLeafNumTable wit.alphaLu wit.betaBus W)))
    (castCube (by simp [(gkrLayerSchedule_valid (p.logNumRows + 2)).2])
      (flattenLeafTable (by have := wit.hm; omega) (coreLeafDenTable wit.alphaLu wit.betaBus W))) ∨
  BadLogUpAlpha
    ((coreTraceBusItems W).map GlBusItem.toModel ++ negSignedPubBusItems (hop3SignedPubEntries cfg innerVk claim))
    wit.alphaLu.toModel ∨
  BadLogUpBeta
    ((coreTraceBusItems W).map GlBusItem.toModel ++ negSignedPubBusItems (hop3SignedPubEntries cfg innerVk claim))
    wit.alphaLu.toModel wit.betaBus.toModel ∨
  BadCoreRomHash W prog

private theorem hop3SignedPubEntries_len_le (cfg : CoreProgramConfig) (innerVk claim : Digest64) :
    (hop3SignedPubEntries cfg innerVk claim).size ≤ 32 := by
  unfold hop3SignedPubEntries microVmBoundaryEntries digest64SignedPubEntries digest64PubIoTuples
  simp

private theorem hop3SignedPubEntries_tags (cfg : CoreProgramConfig) (innerVk claim : Digest64) :
    ∀ e ∈ (hop3SignedPubEntries cfg innerVk claim).toList,
      e.tag = tagRomChain ∨ e.tag = tagMemInit ∨ e.tag = tagCpuExec ∨ e.tag = tagPubIo := by
  intro e he
  unfold hop3SignedPubEntries microVmBoundaryEntries at he
  simp only [Array.toList_append, List.mem_append] at he
  rcases he with (h1 | h2) | (h3 | h4)
  · unfold digest64SignedPubEntries at h1; rw [Array.toList_map] at h1
    rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; exact Or.inr (Or.inr (Or.inr rfl))
  · unfold digest64SignedPubEntries at h2; rw [Array.toList_map] at h2
    rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; exact Or.inr (Or.inr (Or.inr rfl))
  · unfold digest64SignedPubEntries at h3; rw [Array.toList_map] at h3
    rcases List.mem_map.mp h3 with ⟨_, _, rfl⟩; exact Or.inr (Or.inr (Or.inr rfl))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Master `Hop 3` Boundary 1 Extraction Theorem (`extract_coreChipAirV2Trace_of_verifyBoundHop3`):**
Whenever `verifyBoundHop3TransparentForProgWith H cfg p innerVk claim env = true` with `p.logNumRows ≤ 27`,
a committed WHIR opening `ExistsValidWhirOpeningTransparent D p rc0 outer.zWhir outer.targets outer.root0`
(with `rc0.cert.d ≤ rc0.cert.thrLo`), and a well-formed guest program `prog` matching `(cfg.romLen, cfg.progRomDigest64)`:
EITHER one of the explicitly bounded non-WHIR bad events (`BadCoreAirTransTranscript`) occurs on the extracted
base-field trace `W`, OR **`W` directly constructs a concrete `ChronCoreChipAirV2Trace prog (hop3PubIoMap innerVk claim) cfg`**! -/
theorem extract_coreChipAirV2Trace_of_verifyBoundHop3
    {H : WhirHashOracle} {D : WhirQromX → Option WhirQromY} {p : WhirParams} {rc0 : WhirMCA.WhirRoundCert}
    {cfg : CoreProgramConfig} {innerVk claim : Digest64} {env : ByteArray}
    (prog : Array VmInstr)
    (hmLe : p.logNumRows ≤ 27) (hd : rc0.cert.d ≤ rc0.cert.thrLo)
    (hProgOk : coreProgOk prog) (hCfgLen : cfg.romLen = prog.size)
    (hCfgDig : cfg.progRomDigest64 = progRomDigest64 prog)
    (hAccept : verifyBoundHop3TransparentForProgWith H cfg p innerVk claim env = true)
    (hOpen : ∀ (airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
      unpackAirEnvelope env .transparent = some (airSection, whirBody) →
      verifyAirSectionTransparentWith H p
        (hop3PubIoBytes innerVk claim) (hop3SignedPubEntries cfg innerVk claim) airSection = some outer →
      extractWhirRoot0 whirBody = some outer.root0 →
      Cryptix.CertiWHIR.verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody = true →
      ExistsValidWhirOpeningTransparent D p rc0 outer.zWhir outer.targets outer.root0) :
    ∃ (outer : OuterAirTransparentResult)
      (W : Fin (2 ^ (p.logNumRows - 2)) → MacroRow Goldilocks)
      (wit : AirSectionTransWitness H evalCoreBankedAirResidual evalCore16LogupLeaves
        p (hop3PubIoBytes innerVk claim) (hop3SignedPubEntries cfg innerVk claim) outer)
      (den0 : GoldilocksExt5)
      (chain : GkrTransChain 0 (gkrLayerSchedule (p.logNumRows + 2)).toList
        #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
      BadCoreAirTransTranscript prog W wit den0 chain ∨
      Nonempty (ChronCoreChipAirV2Trace prog (hop3PubIoMap innerVk claim) cfg) := by
  obtain ⟨_, _, _, hCfgValid, airSection, whirBody, outer, hUnp, hAir, hRoot, hWhir⟩ :=
    verifyBoundHop3TransparentForProgWith_binds_root0_and_whir H cfg p innerVk claim env hAccept
  obtain ⟨wit⟩ := verifyAirSectionTransparentWithSpec_unpack _ _ _ _ _ _ _ _ hAir
  obtain ⟨den0, hdenNe, _, ⟨chain⟩⟩ := verifyGkrLogupTransparentWith_unpack _ _ _ _ _ _ _ _ _ _ wit.hgkr
  have hOp := hOpen airSection whirBody outer hUnp hAir hRoot hWhir
  obtain ⟨W, hWtargets⟩ := extract_baseField_trace_transparent (by have := wit.hm; omega) hd hOp
  refine ⟨outer, W, wit, den0, chain, ?_⟩
  by_cases hBad : BadCoreAirTransTranscript prog W wit den0 chain
  · exact Or.inl hBad
  · right
    have hNotSh : ¬ BadShiftBatchTrans wit.hm W (macroRowToModel wit.wCur) (shiftInToModel wit.wShift)
        (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.zHi)
        wit.z0.toModel wit.z1.toModel wit.muA.toModel wit.muB.toModel wit.muC.toModel wit.muD.toModel
        wit.gammaSh.toModel wit.trSh := fun h => hBad (Or.inl h)
    have hNotAir : ¬ BadOuterAirTrans coreChipV2ResidualCount
        (coreAirEvalFn W wit.zeta)
        (coreLeafNumFn W wit.alphaLu wit.betaBus (wit.rLu.extract 0 4))
        (coreLeafDenFn W wit.alphaLu wit.betaBus (wit.rLu.extract 0 4))
        (coreResRowsFn W)
        wit.vNum.toModel wit.vDen.toModel
        (Qrom.arrayToFinExt5 (p.logNumRows - 2) (wit.rLu.extract 4 wit.rLu.size))
        (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.tauHi)
        wit.zeta.toModel wit.lamNum.toModel wit.lamDen.toModel wit.trAir :=
      fun h => hBad (Or.inr (Or.inl h))
    have hNotGkr : ¬ BadGkrTransChain chain
        (castCube (by simp [(gkrLayerSchedule_valid (p.logNumRows + 2)).2])
          (flattenLeafTable (by have := wit.hm; omega) (coreLeafNumTable wit.alphaLu wit.betaBus W)))
        (castCube (by simp [(gkrLayerSchedule_valid (p.logNumRows + 2)).2])
          (flattenLeafTable (by have := wit.hm; omega) (coreLeafDenTable wit.alphaLu wit.betaBus W))) :=
      fun h => hBad (Or.inr (Or.inr (Or.inl h)))
    have hNotAlpha : ¬ BadLogUpAlpha
        ((coreTraceBusItems W).map GlBusItem.toModel ++ negSignedPubBusItems (hop3SignedPubEntries cfg innerVk claim))
        wit.alphaLu.toModel := fun h => hBad (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hNotBeta : ¬ BadLogUpBeta
        ((coreTraceBusItems W).map GlBusItem.toModel ++ negSignedPubBusItems (hop3SignedPubEntries cfg innerVk claim))
        wit.alphaLu.toModel wit.betaBus.toModel := fun h => hBad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hNotRom : ¬ BadCoreRomHash W prog :=
      fun h => hBad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    -- Stage 1B: Shift-batching extracts `wCur = mleMacroRow W zHi ∧ wShift = mleShiftIn W zHi`!
    obtain ⟨hwCur, hwShift⟩ := shiftBatch_extract_transparent wit.hm
      (fun c => by simpa [Qrom.arrayToFinExt5] using hWtargets c)
      wit.hShChk wit.hShChals wit.hShClm hNotSh
    -- Stage 1C: Outer degree-5 AIR sumcheck extracts exact base-field residuals = 0 + GKR leaf boundaries!
    have hrSlotSz : (wit.rLu.extract 0 4).size = 4 := by simp [Array.size_extract, wit.hrLuSz]; have := wit.hm; omega
    obtain ⟨hRes0, hvN, hvD⟩ := coreChipV2_outer_air_extract_transparent W
      wit.alphaLu wit.betaBus wit.vNum wit.vDen wit.zeta wit.lamNum wit.lamDen
      (wit.rLu.extract 0 4) hrSlotSz
      (Qrom.arrayToFinExt5 (p.logNumRows - 2) (wit.rLu.extract 4 wit.rLu.size))
      (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.tauHi)
      (Qrom.arrayToFinExt5 (p.logNumRows - 2) wit.zHi)
      wit.wCur wit.wShift hwCur hwShift wit.zHi wit.hzHiSz rfl
      wit.luNum wit.luDen wit.hLeaves wit.trAir wit.hAirChk wit.hAirChals wit.hAirClm hNotAir
    -- Stage 1D/1E: GKR + LogUp extracts `Model.Balanced`!
    have hBalRaw := coreChipV2_gkr_logup_extract_transparent wit.hm W
      wit.alphaLu wit.betaBus wit.pubRat den0 wit.vNum wit.vDen (hop3SignedPubEntries cfg innerVk claim)
      wit.rLu wit.hrLuSz wit.hpubRat hdenNe chain hRes0 hvN hvD hNotGkr hNotAlpha hNotBeta
    have hBF := hop3SignedPubEntries_isBaseField cfg innerVk claim
    have hBal : Cryptix.CertiFRI.Stark.Model.Balanced
        ((coreTraceBusItems W ++ negSignedPubGlItems (hop3SignedPubEntries cfg innerVk claim)).map GlBusItem.toModel) := by
      rw [List.map_append, negSignedPubGlItems_toModel _ hBF]; exact hBalRaw
    -- Stage 1F/1G: Build `CoreAirBusCtx` and extract concrete `ChronCoreChipAirV2Trace`!
    let C : CoreAirBusCtx p.logNumRows W (hop3SignedPubEntries cfg innerVk claim) :=
      { hm_ge := wit.hm, hm_le := hmLe,
        hPubLen := hop3SignedPubEntries_len_le cfg innerVk claim,
        hPubBF := hBF,
        hPubTags := hop3SignedPubEntries_tags cfg innerVk claim,
        hRes := hRes0,
        hBal := hBal }
    exact ⟨coreAirBusCtx_extract_trace C hCfgValid prog hProgOk hCfgLen hCfgDig hNotRom⟩

/-- **End-to-End `Hop 3` Verifier Acceptance → `runMicroVm = some true` (Non-Bad Transcript Theorem):** -/
theorem verifyBoundHop3_implies_runMicroVm
    {H : WhirHashOracle} {D : WhirQromX → Option WhirQromY} {p : WhirParams} {rc0 : WhirMCA.WhirRoundCert}
    {cfg : CoreProgramConfig} {innerVk claim : Digest64} {env : ByteArray}
    (prog : Array VmInstr)
    (hmLe : p.logNumRows ≤ 27) (hd : rc0.cert.d ≤ rc0.cert.thrLo)
    (hProgOk : coreProgOk prog) (hCfgLen : cfg.romLen = prog.size)
    (hCfgDig : cfg.progRomDigest64 = progRomDigest64 prog)
    (hAccept : verifyBoundHop3TransparentForProgWith H cfg p innerVk claim env = true)
    (hOpen : ∀ (airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
      unpackAirEnvelope env .transparent = some (airSection, whirBody) →
      verifyAirSectionTransparentWith H p
        (hop3PubIoBytes innerVk claim) (hop3SignedPubEntries cfg innerVk claim) airSection = some outer →
      extractWhirRoot0 whirBody = some outer.root0 →
      Cryptix.CertiWHIR.verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody = true →
      ExistsValidWhirOpeningTransparent D p rc0 outer.zWhir outer.targets outer.root0) :
    (∃ (outer : OuterAirTransparentResult)
      (W : Fin (2 ^ (p.logNumRows - 2)) → MacroRow Goldilocks)
      (wit : AirSectionTransWitness H evalCoreBankedAirResidual evalCore16LogupLeaves
        p (hop3PubIoBytes innerVk claim) (hop3SignedPubEntries cfg innerVk claim) outer)
      (den0 : GoldilocksExt5)
      (chain : GkrTransChain 0 (gkrLayerSchedule (p.logNumRows + 2)).toList
        #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
      BadCoreAirTransTranscript prog W wit den0 chain) ∨
    (∃ (tape : VmTape) (steps : Nat),
      runMicroVm prog (hop3PubIoMap innerVk claim) cfg.memSize (steps + 1) tape = some true) := by
  obtain ⟨outer, W, wit, den0, chain, hRes⟩ :=
    extract_coreChipAirV2Trace_of_verifyBoundHop3 prog hmLe hd hProgOk hCfgLen hCfgDig hAccept hOpen
  rcases hRes with hBad | hT
  · exact Or.inl ⟨outer, W, wit, den0, chain, hBad⟩
  · obtain ⟨T⟩ := hT
    exact Or.inr (chron_microVm_air_sound T)

/-! ## 4. Strict Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.chron_microVm_air_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chron_microVm_air_sound

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.coreAirBusCtx_extract_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coreAirBusCtx_extract_trace

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.extract_coreChipAirV2Trace_of_verifyBoundHop3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extract_coreChipAirV2Trace_of_verifyBoundHop3

/--
info: 'Cryptix.CertiWHIR.Exec.TraceExtract.verifyBoundHop3_implies_runMicroVm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyBoundHop3_implies_runMicroVm

end Cryptix.CertiWHIR.Exec.TraceExtract
