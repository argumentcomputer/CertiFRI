import Cryptix.CertiWHIR.Hop3Air
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.DagFlow
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound.CoreChipCpu

/-!
# Master `CoreChipAir` v2 Soundness (`microVm_air_sound`) & Compositional `Hop 4` → `Hop 3` Bridge
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop4AirSound

open Polynomial Finset Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3
  Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark.Model
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.Ext5Air
  Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Blake2b512AirSound
open scoped BigOperators

/-! ### 3.4 Master `CoreChipAir` v2 Soundness Theorem (`microVm_air_sound`) -/

/-- Discrete `TAG_CPU_EXEC` vertex `(step, pc, r0..r3, e0..e4)` for DAG flow extraction. -/
structure CpuExecVertex where
  step : Nat
  pc   : Nat
  r0   : Goldilocks
  r1   : Goldilocks
  r2   : Goldilocks
  r3   : Goldilocks
  e    : GoldilocksExt5
  deriving DecidableEq

/-- Initial `TAG_CPU_EXEC` vertex `(0, 0, 0..0)` (boundary `-1` in `pub_rat`). -/
def CpuExecVertex.init : CpuExecVertex :=
  ⟨0, 0, 0, 0, 0, 0, GoldilocksExt5.zero⟩

/-- Terminal `TAG_CPU_EXEC` vertex `(0, 0xFFFF, 0..0)` (boundary `+1` in `pub_rat`). -/
def CpuExecVertex.halt : CpuExecVertex :=
  ⟨0, pcHaltSentinel, 0, 0, 0, 0, GoldilocksExt5.zero⟩

/-- Extracted `CoreChipAir` v2 execution trace bundle for a pinned program `(prog, cfg)` and
public I/O `pubIo`.

**Explicit Proof Boundary:** This structure packages the row-level algebraic residuals
(`cpuSharedResiduals`, `cpuAluResiduals`, `cpuMemExtResiduals`, `cpuIoResiduals`) together with
the bus-extracted invariants (`TAG_CPU_EXEC` DAG flow, ROM instruction equality from `s_Rom` +
`d_chain` + `d_pub` + ROM CR, coprocessor RPC tables `packTable`/`b2Table`, and chronological
`mem_consistent`). Extracting a `CoreChipAirV2Trace` from a raw accepting `air_section` proof is
an explicit proof boundary; conditioned on it, `microVm_air_sound` unconditionally proves that
`runMicroVm prog pubIo cfg.memSize (steps + 1) tape = some true`. -/
structure CoreChipAirV2Trace (prog : Array VmInstr) (pubIo : PubIoMap) (cfg : CoreProgramConfig) where
  cfgValid  : cfg.isValid = true
  progLenEq : prog.size = cfg.romLen
  /-- Witnessed coprocessor oracle tables extracted from balanced `TAG_U64_PACK` & `B2Fin` (`TAG_B2_OUT`). -/
  packTable : Nat → UInt64 × UInt64
  b2Table   : Nat → Digest64
  /-- Active `s_CPU` execution macro-rows `(cur, next, row, witScalar, witExt5)`. -/
  cpuRows   : List (CpuExecVertex × CpuExecVertex × MacroRow Goldilocks)
  /-- Every active `s_CPU` row satisfies `coreChipV2Residuals` (in particular `cpuShared` + its chip's residuals)
  and is one of `s_CpuAlu`, `s_CpuMemExt`, `s_CpuIo`. -/
  cpuRows_valid : ∀ entry ∈ cpuRows,
    let (u, v, w) := entry
    u.pc < prog.size ∧ u.step < 2 ^ 24 ∧
    (∀ r ∈ cpuSharedResiduals w, r = Goldilocks.zero) ∧
    (∀ r ∈ cpuAluResiduals w, r = Goldilocks.zero) ∧
    (∀ r ∈ cpuMemExtResiduals w, r = Goldilocks.zero) ∧
    (∀ r ∈ cpuIoResiduals w, r = Goldilocks.zero) ∧
    w 1 0 = Goldilocks.ofNat u.step ∧ w 1 1 = Goldilocks.ofNat u.pc ∧
    w 1 2 = u.r0 ∧ w 1 3 = u.r1 ∧ w 1 4 = u.r2 ∧ w 1 5 = u.r3 ∧
    -- Fetched instruction equals `prog[u.pc]` (authenticated by `s_Rom` + `d_chain` + `d_pub` + ROM CR!)
    (let ins := prog[u.pc]!
     w 1 15 = Goldilocks.ofNat ins.op ∧ w 1 16 = Goldilocks.ofNat ins.a0 ∧
     w 1 17 = Goldilocks.ofNat ins.a1 ∧ w 1 18 = Goldilocks.ofNat ins.a2 ∧
     w 1 19 = ins.imm ∧ ins.op < 256 ∧ ins.a0 < 256 ∧ ins.a1 < 256 ∧ ins.a2 < 256) ∧
    -- Next vertex matches Bank 1 `pc_next, r_next, step_next` (all `< Goldilocks.order`)
    v.pc < Goldilocks.order ∧ v.step < Goldilocks.order ∧
    w 1 6 = Goldilocks.ofNat v.pc ∧
    w 1 7 = v.r0 ∧ w 1 8 = v.r1 ∧ w 1 9 = v.r2 ∧ w 1 10 = v.r3 ∧
    w 1 11 = Goldilocks.ofNat v.step ∧
    -- Exactly one of the 3 `s_CPU` sub-chips is active (mutual exclusion from `sTSubSelector_partition`!):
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
  /-- `TAG_CPU_EXEC` bus balance: net flow is `+1` at `init`, `-1` at `halt`, `0` everywhere else! -/
  cpu_flow_init : edgeNetFlow (cpuRows.map fun e => (e.1, e.2.1)) CpuExecVertex.init = 1
  cpu_flow_halt : edgeNetFlow (cpuRows.map fun e => (e.1, e.2.1)) CpuExecVertex.halt = -1
  cpu_flow_mid  : ∀ x, x ≠ CpuExecVertex.init → x ≠ CpuExecVertex.halt →
    edgeNetFlow (cpuRows.map fun e => (e.1, e.2.1)) x = 0
  /-- Chronological offline RAM consistency (`TAG_MEM` + `s_Mem` init to `0`): along any valid
  step sequence `memHistory`, every `s_CpuMemExt` row with `cMemEn = 1` reads `fb` equal to the
  latest written value at `addr` (discharged by `mem_chain_step_sound`!). -/
  mem_consistent : ∀ (hist : List (CpuExecVertex × CpuExecVertex × MacroRow Goldilocks))
      (u v : CpuExecVertex) (w : MacroRow Goldilocks),
      (u, v, w) ∈ cpuRows →
      selCpuMemExt w = 1 →
      (w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
      (∀ e ∈ hist, e ∈ cpuRows ∧ e.1.step < u.step) →
      (∀ s < u.step, ∃ e ∈ hist, e.1.step = s) →
      let memAt (a : Nat) : GoldilocksExt5 :=
        hist.foldl (fun acc e =>
          if selCpuMemExt e.2.2 == 1 && e.2.2 2 10 == 1 && (e.2.2 1 3 + e.2.2 1 19).toNat == a then
            e.1.e
          else acc) GoldilocksExt5.zero
      ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩ = memAt (w 1 3 + w 1 19).toNat

private theorem vmStep_tape_congr {pubIo : PubIoMap} {memSize : Nat} {t1 t2 : VmTape}
    {ins : VmInstr} {st : VmState}
    (hs : t1.witScalar st.step = t2.witScalar st.step)
    (he : t1.witExt5 st.step = t2.witExt5 st.step)
    (hp : t1.packTable = t2.packTable) (hb : t1.b2Table = t2.b2Table) :
    vmStep pubIo memSize t1 ins st = vmStep pubIo memSize t2 ins st := by
  unfold vmStep; rw [hs, he, hp, hb]

private theorem vmStep_alu_pc_lt {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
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
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm
      rcases (by omega : ins.a0 = 0 ∨ ins.a0 = 1 ∨ ins.a0 = 2 ∨ ins.a0 = 3) with h0 | h1 | h2 | h3
      · rw [h0]; simp only [VmState.setReg]; omega
      · rw [h1]; simp only [VmState.setReg]; omega
      · rw [h2]; simp only [VmState.setReg]; omega
      · rw [h3]; simp only [VmState.setReg]; omega
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; split
      · exact Goldilocks.toNat_lt_order _
      · omega
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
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
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega
  · simp only [h] at hvm
    by_cases ha : ins.a0 ≥ 4 <;> simp only [ha, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; dsimp only; omega

private theorem vmStep_memExt_pc {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {ins : VmInstr} {st stNext : VmState}
    (h10 : 10 ≤ ins.op) (h18 : ins.op < 18) (hst : st.step < 2 ^ 24)
    (hvm : vmStep pubIo memSize tape ins st = some (Sum.inr stNext)) :
    stNext.pc = st.pc + 1 := by
  unfold vmStep at hvm
  simp only [not_le.mpr hst, ↓reduceIte] at hvm
  have hop_cases : ins.op = 10 ∨ ins.op = 11 ∨ ins.op = 12 ∨ ins.op = 13 ∨
      ins.op = 14 ∨ ins.op = 15 ∨ ins.op = 16 ∨ ins.op = 17 := by omega
  rcases hop_cases with h | h | h | h | h | h | h | h
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · by_cases h2 : (st.r1.add ins.imm).toNat ≥ memSize <;> simp only [h2, ↓reduceIte] at hvm
      · cases hvm
      · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · by_cases h2 : (st.r1.add ins.imm).toNat ≥ memSize <;> simp only [h2, ↓reduceIte] at hvm
      · cases hvm
      · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · by_cases h2 : (st.r1.add ins.imm).toNat ≥ memSize <;> simp only [h2, ↓reduceIte] at hvm
      · cases hvm
      · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · by_cases h2 : (st.r1.add ins.imm).toNat ≥ memSize <;> simp only [h2, ↓reduceIte] at hvm
      · cases hvm
      · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · by_cases h2 : (st.r1.add ins.imm).toNat ≥ memSize <;> simp only [h2, ↓reduceIte] at hvm
      · cases hvm
      · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    by_cases h1 : (decide (ins.a0 ≥ 5) || decide (ins.a1 ≥ 2)) = true <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; rfl

private theorem vmStep_io_pc {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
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
  · simp only [h] at hvm
    split at hvm
    · cases Option.some.inj hvm; rfl
    · cases hvm
  · simp only [h] at hvm
    split at hvm
    · cases hvm
    · split at hvm
      · cases Option.some.inj hvm; rfl
      · cases hvm
  · simp only [h] at hvm
    split at hvm
    · cases Option.some.inj hvm; rfl
    · cases hvm
  · simp only [h] at hvm
    by_cases h1 : ins.a1 ≥ 4 <;> simp only [h1, ↓reduceIte] at hvm
    · cases hvm
    · cases Option.some.inj hvm; rfl
  · simp only [h] at hvm
    match ha : ins.a1 with
    | 1 | 2 | 3 => simp only [ha] at hvm; cases Option.some.inj hvm; rfl
    | 0 | _ + 4 => simp only [ha] at hvm; cases hvm

private theorem microVm_step_alu {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {u v : CpuExecVertex} {w : MacroRow Goldilocks} {ins : VmInstr}
    {memCur memNext : Nat → GoldilocksExt5} {i : Nat}
    (hsAlu : selCpuAlu w = 1) (hAluR : ∀ r ∈ cpuAluResiduals w, r = Goldilocks.zero)
    (hi_step : u.step = i) (hst_lt : u.step < 2 ^ 24) (hpc_halt : u.pc < pcHaltSentinel)
    (hwSt : w 1 0 = Goldilocks.ofNat u.step) (hwPc : w 1 1 = Goldilocks.ofNat u.pc)
    (hwr0 : u.r0 = w 1 2) (hwr1 : u.r1 = w 1 3) (hwr2 : u.r2 = w 1 4) (hwr3 : u.r3 = w 1 5)
    (hwOp : Goldilocks.ofNat ins.op = w 1 15) (hwA0 : Goldilocks.ofNat ins.a0 = w 1 16)
    (hwA1 : w 1 17 = Goldilocks.ofNat ins.a1) (hwA2 : w 1 18 = Goldilocks.ofNat ins.a2)
    (hins_eq : ins = { op := ins.op, a0 := ins.a0, a1 := ins.a1, a2 := ins.a2, imm := w 1 19 })
    (hop_lt256 : ins.op < 256) (ha0_lt256 : ins.a0 < 256) (ha1_lt : ins.a1 < 256) (ha2_lt : ins.a2 < 256)
    (hvPc_lt : v.pc < Goldilocks.order) (hvSt_lt : v.step < Goldilocks.order)
    (hwPcN : Goldilocks.ofNat v.pc = w 1 6) (hwr0N : w 1 7 = v.r0) (hwr1N : w 1 8 = v.r1)
    (hwr2N : w 1 9 = v.r2) (hwr3N : w 1 10 = v.r3) (hwStN : Goldilocks.ofNat v.step = w 1 11)
    (hue : u.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)
    (hve : v.e = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩)
    (hjmp : w 0 16 = 1 → ins.a1 < 2 ∧ ins.a2 < 2)
    (hmem_same : memNext = memCur)
    (htS : tape.witScalar u.step = w 1 7)
    (htE : tape.witExt5 u.step = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩) :
    let stCur : VmState :=
      { step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3, e := u.e, mem := memCur }
    vmStep pubIo memSize tape ins stCur = some (Sum.inl true) ∨
    (v.step = i + 1 ∧
     vmStep pubIo memSize tape ins stCur = some (Sum.inr
       { step := v.step, pc := v.pc, r0 := v.r0, r1 := v.r1, r2 := v.r2, r3 := v.r3, e := v.e, mem := memNext })) := by
  have hord256 : 256 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  obtain ⟨op, a0, hop_lt, ha0_lt, hwOp', hwA0', hstep_alu⟩ :=
    sCpuAlu_row_sound w hsAlu hAluR u.step u.pc hst_lt hpc_halt
      hwSt hwPc ins.a1 ins.a2 ha1_lt ha2_lt hwA1 hwA2 hjmp
      pubIo memSize memCur tape.packTable tape.b2Table
  have hop_eq : ins.op = op := gl_ofNat_inj_of_lt (by omega) (by omega) (hwOp.trans hwOp')
  have ha0_eq : ins.a0 = a0 := gl_ofNat_inj_of_lt (by omega) (by omega) (hwA0.trans hwA0')
  have hins_match : ins = { op, a0, a1 := ins.a1, a2 := ins.a2, imm := w 1 19 } := by
    rw [hins_eq, hop_eq, ha0_eq]
  have hstCur_eq :
      ({ step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3, e := u.e, mem := memCur } : VmState) =
      { step := u.step, pc := u.pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem := memCur } := by
    rw [hwr0, hwr1, hwr2, hwr3, hue]
  rcases hstep_alu with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hhalt⟩ |
                        ⟨hop_lt9, hstInc, stNext, hvm, hstN_eq, hpcN_eq, hr0N_eq, hr1N_eq, hr2N_eq, hr3N_eq, heN_eq, hmemN_eq⟩
  · left; rw [hins_match, hstCur_eq]
    have htp := vmStep_tape_congr (pubIo := pubIo) (memSize := memSize)
        (t1 := tape)
        (t2 := { witScalar := fun _ => w 1 7,
                 witExt5 := fun _ => ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩,
                 packTable := tape.packTable, b2Table := tape.b2Table })
        (ins := { op, a0, a1 := ins.a1, a2 := ins.a2, imm := w 1 19 })
        (st := { step := u.step, pc := u.pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
                 e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem := memCur })
        htS htE rfl rfl
    rw [htp]; exact hhalt
  · right
    have hvstep : v.step = i + 1 := by
      have := gl_ofNat_inj_of_lt hvSt_lt (by omega) (hwStN.trans hstInc); omega
    have hstNext_pc_lt : stNext.pc < Goldilocks.order := vmStep_alu_pc_lt hop_lt9 hst_lt hpc_halt hvm
    have hvpc : v.pc = stNext.pc := gl_ofNat_inj_of_lt hvPc_lt hstNext_pc_lt (hwPcN.trans hpcN_eq)
    refine ⟨hvstep, ?_⟩
    rw [hins_match, hstCur_eq]
    have htp := (vmStep_tape_congr (pubIo := pubIo) (memSize := memSize)
        (t1 := tape)
        (t2 := { witScalar := fun _ => w 1 7,
                 witExt5 := fun _ => ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩,
                 packTable := tape.packTable, b2Table := tape.b2Table })
        (ins := { op, a0, a1 := ins.a1, a2 := ins.a2, imm := w 1 19 })
        (st := { step := u.step, pc := u.pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
                 e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem := memCur })
        htS htE rfl rfl).trans hvm
    rw [htp]; congr 2
    cases stNext
    dsimp only at hstN_eq hvpc hr0N_eq hr1N_eq hr2N_eq hr3N_eq heN_eq hmemN_eq
    rw [VmState.mk.injEq]
    exact ⟨by omega, hvpc.symm, hr0N_eq.symm.trans hwr0N, hr1N_eq.symm.trans hwr1N,
      hr2N_eq.symm.trans hwr2N, hr3N_eq.symm.trans hwr3N, heN_eq.trans hve.symm, hmemN_eq.trans hmem_same.symm⟩

private theorem microVm_step_io {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {u v : CpuExecVertex} {w : MacroRow Goldilocks} {ins : VmInstr}
    {memCur memNext : Nat → GoldilocksExt5} {i : Nat}
    (hsIo : selCpuIo w = 1) (hIoR : ∀ r ∈ cpuIoResiduals w, r = Goldilocks.zero)
    (hi_step : u.step = i) (hst_lt : u.step < 2 ^ 24) (hpc_halt : u.pc < pcHaltSentinel)
    (hwSt : w 1 0 = Goldilocks.ofNat u.step) (hwPc : w 1 1 = Goldilocks.ofNat u.pc)
    (hwr0 : u.r0 = w 1 2) (hwr1 : u.r1 = w 1 3) (hwr2 : u.r2 = w 1 4) (hwr3 : u.r3 = w 1 5)
    (hwOp : Goldilocks.ofNat ins.op = w 1 15) (hwA1 : w 1 17 = Goldilocks.ofNat ins.a1)
    (hins_eq : ins = { op := ins.op, a0 := ins.a0, a1 := ins.a1, a2 := ins.a2, imm := w 1 19 })
    (hop_lt256 : ins.op < 256)
    (hvPc_lt : v.pc < Goldilocks.order) (hvSt_lt : v.step < Goldilocks.order)
    (hwPcN : Goldilocks.ofNat v.pc = w 1 6) (hwr0N : w 1 7 = v.r0) (hwr1N : w 1 8 = v.r1)
    (hwr2N : w 1 9 = v.r2) (hwr3N : w 1 10 = v.r3) (hwStN : Goldilocks.ofNat v.step = w 1 11)
    (hue : u.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)
    (hve : v.e = ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩)
    (hmem_same : memNext = memCur)
    (hioRpc :
      (w 2 0 = 1 → pubIo (w 1 3 + w 1 19).toNat = some (w 1 7, w 1 8, w 1 9, w 1 10)) ∧
      (w 2 1 = 1 → ins.a1 < 2 ∧ (w 1 3).toNat < 2 ^ 32 ∧ (w 1 4).toNat < 2 ∧
        (ins.a1 = 1 → (w 1 5).toNat < numBlake2bDomains) ∧
        tape.b2Table (w 1 2).toNat =
          Blake2b.compress (if ins.a1 = 1 then blake2bDomainH0 (w 1 5).toNat else tape.b2Table (w 1 5).toNat)
            (packTableBlock tape.packTable (w 1 2).toNat)
            (w 1 3).toNat.toUInt64 0 (w 1 4 == Goldilocks.one)) ∧
      (w 2 2 = 1 → ins.a1 < 2 ∧
        tape.b2Table (w 1 2).toNat =
          (if ins.a1 = 0 then Blake2bDomain.whirNode else Blake2bDomain.v7MerkleCompress).compressPair
            (tape.b2Table (w 1 3).toNat) (tape.b2Table (w 1 4).toNat)) ∧
      (w 2 3 = 1 → tape.packTable (w 1 2).toNat = ((w 1 3).toNat.toUInt64, (w 1 4).toNat.toUInt64)) ∧
      (w 2 4 = 1 → (w 1 2).toNat < 2 ^ 32 ∧ (w 1 3).toNat < 2 ^ 32 ∧
        (w 1 4).toNat < 2 ^ 32 ∧ (w 1 5).toNat < 2 ^ 32 ∧
        tape.packTable (w 0 0).toNat =
          ((w 1 2).toNat.toUInt64 ||| ((w 1 3).toNat.toUInt64 <<< 32),
           (w 1 4).toNat.toUInt64 ||| ((w 1 5).toNat.toUInt64 <<< 32))) ∧
      (w 2 5 = 1 →
        let d := tape.b2Table (w 1 3).toNat
        tape.packTable (w 1 2).toNat = (d.w0, d.w1) ∧
        tape.packTable ((w 1 2).toNat + 1) = (d.w2, d.w3) ∧
        tape.packTable ((w 1 2).toNat + 2) = (d.w4, d.w5) ∧
        tape.packTable ((w 1 2).toNat + 3) = (d.w6, d.w7)) ∧
      (w 2 6 = 1 → ins.a1 < 4 ∧
        digest64LaneLimbs (tape.b2Table (w 1 2).toNat) ins.a1 = (w 1 7, w 1 8, w 1 9, w 1 10)) ∧
      (w 2 7 = 1 →
        (ins.a1 = 1 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 2 ^ 32) ∧
                  w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 2 ^ 32)) ∨
        (ins.a1 = 2 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 256) ∧
                  w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 256)) ∨
        (ins.a1 = 3 ∧ w 1 7 = Goldilocks.ofNat ((w 1 2).toNat % 2) ∧
                  w 1 8 = Goldilocks.ofNat ((w 1 2).toNat / 2)))) :
    let stCur : VmState :=
      { step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3, e := u.e, mem := memCur }
    v.step = i + 1 ∧
    vmStep pubIo memSize tape ins stCur = some (Sum.inr
      { step := v.step, pc := v.pc, r0 := v.r0, r1 := v.r1, r2 := v.r2, r3 := v.r3, e := v.e, mem := memNext }) := by
  have hord256 : 256 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hord65 : pcHaltSentinel + 1 < Goldilocks.order := by unfold pcHaltSentinel Goldilocks.order; omega
  obtain ⟨op, hop18, hop26, hwOp', stNext, hvm, hstN_eq, hstInc, hpcN_eq,
    hr0N_eq, hr1N_eq, hr2N_eq, hr3N_eq, heN_eq, hmemN_eq⟩ :=
    sCpuIo_row_sound w hsIo hIoR u.step u.pc ins.a0 ins.a1 ins.a2 hst_lt
      hwSt hwPc hwA1 pubIo memSize memCur tape hioRpc
  have hop_eq : ins.op = op := gl_ofNat_inj_of_lt (by omega) (by omega) (hwOp.trans hwOp')
  have hins_match : ins = { op, a0 := ins.a0, a1 := ins.a1, a2 := ins.a2, imm := w 1 19 } := by
    rw [hins_eq, hop_eq]
  have hstCur_eq :
      ({ step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3, e := u.e, mem := memCur } : VmState) =
      { step := u.step, pc := u.pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 0 0, w 0 1, w 0 2, w 0 3, w 0 4⟩, mem := memCur } := by
    rw [hwr0, hwr1, hwr2, hwr3, hue]
  have hvstep : v.step = i + 1 := by
    have := gl_ofNat_inj_of_lt hvSt_lt (by omega) (hwStN.trans hstInc); omega
  have hpcNext_eq : stNext.pc = u.pc + 1 := vmStep_io_pc hop18 hop26 hst_lt hvm
  have hvpc : v.pc = stNext.pc := gl_ofNat_inj_of_lt hvPc_lt (by omega) (hwPcN.trans hpcN_eq)
  refine ⟨hvstep, ?_⟩
  rw [hins_match, hstCur_eq, hvm]; congr 2
  cases stNext
  dsimp only at hstN_eq hvpc hr0N_eq hr1N_eq hr2N_eq hr3N_eq heN_eq hmemN_eq
  rw [VmState.mk.injEq]
  exact ⟨by omega, hvpc.symm, hr0N_eq.symm.trans hwr0N, hr1N_eq.symm.trans hwr1N,
    hr2N_eq.symm.trans hwr2N, hr3N_eq.symm.trans hwr3N, heN_eq.trans hve.symm, hmemN_eq.trans hmem_same.symm⟩

private theorem microVm_step_memExt {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
    {u v : CpuExecVertex} {w : MacroRow Goldilocks} {ins : VmInstr}
    {memCur memNext : Nat → GoldilocksExt5} {i : Nat}
    (hsMe : selCpuMemExt w = 1) (hMeR : ∀ r ∈ cpuMemExtResiduals w, r = Goldilocks.zero)
    (hi_step : u.step = i) (hst_lt : u.step < 2 ^ 24) (hpc_halt : u.pc < pcHaltSentinel)
    (hwSt : w 1 0 = Goldilocks.ofNat u.step) (hwPc : w 1 1 = Goldilocks.ofNat u.pc)
    (hwr0 : u.r0 = w 1 2) (hwr1 : u.r1 = w 1 3) (hwr2 : u.r2 = w 1 4) (hwr3 : u.r3 = w 1 5)
    (hwOp : Goldilocks.ofNat ins.op = w 1 15) (hwA0 : Goldilocks.ofNat ins.a0 = w 1 16)
    (hwA1 : Goldilocks.ofNat ins.a1 = w 1 17)
    (hins_eq : ins = { op := ins.op, a0 := ins.a0, a1 := ins.a1, a2 := ins.a2, imm := w 1 19 })
    (hop_lt256 : ins.op < 256) (ha0_lt256 : ins.a0 < 256) (ha1_lt : ins.a1 < 256)
    (hvPc_lt : v.pc < Goldilocks.order) (hvSt_lt : v.step < Goldilocks.order)
    (hwPcN : Goldilocks.ofNat v.pc = w 1 6) (hwr0N : w 1 7 = v.r0) (hwr1N : w 1 8 = v.r1)
    (hwr2N : w 1 9 = v.r2) (hwr3N : w 1 10 = v.r3) (hwStN : Goldilocks.ofNat v.step = w 1 11)
    (hue : u.e = ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩)
    (hve : v.e = ⟨w 0 15, w 0 16, w 0 17, w 0 18, w 0 19⟩)
    (hMemOk : (w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
      (w 1 3 + w 1 19).toNat < memSize ∧
      memCur (w 1 3 + w 1 19).toNat = ⟨w 0 5, w 0 6, w 0 7, w 0 8, w 0 9⟩)
    (hDtOk : (w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1) →
      ∃ dt0 dt1 dt2 : Nat, dt0 < 256 ∧ dt1 < 256 ∧ dt2 < 256 ∧
        w 2 6 = Goldilocks.ofNat dt0 ∧ w 2 7 = Goldilocks.ofNat dt1 ∧ w 2 8 = Goldilocks.ofNat dt2 ∧
        (w 2 5).toNat ≤ 2 ^ 24)
    (hMemSucc : memNext = fun a =>
      if selCpuMemExt w == 1 && w 2 10 == 1 && (w 1 3 + w 1 19).toNat == a then u.e
      else memCur a) :
    let stCur : VmState :=
      { step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3, e := u.e, mem := memCur }
    v.step = i + 1 ∧
    vmStep pubIo memSize tape ins stCur = some (Sum.inr
      { step := v.step, pc := v.pc, r0 := v.r0, r1 := v.r1, r2 := v.r2, r3 := v.r3, e := v.e, mem := memNext }) := by
  have hord256 : 256 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hord24 : 2 ^ 24 + 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hord65 : pcHaltSentinel + 1 < Goldilocks.order := by unfold pcHaltSentinel Goldilocks.order; omega
  obtain ⟨op, a0, a1, hop10, hop18, ha0_lt, ha1_lt2, hwOp', hwA0', hwA1', hme1_eq, _, stNext,
    hvm, hstN_eq, hstInc, hpcN_eq, hr0N_eq, hr1N_eq, hr2N_eq, hr3N_eq, heN_eq, hwr11, hne11⟩ :=
    sCpuMemExt_row_sound w hsMe hMeR u.step u.pc hst_lt hpc_halt
      hwSt hwPc ins.a2 pubIo memSize memCur hMemOk hDtOk tape
  have hop_eq : ins.op = op := gl_ofNat_inj_of_lt (by omega) (by omega) (hwOp.trans hwOp')
  have ha0_eq : ins.a0 = a0 := gl_ofNat_inj_of_lt (by omega) (by omega) (hwA0.trans hwA0')
  have ha1_eq : ins.a1 = a1 := gl_ofNat_inj_of_lt (by omega) (by omega) (hwA1.trans hwA1')
  have hins_match : ins = { op, a0, a1, a2 := ins.a2, imm := w 1 19 } := by
    rw [hins_eq, hop_eq, ha0_eq, ha1_eq]
  have hstCur_eq :
      ({ step := u.step, pc := u.pc, r0 := u.r0, r1 := u.r1, r2 := u.r2, r3 := u.r3, e := u.e, mem := memCur } : VmState) =
      { step := u.step, pc := u.pc, r0 := w 1 2, r1 := w 1 3, r2 := w 1 4, r3 := w 1 5,
        e := ⟨w 2 0, w 2 1, w 2 2, w 2 3, w 2 4⟩, mem := memCur } := by
    rw [hwr0, hwr1, hwr2, hwr3, hue]
  have hvstep : v.step = i + 1 := by
    have := gl_ofNat_inj_of_lt hvSt_lt (by omega) (hwStN.trans hstInc); omega
  have hpcNext_eq : stNext.pc = u.pc + 1 := vmStep_memExt_pc hop10 hop18 hst_lt hvm
  have hvpc : v.pc = stNext.pc := gl_ofNat_inj_of_lt hvPc_lt (by omega) (hwPcN.trans hpcN_eq)
  have hmem_match : stNext.mem = memNext := by
    rw [hMemSucc]
    by_cases h11 : op = 11
    · rw [hwr11 h11]
      have hme1_1 : w 2 10 = 1 := by simp only [h11, ↓reduceIte] at hme1_eq; exact hme1_eq
      funext a; rw [hsMe, hme1_1, hue]
      have h1b : ((1 : Goldilocks) == 1) = true := beq_self_eq_true _
      by_cases ha : a = (w 1 3 + w 1 19).toNat
      · have hab1 : (a == (w 1 3 + w 1 19).toNat) = true := beq_iff_eq.mpr ha
        have hab2 : ((w 1 3 + w 1 19).toNat == a) = true := beq_iff_eq.mpr ha.symm
        simp only [h1b, Bool.true_and, hab1, hab2, ↓reduceIte]
      · simp only [h1b, Bool.true_and, beq_false_of_ne ha, beq_false_of_ne (Ne.symm ha),
          Bool.false_eq_true, ↓reduceIte]
    · rw [hne11 h11]
      have hme1_0 : w 2 10 = 0 := by simp only [h11, ↓reduceIte] at hme1_eq; exact hme1_eq
      funext a
      have h0 : (w 2 10 == 1) = false := by
        rw [hme1_0]; exact beq_false_of_ne (Ne.symm gl_one_ne_zero)
      simp only [h0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hvstep, ?_⟩
  rw [hins_match, hstCur_eq, hvm]; congr 2
  cases stNext
  dsimp only at hstN_eq hvpc hr0N_eq hr1N_eq hr2N_eq hr3N_eq heN_eq hmem_match
  rw [VmState.mk.injEq]
  exact ⟨by omega, hvpc.symm, hr0N_eq.symm.trans hwr0N, hr1N_eq.symm.trans hwr1N,
    hr2N_eq.symm.trans hwr2N, hr3N_eq.symm.trans hwr3N, heN_eq.trans hve.symm, hmem_match⟩

private theorem microVm_run_from {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat}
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
      have hidx : i + 1 = path.length - 1 := by omega
      have hl : (path[i + 1]'(by omega)).step = 0 := by
        have h1 : path[i + 1]'(by omega) = path[path.length - 1]'(by omega) := by congr 1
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

private def microVmPrefix (path : List CpuExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) : List (CpuExecVertex × CpuExecVertex × MacroRow Goldilocks) :=
  (List.range i).map fun k =>
    (path.getD k CpuExecVertex.init, path.getD (k + 1) CpuExecVertex.halt, rowAt k)

private def microVmMemAfter (path : List CpuExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) (a : Nat) : GoldilocksExt5 :=
  (microVmPrefix path rowAt i).foldl (fun acc e =>
    if selCpuMemExt e.2.2 == 1 && e.2.2 2 10 == 1 && (e.2.2 1 3 + e.2.2 1 19).toNat == a then
      e.1.e
    else acc) GoldilocksExt5.zero

private theorem microVmMemAfter_zero (path : List CpuExecVertex) (rowAt : Nat → MacroRow Goldilocks) :
    microVmMemAfter path rowAt 0 = fun _ => GoldilocksExt5.zero := by
  funext a; rfl

private theorem microVmMemAfter_succ (path : List CpuExecVertex) (rowAt : Nat → MacroRow Goldilocks)
    (i : Nat) (hi : i < path.length) :
    microVmMemAfter path rowAt (i + 1) = fun a =>
      if selCpuMemExt (rowAt i) == 1 && (rowAt i) 2 10 == 1 &&
          ((rowAt i) 1 3 + (rowAt i) 1 19).toNat == a then
        path[i]'hi |>.e
      else microVmMemAfter path rowAt i a := by
  funext a
  have hpre : microVmPrefix path rowAt (i + 1) =
      microVmPrefix path rowAt i ++
        [(path.getD i CpuExecVertex.init, path.getD (i + 1) CpuExecVertex.halt, rowAt i)] := by
    unfold microVmPrefix
    rw [List.range_succ, List.map_append, List.map_singleton]
  unfold microVmMemAfter
  rw [hpre, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getD_eq_getElem path CpuExecVertex.init hi]

/-- **Master `CoreChipAir` v2 Soundness Theorem (`microVm_air_sound`):**
From ANY satisfying `CoreChipAirV2Trace prog pubIo cfg` (derived from `CoreChipAir` v2
polynomial constraints + `LogUp-GKR` bus balance + `BLAKE2b-512` ROM CR), there ALWAYS exists
a concrete witness tape `tape : VmTape` and finite step count `T : Nat` such that the executable
Micro-VM interpreter accepts:
`runMicroVm prog pubIo cfg.memSize (T + 1) tape = some true`! -/
theorem microVm_air_sound {prog : Array VmInstr} {pubIo : PubIoMap} {cfg : CoreProgramConfig}
    (T : CoreChipAirV2Trace prog pubIo cfg) :
    ∃ (tape : VmTape) (steps : Nat),
      runMicroVm prog pubIo cfg.memSize (steps + 1) tape = some true := by
  have hcfgLen : cfg.romLen < pcHaltSentinel := by
    have h := T.cfgValid
    unfold CoreProgramConfig.isValid at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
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
          e := u.e, mem := microVmMemAfter path rowAt i }
      vmStep pubIo cfg.memSize tape prog[u.pc]! stCur = some (Sum.inl true) ∨
      (path[i + 1].step = i + 1 ∧
       vmStep pubIo cfg.memSize tape prog[u.pc]! stCur = some (Sum.inr
         { step := path[i + 1].step, pc := path[i + 1].pc,
           r0 := path[i + 1].r0, r1 := path[i + 1].r1, r2 := path[i + 1].r2, r3 := path[i + 1].r3,
           e := path[i + 1].e, mem := microVmMemAfter path rowAt (i + 1) })) := by
    intro i hi hsteps
    have hmem_i := hrowAt_mem i hi
    obtain ⟨hpc_lt, hst_lt, _, hAluR, hMeR, hIoR, hwSt, hwPc, hwr0, hwr1, hwr2, hwr3,
      ⟨hwOp, hwA0, hwA1, hwA2, hwImm, hop_lt256, ha0_lt256, ha1_lt, ha2_lt⟩,
      hvPc_lt, hvSt_lt, hwPcN, hwr0N, hwr1N, hwr2N, hwr3N, hwStN, hchip⟩ := T.cpuRows_valid _ hmem_i
    have hi_step : path[i].step = i := hsteps i (le_refl i)
    have hpc_halt : path[i].pc < pcHaltSentinel := by rw [T.progLenEq] at hpc_lt; omega
    have hins_eq : prog[path[i].pc]! =
        { op := prog[path[i].pc]!.op, a0 := prog[path[i].pc]!.a0,
          a1 := prog[path[i].pc]!.a1, a2 := prog[path[i].pc]!.a2,
          imm := (rowAt i) 1 19 } := by
      cases h : prog[path[i].pc]!
      simp [h] at hwImm ⊢; exact hwImm.symm
    rcases hchip with ⟨hsAlu, hsMe0, _, hue, hve, hjmp⟩ |
                      ⟨hsMe, _, _, hue, hve, hmePre⟩ |
                      ⟨hsIo, _, hsMe0, hue, hve, hioRpc⟩
    · have hmem_same : microVmMemAfter path rowAt (i + 1) = microVmMemAfter path rowAt i := by
        rw [microVmMemAfter_succ path rowAt i (by omega)]
        funext a
        have h0 : (selCpuMemExt (rowAt i) == 1) = false := by
          rw [hsMe0]; exact beq_false_of_ne (Ne.symm gl_one_ne_zero)
        simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact microVm_step_alu hsAlu hAluR hi_step hst_lt hpc_halt hwSt hwPc hwr0.symm hwr1.symm hwr2.symm hwr3.symm
        hwOp.symm hwA0.symm hwA1 hwA2 hins_eq hop_lt256 ha0_lt256 ha1_lt ha2_lt
        hvPc_lt hvSt_lt hwPcN.symm hwr0N hwr1N hwr2N hwr3N hwStN.symm hue hve hjmp hmem_same
        (by dsimp only [tape]; rw [hi_step]) (by dsimp only [tape]; rw [hi_step])
    · right
      have hMemOk : ((rowAt i) 2 9 + (rowAt i) 2 10 + (rowAt i) 2 11 + (rowAt i) 2 12 + (rowAt i) 2 13 = 1) →
          ((rowAt i) 1 3 + (rowAt i) 1 19).toNat < cfg.memSize ∧
          microVmMemAfter path rowAt i ((rowAt i) 1 3 + (rowAt i) 1 19).toNat =
            ⟨(rowAt i) 0 5, (rowAt i) 0 6, (rowAt i) 0 7, (rowAt i) 0 8, (rowAt i) 0 9⟩ := fun hEn => by
        refine ⟨(hmePre hEn).1, ?_⟩
        exact (T.mem_consistent (microVmPrefix path rowAt i) path[i] path[i + 1] (rowAt i) hmem_i hsMe hEn
          (fun e he => by
            rcases List.mem_map.mp he with ⟨k, hk, rfl⟩
            have hk_lt : k < i := List.mem_range.mp hk
            have hk1 : k + 1 < path.length := by omega
            simp only [List.getD_eq_getElem _ _ (by omega : k < path.length),
              List.getD_eq_getElem _ _ hk1]
            exact ⟨hrowAt_mem k hk1, by rw [hsteps k (by omega), hi_step]; exact hk_lt⟩)
          (fun s hs => by
            have hs_lt : s < i := by omega
            have hs1 : s + 1 < path.length := by omega
            refine ⟨(path[s]'(by omega), path[s + 1]'hs1, rowAt s), ?_, hsteps s (by omega)⟩
            refine List.mem_map.mpr ⟨s, List.mem_range.mpr hs_lt, ?_⟩
            simp [List.getD, List.getElem?_eq_getElem (by omega : s < path.length),
              List.getElem?_eq_getElem hs1])).symm
      exact microVm_step_memExt hsMe hMeR hi_step hst_lt hpc_halt hwSt hwPc hwr0.symm hwr1.symm hwr2.symm hwr3.symm
        hwOp.symm hwA0.symm hwA1.symm hins_eq hop_lt256 ha0_lt256 ha1_lt
        hvPc_lt hvSt_lt hwPcN.symm hwr0N hwr1N hwr2N hwr3N hwStN.symm hue hve hMemOk
        (fun hEn => (hmePre hEn).2) (microVmMemAfter_succ path rowAt i (by omega))
    · right
      have hmem_same : microVmMemAfter path rowAt (i + 1) = microVmMemAfter path rowAt i := by
        rw [microVmMemAfter_succ path rowAt i (by omega)]
        funext a
        have h0 : (selCpuMemExt (rowAt i) == 1) = false := by
          rw [hsMe0]; exact beq_false_of_ne (Ne.symm gl_one_ne_zero)
        simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact microVm_step_io hsIo hIoR hi_step hst_lt hpc_halt hwSt hwPc hwr0.symm hwr1.symm hwr2.symm hwr3.symm
        hwOp.symm hwA1 hins_eq hop_lt256 hvPc_lt hvSt_lt hwPcN.symm hwr0N hwr1N hwr2N hwr3N hwStN.symm
        hue hve hmem_same hioRpc
  refine ⟨tape, path.length - 2, ?_⟩
  unfold runMicroVm
  have h0 := microVm_run_from (fun i hi => (T.cpuRows_valid _ (hrowAt_mem i hi)).1)
    hpathLast hstep_sim (path.length - 2) 0 (by omega) (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rw [hpath0]; rfl)
  have hst0 :
      ({ step := (path[0]'(by omega)).step, pc := (path[0]'(by omega)).pc,
         r0 := (path[0]'(by omega)).r0, r1 := (path[0]'(by omega)).r1,
         r2 := (path[0]'(by omega)).r2, r3 := (path[0]'(by omega)).r3,
         e := (path[0]'(by omega)).e, mem := microVmMemAfter path rowAt 0 } : VmState) = VmState.init := by
    rw [hpath0, microVmMemAfter_zero]
    have hz : (0 : Goldilocks) = Goldilocks.zero := rfl
    dsimp only [CpuExecVertex.init, VmState.init]
    rw [hz]
  rw [hst0] at h0
  exact h0

/-- **Compositional `CoreChipAir` v2 `Hop 4` → `verifyTransparentMulti` Soundness:**
Composes `microVm_air_sound` on an extracted `CoreChipAirV2Trace` `T` with an explicit
ROM-refinement hypothesis `hProgSound` for `prog`. -/
theorem hop4_core_air_implies_verifyTransparentMulti
    {hop3Params : WhirParams} {hop3Cfg cfg : CoreProgramConfig}
    {prog : Array VmInstr} {innerVk claim hop3Vk : Digest64}
    (T : CoreChipAirV2Trace prog (hop4PubIoMap innerVk claim hop3Vk) cfg)
    (hProgSound : ∀ tape maxSteps,
      runMicroVm prog (hop4PubIoMap innerVk claim hop3Vk) cfg.memSize maxSteps tape = some true →
      hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg hop3Params innerVk claim hop3Env = true) :
    hop3VkDigest64 hop3Params innerVk = hop3Vk ∧
    ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
      Cryptix.CertiWHIR.verifyTransparentMulti hop3Params zWhir targets hop3Body = true := by
  obtain ⟨tape, steps, hrun⟩ := microVm_air_sound T
  obtain ⟨hvk, hop3Env, hhop3⟩ := hProgSound tape (steps + 1) hrun
  unfold verifyBoundHop3TransparentForProgWith at hhop3
  rcases Option.isSome_iff_exists.mp hhop3 with ⟨_, hrun3⟩
  by_cases hg : hop3Params.mode != .transparent || !hop3Params.shapeValid ||
      hop3Params.numCols != 20 || !hop3Cfg.isValid
  · simp [hg] at hrun3
  simp only [hg, Bool.false_eq_true, ↓reduceIte] at hrun3
  rcases Option.bind_eq_some_iff.mp hrun3 with ⟨⟨airSection, whirBody⟩, _, hrun3⟩
  rcases Option.bind_eq_some_iff.mp hrun3 with ⟨outer, _, hrun3⟩
  rcases Option.bind_eq_some_iff.mp hrun3 with ⟨whirRoot0, _, hrun3⟩
  by_cases hreq : whirRoot0 != outer.root0
  · simp [hreq] at hrun3
  simp only [hreq, Bool.false_eq_true, ↓reduceIte] at hrun3
  by_cases hwhir : !(Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle hop3Params outer.zWhir outer.targets whirBody)
  · simp [hwhir] at hrun3
  exact ⟨hvk, whirBody, outer.zWhir, outer.targets, by
    cases hw : Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle hop3Params outer.zWhir outer.targets whirBody <;>
      simp_all [Cryptix.CertiWHIR.verifyTransparentMulti]⟩

end Cryptix.CertiWHIR.Exec.Hop4AirSound
