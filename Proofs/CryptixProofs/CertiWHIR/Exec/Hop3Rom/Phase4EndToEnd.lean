import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4ShardPrefix

/-!
# Hop 3 Shard Epilogue (`17700..17731`), Step 5 (`17731..17748`), and End-to-End Induction

Completes the outer `Hop 3` Micro-VM soundness skeleton from PC `0` to `halt_accept`:

1. **Exact Verified Production Bytecode (`17700..17748`, `48` instrs):**
   - `emitShardEpilogue` (`17700..17731`, `31` instrs, `p4_fmm_done`):
     `TOTAL_LOGUP += SHARD_INTERM[n_act - 1]`, `s++`, `jmp 7832` (`p4_sh_loop`).
   - `emitStep5Accept addresses.failPc` (`17731..17748`, `17` instrs, `p4_sh_done`):
     asserts `TOTAL_LOGUP == 0`, then `movi 1; halt_accept`.
   - Verified 0 mismatches against `/tmp/prod-rom.bin` (`48/48` instructions).
2. **Explicit `ConstZeroCarry` Hypothesis (`Ram.CONST_ZERO = 43`):**
   Startup (`0 → 1160`) unconditionally establishes `mem 43 = 0` (`StaticCarry.exec_startup_all_consts`).
   Because `Ram.CONST_ZERO = 43` is read at one site (`p4_cok_nd` tag 9 `Node.neg`, PC `10656..10658`)
   and existing tracked Phase 1–4 frames only preserve `a = 42` (`Ram.CONST_ONE`), `ConstZeroCarry`
   cleanly isolates the carry of `mem 43 = 0` into `ShardBodySpec`. During post-merge integration,
   widening `a = 42` to `a = 42 ∨ a = 43` in the following tracked frames discharges `ConstZeroCarry`:
   - `Phase1Entry.lean`: `Entry.frame`
   - `Phase1Zeros.lean`: `Zeros.protectedRam`
   - `Phase1VkAuth.lean`: `VkSaved`
   - `Phase1ParseCore.lean`: `exec_emitP1CircHeader`
   - `Phase2Claims.lean`: `exec_emitPhase2Claims_with_tables`
   - `Phase3Init.lean`: `exec_subChInitFromBytes`
   - `Phase3Observe.lean` / `Phase3Vk.lean` / `Phase3Shape.lean` / `Phase3First.lean`:
     `Observe.kept`, `ObserveVk.authFrame`, `Shape.frame`, `First.frame`
   - `Phase3Sample.lean` / `Phase3Ext.lean` / `Phase3Pinned.lean`:
     `Sample.frame`, `Sample.extFrame`, `Pins.firstFrame`
   (Note: `MessageFp.frame`, `ActiveMap.frame`, `PointCheck.powerFrame`, and `BatchCom.kept`
   already preserve `a = 43`.)
3. **Explicit `ShardBodySpec` Contract (`8556 → 17700`):**
   Abstracts the shard body (opening-claim table builder + `constraintsOk` evaluator +
   multi-arity FRI/MMCS tensor verifier) for ANY shard `sh < pre.headers.size`, receiving
   `ShardPrefix.ReadyAt8556` + `st.mem Ram.CONST_ZERO = 0` at PC `8556` and returning the
   extracted `Hop3ShardProof` at PC `17700`. Automatically discharges `zetaOk`, `pinningPointOk`,
   `tensorCapOk`, `1 < maxLogArity`, `queryPowBits ≠ 0`, and `claimsAccumulator`.
4. **Multi-Shard Loop Induction (`7826 → 17748`) & End-to-End Theorem (`0 → 17748`):**
   Composes `StaticCarry.exec_through_phase3` (`0 → 7826`), `ShardStart.exec_zero` (`7826 → 7832`),
   multi-shard loop induction `s = 0..pre.headers.size` (`7832 → 17731`), and `exec_step5_accept`
   (`17731 → halt_accept`) to prove: on any accepting
   `runMicroVm prog (hop3PubIoMap innerVk claimDig) hop3Cdhz25ProdConfig.memSize maxSteps tape = some true`,
   either a bounded rejection sampler exhausted (`EndToEndExhausted`) OR there exist
   `(sys, vkMeta, pb)` such that
   `v7VkAuthDigest64 sys vkMeta = innerVk ∧ verifyBatchV7Core sys (v7VkDigest64 sys vkMeta) claimDig pb = true`!

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.Merkle.Blake2b8Way
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (addresses checkAt checkAt_iff)
open MessageAcc (t)
open NextRestart (Mem cell handle)
open StaticCarry (romB2Start)
open private ExtSlice.room_of_le from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtObserve
open private CircuitStep.check_entry from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1System

/-- Concrete `v7` shard proof type over `Goldilocks` / `GoldilocksExt5` / `BLAKE2b-512` MMCS. -/
abbrev Hop3ShardProof :=
  Proof Goldilocks GoldilocksExt5 Digest64 v7InputMmcs.MultiProof v7FriMmcs.MultiProof

/-- Concrete `v7` pinned batch proof type over `Goldilocks` / `GoldilocksExt5` / `BLAKE2b-512` MMCS. -/
abbrev Hop3PinnedBatchProof :=
  PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 v7InputMmcs.MultiProof v7FriMmcs.MultiProof

namespace EndToEnd

/-- Base BLAKE2b handle upper bound at PC `7826` (`p3_sacc_done`), kept as a single named
constant so per-shard handle arithmetic never unfolds `First.handleBudget`. -/
def baseHandleCap : Nat := romB2Start + First.handleBudget 32 + 99320

/-! ## 1. Exact Production Bytecode for Shard Epilogue (`17700..17731`) & Step 5 (`17731..17748`) -/

/-- Exact shard epilogue (`p4_fmm_done`, PC `17700..17731`, `31` instrs):
`t[5] := t[1] - 1`; `totalLogup := shardInterm[t[5]] + totalLogup`; `t[0] := t[0] + 1`; `jmp 7832`. -/
def emitShardEpilogue : List VmInstr :=
  emitLoadAbs (t 1) ++ [insSubi 1] ++ emitStoreR0Abs (t 5) ++
  emitLoadIdx Hop3ProdRam.shardInterm (t 5) ++
  emitExt5AddAbs Hop3ProdRam.totalLogup ++ emitStoreAbs Hop3ProdRam.totalLogup ++
  emitLoadAbs (t 0) ++ [insAddi 1] ++ emitStoreR0Abs (t 0) ++
  [insJmp 7832]

@[simp] theorem emitShardEpilogue_length : emitShardEpilogue.length = 31 := rfl

/-- Exact Step 5 final LogUp check & accept (`p4_sh_done`, PC `17731..17748`, `17` instrs):
assert `totalLogup == 0`, then `movi 1; halt_accept`. -/
def emitStep5Accept (failPc : Nat) : List VmInstr :=
  emitLoadAbs Hop3ProdRam.totalLogup ++
  emitAssertExt5Zero failPc ++
  [insMoviNat 1, insHaltAccept]

@[simp] theorem emitStep5Accept_length (failPc : Nat) : (emitStep5Accept failPc).length = 17 := rfl

/-- Combined epilogue + Step 5 ROM block (`17700..17748`, `48` instrs). -/
def epilogueAndAccept : List VmInstr :=
  emitShardEpilogue ++ emitStep5Accept addresses.failPc

@[simp] theorem epilogueAndAccept_length : epilogueAndAccept.length = 48 := rfl

/-- End-to-end checked production ROM predicate:
startup (`0..1160`), Phase 1–3 (`1160..7826`), Phase 4 shard prefix (`7826..8556`),
and shard epilogue + Step 5 (`17700..17748`). -/
def checkEndToEnd (prog : Array VmInstr) : Bool :=
  StaticCarry.checkThroughPhase3 prog &&
  ProductionRom.checkBatchCom prog &&
  checkAt prog 17700 epilogueAndAccept

/-! ## 2. Machine Execution of Shard Epilogue (`17700 → 7832`) & Step 5 (`17731 → accept`) -/

private theorem ext5_add_comm (a b : GoldilocksExt5) : a.add b = b.add a := by
  apply toModel_injective
  simp only [ext5_toModel_add, add_comm]

private theorem exec_emitExt5AddAbs {prog : Array VmInstr} {pubIo : PubIoMap}
    {memSize : Nat} {tape : VmTape} {pc addr : Nat}
    (hOrd : addr < Goldilocks.order)
    (hcode : CodeAt prog pc (emitExt5AddAbs addr)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 3)
      (fun _ => True)
      (fun st0 st1 =>
        st1.e = st0.e.add (st0.mem addr) ∧ st1.mem = st0.mem) := by
  obtain ⟨cSet, cAdd⟩ := codeAt_split hcode (n := 2) rfl
  intro fuel st0 hpc _ hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := addr) (by decide) (by decide) cSet fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨_, hq2⟩, hrun2⟩ :=
    exec_ext5AddMem (off := 0) (codeAt_head cAdd) f1 st1 hpc1 trivial hrun1
  have haddr : (st1.r1.add (Goldilocks.ofNat 0)).toNat = addr := by
    rw [hq1]; simp only [VmState.setReg, gl_ofNat_zero, gl_add_zero]
    exact gl_toNat_ofNat_of_lt hOrd
  refine ⟨f2, st2, by omega, by omega, hpc2, ?_, hrun2⟩
  rw [hq2, haddr, hq1]
  exact ⟨rfl, rfl⟩

/-- **Shard Epilogue Execution (`17700 → 7832`):**
Adds `shardInterm[nAct - 1]` into `totalLogup`, increments `t[0]` (`sh → sh + 1`),
and jumps back to `p4_sh_loop = 7832`, touching ONLY `{t 5, totalLogup, t 0}`. -/
theorem exec_shard_epilogue {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    {sh nAct : Nat}
    (hcode : CodeAt prog 17700 emitShardEpilogue)
    (hPos : 0 < nAct) (hNActLe : nAct ≤ 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 17700 7832
      (fun s => s.mem (t 0) = cell sh ∧ s.mem (t 1) = cell nAct)
      (fun s u =>
        u.mem = memWrite (memWrite (memWrite s.mem
          (t 5) (cell (nAct - 1)))
          Hop3ProdRam.totalLogup
            ((s.mem Hop3ProdRam.totalLogup).add (s.mem (Hop3ProdRam.shardInterm + (nAct - 1)))))
          (t 0) (cell (sh + 1))) := by
  unfold emitShardEpilogue at hcode
  simp only [List.append_assoc] at hcode
  obtain ⟨cLd1, r1⟩ := codeAt_split hcode (n := 3) rfl
  obtain ⟨cSub, r2⟩ := codeAt_split r1 (n := 1) rfl
  obtain ⟨cSt5, r3⟩ := codeAt_split r2 (n := 5) rfl
  obtain ⟨cLdIdx, r4⟩ := codeAt_split r3 (n := 6) rfl
  obtain ⟨cAddTot, r5⟩ := codeAt_split r4 (n := 3) rfl
  obtain ⟨cStTot, r6⟩ := codeAt_split r5 (n := 3) rfl
  obtain ⟨cLd0, r7⟩ := codeAt_split r6 (n := 3) rfl
  obtain ⟨cAdd1, r8⟩ := codeAt_split r7 (n := 1) rfl
  obtain ⟨cSt0, cJmp⟩ := codeAt_split r8 (n := 5) rfl
  intro fuel st0 hpc ⟨hSh0, hAct0⟩ hrun0
  obtain ⟨f1, st1, hf1, hs1, hpc1, hq1, hrun1⟩ :=
    exec_emitLoadAbs (by decide) cLd1 fuel st0 hpc trivial hrun0
  obtain ⟨f2, st2, hf2, hs2, hpc2, hq2, hrun2⟩ :=
    exec_subi 1 (codeAt_head cSub) f1 st1 hpc1 trivial hrun1
  obtain ⟨f3, st3, hf3, hs3, hpc3, hq3, hrun3⟩ :=
    exec_emitStoreR0Abs (by decide) cSt5 f2 st2 hpc2 trivial hrun2
  have hnActOrd : nAct < Goldilocks.order := by unfold Goldilocks.order; omega
  have hnSubOrd : nAct - 1 < Goldilocks.order := by unfold Goldilocks.order; omega
  have hSubVal : (Goldilocks.ofNat nAct).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat (nAct - 1) := by
    apply gl_eq_of_toNat_eq
    have h1 : (Goldilocks.ofNat 1).toNat ≤ (Goldilocks.ofNat nAct).toNat := by
      rw [gl_toNat_ofNat_of_lt (by decide), gl_toNat_ofNat_of_lt hnActOrd]
      omega
    rw [gl_sub_toNat_of_le h1, gl_toNat_ofNat_of_lt hnActOrd,
      gl_toNat_ofNat_of_lt (by decide), gl_toNat_ofNat_of_lt hnSubOrd]
  have hm3 : st3.mem = memWrite st0.mem (t 5) (cell (nAct - 1)) := by
    rw [hq3, hq2, hq1, hAct0]
    simp only [cell, GoldilocksExt5.embed, hSubVal]
  have ht5Ord : (st3.mem (t 5)).c0.toNat + Hop3ProdRam.shardInterm < Goldilocks.order := by
    rw [hm3, memWrite_same]
    change (Goldilocks.ofNat (nAct - 1)).toNat + Hop3ProdRam.shardInterm < Goldilocks.order
    rw [gl_toNat_ofNat_of_lt hnSubOrd]
    unfold Hop3ProdRam.shardInterm Goldilocks.order; omega
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨_, he4, _, hm4, _, _⟩, hrun4⟩ :=
    exec_emitLoadIdx (by decide) cLdIdx f3 st3 hpc3 ht5Ord hrun3
  have hIdxEq : (st3.mem (t 5)).c0.toNat + Hop3ProdRam.shardInterm =
      Hop3ProdRam.shardInterm + (nAct - 1) := by
    rw [hm3, memWrite_same]
    change (Goldilocks.ofNat (nAct - 1)).toNat + Hop3ProdRam.shardInterm = _
    rw [gl_toNat_ofNat_of_lt hnSubOrd, Nat.add_comm]
  have he4' : st4.e = st0.mem (Hop3ProdRam.shardInterm + (nAct - 1)) := by
    rw [he4, hIdxEq, hm3, memWrite_ne (by unfold Hop3ProdRam.shardInterm t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨he5, hm5⟩, hrun5⟩ :=
    exec_emitExt5AddAbs (by decide) cAddTot f4 st4 hpc4 trivial hrun4
  obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ :=
    exec_emitStoreAbs (by decide) cStTot f5 st5 hpc5 trivial hrun5
  have hm6 : st6.mem = memWrite (memWrite st0.mem (t 5) (cell (nAct - 1)))
      Hop3ProdRam.totalLogup
      ((st0.mem Hop3ProdRam.totalLogup).add (st0.mem (Hop3ProdRam.shardInterm + (nAct - 1)))) := by
    rw [hq6, hm5, hm4, he5, he4', hm4, hm3, memWrite_ne (by decide), ext5_add_comm]
  obtain ⟨f7, st7, hf7, hs7, hpc7, hq7, hrun7⟩ :=
    exec_emitLoadAbs (by decide) cLd0 f6 st6 hpc6 trivial hrun6
  obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ :=
    exec_addi 1 (codeAt_head cAdd1) f7 st7 hpc7 trivial hrun7
  obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ :=
    exec_emitStoreR0Abs (by decide) cSt0 f8 st8 hpc8 trivial hrun8
  obtain ⟨f10, st10, hf10, hs10, hpc10, hq10, hrun10⟩ :=
    exec_jmp (by decide) (codeAt_head cJmp) f9 st9 hpc9 trivial hrun9
  have hIncVal : (Goldilocks.ofNat sh).add (Goldilocks.ofNat 1) = Goldilocks.ofNat (sh + 1) :=
    gl_add_ofNat_eq sh 1
  refine ⟨f10, st10, by omega, by omega, hpc10, ?_, hrun10⟩
  rw [hq10, hq9, hq8, hq7, hm6, memWrite_ne (by decide), memWrite_ne (by decide), hSh0]
  simp only [cell, GoldilocksExt5.embed, hIncVal]

/-- **Step 5 Final LogUp Check (`17731 → halt_accept`):**
On any accepting execution reaching `p4_sh_done = 17731`, the executed `emitAssertExt5Zero`
forces `st.mem Hop3ProdRam.totalLogup = GoldilocksExt5.zero`. -/
theorem exec_step5_accept {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    {fuel : Nat} {st : VmState}
    (hf : FailTrap prog addresses.failPc)
    (hcode : CodeAt prog 17731 (emitStep5Accept addresses.failPc))
    (hpc : st.pc = 17731)
    (hrun : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel st = some true) :
    st.mem Hop3ProdRam.totalLogup = GoldilocksExt5.zero := by
  unfold emitStep5Accept at hcode
  simp only [List.append_assoc] at hcode
  obtain ⟨cLd, r1⟩ := codeAt_split hcode (n := 3) rfl
  obtain ⟨cZero, _⟩ := codeAt_split r1 (n := 12) rfl
  obtain ⟨f1, st1, _, _, hpc1, hq1, hrun1⟩ :=
    exec_emitLoadAbs (by decide) cLd fuel st hpc trivial hrun
  obtain ⟨_, _, _, _, _, ⟨he1, _, _, _⟩, _⟩ :=
    exec_emitAssertExt5Zero hf cZero f1 st1 hpc1 trivial hrun1
  rw [hq1] at he1
  exact he1

/-! ## 3. Clean Explicit `ConstZeroCarry` & `ShardBodySpec` (`8556 → 17700`) Contracts -/

/-- Single explicit carry hypothesis for `Ram.CONST_ZERO = 43` (`GoldilocksExt5.zero`),
initialized unconditionally at startup (`0 → 1160`, `StaticCarry.exec_startup_all_consts`) and
read at one site (`p4_cok_nd` tag 9 `Node.neg`, PC `10656..10658`). Eliminated mechanically
during post-merge integration by widening `a = 42` to `a = 42 ∨ a = 43` in the tracked
Phase 1–4 frames listed in the module docstring. -/
structure ConstZeroCarry (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape) : Prop where
  /-- `mem 43 = 0` survives from `VmState.init` through Phase 3 (`0 → 7826`). -/
  at_phase3 : ∀ (maxSteps f : Nat) (st : VmState),
    runMicroVm prog pubIo hop3Cdhz25ProdConfig.memSize maxSteps tape = some true →
    f < maxSteps → st.pc = 7826 →
    runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape f st = some true →
    st.mem Ram.CONST_ZERO = GoldilocksExt5.zero
  /-- `mem 43 = 0` survives across each shard prefix (`7832 → 8556`). -/
  through_prefix : ∀ (f1 f2 : Nat) (st1 st2 : VmState),
    st1.pc = 7832 → st2.pc = 8556 → f2 < f1 → st1.step < st2.step →
    st1.mem Ram.CONST_ZERO = GoldilocksExt5.zero →
    runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape f1 st1 = some true →
    runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape f2 st2 = some true →
    st2.mem Ram.CONST_ZERO = GoldilocksExt5.zero

/-- **Explicit `8556 → 17700` Shard-Body Execution Contract (`ShardBodySpec`).**
Abstracts the shard body (WS-A opening-claim tables `8556..9645`, WS-B `constraintsOk` evaluator
`9645..13100`, WS-C/D/E multi-arity tensor FRI + MMCS verifier `13100..17700`) for ANY shard
`sh < pre.headers.size`.

- Receives `ShardPrefix.ReadyAt8556` + `st.mem Ram.CONST_ZERO = GoldilocksExt5.zero` at PC `8556`.
- Returns (unless a shard-body FRI/MMCS sampler exhausted `BodyExhausted`) an extracted
  `proof : Hop3ShardProof` at PC `17700` (`p4_fmm_done`) certified against `Stark.shapeOk`,
  `constraintsOk`, `verifyClaimsFromTensorMultiArity`, canonical zero `commitPowWitnesses`,
  and preserved loop/epilogue RAM.
- Does **NOT** need to prove `zetaOk`, `pinningPointOk`, `tensorCapOk`, `1 < maxLogArity`,
  `queryPowBits ≠ 0`, or `claimsAccumulator` (all discharged automatically!). -/
structure ShardBodySpec (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape) where
  bodyHandleBudget : Nat
  budgetFits :
    8 * (baseHandleCap +
      8 * (ShardPrefix.shardPrefixHandleBudget + bodyHandleBudget)) + 8 < Goldilocks.order
  BodyExhausted :
    System Goldilocks Digest64 → BatchPreamble Goldilocks Digest64 →
    V7Challenger → Pins.Batch → Nat → Prop
  exec_body :
    ∀ {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
      {pre : BatchPreamble Goldilocks Digest64}
      {c1 g next : V7Challenger} {z0 x y a zeta : GoldilocksExt5}
      {pins : Pins.Batch} {sh : Nat} (hsh : sh < pre.headers.size)
      {totalAcc : GoldilocksExt5} {handleCap : Nat}
      {d q : Digest64} {steps : List Nat}
      {m0 : Mem} {fuel : Nat} {st : VmState},
      handleCap ≤ baseHandleCap +
        sh * (ShardPrefix.shardPrefixHandleBudget + bodyHandleBudget) →
      st.pc = 8556 →
      ShardPrefix.ReadyAt8556 tape m0 st.mem sys vkMeta pre c1 g next z0 x y a zeta
        pins sh hsh totalAcc handleCap d q steps →
      st.mem Ram.CONST_ZERO = GoldilocksExt5.zero →
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel st = some true →
      BodyExhausted sys pre c1 pins sh ∨
      ∃ (proof : Hop3ShardProof) (fEnd : Nat) (stEnd : VmState),
        fEnd < fuel ∧ st.step < stEnd.step ∧ stEnd.pc = 17700 ∧
        -- 1. Agreement between `proof`, header `pre.headers[sh]`, and prefix `(d, steps, q)`:
        proof.active = (pre.headers[sh]'hsh).active ∧
        proof.stage1Commit = (pre.headers[sh]'hsh).stage1Commit ∧
        proof.logDegrees = (pre.headers[sh]'hsh).logDegrees ∧
        proof.stage2Commit = d ∧
        proof.intermediateAccumulators.toList = Intermediate.values tape steps ∧
        proof.quotientCommit = q ∧
        -- 2. Verified body predicates:
        Stark.shapeOk sys proof = true ∧
        constraintsOk sys proof x y (claimsAccumulator x y (pre.headers[sh]'hsh).claims).2 a zeta = true ∧
        verifyClaimsFromTensorMultiArity v7InputMmcs v7FriMmcs v7BatchChallenger
          ⟨next, true⟩ sys.fri (openingClaimsPinned sys proof zeta z0 (pins.getD sh #[]))
          proof.openingProof = true ∧
        (sys.fri.commitPowBits != 0 ||
          proof.openingProof.commitPowWitnesses.all (· == 0)) = true ∧
        -- 3. Preserved RAM at PC 17700 for epilogue (`17700..17731`) and subsequent shards:
        stEnd.mem Ram.SP = cell Ram.CALL_STACK_BASE ∧
        stEnd.mem Ram.CONST_ZERO = GoldilocksExt5.zero ∧
        stEnd.mem (t 0) = cell sh ∧
        stEnd.mem (t 1) = cell steps.length ∧
        stEnd.mem Hop3ProdRam.totalLogup = totalAcc ∧
        stEnd.mem (Hop3ProdRam.shardInterm + (steps.length - 1)) =
          st.mem (Hop3ProdRam.shardInterm + (steps.length - 1)) ∧
        stEnd.mem Ram.CH_ABS_DOM = cell 14 ∧
        stEnd.mem Ram.CH_SQZ_DOM = cell 15 ∧
        stEnd.mem Ram.CH_PEND_LEN = cell 0 ∧
        MemAgreeOn Phase4LoopPersistentAddr st.mem stEnd.mem ∧
        handle stEnd.mem ≤ handleCap + ShardPrefix.shardPrefixHandleBudget + bodyHandleBudget ∧
        runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fEnd stEnd = some true

/-! ## 4. Pure Bridge Lemmas Connecting Loop State to `verifyBatchV7Core` -/

private theorem meetsCdhz25FloorHop3_props {fri : FriParams}
    (h : meetsCdhz25FloorHop3 0 fri = true) :
    decide (1 < fri.maxLogArity) = true ∧ (fri.queryPowBits != 0) = true := by
  unfold meetsCdhz25FloorHop3 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, _⟩, hQpow⟩, hCases⟩ := h
  have hMla : 1 < fri.maxLogArity := by
    rcases hCases with (⟨⟨⟨_, hM⟩, _⟩, _⟩ | ⟨⟨⟨_, hM⟩, _⟩, _⟩) | ⟨⟨⟨_, hM⟩, _⟩, _⟩
    · rcases hM with h3 | h4 <;> omega
    · rcases hM with h3 | h4 <;> omega
    · omega
  exact ⟨decide_eq_true hMla, by simp [hQpow]⟩

private theorem residual_eq_of_toList {p : Hop3ShardProof} {tape : VmTape} {steps : List Nat}
    {m : Mem} (hpos : 0 < steps.length)
    (htl : p.intermediateAccumulators.toList = Intermediate.values tape steps)
    (hstored : Intermediate.Stored tape m 0 steps) :
    Stark.residual p = m (Hop3ProdRam.shardInterm + (steps.length - 1)) := by
  have hsz : p.intermediateAccumulators.size = steps.length := by
    have := congrArg List.length htl
    simpa [Intermediate.values] using this
  have hlt : steps.length - 1 < steps.length := by omega
  have hget : steps[steps.length - 1]? = some (steps[steps.length - 1]'hlt) :=
    List.getElem?_eq_getElem hlt
  have hram : m (Hop3ProdRam.shardInterm + (steps.length - 1)) =
      tape.witExt5 (steps[steps.length - 1]'hlt) := by
    simpa only [Nat.zero_add] using hstored (steps.length - 1) (steps[steps.length - 1]'hlt) hget
  rw [hram]
  unfold Stark.residual Array.back?
  have hltArr : p.intermediateAccumulators.size - 1 < p.intermediateAccumulators.size := by omega
  rw [Array.getElem?_eq_getElem hltArr, Option.getD_some]
  have hval : p.intermediateAccumulators[p.intermediateAccumulators.size - 1]'hltArr =
      p.intermediateAccumulators.toList[steps.length - 1]'(by simpa [hsz] using hlt) := by
    simp [hsz]
  rw [hval]
  simp only [htl, Intermediate.values, List.getElem_map]

private theorem shardPinsOk_of_pinsOk {sys : System Goldilocks Digest64}
    {pre : BatchPreamble Goldilocks Digest64} {pins : Pins.Batch} {sh : Nat}
    (hsh : sh < pre.headers.size) (hPins : pinsOk sys pre pins = true) :
    shardPinsOk sys (pre.headers[sh]'hsh).active (pins.getD sh #[]) = true := by
  unfold pinsOk at hPins
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hPins
  obtain ⟨hSz, hAll⟩ := hPins
  have hshP : sh < pins.size := hSz.symm ▸ hsh
  have hmem : (pre.headers[sh]'hsh, pins[sh]'hshP) ∈ pre.headers.toList.zip pins.toList := by
    rw [List.mem_iff_getElem]
    exact ⟨sh, by simp [hsh, hshP], by simp⟩
  have hOk := hAll _ hmem
  simpa [Array.getD, hshP] using hOk

private theorem shardOkPinned_of_body {tape : VmTape} {m0 m : Mem}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    {pre : BatchPreamble Goldilocks Digest64}
    {c1 g next : V7Challenger} {z0 x y a zeta : GoldilocksExt5}
    {pins : Pins.Batch} {sh : Nat} {hsh : sh < pre.headers.size}
    {totalAcc : GoldilocksExt5} {handleCap : Nat}
    {d q : Digest64} {steps : List Nat} {proof : Hop3ShardProof}
    (hPinsValid : pinsOk sys pre pins = true)
    (hReady : ShardPrefix.ReadyAt8556 tape m0 m sys vkMeta pre c1 g next z0 x y a zeta
      pins sh hsh totalAcc handleCap d q steps)
    (hAct : proof.active = (pre.headers[sh]'hsh).active)
    (hS1 : proof.stage1Commit = (pre.headers[sh]'hsh).stage1Commit)
    (hLogs : proof.logDegrees = (pre.headers[sh]'hsh).logDegrees)
    (hS2 : proof.stage2Commit = d)
    (hInt : proof.intermediateAccumulators.toList = Intermediate.values tape steps)
    (hQ : proof.quotientCommit = q)
    (hShape : Stark.shapeOk sys proof = true)
    (hConstr : constraintsOk sys proof x y (claimsAccumulator x y (pre.headers[sh]'hsh).claims).2 a zeta = true)
    (hPcs : verifyClaimsFromTensorMultiArity v7InputMmcs v7FriMmcs v7BatchChallenger
      ⟨next, true⟩ sys.fri (openingClaimsPinned sys proof zeta z0 (pins.getD sh #[]))
      proof.openingProof = true) :
    shardOkPinned true v7InputMmcs v7FriMmcs v7BatchChallenger sys
      (LookupMessage.installed c1 pins).2.2 x y z0 sh (pre.headers[sh]'hsh)
      (pins.getD sh #[]) proof = true := by
  have hMain := hReady.mainChallengesEq proof hS2 hInt hQ
  obtain ⟨hZetaOk, hPinOk⟩ := hReady.pointsAccepted proof hAct hLogs
  have hLogInv := (hReady.tables.phase2.shards_ok sh hsh).2.1
  have hDegs : ∀ pos < (Stark.activeIndices proof.active).length,
      proof.logDegrees.getD pos 0 + sys.fri.logBlowup ≤ 32 := by
    intro pos hpos
    rw [hAct] at hpos
    have hposL : pos < (pre.headers[sh]'hsh).logDegrees.size := hLogInv.1.symm ▸ hpos
    obtain ⟨_, _, _, hCap, _⟩ := hLogInv.2 pos hposL hpos
    simpa [hLogs, Array.getD, hposL] using hCap
  have hShardPins : shardPinsOk sys proof.active (pins.getD sh #[]) = true :=
    hAct.symm ▸ shardPinsOk_of_pinsOk hsh hPinsValid
  have hCap := tensorCapOk_of_openingClaimsPinned (zeta := zeta) (z0 := z0)
    hReady.tables.phase1 hShape hShardPins hDegs
  have hClaims := hReady.claimResults sh hsh hsh
  have hClaims1 : (claimsAccumulator x y (pre.headers[sh]'hsh).claims).1 = true := by
    rw [hClaims]
  unfold shardOkPinned checkAfterChallengesPinned
  simp only [hShape, hAct, hS1, hLogs, beq_self_eq_true, Bool.and_true,
    hClaims1, hMain, hZetaOk, hPinOk, hCap, hPcs, hConstr, ↓reduceIte]

private theorem foldl_push_add {α : Type} (xs : Array α) (x : α) (f : α → GoldilocksExt5)
    (init : GoldilocksExt5) :
    (xs.push x).foldl (fun acc p => acc + f p) init =
      (xs.foldl (fun acc p => acc + f p) init).add (f x) := by
  rw [Array.foldl_push]
  rfl

/-! ## 5. Multi-Shard Loop Induction (`7832 → 17731`, `s = 0..pre.headers.size`) -/

/-- Bounded rejection-sampler exhaustion across all shards of Phase 4 (`α`/`ζ` prefix or shard body). -/
def Phase4Exhausted {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    (body : ShardBodySpec prog pubIo tape)
    (sys : System Goldilocks Digest64) (pre : BatchPreamble Goldilocks Digest64)
    (c1 : V7Challenger) (pins : Pins.Batch) : Prop :=
  ∃ sh < pre.headers.size,
    ShardPrefix.ShardPrefixExhausted c1 pins sh ∨ body.BodyExhausted sys pre c1 pins sh

/-- End-to-end bounded rejection-sampler exhaustion event (Phase 3 `z0`/`β`/`γ`,
Phase 4 shard `α`/`ζ`, or shard-body FRI/MMCS sampler). -/
def EndToEndExhausted {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    (body : ShardBodySpec prog pubIo tape)
    (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
    (pre : BatchPreamble Goldilocks Digest64) : Prop :=
  StaticCarry.Phase3Exhausted sys vkMeta pre ∨
  ∃ (c1 : V7Challenger) (z0 : GoldilocksExt5) (pins : Pins.Batch),
    (Sample.beforeSample sys pre (v7VkDigest64 sys vkMeta)).inner.sampleExt5Aux 64 = (c1, some z0) ∧
    v7BatchChallenger.sampleExt (Sample.beforeSample sys pre (v7VkDigest64 sys vkMeta)) =
      (z0, ⟨c1, true⟩) ∧
    pinsOk sys pre pins = true ∧
    Phase4Exhausted body sys pre c1 pins

/-- **Multi-Shard Loop Induction (`7832 → 17731`):**
Executes shards `sh, sh + 1, …, pre.headers.size - 1`, appending each certified `Hop3ShardProof`
to `proofsAcc` and updating `totalLogup` by `Stark.residual proof` on every iteration, until the
loop guard exits cleanly to `p4_sh_done = 17731`. -/
theorem exec_shard_loop {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    (body : ShardBodySpec prog pubIo tape)
    (hZero : ConstZeroCarry prog pubIo tape)
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    {pre : BatchPreamble Goldilocks Digest64}
    {c1 g : V7Challenger} {z0 x y msgAcc : GoldilocksExt5} {pins : Pins.Batch}
    (okBatch : ProductionRom.checkBatchCom prog = true)
    (hcEpi : CodeAt prog 17700 emitShardEpilogue)
    (rem : Nat) :
    ∀ (sh : Nat) (hEq : sh + rem = pre.headers.size)
      (proofsAcc : Array Hop3ShardProof)
      (hSz : proofsAcc.size = sh),
      (∀ i (hi : i < sh),
        shardOkPinned true v7InputMmcs v7FriMmcs v7BatchChallenger sys
          (LookupMessage.installed c1 pins).2.2 x y z0 i
          (pre.headers[i]'(by omega)) (pins.getD i #[]) (proofsAcc[i]'(by omega)) = true) →
      (∀ i (hi : i < sh),
        (sys.fri.commitPowBits != 0 ||
          (proofsAcc[i]'(by omega)).openingProof.commitPowWitnesses.all (· == 0)) = true) →
      ∀ (fuel : Nat) (st : VmState),
      st.pc = 7832 →
      ShardPrefix.ShardLoopInv tape st.mem sys vkMeta pre c1 g z0 x y pins sh
        (proofsAcc.foldl (fun acc p => acc + Stark.residual p) msgAcc)
        (baseHandleCap + sh * (ShardPrefix.shardPrefixHandleBudget + body.bodyHandleBudget)) →
      st.mem Ram.CONST_ZERO = GoldilocksExt5.zero →
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel st = some true →
      Phase4Exhausted body sys pre c1 pins ∨
      ∃ (proofs : Array Hop3ShardProof) (hPrfSz : proofs.size = pre.headers.size)
        (fEnd : Nat) (stEnd : VmState),
        fEnd < fuel ∧ st.step < stEnd.step ∧ stEnd.pc = 17731 ∧
        (∀ i (hi : i < pre.headers.size),
          shardOkPinned true v7InputMmcs v7FriMmcs v7BatchChallenger sys
            (LookupMessage.installed c1 pins).2.2 x y z0 i
            (pre.headers[i]'hi) (pins.getD i #[]) (proofs[i]'(hPrfSz.symm ▸ hi)) = true) ∧
        (∀ i (hi : i < pre.headers.size),
          (sys.fri.commitPowBits != 0 ||
            (proofs[i]'(hPrfSz.symm ▸ hi)).openingProof.commitPowWitnesses.all (· == 0)) = true) ∧
        stEnd.mem Hop3ProdRam.totalLogup = proofs.foldl (fun acc p => acc + Stark.residual p) msgAcc ∧
        runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fEnd stEnd = some true := by
  have okPoints : ProductionRom.checkPoints prog = true := (Bool.and_eq_true_iff.mp okBatch).1
  have okZeta : ProductionRom.checkZeta prog = true := (Bool.and_eq_true_iff.mp okPoints).1
  have okAlpha : ProductionRom.checkAlpha prog = true := (Bool.and_eq_true_iff.mp okZeta).1
  have okStage2 : ProductionRom.checkStageTwo prog = true := (Bool.and_eq_true_iff.mp okAlpha).1
  have okActMap : ProductionRom.checkActiveMap prog = true := (Bool.and_eq_true_iff.mp okStage2).1
  have okStart : ProductionRom.checkShardStart prog = true := (Bool.and_eq_true_iff.mp okActMap).1
  have romStart := ShardStart.checked okStart
  induction rem with
  | zero =>
    intro sh hEq proofsAcc hSz hShardsOk hPowOk fuel st hpc hInv _ hrun
    have hFull : sh = pre.headers.size := by omega
    obtain ⟨fExit, stExit, hfExit, hsExit, hpcExit, hmExit, hrunExit⟩ :=
      ShardStart.exec_test (i := sh) (n := pre.headers.size)
        romStart (le_of_eq hFull) hInv.tables.phase2.shards_le
        fuel st hpc ⟨hInv.shardIdx, hInv.tables.phase2.mem_nShards⟩ hrun
    rw [ite_eq_left hFull] at hpcExit
    exact .inr ⟨proofsAcc, hSz.trans hFull, fExit, stExit, hfExit, hsExit, hpcExit,
      fun i hi => hShardsOk i (hFull.symm ▸ hi),
      fun i hi => hPowOk i (hFull.symm ▸ hi),
      by rw [hmExit]; exact hInv.totalLogup, hrunExit⟩
  | succ r ih =>
    intro sh hEq proofsAcc hSz hShardsOk hPowOk fuel st hpc hInv hZ hrun
    have hsh : sh < pre.headers.size := by omega
    have hnShardsLe : pre.headers.size ≤ 8 := hInv.tables.phase2.shards_le
    have hsh8 : sh < 8 := hsh.trans_le hnShardsLe
    set handleCap := baseHandleCap +
      sh * (ShardPrefix.shardPrefixHandleBudget + body.bodyHandleBudget)
    have hRoom : 8 * (handleCap + ShardPrefix.shardPrefixHandleBudget) + 8 < Goldilocks.order := by
      have hle : handleCap + ShardPrefix.shardPrefixHandleBudget ≤
          baseHandleCap + 8 * (ShardPrefix.shardPrefixHandleBudget + body.bodyHandleBudget) := by
        have hstep : sh * (ShardPrefix.shardPrefixHandleBudget + body.bodyHandleBudget) +
            ShardPrefix.shardPrefixHandleBudget ≤
            (sh + 1) * (ShardPrefix.shardPrefixHandleBudget + body.bodyHandleBudget) := by
          rw [Nat.succ_mul]; omega
        have hmul : (sh + 1) * (ShardPrefix.shardPrefixHandleBudget + body.bodyHandleBudget) ≤
            8 * (ShardPrefix.shardPrefixHandleBudget + body.bodyHandleBudget) :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only [handleCap]; omega
      exact ExtSlice.room_of_le hle body.budgetFits
    -- Step A (`7832 → 8556`): arbitrary-shard prefix
    rcases ShardPrefix.exec_shard_prefix okBatch hsh hRoom hpc hInv hrun with
      hPrefExh | ⟨next, a, zeta, d, q, steps, f8556, st8556, hf8556, hs8556, hpc8556, hReady, hrun8556⟩
    · exact .inl ⟨sh, hsh, .inl hPrefExh⟩
    -- Carry `mem 43 = 0` to PC `8556`:
    have hZ8556 : st8556.mem Ram.CONST_ZERO = GoldilocksExt5.zero :=
      hZero.through_prefix fuel f8556 st st8556 hpc hpc8556 hf8556 hs8556 hZ hrun hrun8556
    -- Step B (`8556 → 17700`): shard body contract
    rcases body.exec_body hsh (handleCap := handleCap) le_rfl hpc8556 hReady hZ8556 hrun8556 with
      hBodyExh | ⟨proof, f17700, st17700, hf17700, hs17700, hpc17700,
        hPAct, hPS1, hPLogs, hPS2, hPInt, hPQ, hPShape, hPConstr, hPPcs, hPPow,
        hSP17, hZ17, hT0_17, hT1_17, hTot17, hInterLast17, hAbs17, hSqz17, hPend17,
        hPers17, hCost17, hrun17700⟩
    · exact .inl ⟨sh, hsh, .inr hBodyExh⟩
    -- Certify `shardOkPinned` for shard `sh`:
    have hThisOk := shardOkPinned_of_body hInv.pinsValid hReady
      hPAct hPS1 hPLogs hPS2 hPInt hPQ hPShape hPConstr hPPcs
    -- Identify `st17700.mem (shardInterm + (steps.length - 1)) = Stark.residual proof`:
    have hResEq : Stark.residual proof = st17700.mem (Hop3ProdRam.shardInterm + (steps.length - 1)) := by
      rw [hInterLast17]
      exact residual_eq_of_toList hReady.activePos hPInt hReady.intermediates
    -- Step C (`17700 → 7832`): shard epilogue
    obtain ⟨fNext, stNext, hfNext, hsNext, hpcNext, hmNext, hrunNext⟩ :=
      exec_shard_epilogue (sh := sh) (nAct := steps.length) hcEpi
        hReady.activePos hReady.activeLe f17700 st17700 hpc17700 ⟨hT0_17, hT1_17⟩ hrun17700
    -- Epilogue frame preserves every address outside `{t 5, totalLogup, t 0}`:
    have hEpiKeep : ∀ addr, addr ≠ t 0 → addr ≠ t 5 → addr ≠ Hop3ProdRam.totalLogup →
        stNext.mem addr = st17700.mem addr := fun addr n0 n5 nTot => by
      rw [hmNext, memWrite_ne n0, memWrite_ne nTot, memWrite_ne n5]
    have hPersAll : MemAgreeOn Phase4LoopPersistentAddr st.mem stNext.mem := by
      intro addr ha
      have hne : addr ≠ t 0 ∧ addr ≠ t 5 ∧ addr ≠ Hop3ProdRam.totalLogup := by
        simp only [Phase4LoopPersistentAddr, Phase3PersistentAddr, Ram.CONST_ONE,
          Hop3ProdRam.prepCommit, Hop3ProdRam.constX, Hop3ProdRam.forkStateH, Hop3ProdRam.gamma,
          Hop3ProdRam.betaC, Hop3ProdRam.gammaC, Hop3ProdRam.circMeta, Hop3ProdRam.hdrShardAcc,
          Hop3ProdRam.claimsOff, Hop3ProdRam.pinnedOff, Hop3ProdRam.shardActCi] at ha
        simp only [t, Hop3ProdRam.t, Hop3ProdRam.tBase, Hop3ProdRam.totalLogup]
        omega
      rw [hEpiKeep addr hne.1 hne.2.1 hne.2.2, hPers17 addr ha, hReady.persistentSame addr ha]
    have hP3PersAll : MemAgreeOn Phase3PersistentAddr st.mem stNext.mem :=
      fun a ha => hPersAll a (.inl ha)
    have hForkNext : ShardStart.Fork tape stNext.mem g :=
      { state := by
          rw [hPersAll _ (.inr (.inl (by decide)))]; exact hInv.fork.state
        round := (hPersAll _ (.inr (.inl (by decide)))).trans hInv.fork.round
        absorb := (hEpiKeep _ (by decide) (by decide) (by decide)).trans hAbs17
        squeeze := (hEpiKeep _ (by decide) (by decide) (by decide)).trans hSqz17
        pending := (hEpiKeep _ (by decide) (by decide) (by decide)).trans hPend17
        empty := hInv.fork.empty
        absorbDomain := hInv.fork.absorbDomain
        squeezeDomain := hInv.fork.squeezeDomain
        round_eq := hInv.fork.round_eq }
    have hTotNext : stNext.mem Hop3ProdRam.totalLogup =
        (proofsAcc.push proof).foldl (fun acc p => acc + Stark.residual p) msgAcc := by
      rw [hmNext, memWrite_ne (by decide), memWrite_same, hTot17, ← hResEq, foldl_push_add]
    have hHandleNext : handle stNext.mem ≤ baseHandleCap +
        (sh + 1) * (ShardPrefix.shardPrefixHandleBudget + body.bodyHandleBudget) := by
      have hSame : handle stNext.mem = handle st17700.mem := by
        unfold handle; rw [hEpiKeep _ (by decide) (by decide) (by decide)]
      rw [hSame, Nat.succ_mul]
      have hEqCap : handleCap + ShardPrefix.shardPrefixHandleBudget + body.bodyHandleBudget =
          baseHandleCap + (sh * (ShardPrefix.shardPrefixHandleBudget + body.bodyHandleBudget) +
            (ShardPrefix.shardPrefixHandleBudget + body.bodyHandleBudget)) := by
        dsimp only [handleCap]; omega
      exact hCost17.trans (Nat.le_of_eq hEqCap)
    have hInvNext : ShardPrefix.ShardLoopInv tape stNext.mem sys vkMeta pre c1 g z0 x y pins
        (sh + 1) ((proofsAcc.push proof).foldl (fun acc p => acc + Stark.residual p) msgAcc)
        (baseHandleCap + (sh + 1) * (ShardPrefix.shardPrefixHandleBudget + body.bodyHandleBudget)) :=
      { tables := firstTables_congr_persistent hP3PersAll hInv.tables
        staticTables := hInv.staticTables.congr (fun a ha => hPersAll a (staticTableAddr_of_phase4Loop ha))
        fixedActive := hInv.fixedActive
        pinsValid := hInv.pinsValid
        z0Sample := hInv.z0Sample
        z0Installed := hInv.z0Installed
        lookupInstalled := hInv.lookupInstalled
        stack := (hEpiKeep _ (by decide) (by decide) (by decide)).trans hSP17
        shardIdx := by rw [hmNext, memWrite_same]
        totalLogup := hTotNext
        claimResults := claimResults_congr_phase4Loop hnShardsLe hPersAll hInv.claimResults
        pinsStored := pinsStored_congr_phase4Loop hInv.tables.phase1.ncirc_le hnShardsLe
          (fun s hs => (hInv.tables.phase2.shards_ok s hs).1.1) hInv.pinsValid hPersAll hInv.pinsStored
        beta := (hPersAll _ (.inr (.inl (by decide)))).trans hInv.beta
        gamma := (hPersAll _ (.inr (.inl (by decide)))).trans hInv.gamma
        z0Cell := (hPersAll _ (.inr (.inl (by decide)))).trans hInv.z0Cell
        fork := hForkNext
        lookupLimbs := lookupLimbs_congr_phase4Loop hPersAll hInv.lookupLimbs
        handles := hHandleNext }
    have hZNext : stNext.mem Ram.CONST_ZERO = GoldilocksExt5.zero :=
      (hEpiKeep _ (by decide) (by decide) (by decide)).trans hZ17
    -- Recurse on remaining `r` shards:
    rcases ih (sh + 1) (by omega) (proofsAcc.push proof) (by simp [hSz])
      (fun i hi => by
        by_cases hlt : i < sh
        · have hget : (proofsAcc.push proof)[i]'(by simp [hSz]; omega) = proofsAcc[i]'(by omega) :=
            Array.getElem_push_lt (by omega)
          rw [hget]; exact hShardsOk i hlt
        · have heq : i = sh := by omega
          subst i
          have hget : (proofsAcc.push proof)[sh]'(by simp [hSz]) = proof := by
            simpa [hSz] using Array.getElem_push_eq (xs := proofsAcc) (x := proof)
          rw [hget]; exact hThisOk)
      (fun i hi => by
        by_cases hlt : i < sh
        · have hget : (proofsAcc.push proof)[i]'(by simp [hSz]; omega) = proofsAcc[i]'(by omega) :=
            Array.getElem_push_lt (by omega)
          rw [hget]; exact hPowOk i hlt
        · have heq : i = sh := by omega
          subst i
          have hget : (proofsAcc.push proof)[sh]'(by simp [hSz]) = proof := by
            simpa [hSz] using Array.getElem_push_eq (xs := proofsAcc) (x := proof)
          rw [hget]; exact hPPow)
      fNext stNext hpcNext hInvNext hZNext hrunNext with
      hTailExh | ⟨proofs, hSzEnd, fEnd, stEnd, hfEnd, hsEnd, hpcEnd, hOkEnd, hPowEnd, hTotEnd, hrunEnd⟩
    · exact .inl hTailExh
    · exact .inr ⟨proofs, hSzEnd, fEnd, stEnd, by omega, by omega, hpcEnd, hOkEnd, hPowEnd, hTotEnd, hrunEnd⟩

/-! ## 6. Complete End-to-End Theorem (`0 → 1160 → 7826 → 17748` → `verifyBatchV7Core = true`) -/

/-- **Complete End-to-End `Hop 3` Micro-VM Soundness Theorem (`0 → 17748`):**
On any checked production ROM (`checkEndToEnd prog = true`) with `ConstZeroCarry` and
`ShardBodySpec`, any accepting execution
`runMicroVm prog (hop3PubIoMap innerVk claimDig) hop3Cdhz25ProdConfig.memSize maxSteps tape = some true`
either encounters a bounded rejection-sampler exhaustion event (`EndToEndExhausted`), OR
yields `(sys, vkMeta, pb)` certifying:
- `v7VkAuthDigest64 sys vkMeta = innerVk`
- `verifyBatchV7Core sys (v7VkDigest64 sys vkMeta) claimDig pb = true`! -/
theorem hop3_rom_sound_end_to_end {prog : Array VmInstr} {tape : VmTape} {maxSteps : Nat}
    {innerVk claimDig : Digest64}
    (ok : checkEndToEnd prog = true)
    (hZero : ConstZeroCarry prog (hop3PubIoMap innerVk claimDig) tape)
    (body : ShardBodySpec prog (hop3PubIoMap innerVk claimDig) tape)
    (hrun : runMicroVm prog (hop3PubIoMap innerVk claimDig)
      hop3Cdhz25ProdConfig.memSize maxSteps tape = some true) :
    ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta),
      v7VkAuthDigest64 sys vkMeta = innerVk ∧
      ((∃ pre : BatchPreamble Goldilocks Digest64,
          EndToEndExhausted body sys vkMeta pre) ∨
       ∃ pb : Hop3PinnedBatchProof,
          verifyBatchV7Core sys (v7VkDigest64 sys vkMeta) claimDig pb = true) := by
  -- Unpack ROM checks:
  have okSplit := ok
  simp only [checkEndToEnd, Bool.and_eq_true, checkAt_iff] at okSplit
  obtain ⟨⟨okP3, okBatch⟩, hcEpiAll⟩ := okSplit
  obtain ⟨hcEpi, hcStep5⟩ := codeAt_split hcEpiAll (n := 31) rfl
  have okDec : ProductionRom.checkDecoder prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp okP3).1).1).1
  have okEntry : ProductionRom.checkEntry prog = true := CircuitStep.check_entry okDec
  have okBase : ProductionRom.check prog = true := (Bool.and_eq_true_iff.mp okEntry).1
  obtain ⟨_, _, _, p2Subs, _, _, _⟩ := ProductionRom.checked okBase
  have okPoints : ProductionRom.checkPoints prog = true := (Bool.and_eq_true_iff.mp okBatch).1
  have okZeta : ProductionRom.checkZeta prog = true := (Bool.and_eq_true_iff.mp okPoints).1
  have okAlpha : ProductionRom.checkAlpha prog = true := (Bool.and_eq_true_iff.mp okZeta).1
  have okStage2 : ProductionRom.checkStageTwo prog = true := (Bool.and_eq_true_iff.mp okAlpha).1
  have okActMap : ProductionRom.checkActiveMap prog = true := (Bool.and_eq_true_iff.mp okStage2).1
  have okStart : ProductionRom.checkShardStart prog = true := (Bool.and_eq_true_iff.mp okActMap).1
  have romStart := ShardStart.checked okStart
  -- 1. Startup + Phase 1 + Phase 2 + Phase 3 (`0 → 7826`):
  obtain ⟨sys, vkMeta, pre, _, hVkAuth, hClaimDig, hP3Res⟩ :=
    StaticCarry.exec_through_phase3 okP3 hrun
  refine ⟨sys, vkMeta, hVkAuth, ?_⟩
  rcases hP3Res with hP3Exh | ⟨c1, g, z0, x, y, pins, f7826, st7826, hf7826, hpc7826, hP3St, hrun7826⟩
  · exact .inl ⟨pre, .inl hP3Exh⟩
  have hZ7826 : st7826.mem Ram.CONST_ZERO = GoldilocksExt5.zero :=
    hZero.at_phase3 maxSteps f7826 st7826 hrun hf7826 hpc7826 hrun7826
  -- 2. Initialize shard counter `t[0] := 0` (`7826 → 7832`):
  obtain ⟨f7832, st7832, hf7832, _, hpc7832, hm7832, hrun7832⟩ :=
    ShardStart.exec_zero romStart f7826 st7826 hpc7826 trivial hrun7826
  have hKeep7826 : ∀ a, a ≠ t 0 → st7832.mem a = st7826.mem a := fun a ha => by
    rw [hm7832, memWrite_ne ha]
  have hPers7832 : MemAgreeOn Phase4LoopPersistentAddr st7826.mem st7832.mem := by
    intro a ha
    apply hKeep7826
    simp only [Phase4LoopPersistentAddr, Phase3PersistentAddr, Ram.CONST_ONE,
      Hop3ProdRam.prepCommit, Hop3ProdRam.constX, Hop3ProdRam.forkStateH, Hop3ProdRam.gamma,
      Hop3ProdRam.betaC, Hop3ProdRam.gammaC, Hop3ProdRam.circMeta, Hop3ProdRam.hdrShardAcc,
      Hop3ProdRam.claimsOff, Hop3ProdRam.pinnedOff, Hop3ProdRam.shardActCi] at ha
    simp only [t, Hop3ProdRam.t, Hop3ProdRam.tBase]
    omega
  have hP3Pers7832 : MemAgreeOn Phase3PersistentAddr st7826.mem st7832.mem :=
    fun a ha => hPers7832 a (.inl ha)
  have hZ7832 : st7832.mem Ram.CONST_ZERO = GoldilocksExt5.zero :=
    (hKeep7826 _ (by decide)).trans hZ7826
  set msgAcc := st7826.mem Hop3ProdRam.totalLogup
  have hMsgEq : messagesAccumulator x y (MessageAcc.rows pre.messages) = (true, msgAcc) :=
    hP3St.msgSum
  have hHandles7832 : handle st7832.mem ≤ baseHandleCap +
      0 * (ShardPrefix.shardPrefixHandleBudget + body.bodyHandleBudget) := by
    have hSame : handle st7832.mem = handle st7826.mem := by
      unfold handle; rw [hKeep7826 _ (by decide)]
    rw [hSame, Nat.zero_mul, Nat.add_zero]
    exact hP3St.handles
  have hInv0 : ShardPrefix.ShardLoopInv tape st7832.mem sys vkMeta pre c1 g z0 x y pins 0
      ((#[] : Array Hop3ShardProof).foldl (fun acc p => acc + Stark.residual p) msgAcc)
      (baseHandleCap + 0 * (ShardPrefix.shardPrefixHandleBudget + body.bodyHandleBudget)) :=
    { tables := firstTables_congr_persistent hP3Pers7832 hP3St.tables
      staticTables := hP3St.staticTables.congr (fun a ha => hPers7832 a (staticTableAddr_of_phase4Loop ha))
      fixedActive := hP3St.fixedActive
      pinsValid := hP3St.pinsValid
      z0Sample := hP3St.z0Sample
      z0Installed := hP3St.z0Installed
      lookupInstalled := hP3St.lookupInstalled
      stack := (hKeep7826 _ (by decide)).trans hP3St.stack
      shardIdx := by rw [hm7832, memWrite_same]
      totalLogup := by
        simpa using (hKeep7826 _ (by decide))
      claimResults := claimResults_congr_phase4Loop hP3St.tables.phase2.shards_le hPers7832 hP3St.claims
      pinsStored := pinsStored_congr_phase4Loop hP3St.tables.phase1.ncirc_le
        hP3St.tables.phase2.shards_le (fun s hs => (hP3St.tables.phase2.shards_ok s hs).1.1)
        hP3St.pinsValid hPers7832 hP3St.pinsStored
      beta := (hKeep7826 _ (by decide)).trans hP3St.beta
      gamma := (hKeep7826 _ (by decide)).trans hP3St.gamma
      z0Cell := (hKeep7826 _ (by decide)).trans hP3St.z0Cell
      fork := hP3St.fork.keep (fun a ha => hKeep7826 a (Nat.ne_of_lt ha))
      lookupLimbs := lookupLimbs_congr_phase4Loop hPers7832 hP3St.slots
      handles := hHandles7832 }
  -- 3. Multi-shard induction (`7832 → 17731`, `s = 0..pre.headers.size`):
  rcases exec_shard_loop body hZero okBatch hcEpi pre.headers.size
      0 (Nat.zero_add _) #[] rfl (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
      f7832 st7832 hpc7832 hInv0 hZ7832 hrun7832 with
    hP4Exh | ⟨proofs, hPrfSz, f17731, st17731, _, _, hpc17731, hPrfsOk, hPowsOk, hTot17731, hrun17731⟩
  · exact .inl ⟨pre, .inr ⟨c1, z0, pins, hP3St.z0Sample, hP3St.z0Installed, hP3St.pinsValid, hP4Exh⟩⟩
  -- 4. Step 5 final LogUp zero check (`17731 → halt_accept`):
  have hTotZero : proofs.foldl (fun acc p => acc + Stark.residual p) msgAcc = GoldilocksExt5.zero := by
    rw [← hTot17731]
    exact exec_step5_accept p2Subs.failTrap hcStep5 hpc17731 hrun17731
  -- 5. Assemble `pb` and conclude `verifyBatchV7Core = true`:
  let pb : Hop3PinnedBatchProof := ⟨⟨pre, proofs⟩, pins⟩
  refine .inr ⟨pb, ?_⟩
  have hFriFloor : meetsCdhz25FloorHop3 0 sys.fri = true :=
    hP3St.tables.phase1.fri_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hMulti, hQpowNe⟩ := meetsCdhz25FloorHop3_props hFriFloor
  have hShPos : 0 < pre.headers.size := hP3St.tables.phase2.shards_pos
  have hShLe : pre.headers.size ≤ hop3MaxShards := hP3St.tables.phase2.shards_le
  have hPowCanon : v7PowWitnessesCanonical sys.fri pb = true := by
    unfold v7PowWitnessesCanonical
    rw [Array.all_eq_true]
    intro i hi
    have hi' : i < pre.headers.size := hPrfSz ▸ hi
    have hp := hPowsOk i hi'
    simp only [pb, Bool.and_eq_true, hQpowNe, Bool.true_or, and_true]
    exact hp
  have hAllShards :
      (pre.headers.toList.zip proofs.toList).zipIdx.all (fun (hp, shard) =>
        shardOkPinned true v7InputMmcs v7FriMmcs v7BatchChallenger sys
          (LookupMessage.installed c1 pins).2.2 x y z0 shard hp.1
          (pins.getD shard #[]) hp.2) = true := by
    rw [List.all_eq_true]
    rintro ⟨⟨hdr, prf⟩, sh⟩ hmem
    obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hmem
    simp only [Nat.zero_add, Nat.sub_zero, List.length_zip, Array.length_toList, hPrfSz,
      Nat.min_self] at hlt hget
    simp only [List.getElem_zip, Array.getElem_toList] at hget
    obtain ⟨hHdr, hPrf⟩ := Prod.mk.inj hget
    dsimp only
    have h1 : hdr = pre.headers[sh]'hlt := hHdr
    have h2 : prf = proofs[sh]'(hPrfSz.symm ▸ hlt) := hPrf
    rw [h1, h2]
    exact hPrfsOk sh hlt
  have hClaimsEq : v7BatchClaims pb = flattenShardClaims pre.headers := rfl
  have hRowsEq : (pre.messages.toList.map fun m => (m.args, m.multiplicity)) =
      MessageAcc.rows pre.messages := rfl
  have hVerifyPinned :
      verifyBatchPinned true v7InputMmcs v7FriMmcs v7BatchChallenger
        (v7BatchInit (v7BatchSeedBytes 0 sys.fri) (v7VkDigest64 sys vkMeta)) sys pb = true := by
    unfold verifyBatchPinned
    dsimp only [pb]
    have hZ0Eq := hP3St.z0Installed
    unfold Sample.beforeSample at hZ0Eq
    rw [hZ0Eq]
    dsimp only
    have hLcEq :
        lookupChallenges v7BatchChallenger
          (v7BatchChallenger.observeAll ⟨c1, true⟩ (pinnedMessage pins)) =
          LookupMessage.installed c1 pins := rfl
    rw [hLcEq, hRowsEq, hP3St.lookupInstalled]
    dsimp only
    rw [hMsgEq]
    dsimp only
    have hZeroBeq : (proofs.foldl (fun total proof => total + Stark.residual proof) msgAcc == 0) = true := by
      rw [hTotZero]; rfl
    have hShNe0 : (pre.headers.size != 0) = true := by
      simp only [bne_iff_ne, ne_eq]; omega
    have hSzBeq : (pre.headers.size == proofs.size) = true := beq_iff_eq.mpr hPrfSz.symm
    have hAll' :
        (pre.headers.toList.zip proofs.toList).zipIdx.all (fun (hp, shard) =>
          shardOkPinned true v7InputMmcs v7FriMmcs v7BatchChallenger sys
            (v7BatchChallenger.observe ⟨g, true⟩ (.ext y)) x y z0 shard hp.1
            (pins.getD shard #[]) hp.2) = true := by
      have hInst := congrArg (fun t => t.2.2) hP3St.lookupInstalled
      simpa only [hInst] using hAllShards
    simp only [hShNe0, hSzBeq, hP3St.pinsValid, hAll', hZeroBeq, Bool.and_true]
  have hShBounds : decide (0 < pre.headers.size && pre.headers.size ≤ hop3MaxShards) = true := by
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨hShPos, hShLe⟩
  unfold verifyBatchV7Core
  change meetsCdhz25FloorHop3 0 sys.fri &&
    decide (0 < pre.headers.size && pre.headers.size ≤ hop3MaxShards) &&
    Admissible.fixedActiveOk sys pre &&
    (v7ClaimDigest64 (v7BatchClaims pb) == claimDig) &&
    v7PowWitnessesCanonical sys.fri pb &&
    verifyBatchPinned (decide (1 < sys.fri.maxLogArity)) v7InputMmcs v7FriMmcs v7BatchChallenger
      (v7BatchInit (v7BatchSeedBytes 0 sys.fri) (v7VkDigest64 sys vkMeta)) sys pb = true
  rw [hFriFloor, hShBounds, hP3St.fixedActive, hClaimsEq, hClaimDig, beq_self_eq_true,
    hPowCanon, hMulti, hVerifyPinned]
  rfl

end EndToEnd

/-! ## 7. Axiom Audit Fences -/

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.EndToEnd.exec_shard_epilogue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EndToEnd.exec_shard_epilogue

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.EndToEnd.exec_step5_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EndToEnd.exec_step5_accept

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.EndToEnd.exec_shard_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EndToEnd.exec_shard_loop

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.EndToEnd.hop3_rom_sound_end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EndToEnd.hop3_rom_sound_end_to_end

end Cryptix.CertiWHIR.Exec.Hop3Rom
