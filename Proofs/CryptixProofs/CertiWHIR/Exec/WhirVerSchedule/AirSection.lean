import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.AirGkr

/-!
# Phases 2c–2d & Complete `air_section` Verification (`AirSection`)

Provides:
1. Reusable loop eliminators `elim_sampDagLoop` (shared by `air_tau_loop` & `sh_ch7_loop`)
   and `elim_rdDagMemLoop` (shared by `air_rd120_loop` & `sh_tgt_loop`).
2. `phase2c_spec` (`emitPhase2c`, 58 instructions: outer degree-5 banked AIR + 16-leaf LogUp
   sumcheck, 120 banked/shifted evals `flat120`, `outAirRhs == claim`).
3. `phase2d_spec` (`emitPhase2d`, 43 instructions: 7 shift challenges `z0..gammaSh`,
   `outShiftClaim`, degree-2 shift-batching sumcheck `zWhir`, 20 `targets`, `outShiftRhs == claim`).
4. `airSection_spec`: composes `phase2a_spec` + `phase2b_spec` + `phase2c_spec` + `phase2d_spec`
   + `WhirVerDagSpec` to construct `airSection = WhirMode.transparent.headerPrefix ++ airBody`
   satisfying `ChStuckOnTape tape ∨ verifyAirSectionTransparentWithSpec blake2bWhirOracle ... airSection =
   some { root0, zWhir, targets }` and handing off `s'` at `pcs.phase3a`!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Ext5AirSound

section Phases2cd

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-! ## 1. Shared Loop Eliminators (`elim_sampDagLoop`, `elim_rdDagMemLoop`) -/

/-- Generic 9-instruction loop (`air_tau_loop` and `sh_ch7_loop`):
samples `cnt` `Ext5` challenges via `chSampExt5`, pushing `xs[k]` to `tape.dagRegs (dagBase + k)`. -/
private theorem elim_sampDagLoop {sp : ScheduleParams} {pcs : SubPc}
    {bLoop dagBase cnt fuel : Nat} {ch0 : V7Challenger} {pend0 : ChPend} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hslice : PhaseSlice table bLoop (seqEmit bLoop
      [ iStoreImm H4MemLayout.i0 0,
        iLoadA0 H4MemLayout.i0, iBrEq cnt (bLoop + 9),
        iCall H4MemLayout.raL0 pcs.chSampExt5,
        iLoadA0 H4MemLayout.i0, iOp opChMovJ 0 0 0,
        iLoadE H4MemLayout.ret0, iOp opChDagPush dagBase 0 1,
        iOpTo opChStoreA0 H4MemLayout.i0 0 1 (bLoop + 1) ]))
    (hcntPos : 0 < cnt) (hcntLe : cnt ≤ 32)
    (hdagLt : dagBase + cnt < Goldilocks.order)
    (hbLt : bLoop + 10 < Goldilocks.order)
    (hst : s.st = bLoop)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch0 pend0 s)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (chAt : Nat → V7Challenger) (xs : Array GoldilocksExt5) (f' : Nat) (s' : FsmState),
      chAt 0 = pend0.apply ch0 ∧ xs.size = cnt ∧ f' < fuel ∧ s.step < s'.step ∧ s'.st = bLoop + 9 ∧
      (∀ k (_ : k < cnt) (hk' : k < xs.size), tape.dagRegs (dagBase + k) = xs[k]'hk') ∧
      (ChStuckOnTape tape ∨ ∀ k (_ : k < cnt) (hk' : k < xs.size),
        sampleChallengeExt5With blake2bWhirOracle (chAt k) = some (chAt (k + 1), xs[k]'hk')) ∧
      ChMemInv (chAt cnt) .empty s' ∧ CoreFrame sp s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧
        a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.i0 ∧
        a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  let keep : Nat → Prop := fun a => ChUnchanged a ∧
    a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
    a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.i0 ∧
    a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
    a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs (by rw [hst]; ps_at hslice, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ cnt) {fL : Nat} {sL : FsmState}
      {chL : V7Challenger} {pendL : ChPend},
      sL.st = bLoop + 1 →
      (rem = 0 → pendL = .empty) →
      CoreFrame sp sL → ChMemInv chL pendL sL →
      (sL.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (cnt - rem) →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (chAt : Nat → V7Challenger) (xs : Array GoldilocksExt5) (fF : Nat) (sF : FsmState),
        chAt 0 = pendL.apply chL ∧ xs.size = rem ∧ fF < fL ∧ sL.step < sF.step ∧ sF.st = bLoop + 9 ∧
        (∀ k (hk : k < rem) (hk' : k < xs.size), tape.dagRegs (dagBase + ((cnt - rem) + k)) = xs[k]'hk') ∧
        (ChStuckOnTape tape ∨ ∀ k (hk : k < rem) (hk' : k < xs.size),
          sampleChallengeExt5With blake2bWhirOracle (chAt k) = some (chAt (k + 1), xs[k]'hk')) ∧
        ChMemInv (chAt rem) .empty sF ∧ CoreFrame sp sF ∧ MemKept sL.mem sF.mem keep ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL chL pendL hstL hrem0 hfL hchL hi0L hrL
      have hp0 := hrem0 rfl; subst hp0
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at hslice, 1) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at hslice, 2) (by omega)
        (by dsimp only; rw [hi0L, Nat.sub_zero]) hr1
      dsimp only at hr2
      obtain ⟨s2, hs2, hr2⟩ : ∃ s2, s2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f2 s2 = some true := ⟨_, rfl, hr2⟩
      exact ⟨fun _ => chL, #[], f2, s2, rfl, rfl, by omega, by rw [hs2]; dsimp only; omega, by rw [hs2],
        fun _ hk _ => by omega, Or.inr (fun _ hk _ => by omega),
        chMemInv_mem_congr_core hchL (by rw [hs2]; dsimp only; omega) (fun _ _ => by rw [hs2]),
        coreFrame_of_step hfL (by rw [hs2]; dsimp only; omega) (by rw [hs2]), fun _ _ => by rw [hs2], hr2⟩
    | succ r ih =>
      intro hrle fL sL chL pendL hstL _ hfL hchL hi0L hrL
      set idx : Nat := cnt - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at hslice, 1) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hslice, 2) (by omega)
        (by dsimp only; rw [hi0L]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)) hr1
      obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hslice, 3) (gl_lt_order_of_le_65536 (by decide)) hr2
      dsimp only at hr3
      obtain ⟨_, ch1, x0, f4, s4, hf4, hstep4, hst4, hsamp0, hret4, hch4, hf4', hkept4, hr4⟩ :=
        call_chSampExt5 hs hpcs rfl
          (coreFrame_of_ge_bitrev hfL
            (b2NextHOk_preserved hfL.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
            (fun a ha => by dsimp only; rw [mw_ne (by omega)])
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)]))
          (chMemInv_mem_congr_core hchL (by dsimp only; omega) (fun a ha => by
            have hcb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
          (by dsimp only; rw [mw_eq]; rfl) (by omega) hr3
      have hi0_4 : (s4.mem H4MemLayout.i0).c0 = Goldilocks.ofNat idx := by
        rw [hkept4 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide⟩]
        dsimp only; rw [mw_ne (by decide), hi0L]
      have hi0_nat : (s4.mem H4MemLayout.i0).c0.toNat = idx := by
        rw [hi0_4]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by rw [hst4]; ps_at hslice, 4) (gl_lt_order_of_le_65536 (by decide)) hr4
      obtain ⟨f6, hf6, hr6⟩ := elim_movJ (by ps_at hslice, 5) hr5
      dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadE_abs (by ps_at hslice, 6) (gl_lt_order_of_le_65536 (by decide)) hr6
      dsimp only at hr7
      obtain ⟨hdag0, f8, hf8, hr8⟩ := elim_dagPush (by ps_at hslice, 7)
        (by dsimp only; rw [hi0_nat]; omega) hr7
      dsimp only at hdag0 hr8
      rw [hi0_nat, hret4] at hdag0
      obtain ⟨_, f9, hf9, hr9⟩ := elim_storeA0_abs (by ps_at hslice, 8) (gl_lt_order_of_le_65536 (by decide)) hr8
      dsimp only at hr9
      obtain ⟨chTail, xsTail, fF, sF, hchT0, hxsTSz, hfF, hstepF, hstF, hdagT, hsampT, hchF, hfF', hkeptF, hrF⟩ :=
        ih (by omega) rfl (fun _ => rfl)
          (coreFrame_of_ge_bitrev hf4'
            (b2NextHOk_preserved hf4'.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega)])
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega)]))
          (chMemInv_mem_congr_core hch4 (by dsimp only; omega) (fun a ha => by
            have hcb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0; omega)]))
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [hi0_4, gl_ofNat_add, show idx + 1 = cnt - r by omega]) hr9
      let chAll : Nat → V7Challenger := fun k => match k with | 0 => pendL.apply chL | k' + 1 => chTail k'
      refine ⟨chAll, #[x0] ++ xsTail, fF, sF, rfl, by simp [hxsTSz]; omega,
        by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hfF; omega,
        by clear * - hstep4 hstepF; dsimp only at *; omega, hstF, ?_, ?_, hchF, hfF', ?_, hrF⟩
      · intro k hk hk'; cases k with
        | zero => simpa using hdag0
        | succ k' =>
          have hk' : k' < r := by omega
          have h1 := hdagT k' hk' (by omega)
          rw [show cnt - r + k' = idx + (k' + 1) by omega] at h1
          simpa [Array.getElem_append, show ¬(k' + 1 < 1) by omega] using h1
      · rcases hsamp0 with hs0 | hst
        · rcases hsampT with hst | hsT
          · exact Or.inl hst
          · right; intro k hk hk'; cases k with
            | zero => dsimp only [chAll]; rw [hchT0]; simpa [ChPend.apply] using hs0
            | succ k' =>
              dsimp only [chAll]
              simpa [Array.getElem_append, show ¬(k' + 1 < 1) by omega] using hsT k' (by omega) (by omega)
        · exact Or.inl hst
      · intro a ha
        rw [hkeptF a ha]; dsimp only
        rw [mw_ne ha.2.2.2.2.2.2.1,
          hkept4 a ⟨ha.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2⟩]
        dsimp only; rw [mw_ne ha.2.1]
  obtain ⟨chAt, xs, fF, sF, hch0, hxsSz, hfF, hstepF, hstF, hdagF, hsampF, hchF, hfF', hkeptF, hrF⟩ :=
    hloop cnt (le_refl _) rfl (fun h0 => absurd h0 (by omega))
      (coreFrame_of_ge_bitrev hf
        (b2NextHOk_preserved hf.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega)]))
      (chMemInv_mem_congr_core hch (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0; omega)]))
      (by dsimp only; rw [mw_eq, Nat.sub_self]; rfl) hr0
  refine ⟨chAt, xs, fF, sF, hch0, hxsSz, by omega, by dsimp only at hstepF; omega, hstF,
    (fun k hk hk' => by simpa [Nat.sub_self] using hdagF k hk hk'), hsampF, hchF, hfF', ?_, hrF⟩
  intro a ha; rw [hkeptF a ha]; dsimp only; rw [mw_ne ha.2.2.2.2.2.2.1]

/-- Generic 10-instruction read loop (`air_rd120_loop` and `sh_tgt_loop`):
reads `cnt` `Ext5` values via `readExt5`, storing each `xs[k]` into BOTH `tape.dagRegs (dagBase + k)`
AND `mem[memDst + k]`. -/
private theorem elim_rdDagMemLoop {sp : ScheduleParams} {pcs : SubPc}
    {bLoop dagBase memDst cnt fuel : Nat} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hslice : PhaseSlice table bLoop (seqEmit bLoop
      [ iStoreImm H4MemLayout.i0 0,
        iLoadA0 H4MemLayout.i0, iBrEq cnt (bLoop + 10),
        iCall H4MemLayout.raL0 pcs.readExt5,
        iLoadA0 H4MemLayout.i0, iOp opChMovJ 0 0 0,
        iLoadE H4MemLayout.ret0, iOp opChDagPush dagBase 0 1,
        iOp opMStoreE memDst 1 0,
        iOpTo opChStoreA0 H4MemLayout.i0 0 1 (bLoop + 1) ]))
    (hcntLe : cnt ≤ 128)
    (hdagLt : dagBase + cnt < Goldilocks.order)
    (hdstLt : memDst + cnt < Goldilocks.order)
    (hdstLo : H4MemLayout.gkrRCur ≤ memDst)
    (hbLt : bLoop + 11 < Goldilocks.order)
    (hst : s.st = bLoop)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (xs : Array GoldilocksExt5) (f' : Nat) (s' : FsmState),
      xs.size = cnt ∧ f' < fuel ∧ s.step < s'.step ∧ s'.st = bLoop + 10 ∧
      (∀ k (_ : k < cnt) (hk' : k < xs.size), tape.dagRegs (dagBase + k) = xs[k]'hk') ∧
      MemHasExt5Array s'.mem memDst xs ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.ret0 ∧
        a ≠ H4MemLayout.i0 ∧ ¬(memDst ≤ a ∧ a < memDst + cnt)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  let keep : Nat → Prop := fun a => a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.ret0 ∧
    a ≠ H4MemLayout.i0 ∧ ¬(memDst ≤ a ∧ a < memDst + cnt)
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs (by rw [hst]; ps_at hslice, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ cnt) {fL : Nat} {sL : FsmState} {acc : Array GoldilocksExt5},
      sL.st = bLoop + 1 → acc.size = cnt - rem →
      (sL.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (cnt - rem) →
      MemHasExt5Array sL.mem memDst acc →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (tail : Array GoldilocksExt5) (fF : Nat) (sF : FsmState),
        tail.size = rem ∧ fF < fL ∧ sL.step < sF.step ∧ sF.st = bLoop + 10 ∧
        (∀ k (hk : k < rem) (hk' : k < tail.size), tape.dagRegs (dagBase + ((cnt - rem) + k)) = tail[k]'hk') ∧
        MemHasExt5Array sF.mem memDst (acc ++ tail) ∧ MemKept sL.mem sF.mem keep ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL acc hstL _ hi0L hmemL hrL
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at hslice, 1) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at hslice, 2) (by omega)
        (by dsimp only; rw [hi0L, Nat.sub_zero]) hr1
      dsimp only at hr2
      obtain ⟨s2, hs2, hr2⟩ : ∃ s2, s2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f2 s2 = some true := ⟨_, rfl, hr2⟩
      exact ⟨#[], f2, s2, rfl, by omega, by rw [hs2]; dsimp only; omega, by rw [hs2], fun _ hk _ => by omega,
        by rw [hs2]; simpa using hmemL, fun _ _ => by rw [hs2], hr2⟩
    | succ r ih =>
      intro hrle fL sL acc hstL haccSz hi0L hmemL hrL
      set idx : Nat := cnt - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstL]; ps_at hslice, 1) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hslice, 2) (by omega)
        (by dsimp only; rw [hi0L]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)) hr1
      obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hslice, 3) (gl_lt_order_of_le_65536 (by decide)) hr2
      dsimp only at hr3
      obtain ⟨v, f4, s4, hf4, hstep4, hst4, hret4, hkept4, hr4⟩ :=
        sub_readExt5_spec hs.hReadExt5 rfl (by dsimp only; rw [mw_eq]; rfl) (by omega) hr3
      have hi0_4 : (s4.mem H4MemLayout.i0).c0 = Goldilocks.ofNat idx := by
        rw [hkept4 _ (by decide)]; dsimp only; rw [mw_ne (by decide), hi0L]
      have hi0_nat : (s4.mem H4MemLayout.i0).c0.toNat = idx := by
        rw [hi0_4]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by rw [hst4]; ps_at hslice, 4) (gl_lt_order_of_le_65536 (by decide)) hr4
      obtain ⟨f6, hf6, hr6⟩ := elim_movJ (by ps_at hslice, 5) hr5
      dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadE_abs (by ps_at hslice, 6) (gl_lt_order_of_le_65536 (by decide)) hr6
      dsimp only at hr7
      obtain ⟨hdag0, f8, hf8, hr8⟩ := elim_dagPush (by ps_at hslice, 7) (by dsimp only; rw [hi0_nat]; omega) hr7
      dsimp only at hdag0 hr8; rw [hi0_nat, hret4] at hdag0
      obtain ⟨_, f9, hf9, hr9⟩ := elim_storeE_idx (by ps_at hslice, 8) (by dsimp only; rw [hi0_nat]; omega) hr8
      dsimp only at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_storeA0_abs (by ps_at hslice, 9) (gl_lt_order_of_le_65536 (by decide)) hr9
      dsimp only at hr10
      have hmem1 : MemHasExt5Array
          (memWrite (memWrite s4.mem (memDst + (s4.mem H4MemLayout.i0).c0.toNat) (s4.mem H4MemLayout.ret0))
            H4MemLayout.i0 (GoldilocksExt5.embed ((s4.mem H4MemLayout.i0).c0.add (Goldilocks.ofNat 1))))
          memDst (acc.push v) := by
        intro k hk
        rw [hi0_nat, mw_ne (by unfold H4MemLayout.gkrRCur H4MemLayout.i0 at *; omega)]
        by_cases hkeq : k = idx
        · subst hkeq; rw [mw_eq, hret4]
          rw [Array.getElem_push]; simp [show ¬(idx < acc.size) by omega]
        · have hklt : k < acc.size := by simp only [Array.size_push] at hk; omega
          rw [mw_ne (by omega), Array.getElem_push_lt hklt,
            hkept4 _ (by unfold H4MemLayout.gkrRCur H4MemLayout.ret0 at *; omega)]
          dsimp only; rw [mw_ne (by unfold H4MemLayout.gkrRCur H4MemLayout.raL0 at *; omega), hmemL k hklt]
      obtain ⟨tail, fF, sF, htailSz, hfF, hstepF, hstF, hdagT, hmemF, hkeptF, hrF⟩ :=
        ih (by omega) rfl (by simp only [Array.size_push]; omega)
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [hi0_4, gl_ofNat_add, show idx + 1 = cnt - r by omega]) hmem1 hr10
      have hpushAppend : acc ++ (#[v] ++ tail) = acc.push v ++ tail :=
        array_append_cons_eq_push_append acc tail v
      refine ⟨#[v] ++ tail, fF, sF, by simp [htailSz]; omega,
        by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hfF; omega,
        by clear * - hstep4 hstepF; dsimp only at *; omega, hstF, ?_, by rwa [hpushAppend], ?_, hrF⟩
      · intro k hk hk'; cases k with
        | zero => simpa using hdag0
        | succ k' =>
          have h1 := hdagT k' (by omega) (by omega)
          rw [show cnt - r + k' = idx + (k' + 1) by omega] at h1
          simpa [Array.getElem_append, show ¬(k' + 1 < 1) by omega] using h1
      · intro a ha
        rw [hkeptF a ha]; dsimp only
        rw [mw_ne ha.2.2.1, mw_ne (by rw [hi0_nat]; intro h; exact ha.2.2.2 ⟨by omega, by omega⟩),
          hkept4 a ha.2.1]; dsimp only; rw [mw_ne ha.1]
  obtain ⟨xs, fF, sF, hxsSz, hfF, hstepF, hstF, hdagF, hmemF, hkeptF, hrF⟩ :=
    hloop cnt (le_refl _) (acc := #[]) rfl (by simp) (by dsimp only; rw [mw_eq, Nat.sub_self]; rfl)
      (fun _ hk => by simp at hk) hr0
  refine ⟨xs, fF, sF, hxsSz, by omega, by dsimp only at hstepF; omega, hstF,
    (fun k hk hk' => by simpa [Nat.sub_self] using hdagF k hk hk'), by simpa using hmemF, ?_, hrF⟩
  intro a ha; rw [hkeptF a ha]; dsimp only; rw [mw_ne ha.2.2.1]

/-! ## 2. `phase2c_spec` (`emitPhase2c`, 58 Instructions) -/

/-- **Phase 2c (`emitPhase2c`) Specification:**
Samples `tauHi` (`mHi`), `zeta`, `lamNum`, `lamDen`, pushes them to `tape.dagRegs`, runs `mHi`
degree-5 outer AIR sumcheck rounds (`zHi`), reads & observes `w120` (`flat120`), asserts
`outAirRhs == claimAir`, and lands at `pcs.phase2d`! -/
theorem phase2c_spec {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {ch4 : V7Challenger} {vNum vDen : GoldilocksExt5} {root0 : Digest64} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hmIn : 5 ≤ sp.p.logNumRows ∧ sp.p.logNumRows ≤ 28)
    (hst : s.st = pcs.phase2c)
    (hf : CoreFrame sp s)
    (hch : ChMemInv ch4 .empty s)
    (hroot : MemHasDigestW8 s.mem H4MemLayout.hopRoot0W root0)
    (hvNum : s.mem H4MemLayout.vNum = vNum)
    (hvDen : s.mem H4MemLayout.vDen = vDen)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (airScBs : ByteArray) (chTau chZeta chLamN chLamD chSc : V7Challenger)
      (tauHi zHi w120 : Array GoldilocksExt5)
      (zeta lamNum lamDen claimAir : GoldilocksExt5) (f' : Nat) (s' : FsmState),
      tauHi.size = sp.mHi ∧ zHi.size = sp.mHi ∧ w120.size = 120 ∧
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase2d ∧
      (∀ i (_ : i < sp.mHi) (hi' : i < tauHi.size), tape.dagRegs (DagReg.tauHi + i) = tauHi[i]'hi') ∧
      tape.dagRegs DagReg.zeta = zeta ∧
      tape.dagRegs DagReg.lamNum = lamNum ∧
      tape.dagRegs DagReg.lamDen = lamDen ∧
      (∀ i (_ : i < sp.mHi) (hi' : i < zHi.size), tape.dagRegs (DagReg.zHi + i) = zHi[i]'hi') ∧
      (∀ i (_ : i < 120) (hi' : i < w120.size), tape.dagRegs (DagReg.flat120 + i) = w120[i]'hi') ∧
      tape.dagRegs DagReg.outAirRhs = claimAir ∧
      (ChStuckOnTape tape ∨
        (forIn (m := Option) [0:sp.mHi] (ch4, Array.mkEmpty sp.mHi)
          (fun _ st => do
            let (t', ti) ← sampleChallengeExt5With blake2bWhirOracle st.1
            pure (.yield (t', st.2.push ti))) = some (chTau, tauHi) ∧
         sampleChallengeExt5With blake2bWhirOracle chTau = some (chZeta, zeta) ∧
         sampleChallengeExt5With blake2bWhirOracle chZeta = some (chLamN, lamNum) ∧
         sampleChallengeExt5With blake2bWhirOracle chLamN = some (chLamD, lamDen) ∧
         ∀ (cur : TwoCursor) (rest : ByteArray),
           HasFrontPrefix cur (airScBs ++ rest) →
           forIn (m := Option) [0:sp.mHi]
             (cur, chLamD, (lamNum.mul vNum).add (lamDen.mul vDen), Array.mkEmpty sp.mHi)
             (fun _ st => do
               let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle 5 st.2.2.1 st.1 st.2.1
               pure (.yield (c', t', nextClaim, st.2.2.2.push α))) =
             some ({ cur with front := cur.front + airScBs.size }, chSc, claimAir, zHi) ∧
           HasFrontPrefix { cur with front := cur.front + airScBs.size } rest)) ∧
      ChMemInv chSc (.one (digestToRawDig ((blake2bDomainOfId 8).hashBytes (pushExt5Slice w120)))) s' ∧
      CoreFrame sp s' ∧ MemHasDigestW8 s'.mem H4MemLayout.hopRoot0W root0 ∧
      MemKept s.mem s'.mem (fun a => 3468 ≤ a) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hbLt : pcs.phase2c + 59 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h2dEq : pcs.phase2c + 58 = pcs.phase2d := by
    subst hpcs; unfold SubPc.ofOffset; dsimp only; omega
  have hmHiPos : 0 < sp.mHi := by unfold ScheduleParams.mHi; omega
  have hmHiLe : sp.mHi ≤ 32 := by unfold ScheduleParams.mHi; omega
  have hsub := hs.hPhase2c
  -- Split off `0..8` (`air_tau_loop`), `9..28`, `29..38` (`air_sc_loop`), `39..48` (`air_rd120_loop`), `49..57`:
  have hTauSlice : PhaseSlice table pcs.phase2c (seqEmit pcs.phase2c
      [ iStoreImm H4MemLayout.i0 0,
        iLoadA0 H4MemLayout.i0, iBrEq sp.mHi (pcs.phase2c + 9),
        iCall H4MemLayout.raL0 pcs.chSampExt5,
        iLoadA0 H4MemLayout.i0, iOp opChMovJ 0 0 0,
        iLoadE H4MemLayout.ret0, iOp opChDagPush DagReg.tauHi 0 1,
        iOpTo opChStoreA0 H4MemLayout.i0 0 1 (pcs.phase2c + 1) ]) :=
    (phaseSlice_seqEmit_split (xs :=
      [ iStoreImm H4MemLayout.i0 0,
        iLoadA0 H4MemLayout.i0, iBrEq sp.mHi (pcs.phase2c + 9),
        iCall H4MemLayout.raL0 pcs.chSampExt5,
        iLoadA0 H4MemLayout.i0, iOp opChMovJ 0 0 0,
        iLoadE H4MemLayout.ret0, iOp opChDagPush DagReg.tauHi 0 1,
        iOpTo opChStoreA0 H4MemLayout.i0 0 1 (pcs.phase2c + 1) ]) hsub).1
  obtain ⟨chTauAt, tauHi, f1, s1, hchT0, htauSz, hf1, hstep1, hst1, hdagTau, hsampTau, hch1, hf1', hkept1, hr1⟩ :=
    elim_sampDagLoop hs hpcs hTauSlice hmHiPos hmHiLe
      (by unfold DagReg.tauHi Goldilocks.order; omega) (by omega) hst hf hch hrun
  -- `9..28`: sample `zeta`, `lamNum` (`claim := lamNum * vNum`), `lamDen` (`claim := lamDen * vDen + claim`)
  have hj0_nat : (Goldilocks.ofNat 0).toNat = 0 := gl_toNat_ofNat_lt (by decide)
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeImm_abs (by rw [hst1]; ps_at hsub, 9) (gl_lt_order_of_le_65536 (by decide)) hr1
  obtain ⟨_, chZeta, zeta, f3, s3, hf3, hstep3, hst3, hsampZ, hret3, hch3, hf3', hkept3, hr3⟩ :=
    call_chSampExt5 hs hpcs rfl
      (coreFrame_of_ge_bitrev hf1'
        (b2NextHOk_preserved hf1'.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)]))
      (chMemInv_mem_congr_core hch1 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr2
  obtain ⟨_, f4, hf4, hr4⟩ := elim_loadE_abs (by rw [hst3]; ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr3
  obtain ⟨f5, hf5, hr5⟩ := elim_setA0 (by ps_at hsub, 11) hr4; dsimp only at hr5
  obtain ⟨f6, hf6, hr6⟩ := elim_movJ (by ps_at hsub, 12) hr5; dsimp only at hr6
  obtain ⟨hdagZeta, f7, hf7, hr7⟩ := elim_dagPush (by ps_at hsub, 13) (by dsimp only; rw [hj0_nat]; decide) hr6
  dsimp only at hdagZeta hr7; rw [hj0_nat, Nat.add_zero, hret3] at hdagZeta
  obtain ⟨_, f8, hf8, hr8⟩ := elim_storeImm_abs (by ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hr7; dsimp only at hr8
  obtain ⟨_, chLamN, lamNum, f9, s9, hf9, hstep9, hst9, hsampLN, hret9, hch9, hf9', hkept9, hr9⟩ :=
    call_chSampExt5 hs hpcs rfl
      (coreFrame_of_ge_bitrev hf3'
        (b2NextHOk_preserved hf3'.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega)]))
      (chMemInv_mem_congr_core hch3 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr8
  obtain ⟨_, f10, hf10, hr10⟩ := elim_loadE_abs (by rw [hst9]; ps_at hsub, 15) (gl_lt_order_of_le_65536 (by decide)) hr9
  obtain ⟨f11, hf11, hr11⟩ := elim_setA0 (by ps_at hsub, 16) hr10; dsimp only at hr11
  obtain ⟨f12, hf12, hr12⟩ := elim_movJ (by ps_at hsub, 17) hr11; dsimp only at hr12
  obtain ⟨hdagLN, f13, hf13, hr13⟩ := elim_dagPush (by ps_at hsub, 18) (by dsimp only; rw [hj0_nat]; decide) hr12
  dsimp only at hdagLN hr13; rw [hj0_nat, Nat.add_zero, hret9] at hdagLN
  obtain ⟨_, f14, hf14, hr14⟩ := elim_mulMem_abs (by ps_at hsub, 19) (gl_lt_order_of_le_65536 (by decide)) hr13; dsimp only at hr14
  obtain ⟨_, f15, hf15, hr15⟩ := elim_storeE_abs (by ps_at hsub, 20) (gl_lt_order_of_le_65536 (by decide)) hr14; dsimp only at hr15
  obtain ⟨_, f16, hf16, hr16⟩ := elim_storeImm_abs (by ps_at hsub, 21) (gl_lt_order_of_le_65536 (by decide)) hr15; dsimp only at hr16
  obtain ⟨_, chLamD, lamDen, f17, s17, hf17, hstep17, hst17, hsampLD, hret17, hch17, hf17', hkept17, hr17⟩ :=
    call_chSampExt5 hs hpcs rfl
      (coreFrame_of_ge_bitrev hf9'
        (b2NextHOk_preserved hf9'.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.claim at *; omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.claim at *; omega)]))
      (chMemInv_mem_congr_core hch9 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.claim; omega)]))
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr16
  obtain ⟨_, f18, hf18, hr18⟩ := elim_loadE_abs (by rw [hst17]; ps_at hsub, 22) (gl_lt_order_of_le_65536 (by decide)) hr17
  obtain ⟨f19, hf19, hr19⟩ := elim_setA0 (by ps_at hsub, 23) hr18; dsimp only at hr19
  obtain ⟨f20, hf20, hr20⟩ := elim_movJ (by ps_at hsub, 24) hr19; dsimp only at hr20
  obtain ⟨hdagLD, f21, hf21, hr21⟩ := elim_dagPush (by ps_at hsub, 25) (by dsimp only; rw [hj0_nat]; decide) hr20
  dsimp only at hdagLD hr21; rw [hj0_nat, Nat.add_zero, hret17] at hdagLD
  obtain ⟨_, f22, hf22, hr22⟩ := elim_mulMem_abs (by ps_at hsub, 26) (gl_lt_order_of_le_65536 (by decide)) hr21; dsimp only at hr22
  obtain ⟨_, f23, hf23, hr23⟩ := elim_addMem_abs (by ps_at hsub, 27) (gl_lt_order_of_le_65536 (by decide)) hr22; dsimp only at hr23
  obtain ⟨_, f24, hf24, hr24⟩ := elim_storeE_abs (by ps_at hsub, 28) (gl_lt_order_of_le_65536 (by decide)) hr23; dsimp only at hr24
  obtain ⟨_, f25, hf25, hr25⟩ := elim_storeImm_abs (by ps_at hsub, 29) (gl_lt_order_of_le_65536 (by decide)) hr24; dsimp only at hr25
  -- Frame through `s1 -> s3 -> s9 -> s17`:
  have hkeep17_s : ∀ a, ChUnchanged a → a ≠ H4MemLayout.raL0 → a ≠ H4MemLayout.raL1 →
      a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.ret0 → a ≠ H4MemLayout.tmpSt →
      a ≠ H4MemLayout.i0 → a ≠ H4MemLayout.claim →
      a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI2 →
      a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
      s17.mem a = s.mem a := fun a hc h0 h1 h2 hr hts hi0 hcl hsi0 hsi2 hst0 hst1 hst2 => by
    rw [hkept17 a ⟨hc, h1, h2, hr, hts, hsi0, hsi2, hst0, hst1, hst2⟩]; dsimp only
    rw [mw_ne h0, mw_ne hcl, hkept9 a ⟨hc, h1, h2, hr, hts, hsi0, hsi2, hst0, hst1, hst2⟩]; dsimp only
    rw [mw_ne h0, hkept3 a ⟨hc, h1, h2, hr, hts, hsi0, hsi2, hst0, hst1, hst2⟩]; dsimp only
    rw [mw_ne h0, hkept1 a ⟨hc, h0, h1, h2, hr, hts, hi0, hsi0, hsi2, hst0, hst1, hst2⟩]
  have hvNum9 : s9.mem H4MemLayout.vNum = vNum := by
    rw [hkept9 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide)]
    rw [hkept3 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide)]
    rw [hkept1 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, hvNum]
  have hvDen17 : s17.mem H4MemLayout.vDen = vDen := by
    rw [hkeep17_s _ (chUnchanged_488_572 (by decide) (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hvDen]
  have hcl17 : s17.mem H4MemLayout.claim = lamNum.mul vNum := by
    rw [hkept17 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_eq, hret9, hvNum9]
  have hclInitAir : (lamDen.mul vDen).add (lamNum.mul vNum) = (lamNum.mul vNum).add (lamDen.mul vDen) := by
    apply toModel_injective; simp only [ext5_toModel_add, ext5_toModel_mul]; ring
  -- `30..38`: `air_sc_loop` (`sp.mHi` deg-5 `whirScRnd` rounds, pushing `zHi` to `DagReg.zHi`):
  let scKeep : Nat → Prop := fun a => ChUnchanged a ∧
    a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
    a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧
    a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.claim ∧ a ≠ H4MemLayout.i0 ∧
    a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
    a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
    a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
    ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6)
  have hScLoop : ∀ (rem : Nat) (hrem : rem ≤ sp.mHi) {fL : Nat} {sL : FsmState}
      {chL : V7Challenger} {clL : GoldilocksExt5} {zAcc : Array GoldilocksExt5},
      sL.st = pcs.phase2c + 30 → zAcc.size = sp.mHi - rem →
      CoreFrame sp sL → ChMemInv chL .empty sL →
      (sL.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (sp.mHi - rem) →
      sL.mem H4MemLayout.claim = clL →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (bs : ByteArray) (chF : V7Challenger) (zTail : Array GoldilocksExt5)
        (clF : GoldilocksExt5) (fF : Nat) (sF : FsmState),
        zTail.size = rem ∧ fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase2c + 39 ∧
        (∀ k (hk : k < rem) (hk' : k < zTail.size), tape.dagRegs (DagReg.zHi + ((sp.mHi - rem) + k)) = zTail[k]'hk') ∧
        (ChStuckOnTape tape ∨
          ∀ (cur : TwoCursor) (rest : ByteArray), HasFrontPrefix cur (bs ++ rest) →
            forIn (m := Option) [0:rem] (cur, chL, clL, zAcc)
              (fun _ st => do
                let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle 5 st.2.2.1 st.1 st.2.1
                pure (.yield (c', t', nextClaim, st.2.2.2.push α))) =
              some ({ cur with front := cur.front + bs.size }, chF, clF, zAcc ++ zTail) ∧
            HasFrontPrefix { cur with front := cur.front + bs.size } rest) ∧
        sF.mem H4MemLayout.claim = clF ∧ ChMemInv chF .empty sF ∧ CoreFrame sp sF ∧
        MemKept sL.mem sF.mem scKeep ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL chL clL zAcc hstL _ hfL hchL hi0L hclL hrL
      obtain ⟨_, fa, hfa, hra⟩ := elim_loadA0_abs (by rw [hstL]; ps_at hsub, 30) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨fb, hfb, hrb⟩ := elim_brEq_taken (by ps_at hsub, 31) (by omega)
        (by dsimp only; rw [hi0L, Nat.sub_zero]) hra
      dsimp only at hrb
      obtain ⟨sb, hsb, hrb⟩ : ∃ sb, sb = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fb sb = some true := ⟨_, rfl, hrb⟩
      exact ⟨ByteArray.empty, chL, #[], clL, fb, sb, rfl, by omega, by rw [hsb]; dsimp only; omega, by rw [hsb],
        fun _ hk _ => by omega,
        Or.inr (fun cur rest hfr => by
          rw [byteArray_empty_append] at hfr; rw [forIn_stdRange_eq_range']
          simpa [ByteArray.size_empty] using hfr),
        (by rw [hsb]; exact hclL), chMemInv_mem_congr_core hchL (by rw [hsb]; dsimp only; omega) (fun _ _ => by rw [hsb]),
        coreFrame_of_step hfL (by rw [hsb]; dsimp only; omega) (by rw [hsb]), fun _ _ => by rw [hsb], hrb⟩
    | succ r ih =>
      intro hrle fL sL chL clL zAcc hstL hzSz hfL hchL hi0L hclL hrL
      set idx : Nat := sp.mHi - (r + 1)
      obtain ⟨_, fa, hfa, hra⟩ := elim_loadA0_abs (by rw [hstL]; ps_at hsub, 30) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨fb, hfb, hrb⟩ := elim_brEq_notTaken (by ps_at hsub, 31) (by omega)
        (by dsimp only; rw [hi0L]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)) hra
      obtain ⟨_, fc, hfc, hrc⟩ := elim_storeImm_abs (by ps_at hsub, 32) (gl_lt_order_of_le_65536 (by decide)) hrb; dsimp only at hrc
      obtain ⟨_, fd, hfd, hrd⟩ := elim_storeImm_abs (by ps_at hsub, 33) (gl_lt_order_of_le_65536 (by decide)) hrc; dsimp only at hrd
      obtain ⟨_, trans, ch1, α, cl1, fe, sE, htsz, hfe, hstepE, hstE, hsc1, hretE, hclE, hchE, hfE', hkeptE, hrE⟩ :=
        call_whirScRnd (deg := 5) (claimIn := clL) hs hpcs rfl
          (coreFrame_of_ge_bitrev hfL
            (b2NextHOk_preserved hfL.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
            (fun a ha => by dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)])
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
              mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]))
          (chMemInv_mem_congr_core hchL (by dsimp only; omega) (fun a ha => by
            have hcb := chCoreAddr_bounds ha; dsimp only
            rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg0; omega)]))
          (by decide) (by decide) (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hclL])
          (by dsimp only; rw [mw_eq]; rfl) (by omega) hrd
      have hi0_E : (sE.mem H4MemLayout.i0).c0 = Goldilocks.ofNat idx := by
        rw [hkeptE _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide,
          by unfold H4MemLayout.i0 H4MemLayout.scCoeffs; omega⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hi0L]
      have hi0_nat : (sE.mem H4MemLayout.i0).c0.toNat = idx := by
        rw [hi0_E]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      obtain ⟨_, ff, hff, hrf⟩ := elim_loadA0_abs (by rw [hstE]; ps_at hsub, 34) (gl_lt_order_of_le_65536 (by decide)) hrE
      obtain ⟨fg, hfg, hrg⟩ := elim_movJ (by ps_at hsub, 35) hrf; dsimp only at hrg
      obtain ⟨_, fh, hfh, hrh⟩ := elim_loadE_abs (by ps_at hsub, 36) (gl_lt_order_of_le_65536 (by decide)) hrg; dsimp only at hrh
      obtain ⟨hdagZ, fi, hfi, hri⟩ := elim_dagPush (by ps_at hsub, 37)
        (by dsimp only; rw [hi0_nat]; unfold DagReg.zHi Goldilocks.order; omega) hrh
      dsimp only at hdagZ hri; rw [hi0_nat, hretE] at hdagZ
      obtain ⟨_, fj, hfj, hrj⟩ := elim_storeA0_abs (by ps_at hsub, 38) (gl_lt_order_of_le_65536 (by decide)) hri; dsimp only at hrj
      obtain ⟨bsTail, chF, zTail, clF, fF, sF, hzTSz, hfF, hstepF, hstF, hdagZT, hforTail, hclF, hchF, hfF', hkeptF, hrF⟩ :=
        ih (by omega) (clL := cl1) (zAcc := zAcc.push α) rfl (by rw [Array.size_push, hzSz]; omega)
          (coreFrame_of_ge_bitrev hfE'
            (b2NextHOk_preserved hfE'.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega)])
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega)]))
          (chMemInv_mem_congr_core hchE (by dsimp only; omega) (fun a ha => by
            have hcb := chCoreAddr_bounds ha; dsimp only; rw [mw_ne (by unfold H4MemLayout.i0; omega)]))
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [hi0_E, gl_ofNat_add, show idx + 1 = sp.mHi - r by omega])
          (by dsimp only; rw [mw_ne (by decide), hclE]) hrj
      have hpushAppend : zAcc ++ (#[α] ++ zTail) = zAcc.push α ++ zTail :=
        array_append_cons_eq_push_append zAcc zTail α
      let bs1 := pushExt5Slice trans
      have hbs1Sz : bs1.size = 200 := by rw [pushExt5Slice_size, htsz]
      refine ⟨bs1 ++ bsTail, chF, #[α] ++ zTail, clF, fF, sF, by simp [hzTSz]; omega,
        by clear * - hfa hfb hfc hfd hfe hff hfg hfh hfi hfj hfF; omega,
        by clear * - hstepE hstepF; dsimp only at *; omega, hstF, ?_, ?_, hclF, hchF, hfF', ?_, hrF⟩
      · intro k hk hk'; cases k with
        | zero => simpa using hdagZ
        | succ k' =>
          have h1 := hdagZT k' (by omega) (by omega)
          rw [show sp.mHi - r + k' = idx + (k' + 1) by omega] at h1
          simpa [Array.getElem_append, show ¬(k' + 1 < 1) by omega] using h1
      · rcases hforTail with hst | hfT
        · exact Or.inl hst
        · by_cases hst : ChStuckOnTape tape
          · exact Or.inl hst
          · right; intro cur rest hfr
            rw [ByteArray.append_assoc] at hfr
            rcases hsc1 cur (bsTail ++ rest) hfr with ⟨hrec1, hfr1⟩ | hst1
            · dsimp only [ChPend.apply] at hrec1
              rw [forIn_stdRange_eq_range', List.range'_succ, List.forIn_cons]
              dsimp only; rw [hrec1, option_bind_some, option_pure_bind]; dsimp only
              have htail := hfT { cur with front := cur.front + 200 } rest hfr1
              rw [forIn_stdRange_eq_range'] at htail
              rw [forIn_range'_shift _ r 1, htail.1, hpushAppend]
              have hszEq : cur.front + 200 + bsTail.size = cur.front + (bs1 ++ bsTail).size := by
                rw [ByteArray.size_append, hbs1Sz]; omega
              dsimp only at htail ⊢
              exact ⟨by rw [hszEq], by rw [← hszEq]; exact htail.2⟩
            · exact absurd hst1 hst
      · intro a ha
        rw [hkeptF a ha]; dsimp only
        rw [mw_ne ha.2.2.2.2.2.2.2.2.2.2.1,
          hkeptE a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩]
        dsimp only; rw [mw_ne ha.2.1, mw_ne ha.2.2.2.2.1]
  obtain ⟨airScBs, chSc, zHi, claimAir, f26, s26, hzHiSz, hf26, hstep26, hst26, hdagZHi, hforSc,
    hcl26, hch26, hf26', hkept26, hr26⟩ :=
    hScLoop sp.mHi (le_refl _) (clL := (lamNum.mul vNum).add (lamDen.mul vDen)) (zAcc := #[]) rfl (by simp)
      (coreFrame_of_ge_bitrev hf17'
        (b2NextHOk_preserved hf17'.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.claim at *; omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.claim at *; omega)]))
      (chMemInv_mem_congr_core hch17 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.i0; omega), mw_ne (by unfold H4MemLayout.claim; omega)]))
      (by dsimp only; rw [mw_eq, Nat.sub_self]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq, hret17, hvDen17, hcl17, hclInitAir]) hr25
  -- `39..48`: `air_rd120_loop` (`120` reads → `DagReg.flat120` and `H4MemLayout.flat120`):
  have hRd120Slice : PhaseSlice table (pcs.phase2c + 39) (seqEmit (pcs.phase2c + 39)
      [ iStoreImm H4MemLayout.i0 0,
        iLoadA0 H4MemLayout.i0, iBrEq 120 (pcs.phase2c + 39 + 10),
        iCall H4MemLayout.raL0 pcs.readExt5,
        iLoadA0 H4MemLayout.i0, iOp opChMovJ 0 0 0,
        iLoadE H4MemLayout.ret0, iOp opChDagPush DagReg.flat120 0 1,
        iOp opMStoreE H4MemLayout.flat120 1 0,
        iOpTo opChStoreA0 H4MemLayout.i0 0 1 (pcs.phase2c + 39 + 1) ]) := by
    intro i hi; rw [seqEmit_length] at hi
    have h1 := hsub (39 + i) (by unfold emitPhase2c; rw [seqEmit_length]; simp only [List.length_cons, List.length_nil] at hi ⊢; omega)
    unfold emitPhase2c at h1
    rw [show pcs.phase2c + (39 + i) = pcs.phase2c + 39 + i by omega] at h1
    rw [h1]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by
      simp only [List.length_cons, List.length_nil] at hi; omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [seqEmit, iStoreImm, iLoadA0, iBrEq, iCall, iOp, iLoadE, iOpTo, Nat.add_assoc]
  obtain ⟨w120, f27, s27, hw120Sz, hf27, hstep27, hst27, hdag120, hw120Mem, hkept27, hr27⟩ :=
    elim_rdDagMemLoop hs hRd120Slice (by decide) (by decide) (by decide) (by decide) (by omega) hst26 hr26
  -- `49..52`: `chObsExt5 8 flat120 120`
  obtain ⟨_, f28, hf28, hr28⟩ := elim_storeImm_abs (by rw [hst27]; ps_at hsub, 49) (gl_lt_order_of_le_65536 (by decide)) hr27
  obtain ⟨_, f29, hf29, hr29⟩ := elim_storeImm_abs (by ps_at hsub, 50) (gl_lt_order_of_le_65536 (by decide)) hr28; dsimp only at hr29
  obtain ⟨_, f30, hf30, hr30⟩ := elim_storeImm_abs (by ps_at hsub, 51) (gl_lt_order_of_le_65536 (by decide)) hr29; dsimp only at hr30
  obtain ⟨_, f31, hf31, hr31⟩ := elim_storeImm_abs (by ps_at hsub, 52) (gl_lt_order_of_le_65536 (by decide)) hr30; dsimp only at hr31
  have hf27' : CoreFrame sp s27 := coreFrame_of_ge_bitrev hf26'
    (b2NextHOk_preserved hf26'.hnext (by omega)
      (hkept27 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.b2NextH H4MemLayout.flat120; omega⟩))
    (fun a ha => hkept27 a ⟨by omega, by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.flat120 at *; omega⟩)
    (fun a ha => hkept27 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.flat120 at *; omega⟩)
  have hFlatUntouched : ∀ j < w120.size, SoteLoopUntouched (H4MemLayout.flat120 + j) := by
    intro j _
    unfold SoteLoopUntouched SoteFlushUntouched H4MemLayout.flat120 H4MemLayout.b2NextH H4MemLayout.b2IsFirst H4MemLayout.b2HPrev H4MemLayout.b2TLo H4MemLayout.b2WCnt H4MemLayout.b2ByteAcc H4MemLayout.b2HCur H4MemLayout.b2PairId H4MemLayout.raL2 H4MemLayout.subI0 H4MemLayout.subI2 H4MemLayout.subT0 H4MemLayout.subT1
    omega
  obtain ⟨pend32, f32, s32, hf32, hstep32, hst32, hpend32, hch32, hf32', hkept32, hr32⟩ :=
    call_chObsExt5 (domId := 8) (src := H4MemLayout.flat120) (xs := w120) hs hpcs rfl
      (coreFrame_of_ge_bitrev hf27'
        (b2NextHOk_preserved hf27'.hnext (by dsimp only; omega)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg2 at *; omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]))
      (chMemInv_mem_congr_core hch26 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg2; omega),
          mw_ne (by unfold H4MemLayout.arg1; omega), mw_ne (by unfold H4MemLayout.arg0; omega),
          hkept27 a ⟨by unfold H4MemLayout.raL0; omega, by unfold H4MemLayout.ret0; omega,
            by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.flat120; omega⟩]))
      (by decide)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq, hw120Sz])
      (by omega) (by unfold H4MemLayout.flat120 Goldilocks.order; omega)
      (fun j hj => by dsimp only; rw [mw_ne (by unfold H4MemLayout.flat120 H4MemLayout.raL0; omega),
        mw_ne (by unfold H4MemLayout.flat120 H4MemLayout.arg2; omega),
        mw_ne (by unfold H4MemLayout.flat120 H4MemLayout.arg1; omega),
        mw_ne (by unfold H4MemLayout.flat120 H4MemLayout.arg0; omega), hw120Mem j hj])
      hFlatUntouched
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr31
  subst hpend32
  -- `53..57`: `setA0 0; movJ; dagPop outAirRhs; subMem claim; assertE0`
  obtain ⟨f33, hf33, hr33⟩ := elim_setA0 (by rw [hst32]; ps_at hsub, 53) hr32
  obtain ⟨f34, hf34, hr34⟩ := elim_movJ (by ps_at hsub, 54) hr33; dsimp only at hr34
  obtain ⟨f35, hf35, hr35⟩ := elim_dagPop (by ps_at hsub, 55) (by dsimp only; rw [hj0_nat]; decide) hr34; dsimp only at hr35
  obtain ⟨_, f36, hf36, hr36⟩ := elim_subMem_abs (by ps_at hsub, 56) (gl_lt_order_of_le_65536 (by decide)) hr35; dsimp only at hr36
  obtain ⟨hassertAir, f37, hf37, hr37⟩ := elim_assertE0 (by ps_at hsub, 57) hr36; dsimp only at hassertAir hr37
  obtain ⟨s37, hs37, hr37⟩ : ∃ s37, s37 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f37 s37 = some true := ⟨_, rfl, hr37⟩
  have hf20_lt : f20 < fuel := by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20; omega
  have hcl32 : s32.mem H4MemLayout.claim = claimAir := by
    rw [hkept32 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept27 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.claim H4MemLayout.flat120; omega⟩, hcl26]
  rw [hj0_nat, Nat.add_zero, hcl32] at hassertAir
  have hairEq : tape.dagRegs DagReg.outAirRhs = claimAir := ext5_eq_of_sub_eq_zero hassertAir
  have hroot32 : MemHasDigestW8 s32.mem H4MemLayout.hopRoot0W root0 := fun j hj => by
    rw [hkept32 _ ⟨chUnchanged_hopRoot0W hj, by unfold H4MemLayout.hopRoot0W H4MemLayout.arg0; omega,
      by unfold H4MemLayout.hopRoot0W H4MemLayout.arg1; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.raL2; omega,
      by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subI2; omega,
      by unfold H4MemLayout.hopRoot0W H4MemLayout.subT0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subT1; omega,
      by unfold H4MemLayout.hopRoot0W H4MemLayout.subT2; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.tmpSt; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg2; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg1; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg0; omega),
      hkept27 _ ⟨by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.ret0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.i0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.flat120; omega⟩,
      hkept26 _ ⟨chUnchanged_hopRoot0W hj, by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.raL1; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.raL2; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.arg0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.arg1; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.arg2; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.ret0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.tmpSt; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.claim; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.i0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.t5; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.t6; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.t7; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subI2; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subT0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subT1; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subT2; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.scCoeffs; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.i0; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.claim; omega),
      hkeep17_s _ (chUnchanged_hopRoot0W hj) (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL1; omega) (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL2; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.ret0; omega) (by unfold H4MemLayout.hopRoot0W H4MemLayout.tmpSt; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.i0; omega) (by unfold H4MemLayout.hopRoot0W H4MemLayout.claim; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega) (by unfold H4MemLayout.hopRoot0W H4MemLayout.subI2; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.subT0; omega) (by unfold H4MemLayout.hopRoot0W H4MemLayout.subT1; omega)
        (by unfold H4MemLayout.hopRoot0W H4MemLayout.subT2; omega), hroot j hj]
  have hkp32 : MemKept s.mem s32.mem (fun a => 3468 ≤ a) := fun a ha => by
    rw [hkept32 a ⟨chUnchanged_ge_616 (by omega), by unfold H4MemLayout.arg0; omega,
      by unfold H4MemLayout.arg1; omega, by unfold H4MemLayout.raL2; omega,
      by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.subI2; omega,
      by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.subT1; omega,
      by unfold H4MemLayout.subT2; omega, by unfold H4MemLayout.tmpSt; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega),
      mw_ne (by unfold H4MemLayout.arg2; omega),
      mw_ne (by unfold H4MemLayout.arg1; omega),
      mw_ne (by unfold H4MemLayout.arg0; omega),
      hkept27 a ⟨by unfold H4MemLayout.raL0; omega, by unfold H4MemLayout.ret0; omega,
        by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.flat120; omega⟩,
      hkept26 a ⟨chUnchanged_ge_616 (by omega), by unfold H4MemLayout.raL0; omega,
        by unfold H4MemLayout.raL1; omega, by unfold H4MemLayout.raL2; omega,
        by unfold H4MemLayout.arg0; omega, by unfold H4MemLayout.arg1; omega,
        by unfold H4MemLayout.arg2; omega, by unfold H4MemLayout.ret0; omega,
        by unfold H4MemLayout.tmpSt; omega, by unfold H4MemLayout.claim; omega,
        by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.t5; omega,
        by unfold H4MemLayout.t6; omega, by unfold H4MemLayout.t7; omega,
        by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.subI2; omega,
        by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.subT1; omega,
        by unfold H4MemLayout.subT2; omega, by unfold H4MemLayout.scCoeffs; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.i0; omega), mw_ne (by unfold H4MemLayout.claim; omega),
      hkeep17_s a (chUnchanged_ge_616 (by omega)) (by unfold H4MemLayout.raL0; omega)
        (by unfold H4MemLayout.raL1; omega) (by unfold H4MemLayout.raL2; omega)
        (by unfold H4MemLayout.ret0; omega) (by unfold H4MemLayout.tmpSt; omega)
        (by unfold H4MemLayout.i0; omega) (by unfold H4MemLayout.claim; omega)
        (by unfold H4MemLayout.subI0; omega) (by unfold H4MemLayout.subI2; omega)
        (by unfold H4MemLayout.subT0; omega) (by unfold H4MemLayout.subT1; omega)
        (by unfold H4MemLayout.subT2; omega)]
  refine ⟨airScBs, chTauAt sp.mHi, chZeta, chLamN, chLamD, chSc, tauHi, zHi, w120,
    zeta, lamNum, lamDen, claimAir, f37, s37, htauSz, hzHiSz, hw120Sz,
    by clear * - hf20_lt hf21 hf22 hf23 hf24 hf25 hf26 hf27 hf28 hf29 hf30 hf31 hf32 hf33 hf34 hf35 hf36 hf37; omega,
    by rw [hs37]; clear * - hstep1 hstep3 hstep9 hstep17 hstep26 hstep27 hstep32; dsimp only at *; omega,
    by rw [hs37]; dsimp only; omega, hdagTau, hdagZeta, hdagLN, hdagLD,
    (fun i hi hi' => by simpa [Nat.sub_self] using hdagZHi i hi hi'), hdag120, hairEq, ?_,
    chMemInv_mem_congr_core hch32 (by rw [hs37]; dsimp only; omega) (fun _ _ => by rw [hs37]),
    coreFrame_of_step hf32' (by rw [hs37]; dsimp only; omega) (by rw [hs37]), (by rw [hs37]; exact hroot32),
    (fun a ha => by rw [hs37]; exact hkp32 a ha), hr37⟩
  rcases hsampTau with hst | hstau
  · exact Or.inl hst
  · rcases hsampZ with hsz | hst
    · rcases hsampLN with hsln | hst
      · rcases hsampLD with hsld | hst
        · rcases hforSc with hst | hfsc
          · exact Or.inl hst
          · right
            have hforT := forIn_range_sampleExt5 htauSz (fun k hk => hstau k hk (by omega))
            rw [hchT0] at hforT
            dsimp only [ChPend.apply] at hsz hsln hsld
            refine ⟨hforT, hsz, hsln, hsld, fun cur rest hfr => ?_⟩
            rw [Array.mkEmpty_eq]
            obtain ⟨h1, h2⟩ := hfsc cur rest hfr
            have hEA : (#[] ++ zHi) = zHi := Array.empty_append
            rw [hEA] at h1
            exact ⟨h1, h2⟩
        · exact Or.inl hst
      · exact Or.inl hst
    · exact Or.inl hst

/-! ## 3. `phase2d_spec` (`emitPhase2d`, 43 Instructions) -/

/-- **Phase 2d (`emitPhase2d`) Specification:**
Samples the 7 shift-batching challenges `z0..gammaSh`, pops `outShiftClaim`, runs `sp.mIn`
degree-2 shift-batching sumcheck rounds (`zWhir`), reads & observes `targets` (`20` `Ext5`s),
asserts `outShiftRhs == claimSh`, and lands at `pcs.phase3a` with `hopRoot0W`, `zWhir`, and
`targets` live in RAM! -/
theorem phase2d_spec {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {chSc : V7Challenger} {w120 : Array GoldilocksExt5} {root0 : Digest64} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hmIn : 5 ≤ sp.p.logNumRows ∧ sp.p.logNumRows ≤ 28)
    (hst : s.st = pcs.phase2d)
    (hf : CoreFrame sp s)
    (hch : ChMemInv chSc (.one (digestToRawDig ((blake2bDomainOfId 8).hashBytes (pushExt5Slice w120)))) s)
    (hroot : MemHasDigestW8 s.mem H4MemLayout.hopRoot0W root0)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let claimSh0 := tape.dagRegs DagReg.outShiftClaim
    ∃ (shScBs : ByteArray) (ch7At : Nat → V7Challenger) (chSh : V7Challenger)
      (sh7 zWhir targets : Array GoldilocksExt5) (claimSh : GoldilocksExt5)
      (f' : Nat) (s' : FsmState),
      ch7At 0 = observeExt5SliceWith blake2bWhirOracle chSc w120 ∧
      sh7.size = 7 ∧ zWhir.size = sp.mIn ∧ targets.size = 20 ∧
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3a ∧
      tape.dagRegs DagReg.z0 = sh7[0]! ∧ tape.dagRegs DagReg.z1 = sh7[1]! ∧
      tape.dagRegs DagReg.muA = sh7[2]! ∧ tape.dagRegs DagReg.muB = sh7[3]! ∧
      tape.dagRegs DagReg.muC = sh7[4]! ∧ tape.dagRegs DagReg.muD = sh7[5]! ∧
      tape.dagRegs DagReg.gammaSh = sh7[6]! ∧
      (∀ i (_ : i < sp.mIn) (hi' : i < zWhir.size), tape.dagRegs (DagReg.zWhir + i) = zWhir[i]'hi') ∧
      (∀ i (_ : i < 20) (hi' : i < targets.size), tape.dagRegs (DagReg.targets + i) = targets[i]'hi') ∧
      tape.dagRegs DagReg.outShiftRhs = claimSh ∧
      (ChStuckOnTape tape ∨
        ((∀ k (_ : k < 7) (hk' : k < sh7.size), sampleChallengeExt5With blake2bWhirOracle (ch7At k) = some (ch7At (k + 1), sh7[k]'hk')) ∧
         ∀ (cur : TwoCursor) (rest : ByteArray),
           HasFrontPrefix cur (shScBs ++ rest) →
           forIn (m := Option) [0:sp.mIn] (cur, ch7At 7, claimSh0, Array.mkEmpty sp.mIn)
             (fun _ st => do
               let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle 2 st.2.2.1 st.1 st.2.1
               pure (.yield (c', t', nextClaim, st.2.2.2.push α))) =
             some ({ cur with front := cur.front + shScBs.size }, chSh, claimSh, zWhir) ∧
           HasFrontPrefix { cur with front := cur.front + shScBs.size } rest)) ∧
      CoreFrame sp s' ∧
      MemHasDigestW8 s'.mem H4MemLayout.hopRoot0W root0 ∧
      MemHasExt5Array s'.mem H4MemLayout.zWhir zWhir ∧
      MemHasExt5Array s'.mem H4MemLayout.targets targets ∧
      MemKept s.mem s'.mem (fun a => 3468 ≤ a) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  intro claimSh0
  have hbLt : pcs.phase2d + 44 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h3aEq : pcs.phase2d + 43 = pcs.phase3a := by
    subst hpcs; unfold SubPc.ofOffset; dsimp only; omega
  have hmInLe : sp.mIn ≤ 32 := by unfold ScheduleParams.mIn; omega
  have hsub := hs.hPhase2d
  -- `0..8`: `sh_ch7_loop` (`7` challenges → `DagReg.z0 + 0..6`):
  have hCh7Slice : PhaseSlice table pcs.phase2d (seqEmit pcs.phase2d
      [ iStoreImm H4MemLayout.i0 0,
        iLoadA0 H4MemLayout.i0, iBrEq 7 (pcs.phase2d + 9),
        iCall H4MemLayout.raL0 pcs.chSampExt5,
        iLoadA0 H4MemLayout.i0, iOp opChMovJ 0 0 0,
        iLoadE H4MemLayout.ret0, iOp opChDagPush DagReg.z0 0 1,
        iOpTo opChStoreA0 H4MemLayout.i0 0 1 (pcs.phase2d + 1) ]) :=
    (phaseSlice_seqEmit_split (xs :=
      [ iStoreImm H4MemLayout.i0 0,
        iLoadA0 H4MemLayout.i0, iBrEq 7 (pcs.phase2d + 9),
        iCall H4MemLayout.raL0 pcs.chSampExt5,
        iLoadA0 H4MemLayout.i0, iOp opChMovJ 0 0 0,
        iLoadE H4MemLayout.ret0, iOp opChDagPush DagReg.z0 0 1,
        iOpTo opChStoreA0 H4MemLayout.i0 0 1 (pcs.phase2d + 1) ]) hsub).1
  obtain ⟨ch7At, sh7, f1, s1, hch70, hsh7Sz, hf1, hstep1, hst1, hdag7, hsamp7, hch1, hf1', hkept1, hr1⟩ :=
    elim_sampDagLoop hs hpcs hCh7Slice (by decide) (by decide) (by decide) (by omega) hst hf hch hrun
  have hpendApp : (ChPend.one (digestToRawDig ((blake2bDomainOfId 8).hashBytes (pushExt5Slice w120)))).apply chSc =
      observeExt5SliceWith blake2bWhirOracle chSc w120 := by
    rw [show blake2bDomainOfId 8 = .whirSumcheck from rfl]
    unfold ChPend.apply observeExt5SliceWith observeTaggedWith blake2bWhirOracle pushExt5Slice
    dsimp only; rw [rawDigToDigest_digestToRawDig]
  rw [hpendApp] at hch70
  -- `9..13`: `setA0 0; movJ; dagPop outShiftClaim; storeE claim; storeImm i0 0`
  have hj0_nat : (Goldilocks.ofNat 0).toNat = 0 := gl_toNat_ofNat_lt (by decide)
  obtain ⟨f2, hf2, hr2⟩ := elim_setA0 (by rw [hst1]; ps_at hsub, 9) hr1
  obtain ⟨f3, hf3, hr3⟩ := elim_movJ (by ps_at hsub, 10) hr2; dsimp only at hr3
  obtain ⟨f4, hf4, hr4⟩ := elim_dagPop (by ps_at hsub, 11) (by dsimp only; rw [hj0_nat]; decide) hr3; dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_storeE_abs (by ps_at hsub, 12) (gl_lt_order_of_le_65536 (by decide)) hr4; dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_storeImm_abs (by ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hr5; dsimp only at hr6
  -- `14..23`: `sh_sc_loop` (`sp.mIn` deg-2 `whirScRnd` → `DagReg.zWhir` AND `H4MemLayout.zWhir`)
  let scKeep : Nat → Prop := fun a => ChUnchanged a ∧
    a ≠ H4MemLayout.raL0 ∧ a ≠ H4MemLayout.raL1 ∧ a ≠ H4MemLayout.raL2 ∧
    a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧ a ≠ H4MemLayout.arg2 ∧
    a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.claim ∧ a ≠ H4MemLayout.i0 ∧
    a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
    a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
    a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧
    ¬(H4MemLayout.scCoeffs ≤ a ∧ a < H4MemLayout.scCoeffs + 6) ∧
    ¬(H4MemLayout.zWhir ≤ a ∧ a < H4MemLayout.zWhir + 32)
  have hScLoop : ∀ (rem : Nat) (hrem : rem ≤ sp.mIn) {fL : Nat} {sL : FsmState}
      {chL : V7Challenger} {clL : GoldilocksExt5} {zAcc : Array GoldilocksExt5},
      sL.st = pcs.phase2d + 14 → zAcc.size = sp.mIn - rem →
      CoreFrame sp sL → ChMemInv chL .empty sL →
      (sL.mem H4MemLayout.i0).c0 = Goldilocks.ofNat (sp.mIn - rem) →
      sL.mem H4MemLayout.claim = clL →
      MemHasExt5Array sL.mem H4MemLayout.zWhir zAcc →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ (bs : ByteArray) (chF : V7Challenger) (zTail : Array GoldilocksExt5)
        (clF : GoldilocksExt5) (fF : Nat) (sF : FsmState),
        zTail.size = rem ∧ fF < fL ∧ sL.step < sF.step ∧ sF.st = pcs.phase2d + 24 ∧
        (∀ k (hk : k < rem) (hk' : k < zTail.size), tape.dagRegs (DagReg.zWhir + ((sp.mIn - rem) + k)) = zTail[k]'hk') ∧
        (ChStuckOnTape tape ∨
          ∀ (cur : TwoCursor) (rest : ByteArray), HasFrontPrefix cur (bs ++ rest) →
            forIn (m := Option) [0:rem] (cur, chL, clL, zAcc)
              (fun _ st => do
                let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle 2 st.2.2.1 st.1 st.2.1
                pure (.yield (c', t', nextClaim, st.2.2.2.push α))) =
              some ({ cur with front := cur.front + bs.size }, chF, clF, zAcc ++ zTail) ∧
            HasFrontPrefix { cur with front := cur.front + bs.size } rest) ∧
        MemHasExt5Array sF.mem H4MemLayout.zWhir (zAcc ++ zTail) ∧
        sF.mem H4MemLayout.claim = clF ∧ ChMemInv chF .empty sF ∧ CoreFrame sp sF ∧
        MemKept sL.mem sF.mem scKeep ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fL sL chL clL zAcc hstL _ hfL hchL hi0L hclL hzML hrL
      obtain ⟨_, fa, hfa, hra⟩ := elim_loadA0_abs (by rw [hstL]; ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨fb, hfb, hrb⟩ := elim_brEq_taken (by ps_at hsub, 15) (by omega)
        (by dsimp only; rw [hi0L, Nat.sub_zero]) hra
      dsimp only at hrb
      obtain ⟨sb, hsb, hrb⟩ : ∃ sb, sb = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fb sb = some true := ⟨_, rfl, hrb⟩
      exact ⟨ByteArray.empty, chL, #[], clL, fb, sb, rfl, by omega, by rw [hsb]; dsimp only; omega, by rw [hsb],
        fun _ hk _ => by omega,
        Or.inr (fun cur rest hfr => by
          rw [byteArray_empty_append] at hfr; rw [forIn_stdRange_eq_range']
          simpa [ByteArray.size_empty] using hfr),
        (by rw [hsb]; simpa using hzML), (by rw [hsb]; exact hclL),
        chMemInv_mem_congr_core hchL (by rw [hsb]; dsimp only; omega) (fun _ _ => by rw [hsb]),
        coreFrame_of_step hfL (by rw [hsb]; dsimp only; omega) (by rw [hsb]), fun _ _ => by rw [hsb], hrb⟩
    | succ r ih =>
      intro hrle fL sL chL clL zAcc hstL hzSz hfL hchL hi0L hclL hzML hrL
      set idx : Nat := sp.mIn - (r + 1)
      obtain ⟨_, fa, hfa, hra⟩ := elim_loadA0_abs (by rw [hstL]; ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨fb, hfb, hrb⟩ := elim_brEq_notTaken (by ps_at hsub, 15) (by omega)
        (by dsimp only; rw [hi0L]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega) (by omega)) hra
      obtain ⟨_, fc, hfc, hrc⟩ := elim_storeImm_abs (by ps_at hsub, 16) (gl_lt_order_of_le_65536 (by decide)) hrb; dsimp only at hrc
      obtain ⟨_, fd, hfd, hrd⟩ := elim_storeImm_abs (by ps_at hsub, 17) (gl_lt_order_of_le_65536 (by decide)) hrc; dsimp only at hrd
      obtain ⟨_, trans, ch1, α, cl1, fe, sE, htsz, hfe, hstepE, hstE, hsc1, hretE, hclE, hchE, hfE', hkeptE, hrE⟩ :=
        call_whirScRnd (deg := 2) (claimIn := clL) hs hpcs rfl
          (coreFrame_of_ge_bitrev hfL
            (b2NextHOk_preserved hfL.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
            (fun a ha => by dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)])
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
              mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]))
          (chMemInv_mem_congr_core hchL (by dsimp only; omega) (fun a ha => by
            have hcb := chCoreAddr_bounds ha; dsimp only
            rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg0; omega)]))
          (by decide) (by decide) (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hclL])
          (by dsimp only; rw [mw_eq]; rfl) (by omega) hrd
      have hi0_E : (sE.mem H4MemLayout.i0).c0 = Goldilocks.ofNat idx := by
        rw [hkeptE _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide,
          by unfold H4MemLayout.i0 H4MemLayout.scCoeffs; omega⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hi0L]
      have hi0_nat : (sE.mem H4MemLayout.i0).c0.toNat = idx := by
        rw [hi0_E]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      obtain ⟨_, ff, hff, hrf⟩ := elim_loadA0_abs (by rw [hstE]; ps_at hsub, 18) (gl_lt_order_of_le_65536 (by decide)) hrE
      obtain ⟨fg, hfg, hrg⟩ := elim_movJ (by ps_at hsub, 19) hrf; dsimp only at hrg
      obtain ⟨_, fh, hfh, hrh⟩ := elim_loadE_abs (by ps_at hsub, 20) (gl_lt_order_of_le_65536 (by decide)) hrg; dsimp only at hrh
      obtain ⟨hdagZ, fi, hfi, hri⟩ := elim_dagPush (by ps_at hsub, 21)
        (by dsimp only; rw [hi0_nat]; unfold DagReg.zWhir Goldilocks.order; omega) hrh
      dsimp only at hdagZ hri; rw [hi0_nat, hretE] at hdagZ
      obtain ⟨_, fj, hfj, hrj⟩ := elim_storeE_idx (by ps_at hsub, 22)
        (by dsimp only; rw [hi0_nat]; unfold H4MemLayout.zWhir Goldilocks.order; omega) hri; dsimp only at hrj
      obtain ⟨_, fk, hfk, hrk⟩ := elim_storeA0_abs (by ps_at hsub, 23) (gl_lt_order_of_le_65536 (by decide)) hrj; dsimp only at hrk
      have hzM1 : MemHasExt5Array
          (memWrite (memWrite sE.mem (H4MemLayout.zWhir + (sE.mem H4MemLayout.i0).c0.toNat) (sE.mem H4MemLayout.ret0))
            H4MemLayout.i0 (GoldilocksExt5.embed ((sE.mem H4MemLayout.i0).c0.add (Goldilocks.ofNat 1))))
          H4MemLayout.zWhir (zAcc.push α) := by
        intro k hk
        rw [hi0_nat, mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.i0; omega)]
        by_cases hkeq : k = idx
        · subst hkeq; rw [mw_eq, hretE]
          rw [Array.getElem_push]; simp [show ¬(idx < zAcc.size) by omega]
        · have hklt : k < zAcc.size := by simp only [Array.size_push] at hk; omega
          rw [mw_ne (by omega), Array.getElem_push_lt hklt,
            hkeptE _ ⟨chUnchanged_ge_616 (by unfold H4MemLayout.zWhir; omega),
              by unfold H4MemLayout.zWhir H4MemLayout.raL0; omega, by unfold H4MemLayout.zWhir H4MemLayout.raL1; omega,
              by unfold H4MemLayout.zWhir H4MemLayout.raL2; omega, by unfold H4MemLayout.zWhir H4MemLayout.arg0; omega,
              by unfold H4MemLayout.zWhir H4MemLayout.arg1; omega, by unfold H4MemLayout.zWhir H4MemLayout.arg2; omega,
              by unfold H4MemLayout.zWhir H4MemLayout.ret0; omega, by unfold H4MemLayout.zWhir H4MemLayout.tmpSt; omega,
              by unfold H4MemLayout.zWhir H4MemLayout.claim; omega, by unfold H4MemLayout.zWhir H4MemLayout.t5; omega,
              by unfold H4MemLayout.zWhir H4MemLayout.t6; omega, by unfold H4MemLayout.zWhir H4MemLayout.t7; omega,
              by unfold H4MemLayout.zWhir H4MemLayout.subI0; omega, by unfold H4MemLayout.zWhir H4MemLayout.subI2; omega,
              by unfold H4MemLayout.zWhir H4MemLayout.subT0; omega, by unfold H4MemLayout.zWhir H4MemLayout.subT1; omega,
              by unfold H4MemLayout.zWhir H4MemLayout.subT2; omega, by unfold H4MemLayout.zWhir H4MemLayout.scCoeffs; omega⟩]
          dsimp only; rw [mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.raL0; omega),
            mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.arg0; omega), hzML k hklt]
      obtain ⟨bsTail, chF, zTail, clF, fF, sF, hzTSz, hfF, hstepF, hstF, hdagZT, hforTail, hzMF, hclF, hchF, hfF', hkeptF, hrF⟩ :=
        ih (by omega) (clL := cl1) (zAcc := zAcc.push α) rfl (by rw [Array.size_push, hzSz]; omega)
          (coreFrame_of_ge_bitrev hfE'
            (b2NextHOk_preserved hfE'.hnext (by dsimp only; omega)
              (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [hi0_nat]; unfold H4MemLayout.zWhir H4MemLayout.b2NextH; omega)]))
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega),
              mw_ne (by rw [hi0_nat]; unfold H4MemLayout.raL0 H4MemLayout.zWhir at *; omega)])
            (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega),
              mw_ne (by rw [hi0_nat]; unfold H4MemLayout.bitrevT0 H4MemLayout.zWhir at *; omega)]))
          (chMemInv_mem_congr_core hchE (by dsimp only; omega) (fun a ha => by
            have hcb := chCoreAddr_bounds ha; dsimp only
            rw [mw_ne (by unfold H4MemLayout.i0; omega), mw_ne (by rw [hi0_nat]; unfold H4MemLayout.zWhir; omega)]))
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [hi0_E, gl_ofNat_add, show idx + 1 = sp.mIn - r by omega])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by rw [hi0_nat]; unfold H4MemLayout.zWhir H4MemLayout.claim; omega), hclE])
          hzM1 hrk
      have hpushAppend : zAcc ++ (#[α] ++ zTail) = zAcc.push α ++ zTail :=
        array_append_cons_eq_push_append zAcc zTail α
      let bs1 := pushExt5Slice trans
      have hbs1Sz : bs1.size = 80 := by rw [pushExt5Slice_size, htsz]
      refine ⟨bs1 ++ bsTail, chF, #[α] ++ zTail, clF, fF, sF, by simp [hzTSz]; omega,
        by clear * - hfa hfb hfc hfd hfe hff hfg hfh hfi hfj hfk hfF; omega,
        by clear * - hstepE hstepF; dsimp only at *; omega, hstF, ?_, ?_, by rwa [hpushAppend], hclF, hchF, hfF', ?_, hrF⟩
      · intro k hk hk'; cases k with
        | zero => simpa using hdagZ
        | succ k' =>
          have h1 := hdagZT k' (by omega) (by omega)
          rw [show sp.mIn - r + k' = idx + (k' + 1) by omega] at h1
          simpa [Array.getElem_append, show ¬(k' + 1 < 1) by omega] using h1
      · rcases hforTail with hst | hfT
        · exact Or.inl hst
        · by_cases hst : ChStuckOnTape tape
          · exact Or.inl hst
          · right; intro cur rest hfr
            rw [ByteArray.append_assoc] at hfr
            rcases hsc1 cur (bsTail ++ rest) hfr with ⟨hrec1, hfr1⟩ | hst1
            · dsimp only [ChPend.apply] at hrec1
              rw [forIn_stdRange_eq_range', List.range'_succ, List.forIn_cons]
              dsimp only; rw [hrec1, option_bind_some, option_pure_bind]; dsimp only
              have htail := hfT { cur with front := cur.front + 80 } rest hfr1
              rw [forIn_stdRange_eq_range'] at htail
              rw [forIn_range'_shift _ r 1, htail.1, hpushAppend]
              have hszEq : cur.front + 80 + bsTail.size = cur.front + (bs1 ++ bsTail).size := by
                rw [ByteArray.size_append, hbs1Sz]; omega
              dsimp only at htail ⊢
              exact ⟨by rw [hszEq], by rw [← hszEq]; exact htail.2⟩
            · exact absurd hst1 hst
      · intro a ha
        have hnotZ : ¬(H4MemLayout.zWhir ≤ a ∧ a < H4MemLayout.zWhir + 32) :=
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hkeptF a ha]; dsimp only
        rw [mw_ne ha.2.2.2.2.2.2.2.2.2.2.1,
          mw_ne (by rw [hi0_nat]; intro h; exact hnotZ ⟨by clear * - h; omega, by clear * - h hmInLe hrle; omega⟩),
          hkeptE a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩]
        dsimp only; rw [mw_ne ha.2.1, mw_ne ha.2.2.2.2.1]
  obtain ⟨shScBs, chSh, zWhir, claimSh, f7, s7, hzWhirSz, hf7, hstep7, hst7, hdagZWhir, hforSc,
    hzWhirMem, hcl7, hch7, hf7', hkept7, hr7⟩ :=
    hScLoop sp.mIn (le_refl _) (clL := tape.dagRegs DagReg.outShiftClaim) (zAcc := #[]) rfl (by simp)
      (coreFrame_of_ge_bitrev hf1'
        (b2NextHOk_preserved hf1'.hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.claim at *; omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.claim at *; omega)]))
      (chMemInv_mem_congr_core hch1 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.i0; omega), mw_ne (by unfold H4MemLayout.claim; omega)]))
      (by dsimp only; rw [mw_eq, Nat.sub_self]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq, hj0_nat]; rfl)
      (fun _ hk => by simp at hk) hr6
  -- `24..33`: `sh_tgt_loop` (`20` reads → `DagReg.targets` and `H4MemLayout.targets`)
  have hTgtSlice : PhaseSlice table (pcs.phase2d + 24) (seqEmit (pcs.phase2d + 24)
      [ iStoreImm H4MemLayout.i0 0,
        iLoadA0 H4MemLayout.i0, iBrEq 20 (pcs.phase2d + 24 + 10),
        iCall H4MemLayout.raL0 pcs.readExt5,
        iLoadA0 H4MemLayout.i0, iOp opChMovJ 0 0 0,
        iLoadE H4MemLayout.ret0, iOp opChDagPush DagReg.targets 0 1,
        iOp opMStoreE H4MemLayout.targets 1 0,
        iOpTo opChStoreA0 H4MemLayout.i0 0 1 (pcs.phase2d + 24 + 1) ]) := by
    intro i hi; rw [seqEmit_length] at hi
    have h1 := hsub (24 + i) (by unfold emitPhase2d; rw [seqEmit_length]; simp only [List.length_cons, List.length_nil] at hi ⊢; omega)
    unfold emitPhase2d at h1
    rw [show pcs.phase2d + (24 + i) = pcs.phase2d + 24 + i by omega] at h1
    rw [h1]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by
      simp only [List.length_cons, List.length_nil] at hi; omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [seqEmit, iStoreImm, iLoadA0, iBrEq, iCall, iOp, iLoadE, iOpTo, Nat.add_assoc]
  obtain ⟨targets, f8, s8, htgtSz, hf8, hstep8, hst8, hdagTgt, htgtMem, hkept8, hr8⟩ :=
    elim_rdDagMemLoop hs hTgtSlice (by decide) (by decide) (by decide) (by decide) (by omega) hst7 hr7
  -- `34..37`: `chObsExt5 8 targets 20`
  obtain ⟨_, f9, hf9, hr9⟩ := elim_storeImm_abs (by rw [hst8]; ps_at hsub, 34) (gl_lt_order_of_le_65536 (by decide)) hr8
  obtain ⟨_, f10, hf10, hr10⟩ := elim_storeImm_abs (by ps_at hsub, 35) (gl_lt_order_of_le_65536 (by decide)) hr9; dsimp only at hr10
  obtain ⟨_, f11, hf11, hr11⟩ := elim_storeImm_abs (by ps_at hsub, 36) (gl_lt_order_of_le_65536 (by decide)) hr10; dsimp only at hr11
  obtain ⟨_, f12, hf12, hr12⟩ := elim_storeImm_abs (by ps_at hsub, 37) (gl_lt_order_of_le_65536 (by decide)) hr11; dsimp only at hr12
  have hf8' : CoreFrame sp s8 := coreFrame_of_ge_bitrev hf7'
    (b2NextHOk_preserved hf7'.hnext (by omega)
      (hkept8 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.b2NextH H4MemLayout.targets; omega⟩))
    (fun a ha => hkept8 a ⟨by omega, by unfold H4MemLayout.raL0 H4MemLayout.ret0 at *; omega,
      by unfold H4MemLayout.raL0 H4MemLayout.i0 at *; omega, by unfold H4MemLayout.raL0 H4MemLayout.targets at *; omega⟩)
    (fun a ha => hkept8 a ⟨by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.ret0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.i0 at *; omega,
      by unfold H4MemLayout.bitrevT0 H4MemLayout.targets at *; omega⟩)
  have hTgtUntouched : ∀ j < targets.size, SoteLoopUntouched (H4MemLayout.targets + j) := by
    intro j _
    unfold SoteLoopUntouched SoteFlushUntouched H4MemLayout.targets H4MemLayout.b2NextH H4MemLayout.b2IsFirst H4MemLayout.b2HPrev H4MemLayout.b2TLo H4MemLayout.b2WCnt H4MemLayout.b2ByteAcc H4MemLayout.b2HCur H4MemLayout.b2PairId H4MemLayout.raL2 H4MemLayout.subI0 H4MemLayout.subI2 H4MemLayout.subT0 H4MemLayout.subT1
    omega
  obtain ⟨pend13, f13, s13, hf13, hstep13, hst13, hpend13, hch13, hf13', hkept13, hr13⟩ :=
    call_chObsExt5 (domId := 8) (src := H4MemLayout.targets) (xs := targets) hs hpcs rfl
      (coreFrame_of_ge_bitrev hf8'
        (b2NextHOk_preserved hf8'.hnext (by dsimp only; omega)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
        (fun a ha => by dsimp only; rw [mw_ne (by omega), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg2 at *; omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg1 at *; omega),
          mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.arg0 at *; omega)])
        (fun a ha => by dsimp only; rw [mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.raL0 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg2 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg1 at *; omega),
          mw_ne (by unfold H4MemLayout.bitrevT0 H4MemLayout.arg0 at *; omega)]))
      (chMemInv_mem_congr_core hch7 (by dsimp only; omega) (fun a ha => by
        have hcb := chCoreAddr_bounds ha; dsimp only
        rw [mw_ne (by unfold H4MemLayout.raL0; omega), mw_ne (by unfold H4MemLayout.arg2; omega),
          mw_ne (by unfold H4MemLayout.arg1; omega), mw_ne (by unfold H4MemLayout.arg0; omega),
          hkept8 a ⟨by unfold H4MemLayout.raL0; omega, by unfold H4MemLayout.ret0; omega,
            by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.targets; omega⟩]))
      (by decide)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by dsimp only; rw [mw_ne (by decide), mw_eq, htgtSz])
      (by omega) (by unfold H4MemLayout.targets Goldilocks.order; omega)
      (fun j hj => by dsimp only; rw [mw_ne (by unfold H4MemLayout.targets H4MemLayout.raL0; omega),
        mw_ne (by unfold H4MemLayout.targets H4MemLayout.arg2; omega),
        mw_ne (by unfold H4MemLayout.targets H4MemLayout.arg1; omega),
        mw_ne (by unfold H4MemLayout.targets H4MemLayout.arg0; omega), htgtMem j hj])
      hTgtUntouched
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hr12
  -- `38..42`: `setA0 0; movJ; dagPop outShiftRhs; subMem claim; assertE0`
  obtain ⟨f14, hf14, hr14⟩ := elim_setA0 (by rw [hst13]; ps_at hsub, 38) hr13
  obtain ⟨f15, hf15, hr15⟩ := elim_movJ (by ps_at hsub, 39) hr14; dsimp only at hr15
  obtain ⟨f16, hf16, hr16⟩ := elim_dagPop (by ps_at hsub, 40) (by dsimp only; rw [hj0_nat]; decide) hr15; dsimp only at hr16
  obtain ⟨_, f17, hf17, hr17⟩ := elim_subMem_abs (by ps_at hsub, 41) (gl_lt_order_of_le_65536 (by decide)) hr16; dsimp only at hr17
  obtain ⟨hassertSh, f18, hf18, hr18⟩ := elim_assertE0 (by ps_at hsub, 42) hr17; dsimp only at hassertSh hr18
  obtain ⟨s18, hs18, hr18⟩ : ∃ s18, s18 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f18 s18 = some true := ⟨_, rfl, hr18⟩
  have hcl13 : s13.mem H4MemLayout.claim = claimSh := by
    rw [hkept13 _ ⟨chUnchanged_488_572 (by decide) (by decide), by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩]; dsimp only
    rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkept8 _ ⟨by decide, by decide, by decide, by unfold H4MemLayout.claim H4MemLayout.targets; omega⟩, hcl7]
  rw [hj0_nat, Nat.add_zero, hcl13] at hassertSh
  have hshEq : tape.dagRegs DagReg.outShiftRhs = claimSh := ext5_eq_of_sub_eq_zero hassertSh
  have hsh7_at : ∀ i (hi : i < 7), tape.dagRegs (DagReg.z0 + i) = sh7[i]! := fun i hi => by
    rw [hdag7 i hi (by omega), getElem!_pos sh7 i (by omega)]
  have hkp18 : MemKept s.mem s18.mem (fun a => 3468 ≤ a) := fun a ha => by
    rw [hs18]; dsimp only
    rw [hkept13 a ⟨chUnchanged_ge_616 (by omega), by unfold H4MemLayout.arg0; omega,
      by unfold H4MemLayout.arg1; omega, by unfold H4MemLayout.raL2; omega,
      by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.subI2; omega,
      by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.subT1; omega,
      by unfold H4MemLayout.subT2; omega, by unfold H4MemLayout.tmpSt; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.raL0; omega),
      mw_ne (by unfold H4MemLayout.arg2; omega),
      mw_ne (by unfold H4MemLayout.arg1; omega),
      mw_ne (by unfold H4MemLayout.arg0; omega),
      hkept8 a ⟨by unfold H4MemLayout.raL0; omega, by unfold H4MemLayout.ret0; omega,
        by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.targets; omega⟩,
      hkept7 a ⟨chUnchanged_ge_616 (by omega), by unfold H4MemLayout.raL0; omega,
        by unfold H4MemLayout.raL1; omega, by unfold H4MemLayout.raL2; omega,
        by unfold H4MemLayout.arg0; omega, by unfold H4MemLayout.arg1; omega,
        by unfold H4MemLayout.arg2; omega, by unfold H4MemLayout.ret0; omega,
        by unfold H4MemLayout.tmpSt; omega, by unfold H4MemLayout.claim; omega,
        by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.t5; omega,
        by unfold H4MemLayout.t6; omega, by unfold H4MemLayout.t7; omega,
        by unfold H4MemLayout.subI0; omega, by unfold H4MemLayout.subI2; omega,
        by unfold H4MemLayout.subT0; omega, by unfold H4MemLayout.subT1; omega,
        by unfold H4MemLayout.subT2; omega, by unfold H4MemLayout.scCoeffs; omega,
        by unfold H4MemLayout.zWhir; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.i0; omega), mw_ne (by unfold H4MemLayout.claim; omega),
      hkept1 a ⟨chUnchanged_ge_616 (by omega), by unfold H4MemLayout.raL0; omega,
        by unfold H4MemLayout.raL1; omega, by unfold H4MemLayout.raL2; omega,
        by unfold H4MemLayout.ret0; omega, by unfold H4MemLayout.tmpSt; omega,
        by unfold H4MemLayout.i0; omega, by unfold H4MemLayout.subI0; omega,
        by unfold H4MemLayout.subI2; omega, by unfold H4MemLayout.subT0; omega,
        by unfold H4MemLayout.subT1; omega, by unfold H4MemLayout.subT2; omega⟩]
  refine ⟨shScBs, ch7At, chSh, sh7, zWhir, targets, claimSh, f18, s18, hch70, hsh7Sz, hzWhirSz, htgtSz,
    by clear * - hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18; omega,
    by rw [hs18]; clear * - hstep1 hstep7 hstep8 hstep13; dsimp only at *; omega,
    by rw [hs18]; dsimp only; omega,
    by simpa using hsh7_at 0 (by decide), hsh7_at 1 (by decide), hsh7_at 2 (by decide),
    hsh7_at 3 (by decide), hsh7_at 4 (by decide), hsh7_at 5 (by decide), hsh7_at 6 (by decide),
    (fun i hi hi' => by simpa [Nat.sub_self] using hdagZWhir i hi hi'), hdagTgt, hshEq, ?_,
    coreFrame_of_step hf13' (by rw [hs18]; dsimp only; omega) (by rw [hs18]), ?_, ?_, ?_, hkp18, hr18⟩
  · rcases hsamp7 with hst | hs7
    · exact Or.inl hst
    · rcases hforSc with hst | hfsc
      · exact Or.inl hst
      · exact Or.inr ⟨hs7, fun cur rest hfr => by
          rw [Array.mkEmpty_eq]; have h := hfsc cur rest hfr; rwa [Array.empty_append] at h⟩
  · intro j hj; rw [hs18]; dsimp only
    rw [hkept13 _ ⟨chUnchanged_hopRoot0W hj, by unfold H4MemLayout.hopRoot0W H4MemLayout.arg0; omega,
      by unfold H4MemLayout.hopRoot0W H4MemLayout.arg1; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.raL2; omega,
      by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subI2; omega,
      by unfold H4MemLayout.hopRoot0W H4MemLayout.subT0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subT1; omega,
      by unfold H4MemLayout.hopRoot0W H4MemLayout.subT2; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.tmpSt; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg2; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg1; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.arg0; omega),
      hkept8 _ ⟨by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.ret0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.i0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.targets; omega⟩,
      hkept7 _ ⟨chUnchanged_hopRoot0W hj, by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.raL1; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.raL2; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.arg0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.arg1; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.arg2; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.ret0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.tmpSt; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.claim; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.i0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.t5; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.t6; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.t7; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subI2; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subT0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subT1; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subT2; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.scCoeffs; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.zWhir; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.i0; omega),
      mw_ne (by unfold H4MemLayout.hopRoot0W H4MemLayout.claim; omega),
      hkept1 _ ⟨chUnchanged_hopRoot0W hj, by unfold H4MemLayout.hopRoot0W H4MemLayout.raL0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.raL1; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.raL2; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.ret0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.tmpSt; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.i0; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subI0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subI2; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subT0; omega,
        by unfold H4MemLayout.hopRoot0W H4MemLayout.subT1; omega, by unfold H4MemLayout.hopRoot0W H4MemLayout.subT2; omega⟩,
      hroot j hj]
  · intro j hj; rw [hs18]; dsimp only
    rw [hkept13 _ ⟨chUnchanged_ge_616 (by unfold H4MemLayout.zWhir; omega),
      by unfold H4MemLayout.zWhir H4MemLayout.arg0; omega, by unfold H4MemLayout.zWhir H4MemLayout.arg1; omega,
      by unfold H4MemLayout.zWhir H4MemLayout.raL2; omega, by unfold H4MemLayout.zWhir H4MemLayout.subI0; omega,
      by unfold H4MemLayout.zWhir H4MemLayout.subI2; omega, by unfold H4MemLayout.zWhir H4MemLayout.subT0; omega,
      by unfold H4MemLayout.zWhir H4MemLayout.subT1; omega, by unfold H4MemLayout.zWhir H4MemLayout.subT2; omega,
      by unfold H4MemLayout.zWhir H4MemLayout.tmpSt; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.raL0; omega),
      mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.arg2; omega),
      mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.arg1; omega),
      mw_ne (by unfold H4MemLayout.zWhir H4MemLayout.arg0; omega),
      hkept8 _ ⟨by unfold H4MemLayout.zWhir H4MemLayout.raL0; omega, by unfold H4MemLayout.zWhir H4MemLayout.ret0; omega,
        by unfold H4MemLayout.zWhir H4MemLayout.i0; omega, by unfold H4MemLayout.zWhir H4MemLayout.targets; omega⟩]
    simpa using hzWhirMem j (by simpa using hj)
  · intro j hj; rw [hs18]; dsimp only
    rw [hkept13 _ ⟨chUnchanged_ge_616 (by unfold H4MemLayout.targets; omega),
      by unfold H4MemLayout.targets H4MemLayout.arg0; omega, by unfold H4MemLayout.targets H4MemLayout.arg1; omega,
      by unfold H4MemLayout.targets H4MemLayout.raL2; omega, by unfold H4MemLayout.targets H4MemLayout.subI0; omega,
      by unfold H4MemLayout.targets H4MemLayout.subI2; omega, by unfold H4MemLayout.targets H4MemLayout.subT0; omega,
      by unfold H4MemLayout.targets H4MemLayout.subT1; omega, by unfold H4MemLayout.targets H4MemLayout.subT2; omega,
      by unfold H4MemLayout.targets H4MemLayout.tmpSt; omega⟩]
    dsimp only; rw [mw_ne (by unfold H4MemLayout.targets H4MemLayout.raL0; omega),
      mw_ne (by unfold H4MemLayout.targets H4MemLayout.arg2; omega),
      mw_ne (by unfold H4MemLayout.targets H4MemLayout.arg1; omega),
      mw_ne (by unfold H4MemLayout.targets H4MemLayout.arg0; omega), htgtMem j hj]

/-! ## 4. Complete `air_section` Composition Theorem (`airSection_spec`) -/

/-- **Complete Transparent `air_section` (`F9 04`) Soundness (Phases 2a–2d + `WhirVerDagSpec`):**
Given `s` at `pcs.phase2a` with `CoreFrame`, `PubDigestsMem`, and `WhirVerDagSpec` on `tape.dagRegs`,
constructs a concrete `airSection : ByteArray` (`F9 04` header + serialized transcript) such that
`ChStuckOnTape tape ∨ verifyAirSectionTransparentWithSpec blake2bWhirOracle ... airSection = some { root0, zWhir, targets }`,
and hands off `s'` at `pcs.phase3a` with `CoreFrame`, `hopRoot0W = root0`, `zWhir`, and `targets`! -/
theorem airSection_spec {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat}
    {innerPubEntries : Array SignedPubEntry}
    {evalAir : Array GoldilocksExt5 → MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 →
      GoldilocksExt5 → GoldilocksExt5}
    {evalLeaves : GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5 →
      MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 → Option (GoldilocksExt5 × GoldilocksExt5)}
    {innerVk claim hop3Vk : Digest64} {hop4aVk? : Option Digest64} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hmode : sp.p.mode = .transparent) (hcols : sp.p.numCols = 20)
    (hmIn : 5 ≤ sp.p.logNumRows ∧ sp.p.logNumRows ≤ 28)
    (hseed4 : sp.p.encodeSeedHeader.size % 4 = 0) (hseedLe : sp.p.encodeSeedHeader.size ≤ 152)
    (hdag : WhirVerDagSpec sp.p sp.isBridged innerPubEntries evalAir evalLeaves
      innerVk claim (if sp.isBridged then some hop3Vk else none) tape.dagRegs)
    (hdagInner : DagHasDigestLimbs tape.dagRegs DagReg.pubInnerVk innerVk)
    (hdagClaim : DagHasDigestLimbs tape.dagRegs DagReg.pubClaimDig claim)
    (hdagHop3 : sp.isBridged = true → DagHasDigestLimbs tape.dagRegs DagReg.pubHop3Vk hop3Vk)
    (hst : s.st = pcs.phase2a)
    (hf : CoreFrame sp s)
    (hpd : PubDigestsMem s.mem innerVk claim hop3Vk hop4aVk?)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (airBody : ByteArray) (root0 : Digest64) (zWhir targets : Array GoldilocksExt5)
      (f' : Nat) (s' : FsmState),
      zWhir.size = sp.p.logNumRows ∧ targets.size = 20 ∧
      f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3a ∧
      (ChStuckOnTape tape ∨
        verifyAirSectionTransparentWithSpec blake2bWhirOracle evalAir evalLeaves sp.p
          (airPubIoBytes sp.isBridged innerVk claim hop3Vk) innerPubEntries
          (WhirMode.transparent.headerPrefix ++ airBody) = some { root0, zWhir, targets }) ∧
      CoreFrame sp s' ∧
      MemHasDigestW8 s'.mem H4MemLayout.hopRoot0W root0 ∧
      MemHasExt5Array s'.mem H4MemLayout.zWhir zWhir ∧
      MemHasExt5Array s'.mem H4MemLayout.targets targets ∧
      (∀ i < 20, ∀ (hi' : i < targets.size), tape.dagRegs (DagReg.targets + i) = targets[i]'hi') ∧
      MemKept s.mem s'.mem (fun a => 3468 ≤ a) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  -- Phase 2a:
  obtain ⟨root0, ch2, ch3, alphaLu, betaBus, den0, f2a, s2a, hf2a, hstep2a, hst2a, hdenNe0,
    hdagAlpha, hdagBeta, hsamp2a, hroot2a, hch2a, hvDen2a, hvNum2a, hgkrCur2a, hf2a', hkp2a, hr2a⟩ :=
    phase2a_spec hs hpcs hseed4 hseedLe hst hf hpd hrun
  -- Phase 2b:
  obtain ⟨gkrBs, ch4, rLu, vNumF, vDenF, f2b, s2b, hrLuSz, hf2b, hstep2b, hst2b,
    hdagRSlot, hdagRHiLu, hverifyGkr, hch2b, hf2b', hroot2b, hvNum2b, hvDen2b, hkp2b, hr2b⟩ :=
    phase2b_spec hs hpcs hmIn hdenNe0 hst2a hf2a' hch2a hroot2a hgkrCur2a hvNum2a hvDen2a hr2a
  -- Phase 2c:
  obtain ⟨airScBs, chTau, chZeta, chLamN, chLamD, chSc, tauHi, zHi, w120, zeta, lamNum, lamDen,
    claimAir, f2c, s2c, htauSz, hzHiSz, hw120Sz, hf2c, hstep2c, hst2c, hdagTau, hdagZeta, hdagLN,
    hdagLD, hdagZHi, hdag120, hairEq, hfor2c, hch2c, hf2c', hroot2c, hkp2c, hr2c⟩ :=
    phase2c_spec hs hpcs hmIn hst2b hf2b' hch2b hroot2b hvNum2b hvDen2b hr2b
  -- Phase 2d:
  obtain ⟨shScBs, ch7At, chSh, sh7, zWhir, targets, claimSh, f2d, s2d, hch70, hsh7Sz, hzWhirSz,
    htgtSz, hf2d, hstep2d, hst2d, hdagZ0, hdagZ1, hdagMuA, hdagMuB, hdagMuC, hdagMuD, hdagGSh,
    hdagZWhir, hdagTgt, hshEq, hfor2d, hf2d', hroot2d, hzWhir2d, htgt2d, hkp2d, hr2d⟩ :=
    phase2d_spec hs hpcs hmIn hst2c hf2c' hch2c hroot2c hr2c
  -- Assemble the complete `airBody`:
  let airBody : ByteArray :=
    pushDigest64 ByteArray.empty root0 ++
    den0.pushBytes ByteArray.empty ++
    gkrBs ++ airScBs ++ pushExt5Slice w120 ++ shScBs ++ pushExt5Slice targets
  refine ⟨airBody, root0, zWhir, targets, f2d, s2d, hzWhirSz, htgtSz, by omega, by omega, hst2d, ?_,
    hf2d', hroot2d, hzWhir2d, htgt2d, hdagTgt,
    (fun a ha => by rw [hkp2d a ha, hkp2c a ha, hkp2b a ha, hkp2a a ha]), hr2d⟩
  rcases hsamp2a with ⟨hsA, hsB⟩ | hst
  · rcases hverifyGkr with hst | hvgkr
    · exact Or.inl hst
    · rcases hfor2c with hst | ⟨hforTau, hsZ, hsLN, hsLD, hforAirSc⟩
      · exact Or.inl hst
      · rcases hfor2d with hst | ⟨hs7, hforShSc⟩
        · exact Or.inl hst
        · right
          -- Instantiate `WhirVerDagSpec` outputs:
          have hpubRat : computeSignedPubRat alphaLu betaBus innerPubEntries = some (tape.dagRegs DagReg.outPubRat) := by
            rw [← hdagAlpha, ← hdagBeta]
            exact hdag.hPubRat hdagInner hdagClaim (by cases hbr : sp.isBridged <;> simp [hdagHop3, hbr])
          have hw120Eq : Array.ofFn (n := 120) (fun i => tape.dagRegs (DagReg.flat120 + i.val)) = w120 := by
            apply Array.ext
            · simp [hw120Sz]
            · intro i hi hi'; rw [Array.size_ofFn] at hi; simp [hdag120 i hi hi']
          have hzHiEq : Array.ofFn (n := sp.p.logNumRows - 2) (fun i => tape.dagRegs (DagReg.zHi + i.val)) = zHi := by
            apply Array.ext
            · simp [hzHiSz, ScheduleParams.mHi]
            · intro i hi hi'; rw [Array.size_ofFn] at hi; simp [hdagZHi i (by unfold ScheduleParams.mHi; omega) hi']
          have hrSlotEq : Array.ofFn (n := 4) (fun i => tape.dagRegs (DagReg.rSlot + i.val)) = rLu.extract 0 4 := by
            apply Array.ext
            · simp [hrLuSz]; omega
            · intro i hi _; rw [Array.size_ofFn] at hi; simp [hdagRSlot i hi (by omega), Array.getElem_extract]
          have htauEq : Array.ofFn (n := sp.p.logNumRows - 2) (fun i => tape.dagRegs (DagReg.tauHi + i.val)) = tauHi := by
            apply Array.ext
            · simp [htauSz, ScheduleParams.mHi]
            · intro i hi hi'; rw [Array.size_ofFn] at hi; simp [hdagTau i (by unfold ScheduleParams.mHi; omega) hi']
          have hrHiLuEq : Array.ofFn (n := sp.p.logNumRows - 2) (fun i => tape.dagRegs (DagReg.rHiLu + i.val)) = rLu.extract 4 rLu.size := by
            apply Array.ext
            · simp [hrLuSz]
            · intro i hi _; rw [Array.size_ofFn] at hi; simp [hdagRHiLu i (by unfold ScheduleParams.mHi; omega) (by omega), Array.getElem_extract]
          have hzWhirEq : Array.ofFn (n := sp.p.logNumRows) (fun i => tape.dagRegs (DagReg.zWhir + i.val)) = zWhir := by
            apply Array.ext
            · simp [hzWhirSz, ScheduleParams.mIn]
            · intro i hi hi'; rw [Array.size_ofFn] at hi; simp [hdagZWhir i (by unfold ScheduleParams.mIn; omega) hi']
          have htgtEq : Array.ofFn (n := 20) (fun i => tape.dagRegs (DagReg.targets + i.val)) = targets := by
            apply Array.ext
            · simp [htgtSz]
            · intro i hi hi'; rw [Array.size_ofFn] at hi; simp [hdagTgt i hi hi']
          obtain ⟨wCur, wShift, eqTauZ, eqRluZ, luNum, luDen, hwCur, hwShift, heqTau, heqRlu, hleaves, hairRhs⟩ := hdag.hAirRhs
          rw [hw120Eq] at hwCur hwShift
          rw [htauEq, hzHiEq] at heqTau
          rw [hrHiLuEq, hzHiEq] at heqRlu
          rw [hdagAlpha, hdagBeta, hrSlotEq, hzHiEq] at hleaves
          rw [hzHiEq, hdagZeta, hdagLN, hdagLD] at hairRhs
          have hshClaim := hdag.hShiftClaim wCur wShift (by rwa [hw120Eq]) (by rwa [hw120Eq])
          rw [hdagZ0, hdagZ1, hdagMuA, hdagMuB, hdagMuC, hdagMuD, hdagGSh] at hshClaim
          obtain ⟨wA, wB, wS, wC, hwSh, hshRhs⟩ := hdag.hShiftRhs
          rw [hzHiEq, hzWhirEq, hdagZ0, hdagZ1, hdagMuA, hdagMuB, hdagMuC, hdagMuD] at hwSh
          rw [htgtEq, hdagGSh] at hshRhs
          -- Step through `TwoCursor` on `WhirMode.transparent.headerPrefix ++ airBody`:
          have hinit := twoCursor_init_transparent airBody ByteArray.empty
          simp only [byteArray_append_empty] at hinit
          rcases hinit with ⟨hinitC, hfr0, _⟩
          let cInit : TwoCursor :=
            { bytes := WhirMode.transparent.headerPrefix ++ airBody,
              front := 4,
              back := (WhirMode.transparent.headerPrefix ++ airBody).size }
          have hfr0' : HasFrontPrefix cInit
            (pushDigest64 ByteArray.empty root0 ++ (den0.pushBytes ByteArray.empty ++ gkrBs ++
              (airScBs ++ (pushExt5Slice w120 ++ (shScBs ++ pushExt5Slice targets))))) := by
            simpa [cInit, airBody, ByteArray.append_assoc] using hfr0
          obtain ⟨hrdRoot, hfr1⟩ := readFrontDigest64_of_hasFrontPrefix hfr0'
          obtain ⟨hgkrOk, hfr2⟩ := hvgkr _ _ hfr1
          obtain ⟨hairScOk, hfr3⟩ := hforAirSc _ _ hfr2
          obtain ⟨hrd120Ok, hfr4⟩ := forIn_range_readFrontExt5 w120 hw120Sz _ _ (Array.mkEmpty 120) hfr3
          rw [show Array.mkEmpty 120 ++ w120 = w120 from by rw [Array.mkEmpty_eq, Array.empty_append]] at hrd120Ok
          obtain ⟨hshScOk, hfr5⟩ := hforShSc _ _ hfr4
          obtain ⟨hrdTgtOk, _⟩ := forIn_range_readFrontExt5 targets htgtSz _ ByteArray.empty (Array.mkEmpty 20)
            (by simpa [byteArray_append_empty] using hfr5)
          rw [show Array.mkEmpty 20 ++ targets = targets from by rw [Array.mkEmpty_eq, Array.empty_append]] at hrdTgtOk
          -- Compute exact `c.finish = true` at the end of `airBody`:
          have hfin : TwoCursor.finish
              { bytes := cInit.bytes,
                front := cInit.front + 64 + 40 + gkrBs.size + airScBs.size + 40 * 120 + shScBs.size + 40 * 20,
                back := cInit.back } = true := by
            unfold TwoCursor.finish
            dsimp only [cInit]
            have hszH : WhirMode.transparent.headerPrefix.size = 4 := rfl
            have hszR : (pushDigest64 ByteArray.empty root0).size = 64 := by rw [pushDigest64_size]; rfl
            have hszD : (den0.pushBytes ByteArray.empty).size = 40 := by rw [pushBytes_ext5_size]; rfl
            have hszW : (pushExt5Slice w120).size = 40 * 120 := by rw [pushExt5Slice_size, hw120Sz]
            have hszT : (pushExt5Slice targets).size = 40 * 20 := by rw [pushExt5Slice_size, htgtSz]
            have hszTot : (WhirMode.transparent.headerPrefix ++ airBody).size =
                4 + 64 + 40 + gkrBs.size + airScBs.size + 40 * 120 + shScBs.size + 40 * 20 := by
              simp only [airBody, ByteArray.size_append, hszH, hszR, hszD, hszW, hszT]; omega
            rw [hszTot]; exact beq_self_eq_true _
          -- Unfold `verifyAirSectionTransparentWithSpec` and rewrite every step:
          have hguard : (sp.p.mode != .transparent || sp.p.numCols != 20 || sp.p.logNumRows < 5) = false := by
            simp [hmode, hcols, show ¬(sp.p.logNumRows < 5) by omega]
          have hs7i : ∀ k (hk : k < 7),
              sampleChallengeExt5With blake2bWhirOracle (ch7At k) = some (ch7At (k + 1), sh7[k]!) := fun k hk => by
            rw [hs7 k hk (by omega), getElem!_pos sh7 k (by omega)]
          have hairBeq : ((eqTauZ.mul (evalAir zHi wCur wShift zeta)).add
              (eqRluZ.mul ((lamNum.mul luNum).add (lamDen.mul luDen))) != claimAir) = false := by
            rw [← hairRhs, hairEq]; exact bne_self_eq_false _
          have hshBeq : (tape.dagRegs DagReg.outShiftRhs != claimSh) = false := by
            rw [hshEq]; exact bne_self_eq_false _
          have hperm1 : ∀ {deg n : Nat} {c0 cF : TwoCursor} {t0 tF : V7Challenger}
              {cl0 clF : GoldilocksExt5} {z0 zF : Array GoldilocksExt5},
              forIn (m := Option) [0:n] (c0, t0, cl0, z0)
                (fun _ st => do
                  let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle deg st.2.2.1 st.1 st.2.1
                  pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) = some (cF, tF, clF, zF) →
              forIn (m := Option) [0:n] (t0, cl0, c0, z0)
                (fun _ st => do
                  let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle deg st.2.1 st.2.2.1 st.1
                  pure (ForInStep.yield (t', nextClaim, c', st.2.2.2.push α))) = some (tF, clF, cF, zF) := by
            intro deg n c0 cF t0 tF cl0 clF z0 zF h
            rw [forIn_stdRange_eq_range'] at h ⊢
            have hL : ∀ (xs : List Nat) (c0 cF : TwoCursor) (t0 tF : V7Challenger)
                (cl0 clF : GoldilocksExt5) (z0 zF : Array GoldilocksExt5),
                forIn (m := Option) xs (c0, t0, cl0, z0)
                  (fun _ st => do
                    let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle deg st.2.2.1 st.1 st.2.1
                    pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) = some (cF, tF, clF, zF) →
                forIn (m := Option) xs (t0, cl0, c0, z0)
                  (fun _ st => do
                    let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle deg st.2.1 st.2.2.1 st.1
                    pure (ForInStep.yield (t', nextClaim, c', st.2.2.2.push α))) = some (tF, clF, cF, zF) := by
              intro xs; induction xs with
              | nil => intro c0 cF t0 tF cl0 clF z0 zF h; simp at h ⊢; rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp
              | cons _ tl ih =>
                intro c0 cF t0 tF cl0 clF z0 zF h
                rw [List.forIn_cons] at h ⊢; dsimp only at h ⊢
                cases hr : recvSumcheckPolyWith blake2bWhirOracle deg cl0 c0 t0 with
                | none => rw [hr] at h; cases h
                | some q =>
                  rcases q with ⟨c', t', α, ncl⟩
                  simp only [hr, bind, Option.bind_some, pure] at h ⊢
                  exact ih c' cF t' tF ncl clF (z0.push α) zF h
            exact hL _ c0 cF t0 tF cl0 clF z0 zF h
          have hperm2 : ∀ {deg n : Nat} {c0 cF : TwoCursor} {t0 tF : V7Challenger}
              {cl0 clF : GoldilocksExt5} {z0 zF : Array GoldilocksExt5},
              forIn (m := Option) [0:n] (c0, t0, cl0, z0)
                (fun _ st => do
                  let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle deg st.2.2.1 st.1 st.2.1
                  pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) = some (cF, tF, clF, zF) →
              forIn (m := Option) [0:n] (t0, c0, cl0, z0)
                (fun _ st => do
                  let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle deg st.2.2.1 st.2.1 st.1
                  pure (ForInStep.yield (t', c', nextClaim, st.2.2.2.push α))) = some (tF, cF, clF, zF) := by
            intro deg n c0 cF t0 tF cl0 clF z0 zF h
            rw [forIn_stdRange_eq_range'] at h ⊢
            have hL : ∀ (xs : List Nat) (c0 cF : TwoCursor) (t0 tF : V7Challenger)
                (cl0 clF : GoldilocksExt5) (z0 zF : Array GoldilocksExt5),
                forIn (m := Option) xs (c0, t0, cl0, z0)
                  (fun _ st => do
                    let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle deg st.2.2.1 st.1 st.2.1
                    pure (ForInStep.yield (c', t', nextClaim, st.2.2.2.push α))) = some (cF, tF, clF, zF) →
                forIn (m := Option) xs (t0, c0, cl0, z0)
                  (fun _ st => do
                    let (c', t', α, nextClaim) ← recvSumcheckPolyWith blake2bWhirOracle deg st.2.2.1 st.2.1 st.1
                    pure (ForInStep.yield (t', c', nextClaim, st.2.2.2.push α))) = some (tF, cF, clF, zF) := by
              intro xs; induction xs with
              | nil => intro c0 cF t0 tF cl0 clF z0 zF h; simp at h ⊢; rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp
              | cons _ tl ih =>
                intro c0 cF t0 tF cl0 clF z0 zF h
                rw [List.forIn_cons] at h ⊢; dsimp only at h ⊢
                cases hr : recvSumcheckPolyWith blake2bWhirOracle deg cl0 c0 t0 with
                | none => rw [hr] at h; cases h
                | some q =>
                  rcases q with ⟨c', t', α, ncl⟩
                  simp only [hr, bind, Option.bind_some, pure] at h ⊢
                  exact ih c' cF t' tF ncl clF (z0.push α) zF h
            exact hL _ c0 cF t0 tF cl0 clF z0 zF h
          have hairScOk' := hperm1 hairScOk
          have hshScOk' := hperm2 hshScOk
          dsimp only at hairScOk' hrd120Ok hshScOk' hrdTgtOk
          have hinitC' : TwoCursor.init (WhirMode.transparent.headerPrefix ++ airBody) =
              some (WhirMode.transparent, cInit) := hinitC
          unfold verifyAirSectionTransparentWithSpec
          dsimp only; rw [hguard]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hinitC', option_bind_some]; dsimp only
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          rw [hrdRoot, option_bind_some]; dsimp only
          rw [hsA, option_bind_some]; dsimp only
          rw [hsB, option_bind_some]; dsimp only
          rw [hpubRat, option_bind_some]
          rw [hgkrOk, option_bind_some]; dsimp only
          rw [hrLuSz, show sp.p.logNumRows - 2 = sp.mHi from rfl]
          rw [hforTau, option_bind_some]; dsimp only
          rw [hsZ, option_bind_some]; dsimp only
          rw [hsLN, option_bind_some]; dsimp only
          rw [hsLD, option_bind_some]; dsimp only
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          rw [hairScOk', option_bind_some]; dsimp only
          rw [hrd120Ok, option_bind_some]; dsimp only
          rw [hwCur, option_bind_some]
          rw [hwShift, option_bind_some]
          rw [heqTau, option_bind_some]
          rw [show rLu.extract 4 (sp.p.logNumRows + 2) = rLu.extract 4 from by rw [← hrLuSz]]
          rw [heqRlu, option_bind_some]
          rw [hleaves, option_bind_some]; dsimp only
          simp only [hairBeq, Bool.false_eq_true, ↓reduceIte]
          rw [← hch70]
          rw [hs7i 0 (by decide), option_bind_some]; dsimp only
          rw [hs7i 1 (by decide), option_bind_some]; dsimp only
          rw [hs7i 2 (by decide), option_bind_some]; dsimp only
          rw [hs7i 3 (by decide), option_bind_some]; dsimp only
          rw [hs7i 4 (by decide), option_bind_some]; dsimp only
          rw [hs7i 5 (by decide), option_bind_some]; dsimp only
          rw [hs7i 6 (by decide), option_bind_some]; dsimp only
          rw [← hshClaim, show sp.p.logNumRows = sp.mIn from rfl]
          rw [hshScOk', option_bind_some]; dsimp only
          rw [hrdTgtOk, option_bind_some]; dsimp only
          rw [hfin]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hwSh, option_bind_some]; dsimp only
          rw [hshRhs, option_bind_some]; simp only [hshBeq, Bool.false_eq_true, ↓reduceIte]
  · exact Or.inl hst

end Phases2cd

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
