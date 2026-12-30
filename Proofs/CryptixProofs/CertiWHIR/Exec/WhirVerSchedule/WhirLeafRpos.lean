import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.WhirLeafPayloads

/-!
# WHIR Phase 3e Round `r > 0` Leaf Hashing (`WhirLeafRpos`)

Proves `phase3e_rposLeaf_spec` (`pcs.phase3e → pcs.phase3f`, `r > 0`): `3`-block streaming
`BLAKE2b-512` (`128 + 128 + 64 B` with zero padding) + `r1_upk_loop` into `cosetBuf[0..7]`!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Exec.Ext5AirSound

section LeafRposFsm

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- Helper for `phase3e_rposLeaf_spec`: executes ONE full `16`-val block (`i1 = bIdx ∈ {0, 1}`). -/
private theorem phase3e_fullBlk {sp : ScheduleParams} {pcs : SubPc} {bIdx prevH fB : Nat} {sB : FsmState}
    (h3e : Phase3eSlices table pcs) (hpcs : pcs = SubPc.ofOffset sp.off)
    (hb2 : bIdx < 2) (hstB : sB.st = pcs.phase3e + 9)
    (hnextB : B2NextHOk sB) (hyB : sB.y = GoldilocksExt5.one)
    (hi1B : (sB.mem H4MemLayout.i1).c0 = Goldilocks.ofNat bIdx)
    (ht7B : (sB.mem H4MemLayout.t7).c0 = Goldilocks.ofNat (16 * bIdx))
    (ht6B : (sB.mem H4MemLayout.t6).c0 = Goldilocks.ofNat prevH) (hprevLt : prevH < 2 ^ 60)
    (hlv0B : ∀ k < 16, sB.mem (H4MemLayout.leafVals + (16 * bIdx + k)) = GoldilocksExt5.zero)
    (hrB : runWhirVerFsmFuel table pubIo memSize tape fB sB = some true) :
    ∃ (ws16 : Array Goldilocks) (hB fN : Nat) (sN : FsmState),
      ws16.size = 16 ∧ hB < 2 ^ 60 ∧ fN < fB ∧ sB.step < sN.step ∧ sN.st = pcs.phase3e + 9 ∧
      sN.y = GoldilocksExt5.one ∧
      (sN.mem H4MemLayout.i1).c0 = Goldilocks.ofNat (bIdx + 1) ∧
      (sN.mem H4MemLayout.t7).c0 = Goldilocks.ofNat (16 * (bIdx + 1)) ∧
      (sN.mem H4MemLayout.t6).c0 = Goldilocks.ofNat hB ∧
      tape.b2Table hB =
        Blake2b.compress (if bIdx == 0 then blake2bDomainH0 prevH else tape.b2Table prevH)
          (blockOfWords fun j => (ws16[j]!).val) (128 * (bIdx + 1)).toUInt64 0 false ∧
      (∀ k (_ : k < 16) (hk' : k < ws16.size), sN.mem (H4MemLayout.leafVals + (16 * bIdx + k)) = GoldilocksExt5.embed (ws16[k]'hk')) ∧
      B2NextHOk sN ∧
      MemKept sB.mem sN.mem (fun a => a ≠ H4MemLayout.b2NextH ∧ a ≠ H4MemLayout.b2HCur ∧
        a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
        a ≠ H4MemLayout.i1 ∧ ¬(H4MemLayout.leafVals + 16 * bIdx ≤ a ∧ a < H4MemLayout.leafVals + 16 * (bIdx + 1))) ∧
      runWhirVerFsmFuel table pubIo memSize tape fN sN = some true := by
  have hbLt : pcs.phase3e + 110 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  rcases hnextB with ⟨hB, hhNext, hhBd⟩
  have hhBLt : hB < 2 ^ 60 := by omega
  obtain ⟨_, fa, hfa, hra⟩ := elim_loadA0_abs (by rw [hstB]; ps_at h3e.hInit, 9) (gl_lt_order_of_le_65536 (by decide)) hrB
  obtain ⟨fb, hfb, hrb⟩ := elim_brEq_notTaken (by ps_at h3e.hInit, 10) (by omega)
    (by dsimp only; rw [hi1B]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hra
  obtain ⟨_, fc, hfc, hrc⟩ := elim_loadA0_abs (by ps_at h3e.hInit, 11) (gl_lt_order_of_le_65536 (by decide)) hrb; dsimp only at hrc
  obtain ⟨_, fd, hfd, hrd⟩ := elim_storeA0_abs (by ps_at h3e.hInit, 12) (gl_lt_order_of_le_65536 (by decide)) hrc; dsimp only at hrd
  obtain ⟨_, fe, hfe, hre⟩ := elim_storeA0_abs (by ps_at h3e.hInit, 13) (gl_lt_order_of_le_65536 (by decide)) hrd; dsimp only at hre
  obtain ⟨sM, hsM, hre⟩ : ∃ sM, sM = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fe sM = some true := ⟨_, rfl, hre⟩
  have hhBM : (sM.mem H4MemLayout.b2HCur).c0 = Goldilocks.ofNat hB := by
    rw [hsM]; dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
    rw [hhNext, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
  have hnextM : (sM.mem H4MemLayout.b2NextH).c0 = Goldilocks.ofNat (hB + 26) := by
    rw [hsM]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
    rw [hhNext, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, gl_ofNat_add]
  have hkeepM : ∀ a, a ≠ H4MemLayout.b2NextH → a ≠ H4MemLayout.b2HCur → sM.mem a = sB.mem a := fun a h1 h2 => by
    rw [hsM]; dsimp only; rw [mw_ne h1, mw_ne h2]
  obtain ⟨_, ff, hff, hrf⟩ := elim_loadA0_abs (by rw [hsM]; ps_at h3e.hInit, 14) (gl_lt_order_of_le_65536 (by decide)) hre
  rw [hhBM] at hrf
  obtain ⟨fg, hfg, hrg⟩ := elim_regLin_a0 (by ps_at h3e.hInit, 15) hrf; dsimp only at hrg
  have hpidEq : ((Goldilocks.ofNat hB).add (Goldilocks.ofNat 0)).add ((Goldilocks.ofNat 7).mul (Goldilocks.ofNat hB)) =
      Goldilocks.ofNat (8 * hB) := by
    simp only [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
    rw [gl_ofNat_mul, gl_ofNat_add]; congr 1; omega
  rw [hpidEq] at hrg
  obtain ⟨_, fh, hfh, hrh⟩ := elim_storeA0_abs (by ps_at h3e.hInit, 16) (gl_lt_order_of_le_65536 (by decide)) hrg; dsimp only at hrh
  obtain ⟨_, fi, hfi, hri⟩ := elim_loadA0_abs (by ps_at h3e.hInit, 17) (gl_lt_order_of_le_65536 (by decide)) hrh; dsimp only at hri
  obtain ⟨fj, hfj, hrj⟩ := elim_brEq_notTaken (by ps_at h3e.hInit, 18) (by omega)
    (by dsimp only; rw [mw_ne (by decide), hkeepM _ (by decide) (by decide), hi1B]
        exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hri
  obtain ⟨_, fk, hfk, hrk⟩ := elim_loadE_abs (by ps_at h3e.hInit, 19) (gl_lt_order_of_le_65536 (by decide)) hrj; dsimp only at hrk
  obtain ⟨_, fl, hfl, hrl⟩ := elim_loadA0_abs (by ps_at h3e.hInit, 20) (gl_lt_order_of_le_65536 (by decide)) hrk; dsimp only at hrl
  obtain ⟨sL', hsL', hrl⟩ : ∃ sL', sL' = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fl sL' = some true := ⟨_, rfl, hrl⟩
  have hmemL' : sL'.mem = memWrite sM.mem H4MemLayout.b2PairId
      (GoldilocksExt5.embed ((Goldilocks.ofNat (8 * hB)).add (Goldilocks.ofNat 0))) := by rw [hsL']
  obtain ⟨va, fA, sA, hvaSz, hfA, hstepA, hstA, haA, heA, hyA, hpkA, hmA, hkA, hrA⟩ :=
    elim_leaf8Lanes (aStart := 16 * bIdx) (pairBase := 8 * hB) (yVal := GoldilocksExt5.one) h3e.hFullA (by rw [hsL'])
      (by rw [hsL']; dsimp only; rw [mw_ne (by decide), hkeepM _ (by decide) (by decide), ht7B])
      (by rw [hsL']; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
          rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
      (by rw [hsL', hsM]; dsimp only; exact hyB)
      (by unfold H4MemLayout.leafVals Goldilocks.order; omega) (by unfold Goldilocks.order; omega) hrl
  obtain ⟨vb, fC, sC, hvbSz, hfC, hstepC, hstC, haC, _, hyC, hpkB, hmB, hkB, hrC⟩ :=
    elim_leaf8Lanes (aStart := 16 * bIdx + 8) (pairBase := 8 * hB + 4) (yVal := GoldilocksExt5.one) h3e.hFullB
      hstA haA heA hyA (by unfold H4MemLayout.leafVals Goldilocks.order; omega) (by unfold Goldilocks.order; omega) hrA
  obtain ⟨_, fm, hfm, hrm⟩ := elim_storeA0_abs (by rw [hstC]; ps_at h3e.hFullT, 0) (gl_lt_order_of_le_65536 (by decide)) hrC
  have haC0 : sC.a0.add (Goldilocks.ofNat 0) = Goldilocks.ofNat (16 * (bIdx + 1)) := by
    rw [haC, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero,
      show 16 * bIdx + 8 + 8 = 16 * (bIdx + 1) by omega]
  rw [haC0] at hrm
  obtain ⟨fn, hfn, hrn⟩ := elim_regLin_a0 (by ps_at h3e.hFullT, 1) hrm; dsimp only at hrn
  have ht5Eq : ((Goldilocks.ofNat (16 * (bIdx + 1))).add (Goldilocks.ofNat 0)).add
      ((Goldilocks.ofNat 7).mul (Goldilocks.ofNat (16 * (bIdx + 1)))) =
      Goldilocks.ofNat (128 * (bIdx + 1)) := by
    rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, gl_ofNat_mul, gl_ofNat_add,
      show 16 * (bIdx + 1) + 7 * (16 * (bIdx + 1)) = 128 * (bIdx + 1) by omega]
  rw [ht5Eq] at hrn
  obtain ⟨_, fo, hfo, hro⟩ := elim_storeA0_abs (by ps_at h3e.hFullT, 2) (gl_lt_order_of_le_65536 (by decide)) hrn; dsimp only at hro
  obtain ⟨_, fp, hfp, hrp⟩ := elim_loadA0_abs (by ps_at h3e.hFullT, 3) (gl_lt_order_of_le_65536 (by decide)) hro; dsimp only at hrp
  obtain ⟨sP', hsP', hrp⟩ : ∃ sP', sP' = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fp sP' = some true := ⟨_, rfl, hrp⟩
  have hmemP' : sP'.mem = memWrite (memWrite sC.mem H4MemLayout.t7 (GoldilocksExt5.embed (Goldilocks.ofNat (16 * (bIdx + 1)))))
      H4MemLayout.t5 (GoldilocksExt5.embed ((Goldilocks.ofNat (128 * (bIdx + 1))).add (Goldilocks.ofNat 0))) := by rw [hsP']
  have hkeepC : ∀ a, a ≠ H4MemLayout.b2NextH → a ≠ H4MemLayout.b2HCur → a ≠ H4MemLayout.b2PairId →
      ¬(H4MemLayout.leafVals + 16 * bIdx ≤ a ∧ a < H4MemLayout.leafVals + 16 * (bIdx + 1)) →
      sC.mem a = sB.mem a := fun a h1 h2 h3 h4 => by
    rw [hkB a (by omega), hkA a (by omega), hmemL', mw_ne h3, hkeepM a h1 h2]
  have hi1_o : (sC.mem H4MemLayout.i1).c0 = Goldilocks.ofNat bIdx := by
    rw [hkeepC _ (by decide) (by decide) (by decide) (by unfold H4MemLayout.i1 H4MemLayout.leafVals; omega), hi1B]
  have ht6_o : (sC.mem H4MemLayout.t6).c0 = Goldilocks.ofNat prevH := by
    rw [hkeepC _ (by decide) (by decide) (by decide) (by unfold H4MemLayout.t6 H4MemLayout.leafVals; omega), ht6B]
  have hhB_o : (sC.mem H4MemLayout.b2HCur).c0 = Goldilocks.ofNat hB := by
    rw [hkB _ (by unfold H4MemLayout.b2HCur H4MemLayout.leafVals; omega),
      hkA _ (by unfold H4MemLayout.b2HCur H4MemLayout.leafVals; omega), hmemL', mw_ne (by decide), hhBM]
  have ht5_P : (sP'.mem H4MemLayout.t5).c0 = Goldilocks.ofNat (128 * (bIdx + 1)) := by
    rw [hmemP', mw_eq]; dsimp only [GoldilocksExt5.embed]
    rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
  have ht6_P : (sP'.mem H4MemLayout.t6).c0 = Goldilocks.ofNat prevH := by
    rw [hmemP', mw_ne (by decide), mw_ne (by decide), ht6_o]
  have hhB_P : (sP'.mem H4MemLayout.b2HCur).c0 = Goldilocks.ofNat hB := by
    rw [hmemP', mw_ne (by decide), mw_ne (by decide), hhB_o]
  have ha0_P : sP'.a0 = Goldilocks.ofNat bIdx := by
    rw [hsP']; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hi1_o]
  have hb2CallRes : ∃ fQ sQ, fQ < fp ∧ sC.step < sQ.step ∧ sQ.st = pcs.phase3e + 78 ∧
      sQ.mem = sP'.mem ∧ sQ.y = GoldilocksExt5.one ∧
      tape.b2Table hB = Blake2b.compress (if bIdx == 0 then blake2bDomainH0 prevH else tape.b2Table prevH)
        (packTableBlock tape.packTable hB) (128 * (bIdx + 1)).toUInt64 0 false ∧
      runWhirVerFsmFuel table pubIo memSize tape fQ sQ = some true := by
    by_cases hb0 : bIdx = 0
    · obtain ⟨fq, hfq, hrq⟩ := elim_brEq_taken (by rw [hsP']; ps_at h3e.hFullT, 4) (by omega)
        (by rw [ha0_P, hb0]) hrp
      obtain ⟨_, _, hb2, fQ, sQ, hfQ, hstepQ, hstQ, hmQ, hyQ, hrQ⟩ :=
        elim_iB2Call_mem h3e.hB2Fst rfl (by decide) (by decide) (gl_lt_order_of_le_65536 (by decide))
          (by dsimp only; exact ht5_P) (by unfold Goldilocks.order; omega)
          (by dsimp only; exact ht6_P) (by unfold Goldilocks.order; omega)
          (by dsimp only; exact hhB_P) (by unfold Goldilocks.order; omega) hrq
      exact ⟨fQ, sQ, by omega, by rw [hsP'] at hstepQ; dsimp only at hstepQ; omega, hstQ, hmQ,
        by rw [hyQ, hsP']; dsimp only; exact hyC,
        by simp only [hb0, beq_self_eq_true] at hb2 ⊢; exact hb2, hrQ⟩
    · obtain ⟨fq, hfq, hrq⟩ := elim_brEq_notTaken (by rw [hsP']; ps_at h3e.hFullT, 4) (by omega)
        (by rw [ha0_P]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) hb0) hrp
      obtain ⟨_, _, hb2, fQ, sQ, hfQ, hstepQ, hstQ, hmQ, hyQ, hrQ⟩ :=
        elim_iB2Call_mem h3e.hB2Mid rfl (by decide) (by decide) (gl_lt_order_of_le_65536 (by decide))
          (by dsimp only; exact ht5_P) (by unfold Goldilocks.order; omega)
          (by dsimp only; exact ht6_P) (by unfold Goldilocks.order; omega)
          (by dsimp only; exact hhB_P) (by unfold Goldilocks.order; omega) hrq
      exact ⟨fQ, sQ, by omega, by rw [hsP'] at hstepQ; dsimp only at hstepQ; omega, hstQ, hmQ,
        by rw [hyQ, hsP']; dsimp only; exact hyC,
        by simp only [beq_false_of_ne hb0] at hb2 ⊢; exact hb2, hrQ⟩
  obtain ⟨fQ, sQ, hfQ, hstepQ, hstQ, hmQ, hyQ, hb2Q, hrQ⟩ := hb2CallRes
  obtain ⟨_, fr, hfr, hrr⟩ := elim_loadE_abs (by rw [hstQ]; ps_at h3e.hBlkN, 0) (gl_lt_order_of_le_65536 (by decide)) hrQ
  obtain ⟨_, fs, hfs, hrs⟩ := elim_storeE_abs (by ps_at h3e.hBlkN, 1) (gl_lt_order_of_le_65536 (by decide)) hrr; dsimp only at hrs
  obtain ⟨_, ft, hft, hrt⟩ := elim_incMem (by ps_at h3e.hBlkN, 2) (by ps_at h3e.hBlkN, 3)
    (gl_lt_order_of_le_65536 (by decide)) hrs; dsimp only at hrt
  obtain ⟨sN, hsN, hrt⟩ : ∃ sN, sN = _ ∧ runWhirVerFsmFuel table pubIo memSize tape ft sN = some true := ⟨_, rfl, hrt⟩
  have hblkEq : packTableBlock tape.packTable hB = blockOfWords (fun j => ((va ++ vb)[j]!).val) := by
    apply blake2b_block_ext_words; intro j hj; rw [blockWord_blockOfWords _ hj]
    have hjeq : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
                j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases hjeq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp := hpkA 0 (by decide) (by omega) (by omega); rw [Nat.add_zero] at hp; unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 0 (by simp [hvaSz, hvbSz]), Array.getElem_append_left (by omega : 0 < va.size)]
    · have hp := hpkA 0 (by decide) (by omega) (by omega); rw [Nat.add_zero] at hp; unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 1 (by simp [hvaSz, hvbSz]), Array.getElem_append_left (by omega : 1 < va.size)]
    · have hp := hpkA 1 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 2 (by simp [hvaSz, hvbSz]), Array.getElem_append_left (by omega : 2 < va.size)]
    · have hp := hpkA 1 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 3 (by simp [hvaSz, hvbSz]), Array.getElem_append_left (by omega : 3 < va.size)]
    · have hp := hpkA 2 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 4 (by simp [hvaSz, hvbSz]), Array.getElem_append_left (by omega : 4 < va.size)]
    · have hp := hpkA 2 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 5 (by simp [hvaSz, hvbSz]), Array.getElem_append_left (by omega : 5 < va.size)]
    · have hp := hpkA 3 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 6 (by simp [hvaSz, hvbSz]), Array.getElem_append_left (by omega : 6 < va.size)]
    · have hp := hpkA 3 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 7 (by simp [hvaSz, hvbSz]), Array.getElem_append_left (by omega : 7 < va.size)]
    · have hp := hpkB 0 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 8 (by simp [hvaSz, hvbSz]), Array.getElem_append_right (by omega : va.size ≤ 8), hvaSz]
    · have hp := hpkB 0 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 9 (by simp [hvaSz, hvbSz]), Array.getElem_append_right (by omega : va.size ≤ 9), hvaSz]
    · have hp := hpkB 1 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 10 (by simp [hvaSz, hvbSz]), Array.getElem_append_right (by omega : va.size ≤ 10), hvaSz]
    · have hp := hpkB 1 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 11 (by simp [hvaSz, hvbSz]), Array.getElem_append_right (by omega : va.size ≤ 11), hvaSz]
    · have hp := hpkB 2 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 12 (by simp [hvaSz, hvbSz]), Array.getElem_append_right (by omega : va.size ≤ 12), hvaSz]
    · have hp := hpkB 2 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 13 (by simp [hvaSz, hvbSz]), Array.getElem_append_right (by omega : va.size ≤ 13), hvaSz]
    · have hp := hpkB 3 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 14 (by simp [hvaSz, hvbSz]), Array.getElem_append_right (by omega : va.size ≤ 14), hvaSz]
    · have hp := hpkB 3 (by decide) (by omega) (by omega); unfold packTableBlock blockWord; simp [hp, getElem!_pos (va ++ vb) 15 (by simp [hvaSz, hvbSz]), Array.getElem_append_right (by omega : va.size ≤ 15), hvaSz]
  have hkeepN : MemKept sB.mem sN.mem (fun a => a ≠ H4MemLayout.b2NextH ∧ a ≠ H4MemLayout.b2HCur ∧
      a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
      a ≠ H4MemLayout.i1 ∧ ¬(H4MemLayout.leafVals + 16 * bIdx ≤ a ∧ a < H4MemLayout.leafVals + 16 * (bIdx + 1))) := fun a ha => by
    rw [hsN]; dsimp only; rw [mw_ne ha.2.2.2.2.2.2.1, mw_ne ha.2.2.2.2.1, hmQ, hmemP']
    rw [mw_ne ha.2.2.2.1, mw_ne ha.2.2.2.2.2.1, hkeepC a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.2.2.2.2]
  have hsNLt : sN.step < 2 ^ 24 := step_lt_2p24_of_accept hrt
  have hnextN : B2NextHOk sN := ⟨hB + 26, by
    rw [hsN]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hmQ, hmemP']
    rw [mw_ne (by decide), mw_ne (by decide),
      hkB _ (by unfold H4MemLayout.b2NextH H4MemLayout.leafVals; omega),
      hkA _ (by unfold H4MemLayout.b2NextH H4MemLayout.leafVals; omega), hmemL', mw_ne (by decide), hnextM],
    by rw [hsN] at hsNLt ⊢; rw [hsL', hsM] at hstepA; clear * - hhBd hsNLt hstepA hstepC hstepQ; dsimp only at *; omega⟩
  have honeAdd0 : ∀ x : Goldilocks, (GoldilocksExt5.one.mul (GoldilocksExt5.embed x)).add GoldilocksExt5.zero = GoldilocksExt5.embed x := fun x => by
    apply toModel_injective; simp [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_one, ext5_toModel_zero]
  refine ⟨va ++ vb, hB, ft, sN, by simp [hvaSz, hvbSz], hhBLt,
    by clear * - hfa hfb hfc hfd hfe hff hfg hfh hfi hfj hfk hfl hfA hfC hfm hfn hfo hfp hfQ hfr hfs hft; omega,
    by rw [hsN]; rw [hsL', hsM] at hstepA; clear * - hstepA hstepC hstepQ; dsimp only at *; omega,
    by rw [hsN], by rw [hsN]; exact hyQ,
    by rw [hsN]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
       rw [mw_ne (by decide), hmQ, hmemP', mw_ne (by decide), mw_ne (by decide), hi1_o,
         show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add],
    by rw [hsN]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hmQ, hmemP',
         mw_ne (by decide), mw_eq]; rfl,
    by rw [hsN]; dsimp only; rw [mw_ne (by decide), mw_eq, hmQ, hhB_P],
    by rwa [hblkEq] at hb2Q,
    fun k hk _ => by
      rw [hsN]; dsimp only; rw [mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.i1; omega),
        mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.t6; omega), hmQ, hmemP',
        mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.t5; omega),
        mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.t7; omega)]
      by_cases hk8 : k < 8
      · rw [hkB _ (by omega), show H4MemLayout.leafVals + (16 * bIdx + k) = H4MemLayout.leafVals + 16 * bIdx + k by omega,
          hmA k hk8 (by omega), hmemL', mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.b2PairId; omega),
          hkeepM _ (by unfold H4MemLayout.leafVals H4MemLayout.b2NextH; omega)
            (by unfold H4MemLayout.leafVals H4MemLayout.b2HCur; omega),
          show H4MemLayout.leafVals + 16 * bIdx + k = H4MemLayout.leafVals + (16 * bIdx + k) by omega,
          hlv0B k hk, honeAdd0, Array.getElem_append_left (by omega)]
      · rw [show H4MemLayout.leafVals + (16 * bIdx + k) = H4MemLayout.leafVals + (16 * bIdx + 8) + (k - 8) by omega,
          hmB (k - 8) (by omega) (by omega), hkA _ (by omega), hmemL',
          mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.b2PairId; omega),
          hkeepM _ (by unfold H4MemLayout.leafVals H4MemLayout.b2NextH; omega)
            (by unfold H4MemLayout.leafVals H4MemLayout.b2HCur; omega),
          show H4MemLayout.leafVals + (16 * bIdx + 8) + (k - 8) = H4MemLayout.leafVals + (16 * bIdx + k) by omega,
          hlv0B k hk, honeAdd0, Array.getElem_append_right (by omega)]; simp only [hvaSz],
    hnextN, hkeepN, hrt⟩

/-- Helper for `phase3e_rposLeaf_spec`: unpacks `leafVals[0..39]` (`w40`) into `cosetBuf[0..7]`. -/
private theorem phase3e_upkLoop {sp : ScheduleParams} {pcs : SubPc} {fU0 : Nat} {sU0 : FsmState}
    {w40 : Array Goldilocks} (hw40Sz : w40.size = 40)
    (h3e : Phase3eSlices table pcs) (hpcs : pcs = SubPc.ofOffset sp.off)
    (hst0 : sU0.st = pcs.phase3e + 84)
    (hz0 : sU0.mem H4MemLayout.constZero = GoldilocksExt5.zero)
    (hi1_0 : (sU0.mem H4MemLayout.i1).c0 = Goldilocks.ofNat 0)
    (hi2_0 : (sU0.mem H4MemLayout.i2).c0 = Goldilocks.ofNat 0)
    (hlv0 : ∀ k (hk : k < 40), (sU0.mem (H4MemLayout.leafVals + k)).c0 = w40[k]'(by omega))
    (hr0 : runWhirVerFsmFuel table pubIo memSize tape fU0 sU0 = some true) :
    let vals : Array GoldilocksExt5 := Array.ofFn (n := 8) fun u =>
      ⟨w40[5 * u.val]'(by omega), w40[5 * u.val + 1]'(by omega), w40[5 * u.val + 2]'(by omega),
       w40[5 * u.val + 3]'(by omega), w40[5 * u.val + 4]'(by omega)⟩
    ∃ fF sF, fF < fU0 ∧ sU0.step < sF.step ∧ sF.st = pcs.phase3f ∧
      MemHasExt5Array sF.mem H4MemLayout.cosetBuf vals ∧
      MemKept sU0.mem sF.mem (fun a => a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧
        ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8)) ∧
      runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
  intro vals
  have hvalsSz : vals.size = 8 := by simp [vals]
  have hbLt : pcs.phase3e + 110 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h3fLt : pcs.phase3f < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have hupkLane : ∀ (d off u0 : Nat) {fL : Nat} {sL : FsmState} (v : Goldilocks),
      table[sL.st]? = some (PhaseEntry.ofNat opMLoadA0 H4MemLayout.i2 0 0 (off + 1)) →
      table[off + 1]? = some (PhaseEntry.ofNat opMLoadA0 (H4MemLayout.leafVals + d) 1 0 (off + 2)) →
      table[off + 2]? = some (PhaseEntry.ofNat opChERotate 0 0 0 (off + 3)) →
      (sL.mem H4MemLayout.i2).c0.toNat = 5 * u0 →
      (sL.mem (H4MemLayout.leafVals + d + 5 * u0)).c0 = v →
      u0 < 8 → d < 5 →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ fN sN, fN < fL ∧ sL.step < sN.step ∧ sN.st = off + 3 ∧ sN.mem = sL.mem ∧
        sN.e = ⟨sL.e.c1, sL.e.c2, sL.e.c3, sL.e.c4, v⟩ ∧
        runWhirVerFsmFuel table pubIo memSize tape fN sN = some true := by
    intro d off u0 fL sL v ht0 ht1 ht2 hi2L hlvD hu0 hd hrL
    obtain ⟨_, fa, hfa, hra⟩ := elim_loadA0_abs ht0 (gl_lt_order_of_le_65536 (by decide)) hrL
    obtain ⟨_, fb, hfb, hrb⟩ := elim_loadA0_idx ht1
      (by dsimp only; rw [hi2L]; unfold H4MemLayout.leafVals Goldilocks.order; omega) hra; dsimp only at hrb
    rw [hi2L, hlvD] at hrb
    obtain ⟨fc, hfc, hrc⟩ := elim_eRotate ht2 hrb; dsimp only at hrc
    obtain ⟨sN, hsN, hrc⟩ : ∃ sN, sN = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fc sN = some true := ⟨_, rfl, hrc⟩
    exact ⟨fc, sN, by omega, by rw [hsN]; dsimp only; omega, by rw [hsN], by rw [hsN], by rw [hsN], hrc⟩
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ 8) {fU : Nat} {sU : FsmState},
      sU.st = pcs.phase3e + 84 →
      sU.mem H4MemLayout.constZero = GoldilocksExt5.zero →
      (sU.mem H4MemLayout.i1).c0 = Goldilocks.ofNat (8 - rem) →
      (sU.mem H4MemLayout.i2).c0 = Goldilocks.ofNat (5 * (8 - rem)) →
      (∀ k (hk : k < 40), (sU.mem (H4MemLayout.leafVals + k)).c0 = w40[k]'(by omega)) →
      (∀ u (hu : u < 8 - rem), sU.mem (H4MemLayout.cosetBuf + u) = vals[u]'(by omega)) →
      runWhirVerFsmFuel table pubIo memSize tape fU sU = some true →
      ∃ fF sF, fF < fU ∧ sU.step < sF.step ∧ sF.st = pcs.phase3f ∧
        MemHasExt5Array sF.mem H4MemLayout.cosetBuf vals ∧
        MemKept sU.mem sF.mem (fun a => a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧
          ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8)) ∧
        runWhirVerFsmFuel table pubIo memSize tape fF sF = some true := by
    intro rem; induction rem with
    | zero =>
      intro _ fU sU hstU _ hi1U _ _ hcosU hrU
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstU]; ps_at h3e.hUpkH, 2) (gl_lt_order_of_le_65536 (by decide)) hrU
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at h3e.hUpkH, 3) (by omega) (by dsimp only; exact hi1U) hr1
      dsimp only at hr2
      obtain ⟨s2, hs2, hr2⟩ : ∃ s2, s2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f2 s2 = some true := ⟨_, rfl, hr2⟩
      exact ⟨f2, s2, by omega, by rw [hs2]; dsimp only; omega, by rw [hs2],
        fun u hu => by rw [hs2]; exact hcosU u (by simpa [hvalsSz] using hu), fun _ _ => by rw [hs2], hr2⟩
    | succ r ih =>
      intro hrle fU sU hstU hzU hi1U hi2U hlvU hcosU hrU
      set u0 : Nat := 8 - (r + 1)
      have hi2N : (sU.mem H4MemLayout.i2).c0.toNat = 5 * u0 := by
        rw [hi2U]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      have hi1N : (sU.mem H4MemLayout.i1).c0.toNat = u0 := by
        rw [hi1U]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstU]; ps_at h3e.hUpkH, 2) (gl_lt_order_of_le_65536 (by decide)) hrU
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at h3e.hUpkH, 3) (by omega)
        (by dsimp only; rw [hi1U]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hr1
      obtain ⟨_, f3, hf3, hr3⟩ := elim_loadE_abs (by ps_at h3e.hUpkH, 4) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
      rw [hzU] at hr3
      obtain ⟨s3, hs3, hr3⟩ : ∃ s3, s3 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f3 s3 = some true := ⟨_, rfl, hr3⟩
      have hm3 : s3.mem = sU.mem := by rw [hs3]
      obtain ⟨f6, s6, hf6, hst6s, hst6, hm6, he6, hr6⟩ :=
        hupkLane 0 (pcs.phase3e + 87) u0 (w40[5 * u0]'(by omega))
          (by rw [hs3]; ps_at h3e.hUpk0, 0) (by ps_at h3e.hUpk0, 1) (by ps_at h3e.hUpk0, 2)
          (by rw [hm3]; exact hi2N) (by rw [hm3]; simpa using hlvU (5 * u0) (by omega)) (by omega) (by decide) hr3
      obtain ⟨f9, s9, hf9, hst9s, hst9, hm9, he9, hr9⟩ :=
        hupkLane 1 (pcs.phase3e + 90) u0 (w40[5 * u0 + 1]'(by omega))
          (by rw [hst6]; ps_at h3e.hUpk1, 0) (by ps_at h3e.hUpk1, 1) (by ps_at h3e.hUpk1, 2)
          (by rw [hm6, hm3]; exact hi2N)
          (by rw [hm6, hm3, show H4MemLayout.leafVals + 1 + 5 * u0 = H4MemLayout.leafVals + (5 * u0 + 1) by omega]; exact hlvU (5 * u0 + 1) (by omega))
          (by omega) (by decide) hr6
      obtain ⟨f12, s12, hf12, hst12s, hst12, hm12, he12, hr12⟩ :=
        hupkLane 2 (pcs.phase3e + 93) u0 (w40[5 * u0 + 2]'(by omega))
          (by rw [hst9]; ps_at h3e.hUpk2, 0) (by ps_at h3e.hUpk2, 1) (by ps_at h3e.hUpk2, 2)
          (by rw [hm9, hm6, hm3]; exact hi2N)
          (by rw [hm9, hm6, hm3, show H4MemLayout.leafVals + 2 + 5 * u0 = H4MemLayout.leafVals + (5 * u0 + 2) by omega]; exact hlvU (5 * u0 + 2) (by omega))
          (by omega) (by decide) hr9
      obtain ⟨f15, s15, hf15, hst15s, hst15, hm15, he15, hr15⟩ :=
        hupkLane 3 (pcs.phase3e + 96) u0 (w40[5 * u0 + 3]'(by omega))
          (by rw [hst12]; ps_at h3e.hUpk3, 0) (by ps_at h3e.hUpk3, 1) (by ps_at h3e.hUpk3, 2)
          (by rw [hm12, hm9, hm6, hm3]; exact hi2N)
          (by rw [hm12, hm9, hm6, hm3, show H4MemLayout.leafVals + 3 + 5 * u0 = H4MemLayout.leafVals + (5 * u0 + 3) by omega]; exact hlvU (5 * u0 + 3) (by omega))
          (by omega) (by decide) hr12
      obtain ⟨f18, s18, hf18, hst18s, hst18, hm18, he18, hr18⟩ :=
        hupkLane 4 (pcs.phase3e + 99) u0 (w40[5 * u0 + 4]'(by omega))
          (by rw [hst15]; ps_at h3e.hUpk4, 0) (by ps_at h3e.hUpk4, 1) (by ps_at h3e.hUpk4, 2)
          (by rw [hm15, hm12, hm9, hm6, hm3]; exact hi2N)
          (by rw [hm15, hm12, hm9, hm6, hm3, show H4MemLayout.leafVals + 4 + 5 * u0 = H4MemLayout.leafVals + (5 * u0 + 4) by omega]; exact hlvU (5 * u0 + 4) (by omega))
          (by omega) (by decide) hr15
      have hm18U : s18.mem = sU.mem := by rw [hm18, hm15, hm12, hm9, hm6, hm3]
      have he18Val : s18.e = vals[u0]'(by omega) := by
        rw [he18, he15, he12, he9, he6]; simp [vals]
      obtain ⟨_, f19, hf19, hr19⟩ := elim_loadA0_abs (by rw [hst18]; ps_at h3e.hUpkSt, 0) (gl_lt_order_of_le_65536 (by decide)) hr18
      obtain ⟨_, f20, hf20, hr20⟩ := elim_storeE_idx (by ps_at h3e.hUpkSt, 1)
        (by dsimp only; rw [hm18U, hi1N]; unfold H4MemLayout.cosetBuf Goldilocks.order; omega) hr19; dsimp only at hr20
      obtain ⟨_, f21, hf21, hr21⟩ := elim_storeA0_abs (by ps_at h3e.hUpkN, 0) (gl_lt_order_of_le_65536 (by decide)) hr20; dsimp only at hr21
      obtain ⟨_, f22, hf22, hr22⟩ := elim_loadA0_abs (by ps_at h3e.hUpkN, 1) (gl_lt_order_of_le_65536 (by decide)) hr21; dsimp only at hr22
      obtain ⟨_, f23, hf23, hr23⟩ := elim_storeA0_abs (by ps_at h3e.hUpkN, 2) (gl_lt_order_of_le_65536 (by decide)) hr22; dsimp only at hr23
      obtain ⟨s23, hs23, hr23⟩ : ∃ s23, s23 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f23 s23 = some true := ⟨_, rfl, hr23⟩
      obtain ⟨fF, sF, hfF, hstepF, hstF, hcosF, hkeptF, hrF⟩ :=
        ih (by omega) (by rw [hs23])
          (by rw [hs23]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide),
              mw_ne (by rw [hm18U, hi1N]; unfold H4MemLayout.constZero H4MemLayout.cosetBuf; omega), hm18U, hzU])
          (by rw [hs23]; dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [hm18U, hi1U, gl_ofNat_add, show u0 + 1 = 8 - r by omega])
          (by rw [hs23]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [mw_ne (by decide), mw_ne (by rw [hm18U, hi1N]; unfold H4MemLayout.i2 H4MemLayout.cosetBuf; omega),
                hm18U, hi2U, gl_ofNat_add, show 5 * u0 + 5 = 5 * (8 - r) by omega])
          (fun k hk => by rw [hs23]; dsimp only; rw [mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.i2; omega),
            mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.i1; omega),
            mw_ne (by rw [hm18U, hi1N]; unfold H4MemLayout.leafVals H4MemLayout.cosetBuf; omega), hm18U, hlvU k hk])
          (fun u hu => by
            rw [hs23]; dsimp only; rw [mw_ne (by unfold H4MemLayout.cosetBuf H4MemLayout.i2; omega),
              mw_ne (by unfold H4MemLayout.cosetBuf H4MemLayout.i1; omega), hm18U, hi1N]
            by_cases hueq : u = u0
            · subst hueq; rw [mw_eq, he18Val]
            · rw [mw_ne (by omega)]; exact hcosU u (by omega))
          hr23
      exact ⟨fF, sF, by clear * - hf1 hf2 hf3 hf6 hf9 hf12 hf15 hf18 hf19 hf20 hf21 hf22 hf23 hfF; omega,
        by rw [hs23] at hstepF; rw [hs3] at hst6s; clear * - hst6s hst9s hst12s hst15s hst18s hstepF; dsimp only at *; omega,
        hstF, hcosF,
        fun a ha => by rw [hkeptF a ha, hs23]; dsimp only; rw [mw_ne ha.2.1, mw_ne ha.1,
          mw_ne (by rw [hm18U, hi1N]; omega), hm18U], hrF⟩
  exact hloop 8 (le_refl _) hst0 hz0 hi1_0 hi2_0 hlv0 (fun _ hu => by omega) hr0

private theorem rposWordsOfVals_ofFn_eq (w40 : Array Goldilocks) (hw40Sz : w40.size = 40) :
    rposWordsOfVals (Array.ofFn (n := 8) fun u =>
      ⟨w40[5 * u.val]'(by omega), w40[5 * u.val + 1]'(by omega), w40[5 * u.val + 2]'(by omega),
       w40[5 * u.val + 3]'(by omega), w40[5 * u.val + 4]'(by omega)⟩) =
      (w40.toList.map fun g => g.val) := by
  let vals : Array GoldilocksExt5 := Array.ofFn (n := 8) fun u =>
    ⟨w40[5 * u.val]'(by omega), w40[5 * u.val + 1]'(by omega), w40[5 * u.val + 2]'(by omega),
     w40[5 * u.val + 3]'(by omega), w40[5 * u.val + 4]'(by omega)⟩
  have hvalsSz : vals.size = 8 := by simp [vals]
  apply List.ext_getElem
  · rw [rposWordsOfVals_length, List.length_map, Array.length_toList, hw40Sz]
  · intro i hi _
    rw [rposWordsOfVals_length] at hi
    have hdiv : i / 5 < 8 := by omega
    have hlhs : (rposWordsOfVals vals)[i]'(by rw [rposWordsOfVals_length]; omega) =
        (rposWordsOfVals vals).getD (5 * (i / 5) + i % 5) 0 := by
      rw [← List.getD_eq_getElem _ 0 (by rw [rposWordsOfVals_length]; omega)]
      congr 1; omega
    rw [hlhs, List.getElem_map, Array.getElem_toList]
    have hm : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
    rcases hm with h | h | h | h | h <;> (
      rw [h, rposWordsOfVals_getD vals hdiv (by decide), getElem!_pos vals (i / 5) (by rw [hvalsSz]; omega)]
      simp only [vals, Array.getElem_ofFn]; congr 1; congr 1; omega)

/-- **Round `r > 0` Leaf Hashing & Unpack Spec** (`pcs.phase3e → pcs.phase3f`):
hashes `40` base vals (`3` blocks = `320 B`) under `Blake2bDomain.whirLeaf` (`domId = 3`),
unpacks them into `8` `GoldilocksExt5` elements in `cosetBuf[0..7]`, and stores `hLeaf` in `t6`! -/
theorem phase3e_rposLeaf_spec {sp : ScheduleParams} {pcs : SubPc} {fuel : Nat} {s : FsmState}
    (hs : ScheduleSlices table sp pcs)
    (hpcs : pcs = SubPc.ofOffset sp.off)
    (hst : s.st = pcs.phase3e)
    (hnext : B2NextHOk s)
    (hsc : StartupConstsMem s.mem sp.p sp.isBridged)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (vals : Array GoldilocksExt5) (hLeaf f' : Nat) (s' : FsmState),
      vals.size = 8 ∧ f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.phase3f ∧
      hLeaf < 2 ^ 60 ∧
      decodeExt5Leaf (rposPayloadOfVals vals) 8 = some vals ∧
      tape.b2Table hLeaf = Blake2bDomain.whirLeaf.hashBytes (rposPayloadOfVals vals) ∧
      (s'.mem H4MemLayout.t6).c0 = Goldilocks.ofNat hLeaf ∧
      MemHasExt5Array s'.mem H4MemLayout.cosetBuf vals ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.b2NextH ∧ a ≠ H4MemLayout.b2HCur ∧
        a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
        a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧
        ¬(H4MemLayout.cosetBuf ≤ a ∧ a < H4MemLayout.cosetBuf + 8) ∧
        ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40)) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have h3e := peel_phase3e hs.hPhase3e
  have hbLt : pcs.phase3e + 108 < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  have h3fLt : pcs.phase3f < Goldilocks.order := by
    subst hpcs; unfold SubPc.ofOffset ScheduleParams.off; cases sp.isBridged <;> decide
  -- `b+0..4`: zero `leafVals[0..39]`:
  obtain ⟨_, f0a, hf0a, hr0a⟩ := elim_loadE_abs (by rw [hst]; ps_at h3e.hInit, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨f0b, hf0b, hr0b⟩ := elim_setA0 (by ps_at h3e.hInit, 1) hr0a; dsimp only at hr0b
  have hzeroLoop : ∀ (rem : Nat) (hpos : 0 < rem) (hrem : rem ≤ 40) {fZ : Nat} {sZ : FsmState},
      sZ.st = pcs.phase3e + 2 → sZ.e = GoldilocksExt5.zero →
      sZ.a0 = Goldilocks.ofNat (40 - rem) →
      (∀ k < 40 - rem, sZ.mem (H4MemLayout.leafVals + k) = GoldilocksExt5.zero) →
      runWhirVerFsmFuel table pubIo memSize tape fZ sZ = some true →
      ∃ fZ' sZ', fZ' < fZ ∧ sZ.step < sZ'.step ∧ sZ'.st = pcs.phase3e + 5 ∧
        (∀ k < 40, sZ'.mem (H4MemLayout.leafVals + k) = GoldilocksExt5.zero) ∧
        MemKept sZ.mem sZ'.mem (fun a => ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40)) ∧
        runWhirVerFsmFuel table pubIo memSize tape fZ' sZ' = some true := by
    intro rem; induction rem with
    | zero => intro hpos; exfalso; omega
    | succ r ih =>
      intro _ hrle fZ sZ hstZ heZ ha0Z hzZ hrZ
      set k0 : Nat := 40 - (r + 1)
      have haN : sZ.a0.toNat = k0 := by rw [ha0Z]; exact gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_storeE_idx (by rw [hstZ]; ps_at h3e.hInit, 2)
        (by rw [haN]; unfold H4MemLayout.leafVals Goldilocks.order; omega) hrZ
      obtain ⟨f2, hf2, hr2⟩ := elim_addA0 (by ps_at h3e.hInit, 3) hr1; dsimp only at hr2
      have haNext : sZ.a0.add (Goldilocks.ofNat 1) = Goldilocks.ofNat (k0 + 1) := by
        rw [ha0Z, gl_ofNat_add]
      cases r with
      | zero =>
        obtain ⟨f3, hf3, hr3⟩ := elim_brEq_taken (by ps_at h3e.hInit, 4) (by omega)
          (by dsimp only; exact haNext) hr2
        dsimp only at hr3
        obtain ⟨s3, hs3, hr3⟩ : ∃ s3, s3 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f3 s3 = some true := ⟨_, rfl, hr3⟩
        exact ⟨f3, s3, by omega, by rw [hs3]; dsimp only; omega, by rw [hs3],
          fun k hk => by
            rw [hs3]; dsimp only; rw [haN]
            by_cases hkeq : k = k0
            · subst hkeq; rw [mw_eq, heZ]
            · rw [mw_ne (by omega)]; exact hzZ k (by omega),
          fun a ha => by rw [hs3]; dsimp only; rw [haN, mw_ne (by omega)], hr3⟩
      | succ r' =>
        obtain ⟨f3, hf3, hr3⟩ := elim_brEq_notTaken (by ps_at h3e.hInit, 4) (by omega)
          (by dsimp only; rw [haNext]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hr2
        dsimp only at hr3
        obtain ⟨fZ', sZ', hfZ', hstepZ', hstZ', hzZ', hkZ', hrZ'⟩ :=
          ih (by omega) (by omega) rfl (by dsimp only; exact heZ) (by dsimp only; rw [haNext]; congr 1; omega)
            (fun k hk => by
              dsimp only; rw [haN]
              by_cases hkeq : k = k0
              · subst hkeq; rw [mw_eq, heZ]
              · rw [mw_ne (by omega)]; exact hzZ k (by omega)) hr3
        exact ⟨fZ', sZ', by omega, by dsimp only at hstepZ'; omega, hstZ', hzZ',
          fun a ha => by rw [hkZ' a ha]; dsimp only; rw [haN, mw_ne (by omega)], hrZ'⟩
  obtain ⟨fZ, sZ, hfZ, hstepZ, hstZ, hlvZ, hkZ, hrZ⟩ :=
    hzeroLoop 40 (by decide) (le_refl _) rfl (by dsimp only; exact hsc.1) rfl (fun _ h => by omega) hr0b
  -- `b+5..8`: `loadY constOne; storeImm t6 3; storeImm i1 0; storeImm t7 0`:
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadY_abs (by rw [hstZ]; ps_at h3e.hInit, 5) (gl_lt_order_of_le_65536 (by decide)) hrZ
  obtain ⟨_, f2, hf2, hr2⟩ := elim_storeImm_abs (by ps_at h3e.hInit, 6) (gl_lt_order_of_le_65536 (by decide)) hr1; dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at h3e.hInit, 7) (gl_lt_order_of_le_65536 (by decide)) hr2; dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by ps_at h3e.hInit, 8) (gl_lt_order_of_le_65536 (by decide)) hr3; dsimp only at hr4
  obtain ⟨s4, hs4, hr4⟩ : ∃ s4, s4 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape f4 s4 = some true := ⟨_, rfl, hr4⟩
  have hkeep4 : ∀ a, a ≠ H4MemLayout.t6 → a ≠ H4MemLayout.t7 → a ≠ H4MemLayout.i1 →
      ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40) → s4.mem a = s.mem a := fun a h1 h2 h3 h4 => by
    rw [hs4]; dsimp only; rw [mw_ne h2, mw_ne h3, mw_ne h1, hkZ a h4]
  have hy4 : s4.y = GoldilocksExt5.one := by
    rw [hs4]; dsimp only; rw [hkZ _ (by unfold H4MemLayout.constOne H4MemLayout.leafVals; omega),
      startupConstsMem_constOne hsc]; rfl
  have hlv4 : ∀ k < 40, s4.mem (H4MemLayout.leafVals + k) = GoldilocksExt5.zero := fun k hk => by
    rw [hs4]; dsimp only; rw [mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.t7; omega),
      mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.i1; omega),
      mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.t6; omega), hlvZ k hk]
  have hnext4 : B2NextHOk s4 :=
    b2NextHOk_preserved hnext (by rw [hs4]; dsimp only at hstepZ ⊢; omega)
      (hkeep4 _ (by decide) (by decide) (by decide) (by unfold H4MemLayout.b2NextH H4MemLayout.leafVals; omega))
  -- Execute Block 0 (`i1 = 0`) and Block 1 (`i1 = 1`):
  obtain ⟨w0, h0, f5, s5, hw0Sz, hh0Lt, hf5, hstep5, hst5, hy5, hi1_5, ht7_5, ht6_5, hb2_0, hlv5, hnext5, hk5, hr5⟩ :=
    phase3e_fullBlk (sp := sp) (bIdx := 0) (prevH := 3) h3e hpcs (by decide) (by rw [hs4]) hnext4 hy4
      (by rw [hs4]; dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
      (by rw [hs4]; dsimp only; rw [mw_eq]; rfl)
      (by rw [hs4]; dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl)
      (by decide) (fun k hk => by simpa using hlv4 k (by omega)) hr4
  obtain ⟨w1, h1, f6, s6, hw1Sz, hh1Lt, hf6, hstep6, hst6, hy6, hi1_6, ht7_6, ht6_6, hb2_1, hlv6, hnext6, hk6, hr6⟩ :=
    phase3e_fullBlk (sp := sp) (bIdx := 1) (prevH := h0) h3e hpcs (by decide) hst5 hnext5 hy5 hi1_5 ht7_5 ht6_5 hh0Lt
      (fun k hk => by
        rw [hk5 _ ⟨by unfold H4MemLayout.leafVals H4MemLayout.b2NextH; omega,
          by unfold H4MemLayout.leafVals H4MemLayout.b2HCur; omega, by unfold H4MemLayout.leafVals H4MemLayout.b2PairId; omega,
          by unfold H4MemLayout.leafVals H4MemLayout.t5; omega, by unfold H4MemLayout.leafVals H4MemLayout.t6; omega,
          by unfold H4MemLayout.leafVals H4MemLayout.t7; omega, by unfold H4MemLayout.leafVals H4MemLayout.i1; omega,
          by omega⟩, show H4MemLayout.leafVals + (16 * 1 + k) = H4MemLayout.leafVals + (16 + k) by omega]
        exact hlv4 (16 + k) (by omega)) hr5
  -- Execute Block 2 (`i1 = 2`, `8` vals + `4` zero pairs + `b2Call 320 f0=1 isFirst=0`, then exit `i1 = 3 → b+82`):
  rcases hnext6 with ⟨h2, hh2Next, hh2Bd⟩
  have hh2Lt : h2 < 2 ^ 60 := by omega
  obtain ⟨_, fa, hfa, hra⟩ := elim_loadA0_abs (by rw [hst6]; ps_at h3e.hInit, 9) (gl_lt_order_of_le_65536 (by decide)) hr6
  obtain ⟨fb, hfb, hrb⟩ := elim_brEq_notTaken (by ps_at h3e.hInit, 10) (by omega)
    (by dsimp only; rw [hi1_6]; exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hra
  obtain ⟨_, fc, hfc, hrc⟩ := elim_loadA0_abs (by ps_at h3e.hInit, 11) (gl_lt_order_of_le_65536 (by decide)) hrb; dsimp only at hrc
  obtain ⟨_, fd, hfd, hrd⟩ := elim_storeA0_abs (by ps_at h3e.hInit, 12) (gl_lt_order_of_le_65536 (by decide)) hrc; dsimp only at hrd
  obtain ⟨_, fe, hfe, hre⟩ := elim_storeA0_abs (by ps_at h3e.hInit, 13) (gl_lt_order_of_le_65536 (by decide)) hrd; dsimp only at hre
  obtain ⟨sM2, hsM2, hre⟩ : ∃ sM2, sM2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fe sM2 = some true := ⟨_, rfl, hre⟩
  have hh2M : (sM2.mem H4MemLayout.b2HCur).c0 = Goldilocks.ofNat h2 := by
    rw [hsM2]; dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
    rw [hh2Next, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
  have hnextM2 : (sM2.mem H4MemLayout.b2NextH).c0 = Goldilocks.ofNat (h2 + 26) := by
    rw [hsM2]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
    rw [hh2Next, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, gl_ofNat_add]
  have hkeepM2 : ∀ a, a ≠ H4MemLayout.b2NextH → a ≠ H4MemLayout.b2HCur → sM2.mem a = s6.mem a := fun a h1 h2 => by
    rw [hsM2]; dsimp only; rw [mw_ne h1, mw_ne h2]
  obtain ⟨_, ff, hff, hrf⟩ := elim_loadA0_abs (by rw [hsM2]; ps_at h3e.hInit, 14) (gl_lt_order_of_le_65536 (by decide)) hre
  rw [hh2M] at hrf
  obtain ⟨fg, hfg, hrg⟩ := elim_regLin_a0 (by ps_at h3e.hInit, 15) hrf; dsimp only at hrg
  have hpid2 : ((Goldilocks.ofNat h2).add (Goldilocks.ofNat 0)).add ((Goldilocks.ofNat 7).mul (Goldilocks.ofNat h2)) =
      Goldilocks.ofNat (8 * h2) := by
    simp only [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
    rw [gl_ofNat_mul, gl_ofNat_add]; congr 1; omega
  rw [hpid2] at hrg
  obtain ⟨_, fh, hfh, hrh⟩ := elim_storeA0_abs (by ps_at h3e.hInit, 16) (gl_lt_order_of_le_65536 (by decide)) hrg; dsimp only at hrh
  obtain ⟨_, fi, hfi, hri⟩ := elim_loadA0_abs (by ps_at h3e.hInit, 17) (gl_lt_order_of_le_65536 (by decide)) hrh; dsimp only at hri
  obtain ⟨fj, hfj, hrj⟩ := elim_brEq_taken (by ps_at h3e.hInit, 18) (by omega)
    (by dsimp only; rw [mw_ne (by decide), hkeepM2 _ (by decide) (by decide), hi1_6]) hri
  obtain ⟨_, fk, hfk, hrk⟩ := elim_loadE_abs (by ps_at h3e.hLstP, 0) (gl_lt_order_of_le_65536 (by decide)) hrj; dsimp only at hrk
  obtain ⟨_, fl, hfl, hrl⟩ := elim_loadA0_abs (by ps_at h3e.hLstP, 1) (gl_lt_order_of_le_65536 (by decide)) hrk; dsimp only at hrl
  obtain ⟨sL2, hsL2, hrl⟩ : ∃ sL2, sL2 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fl sL2 = some true := ⟨_, rfl, hrl⟩
  have hmemL2 : sL2.mem = memWrite sM2.mem H4MemLayout.b2PairId
      (GoldilocksExt5.embed ((Goldilocks.ofNat (8 * h2)).add (Goldilocks.ofNat 0))) := by rw [hsL2]
  obtain ⟨w2, f7, s7, hw2Sz, hf7, hstep7, hst7, _, he7, _, hpk2a, hm7, hk7, hr7⟩ :=
    elim_leaf8Lanes (aStart := 32) (pairBase := 8 * h2) (yVal := GoldilocksExt5.one) h3e.hLst8 (by rw [hsL2])
      (by rw [hsL2]; dsimp only; rw [mw_ne (by decide), hkeepM2 _ (by decide) (by decide), ht7_6])
      (by rw [hsL2]; dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
          rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
      (by rw [hsL2, hsM2]; dsimp only; exact hy6)
      (by unfold H4MemLayout.leafVals Goldilocks.order; omega) (by unfold Goldilocks.order; omega) hrl
  -- `b+62..71`: pack 4 zero pairs `(0, 0)` at `8 * h2 + 4..7`:
  obtain ⟨fm, hfm, hrm⟩ := elim_getE0 (by rw [hst7]; ps_at h3e.hLstZ1, 0) hr7
  obtain ⟨fn, hfn, hrn⟩ := elim_movIdx (by ps_at h3e.hLstZ1, 1) hrm; dsimp only at hrn
  obtain ⟨fo, hfo, hro⟩ := elim_setA0 (by ps_at h3e.hLstZ1, 2) hrn; dsimp only at hro
  obtain ⟨fp, hfp, hrp⟩ := elim_movA1 (by ps_at h3e.hLstZ1, 3) hro; dsimp only at hrp
  obtain ⟨fq, hfq, hrq⟩ := elim_setE0 (by ps_at h3e.hLstZ1, 4) hrp; dsimp only at hrq
  obtain ⟨fr, hfr, hrr⟩ := elim_copyReg (by ps_at h3e.hLstC, 0) (by ps_at h3e.hLstC, 1) (Or.inl rfl) hrq
  simp only [fsmRegSel, regIdx] at hrr
  rw [he7] at hrr
  obtain ⟨hpkZ0, fp0, hfp0, hrp0⟩ := elim_packValPair (by ps_at h3e.hLstZ2, 0) hrr; dsimp only at hpkZ0 hrp0
  obtain ⟨hpkZ1, fp1, hfp1, hrp1⟩ := elim_packValPair (by ps_at h3e.hLstZ2, 1) hrp0; dsimp only at hpkZ1 hrp1
  obtain ⟨hpkZ2, fp2, hfp2, hrp2⟩ := elim_packValPair (by ps_at h3e.hLstZ2, 2) hrp1; dsimp only at hpkZ2 hrp2
  obtain ⟨hpkZ3, fp3, hfp3, hrp3⟩ := elim_packValPair (by ps_at h3e.hLstZ2, 3) hrp2; dsimp only at hpkZ3 hrp3
  have hzNat : (Goldilocks.ofNat 0).toNat.toUInt64 = 0 := rfl
  rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hzNat] at hpkZ0
  rw [show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
    gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hzNat] at hpkZ1
  rw [show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, gl_ofNat_add,
    gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hzNat] at hpkZ2
  rw [show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, gl_ofNat_add, gl_ofNat_add,
    gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hzNat] at hpkZ3
  -- `b+72..77`: `iB2Call b2HCur (some 320) 0 none t6 1 0 none` (5 instrs! `b+72..76` → `b+77`? Wait: `setA0 320, movA1, loadE t6, loadA0 b2HCur, b2Call`):
  have hB2Lst' := h3e.hB2Lst
  unfold iB2Call at hB2Lst'; dsimp only at hB2Lst'
  obtain ⟨fb0, hfb0, hrb0⟩ := elim_setA0 (by ps_at hB2Lst', 0) hrp3
  obtain ⟨fb1, hfb1, hrb1⟩ := elim_movA1 (by ps_at hB2Lst', 1) hrb0; dsimp only at hrb1
  obtain ⟨_, fb2, hfb2, hrb2⟩ := elim_loadE_abs (by ps_at hB2Lst', 2) (gl_lt_order_of_le_65536 (by decide)) hrb1; dsimp only at hrb2
  obtain ⟨_, fb3, hfb3, hrb3⟩ := elim_loadA0_abs (by ps_at hB2Lst', 3) (gl_lt_order_of_le_65536 (by decide)) hrb2; dsimp only at hrb3
  obtain ⟨_, _, hb2_2, fb4, hfb4, hrb4⟩ := elim_b2Call (by ps_at hB2Lst', 4) (by decide) (by decide) hrb3
  dsimp only at hb2_2 hrb4
  -- `b+78..81 → b+9..10 → b+82`:
  -- Note: `iB2Call` with `tloImm = some 320` has `5` instrs (`72..76`), WAIT: `72 + 5 = 77`? No, check `peel_phase3e`!
  -- `hBlkN` starts at `78`? Let's verify `hrb4.st` from `hB2Lst`!
  have ht6_7 : (s7.mem H4MemLayout.t6).c0 = Goldilocks.ofNat h1 := by
    rw [hk7 _ (by unfold H4MemLayout.t6 H4MemLayout.leafVals; omega), hsL2]; dsimp only
    rw [mw_ne (by decide), hkeepM2 _ (by decide) (by decide), ht6_6]
  have hh2_7 : (s7.mem H4MemLayout.b2HCur).c0 = Goldilocks.ofNat h2 := by
    rw [hk7 _ (by unfold H4MemLayout.b2HCur H4MemLayout.leafVals; omega), hsL2]; dsimp only
    rw [mw_ne (by decide), hh2M]
  rw [ht6_7, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
    hh2_7, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
    gl_toNat_ofNat_lt (by decide)] at hb2_2
  obtain ⟨_, fn0, hfn0, hrn0⟩ := elim_loadE_abs (by ps_at h3e.hBlkN, 0) (gl_lt_order_of_le_65536 (by decide)) hrb4
  obtain ⟨_, fn1, hfn1, hrn1⟩ := elim_storeE_abs (by ps_at h3e.hBlkN, 1) (gl_lt_order_of_le_65536 (by decide)) hrn0; dsimp only at hrn1
  obtain ⟨_, fn2, hfn2, hrn2⟩ := elim_incMem (by ps_at h3e.hBlkN, 2) (by ps_at h3e.hBlkN, 3)
    (gl_lt_order_of_le_65536 (by decide)) hrn1; dsimp only at hrn2
  obtain ⟨_, fx0, hfx0, hrx0⟩ := elim_loadA0_abs (by ps_at h3e.hInit, 9) (gl_lt_order_of_le_65536 (by decide)) hrn2; dsimp only at hrx0
  obtain ⟨fx1, hfx1, hrx1⟩ := elim_brEq_taken (by ps_at h3e.hInit, 10) (by omega)
    (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
        rw [mw_ne (by decide), hk7 _ (by unfold H4MemLayout.i1 H4MemLayout.leafVals; omega), hsL2]; dsimp only
        rw [mw_ne (by decide), hkeepM2 _ (by decide) (by decide), hi1_6,
          show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]) hrx0
  -- `b+82..106`: `r1_upk_loop` unpacking `leafVals[0..39]` into `cosetBuf[0..7]`:
  obtain ⟨_, fu0, hfu0, hru0⟩ := elim_storeImm_abs (by ps_at h3e.hUpkH, 0) (gl_lt_order_of_le_65536 (by decide)) hrx1; dsimp only at hru0
  obtain ⟨_, fu1, hfu1, hru1⟩ := elim_storeImm_abs (by ps_at h3e.hUpkH, 1) (gl_lt_order_of_le_65536 (by decide)) hru0; dsimp only at hru1
  obtain ⟨sU0, hsU0, hru1⟩ : ∃ sU0, sU0 = _ ∧ runWhirVerFsmFuel table pubIo memSize tape fu1 sU0 = some true := ⟨_, rfl, hru1⟩
  set w40 : Array Goldilocks := w0 ++ w1 ++ w2
  have hw40Sz : w40.size = 40 := by simp [w40, hw0Sz, hw1Sz, hw2Sz]
  set vals : Array GoldilocksExt5 := Array.ofFn (n := 8) fun u =>
    ⟨w40[5 * u.val]'(by omega), w40[5 * u.val + 1]'(by omega), w40[5 * u.val + 2]'(by omega),
     w40[5 * u.val + 3]'(by omega), w40[5 * u.val + 4]'(by omega)⟩
  have hvalsSz : vals.size = 8 := by simp [vals]
  have honeAdd0 : ∀ x : Goldilocks, (GoldilocksExt5.one.mul (GoldilocksExt5.embed x)).add GoldilocksExt5.zero = GoldilocksExt5.embed x := fun x => by
    apply toModel_injective; simp [ext5_toModel_add, ext5_toModel_mul, ext5_toModel_one, ext5_toModel_zero]
  have hlvU0 : ∀ k (hk : k < 40), (sU0.mem (H4MemLayout.leafVals + k)).c0 = w40[k]'(by omega) := fun k hk => by
    rw [hsU0]; dsimp only
    rw [mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.i2; omega),
      mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.i1; omega),
      mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.i1; omega),
      mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.t6; omega)]
    by_cases hk16 : k < 16
    · rw [hk7 _ (by omega), hmemL2, mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.b2PairId; omega),
        hkeepM2 _ (by unfold H4MemLayout.leafVals H4MemLayout.b2NextH; omega)
          (by unfold H4MemLayout.leafVals H4MemLayout.b2HCur; omega),
        hk6 _ ⟨by unfold H4MemLayout.leafVals H4MemLayout.b2NextH; omega,
          by unfold H4MemLayout.leafVals H4MemLayout.b2HCur; omega, by unfold H4MemLayout.leafVals H4MemLayout.b2PairId; omega,
          by unfold H4MemLayout.leafVals H4MemLayout.t5; omega, by unfold H4MemLayout.leafVals H4MemLayout.t6; omega,
          by unfold H4MemLayout.leafVals H4MemLayout.t7; omega, by unfold H4MemLayout.leafVals H4MemLayout.i1; omega, by omega⟩,
        show H4MemLayout.leafVals + k = H4MemLayout.leafVals + (16 * 0 + k) by omega, hlv5 k hk16 (by omega)]
      dsimp only [w40, GoldilocksExt5.embed]
      rw [Array.getElem_append_left (by simp [hw0Sz, hw1Sz]; omega), Array.getElem_append_left (by omega)]
    · by_cases hk32 : k < 32
      · rw [hk7 _ (by omega), hmemL2, mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.b2PairId; omega),
          hkeepM2 _ (by unfold H4MemLayout.leafVals H4MemLayout.b2NextH; omega)
            (by unfold H4MemLayout.leafVals H4MemLayout.b2HCur; omega),
          show H4MemLayout.leafVals + k = H4MemLayout.leafVals + (16 * 1 + (k - 16)) by omega, hlv6 (k - 16) (by omega) (by omega)]
        dsimp only [w40, GoldilocksExt5.embed]
        rw [Array.getElem_append_left (by simp [hw0Sz, hw1Sz]; omega), Array.getElem_append_right (by omega)]
        simp only [hw0Sz]
      · rw [show H4MemLayout.leafVals + k = H4MemLayout.leafVals + 32 + (k - 32) by omega, hm7 (k - 32) (by omega) (by omega),
          hmemL2, mw_ne (by unfold H4MemLayout.leafVals H4MemLayout.b2PairId; omega),
          hkeepM2 _ (by unfold H4MemLayout.leafVals H4MemLayout.b2NextH; omega)
            (by unfold H4MemLayout.leafVals H4MemLayout.b2HCur; omega),
          hk6 _ ⟨by unfold H4MemLayout.leafVals H4MemLayout.b2NextH; omega,
            by unfold H4MemLayout.leafVals H4MemLayout.b2HCur; omega, by unfold H4MemLayout.leafVals H4MemLayout.b2PairId; omega,
            by unfold H4MemLayout.leafVals H4MemLayout.t5; omega, by unfold H4MemLayout.leafVals H4MemLayout.t6; omega,
            by unfold H4MemLayout.leafVals H4MemLayout.t7; omega, by unfold H4MemLayout.leafVals H4MemLayout.i1; omega, by omega⟩,
          hk5 _ ⟨by unfold H4MemLayout.leafVals H4MemLayout.b2NextH; omega,
            by unfold H4MemLayout.leafVals H4MemLayout.b2HCur; omega, by unfold H4MemLayout.leafVals H4MemLayout.b2PairId; omega,
            by unfold H4MemLayout.leafVals H4MemLayout.t5; omega, by unfold H4MemLayout.leafVals H4MemLayout.t6; omega,
            by unfold H4MemLayout.leafVals H4MemLayout.t7; omega, by unfold H4MemLayout.leafVals H4MemLayout.i1; omega, by omega⟩,
          show H4MemLayout.leafVals + 32 + (k - 32) = H4MemLayout.leafVals + k by omega, hlv4 k hk, honeAdd0]
        dsimp only [w40, GoldilocksExt5.embed]
        rw [Array.getElem_append_right (by simp [hw0Sz, hw1Sz]; omega)]
        simp only [Array.size_append, hw0Sz, hw1Sz]
  have hkeepU0 : MemKept s.mem sU0.mem (fun a => a ≠ H4MemLayout.b2NextH ∧ a ≠ H4MemLayout.b2HCur ∧
      a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.t5 ∧ a ≠ H4MemLayout.t6 ∧ a ≠ H4MemLayout.t7 ∧
      a ≠ H4MemLayout.i1 ∧ a ≠ H4MemLayout.i2 ∧ ¬(H4MemLayout.leafVals ≤ a ∧ a < H4MemLayout.leafVals + 40)) := fun a ha => by
    rw [hsU0]; dsimp only; rw [mw_ne ha.2.2.2.2.2.2.2.1, mw_ne ha.2.2.2.2.2.2.1, mw_ne ha.2.2.2.2.2.2.1,
      mw_ne ha.2.2.2.2.1, hk7 a (by omega), hmemL2, mw_ne ha.2.2.1, hkeepM2 a ha.1 ha.2.1,
      hk6 a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, by omega⟩,
      hk5 a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, by omega⟩,
      hkeep4 a ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2]
  obtain ⟨fF, sF, hfF, hstepF, hstF, hcosF, hkeptF, hrF⟩ :=
    phase3e_upkLoop (sp := sp) hw40Sz h3e hpcs (by rw [hsU0])
      (by rw [hkeepU0 _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
            by unfold H4MemLayout.constZero H4MemLayout.leafVals; omega⟩, hsc.1])
      (by rw [hsU0]; dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
      (by rw [hsU0]; dsimp only; rw [mw_eq]; rfl)
      hlvU0 hru1
  -- Assemble the 3-block BLAKE2b hash equality `tape.b2Table h2 = Blake2bDomain.whirLeaf.hashBytes (rposPayloadOfVals vals)`!
  have hwordsEq : rposWordsOfVals vals = (w40.toList.map fun g => g.val) :=
    rposWordsOfVals_ofFn_eq w40 hw40Sz
  have hblkP : ∀ q (hq : q < 3),
      Blake2b.bytesBlock (rposPayloadOfVals vals) (128 * q) =
        if q = 0 then blockOfWords (fun j => (w0[j]!).val)
        else if q = 1 then blockOfWords (fun j => (w1[j]!).val)
        else packTableBlock tape.packTable h2 := by
    intro q hq; unfold rposPayloadOfVals; rw [bytesBlock_pushWords64, hwordsEq]
    apply blake2b_block_ext_words; intro j hj
    rw [blockWord_blockOfWords _ hj]
    have hqeq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hqeq with rfl | rfl | rfl
    · simp only [↓reduceIte, blockWord_blockOfWords _ hj, Nat.mul_zero, Nat.zero_add]
      rw [List.getD_eq_getElem _ _ (by simp [hw40Sz]; omega), List.getElem_map, Array.getElem_toList,
        getElem!_pos w0 j (by omega)]
      simp [w40, Array.getElem_append_left (show j < w0.size by omega)]
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, blockWord_blockOfWords _ hj]
      rw [List.getD_eq_getElem _ _ (by simp [hw40Sz]; omega), List.getElem_map, Array.getElem_toList,
        getElem!_pos w1 j (by omega)]
      simp [w40, Array.getElem_append_right (show w0.size ≤ 16 + j by omega), hw0Sz,
        Array.getElem_append_left (show j < w1.size by omega)]
    · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      have hjeq : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
                  j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
      rcases hjeq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hp := hpk2a 0 (by decide) (by omega) (by omega); rw [Nat.add_zero] at hp; unfold packTableBlock blockWord
        rw [List.getD_eq_getElem _ _ (by simp [hw40Sz]), List.getElem_map, Array.getElem_toList]
        simp [hp, w40, hw0Sz, hw1Sz]
      · have hp := hpk2a 0 (by decide) (by omega) (by omega); rw [Nat.add_zero] at hp; unfold packTableBlock blockWord
        rw [List.getD_eq_getElem _ _ (by simp [hw40Sz]), List.getElem_map, Array.getElem_toList]
        simp [hp, w40, hw0Sz, hw1Sz]
      · have hp := hpk2a 1 (by decide) (by omega) (by omega); unfold packTableBlock blockWord
        rw [List.getD_eq_getElem _ _ (by simp [hw40Sz]), List.getElem_map, Array.getElem_toList]
        simp [hp, w40, hw0Sz, hw1Sz]
      · have hp := hpk2a 1 (by decide) (by omega) (by omega); unfold packTableBlock blockWord
        rw [List.getD_eq_getElem _ _ (by simp [hw40Sz]), List.getElem_map, Array.getElem_toList]
        simp [hp, w40, hw0Sz, hw1Sz]
      · have hp := hpk2a 2 (by decide) (by omega) (by omega); unfold packTableBlock blockWord
        rw [List.getD_eq_getElem _ _ (by simp [hw40Sz]), List.getElem_map, Array.getElem_toList]
        simp [hp, w40, hw0Sz, hw1Sz]
      · have hp := hpk2a 2 (by decide) (by omega) (by omega); unfold packTableBlock blockWord
        rw [List.getD_eq_getElem _ _ (by simp [hw40Sz]), List.getElem_map, Array.getElem_toList]
        simp [hp, w40, hw0Sz, hw1Sz]
      · have hp := hpk2a 3 (by decide) (by omega) (by omega); unfold packTableBlock blockWord
        rw [List.getD_eq_getElem _ _ (by simp [hw40Sz]), List.getElem_map, Array.getElem_toList]
        simp [hp, w40, hw0Sz, hw1Sz]
      · have hp := hpk2a 3 (by decide) (by omega) (by omega); unfold packTableBlock blockWord
        rw [List.getD_eq_getElem _ _ (by simp [hw40Sz]), List.getElem_map, Array.getElem_toList]
        simp [hp, w40, hw0Sz, hw1Sz]
      · unfold packTableBlock blockWord; rw [List.getD_eq_default _ _ (by simp [hw40Sz])]; simp [hpkZ0]
      · unfold packTableBlock blockWord; rw [List.getD_eq_default _ _ (by simp [hw40Sz])]; simp [hpkZ0]; rfl
      · unfold packTableBlock blockWord; rw [List.getD_eq_default _ _ (by simp [hw40Sz])]; simp [hpkZ1]
      · unfold packTableBlock blockWord; rw [List.getD_eq_default _ _ (by simp [hw40Sz])]; simp [hpkZ1]; rfl
      · unfold packTableBlock blockWord; rw [List.getD_eq_default _ _ (by simp [hw40Sz])]; simp [hpkZ2]
      · unfold packTableBlock blockWord; rw [List.getD_eq_default _ _ (by simp [hw40Sz])]; simp [hpkZ2]; rfl
      · unfold packTableBlock blockWord; rw [List.getD_eq_default _ _ (by simp [hw40Sz])]; simp [hpkZ3]
      · unfold packTableBlock blockWord; rw [List.getD_eq_default _ _ (by simp [hw40Sz])]; simp [hpkZ3]; rfl
  have hhash : tape.b2Table h2 = Blake2bDomain.whirLeaf.hashBytes (rposPayloadOfVals vals) := by
    have hdom : blake2bDomainH0 3 = Blake2bDomain.whirLeaf.initState := rfl
    have hsz320 : (rposPayloadOfVals vals).size = 320 := rposPayloadOfVals_size vals
    have hch := hashWithInit_of_chain (h0 := Blake2bDomain.whirLeaf.initState)
      (acc := rposPayloadOfVals vals) (q := 2) (finalBlk := packTableBlock tape.packTable h2)
      (by rw [hsz320]; decide) (fun h => by omega) (fun _ => by rw [hsz320])
      (fun h => by omega) (fun _ => (hblkP 2 (by decide)).symm)
    rw [hsz320] at hch
    simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte] at hch
    dsimp only [Blake2b.chainBlocks, Blake2b.addCounter] at hch
    rw [hblkP 0 (by decide), hblkP 1 (by decide)] at hch
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hch
    simp only [beq_self_eq_true, ↓reduceIte, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true] at hb2_0 hb2_1
    have h128 : (0 : UInt64) + 128 = 128 := rfl
    have h256 : (128 : UInt64) + 128 = 256 := rfl
    have hc0 : (if (128 : UInt64) < 0 then (0 : UInt64) + 1 else 0) = 0 := rfl
    have hc1 : (if (256 : UInt64) < 128 then (0 : UInt64) + 1 else 0) = 0 := rfl
    rw [h128, hc0, h256, hc1] at hch
    rw [show (128 * (0 + 1) : Nat).toUInt64 = 128 from rfl] at hb2_0
    rw [show (128 * (1 + 1) : Nat).toUInt64 = 256 from rfl] at hb2_1
    rw [← hdom, ← hb2_0, ← hb2_1] at hch
    dsimp only [Blake2bDomain.hashBytes]
    exact hb2_2.trans hch
  have hsFLt : sF.step < 2 ^ 24 := step_lt_2p24_of_accept hrF
  have hnextF : B2NextHOk sF := ⟨h2 + 26, by
    rw [hkeptF _ ⟨by decide, by decide, by unfold H4MemLayout.b2NextH H4MemLayout.cosetBuf; omega⟩, hsU0]
    dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hk7 _ (by unfold H4MemLayout.b2NextH H4MemLayout.leafVals; omega), hmemL2, mw_ne (by decide), hnextM2],
    by rw [hsU0] at hstepF; rw [hsL2, hsM2] at hstep7; clear * - hsFLt hstep7 hstepF hh2Bd; dsimp only at *; omega⟩
  refine ⟨vals, h2, fF, sF, hvalsSz,
    by clear * - hf0a hf0b hfZ hf1 hf2 hf3 hf4 hf5 hf6 hfa hfb hfc hfd hfe hff hfg hfh hfi hfj hfk hfl hf7 hfm hfn hfo hfp hfq hfr hfp0 hfp1 hfp2 hfp3 hfb0 hfb1 hfb2 hfb3 hfb4 hfn0 hfn1 hfn2 hfx0 hfx1 hfu0 hfu1 hfF; omega,
    by rw [hsU0] at hstepF; rw [hsL2, hsM2] at hstep7; rw [hs4] at hstep5; clear * - hstepZ hstep5 hstep6 hstep7 hstepF; dsimp only at *; omega,
    hstF, hh2Lt, decodeExt5Leaf_rposPayload hvalsSz, hhash,
    by rw [hkeptF _ ⟨by decide, by decide, by unfold H4MemLayout.t6 H4MemLayout.cosetBuf; omega⟩, hsU0]
       dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq, hh2_7],
    hcosF, hnextF,
    fun a ha => by
      rw [hkeptF a ⟨ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1⟩,
        hkeepU0 a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2⟩], hrF⟩

end LeafRposFsm

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
