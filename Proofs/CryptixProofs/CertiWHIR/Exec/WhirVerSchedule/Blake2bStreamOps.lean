import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.Blake2bStream

/-!
# `BLAKE2b-512` High-Level Streaming Operations (`Blake2bStreamOps`)

Proves O(1)-composable Hoare specifications for the 5 high-level streaming `BLAKE2b-512`
subroutines of `WhirVerFsm`:
- `b2PushBSlc`, `b2PushU32B`, `b2PushU32S`, `b2PushExt5`, `b2StrFin`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound

section StreamOps

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- `sub_b2_push_byte_slice`: streams `bs : ByteArray` (stored in `MemHasByteSlice s.mem src bs`)
into `B2StreamInv`, advancing `acc → acc ++ bs` and returning via `raL0`. -/
theorem sub_b2PushBSlc_spec {pcs : SubPc} {fuel retSt domId src : Nat} {acc bs : ByteArray}
    {s : FsmState}
    (hsub : PhaseSlice table pcs.b2PushBSlc (emitSubB2PushBSlc pcs))
    (hpushB : PhaseSlice table pcs.b2PushByte (emitSubB2PushByte pcs))
    (hpushU : PhaseSlice table pcs.b2PushU32 (emitSubB2PushU32 pcs))
    (hfl : PhaseSlice table pcs.b2FlushBlk (emitSubB2FlushBlk pcs))
    (hpackU : PhaseSlice table pcs.b2PackU32 (emitSubB2PackU32 pcs))
    (hpackW : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hst : s.st = pcs.b2PushBSlc)
    (hx : s.mem H4MemLayout.constExtX = constExtXVal)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hinv : B2StreamInv tape domId acc s)
    (hsz : acc.size + bs.size < 2 ^ 32)
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat src)
    (harg1 : s.mem H4MemLayout.arg1 = GoldilocksExt5.embed (Goldilocks.ofNat bs.size))
    (hsrc_lt : src + bs.size < Goldilocks.order)
    (hbs : MemHasByteSlice s.mem src bs)
    (hdisj : ∀ k < bs.size, B2StrUnchanged (src + k) ∧ src + k ≠ H4MemLayout.raL1 ∧
      src + k ≠ H4MemLayout.raL2 ∧ src + k ≠ H4MemLayout.tmpSt ∧
      src + k ≠ H4MemLayout.subI0 ∧ src + k ≠ H4MemLayout.subT0 ∧ src + k ≠ H4MemLayout.subT1)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcsS : pcs.b2PushBSlc + 16 < Goldilocks.order)
    (hpcsB : pcs.b2PushByte + 14 < Goldilocks.order)
    (hpcsP : pcs.b2PushU32 + 9 < Goldilocks.order)
    (hpcsF : pcs.b2FlushBlk + 23 < Goldilocks.order)
    (hpcsW : pcs.b2PackW16 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      B2StreamInv tape domId (acc ++ bs) s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.subI0 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ bs.size) {f : Nat} {st0 : FsmState},
      st0.st = pcs.b2PushBSlc + 1 →
      st0.mem H4MemLayout.constExtX = constExtXVal →
      st0.mem H4MemLayout.constExtX2 = constExtX2Val →
      B2NextHOk st0 →
      B2StreamInv tape domId (acc ++ bs.extract 0 (bs.size - rem)) st0 →
      st0.mem H4MemLayout.subI0 = GoldilocksExt5.embed (Goldilocks.ofNat (bs.size - rem)) →
      (st0.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat src →
      st0.mem H4MemLayout.arg1 = GoldilocksExt5.embed (Goldilocks.ofNat bs.size) →
      MemHasByteSlice st0.mem src bs →
      (st0.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = retSt ∧
        B2StreamInv tape domId (acc ++ bs) s' ∧
        B2NextHOk s' ∧
        MemKept st0.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧
          a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.subI0 ∧
          a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ f st0 hst0 _ _ hnext0 hinv0 hi0 _ harg1' _ hra0 hr
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst0]; ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at hsub, 3) hr2
      dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at hsub, 4) (by omega)
        (by dsimp only; rw [harg1', hi0, Nat.sub_zero]; exact (gl_sub_eq_zero_iff _ _).mpr rfl) hr3
      dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_ret (by ps_at hsub, 14) (by ps_at hsub, 15)
        (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      rw [Nat.sub_zero, byteArray_extract_full] at hinv0
      refine ⟨f5, _, by omega, ?_, ?_, ?_, ?_, ?_, hr5⟩
      · dsimp only; omega
      · dsimp only; rw [hra0, gl_toNat_ofNat_lt hret]
      · exact b2StreamInv_mem_congr hinv0 (fun _ _ => rfl)
      · exact b2NextHOk_preserved hnext0 (by dsimp only; omega) rfl
      · intro _ _; rfl
    | succ r ih =>
      intro hrle f st0 hst0 hx0 hx2_0 hnext0 hinv0 hi0 harg0' harg1' hbs0 hra0 hr
      set k0 : Nat := bs.size - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst0]; ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at hsub, 3) hr2
      dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at hsub, 4) (by omega)
        (by dsimp only; rw [harg1', hi0]
            intro heq
            have hEq := (gl_sub_eq_zero_iff _ _).mp heq
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega)
              (by omega) hEq) hr3
      dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      obtain ⟨f6, hf6, hr6⟩ := elim_movA1 (by ps_at hsub, 6) hr5
      dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr6
      dsimp only at hr7
      obtain ⟨f8, hf8, hr8⟩ := elim_regLin_a1 (by ps_at hsub, 8) hr7
      dsimp only at hr8
      have haddr : 0 + (((st0.mem H4MemLayout.subI0).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.arg0).c0)).toNat = src + k0 := by
        rw [hi0, harg0']; dsimp only [GoldilocksExt5.embed]
        rw [gl_regLin_add, Nat.zero_add, gl_toNat_ofNat_lt (by omega)]; omega
      obtain ⟨_, f9, hf9, hr9⟩ := elim_loadE_idx (by ps_at hsub, 9) (by rw [haddr]; omega) hr8
      dsimp only at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_storeE_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr9
      dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_storeImm_abs (by ps_at hsub, 11) (gl_lt_order_of_le_65536 (by decide)) hr10
      dsimp only at hr11
      have hszStep : (acc ++ bs.extract 0 k0).size + 1 < 2 ^ 32 := by
        rw [ByteArray.size_append, ByteArray.size_extract]; omega
      obtain ⟨f12, s12, hf12, hstep12, hst12, hinv12, hnext12, hkept12, hr12⟩ :=
        sub_b2PushByte_spec (b := bs.get! k0) hpushB hpushU hfl hpackU hpackW rfl
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx0])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx2_0])
          (b2NextHOk_preserved hnext0 (by dsimp only; omega)
            (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
          (b2StreamInv_mem_congr hinv0 fun a ha => by
            dsimp only
            rw [mw_ne (by intro heq; subst heq; exact ha (b2StrUnchanged_lt_378 (by decide))),
              mw_ne (by intro heq; subst heq; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))])
          hszStep
          (by dsimp only; rw [mw_ne (by decide), mw_eq, haddr, hbs0 k0 (by omega)])
          (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsB hpcsP hpcsF hpcsW hr11
      rw [byteArray_push_slice_step (by omega), show k0 + 1 = bs.size - r by omega] at hinv12
      obtain ⟨_, f13, hf13, hr13⟩ := elim_incMem
        (by rw [hst12]; ps_at hsub, 12) (by rw [hst12]; ps_at hsub, 13)
        (gl_lt_order_of_le_65536 (by decide)) hr12
      have hkeep : ∀ a, B2StrUnchanged a → a ≠ H4MemLayout.raL1 → a ≠ H4MemLayout.raL2 →
          a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subT0 →
          a ≠ H4MemLayout.subT1 →
          memWrite s12.mem H4MemLayout.subI0 (GoldilocksExt5.embed ((s12.mem H4MemLayout.subI0).c0.add Goldilocks.one)) a =
          st0.mem a := by
        intro a h1 h2 h3 h4 h5 h6 h7
        rw [mw_ne h5, hkept12 a ⟨h1, h3, h4, h6⟩]; dsimp only; rw [mw_ne h2, mw_ne h7]
      have hsubI0_12 : (s12.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat k0 := by
        rw [hkept12 _ ⟨b2StrUnchanged_488_599 (by decide) (by decide), by decide, by decide, by decide⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hi0]; rfl
      obtain ⟨fF, sF, hfF, hstepF, hstF, hinvF, hnextF, hkeptF, hrF⟩ :=
        ih (by omega) rfl
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx0])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx2_0])
          (b2NextHOk_preserved hnext12 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
          (b2StreamInv_mem_congr hinv12 fun a ha => by
            dsimp only; rw [mw_ne (by intro heq; subst heq; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))])
          (by dsimp only; rw [mw_eq, hsubI0_12, show Goldilocks.one = Goldilocks.ofNat 1 from rfl,
                gl_ofNat_add, show k0 + 1 = bs.size - r by omega])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), harg0'])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), harg1'])
          (fun k hk => by
            have hd := hdisj k hk
            dsimp only; rw [hkeep _ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2, hbs0 k hk])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hra0])
          hr13
      refine ⟨fF, sF, by omega, by dsimp only at hstep12 hstepF; omega, hstF, hinvF, hnextF, ?_, hrF⟩
      intro a ha
      rw [hkeptF a ha]; dsimp only
      exact hkeep a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2
  have hzeroSlice : acc ++ bs.extract 0 (bs.size - bs.size) = acc := by
    rw [Nat.sub_self]
    have h0 : bs.extract 0 0 = ByteArray.empty := by
      apply ByteArray.ext; apply Array.ext
      · change (bs.extract 0 0).size = 0; rw [ByteArray.size_extract]; omega
      · intro i hi; exfalso; change i < (bs.extract 0 0).size at hi; rw [ByteArray.size_extract] at hi; omega
    rw [h0, byteArray_append_empty]
  obtain ⟨f', s', hf', hstep', hst', hinv', hnext', hkept', hr'⟩ :=
    hloop bs.size (le_refl _) rfl
      (by dsimp only; rw [mw_ne (by decide), hx])
      (by dsimp only; rw [mw_ne (by decide), hx2])
      (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
      (by rw [hzeroSlice]; exact b2StreamInv_mem_congr hinv (fun a ha => by
        dsimp only; rw [mw_ne (by intro heq; subst heq; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))]))
      (by dsimp only; rw [mw_eq, Nat.sub_self])
      (by dsimp only; rw [mw_ne (by decide), harg0])
      (by dsimp only; rw [mw_ne (by decide), harg1])
      (fun k hk => by dsimp only; rw [mw_ne (hdisj k hk).2.2.2.2.1, hbs k hk])
      (by dsimp only; rw [mw_ne (by decide), hra]) hr0
  refine ⟨f', s', by omega, by dsimp only at hstep'; omega, hst', hinv', hnext', ?_, hr'⟩
  intro a ha
  rw [hkept' a ha]; dsimp only; rw [mw_ne ha.2.2.2.2.1]

/-- `sub_b2_push_u32_as_bytes`: streams `MemHasU32Bytes s.mem src bs` (e.g. a `Digest64`'s 16 `u32`
limbs) into an arbitrary-alignment `B2StreamInv`, advancing `acc → acc ++ bs` via 4 byte pushes per word. -/
theorem sub_b2PushU32B_spec {pcs : SubPc} {fuel retSt domId src : Nat} {acc bs : ByteArray}
    {s : FsmState}
    (hsub : PhaseSlice table pcs.b2PushU32B (emitSubB2PushU32B pcs))
    (hpushB : PhaseSlice table pcs.b2PushByte (emitSubB2PushByte pcs))
    (hpushU : PhaseSlice table pcs.b2PushU32 (emitSubB2PushU32 pcs))
    (hfl : PhaseSlice table pcs.b2FlushBlk (emitSubB2FlushBlk pcs))
    (hpackU : PhaseSlice table pcs.b2PackU32 (emitSubB2PackU32 pcs))
    (hpackW : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hst : s.st = pcs.b2PushU32B)
    (hx : s.mem H4MemLayout.constExtX = constExtXVal)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hinv : B2StreamInv tape domId acc s)
    (hsz : acc.size + bs.size < 2 ^ 32)
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat src)
    (harg1 : s.mem H4MemLayout.arg1 = GoldilocksExt5.embed (Goldilocks.ofNat (bs.size / 4)))
    (hsrc_lt : src + bs.size / 4 < Goldilocks.order)
    (hbs : MemHasU32Bytes s.mem src bs)
    (hdisj : ∀ k < bs.size / 4, B2StrUnchanged (src + k) ∧ src + k ≠ H4MemLayout.raL1 ∧
      src + k ≠ H4MemLayout.raL2 ∧ src + k ≠ H4MemLayout.tmpSt ∧
      src + k ≠ H4MemLayout.subI0 ∧ src + k ≠ H4MemLayout.subI1 ∧
      src + k ≠ H4MemLayout.subT0 ∧ src + k ≠ H4MemLayout.subT1 ∧ src + k ≠ H4MemLayout.subT2)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcsUB : pcs.b2PushU32B + 27 < Goldilocks.order)
    (hpcsB : pcs.b2PushByte + 14 < Goldilocks.order)
    (hpcsP : pcs.b2PushU32 + 9 < Goldilocks.order)
    (hpcsF : pcs.b2FlushBlk + 23 < Goldilocks.order)
    (hpcsW : pcs.b2PackW16 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      B2StreamInv tape domId (acc ++ bs) s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.subI0 ∧
        a ≠ H4MemLayout.subI1 ∧ a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧
        a ≠ H4MemLayout.subT2) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  -- Inner 4-byte splitting loop (`b + 12 .. b + 22`) for a single word `w < 2^32`:
  have hinner : ∀ (rem : Nat) (hrem : rem ≤ 4) {f w : Nat} {acc0 : ByteArray} {st0 : FsmState},
      st0.st = pcs.b2PushU32B + 12 →
      st0.mem H4MemLayout.constExtX = constExtXVal →
      st0.mem H4MemLayout.constExtX2 = constExtX2Val →
      B2NextHOk st0 →
      B2StreamInv tape domId (acc0 ++ (u32LEBytes w).extract 0 (4 - rem)) st0 →
      acc0.size + 4 < 2 ^ 32 →
      w < 2 ^ 32 →
      (st0.mem H4MemLayout.subI1).c0 = Goldilocks.ofNat (4 - rem) →
      (st0.mem H4MemLayout.subT2).c0 = Goldilocks.ofNat (w / 256 ^ (4 - rem)) →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = pcs.b2PushU32B + 23 ∧
        B2StreamInv tape domId (acc0 ++ u32LEBytes w) s' ∧
        B2NextHOk s' ∧
        MemKept st0.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧
          a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.subI1 ∧
          a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ f w acc0 st0 hst0 _ _ hnext0 hinv0 _ _ hi1 _ hr
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst0]; ps_at hsub, 12) (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at hsub, 13) (by omega) hi1 hr1
      dsimp only at hr2
      rw [Nat.sub_zero, show (u32LEBytes w).extract 0 4 = u32LEBytes w from byteArray_extract_full _] at hinv0
      refine ⟨f2, _, by omega, ?_, rfl, ?_, ?_, ?_, hr2⟩
      · dsimp only; omega
      · exact b2StreamInv_mem_congr hinv0 (fun _ _ => rfl)
      · exact b2NextHOk_preserved hnext0 (by dsimp only; omega) rfl
      · intro _ _; rfl
    | succ r ih =>
      intro hrle f w acc0 st0 hst0 hx0 hx2_0 hnext0 hinv0 hsz0 hw0 hi1 ht2 hr
      set bIdx : Nat := 4 - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst0]; ps_at hsub, 12) (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hsub, 13) (by omega)
        (by dsimp only; rw [hi1]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hr1
      dsimp only at hr2
      obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hr2
      dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_splitByte (by ps_at hsub, 15) hr3
      dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_storeA0_abs (by ps_at hsub, 16) (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      obtain ⟨f6, hf6, hr6⟩ := elim_copyReg (by ps_at hsub, 17) (by ps_at hsub, 18) (Or.inr (Or.inr rfl)) hr5
      rw [fsmRegSel_a1] at hr6; dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_storeA0_abs (by ps_at hsub, 19) (gl_lt_order_of_le_65536 (by decide)) hr6
      dsimp only at hr7
      obtain ⟨_, f8, hf8, hr8⟩ := elim_storeImm_abs (by ps_at hsub, 20) (gl_lt_order_of_le_65536 (by decide)) hr7
      dsimp only at hr8
      have ht2_n : (st0.mem H4MemLayout.subT2).c0.toNat = w / 256 ^ bIdx := by
        rw [ht2, gl_toNat_ofNat_lt (by have := Nat.div_le_self w (256 ^ bIdx); unfold Goldilocks.order; omega)]
      have hbyteEq : ((w / 256 ^ bIdx) % 256).toUInt8 = (u32LEBytes w).get! bIdx :=
        (u32LEBytes_get! w (by omega)).symm
      have hbyteNat : ((u32LEBytes w).get! bIdx).toNat = (w / 256 ^ bIdx) % 256 := by
        rw [← hbyteEq]; change ((w / 256 ^ bIdx) % 256) % 256 = _; exact Nat.mod_mod _ _
      obtain ⟨f9, s9, hf9, hstep9, hst9, hinv9, hnext9, hkept9, hr9⟩ :=
        sub_b2PushByte_spec (b := (u32LEBytes w).get! bIdx) hpushB hpushU hfl hpackU hpackW rfl
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hx0])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hx2_0])
          (b2NextHOk_preserved hnext0 (by dsimp only; omega)
            (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
          (b2StreamInv_mem_congr hinv0 fun a ha => by
            dsimp only
            rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))])
          (by rw [ByteArray.size_append, ByteArray.size_extract, u32LEBytes_size]; omega)
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq, ht2_n,
                show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, hbyteNat])
          (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsB hpcsP hpcsF hpcsW hr8
      rw [byteArray_push_slice_step (by rw [u32LEBytes_size]; omega), show bIdx + 1 = 4 - r by omega] at hinv9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_incMem
        (by rw [hst9]; ps_at hsub, 21) (by rw [hst9]; ps_at hsub, 22)
        (gl_lt_order_of_le_65536 (by decide)) hr9
      have hkeep : ∀ a, B2StrUnchanged a → a ≠ H4MemLayout.raL1 → a ≠ H4MemLayout.raL2 →
          a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.subI1 → a ≠ H4MemLayout.subT0 →
          a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
          memWrite s9.mem H4MemLayout.subI1 (GoldilocksExt5.embed ((s9.mem H4MemLayout.subI1).c0.add Goldilocks.one)) a =
          st0.mem a := by
        intro a h1 h2 h3 h4 h5 h6 h7 h8
        rw [mw_ne h5, hkept9 a ⟨h1, h3, h4, h6⟩]; dsimp only; rw [mw_ne h2, mw_ne h8, mw_ne h7]
      have hi1_9 : (s9.mem H4MemLayout.subI1).c0 = Goldilocks.ofNat bIdx := by
        rw [hkept9 _ ⟨b2StrUnchanged_488_599 (by decide) (by decide), by decide, by decide, by decide⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hi1]
      have ht2_9 : (s9.mem H4MemLayout.subT2).c0 = Goldilocks.ofNat (w / 256 ^ (4 - r)) := by
        rw [hkept9 _ ⟨b2StrUnchanged_488_599 (by decide) (by decide), by decide, by decide, by decide⟩]
        dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
        rw [ht2_n, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero,
          Nat.div_div_eq_div_mul, ← Nat.pow_succ, show bIdx.succ = 4 - r by omega]
      obtain ⟨fF, sF, hfF, hstepF, hstF, hinvF, hnextF, hkeptF, hrF⟩ :=
        ih (by omega) rfl
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx0])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx2_0])
          (b2NextHOk_preserved hnext9 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
          (b2StreamInv_mem_congr hinv9 fun a ha => by
            dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))])
          hsz0 hw0
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [hi1_9, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, show bIdx + 1 = 4 - r by omega])
          (by dsimp only; rw [mw_ne (by decide), ht2_9]) hr10
      refine ⟨fF, sF, by omega, by dsimp only at hstep9 hstepF; omega, hstF, hinvF, hnextF, ?_, hrF⟩
      intro a ha
      rw [hkeptF a ha]; dsimp only
      exact hkeep a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2
  -- Outer word loop (`subI0 = 0 .. bs.size / 4`):
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  set nW : Nat := bs.size / 4
  have houter : ∀ (rem : Nat) (hrem : rem ≤ nW) {f : Nat} {st0 : FsmState},
      st0.st = pcs.b2PushU32B + 1 →
      st0.mem H4MemLayout.constExtX = constExtXVal →
      st0.mem H4MemLayout.constExtX2 = constExtX2Val →
      B2NextHOk st0 →
      B2StreamInv tape domId (acc ++ bs.extract 0 (4 * (nW - rem))) st0 →
      st0.mem H4MemLayout.subI0 = GoldilocksExt5.embed (Goldilocks.ofNat (nW - rem)) →
      (st0.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat src →
      st0.mem H4MemLayout.arg1 = GoldilocksExt5.embed (Goldilocks.ofNat nW) →
      MemHasU32Bytes st0.mem src bs →
      (st0.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = retSt ∧
        B2StreamInv tape domId (acc ++ bs) s' ∧
        B2NextHOk s' ∧
        MemKept st0.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧
          a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.subI0 ∧
          a ≠ H4MemLayout.subI1 ∧ a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧
          a ≠ H4MemLayout.subT2) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ f st0 hst0 _ _ hnext0 hinv0 hi0 _ harg1' hbs0 hra0 hr
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst0]; ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at hsub, 3) hr2
      dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at hsub, 4) (by omega)
        (by dsimp only; rw [harg1', hi0, Nat.sub_zero]; exact (gl_sub_eq_zero_iff _ _).mpr rfl) hr3
      dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_ret (by ps_at hsub, 25) (by ps_at hsub, 26)
        (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      rw [Nat.sub_zero, show 4 * nW = bs.size by have := hbs0.1; omega, byteArray_extract_full] at hinv0
      refine ⟨f5, _, by omega, ?_, ?_, ?_, ?_, ?_, hr5⟩
      · dsimp only; omega
      · dsimp only; rw [hra0, gl_toNat_ofNat_lt hret]
      · exact b2StreamInv_mem_congr hinv0 (fun _ _ => rfl)
      · exact b2NextHOk_preserved hnext0 (by dsimp only; omega) rfl
      · intro _ _; rfl
    | succ r ih =>
      intro hrle f st0 hst0 hx0 hx2_0 hnext0 hinv0 hi0 harg0' harg1' hbs0 hra0 hr
      set k0 : Nat := nW - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst0]; ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at hsub, 3) hr2
      dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at hsub, 4) (by omega)
        (by dsimp only; rw [harg1', hi0]
            intro heq
            have hEq := (gl_sub_eq_zero_iff _ _).mp heq
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega)
              (by omega) hEq) hr3
      dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      obtain ⟨f6, hf6, hr6⟩ := elim_movA1 (by ps_at hsub, 6) hr5
      dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr6
      dsimp only at hr7
      obtain ⟨f8, hf8, hr8⟩ := elim_regLin_a1 (by ps_at hsub, 8) hr7
      dsimp only at hr8
      have haddr : 0 + (((st0.mem H4MemLayout.subI0).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.arg0).c0)).toNat = src + k0 := by
        rw [hi0, harg0']; dsimp only [GoldilocksExt5.embed]
        rw [gl_regLin_add, Nat.zero_add, gl_toNat_ofNat_lt (by omega)]; omega
      obtain ⟨_, f9, hf9, hr9⟩ := elim_loadA0_idx (by ps_at hsub, 9) (by rw [haddr]; omega) hr8
      dsimp only at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_storeA0_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr9
      dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_storeImm_abs (by ps_at hsub, 11) (gl_lt_order_of_le_65536 (by decide)) hr10
      dsimp only at hr11
      set w0 : Nat := readU32LEAt bs k0
      have hw0_lt : w0 < 2 ^ 32 := by
        dsimp only [w0]; rw [readU32LEAt_eq_u32PrefixAt (by have := hbs0.1; omega)]
        exact u32PrefixAt_lt _ _ 4 (le_refl _)
      have h0ext : acc ++ bs.extract 0 (4 * k0) ++ (u32LEBytes w0).extract 0 (4 - 4) =
          acc ++ bs.extract 0 (4 * k0) := by
        rw [Nat.sub_self]
        have he : (u32LEBytes w0).extract 0 0 = ByteArray.empty := by
          apply ByteArray.ext; apply Array.ext
          · change ((u32LEBytes w0).extract 0 0).size = 0; rw [ByteArray.size_extract]; omega
          · intro i hi; exfalso; change i < ((u32LEBytes w0).extract 0 0).size at hi; rw [ByteArray.size_extract] at hi; omega
        rw [he, byteArray_append_empty]
      obtain ⟨f12, s12, hf12, hstep12, hst12, hinv12, hnext12, hkept12, hr12⟩ :=
        hinner 4 (le_refl _) (w := w0) (acc0 := acc ++ bs.extract 0 (4 * k0)) rfl
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx0])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx2_0])
          (b2NextHOk_preserved hnext0 (by dsimp only; omega)
            (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
          (by rw [h0ext]; exact b2StreamInv_mem_congr hinv0 (fun a ha => by
            dsimp only
            rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))]))
          (by rw [ByteArray.size_append, ByteArray.size_extract]; have := hbs0.1; omega)
          hw0_lt
          (by dsimp only; rw [mw_eq]; rfl)
          (by dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [haddr, hbs0.2 k0 (by omega)]; dsimp only [GoldilocksExt5.embed]
              rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, Nat.pow_zero, Nat.div_one])
          hr11
      rw [byteArray_append_u32_step (by have := hbs0.1; omega), show k0 + 1 = nW - r by omega] at hinv12
      obtain ⟨_, f13, hf13, hr13⟩ := elim_incMem
        (by rw [hst12]; ps_at hsub, 23) (by rw [hst12]; ps_at hsub, 24)
        (gl_lt_order_of_le_65536 (by decide)) hr12
      have hkeep : ∀ a, B2StrUnchanged a → a ≠ H4MemLayout.raL1 → a ≠ H4MemLayout.raL2 →
          a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI1 →
          a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
          memWrite s12.mem H4MemLayout.subI0 (GoldilocksExt5.embed ((s12.mem H4MemLayout.subI0).c0.add Goldilocks.one)) a =
          st0.mem a := by
        intro a h1 h2 h3 h4 h5 h6 h7 h8 h9
        rw [mw_ne h5, hkept12 a ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩]; dsimp only; rw [mw_ne h6, mw_ne h9]
      have hsubI0_12 : (s12.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat k0 := by
        rw [hkept12 _ ⟨b2StrUnchanged_488_599 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hi0]; rfl
      obtain ⟨fF, sF, hfF, hstepF, hstF, hinvF, hnextF, hkeptF, hrF⟩ :=
        ih (by omega) rfl
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx0])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx2_0])
          (b2NextHOk_preserved hnext12 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
          (b2StreamInv_mem_congr hinv12 fun a ha => by
            dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))])
          (by dsimp only; rw [mw_eq, hsubI0_12, show Goldilocks.one = Goldilocks.ofNat 1 from rfl,
                gl_ofNat_add, show k0 + 1 = nW - r by omega])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), harg0'])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), harg1'])
          ⟨hbs0.1, fun k hk => by
            have hd := hdisj k hk
            dsimp only; rw [hkeep _ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2, hbs0.2 k hk]⟩
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hra0])
          hr13
      refine ⟨fF, sF, by omega, by dsimp only at hstep12 hstepF; omega, hstF, hinvF, hnextF, ?_, hrF⟩
      intro a ha
      rw [hkeptF a ha]; dsimp only
      exact hkeep a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2
  have hzeroSlice : acc ++ bs.extract 0 (4 * (nW - nW)) = acc := by
    rw [Nat.sub_self, Nat.mul_zero]
    have h0 : bs.extract 0 0 = ByteArray.empty := by
      apply ByteArray.ext; apply Array.ext
      · change (bs.extract 0 0).size = 0; rw [ByteArray.size_extract]; omega
      · intro i hi; exfalso; change i < (bs.extract 0 0).size at hi; rw [ByteArray.size_extract] at hi; omega
    rw [h0, byteArray_append_empty]
  obtain ⟨f', s', hf', hstep', hst', hinv', hnext', hkept', hr'⟩ :=
    houter nW (le_refl _) rfl
      (by dsimp only; rw [mw_ne (by decide), hx])
      (by dsimp only; rw [mw_ne (by decide), hx2])
      (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
      (by rw [hzeroSlice]; exact b2StreamInv_mem_congr hinv (fun a ha => by
        dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))]))
      (by dsimp only; rw [mw_eq, Nat.sub_self])
      (by dsimp only; rw [mw_ne (by decide), harg0])
      (by dsimp only; rw [mw_ne (by decide), harg1])
      ⟨hbs.1, fun k hk => by dsimp only; rw [mw_ne (hdisj k hk).2.2.2.2.1, hbs.2 k hk]⟩
      (by dsimp only; rw [mw_ne (by decide), hra]) hr0
  refine ⟨f', s', by omega, by dsimp only at hstep'; omega, hst', hinv', hnext', ?_, hr'⟩
  intro a ha; rw [hkept' a ha]; dsimp only; rw [mw_ne ha.2.2.2.2.1]

/-- `sub_b2_push_u32_slice`: streams `MemHasU32Bytes s.mem src bs` directly into an aligned
(`remB = 0`) `B2StreamInv` via `b2PushU32`, preserving `remB = 0` and returning via `raL0`. -/
theorem sub_b2PushU32S_spec {pcs : SubPc} {fuel retSt domId src : Nat} {acc bs : ByteArray}
    {s : FsmState}
    (hsub : PhaseSlice table pcs.b2PushU32S (emitSubB2PushU32S pcs))
    (hpushU : PhaseSlice table pcs.b2PushU32 (emitSubB2PushU32 pcs))
    (hfl : PhaseSlice table pcs.b2FlushBlk (emitSubB2FlushBlk pcs))
    (hpackU : PhaseSlice table pcs.b2PackU32 (emitSubB2PackU32 pcs))
    (hpackW : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hst : s.st = pcs.b2PushU32S)
    (hx : s.mem H4MemLayout.constExtX = constExtXVal)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hinv : ∃ q wCnt, (q = 0 ∨ wCnt > 0) ∧ B2StreamRaw tape domId acc q wCnt 0 s)
    (hsz : acc.size + bs.size < 2 ^ 32)
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat src)
    (harg1 : s.mem H4MemLayout.arg1 = GoldilocksExt5.embed (Goldilocks.ofNat (bs.size / 4)))
    (hsrc_lt : src + bs.size / 4 < Goldilocks.order)
    (hbs : MemHasU32Bytes s.mem src bs)
    (hdisj : ∀ k < bs.size / 4, B2StrUnchanged (src + k) ∧ src + k ≠ H4MemLayout.raL1 ∧
      src + k ≠ H4MemLayout.raL2 ∧ src + k ≠ H4MemLayout.tmpSt ∧
      src + k ≠ H4MemLayout.subI0 ∧ src + k ≠ H4MemLayout.subT0)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcsUS : pcs.b2PushU32S + 16 < Goldilocks.order)
    (hpcsP : pcs.b2PushU32 + 9 < Goldilocks.order)
    (hpcsF : pcs.b2FlushBlk + 23 < Goldilocks.order)
    (hpcsW : pcs.b2PackW16 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (∃ q' wCnt', (q' = 0 ∨ wCnt' > 0) ∧ B2StreamRaw tape domId (acc ++ bs) q' wCnt' 0 s') ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.subI0 ∧
        a ≠ H4MemLayout.subT0) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  set nW : Nat := bs.size / 4
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ nW) {f : Nat} {st0 : FsmState},
      st0.st = pcs.b2PushU32S + 1 →
      st0.mem H4MemLayout.constExtX = constExtXVal →
      st0.mem H4MemLayout.constExtX2 = constExtX2Val →
      B2NextHOk st0 →
      (∃ q0 wCnt0, (q0 = 0 ∨ wCnt0 > 0) ∧ B2StreamRaw tape domId (acc ++ bs.extract 0 (4 * (nW - rem))) q0 wCnt0 0 st0) →
      st0.mem H4MemLayout.subI0 = GoldilocksExt5.embed (Goldilocks.ofNat (nW - rem)) →
      (st0.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat src →
      st0.mem H4MemLayout.arg1 = GoldilocksExt5.embed (Goldilocks.ofNat nW) →
      MemHasU32Bytes st0.mem src bs →
      (st0.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = retSt ∧
        (∃ q' wCnt', (q' = 0 ∨ wCnt' > 0) ∧ B2StreamRaw tape domId (acc ++ bs) q' wCnt' 0 s') ∧
        B2NextHOk s' ∧
        MemKept st0.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧
          a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.subI0 ∧
          a ≠ H4MemLayout.subT0) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ f st0 hst0 _ _ hnext0 hinv0 hi0 _ harg1' hbs0 hra0 hr
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst0]; ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at hsub, 3) hr2
      dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at hsub, 4) (by omega)
        (by dsimp only; rw [harg1', hi0, Nat.sub_zero]; exact (gl_sub_eq_zero_iff _ _).mpr rfl) hr3
      dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_ret (by ps_at hsub, 14) (by ps_at hsub, 15)
        (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      rw [Nat.sub_zero, show 4 * nW = bs.size by have := hbs0.1; omega, byteArray_extract_full] at hinv0
      refine ⟨f5, _, by omega, ?_, ?_, ?_, ?_, ?_, hr5⟩
      · dsimp only; omega
      · dsimp only; rw [hra0, gl_toNat_ofNat_lt hret]
      · rcases hinv0 with ⟨q0, wCnt0, hne0, hraw0⟩
        exact ⟨q0, wCnt0, hne0, b2StreamRaw_mem_congr hraw0 (fun _ _ => rfl)⟩
      · exact b2NextHOk_preserved hnext0 (by dsimp only; omega) rfl
      · intro _ _; rfl
    | succ r ih =>
      intro hrle f st0 hst0 hx0 hx2_0 hnext0 hinv0 hi0 harg0' harg1' hbs0 hra0 hr
      rcases hinv0 with ⟨q0, wCnt0, _, hraw0⟩
      set k0 : Nat := nW - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst0]; ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at hsub, 3) hr2
      dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at hsub, 4) (by omega)
        (by dsimp only; rw [harg1', hi0]
            intro heq
            have hEq := (gl_sub_eq_zero_iff _ _).mp heq
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega)
              (by omega) hEq) hr3
      dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      obtain ⟨f6, hf6, hr6⟩ := elim_movA1 (by ps_at hsub, 6) hr5
      dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr6
      dsimp only at hr7
      obtain ⟨f8, hf8, hr8⟩ := elim_regLin_a1 (by ps_at hsub, 8) hr7
      dsimp only at hr8
      have haddr : 0 + (((st0.mem H4MemLayout.subI0).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.arg0).c0)).toNat = src + k0 := by
        rw [hi0, harg0']; dsimp only [GoldilocksExt5.embed]
        rw [gl_regLin_add, Nat.zero_add, gl_toNat_ofNat_lt (by omega)]; omega
      obtain ⟨_, f9, hf9, hr9⟩ := elim_loadE_idx (by ps_at hsub, 9) (by rw [haddr]; omega) hr8
      dsimp only at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_storeE_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr9
      dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_storeImm_abs (by ps_at hsub, 11) (gl_lt_order_of_le_65536 (by decide)) hr10
      dsimp only at hr11
      set w0 : Nat := readU32LEAt bs k0
      have hw0_lt : w0 < 2 ^ 32 := by
        dsimp only [w0]; rw [readU32LEAt_eq_u32PrefixAt (by have := hbs0.1; omega)]
        exact u32PrefixAt_lt _ _ 4 (le_refl _)
      obtain ⟨f12, s12, hf12, hstep12, hst12, ⟨q12, wCnt12, hwPos12, hraw12⟩, hnext12, hkept12, hr12⟩ :=
        sub_b2PushU32_spec (w := w0) hpushU hfl hpackU hpackW rfl
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx0])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx2_0])
          (b2NextHOk_preserved hnext0 (by dsimp only; omega)
            (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
          (b2StreamRaw_mem_congr hraw0 fun a ha => by
            dsimp only
            rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))])
          (by rw [ByteArray.size_append, ByteArray.size_extract]; have := hbs0.1; omega)
          hw0_lt
          (by dsimp only; rw [mw_ne (by decide), mw_eq, haddr, hbs0.2 k0 (by omega)])
          (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsP hpcsF hpcsW hr11
      rw [byteArray_append_u32_step (by have := hbs0.1; omega), show k0 + 1 = nW - r by omega] at hraw12
      obtain ⟨_, f13, hf13, hr13⟩ := elim_incMem
        (by rw [hst12]; ps_at hsub, 12) (by rw [hst12]; ps_at hsub, 13)
        (gl_lt_order_of_le_65536 (by decide)) hr12
      have hkeep : ∀ a, B2StrUnchanged a → a ≠ H4MemLayout.raL1 → a ≠ H4MemLayout.raL2 →
          a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subT0 →
          memWrite s12.mem H4MemLayout.subI0 (GoldilocksExt5.embed ((s12.mem H4MemLayout.subI0).c0.add Goldilocks.one)) a =
          st0.mem a := by
        intro a h1 h2 h3 h4 h5 h6
        rw [mw_ne h5, hkept12 a ⟨h1, h3, h4⟩]; dsimp only; rw [mw_ne h2, mw_ne h6]
      have hsubI0_12 : (s12.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat k0 := by
        rw [hkept12 _ ⟨b2StrUnchanged_488_599 (by decide) (by decide), by decide, by decide⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hi0]; rfl
      obtain ⟨fF, sF, hfF, hstepF, hstF, hinvF, hnextF, hkeptF, hrF⟩ :=
        ih (by omega) rfl
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide), hx0])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide), hx2_0])
          (b2NextHOk_preserved hnext12 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
          ⟨q12, wCnt12, Or.inr hwPos12, b2StreamRaw_mem_congr hraw12 fun a ha => by
            dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))]⟩
          (by dsimp only; rw [mw_eq, hsubI0_12, show Goldilocks.one = Goldilocks.ofNat 1 from rfl,
                gl_ofNat_add, show k0 + 1 = nW - r by omega])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide), harg0'])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide), harg1'])
          ⟨hbs0.1, fun k hk => by
            have hd := hdisj k hk
            dsimp only; rw [hkeep _ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2, hbs0.2 k hk]⟩
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide), hra0])
          hr13
      refine ⟨fF, sF, by omega, by dsimp only at hstep12 hstepF; omega, hstF, hinvF, hnextF, ?_, hrF⟩
      intro a ha
      rw [hkeptF a ha]; dsimp only
      exact hkeep a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2
  rcases hinv with ⟨qInit, wCntInit, hneInit, hrawInit⟩
  have hzeroSlice : acc ++ bs.extract 0 (4 * (nW - nW)) = acc := by
    rw [Nat.sub_self, Nat.mul_zero]
    have h0 : bs.extract 0 0 = ByteArray.empty := by
      apply ByteArray.ext; apply Array.ext
      · change (bs.extract 0 0).size = 0; rw [ByteArray.size_extract]; omega
      · intro i hi; exfalso; change i < (bs.extract 0 0).size at hi; rw [ByteArray.size_extract] at hi; omega
    rw [h0, byteArray_append_empty]
  obtain ⟨f', s', hf', hstep', hst', hinv', hnext', hkept', hr'⟩ :=
    hloop nW (le_refl _) rfl
      (by dsimp only; rw [mw_ne (by decide), hx])
      (by dsimp only; rw [mw_ne (by decide), hx2])
      (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
      ⟨qInit, wCntInit, hneInit, by rw [hzeroSlice]; exact b2StreamRaw_mem_congr hrawInit (fun a ha => by
        dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))])⟩
      (by dsimp only; rw [mw_eq, Nat.sub_self])
      (by dsimp only; rw [mw_ne (by decide), harg0])
      (by dsimp only; rw [mw_ne (by decide), harg1])
      ⟨hbs.1, fun k hk => by dsimp only; rw [mw_ne (hdisj k hk).2.2.2.2.1, hbs.2 k hk]⟩
      (by dsimp only; rw [mw_ne (by decide), hra]) hr0
  refine ⟨f', s', by omega, by dsimp only at hstep'; omega, hst', hinv', hnext', ?_, hr'⟩
  intro a ha; rw [hkept' a ha]; dsimp only; rw [mw_ne ha.2.2.2.2.1]

/-- `sub_b2_push_ext5_u32`: streams `xs : Array GoldilocksExt5` (`MemHasExt5Array s.mem src xs`)
into an aligned (`remB = 0`) `B2StreamInv`, advancing `acc → xs.foldl (fun buf x => x.pushBytes buf) acc`. -/
theorem sub_b2PushExt5_spec {pcs : SubPc} {fuel retSt domId src : Nat}
    {acc : ByteArray} {xs : Array GoldilocksExt5} {s : FsmState}
    (hsub : PhaseSlice table pcs.b2PushExt5 (emitSubB2PushExt5 pcs))
    (hpushU : PhaseSlice table pcs.b2PushU32 (emitSubB2PushU32 pcs))
    (hfl : PhaseSlice table pcs.b2FlushBlk (emitSubB2FlushBlk pcs))
    (hpackU : PhaseSlice table pcs.b2PackU32 (emitSubB2PackU32 pcs))
    (hpackW : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hst : s.st = pcs.b2PushExt5)
    (hx : s.mem H4MemLayout.constExtX = constExtXVal)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hinv : ∃ q wCnt, (q = 0 ∨ wCnt > 0) ∧ B2StreamRaw tape domId acc q wCnt 0 s)
    (hsz : acc.size + 40 * xs.size < 2 ^ 32)
    (harg0 : (s.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat src)
    (harg1 : s.mem H4MemLayout.arg1 = GoldilocksExt5.embed (Goldilocks.ofNat xs.size))
    (hsrc_lt : src + xs.size < Goldilocks.order)
    (hxs : MemHasExt5Array s.mem src xs)
    (hdisj : ∀ k < xs.size, B2StrUnchanged (src + k) ∧ src + k ≠ H4MemLayout.raL1 ∧
      src + k ≠ H4MemLayout.raL2 ∧ src + k ≠ H4MemLayout.tmpSt ∧
      src + k ≠ H4MemLayout.subI0 ∧ src + k ≠ H4MemLayout.subI1 ∧
      src + k ≠ H4MemLayout.subT0 ∧ src + k ≠ H4MemLayout.subT1 ∧ src + k ≠ H4MemLayout.subT2)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcsE : pcs.b2PushExt5 + 32 < Goldilocks.order)
    (hpcsP : pcs.b2PushU32 + 9 < Goldilocks.order)
    (hpcsF : pcs.b2FlushBlk + 23 < Goldilocks.order)
    (hpcsW : pcs.b2PackW16 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (∃ q' wCnt', (q' = 0 ∨ wCnt' > 0) ∧
        B2StreamRaw tape domId (xs.foldl (fun buf x => x.pushBytes buf) acc) q' wCnt' 0 s') ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.subI0 ∧
        a ≠ H4MemLayout.subI1 ∧ a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧
        a ≠ H4MemLayout.subT2) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  -- Inner 5-limb loop (`b + 12 .. b + 27`): pushes `v.c0, ..., v.c4` as 10 `u32` words.
  let pushLimbs (acc0 : ByteArray) (v : GoldilocksExt5) : Nat → ByteArray
    | 0 => acc0
    | 1 => v.c0.pushBytes acc0
    | 2 => v.c1.pushBytes (v.c0.pushBytes acc0)
    | 3 => v.c2.pushBytes (v.c1.pushBytes (v.c0.pushBytes acc0))
    | 4 => v.c3.pushBytes (v.c2.pushBytes (v.c1.pushBytes (v.c0.pushBytes acc0)))
    | _ => v.c4.pushBytes (v.c3.pushBytes (v.c2.pushBytes (v.c1.pushBytes (v.c0.pushBytes acc0))))
  have hinner : ∀ (rem : Nat) (hrem : rem ≤ 5) {f : Nat} {acc0 : ByteArray} {v : GoldilocksExt5} {st0 : FsmState},
      st0.st = pcs.b2PushExt5 + 12 →
      st0.mem H4MemLayout.constExtX = constExtXVal →
      st0.mem H4MemLayout.constExtX2 = constExtX2Val →
      B2NextHOk st0 →
      (∃ q0 wCnt0, (q0 = 0 ∨ wCnt0 > 0) ∧ B2StreamRaw tape domId acc0 q0 wCnt0 0 st0) →
      acc0.size + 8 * rem < 2 ^ 32 →
      (st0.mem H4MemLayout.subI1).c0 = Goldilocks.ofNat (5 - rem) →
      st0.mem H4MemLayout.subT2 = v →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = pcs.b2PushExt5 + 28 ∧
        (∃ q' wCnt', (q' = 0 ∨ wCnt' > 0) ∧ B2StreamRaw tape domId (pushLimbs acc0 v rem) q' wCnt' 0 s') ∧
        B2NextHOk s' ∧
        MemKept st0.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧
          a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.subI1 ∧
          a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ f acc0 v st0 hst0 _ _ hnext0 hinv0 _ hi1 _ hr
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst0]; ps_at hsub, 12) (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at hsub, 13) (by omega) hi1 hr1
      dsimp only at hr2
      refine ⟨f2, _, by omega, ?_, rfl, ?_, ?_, ?_, hr2⟩
      · dsimp only; omega
      · rcases hinv0 with ⟨q0, wCnt0, hne0, hraw0⟩
        exact ⟨q0, wCnt0, hne0, b2StreamRaw_mem_congr hraw0 (fun _ _ => rfl)⟩
      · exact b2NextHOk_preserved hnext0 (by dsimp only; omega) rfl
      · intro _ _; rfl
    | succ r ih =>
      intro hrle f acc0 v st0 hst0 hx0 hx2_0 hnext0 hinv0 hsz0 hi1 ht2 hr
      rcases hinv0 with ⟨q0, wCnt0, _, hraw0⟩
      set lIdx : Nat := 5 - (r + 1)
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst0]; ps_at hsub, 12) (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hsub, 13) (by omega)
        (by dsimp only; rw [hi1]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hr1
      dsimp only at hr2
      obtain ⟨_, f3, hf3, hr3⟩ := elim_loadE_abs (by ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hr2
      dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_eRotate (by ps_at hsub, 15) hr3
      dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_storeE_abs (by ps_at hsub, 16) (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      obtain ⟨f6, hf6, hr6⟩ := elim_splitU32 (by ps_at hsub, 17) hr5
      dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_storeA0_abs (by ps_at hsub, 18) (gl_lt_order_of_le_65536 (by decide)) hr6
      dsimp only at hr7
      obtain ⟨f8, hf8, hr8⟩ := elim_copyReg (by ps_at hsub, 19) (by ps_at hsub, 20) (Or.inr (Or.inr rfl)) hr7
      rw [fsmRegSel_a1] at hr8; dsimp only at hr8
      obtain ⟨_, f9, hf9, hr9⟩ := elim_storeA0_abs (by ps_at hsub, 21) (gl_lt_order_of_le_65536 (by decide)) hr8
      dsimp only at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_storeImm_abs (by ps_at hsub, 22) (gl_lt_order_of_le_65536 (by decide)) hr9
      dsimp only at hr10
      have hvLo_lt : v.c0.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have hvHi_lt : v.c0.toNat / 2 ^ 32 < 2 ^ 32 := by
        have := Goldilocks.toNat_lt_order v.c0; unfold Goldilocks.order at this; omega
      obtain ⟨f11, s11, hf11, hstep11, hst11, ⟨q11, wCnt11, _, hraw11⟩, hnext11, hkept11, hr11⟩ :=
        sub_b2PushU32_spec (w := v.c0.toNat % 2 ^ 32) hpushU hfl hpackU hpackW rfl
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hx0])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hx2_0])
          (b2NextHOk_preserved hnext0 (by dsimp only; omega)
            (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)]))
          (b2StreamRaw_mem_congr hraw0 fun a ha => by
            dsimp only
            rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))])
          (by omega) hvLo_lt
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq, ht2,
                show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
          (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsP hpcsF hpcsW hr10
      obtain ⟨_, f12, hf12, hr12⟩ := elim_loadE_abs (by rw [hst11]; ps_at hsub, 23) (gl_lt_order_of_le_65536 (by decide)) hr11
      obtain ⟨_, f13, hf13, hr13⟩ := elim_storeE_abs (by ps_at hsub, 24) (gl_lt_order_of_le_65536 (by decide)) hr12
      dsimp only at hr13
      obtain ⟨_, f14, hf14, hr14⟩ := elim_storeImm_abs (by ps_at hsub, 25) (gl_lt_order_of_le_65536 (by decide)) hr13
      dsimp only at hr14
      have hsubT1_11 : s11.mem H4MemLayout.subT1 = GoldilocksExt5.embed (Goldilocks.ofNat (v.c0.toNat / 2 ^ 32)) := by
        rw [hkept11 _ ⟨b2StrUnchanged_488_599 (by decide) (by decide), by decide, by decide⟩]
        dsimp only; rw [mw_ne (by decide), mw_eq, ht2, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
      obtain ⟨f15, s15, hf15, hstep15, hst15, ⟨q15, wCnt15, hwPos15, hraw15⟩, hnext15, hkept15, hr15⟩ :=
        sub_b2PushU32_spec (w := v.c0.toNat / 2 ^ 32) hpushU hfl hpackU hpackW rfl
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide),
                hkept11 _ ⟨b2StrUnchanged_lt_378 (by decide), by decide, by decide⟩]; dsimp only
              rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hx0])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide),
                hkept11 _ ⟨b2StrUnchanged_lt_378 (by decide), by decide, by decide⟩]; dsimp only
              rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hx2_0])
          (b2NextHOk_preserved hnext11 (by dsimp only; omega)
            (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
          (b2StreamRaw_mem_congr hraw11 fun a ha => by
            dsimp only
            rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))])
          (by rw [ByteArray.size_append, u32LEBytes_size]; omega) hvHi_lt
          (by dsimp only; rw [mw_ne (by decide), mw_eq, hsubT1_11])
          (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsP hpcsF hpcsW hr14
      rw [← pushBytes_base_eq_append_u32Pair] at hraw15
      obtain ⟨_, f16, hf16, hr16⟩ := elim_incMem
        (by rw [hst15]; ps_at hsub, 26) (by rw [hst15]; ps_at hsub, 27)
        (gl_lt_order_of_le_65536 (by decide)) hr15
      have hkeep : ∀ a, B2StrUnchanged a → a ≠ H4MemLayout.raL1 → a ≠ H4MemLayout.raL2 →
          a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.subI1 → a ≠ H4MemLayout.subT0 →
          a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
          memWrite s15.mem H4MemLayout.subI1 (GoldilocksExt5.embed ((s15.mem H4MemLayout.subI1).c0.add Goldilocks.one)) a =
          st0.mem a := by
        intro a h1 h2 h3 h4 h5 h6 h7 h8
        rw [mw_ne h5, hkept15 a ⟨h1, h3, h4⟩]; dsimp only
        rw [mw_ne h2, mw_ne h6, hkept11 a ⟨h1, h3, h4⟩]; dsimp only
        rw [mw_ne h2, mw_ne h7, mw_ne h6, mw_ne h8]
      have hi1_15 : (s15.mem H4MemLayout.subI1).c0 = Goldilocks.ofNat lIdx := by
        rw [hkept15 _ ⟨b2StrUnchanged_488_599 (by decide) (by decide), by decide, by decide⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide),
          hkept11 _ ⟨b2StrUnchanged_488_599 (by decide) (by decide), by decide, by decide⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hi1]
      set v' : GoldilocksExt5 := ⟨v.c1, v.c2, v.c3, v.c4, (st0.mem H4MemLayout.subI1).c0⟩
      have ht2_15 : s15.mem H4MemLayout.subT2 = v' := by
        rw [hkept15 _ ⟨b2StrUnchanged_488_599 (by decide) (by decide), by decide, by decide⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide),
          hkept11 _ ⟨b2StrUnchanged_488_599 (by decide) (by decide), by decide, by decide⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq, ht2]
      obtain ⟨fF, sF, hfF, hstepF, hstF, hinvF, hnextF, hkeptF, hrF⟩ :=
        ih (by omega) (acc0 := v.c0.pushBytes acc0) (v := v') rfl
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx0])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx2_0])
          (b2NextHOk_preserved hnext15 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
          ⟨q15, wCnt15, Or.inr hwPos15, b2StreamRaw_mem_congr hraw15 fun a ha => by
            dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))]⟩
          (by rw [pushBytes_base_size]; omega)
          (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
              rw [hi1_15, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add, show lIdx + 1 = 5 - r by omega])
          (by dsimp only; rw [mw_ne (by decide), ht2_15]) hr16
      have houtEq : pushLimbs (v.c0.pushBytes acc0) v' r = pushLimbs acc0 v (r + 1) := by
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [houtEq] at hinvF
      refine ⟨fF, sF, by omega, by dsimp only at hstep11 hstep15 hstepF; omega, hstF, hinvF, hnextF, ?_, hrF⟩
      intro a ha
      rw [hkeptF a ha]; dsimp only
      exact hkeep a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2
  -- Outer `Ext5` loop (`subI0 = 0 .. xs.size`):
  obtain ⟨_, f0, hf0, hr0⟩ := elim_storeImm_abs (by rw [hst]; ps_at hsub, 0)
    (gl_lt_order_of_le_65536 (by decide)) hrun
  have houter : ∀ (rem : Nat) (hrem : rem ≤ xs.size) {f : Nat} {st0 : FsmState},
      st0.st = pcs.b2PushExt5 + 1 →
      st0.mem H4MemLayout.constExtX = constExtXVal →
      st0.mem H4MemLayout.constExtX2 = constExtX2Val →
      B2NextHOk st0 →
      (∃ q0 wCnt0, (q0 = 0 ∨ wCnt0 > 0) ∧
        B2StreamRaw tape domId (pushExt5Prefix xs acc (xs.size - rem)) q0 wCnt0 0 st0) →
      st0.mem H4MemLayout.subI0 = GoldilocksExt5.embed (Goldilocks.ofNat (xs.size - rem)) →
      (st0.mem H4MemLayout.arg0).c0 = Goldilocks.ofNat src →
      st0.mem H4MemLayout.arg1 = GoldilocksExt5.embed (Goldilocks.ofNat xs.size) →
      MemHasExt5Array st0.mem src xs →
      (st0.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
      runWhirVerFsmFuel table pubIo memSize tape f st0 = some true →
      ∃ f' s', f' < f ∧ st0.step < s'.step ∧ s'.st = retSt ∧
        (∃ q' wCnt', (q' = 0 ∨ wCnt' > 0) ∧
          B2StreamRaw tape domId (pushExt5Prefix xs acc xs.size) q' wCnt' 0 s') ∧
        B2NextHOk s' ∧
        MemKept st0.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL1 ∧
          a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.subI0 ∧
          a ≠ H4MemLayout.subI1 ∧ a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧
          a ≠ H4MemLayout.subT2) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ f st0 hst0 _ _ hnext0 hinv0 hi0 _ harg1' _ hra0 hr
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst0]; ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at hsub, 3) hr2
      dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at hsub, 4) (by omega)
        (by dsimp only; rw [harg1', hi0, Nat.sub_zero]; exact (gl_sub_eq_zero_iff _ _).mpr rfl) hr3
      dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_ret (by ps_at hsub, 30) (by ps_at hsub, 31)
        (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      rw [Nat.sub_zero] at hinv0
      refine ⟨f5, _, by omega, ?_, ?_, ?_, ?_, ?_, hr5⟩
      · dsimp only; omega
      · dsimp only; rw [hra0, gl_toNat_ofNat_lt hret]
      · rcases hinv0 with ⟨q0, wCnt0, hne0, hraw0⟩
        exact ⟨q0, wCnt0, hne0, b2StreamRaw_mem_congr hraw0 (fun _ _ => rfl)⟩
      · exact b2NextHOk_preserved hnext0 (by dsimp only; omega) rfl
      · intro _ _; rfl
    | succ r ih =>
      intro hrle f st0 hst0 hx0 hx2_0 hnext0 hinv0 hi0 harg0' harg1' hxs0 hra0 hr
      set k0 : Nat := xs.size - (r + 1)
      have hk0 : k0 < xs.size := by omega
      obtain ⟨_, f1, hf1, hr1⟩ := elim_loadE_abs (by rw [hst0]; ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr
      obtain ⟨_, f2, hf2, hr2⟩ := elim_subMem_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr1
      dsimp only at hr2
      obtain ⟨f3, hf3, hr3⟩ := elim_getE0 (by ps_at hsub, 3) hr2
      dsimp only at hr3
      obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at hsub, 4) (by omega)
        (by dsimp only; rw [harg1', hi0]
            intro heq
            have hEq := (gl_sub_eq_zero_iff _ _).mp heq
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by unfold Goldilocks.order; omega)
              (by omega) hEq) hr3
      dsimp only at hr4
      obtain ⟨_, f5, hf5, hr5⟩ := elim_loadA0_abs (by ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr4
      dsimp only at hr5
      obtain ⟨f6, hf6, hr6⟩ := elim_movA1 (by ps_at hsub, 6) hr5
      dsimp only at hr6
      obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr6
      dsimp only at hr7
      obtain ⟨f8, hf8, hr8⟩ := elim_regLin_a1 (by ps_at hsub, 8) hr7
      dsimp only at hr8
      have haddr : 0 + (((st0.mem H4MemLayout.subI0).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (st0.mem H4MemLayout.arg0).c0)).toNat = src + k0 := by
        rw [hi0, harg0']; dsimp only [GoldilocksExt5.embed]
        rw [gl_regLin_add, Nat.zero_add, gl_toNat_ofNat_lt (by omega)]; omega
      obtain ⟨_, f9, hf9, hr9⟩ := elim_loadE_idx (by ps_at hsub, 9) (by rw [haddr]; omega) hr8
      dsimp only at hr9
      obtain ⟨_, f10, hf10, hr10⟩ := elim_storeE_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr9
      dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_storeImm_abs (by ps_at hsub, 11) (gl_lt_order_of_le_65536 (by decide)) hr10
      dsimp only at hr11
      rcases hinv0 with ⟨q0, wCnt0, hne0, hraw0⟩
      obtain ⟨f12, s12, hf12, hstep12, hst12, hinv12, hnext12, hkept12, hr12⟩ :=
        hinner 5 (le_refl _) (acc0 := pushExt5Prefix xs acc k0) (v := xs[k0]'hk0) rfl
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx0])
          (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hx2_0])
          (b2NextHOk_preserved hnext0 (by dsimp only; omega)
            (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)]))
          ⟨q0, wCnt0, hne0, b2StreamRaw_mem_congr hraw0 fun a ha => by
            dsimp only
            rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide))),
              mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))]⟩
          (by rw [pushExt5Prefix_size xs acc k0 (by omega)]; omega)
          (by dsimp only; rw [mw_eq]; rfl)
          (by dsimp only; rw [mw_ne (by decide), mw_eq, haddr, hxs0 k0 hk0])
          hr11
      have hpushEq : pushLimbs (pushExt5Prefix xs acc k0) (xs[k0]'hk0) 5 =
          pushExt5Prefix xs acc (xs.size - r) := by
        rw [show xs.size - r = k0 + 1 by omega]
        simp only [pushExt5Prefix, hk0, ↓reduceDIte]
        rfl
      rw [hpushEq] at hinv12
      obtain ⟨_, f13, hf13, hr13⟩ := elim_incMem
        (by rw [hst12]; ps_at hsub, 28) (by rw [hst12]; ps_at hsub, 29)
        (gl_lt_order_of_le_65536 (by decide)) hr12
      have hkeep : ∀ a, B2StrUnchanged a → a ≠ H4MemLayout.raL1 → a ≠ H4MemLayout.raL2 →
          a ≠ H4MemLayout.tmpSt → a ≠ H4MemLayout.subI0 → a ≠ H4MemLayout.subI1 →
          a ≠ H4MemLayout.subT0 → a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 →
          memWrite s12.mem H4MemLayout.subI0 (GoldilocksExt5.embed ((s12.mem H4MemLayout.subI0).c0.add Goldilocks.one)) a =
          st0.mem a := by
        intro a h1 h2 h3 h4 h5 h6 h7 h8 h9
        rw [mw_ne h5, hkept12 a ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩]; dsimp only; rw [mw_ne h6, mw_ne h9]
      have hsubI0_12 : (s12.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat k0 := by
        rw [hkept12 _ ⟨b2StrUnchanged_488_599 (by decide) (by decide), by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hi0]; rfl
      rcases hinv12 with ⟨q12, wCnt12, hne12, hraw12⟩
      obtain ⟨fF, sF, hfF, hstepF, hstF, hinvF, hnextF, hkeptF, hrF⟩ :=
        ih (by omega) rfl
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx0])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx2_0])
          (b2NextHOk_preserved hnext12 (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
          ⟨q12, wCnt12, hne12, b2StreamRaw_mem_congr hraw12 fun a ha => by
            dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))]⟩
          (by dsimp only; rw [mw_eq, hsubI0_12, show Goldilocks.one = Goldilocks.ofNat 1 from rfl,
                gl_ofNat_add, show k0 + 1 = xs.size - r by omega])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), harg0'])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), harg1'])
          (fun k hk => by
            have hd := hdisj k hk
            dsimp only; rw [hkeep _ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2, hxs0 k hk])
          (by dsimp only; rw [hkeep _ (b2StrUnchanged_lt_378 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hra0])
          hr13
      refine ⟨fF, sF, by omega, by dsimp only at hstep12 hstepF; omega, hstF, hinvF, hnextF, ?_, hrF⟩
      intro a ha
      rw [hkeptF a ha]; dsimp only
      exact hkeep a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2
  rcases hinv with ⟨qInit, wCntInit, hneInit, hrawInit⟩
  obtain ⟨f', s', hf', hstep', hst', hinv', hnext', hkept', hr'⟩ :=
    houter xs.size (le_refl _) rfl
      (by dsimp only; rw [mw_ne (by decide), hx])
      (by dsimp only; rw [mw_ne (by decide), hx2])
      (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
      ⟨qInit, wCntInit, hneInit, by rw [Nat.sub_self]; exact b2StreamRaw_mem_congr hrawInit (fun a ha => by
        dsimp only; rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))])⟩
      (by dsimp only; rw [mw_eq, Nat.sub_self])
      (by dsimp only; rw [mw_ne (by decide), harg0])
      (by dsimp only; rw [mw_ne (by decide), harg1])
      (fun k hk => by dsimp only; rw [mw_ne (hdisj k hk).2.2.2.2.1, hxs k hk])
      (by dsimp only; rw [mw_ne (by decide), hra]) hr0
  rw [pushExt5Prefix_eq_foldl] at hinv'
  refine ⟨f', s', by omega, by dsimp only at hstep'; omega, hst', hinv', hnext', ?_, hr'⟩
  intro a ha; rw [hkept' a ha]; dsimp only; rw [mw_ne ha.2.2.2.2.1]

private theorem memWrite_overwrite (m : Nat → GoldilocksExt5) (a : Nat) (v1 v2 : GoldilocksExt5) :
    memWrite (memWrite m a v1) a v2 = memWrite m a v2 := by
  funext k; by_cases h : k = a
  · rw [h, mw_eq, mw_eq]
  · rw [mw_ne h, mw_ne h, mw_ne h]

/-- Helper 1 for `sub_b2StrFin_spec`: pad loop `subI0 = startI .. 32` (`b + 17 .. b + 23`). -/
private theorem sub_b2StrFin_padLoop {pcs : SubPc} {q0 : Nat} {acc : ByteArray}
    (hsub : PhaseSlice table pcs.b2StrFin (emitSubB2StrFin pcs))
    (hpcsFin : pcs.b2StrFin + 49 < Goldilocks.order) :
    ∀ (rem : Nat) (_hrem : rem ≤ 32) {fP : Nat} {sP : FsmState},
      sP.st = pcs.b2StrFin + 17 →
      sP.mem H4MemLayout.constZero = GoldilocksExt5.zero →
      (sP.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat (32 - rem) →
      (∀ j < 32 - rem, sP.mem (H4MemLayout.b2U32Buf + j) =
        GoldilocksExt5.embed (Goldilocks.ofNat (u32PrefixAt acc (128 * q0 + 4 * j) 4))) →
      128 * q0 + 4 * (32 - rem) ≥ acc.size →
      runWhirVerFsmFuel table pubIo memSize tape fP sP = some true →
      ∃ fP' sP', fP' < fP ∧ sP.step < sP'.step ∧ sP'.st = pcs.b2StrFin + 23 ∧
        (∀ j < 32, sP'.mem (H4MemLayout.b2U32Buf + j) =
          GoldilocksExt5.embed (Goldilocks.ofNat (u32PrefixAt acc (128 * q0 + 4 * j) 4))) ∧
        MemKept sP.mem sP'.mem (fun a => a ≠ H4MemLayout.subI0 ∧
          ¬(H4MemLayout.b2U32Buf ≤ a ∧ a < H4MemLayout.b2U32Buf + 32)) ∧
        runWhirVerFsmFuel table pubIo memSize tape fP' sP' = some true := by
  intro rem
  induction rem with
  | zero =>
    intro _ fP sP hstP _ hiP hbufP _ hrP
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstP]; ps_at hsub, 17) (gl_lt_order_of_le_65536 (by decide)) hrP
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at hsub, 18) (by omega) hiP hr1
    dsimp only at hr2
    refine ⟨f2, _, by omega, ?_, rfl, ?_, ?_, hr2⟩
    · dsimp only; omega
    · exact hbufP
    · intro _ _; rfl
  | succ r ih =>
    intro hrle fP sP hstP hzP hiP hbufP hgeP hrP
    set j0 : Nat := 32 - (r + 1)
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstP]; ps_at hsub, 17) (gl_lt_order_of_le_65536 (by decide)) hrP
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hsub, 18) (by omega)
      (by dsimp only; rw [hiP]
          exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hr1
    dsimp only at hr2
    obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by ps_at hsub, 19) (gl_lt_order_of_le_65536 (by decide)) hr2
    dsimp only at hr3
    obtain ⟨_, f4, hf4, hr4⟩ := elim_loadE_abs (by ps_at hsub, 20) (gl_lt_order_of_le_65536 (by decide)) hr3
    dsimp only at hr4
    have hj0_n : (sP.mem H4MemLayout.subI0).c0.toNat = j0 := by
      rw [hiP, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeE_idx (by ps_at hsub, 21)
      (by rw [hj0_n]; unfold H4MemLayout.b2U32Buf Goldilocks.order; omega) hr4
    dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_storeA0_abs (by ps_at hsub, 22) (gl_lt_order_of_le_65536 (by decide)) hr5
    dsimp only at hr6
    rw [hj0_n, hzP] at hr6
    obtain ⟨fF, sF, hfF, hstepF, hstF, hbufF, hkeptF, hrF⟩ :=
      ih (by omega) rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.constZero H4MemLayout.b2U32Buf; omega), hzP])
        (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
            rw [hiP, gl_ofNat_add, show j0 + 1 = 32 - r by omega])
        (fun j hj => by
          dsimp only; rw [mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.subI0; omega)]
          by_cases hjeq : j = j0
          · rw [hjeq, mw_eq, u32PrefixAt_past_end (by omega)]; rfl
          · rw [mw_ne (by omega), hbufP j (by omega)])
        (by omega) hr6
    refine ⟨fF, sF, by omega, by dsimp only at hstepF; omega, hstF, hbufF, ?_, hrF⟩
    intro a ha
    rw [hkeptF a ha]; dsimp only
    rw [mw_ne ha.1, mw_ne (by intro h; exact ha.2 ⟨by omega, by omega⟩)]

/-- Helper 2 for `sub_b2StrFin_spec`: final compression (`b + 34 .. b + 48`) and return via `raL0`. -/
private theorem sub_b2StrFin_compress {pcs : SubPc} {retSt domId q0 h hPrev f34 : Nat}
    {acc : ByteArray} {s s24 s34 : FsmState}
    (hsub : PhaseSlice table pcs.b2StrFin (emitSubB2StrFin pcs))
    (hst34 : s34.st = pcs.b2StrFin + 34)
    (hstep24 : s.step < s24.step)
    (hstep34 : s24.step < s34.step)
    (hm34 : s34.mem = memWrite s24.mem H4MemLayout.subT2 (GoldilocksExt5.embed (Goldilocks.ofNat acc.size)))
    (ha0_34 : s34.a0 = Goldilocks.ofNat (if q0 = 0 then 1 else 0))
    (hlt : h < 2 ^ 60)
    (hhcur : s24.mem H4MemLayout.b2HCur = GoldilocksExt5.embed (Goldilocks.ofNat h))
    (hpk : packTableBlock tape.packTable h = Blake2b.bytesBlock acc (128 * q0))
    (hnext24 : B2NextHOk s24)
    (hdom : domId < numBlake2bDomains)
    (hsz : acc.size < 2 ^ 32)
    (hq0z : acc.size = 0 → q0 = 0)
    (hq_pos_eq : acc.size > 0 → q0 = (acc.size - 1) / 128)
    (hpLt : hPrev < Goldilocks.order)
    (hhp24 : (s24.mem H4MemLayout.b2HPrev).c0 = Goldilocks.ofNat hPrev)
    (hp0 : q0 = 0 → hPrev = domId)
    (hppos : q0 > 0 → tape.b2Table hPrev =
      (Blake2b.chainBlocks (blake2bDomainH0 domId)
        (fun i => Blake2b.bytesBlock acc (128 * i)) 0 0 0 q0).1)
    (hra24 : (s24.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcsFin : pcs.b2StrFin + 49 < Goldilocks.order)
    (hkept24 : MemKept s.mem s24.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
      a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.subI0 ∧
      a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2))
    (hr34 : runWhirVerFsmFuel table pubIo memSize tape f34 s34 = some true) :
    ∃ (h' : Nat) (f' : Nat) (s' : FsmState),
      f' < f34 ∧ s.step < s'.step ∧ s'.st = retSt ∧
      h' < 2 ^ 60 ∧
      tape.b2Table h' = (blake2bDomainOfId domId).hashBytes acc ∧
      s'.mem H4MemLayout.ret0 = GoldilocksExt5.embed (Goldilocks.ofNat h') ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.subI0 ∧
        a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hretTail : ∀ {fR : Nat} {sR : FsmState},
      sR.st = pcs.b2StrFin + 45 →
      s24.step < sR.step →
      sR.mem = memWrite s24.mem H4MemLayout.subT2 (GoldilocksExt5.embed (Goldilocks.ofNat acc.size)) →
      tape.b2Table h = (blake2bDomainOfId domId).hashBytes acc →
      runWhirVerFsmFuel table pubIo memSize tape fR sR = some true →
      ∃ (h' : Nat) (f' : Nat) (s' : FsmState),
        f' < fR ∧ s.step < s'.step ∧ s'.st = retSt ∧
        h' < 2 ^ 60 ∧
        tape.b2Table h' = (blake2bDomainOfId domId).hashBytes acc ∧
        s'.mem H4MemLayout.ret0 = GoldilocksExt5.embed (Goldilocks.ofNat h') ∧
        B2NextHOk s' ∧
        MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
          a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.subI0 ∧
          a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro fR sR hstR hstepR hmR hb2R hrR
    obtain ⟨_, fa, hfa, hra'⟩ := elim_loadE_abs (by rw [hstR]; ps_at hsub, 45) (gl_lt_order_of_le_65536 (by decide)) hrR
    obtain ⟨_, fb, hfb, hrb⟩ := elim_storeE_abs (by ps_at hsub, 46) (gl_lt_order_of_le_65536 (by decide)) hra'
    dsimp only at hrb
    obtain ⟨_, fc, hfc, hrc⟩ := elim_ret (by ps_at hsub, 47) (by ps_at hsub, 48)
      (gl_lt_order_of_le_65536 (by decide)) hrb
    dsimp only at hrc
    refine ⟨h, fc, _, by omega, ?_, ?_, hlt, hb2R, ?_, ?_, ?_, hrc⟩
    · dsimp only; omega
    · dsimp only; rw [mw_ne (by decide), hmR, mw_ne (by decide), hra24, gl_toNat_ofNat_lt hret]
    · dsimp only; rw [mw_eq, hmR, mw_ne (by decide), hhcur]
    · exact b2NextHOk_preserved hnext24 (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), hmR, mw_ne (by decide)])
    · intro a ha
      dsimp only
      rw [mw_ne ha.2.2.2.1, hmR, mw_ne ha.2.2.2.2.2.2, hkept24 a ha]
  have hblk0 : acc.size = 0 → Blake2b.bytesBlock acc (128 * q0) = Blake2b.Block.zero := fun h0z => by
    rw [hq0z h0z]; exact bytesBlock_of_size_zero h0z
  have hchainHash := hashWithInit_of_chain (h0 := blake2bDomainH0 domId) (acc := acc) (q := q0)
    (finalBlk := Blake2b.bytesBlock acc (128 * q0)) hsz hq0z hq_pos_eq hblk0 (fun _ => rfl)
  by_cases hq0 : q0 = 0
  · obtain ⟨f35, hf35, hr35⟩ := elim_brEq_taken (by rw [hst34]; ps_at hsub, 34) (by omega)
      (by rw [ha0_34, hq0]; rfl) hr34
    obtain ⟨_, f36, hf36, hr36⟩ := elim_loadA0_abs (by ps_at hsub, 40) (gl_lt_order_of_le_65536 (by decide)) hr35
    dsimp only at hr36
    obtain ⟨f37, hf37, hr37⟩ := elim_movA1 (by ps_at hsub, 41) hr36
    dsimp only at hr37
    obtain ⟨_, f38, hf38, hr38⟩ := elim_loadE_abs (by ps_at hsub, 42) (gl_lt_order_of_le_65536 (by decide)) hr37
    dsimp only at hr38
    obtain ⟨_, f39, hf39, hr39⟩ := elim_loadA0_abs (by ps_at hsub, 43) (gl_lt_order_of_le_65536 (by decide)) hr38
    dsimp only at hr39
    obtain ⟨_, _, hb2Eq, f40, hf40, hr40⟩ := elim_b2Call (by ps_at hsub, 44) (by omega) (by omega) hr39
    dsimp only at hb2Eq hr40
    rw [hm34, mw_ne (by decide), hhcur, mw_eq, mw_ne (by decide)] at hb2Eq
    dsimp only [GoldilocksExt5.embed] at hb2Eq
    rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hpk,
      gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
      hhp24, hp0 hq0, gl_toNat_ofNat_lt (by unfold numBlake2bDomains Goldilocks.order at *; omega)] at hb2Eq
    simp only [beq_self_eq_true, ↓reduceIte] at hb2Eq
    simp only [hq0, ↓reduceIte] at hchainHash
    let s40 : FsmState :=
      { s34 with
        step := s34.step + 1 + 1 + 1 + 1 + 1 + 1, st := pcs.b2StrFin + 45,
        a0 := (s34.mem H4MemLayout.b2HCur).c0, a1 := (s34.mem H4MemLayout.subT2).c0,
        e := s34.mem H4MemLayout.b2HPrev }
    obtain ⟨h', f', s', hf', hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩ :=
      hretTail (sR := s40) rfl (by dsimp only [s40]; omega) (by dsimp only [s40]; exact hm34)
        (by rw [blake2bDomain_hashBytes_eq, ← hchainHash]; rw [hq0] at hb2Eq; exact hb2Eq) hr40
    exact ⟨h', f', s', by omega, hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩
  · have hqpos : q0 > 0 := Nat.pos_of_ne_zero hq0
    obtain ⟨f35, hf35, hr35⟩ := elim_brEq_notTaken (by rw [hst34]; ps_at hsub, 34) (by omega)
      (by rw [ha0_34]; simp only [hq0, ↓reduceIte]
          exact gl_ofNat_ne_of_ne (by decide) (by decide) (by omega)) hr34
    obtain ⟨_, f36, hf36, hr36⟩ := elim_loadA0_abs (by ps_at hsub, 35) (gl_lt_order_of_le_65536 (by decide)) hr35
    dsimp only at hr36
    obtain ⟨f37, hf37, hr37⟩ := elim_movA1 (by ps_at hsub, 36) hr36
    dsimp only at hr37
    obtain ⟨_, f38, hf38, hr38⟩ := elim_loadE_abs (by ps_at hsub, 37) (gl_lt_order_of_le_65536 (by decide)) hr37
    dsimp only at hr38
    obtain ⟨_, f39, hf39, hr39⟩ := elim_loadA0_abs (by ps_at hsub, 38) (gl_lt_order_of_le_65536 (by decide)) hr38
    dsimp only at hr39
    obtain ⟨_, _, hb2Eq, f40, hf40, hr40⟩ := elim_b2Call (by ps_at hsub, 39) (by omega) (by omega) hr39
    dsimp only at hb2Eq hr40
    rw [hm34, mw_ne (by decide), hhcur, mw_eq, mw_ne (by decide)] at hb2Eq
    dsimp only [GoldilocksExt5.embed] at hb2Eq
    rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hpk,
      gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
      hhp24, gl_toNat_ofNat_lt hpLt, hppos hqpos] at hb2Eq
    simp only [show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hb2Eq
    simp only [hq0, ↓reduceIte] at hchainHash
    let s40 : FsmState :=
      { s34 with
        step := s34.step + 1 + 1 + 1 + 1 + 1 + 1, st := pcs.b2StrFin + 45,
        a0 := (s34.mem H4MemLayout.b2HCur).c0, a1 := (s34.mem H4MemLayout.subT2).c0,
        e := s34.mem H4MemLayout.b2HPrev }
    obtain ⟨h', f', s', hf', hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩ :=
      hretTail (sR := s40) rfl (by dsimp only [s40]; omega) (by dsimp only [s40]; exact hm34)
        (by rw [blake2bDomain_hashBytes_eq, ← hchainHash]; exact hb2Eq) hr40
    exact ⟨h', f', s', by omega, hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩

/-- Helper 3 for `sub_b2StrFin_spec`: pads `b2U32Buf[startI..31]` with zeroes, packs the final block,
computes total byte count `acc.size`, compresses `f0 = 1`, and returns `h` in `ret0`. -/
private theorem sub_b2StrFin_pad {pcs : SubPc} {retSt domId q0 wCnt0 remB0 startI f0 : Nat}
    {acc : ByteArray} {s s0 : FsmState}
    (hsub : PhaseSlice table pcs.b2StrFin (emitSubB2StrFin pcs))
    (hpackU : PhaseSlice table pcs.b2PackU32 (emitSubB2PackU32 pcs))
    (hpackW : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hst0 : s0.st = pcs.b2StrFin + 17)
    (hstep0 : s.step < s0.step)
    (hz0 : s0.mem H4MemLayout.constZero = GoldilocksExt5.zero)
    (hx0 : s0.mem H4MemLayout.constExtX = constExtXVal)
    (hx2_0 : s0.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext0 : B2NextHOk s0)
    (hdom : domId < numBlake2bDomains)
    (hsz : acc.size < 2 ^ 32)
    (_hw0 : wCnt0 ≤ 32) (_hrem0 : remB0 < 4) (hstI : startI ≤ 32)
    (hlen0 : 128 * q0 + 4 * wCnt0 + remB0 = acc.size)
    (hq0z : acc.size = 0 → q0 = 0)
    (hq0pos : acc.size > 0 → 1 ≤ 4 * wCnt0 + remB0 ∧ 4 * wCnt0 + remB0 ≤ 128)
    (hbuf0 : ∀ j < startI, s0.mem (H4MemLayout.b2U32Buf + j) =
      GoldilocksExt5.embed (Goldilocks.ofNat (u32PrefixAt acc (128 * q0 + 4 * j) 4)))
    (hgeAcc : 128 * q0 + 4 * startI ≥ acc.size)
    (hfir0 : (s0.mem H4MemLayout.b2IsFirst).c0 = Goldilocks.ofNat (if q0 = 0 then 1 else 0))
    (htlo0 : (s0.mem H4MemLayout.b2TLo).c0 = Goldilocks.ofNat (128 * q0))
    (hwcnt0 : (s0.mem H4MemLayout.b2WCnt).c0 = Goldilocks.ofNat wCnt0)
    (hst1 : (s0.mem H4MemLayout.subT1).c0 = Goldilocks.ofNat remB0)
    (hsi0 : (s0.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat startI)
    (hhprev : ∃ hPrev : Nat, hPrev < Goldilocks.order ∧
      (s0.mem H4MemLayout.b2HPrev).c0 = Goldilocks.ofNat hPrev ∧
      (q0 = 0 → hPrev = domId) ∧
      (q0 > 0 → tape.b2Table hPrev =
        (Blake2b.chainBlocks (blake2bDomainH0 domId)
          (fun i => Blake2b.bytesBlock acc (128 * i)) 0 0 0 q0).1))
    (hra0 : (s0.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcsFin : pcs.b2StrFin + 49 < Goldilocks.order)
    (hpcsW : pcs.b2PackW16 < Goldilocks.order)
    (hkept0 : MemKept s.mem s0.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
      a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.subI0 ∧
      a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2))
    (hr0 : runWhirVerFsmFuel table pubIo memSize tape f0 s0 = some true) :
    ∃ (h : Nat) (f' : Nat) (s' : FsmState),
      f' < f0 ∧ s.step < s'.step ∧ s'.st = retSt ∧
      h < 2 ^ 60 ∧
      tape.b2Table h = (blake2bDomainOfId domId).hashBytes acc ∧
      s'.mem H4MemLayout.ret0 = GoldilocksExt5.embed (Goldilocks.ofNat h) ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.subI0 ∧
        a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  rcases hhprev with ⟨hPrev, hpLt, hhp0, hp0, hppos⟩
  obtain ⟨fP, sP, hfP, hstepP, hstP, hbufP, hkeptP, hrP⟩ :=
    sub_b2StrFin_padLoop (q0 := q0) (acc := acc) hsub hpcsFin (32 - startI) (by omega)
      hst0 hz0 (by rw [Nat.sub_sub_self hstI]; exact hsi0)
      (by rw [Nat.sub_sub_self hstI]; exact hbuf0) (by rw [Nat.sub_sub_self hstI]; exact hgeAcc) hr0
  -- Call `b2PackU32` at `b + 23`:
  obtain ⟨_, f23, hf23, hr23⟩ := elim_storeImm_abs (by rw [hstP]; ps_at hsub, 23)
    (gl_lt_order_of_le_65536 (by decide)) hrP
  let u : Nat → Nat := fun j => u32PrefixAt acc (128 * q0 + 4 * j) 4
  obtain ⟨h, f24, s24, hf24, hstep24, hst24, hlt24, hhcur24, hnext24, hpk24, hkept24, hr24⟩ :=
    sub_b2PackU32_spec (u := u) hpackU hpackW rfl
      (by dsimp only; rw [mw_ne (by decide), hkeptP _ ⟨by decide, by unfold H4MemLayout.constExtX H4MemLayout.b2U32Buf; omega⟩, hx0])
      (by dsimp only; rw [mw_ne (by decide), hkeptP _ ⟨by decide, by unfold H4MemLayout.constExtX2 H4MemLayout.b2U32Buf; omega⟩, hx2_0])
      (b2NextHOk_preserved hnext0 (by dsimp only at hstepP ⊢; omega)
        (by dsimp only; rw [mw_ne (by decide), hkeptP _ ⟨by decide, by unfold H4MemLayout.b2NextH H4MemLayout.b2U32Buf; omega⟩]))
      (fun j _ => u32PrefixAt_lt acc (128 * q0 + 4 * j) 4 (le_refl _))
      (fun j hj => by dsimp only; rw [mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.raL2; omega), hbufP j hj])
      (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsW hr23
  rw [blockOfWords_u32_eq_bytesBlock acc (128 * q0)] at hpk24
  have hs24_kept : ∀ a, a ≠ H4MemLayout.b2HCur → a ≠ H4MemLayout.b2NextH → a ≠ H4MemLayout.raL2 →
      a ≠ H4MemLayout.subI0 → ¬(H4MemLayout.b2U32Buf ≤ a ∧ a < H4MemLayout.b2U32Buf + 32) →
      ¬(H4MemLayout.b2BlkW ≤ a ∧ a < H4MemLayout.b2BlkW + 16) → s24.mem a = s0.mem a := by
    intro a h1 h2 h3 h4 h5 h6
    rw [hkept24 a ⟨h1, h2, h6⟩]; dsimp only; rw [mw_ne h3, hkeptP a ⟨h4, h5⟩]
  -- Compute `subT2 := 4 * wCnt0 + 128 * q0 + remB0 = acc.size` (`b + 24 .. b + 33`):
  obtain ⟨_, f25, hf25, hr25⟩ := elim_loadA0_abs (by rw [hst24]; ps_at hsub, 24) (gl_lt_order_of_le_65536 (by decide)) hr24
  obtain ⟨f26, hf26, hr26⟩ := elim_regLin_a0 (by ps_at hsub, 25) hr25
  dsimp only at hr26
  obtain ⟨f27, hf27, hr27⟩ := elim_movIdx (by ps_at hsub, 26) hr26
  dsimp only at hr27
  obtain ⟨_, f28, hf28, hr28⟩ := elim_loadA0_abs (by ps_at hsub, 27) (gl_lt_order_of_le_65536 (by decide)) hr27
  dsimp only at hr28
  obtain ⟨f29, hf29, hr29⟩ := elim_regLin_idx (by ps_at hsub, 28) hr28
  dsimp only at hr29
  obtain ⟨f30, hf30, hr30⟩ := elim_movIdx (by ps_at hsub, 29) hr29
  dsimp only at hr30
  obtain ⟨_, f31, hf31, hr31⟩ := elim_loadA0_abs (by ps_at hsub, 30) (gl_lt_order_of_le_65536 (by decide)) hr30
  dsimp only at hr31
  obtain ⟨f32, hf32, hr32⟩ := elim_regLin_idx (by ps_at hsub, 31) hr31
  dsimp only at hr32
  obtain ⟨_, f33, hf33, hr33⟩ := elim_storeA0_abs (by ps_at hsub, 32) (gl_lt_order_of_le_65536 (by decide)) hr32
  dsimp only at hr33
  obtain ⟨_, f34, hf34, hr34⟩ := elim_loadA0_abs (by ps_at hsub, 33) (gl_lt_order_of_le_65536 (by decide)) hr33
  dsimp only at hr34
  have hwcnt24 : (s24.mem H4MemLayout.b2WCnt).c0 = Goldilocks.ofNat wCnt0 := by
    rw [hs24_kept _ (by decide) (by decide) (by decide) (by decide)
      (by unfold H4MemLayout.b2WCnt H4MemLayout.b2U32Buf; omega) (by unfold H4MemLayout.b2WCnt H4MemLayout.b2BlkW; omega), hwcnt0]
  have htlo24 : (s24.mem H4MemLayout.b2TLo).c0 = Goldilocks.ofNat (128 * q0) := by
    rw [hs24_kept _ (by decide) (by decide) (by decide) (by decide)
      (by unfold H4MemLayout.b2TLo H4MemLayout.b2U32Buf; omega) (by unfold H4MemLayout.b2TLo H4MemLayout.b2BlkW; omega), htlo0]
  have hst1_24 : (s24.mem H4MemLayout.subT1).c0 = Goldilocks.ofNat remB0 := by
    rw [hs24_kept _ (by decide) (by decide) (by decide) (by decide)
      (by unfold H4MemLayout.subT1 H4MemLayout.b2U32Buf; omega) (by unfold H4MemLayout.subT1 H4MemLayout.b2BlkW; omega), hst1]
  have hfir24 : (s24.mem H4MemLayout.b2IsFirst).c0 = Goldilocks.ofNat (if q0 = 0 then 1 else 0) := by
    rw [hs24_kept _ (by decide) (by decide) (by decide) (by decide)
      (by unfold H4MemLayout.b2IsFirst H4MemLayout.b2U32Buf; omega) (by unfold H4MemLayout.b2IsFirst H4MemLayout.b2BlkW; omega), hfir0]
  have hhp24 : (s24.mem H4MemLayout.b2HPrev).c0 = Goldilocks.ofNat hPrev := by
    rw [hs24_kept _ (by decide) (by decide) (by decide) (by decide)
      (by unfold H4MemLayout.b2HPrev H4MemLayout.b2U32Buf; omega) (by unfold H4MemLayout.b2HPrev H4MemLayout.b2BlkW; omega), hhp0]
  have hra24 : (s24.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt := by
    rw [hs24_kept _ (by decide) (by decide) (by decide) (by decide)
      (by unfold H4MemLayout.raL0 H4MemLayout.b2U32Buf; omega) (by unfold H4MemLayout.raL0 H4MemLayout.b2BlkW; omega), hra0]
  have htot :
      (((s24.mem H4MemLayout.subT1).c0.add (Goldilocks.ofNat 0)).add
        ((Goldilocks.ofNat 1).mul
          (((s24.mem H4MemLayout.b2TLo).c0.add (Goldilocks.ofNat 0)).add
            ((Goldilocks.ofNat 1).mul
              (((s24.mem H4MemLayout.b2WCnt).c0.add (Goldilocks.ofNat 0)).add
                ((Goldilocks.ofNat 3).mul (s24.mem H4MemLayout.b2WCnt).c0)))))).add
        (Goldilocks.ofNat 0) = Goldilocks.ofNat acc.size := by
    rw [hwcnt24, htlo24, hst1_24, gl_regLin_scale_self, gl_regLin_add, gl_regLin_add,
      show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
    rw [show remB0 + (128 * q0 + (3 + 1) * wCnt0) = acc.size by omega]
  rw [htot] at hr34
  obtain ⟨h', f', s', hf', hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩ :=
    sub_b2StrFin_compress (s := s) (s24 := s24) hsub rfl (by dsimp only at hstepP hstep24; omega)
      (by dsimp only; omega) rfl (by dsimp only; rw [mw_ne (by decide), hfir24])
      hlt24 hhcur24 hpk24 hnext24 hdom hsz hq0z (fun hpos => by have ⟨h1, h2⟩ := hq0pos hpos; omega)
      hpLt hhp24 hp0 hppos hra24 hret hpcsFin
      (fun a ha => by
        rw [hs24_kept a ha.1.2.2.2.2.2.2.2.1 ha.1.1 ha.2.1 ha.2.2.2.2.1 ha.1.2.2.2.2.2.2.2.2.1 ha.1.2.2.2.2.2.2.2.2.2,
          hkept0 a ha])
      hr34
  exact ⟨h', f', s', by omega, hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩

/-- `sub_b2_stream_final`: finalizes `B2StreamInv tape domId acc s` into
`tape.b2Table h = (blake2bDomainOfId domId).hashBytes acc`, returning `h` in `ret0` via `raL0`!
Handles empty streams (`acc.size = 0`), partial trailing words (`remB ∈ {1, 2, 3}`),
and exact `128`-byte multiples identically to RFC 7693 `Blake2b.hashWithInit`. -/
theorem sub_b2StrFin_spec {pcs : SubPc} {fuel retSt domId : Nat} {acc : ByteArray} {s : FsmState}
    (hsub : PhaseSlice table pcs.b2StrFin (emitSubB2StrFin pcs))
    (hfl : PhaseSlice table pcs.b2FlushBlk (emitSubB2FlushBlk pcs))
    (hpackU : PhaseSlice table pcs.b2PackU32 (emitSubB2PackU32 pcs))
    (hpackW : PhaseSlice table pcs.b2PackW16 (emitSubB2PackW16 pcs))
    (hst : s.st = pcs.b2StrFin)
    (hzero : s.mem H4MemLayout.constZero = GoldilocksExt5.zero)
    (hx : s.mem H4MemLayout.constExtX = constExtXVal)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hinv : B2StreamInv tape domId acc s)
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcsFin : pcs.b2StrFin + 49 < Goldilocks.order)
    (hpcsF : pcs.b2FlushBlk + 23 < Goldilocks.order)
    (hpcsW : pcs.b2PackW16 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ (h : Nat) (f' : Nat) (s' : FsmState),
      f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      h < 2 ^ 60 ∧
      tape.b2Table h = (blake2bDomainOfId domId).hashBytes acc ∧
      s'.mem H4MemLayout.ret0 = GoldilocksExt5.embed (Goldilocks.ofNat h) ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
        a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.subI0 ∧
        a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  -- Unpack `B2StreamInv` and dispatch on `remB ∈ {0, 1, 2, 3}`:
  rcases hinv with ⟨q, wCnt, remB, hne, hraw⟩
  rcases hraw with ⟨hdom, hsz, hwLe, hrem, hlen, hfir, htlo, hwcnt, hacc, hsh, ⟨hPrev, hpLt, hhp, hp0, hppos⟩, hbuf⟩
  -- Shared `remB ∈ {1, 2, 3}` handler starting at `pcs.b2StrFin + 8`:
  have hremPos : ∀ {f8 : Nat} {s8 : FsmState},
      remB > 0 →
      s8.st = pcs.b2StrFin + 8 →
      s.step < s8.step →
      s8.mem = memWrite s.mem H4MemLayout.subT1 (GoldilocksExt5.embed (Goldilocks.ofNat remB)) →
      runWhirVerFsmFuel table pubIo memSize tape f8 s8 = some true →
      ∃ (h : Nat) (f' : Nat) (s' : FsmState),
        f' < f8 ∧ s.step < s'.step ∧ s'.st = retSt ∧
        h < 2 ^ 60 ∧
        tape.b2Table h = (blake2bDomainOfId domId).hashBytes acc ∧
        s'.mem H4MemLayout.ret0 = GoldilocksExt5.embed (Goldilocks.ofNat h) ∧
        B2NextHOk s' ∧
        MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
          a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.subI0 ∧
          a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro f8 s8 hremPos' hst8 hstep8 hm8 hr8
    -- Tail from `b + 11` once `wCnt1 < 32`:
    have hnofl : ∀ {q1 wCnt1 f11 : Nat} {s11 : FsmState},
        s11.st = pcs.b2StrFin + 11 →
        s.step < s11.step →
        wCnt1 < 32 →
        s11.mem H4MemLayout.constZero = GoldilocksExt5.zero →
        s11.mem H4MemLayout.constExtX = constExtXVal →
        s11.mem H4MemLayout.constExtX2 = constExtX2Val →
        B2NextHOk s11 →
        B2StreamRaw tape domId acc q1 wCnt1 remB s11 →
        (s11.mem H4MemLayout.subT1).c0 = Goldilocks.ofNat remB →
        (s11.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
        MemKept s.mem s11.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
          a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.subI0 ∧
          a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) →
        runWhirVerFsmFuel table pubIo memSize tape f11 s11 = some true →
        ∃ (h : Nat) (f' : Nat) (s' : FsmState),
          f' < f11 ∧ s.step < s'.step ∧ s'.st = retSt ∧
          h < 2 ^ 60 ∧
          tape.b2Table h = (blake2bDomainOfId domId).hashBytes acc ∧
          s'.mem H4MemLayout.ret0 = GoldilocksExt5.embed (Goldilocks.ofNat h) ∧
          B2NextHOk s' ∧
          MemKept s.mem s'.mem (fun a => B2StrUnchanged a ∧ a ≠ H4MemLayout.raL2 ∧
            a ≠ H4MemLayout.tmpSt ∧ a ≠ H4MemLayout.ret0 ∧ a ≠ H4MemLayout.subI0 ∧
            a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2) ∧
          runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
      intro q1 wCnt1 f11 s11 hst11 hstep11 hwLt11 hz11 hx11 hx2_11 hnext11 hraw11 hst1_11 hra11 hkept11 hr11
      rcases hraw11 with ⟨_, _, _, _, hlen11, hfir11, htlo11, hwcnt11, hacc11, _, ⟨hP1, hP1lt, hhp1, hp10, hp1pos⟩, hbuf11⟩
      obtain ⟨_, fa, hfa, hra'⟩ := elim_loadA0_abs (by rw [hst11]; ps_at hsub, 11) (gl_lt_order_of_le_65536 (by decide)) hr11
      obtain ⟨_, fb, hfb, hrb⟩ := elim_loadE_abs (by ps_at hsub, 12) (gl_lt_order_of_le_65536 (by decide)) hra'
      dsimp only at hrb
      have hwc1_n : (s11.mem H4MemLayout.b2WCnt).c0.toNat = wCnt1 := by
        rw [hwcnt11, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)]
      obtain ⟨_, fc, hfc, hrc⟩ := elim_storeE_idx (by ps_at hsub, 13)
        (by rw [hwc1_n]; unfold H4MemLayout.b2U32Buf Goldilocks.order; omega) hrb
      dsimp only at hrc
      obtain ⟨_, fd, hfd, hrd⟩ := elim_storeA0_abs (by ps_at hsub, 14) (gl_lt_order_of_le_65536 (by decide)) hrc
      dsimp only at hrd
      rw [hwc1_n] at hrd
      let sD : FsmState :=
        { s11 with
          step := s11.step + 1 + 1 + 1 + 1, st := pcs.b2StrFin + 17,
          a0 := (s11.mem H4MemLayout.b2WCnt).c0.add (Goldilocks.ofNat 1),
          e := s11.mem H4MemLayout.b2ByteAcc,
          mem := memWrite (memWrite s11.mem (H4MemLayout.b2U32Buf + wCnt1) (s11.mem H4MemLayout.b2ByteAcc))
            H4MemLayout.subI0 (GoldilocksExt5.embed ((s11.mem H4MemLayout.b2WCnt).c0.add (Goldilocks.ofNat 1))) }
      obtain ⟨h', f', s', hf', hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩ :=
        sub_b2StrFin_pad (q0 := q1) (wCnt0 := wCnt1) (remB0 := remB) (startI := wCnt1 + 1) (s := s) (s0 := sD)
          hsub hpackU hpackW rfl
          (by dsimp only [sD]; omega)
          (by dsimp only [sD]; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.constZero H4MemLayout.b2U32Buf; omega), hz11])
          (by dsimp only [sD]; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.constExtX H4MemLayout.b2U32Buf; omega), hx11])
          (by dsimp only [sD]; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.constExtX2 H4MemLayout.b2U32Buf; omega), hx2_11])
          (b2NextHOk_preserved hnext11 (by dsimp only [sD]; omega)
            (by dsimp only [sD]; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.b2NextH H4MemLayout.b2U32Buf; omega)]))
          hdom hsz (by omega) hrem (by omega) hlen11 (fun h0 => by omega) (fun _ => by omega)
          (fun j hj => by
            dsimp only [sD]; rw [mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.subI0; omega)]
            by_cases hjeq : j = wCnt1
            · rw [hjeq, mw_eq, hacc11, u32PrefixAt_pad4 hrem hlen11]
            · rw [mw_ne (by omega), hbuf11 j (by omega)])
          (by omega)
          (by dsimp only [sD]; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.b2IsFirst H4MemLayout.b2U32Buf; omega), hfir11])
          (by dsimp only [sD]; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.b2TLo H4MemLayout.b2U32Buf; omega), htlo11])
          (by dsimp only [sD]; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.b2WCnt H4MemLayout.b2U32Buf; omega), hwcnt11])
          (by dsimp only [sD]; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.subT1 H4MemLayout.b2U32Buf; omega), hst1_11])
          (by dsimp only [sD]; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]; rw [hwcnt11, gl_ofNat_add])
          ⟨hP1, hP1lt, by dsimp only [sD]; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.b2HPrev H4MemLayout.b2U32Buf; omega), hhp1], hp10, hp1pos⟩
          (by dsimp only [sD]; rw [mw_ne (by decide), mw_ne (by unfold H4MemLayout.raL0 H4MemLayout.b2U32Buf; omega), hra11])
          hret hpcsFin hpcsW
          (fun a ha => by
            dsimp only [sD]; rw [mw_ne ha.2.2.2.2.1,
              mw_ne (by intro h; exact ha.1.2.2.2.2.2.2.2.2.1 ⟨by omega, by omega⟩), hkept11 a ha])
          hrd
      exact ⟨h', f', s', by omega, hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩
    -- Check `b2WCnt = 32` at `b + 8 .. b + 10`:
    obtain ⟨_, f9, hf9, hr9⟩ := elim_loadA0_abs (by rw [hst8]; ps_at hsub, 8) (gl_lt_order_of_le_65536 (by decide)) hr8
    have hwcnt8 : (s8.mem H4MemLayout.b2WCnt).c0 = Goldilocks.ofNat wCnt := by
      rw [hm8, mw_ne (by decide), hwcnt]
    by_cases hfull : wCnt = 32
    · subst hfull
      obtain ⟨f10, hf10, hr10⟩ := elim_brEq_taken (by ps_at hsub, 9) (by omega)
        (by dsimp only; exact hwcnt8) hr9
      dsimp only at hr10
      obtain ⟨_, f11, hf11, hr11⟩ := elim_storeImm_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr10
      dsimp only at hr11
      have hraw8 : B2StreamRaw tape domId acc q 32 remB
          { s8 with
            step := s8.step + 1 + 1 + 1, st := pcs.b2FlushBlk, a0 := (s8.mem H4MemLayout.b2WCnt).c0,
            mem := memWrite s8.mem H4MemLayout.raL2 (GoldilocksExt5.embed (Goldilocks.ofNat (pcs.b2StrFin + 10 + 1))) } :=
        b2StreamRaw_mem_congr ⟨hdom, hsz, hwLe, hrem, hlen, hfir, htlo, hwcnt, hacc, hsh, ⟨hPrev, hpLt, hhp, hp0, hppos⟩, hbuf⟩
          fun a ha => by
            dsimp only
            rw [mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_lt_378 (by decide))),
              hm8, mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))]
      obtain ⟨f12, s12, hf12, hstep12, hst12, hraw12, hnext12, hkept12, hr12⟩ :=
        sub_b2FlushBlk_spec hfl hpackU hpackW rfl
          (by dsimp only; rw [mw_ne (by decide), hm8, mw_ne (by decide), hx])
          (by dsimp only; rw [mw_ne (by decide), hm8, mw_ne (by decide), hx2])
          (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide), hm8, mw_ne (by decide)]))
          hraw8 (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsF hpcsW hr11
      obtain ⟨h', f', s', hf', hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩ :=
        hnofl hst12 (by dsimp only at hstep12; omega) (by omega)
          (by rw [hkept12 _ ⟨b2StrUnchanged_lt_378 (by decide), by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hm8, mw_ne (by decide), hzero])
          (by rw [hkept12 _ ⟨b2StrUnchanged_lt_378 (by decide), by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hm8, mw_ne (by decide), hx])
          (by rw [hkept12 _ ⟨b2StrUnchanged_lt_378 (by decide), by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hm8, mw_ne (by decide), hx2])
          hnext12 hraw12
          (by rw [hkept12 _ ⟨b2StrUnchanged_488_599 (by decide) (by decide), by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hm8, mw_eq]; rfl)
          (by rw [hkept12 _ ⟨b2StrUnchanged_lt_378 (by decide), by decide, by decide⟩]; dsimp only; rw [mw_ne (by decide), hm8, mw_ne (by decide), hra])
          (fun a ha => by rw [hkept12 a ⟨ha.1, ha.2.1, ha.2.2.1⟩]; dsimp only; rw [mw_ne ha.2.1, hm8, mw_ne ha.2.2.2.2.2.1])
          hr12
      exact ⟨h', f', s', by omega, hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩
    · obtain ⟨f10, hf10, hr10⟩ := elim_brEq_notTaken (by ps_at hsub, 9) (by omega)
        (by dsimp only; rw [hwcnt8]
            exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) hfull) hr9
      dsimp only at hr10
      obtain ⟨h', f', s', hf', hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩ :=
        hnofl rfl (by dsimp only; omega) (by omega)
          (by dsimp only; rw [hm8, mw_ne (by decide), hzero])
          (by dsimp only; rw [hm8, mw_ne (by decide), hx])
          (by dsimp only; rw [hm8, mw_ne (by decide), hx2])
          (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [hm8, mw_ne (by decide)]))
          (b2StreamRaw_mem_congr ⟨hdom, hsz, hwLe, hrem, hlen, hfir, htlo, hwcnt, hacc, hsh, ⟨hPrev, hpLt, hhp, hp0, hppos⟩, hbuf⟩
            fun a ha => by dsimp only; rw [hm8, mw_ne (by intro h; subst h; exact ha (b2StrUnchanged_488_599 (by decide) (by decide)))])
          (by dsimp only; rw [hm8, mw_eq]; rfl)
          (by dsimp only; rw [hm8, mw_ne (by decide), hra])
          (fun a ha => by dsimp only; rw [hm8, mw_ne ha.2.2.2.2.2.1])
          hr10
      exact ⟨h', f', s', by omega, hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩
  -- Entry `b + 0 .. b + 7`:
  obtain ⟨_, f1, hf1, hr1⟩ := elim_storeImm_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_loadA0_abs (by ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  have hsh2 : (memWrite s.mem H4MemLayout.subT1 (GoldilocksExt5.embed (Goldilocks.ofNat 0)) H4MemLayout.b2ByteShift).c0 =
      Goldilocks.ofNat (256 ^ remB) := by
    rw [mw_ne (by decide), hsh]; rfl
  rcases (show remB = 0 ∨ remB = 1 ∨ remB = 2 ∨ remB = 3 by omega) with rfl | rfl | rfl | rfl
  · obtain ⟨f3, hf3, hr3⟩ := elim_brEq_taken (by ps_at hsub, 2) (by omega)
      (by dsimp only; exact hsh2) hr2
    dsimp only at hr3
    obtain ⟨_, f4, hf4, hr4⟩ := elim_loadA0_abs (by ps_at hsub, 15) (gl_lt_order_of_le_65536 (by decide)) hr3
    dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeA0_abs (by ps_at hsub, 16) (gl_lt_order_of_le_65536 (by decide)) hr4
    dsimp only at hr5
    let m1 : Nat → GoldilocksExt5 := memWrite s.mem H4MemLayout.subT1 (GoldilocksExt5.embed (Goldilocks.ofNat 0))
    let s5 : FsmState :=
      { s with
        step := s.step + 1 + 1 + 1 + 1 + 1, st := pcs.b2StrFin + 17,
        a0 := (m1 H4MemLayout.b2WCnt).c0.add (Goldilocks.ofNat 0),
        mem := memWrite m1 H4MemLayout.subI0 (GoldilocksExt5.embed ((m1 H4MemLayout.b2WCnt).c0.add (Goldilocks.ofNat 0))) }
    obtain ⟨h', f', s', hf', hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩ :=
      sub_b2StrFin_pad (q0 := q) (wCnt0 := wCnt) (remB0 := 0) (startI := wCnt) (s := s) (s0 := s5)
        hsub hpackU hpackW rfl (by dsimp only [s5]; omega)
        (by dsimp only [s5, m1]; rw [mw_ne (by decide), mw_ne (by decide), hzero])
        (by dsimp only [s5, m1]; rw [mw_ne (by decide), mw_ne (by decide), hx])
        (by dsimp only [s5, m1]; rw [mw_ne (by decide), mw_ne (by decide), hx2])
        (b2NextHOk_preserved hnext (by dsimp only [s5]; omega) (by dsimp only [s5, m1]; rw [mw_ne (by decide), mw_ne (by decide)]))
        hdom hsz hwLe (by omega) hwLe hlen (fun h0 => by omega) (fun hpos => by omega)
        (fun j hj => by dsimp only [s5, m1]; rw [mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.subI0; omega),
          mw_ne (by unfold H4MemLayout.b2U32Buf H4MemLayout.subT1; omega), hbuf j hj])
        (by omega)
        (by dsimp only [s5, m1]; rw [mw_ne (by decide), mw_ne (by decide), hfir])
        (by dsimp only [s5, m1]; rw [mw_ne (by decide), mw_ne (by decide), htlo])
        (by dsimp only [s5, m1]; rw [mw_ne (by decide), mw_ne (by decide), hwcnt])
        (by dsimp only [s5, m1]; rw [mw_ne (by decide), mw_eq]; rfl)
        (by dsimp only [s5, m1]; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
            rw [mw_ne (by decide), hwcnt, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
        ⟨hPrev, hpLt, by dsimp only [s5, m1]; rw [mw_ne (by decide), mw_ne (by decide), hhp], hp0, hppos⟩
        (by dsimp only [s5, m1]; rw [mw_ne (by decide), mw_ne (by decide), hra])
        hret hpcsFin hpcsW
        (fun a ha => by dsimp only [s5, m1]; rw [mw_ne ha.2.2.2.2.1, mw_ne ha.2.2.2.2.2.1]) hr5
    exact ⟨h', f', s', by omega, hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩
  · obtain ⟨f3, hf3, hr3⟩ := elim_brEq_notTaken (by ps_at hsub, 2) (by omega)
      (by dsimp only; rw [hsh2]; exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr2
    dsimp only at hr3
    obtain ⟨f4, hf4, hr4⟩ := elim_brEq_taken (by ps_at hsub, 3) (by omega)
      (by dsimp only; exact hsh2) hr3
    dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at hsub, 6) (gl_lt_order_of_le_65536 (by decide)) hr4
    dsimp only at hr5
    obtain ⟨h', f', s', hf', hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩ :=
      hremPos (by omega) rfl (by dsimp only; omega) (memWrite_overwrite _ _ _ _) hr5
    exact ⟨h', f', s', by omega, hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩
  · obtain ⟨f3, hf3, hr3⟩ := elim_brEq_notTaken (by ps_at hsub, 2) (by omega)
      (by dsimp only; rw [hsh2]; exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr2
    dsimp only at hr3
    obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at hsub, 3) (by omega)
      (by dsimp only; rw [hsh2]; exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr3
    dsimp only at hr4
    obtain ⟨f5, hf5, hr5⟩ := elim_brEq_taken (by ps_at hsub, 4) (by omega)
      (by dsimp only; exact hsh2) hr4
    dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_storeImm_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr5
    dsimp only at hr6
    obtain ⟨h', f', s', hf', hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩ :=
      hremPos (by omega) rfl (by dsimp only; omega) (memWrite_overwrite _ _ _ _) hr6
    exact ⟨h', f', s', by omega, hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩
  · obtain ⟨f3, hf3, hr3⟩ := elim_brEq_notTaken (by ps_at hsub, 2) (by omega)
      (by dsimp only; rw [hsh2]; exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr2
    dsimp only at hr3
    obtain ⟨f4, hf4, hr4⟩ := elim_brEq_notTaken (by ps_at hsub, 3) (by omega)
      (by dsimp only; rw [hsh2]; exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr3
    dsimp only at hr4
    obtain ⟨f5, hf5, hr5⟩ := elim_brEq_notTaken (by ps_at hsub, 4) (by omega)
      (by dsimp only; rw [hsh2]; exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr4
    dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_storeImm_abs (by ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr5
    dsimp only at hr6
    obtain ⟨h', f', s', hf', hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩ :=
      hremPos (by omega) rfl (by dsimp only; omega) (memWrite_overwrite _ _ _ _) hr6
    exact ⟨h', f', s', by omega, hstep', hst', hlt', hb2', hret', hnext', hkept', hr'⟩

end StreamOps

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
