import CryptixProofs.CertiWHIR.Exec.WhirVerSchedule.ChallengerSample

/-!
# `V7Challenger` Domain-Tagged `Ext5` Absorption (`ChallengerObs`)

Proves O(1)-composable forward-elimination Hoare specifications for:
- `sub_soteFlush_spec`: flushes a full 16-word (`128`-byte) `packTable` block inside `chObsExt5`,
  advancing the `BLAKE2b-512` chain and allocating a fresh `b2HCur`/`b2PairId` while preserving `s.e`.
- `sub_chObsExt5_spec`: hashes an array `xs : Array GoldilocksExt5` (`MemHasExt5Array s.mem src xs`)
  under `blake2bDomainOfId domId` via direct `opChPackValPair` streaming and observes the resulting
  64-byte digest via `chObsW8`, matching `observeTaggedWith blake2bWhirOracle` bit-for-bit!
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.WhirVerSchedule

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Ext5Air Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Ext5AirSound

/-! ## 1. `ext5WordList` and `SoteStreamInv` -/

/-- Flatten an `Array GoldilocksExt5` into its canonical `5 * xs.size` little-endian `UInt64` words. -/
def ext5WordList (xs : Array GoldilocksExt5) : List UInt64 :=
  (xs.toList.map fun x => [x.c0.val, x.c1.val, x.c2.val, x.c3.val, x.c4.val]).flatten

theorem ext5WordList_length (xs : Array GoldilocksExt5) :
    (ext5WordList xs).length = 5 * xs.size := by
  unfold ext5WordList
  rcases xs with ⟨l⟩
  change ((l.map fun x => [x.c0.val, x.c1.val, x.c2.val, x.c3.val, x.c4.val]).flatten).length = 5 * l.length
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem pushBytes_ext5_eq_pushWords64 (acc : ByteArray) (x : GoldilocksExt5) :
    x.pushBytes acc = acc ++ pushWords64 [x.c0.val, x.c1.val, x.c2.val, x.c3.val, x.c4.val] := by
  unfold GoldilocksExt5.pushBytes
  have hb : ∀ (bs : ByteArray) (a : Goldilocks), a.pushBytes bs = LittleEndian.pushWord64 bs a.val := fun _ _ => rfl
  simp only [hb]
  exact pushWords64_foldl acc [x.c0.val, x.c1.val, x.c2.val, x.c3.val, x.c4.val]

theorem pushWords64_ext5WordList (xs : Array GoldilocksExt5) :
    pushWords64 (ext5WordList xs) = xs.foldl (fun buf x => x.pushBytes buf) ByteArray.empty := by
  have hgen : ∀ (l : List GoldilocksExt5) (acc : ByteArray),
      acc ++ pushWords64 ((l.map fun x => [x.c0.val, x.c1.val, x.c2.val, x.c3.val, x.c4.val]).flatten) =
      l.foldl (fun buf x => x.pushBytes buf) acc := by
    intro l
    induction l with
    | nil => intro acc; simp [pushWords64]
    | cons x rest ih =>
      intro acc
      simp only [List.map_cons, List.flatten_cons, List.foldl_cons, pushWords64_append,
        ← byteArray_append_assoc, ← pushBytes_ext5_eq_pushWords64]
      exact ih (x.pushBytes acc)
  rcases xs with ⟨l⟩
  have h := hgen l ByteArray.empty
  rw [byteArray_empty_append] at h
  rw [ext5WordList, h]
  exact Array.foldl_toList _

theorem ext5WordList_getD (xs : Array GoldilocksExt5) {i l : Nat} (hi : i < xs.size) (hl : l < 5) :
    (ext5WordList xs).getD (5 * i + l) 0 =
      match l with
      | 0 => (xs[i]'hi).c0.val | 1 => (xs[i]'hi).c1.val | 2 => (xs[i]'hi).c2.val
      | 3 => (xs[i]'hi).c3.val | _ => (xs[i]'hi).c4.val := by
  unfold ext5WordList
  rcases xs with ⟨lst⟩
  change i < lst.length at hi
  induction lst generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.map_cons, List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getD]
      rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
    | succ i' =>
      simp only [List.map_cons, List.flatten_cons, List.getD]
      have hlen5 : [x.c0.val, x.c1.val, x.c2.val, x.c3.val, x.c4.val].length = 5 := rfl
      have hidx : 5 * (i' + 1) + l = 5 + (5 * i' + l) := by omega
      rw [hidx, List.getElem?_append_right (by omega), hlen5, Nat.add_sub_cancel_left]
      exact ih (by simp at hi; omega)

/-- RAM addresses never written by `elim_soteFlushIfFull` (`subI0`, `subT1`, `b2ByteAcc` remain intact!). -/
def SoteFlushUntouched (a : Nat) : Prop :=
  a ≠ H4MemLayout.b2NextH ∧ a ≠ H4MemLayout.b2IsFirst ∧ a ≠ H4MemLayout.b2HPrev ∧
  a ≠ H4MemLayout.b2TLo ∧ a ≠ H4MemLayout.b2WCnt ∧ a ≠ H4MemLayout.b2HCur ∧
  a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subT0

/-- RAM addresses never written during `sote_e_loop` / `soteFlush` (notably includes `b2U32Buf`,
`b2BlkW`, all `ChCoreAddr` slots, `arg0..2`, `raL0`, `constZero`, `constExtX2`, and all WHIR buffers!). -/
def SoteLoopUntouched (a : Nat) : Prop :=
  SoteFlushUntouched a ∧
  a ≠ H4MemLayout.b2ByteAcc ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
  a ≠ H4MemLayout.subT1

theorem chCoreAddr_soteLoopUntouched {a : Nat} (ha : ChCoreAddr a) : SoteLoopUntouched a := by
  have hb := chCoreAddr_bounds ha
  unfold SoteLoopUntouched SoteFlushUntouched H4MemLayout.b2NextH H4MemLayout.b2IsFirst H4MemLayout.b2HPrev
    H4MemLayout.b2TLo H4MemLayout.b2WCnt H4MemLayout.b2ByteAcc H4MemLayout.b2HCur
    H4MemLayout.b2PairId H4MemLayout.raL2 H4MemLayout.subI0 H4MemLayout.subI2
    H4MemLayout.subT0 H4MemLayout.subT1
  omega

theorem soteLoopUntouched_of_chUnchanged {a : Nat}
    (hch : ChUnchanged a) (h1 : a ≠ H4MemLayout.raL2) (h2 : a ≠ H4MemLayout.subI0)
    (h3 : a ≠ H4MemLayout.subI2) (h4 : a ≠ H4MemLayout.subT0) (h5 : a ≠ H4MemLayout.subT1) :
    SoteLoopUntouched a :=
  ⟨⟨hch.1.1, hch.1.2.1, hch.1.2.2.1, hch.1.2.2.2.1, hch.1.2.2.2.2.1,
    hch.1.2.2.2.2.2.2.2.1, hch.2.1, h1, h4⟩,
   hch.1.2.2.2.2.2.1, h2, h3, h5⟩

theorem soteLoopUntouched_b2U32Buf {a : Nat}
    (h1 : H4MemLayout.b2U32Buf ≤ a) (h2 : a < H4MemLayout.b2U32Buf + 32) :
    SoteLoopUntouched a := by
  unfold SoteLoopUntouched SoteFlushUntouched H4MemLayout.b2U32Buf H4MemLayout.b2NextH H4MemLayout.b2IsFirst
    H4MemLayout.b2HPrev H4MemLayout.b2TLo H4MemLayout.b2WCnt H4MemLayout.b2ByteAcc
    H4MemLayout.b2HCur H4MemLayout.b2PairId H4MemLayout.raL2 H4MemLayout.subI0
    H4MemLayout.subI2 H4MemLayout.subT0 H4MemLayout.subT1 at *
  omega

/-- Direct `opChPackValPair` streaming invariant for `chObsExt5` / `soteFlush`:
`q` full 16-word blocks have been compressed into `b2HPrev`, and `pCnt ≤ 8` word-pairs
(`2 * pCnt` words) of block `q` are already written to `tape.packTable (8 * hCur + 0..pCnt-1)`. -/
def SoteStreamInv (tape : FsmTape) (domId : Nat) (ws : List UInt64) (q pCnt : Nat)
    (s : FsmState) : Prop :=
  domId < numBlake2bDomains ∧
  8 * ws.length < 2 ^ 32 ∧
  pCnt ≤ 8 ∧
  (s.mem H4MemLayout.b2IsFirst).c0 = Goldilocks.ofNat (if q = 0 then 1 else 0) ∧
  (s.mem H4MemLayout.b2TLo).c0 = Goldilocks.ofNat (128 * q) ∧
  (s.mem H4MemLayout.b2WCnt).c0 = Goldilocks.ofNat (2 * pCnt) ∧
  (∃ hPrev : Nat, hPrev < Goldilocks.order ∧
    (s.mem H4MemLayout.b2HPrev).c0 = Goldilocks.ofNat hPrev ∧
    (q = 0 → hPrev = domId) ∧
    (q > 0 → tape.b2Table hPrev =
      (Blake2b.chainBlocks (blake2bDomainH0 domId)
        (fun i => Blake2b.bytesBlock (pushWords64 ws) (128 * i)) 0 0 0 q).1)) ∧
  (∃ hCur : Nat, hCur < 2 ^ 60 ∧
    s.mem H4MemLayout.b2HCur = GoldilocksExt5.embed (Goldilocks.ofNat hCur) ∧
    (s.mem H4MemLayout.b2PairId).c0 = Goldilocks.ofNat (8 * hCur + pCnt) ∧
    ∀ p < pCnt, tape.packTable (8 * hCur + p) =
      (ws.getD (16 * q + 2 * p) 0, ws.getD (16 * q + 2 * p + 1) 0))

theorem soteStreamInv_mem_congr {tape : FsmTape} {domId q pCnt : Nat} {ws : List UInt64}
    {s1 s2 : FsmState} (h : SoteStreamInv tape domId ws q pCnt s1)
    (h1 : s2.mem H4MemLayout.b2IsFirst = s1.mem H4MemLayout.b2IsFirst)
    (h2 : s2.mem H4MemLayout.b2TLo = s1.mem H4MemLayout.b2TLo)
    (h3 : s2.mem H4MemLayout.b2WCnt = s1.mem H4MemLayout.b2WCnt)
    (h4 : s2.mem H4MemLayout.b2HPrev = s1.mem H4MemLayout.b2HPrev)
    (h5 : s2.mem H4MemLayout.b2HCur = s1.mem H4MemLayout.b2HCur)
    (h6 : s2.mem H4MemLayout.b2PairId = s1.mem H4MemLayout.b2PairId) :
    SoteStreamInv tape domId ws q pCnt s2 := by
  rcases h with ⟨hd, hsz, hp, hf, ht, hw, ⟨hpv, hpvLt, hhpv, hp0, hppos⟩, ⟨hc, hcLt, hhc, hpid, hpk⟩⟩
  exact ⟨hd, hsz, hp, by rw [h1]; exact hf, by rw [h2]; exact ht, by rw [h3]; exact hw,
    ⟨hpv, hpvLt, by rw [h4]; exact hhpv, hp0, hppos⟩,
    ⟨hc, hcLt, by rw [h5]; exact hhc, by rw [h6]; exact hpid, hpk⟩⟩

theorem packTableBlock_of_sote_full {tape : FsmTape} {ws : List UInt64} {q hCur : Nat}
    (hpk : ∀ p < 8, tape.packTable (8 * hCur + p) =
      (ws.getD (16 * q + 2 * p) 0, ws.getD (16 * q + 2 * p + 1) 0)) :
    packTableBlock tape.packTable hCur = Blake2b.bytesBlock (pushWords64 ws) (128 * q) := by
  rw [bytesBlock_pushWords64]
  apply blake2b_block_ext_words
  intro i hi
  rw [blockWord_blockOfWords _ hi]
  have h0 := hpk 0 (by decide); have h1 := hpk 1 (by decide)
  have h2 := hpk 2 (by decide); have h3 := hpk 3 (by decide)
  have h4 := hpk 4 (by decide); have h5 := hpk 5 (by decide)
  have h6 := hpk 6 (by decide); have h7 := hpk 7 (by decide)
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
         i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [packTableBlock, blockWord, h0, h1, h2, h3, h4, h5, h6, h7]

/-! ## 2. `sub_soteFlush_spec` -/

section SoteSubs

variable {table : Array PhaseEntry} {pubIo : PubIoMap} {memSize : Nat} {tape : FsmTape}

/-- `sub_sote_flush`: compresses a full (`pCnt = 8`, `b2WCnt = 16`) `packTable` block at `b2HCur`,
allocates a fresh `b2HCur`/`b2PairId`, resets `b2WCnt := 0`, preserves `s.e`, and returns via `raL2`. -/
theorem sub_soteFlush_spec {pcs : SubPc} {fuel retSt domId q : Nat} {ws : List UInt64} {s : FsmState}
    (hsub : PhaseSlice table pcs.soteFlush (emitSubSoteFlush pcs))
    (hst : s.st = pcs.soteFlush)
    (hnext : B2NextHOk s)
    (hsote : SoteStreamInv tape domId ws q 8 s)
    (hq_lt : 128 * (q + 1) < 2 ^ 32)
    (hra : (s.mem H4MemLayout.raL2).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.soteFlush + 28 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      s'.e = s.e ∧
      SoteStreamInv tape domId ws (q + 1) 0 s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.b2NextH ∧ a ≠ H4MemLayout.b2IsFirst ∧
        a ≠ H4MemLayout.b2HPrev ∧ a ≠ H4MemLayout.b2TLo ∧ a ≠ H4MemLayout.b2WCnt ∧
        a ≠ H4MemLayout.b2HCur ∧ a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.subT0) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  rcases hsote with ⟨hdom, hsz, _, hfir, htlo, _, ⟨hPrev, hpLt, hhp, hp0, hppos⟩, ⟨hCur, hcLt, hhc, _, hpk⟩⟩
  have hblkEq := packTableBlock_of_sote_full hpk
  -- `b+0..3`: save `s.e` in `subT0`, `b2TLo += 128`, load `b2IsFirst`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_storeE_abs (by rw [hst]; ps_at hsub, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨_, f2, hf2, hr2⟩ := elim_loadA0_abs (by ps_at hsub, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeA0_abs (by ps_at hsub, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_loadA0_abs (by ps_at hsub, 3) (gl_lt_order_of_le_65536 (by decide)) hr3
  dsimp only at hr4
  -- Shared continuation from `b + 15` (`sote_fl_next`):
  have htail : ∀ {fN : Nat} {sN : FsmState},
      sN.st = pcs.soteFlush + 15 →
      s.step < sN.step →
      sN.mem = memWrite (memWrite s.mem H4MemLayout.subT0 s.e) H4MemLayout.b2TLo
        (GoldilocksExt5.embed ((s.mem H4MemLayout.b2TLo).c0.add (Goldilocks.ofNat 128))) →
      tape.b2Table hCur =
        (Blake2b.chainBlocks (blake2bDomainH0 domId)
          (fun i => Blake2b.bytesBlock (pushWords64 ws) (128 * i)) 0 0 0 (q + 1)).1 →
      runWhirVerFsmFuel table pubIo memSize tape fN sN = some true →
      ∃ f' s', f' < fN ∧ s.step < s'.step ∧ s'.st = retSt ∧
        s'.e = s.e ∧
        SoteStreamInv tape domId ws (q + 1) 0 s' ∧
        B2NextHOk s' ∧
        MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.b2NextH ∧ a ≠ H4MemLayout.b2IsFirst ∧
          a ≠ H4MemLayout.b2HPrev ∧ a ≠ H4MemLayout.b2TLo ∧ a ≠ H4MemLayout.b2WCnt ∧
          a ≠ H4MemLayout.b2HCur ∧ a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.subT0) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro fN sN hstN hstepN hmN hb2N hrN
    rcases hnext with ⟨hNew, hhNew, hhBd⟩
    obtain ⟨_, fa, hfa, hra'⟩ := elim_loadE_abs (by rw [hstN]; ps_at hsub, 15) (gl_lt_order_of_le_65536 (by decide)) hrN
    obtain ⟨_, fb, hfb, hrb⟩ := elim_storeE_abs (by ps_at hsub, 16) (gl_lt_order_of_le_65536 (by decide)) hra'
    dsimp only at hrb
    obtain ⟨_, fc, hfc, hrc⟩ := elim_storeImm_abs (by ps_at hsub, 17) (gl_lt_order_of_le_65536 (by decide)) hrb
    dsimp only at hrc
    obtain ⟨_, fd, hfd, hrd⟩ := elim_storeImm_abs (by ps_at hsub, 18) (gl_lt_order_of_le_65536 (by decide)) hrc
    dsimp only at hrd
    obtain ⟨_, fe, hfe, hre⟩ := elim_loadA0_abs (by ps_at hsub, 19) (gl_lt_order_of_le_65536 (by decide)) hrd
    dsimp only at hre
    obtain ⟨_, ff, hff, hrf⟩ := elim_storeA0_abs (by ps_at hsub, 20) (gl_lt_order_of_le_65536 (by decide)) hre
    dsimp only at hrf
    obtain ⟨_, fg, hfg, hrg⟩ := elim_storeA0_abs (by ps_at hsub, 21) (gl_lt_order_of_le_65536 (by decide)) hrf
    dsimp only at hrg
    obtain ⟨_, fh, hfh, hrh⟩ := elim_loadA0_abs (by ps_at hsub, 22) (gl_lt_order_of_le_65536 (by decide)) hrg
    dsimp only at hrh
    obtain ⟨fi, hfi, hri⟩ := elim_regLin_a0 (by ps_at hsub, 23) hrh
    dsimp only at hri
    obtain ⟨_, fj, hfj, hrj⟩ := elim_storeA0_abs (by ps_at hsub, 24) (gl_lt_order_of_le_65536 (by decide)) hri
    dsimp only at hrj
    obtain ⟨_, fk, hfk, hrk⟩ := elim_loadE_abs (by ps_at hsub, 25) (gl_lt_order_of_le_65536 (by decide)) hrj
    dsimp only at hrk
    obtain ⟨_, fl, hfl, hrl⟩ := elim_ret (by ps_at hsub, 26) (by ps_at hsub, 27)
      (gl_lt_order_of_le_65536 (by decide)) hrk
    dsimp only at hrl
    have hlt24 : sN.step + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 < 2 ^ 24 :=
      step_lt_2p24_of_accept hrl
    have hhNew_lt : hNew < 2 ^ 60 := by omega
    have hsN_nextH : (sN.mem H4MemLayout.b2NextH).c0 = Goldilocks.ofNat hNew := by
      rw [hmN, mw_ne (by decide), mw_ne (by decide), hhNew]
    have hsN_hCur : sN.mem H4MemLayout.b2HCur = GoldilocksExt5.embed (Goldilocks.ofNat hCur) := by
      rw [hmN, mw_ne (by decide), mw_ne (by decide), hhc]
    refine ⟨fl, _, by omega, ?_, ?_, ?_, ?_, ?_, ?_, hrl⟩
    · dsimp only; omega
    · dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
        mw_ne (by decide), mw_ne (by decide), hmN, mw_ne (by decide), mw_ne (by decide),
        hra, gl_toNat_ofNat_lt hret]
    · dsimp only
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
        mw_ne (by decide), mw_ne (by decide), hmN, mw_ne (by decide), mw_eq]
    · refine ⟨hdom, hsz, by decide, ?_, ?_, ?_,
        ⟨hCur, by unfold Goldilocks.order; omega, ?_, fun h0 => by omega, fun _ => hb2N⟩,
        ⟨hNew, hhNew_lt, ?_, ?_, fun p hp => by omega⟩⟩
      · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl
      · dsimp only
        rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
          mw_ne (by decide), mw_ne (by decide), hmN, mw_eq]; dsimp only [GoldilocksExt5.embed]
        rw [htlo, gl_ofNat_add, show 128 * q + 128 = 128 * (q + 1) by omega]
      · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl
      · dsimp only
        rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
          mw_ne (by decide), mw_eq, hsN_hCur]; rfl
      · dsimp only
        rw [mw_ne (by decide), mw_ne (by decide), mw_eq]
        apply congrArg GoldilocksExt5.embed
        rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hsN_nextH,
          show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero]
      · dsimp only
        rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
        rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
        rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hsN_nextH,
          show Goldilocks.ofNat 0 = Goldilocks.zero from rfl]
        simp only [gl_add_zero]
        rw [gl_ofNat_mul, gl_ofNat_add]
        congr 1; omega
    · refine ⟨hNew + 26, ?_, by dsimp only; omega⟩
      dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
      rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hsN_nextH,
        show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, gl_ofNat_add]
    · intro a ha
      dsimp only
      rw [mw_ne ha.2.2.2.2.2.2.1, mw_ne ha.1, mw_ne ha.2.2.2.2.2.1, mw_ne ha.2.2.2.2.1,
        mw_ne ha.2.1, mw_ne ha.2.2.1, hmN, mw_ne ha.2.2.2.1, mw_ne ha.2.2.2.2.2.2.2]
  -- Branch on `q = 0` (`b2IsFirst = 1`) vs `q > 0`:
  by_cases hq0 : q = 0
  · subst hq0
    obtain ⟨f5, hf5, hr5⟩ := elim_brEq_taken (by ps_at hsub, 4) (by omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hfir]; rfl) hr4
    dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_loadA0_abs (by ps_at hsub, 10) (gl_lt_order_of_le_65536 (by decide)) hr5
    dsimp only at hr6
    obtain ⟨f7, hf7, hr7⟩ := elim_movA1 (by ps_at hsub, 11) hr6
    dsimp only at hr7
    obtain ⟨_, f8, hf8, hr8⟩ := elim_loadE_abs (by ps_at hsub, 12) (gl_lt_order_of_le_65536 (by decide)) hr7
    dsimp only at hr8
    obtain ⟨_, f9, hf9, hr9⟩ := elim_loadA0_abs (by ps_at hsub, 13) (gl_lt_order_of_le_65536 (by decide)) hr8
    dsimp only at hr9
    obtain ⟨_, _, hb2Eq, f10, hf10, hr10⟩ := elim_b2Call (by ps_at hsub, 14) (by decide) (by decide) hr9
    dsimp only at hb2Eq hr10
    rw [mw_ne (by decide), mw_ne (by decide), hhc, mw_eq, mw_ne (by decide), mw_ne (by decide),
      hhp, hp0 rfl, mw_ne (by decide), htlo] at hb2Eq
    dsimp only [GoldilocksExt5.embed] at hb2Eq
    rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hblkEq, gl_ofNat_add,
      gl_toNat_ofNat_lt (n := 128 * 0 + 128) (by decide),
      gl_toNat_ofNat_lt (by unfold numBlake2bDomains Goldilocks.order at *; omega)] at hb2Eq
    simp only [beq_self_eq_true, show (0 == 1) = false from rfl, ↓reduceIte] at hb2Eq
    have hcb1 : tape.b2Table hCur =
        (Blake2b.chainBlocks (blake2bDomainH0 domId)
          (fun i => Blake2b.bytesBlock (pushWords64 ws) (128 * i)) 0 0 0 1).1 := by
      have h128 : (0 : UInt64) + 128 = 128 := rfl
      have h0c : (if (128 : UInt64) < 0 then (0 : UInt64) + 1 else 0) = 0 := rfl
      have h128n : (128 * 0 + 128 : Nat).toUInt64 = 128 := rfl
      rw [h128n] at hb2Eq
      dsimp only [Blake2b.chainBlocks, Blake2b.addCounter]
      rw [h128, h0c]
      exact hb2Eq
    obtain ⟨f', s', hf', hstep', hst', he', hsote', hnext', hkept', hr'⟩ :=
      htail rfl (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]) hcb1 hr10
    exact ⟨f', s', by omega, hstep', hst', he', hsote', hnext', hkept', hr'⟩
  · have hqpos : q > 0 := Nat.pos_of_ne_zero hq0
    obtain ⟨f5, hf5, hr5⟩ := elim_brEq_notTaken (by ps_at hsub, 4) (by omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hfir]; simp only [hq0, ↓reduceIte]
          exact gl_ofNat_ne_of_ne (by decide) (by decide) (by omega)) hr4
    dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_loadA0_abs (by ps_at hsub, 5) (gl_lt_order_of_le_65536 (by decide)) hr5
    dsimp only at hr6
    obtain ⟨f7, hf7, hr7⟩ := elim_movA1 (by ps_at hsub, 6) hr6
    dsimp only at hr7
    obtain ⟨_, f8, hf8, hr8⟩ := elim_loadE_abs (by ps_at hsub, 7) (gl_lt_order_of_le_65536 (by decide)) hr7
    dsimp only at hr8
    obtain ⟨_, f9, hf9, hr9⟩ := elim_loadA0_abs (by ps_at hsub, 8) (gl_lt_order_of_le_65536 (by decide)) hr8
    dsimp only at hr9
    obtain ⟨_, _, hb2Eq, f10, hf10, hr10⟩ := elim_b2Call (by ps_at hsub, 9) (by decide) (by decide) hr9
    dsimp only at hb2Eq hr10
    rw [mw_ne (by decide), mw_ne (by decide), hhc, mw_eq, mw_ne (by decide), mw_ne (by decide),
      hhp, mw_ne (by decide), htlo] at hb2Eq
    dsimp only [GoldilocksExt5.embed] at hb2Eq
    rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hblkEq, gl_ofNat_add,
      gl_toNat_ofNat_lt (n := 128 * q + 128) (by unfold Goldilocks.order; omega),
      gl_toNat_ofNat_lt hpLt, hppos hqpos] at hb2Eq
    simp only [show (0 == 1) = false from rfl] at hb2Eq
    have hcbStep := chainBlocks_step_append (blake2bDomainH0 domId)
      (fun i => Blake2b.bytesBlock (pushWords64 ws) (128 * i)) 0 0 0 q
    have hcbCnt := chainBlocks_counter_small (blake2bDomainH0 domId)
      (fun i => Blake2b.bytesBlock (pushWords64 ws) (128 * i)) q (by omega)
    rcases hcb : Blake2b.chainBlocks (blake2bDomainH0 domId)
      (fun i => Blake2b.bytesBlock (pushWords64 ws) (128 * i)) 0 0 0 q with ⟨hC, tC, tHiC⟩
    rw [hcb] at hcbCnt hcbStep hb2Eq
    simp only [Prod.mk.injEq] at hcbCnt
    rcases hcbCnt with ⟨rfl, rfl⟩
    dsimp only [Blake2b.addCounter] at hcbStep
    have hadd128 : (128 * q).toUInt64 + 128 = (128 * q + 128).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, nat_toUInt64_toNat, nat_toUInt64_toNat]
      have h128 : (128 : UInt64).toNat = 128 := rfl
      rw [h128, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hnotlt : ¬((128 * q + 128).toUInt64 < (128 * q).toUInt64) := by
      rw [UInt64.lt_iff_toNat_lt, nat_toUInt64_toNat, nat_toUInt64_toNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hadd128, show (if (128 * q + 128).toUInt64 < (128 * q).toUInt64 then (0 : UInt64) + 1 else 0) = 0 from by
      simp only [hnotlt, ↓reduceIte]] at hcbStep
    have hcbEq : tape.b2Table hCur =
        (Blake2b.chainBlocks (blake2bDomainH0 domId)
          (fun i => Blake2b.bytesBlock (pushWords64 ws) (128 * i)) 0 0 0 (q + 1)).1 := by
      rw [hcbStep]; dsimp only; rw [Nat.zero_add]; exact hb2Eq
    obtain ⟨f', s', hf', hstep', hst', he', hsote', hnext', hkept', hr'⟩ :=
      htail rfl (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]) hcbEq hr10
    exact ⟨f', s', by omega, hstep', hst', he', hsote', hnext', hkept', hr'⟩

theorem seqEmit_append (b : Nat) (xs ys : List (Nat → PhaseEntry)) :
    seqEmit b (xs ++ ys) = seqEmit b xs ++ seqEmit (b + xs.length) ys := by
  induction xs generalizing b with
  | nil => simp [seqEmit]
  | cons f rest ih =>
    simp only [List.cons_append, seqEmit, List.length_cons, ih]
    rw [show b + 1 + rest.length = b + (rest.length + 1) by omega]

theorem phaseSlice_seqEmit_split {b : Nat} {xs ys : List (Nat → PhaseEntry)}
    (h : PhaseSlice table b (seqEmit b (xs ++ ys))) :
    PhaseSlice table b (seqEmit b xs) ∧
    PhaseSlice table (b + xs.length) (seqEmit (b + xs.length) ys) := by
  rw [seqEmit_append] at h
  have h1 := phaseSlice_append_left h
  have h2 := phaseSlice_append_right h
  rw [seqEmit_length] at h2
  exact ⟨h1, h2⟩

/-! ## 3. Shared Pair-Push Helper & `sub_chObsExt5_spec` -/

/-- Shared 2-instruction lazy flush (`brEqElse 16 (pc+1) (pc+2); call raL2 soteFlush`)
when `s.a0 = (s.mem b2WCnt).c0`: guarantees `pCnt' < 8` and `16 * q' + 2 * pCnt' = 16 * q + 2 * pCnt`
while preserving `s.e`! -/
private theorem elim_soteFlushIfFull {pcs : SubPc} {pc fuel domId q pCnt : Nat}
    {ws : List UInt64} {s : FsmState}
    (h0 : table[pc]? = some (PhaseEntry.ofNat opMBrEq 0 16 (pc + 1) (pc + 2)))
    (h1 : table[pc + 1]? = some (PhaseEntry.ofNat opMStoreImm H4MemLayout.raL2 0 (pc + 2) pcs.soteFlush))
    (hfl : PhaseSlice table pcs.soteFlush (emitSubSoteFlush pcs))
    (hst : s.st = pc)
    (ha0 : s.a0 = Goldilocks.ofNat (2 * pCnt))
    (hnext : B2NextHOk s)
    (hsote : SoteStreamInv tape domId ws q pCnt s)
    (hpos_lt : 16 * q + 2 * pCnt < ws.length)
    (hpc : pc + 3 < Goldilocks.order)
    (hpcsFl : pcs.soteFlush + 28 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ q' pCnt' f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pc + 2 ∧
      pCnt' < 8 ∧ 16 * q' + 2 * pCnt' = 16 * q + 2 * pCnt ∧
      s'.e = s.e ∧
      SoteStreamInv tape domId ws q' pCnt' s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem SoteFlushUntouched ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  by_cases hfull : pCnt = 8
  · subst hfull
    obtain ⟨f1, hf1, hr1⟩ := elim_brEq_taken (by rw [hst]; exact h0) (by omega) ha0 hrun
    obtain ⟨_, f2, hf2, hr2⟩ := elim_storeImm_abs h1 (gl_lt_order_of_le_65536 (by decide)) hr1
    dsimp only at hr2
    have hq_lt : 128 * (q + 1) < 2 ^ 32 := by have := hsote.2.1; omega
    obtain ⟨f3, s3, hf3, hstep3, hst3, he3, hsote3, hnext3, hkept3, hr3⟩ :=
      sub_soteFlush_spec hfl rfl
        (b2NextHOk_preserved hnext (by dsimp only; omega) (by dsimp only; rw [mw_ne (by decide)]))
        (soteStreamInv_mem_congr hsote (by dsimp only; rw [mw_ne (by decide)])
          (by dsimp only; rw [mw_ne (by decide)]) (by dsimp only; rw [mw_ne (by decide)])
          (by dsimp only; rw [mw_ne (by decide)]) (by dsimp only; rw [mw_ne (by decide)])
          (by dsimp only; rw [mw_ne (by decide)]))
        hq_lt (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsFl hr2
    refine ⟨q + 1, 0, f3, s3, by omega, by dsimp only at hstep3; omega, hst3, by decide, by omega,
      he3, hsote3, hnext3, ?_, hr3⟩
    intro a ha
    rw [hkept3 a ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1,
      ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2⟩]
    dsimp only; rw [mw_ne ha.2.2.2.2.2.2.2.1]
  · have hlt8 : pCnt < 8 := by have := hsote.2.2.1; omega
    obtain ⟨f1, hf1, hr1⟩ := elim_brEq_notTaken (by rw [hst]; exact h0) (by omega)
      (by rw [ha0]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hrun
    let s1 : FsmState := { s with step := s.step + 1, st := pc + 2 }
    refine ⟨q, pCnt, f1, s1, hf1, by dsimp only [s1]; omega, rfl, hlt8, rfl, rfl,
      soteStreamInv_mem_congr (s2 := s1) hsote rfl rfl rfl rfl rfl rfl,
      b2NextHOk_preserved hnext (by dsimp only [s1]; omega) rfl, fun _ _ => rfl, hr1⟩

/-- Single 7-instruction pair emission (`eRotate; movA1; loadA0 b2PairId; packValPair; storeA0 b2PairId; [eRotate]; loadA0 b2WCnt; storeA0 b2WCnt +2`)
for `par0Pair`/`par1Pair` when `s.e = ⟨c0, c1, c2, c3, c4⟩` and `pCnt < 8`. -/
private theorem elim_soteEmitPair {pc fuel domId q pCnt : Nat} {ws : List UInt64}
    {s : FsmState} (discard : Bool)
    (h0 : table[pc]? = some (PhaseEntry.ofNat opChERotate 0 0 0 (pc + 1)))
    (h1 : table[pc + 1]? = some (PhaseEntry.ofNat opChMovA1 0 0 0 (pc + 2)))
    (h2 : table[pc + 2]? = some (PhaseEntry.ofNat opMLoadA0 H4MemLayout.b2PairId 0 0 (pc + 3)))
    (h3 : table[pc + 3]? = some (PhaseEntry.ofNat opChPackValPair 0 0 0 (pc + 4)))
    (h4 : table[pc + 4]? = some (PhaseEntry.ofNat opChStoreA0 H4MemLayout.b2PairId 0 0 (pc + 5)))
    (h5 : if discard then
        table[pc + 5]? = some (PhaseEntry.ofNat opChERotate 0 0 0 (pc + 6)) ∧
        table[pc + 6]? = some (PhaseEntry.ofNat opMLoadA0 H4MemLayout.b2WCnt 0 0 (pc + 7)) ∧
        table[pc + 7]? = some (PhaseEntry.ofNat opChStoreA0 H4MemLayout.b2WCnt 0 2 (pc + 8))
      else
        table[pc + 5]? = some (PhaseEntry.ofNat opMLoadA0 H4MemLayout.b2WCnt 0 0 (pc + 6)) ∧
        table[pc + 6]? = some (PhaseEntry.ofNat opChStoreA0 H4MemLayout.b2WCnt 0 2 (pc + 7)))
    (hst : s.st = pc)
    (hlt8 : pCnt < 8)
    (hsote : SoteStreamInv tape domId ws q pCnt s)
    (hc0 : s.e.c0.val = ws.getD (16 * q + 2 * pCnt) 0)
    (hc1 : s.e.c1.val = ws.getD (16 * q + 2 * pCnt + 1) 0)
    (hnext : B2NextHOk s)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ f' s', f' < fuel ∧ s.step < s'.step ∧
      s'.st = (if discard then pc + 8 else pc + 7) ∧
      s'.a0 = Goldilocks.ofNat (2 * (pCnt + 1)) ∧
      (discard = true → s'.e.c0 = s.e.c2 ∧ s'.e.c1 = s.e.c3 ∧ s'.e.c2 = s.e.c4) ∧
      SoteStreamInv tape domId ws q (pCnt + 1) s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.b2WCnt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  rcases hsote with ⟨hd, hsz, _, hf, ht, hw, ⟨hpv, hpvLt, hhpv, hp0, hppos⟩, ⟨hCur, hcLt, hhc, hpid, hpk⟩⟩
  obtain ⟨f1, hf1, hr1⟩ := elim_eRotate (by rw [hst]; exact h0) hrun
  obtain ⟨f2, hf2, hr2⟩ := elim_movA1 h1 hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs h2 (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨hpt, f4, hf4, hr4⟩ := elim_packValPair h3 hr3
  dsimp only at hpt hr4
  rw [hpid, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at hpt
  have hv0 : s.e.c0.toNat.toUInt64 = s.e.c0.val := by
    apply UInt64.toNat_inj.mp; rw [nat_toUInt64_toNat]
    have := s.e.c0.val.toBitVec.isLt; exact Nat.mod_eq_of_lt this
  have hv1 : s.e.c1.toNat.toUInt64 = s.e.c1.val := by
    apply UInt64.toNat_inj.mp; rw [nat_toUInt64_toNat]
    have := s.e.c1.val.toBitVec.isLt; exact Nat.mod_eq_of_lt this
  rw [hv0, hv1] at hpt
  obtain ⟨_, f5, hf5, hr5⟩ := elim_storeA0_abs h4 (gl_lt_order_of_le_65536 (by decide)) hr4
  dsimp only at hr5
  cases discard with
  | true =>
    rcases h5 with ⟨ha, hb, hc⟩
    obtain ⟨f6, hf6, hr6⟩ := elim_eRotate ha hr5
    dsimp only at hr6
    obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs hb (gl_lt_order_of_le_65536 (by decide)) hr6
    dsimp only at hr7
    obtain ⟨_, f8, hf8, hr8⟩ := elim_storeA0_abs hc (gl_lt_order_of_le_65536 (by decide)) hr7
    dsimp only at hr8
    have ha0_eq : ((memWrite s.mem H4MemLayout.b2PairId
        (GoldilocksExt5.embed (((s.mem H4MemLayout.b2PairId).c0.add Goldilocks.one).add (Goldilocks.ofNat 0)))
        H4MemLayout.b2WCnt).c0.add (Goldilocks.ofNat 2)) =
        Goldilocks.ofNat (2 * (pCnt + 1)) := by
      rw [mw_ne (by decide), hw, gl_ofNat_add, show 2 * pCnt + 2 = 2 * (pCnt + 1) by omega]
    refine ⟨f8, _, by omega, ?_, rfl, ?_, fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, hr8⟩
    · dsimp only; omega
    · dsimp only; exact ha0_eq
    · refine ⟨hd, hsz, by omega,
        by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hf],
        by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), ht],
        by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]; exact ha0_eq,
        ⟨hpv, hpvLt, by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hhpv], hp0, hppos⟩,
        ⟨hCur, hcLt, by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hhc],
          by dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
             rw [hpid, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
               show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, Nat.add_assoc],
          fun p hp => by
            by_cases hpeq : p = pCnt
            · rw [hpeq, hpt, hc0, hc1]
            · exact hpk p (by omega)⟩⟩
    · exact b2NextHOk_preserved hnext (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)])
    · intro a ha; dsimp only; rw [mw_ne ha.2, mw_ne ha.1]
  | false =>
    rcases h5 with ⟨hb, hc⟩
    obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs hb (gl_lt_order_of_le_65536 (by decide)) hr5
    dsimp only at hr7
    obtain ⟨_, f8, hf8, hr8⟩ := elim_storeA0_abs hc (gl_lt_order_of_le_65536 (by decide)) hr7
    dsimp only at hr8
    have ha0_eq : ((memWrite s.mem H4MemLayout.b2PairId
        (GoldilocksExt5.embed (((s.mem H4MemLayout.b2PairId).c0.add Goldilocks.one).add (Goldilocks.ofNat 0)))
        H4MemLayout.b2WCnt).c0.add (Goldilocks.ofNat 2)) =
        Goldilocks.ofNat (2 * (pCnt + 1)) := by
      rw [mw_ne (by decide), hw, gl_ofNat_add, show 2 * pCnt + 2 = 2 * (pCnt + 1) by omega]
    refine ⟨f8, _, by omega, ?_, rfl, ?_, fun h => absurd h (by decide), ?_, ?_, ?_, hr8⟩
    · dsimp only; omega
    · dsimp only; exact ha0_eq
    · refine ⟨hd, hsz, by omega,
        by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hf],
        by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), ht],
        by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]; exact ha0_eq,
        ⟨hpv, hpvLt, by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hhpv], hp0, hppos⟩,
        ⟨hCur, hcLt, by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hhc],
          by dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
             rw [hpid, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
               show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, Nat.add_assoc],
          fun p hp => by
            by_cases hpeq : p = pCnt
            · rw [hpeq, hpt, hc0, hc1]
            · exact hpk p (by omega)⟩⟩
    · exact b2NextHOk_preserved hnext (by dsimp only; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)])
    · intro a ha; dsimp only; rw [mw_ne ha.2, mw_ne ha.1]

/-- Helper 1 for `sub_chObsExt5_fin`: zero-padding loop `b+95..104` filling `p0..8` with `(0,0)` pairs. -/
private theorem sub_chObsExt5_padLoop {pcs : SubPc} {domId q : Nat} {ws : List UInt64}
    (hsub : PhaseSlice table pcs.chObsExt5 (emitSubChObsExt5 pcs))
    (hpcs : pcs.chObsExt5 + 125 < Goldilocks.order) :
    ∀ (rem : Nat) (_hrem : rem ≤ 8) {fP : Nat} {sP : FsmState},
      sP.st = pcs.chObsExt5 + 95 →
      sP.mem H4MemLayout.constZero = GoldilocksExt5.zero →
      SoteStreamInv tape domId ws q (8 - rem) sP →
      16 * q + 2 * (8 - rem) ≥ ws.length →
      runWhirVerFsmFuel table pubIo memSize tape fP sP = some true →
      ∃ fP' sP', fP' < fP ∧ sP.step < sP'.step ∧ sP'.st = pcs.chObsExt5 + 105 ∧
        SoteStreamInv tape domId ws q 8 sP' ∧
        MemKept sP.mem sP'.mem (fun a => a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.b2WCnt) ∧
        runWhirVerFsmFuel table pubIo memSize tape fP' sP' = some true := by
  have hS := hsub; unfold emitSubChObsExt5 at hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨_, hc10⟩ := phaseSlice_seqEmit_split hS
  simp only [List.length_append, List.length_cons, List.length_nil,
    ↓reduceIte, Bool.false_eq_true, iIncMemTo, Nat.reduceAdd] at hc10
  intro rem
  induction rem with
  | zero =>
    intro _ fP sP hstP _ hsP _ hrP
    obtain ⟨_, fa, hfa, hra'⟩ := elim_loadA0_abs (by rw [hstP]; ps_at hc10, 10) (gl_lt_order_of_le_65536 (by decide)) hrP
    obtain ⟨fb, hfb, hrb⟩ := elim_brEq_taken (by ps_at hc10, 11) (by omega) hsP.2.2.2.2.2.1 hra'
    dsimp only at hrb
    refine ⟨fb, _, by omega, ?_, rfl, ?_, ?_, hrb⟩
    · dsimp only; omega
    · exact soteStreamInv_mem_congr hsP rfl rfl rfl rfl rfl rfl
    · intro _ _; rfl
  | succ r ih =>
    intro hrle fP sP hstP hzP hsP hgeP hrP
    set pK : Nat := 8 - (r + 1)
    rcases hsP with ⟨hd, hsz, _, hf, ht, hw, ⟨hpv, hpvLt, hhpv, hp0, hppos⟩, ⟨hCur, hcLt, hhc, hpid, hpk⟩⟩
    obtain ⟨_, fa, hfa, hra'⟩ := elim_loadA0_abs (by rw [hstP]; ps_at hc10, 10) (gl_lt_order_of_le_65536 (by decide)) hrP
    obtain ⟨fb, hfb, hrb⟩ := elim_brEq_notTaken (by ps_at hc10, 11) (by omega)
      (by rw [hw]; exact gl_ofNat_ne_of_ne (by unfold Goldilocks.order; omega) (by decide) (by omega)) hra'
    dsimp only at hrb
    obtain ⟨fc, hfc, hrc⟩ := elim_setA0 (by ps_at hc10, 12) hrb
    dsimp only at hrc
    obtain ⟨fd, hfd, hrd⟩ := elim_movA1 (by ps_at hc10, 13) hrc
    dsimp only at hrd
    obtain ⟨_, fe, hfe, hre⟩ := elim_loadE_abs (by ps_at hc10, 14) (gl_lt_order_of_le_65536 (by decide)) hrd
    dsimp only at hre
    obtain ⟨_, ff, hff, hrf⟩ := elim_loadA0_abs (by ps_at hc10, 15) (gl_lt_order_of_le_65536 (by decide)) hre
    dsimp only at hrf
    obtain ⟨hpt, fg, hfg, hrg⟩ := elim_packValPair (by ps_at hc10, 16) hrf
    dsimp only at hpt hrg
    rw [hpid, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hzP] at hpt
    obtain ⟨_, fh, hfh, hrh⟩ := elim_storeA0_abs (by ps_at hc10, 17) (gl_lt_order_of_le_65536 (by decide)) hrg
    dsimp only at hrh
    obtain ⟨_, fi, hfi, hri⟩ := elim_loadA0_abs (by ps_at hc10, 18) (gl_lt_order_of_le_65536 (by decide)) hrh
    dsimp only at hri
    obtain ⟨_, fj, hfj, hrj⟩ := elim_storeA0_abs (by ps_at hc10, 19) (gl_lt_order_of_le_65536 (by decide)) hri
    dsimp only at hrj
    have hw0 : ws.getD (16 * q + 2 * pK) 0 = 0 := by
      simp [List.getD, List.getElem?_eq_none (show ws.length ≤ 16 * q + 2 * pK by omega)]
    have hw1 : ws.getD (16 * q + 2 * pK + 1) 0 = 0 := by
      simp [List.getD, List.getElem?_eq_none (show ws.length ≤ 16 * q + 2 * pK + 1 by omega)]
    obtain ⟨fF, sF, hfF, hstepF, hstF, hsF, hkeptF, hrF⟩ :=
      ih (by omega) rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hzP])
        ⟨hd, hsz, by omega,
          by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hf],
          by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), ht],
          by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
             rw [mw_ne (by decide), hw, gl_ofNat_add, show 2 * pK + 2 = 2 * (8 - r) by omega],
          ⟨hpv, hpvLt, by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hhpv], hp0, hppos⟩,
          ⟨hCur, hcLt, by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), hhc],
            by dsimp only; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
               rw [hpid, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
                 show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero,
                 show 8 * hCur + pK + 1 = 8 * hCur + (8 - r) by omega],
            fun p hp => by
              by_cases hpeq : p = pK
              · rw [hpeq, hpt, hw0, hw1]; rfl
              · exact hpk p (by omega)⟩⟩
        (by omega) hrj
    refine ⟨fF, sF, by omega, by dsimp only at hstepF; omega, hstF, hsF, ?_, hrF⟩
    intro a ha; rw [hkeptF a ha]; dsimp only; rw [mw_ne ha.2, mw_ne ha.1]

/-- Helper 2 for `sub_chObsExt5_fin`: final compress (`b+105..119`), unpack (`b+120..123`),
and tail-call `chObsW8` (`b+124`). -/
private theorem sub_chObsExt5_finTail {pcs : SubPc} {fuel retSt domId q : Nat}
    {xs : Array GoldilocksExt5} {chBase : V7Challenger} {pend : ChPend} {s s0 sP : FsmState}
    (hsub : PhaseSlice table pcs.chObsExt5 (emitSubChObsExt5 pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hobs : PhaseSlice table pcs.chObsW8 (emitSubChObsW8 pcs))
    (hcp : PhaseSlice table pcs.copyW8 (emitSubCopyW8 pcs))
    (hfail : IsFailTrap table pcs.failPc)
    (hstP : sP.st = pcs.chObsExt5 + 105)
    (hstep0 : s.step < s0.step)
    (hstepP : s0.step < sP.step)
    (hx2_0 : s0.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext0 : B2NextHOk s0)
    (hch0 : ChMemInv chBase pend s0)
    (hsP : SoteStreamInv tape domId (ext5WordList xs) q 8 sP)
    (hgeQ : 16 * q + 16 ≥ (ext5WordList xs).length)
    (hneQ : q = 0 ∨ 16 * q < (ext5WordList xs).length)
    (hi2_0 : (s0.mem H4MemLayout.subI2).c0 = Goldilocks.ofNat (5 * xs.size))
    (hra0 : (s0.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hkept0 : MemKept s.mem s0.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧
      a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
      a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt))
    (hkeptP : MemKept s0.mem sP.mem (fun a => a ≠ H4MemLayout.b2PairId ∧ a ≠ H4MemLayout.b2WCnt))
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.chObsExt5 + 125 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hpcsObs : pcs.chObsW8 + 9 < Goldilocks.order)
    (hfail_lt : pcs.failPc < Goldilocks.order)
    (hpcsCp : pcs.copyW8 + 14 < Goldilocks.order)
    (hrP : runWhirVerFsmFuel table pubIo memSize tape fuel sP = some true) :
    let tagD := (blake2bDomainOfId domId).hashBytes (xs.foldl (fun buf x => x.pushBytes buf) ByteArray.empty)
    ∃ pend' f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (match pend with
       | .empty => pend' = .one (digestToRawDig tagD)
       | .one ws0 => pend' = .two ws0 (digestToRawDig tagD)
       | .two _ _ => False) ∧
      ChMemInv chBase pend' s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  intro tagD
  have hS := hsub; unfold emitSubChObsExt5 at hS
  obtain ⟨hS, hc13⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, hc12⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, hc11⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨_, hc10⟩ := phaseSlice_seqEmit_split hS
  simp only [List.length_cons, List.length_nil,
    ↓reduceIte, Bool.false_eq_true, iIncMemTo, iB2Call,
    List.cons_append, List.nil_append, Nat.reduceAdd] at hc10 hc11 hc12 hc13
  set ws : List UInt64 := ext5WordList xs
  have hwsLen : ws.length = 5 * xs.size := ext5WordList_length xs
  have hpayload : pushWords64 ws = xs.foldl (fun buf x => x.pushBytes buf) ByteArray.empty :=
    pushWords64_ext5WordList xs
  have hszAcc : (pushWords64 ws).size = 40 * xs.size := by rw [pushWords64_size, hwsLen]; omega
  rcases hsP with ⟨hdP, hszP, _, hfP', _, _, ⟨hPrev, hpLt, hhpP, hp0, hppos⟩, ⟨hCur, hcLt, hhcP, _, hpkP⟩⟩
  have hblkEq := packTableBlock_of_sote_full hpkP
  obtain ⟨_, fa, hfa, hra'⟩ := elim_loadA0_abs (by rw [hstP]; ps_at hc10, 20) (gl_lt_order_of_le_65536 (by decide)) hrP
  obtain ⟨fb, hfb, hrb⟩ := elim_regLin_a0 (by ps_at hc10, 21) hra'
  dsimp only at hrb
  obtain ⟨_, fc, hfc, hrc⟩ := elim_storeA0_abs (by ps_at hc10, 22) (gl_lt_order_of_le_65536 (by decide)) hrb
  dsimp only at hrc
  obtain ⟨_, fd, hfd, hrd⟩ := elim_loadA0_abs (by ps_at hc10, 23) (gl_lt_order_of_le_65536 (by decide)) hrc
  dsimp only at hrd
  have hsubT2 : ((sP.mem H4MemLayout.subI2).c0.add (Goldilocks.ofNat 0)).add
      ((Goldilocks.ofNat 7).mul (sP.mem H4MemLayout.subI2).c0) = Goldilocks.ofNat (pushWords64 ws).size := by
    rw [hkeptP _ ⟨by decide, by decide⟩, hi2_0, gl_regLin_scale_self, hszAcc,
      show (7 + 1) * (5 * xs.size) = 40 * xs.size by omega]
  have hunpObs : ∀ {fU : Nat} {sU : FsmState},
      sU.st = pcs.chObsExt5 + 120 →
      sP.step < sU.step →
      sU.mem = memWrite sP.mem H4MemLayout.subT2 (GoldilocksExt5.embed (Goldilocks.ofNat (pushWords64 ws).size)) →
      tape.b2Table hCur = tagD →
      runWhirVerFsmFuel table pubIo memSize tape fU sU = some true →
      ∃ pend' f' s', f' < fU ∧ s.step < s'.step ∧ s'.st = retSt ∧
        (match pend with
         | .empty => pend' = .one (digestToRawDig tagD)
         | .one ws0 => pend' = .two ws0 (digestToRawDig tagD)
         | .two _ _ => False) ∧
        ChMemInv chBase pend' s' ∧
        B2NextHOk s' ∧
        MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧
          a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
          a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro fU sU hstU hstepU hmU hb2U hrU
    obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hstU]; ps_at hc13, 0) (gl_lt_order_of_le_65536 (by decide)) hrU
    obtain ⟨_, f2, hf2, hr2⟩ := elim_storeA0_abs (by ps_at hc13, 1) (gl_lt_order_of_le_65536 (by decide)) hr1
    dsimp only at hr2
    obtain ⟨_, f3, hf3, hr3⟩ := elim_storeImm_abs (by ps_at hc13, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
    dsimp only at hr3
    obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by ps_at hc13, 3) (gl_lt_order_of_le_65536 (by decide)) hr3
    dsimp only at hr4
    obtain ⟨f5, s5, hf5, hstep5, hst5, hdig5, hkept5, hr5⟩ :=
      sub_b2UnpackRaw_spec (hId := hCur) (dst := H4MemLayout.tmpDigW) hunp rfl
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hmU,
              mw_ne (by decide), hkeptP _ ⟨by decide, by decide⟩, hx2_0])
        (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
            rw [hmU, mw_ne (by decide), hhcP]; dsimp only [GoldilocksExt5.embed]
            rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
        (by unfold Goldilocks.order; omega)
        (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl) (by decide)
        (fun k hk => by unfold H4MemLayout.tmpDigW H4MemLayout.constExtX2 H4MemLayout.raL2 H4MemLayout.subI2
                          H4MemLayout.subT0 H4MemLayout.subT1 H4MemLayout.subT2 H4MemLayout.tmpSt; omega)
        (by dsimp only; rw [mw_eq]; rfl) (by omega) hpcsU hr4
    rw [hb2U] at hdig5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_storeImm_abs (by rw [hst5]; ps_at hc13, 4) (gl_lt_order_of_le_65536 (by decide)) hr5
    have hkeep5 : ∀ a, a ≠ H4MemLayout.raL2 → a ≠ H4MemLayout.subI2 → a ≠ H4MemLayout.subT0 →
        a ≠ H4MemLayout.subT1 → a ≠ H4MemLayout.subT2 → a ≠ H4MemLayout.tmpSt →
        a ≠ H4MemLayout.b2PairId → a ≠ H4MemLayout.b2WCnt →
        ¬(H4MemLayout.tmpDigW ≤ a ∧ a < H4MemLayout.tmpDigW + 8) → s5.mem a = s0.mem a := by
      intro a h1 h2 h3 h4 h5 h6 h7 h8 h9
      rw [hkept5 a ⟨h2, h6, h3, h9⟩]; dsimp only
      rw [mw_ne h1, mw_ne h5, mw_ne h4, hmU, mw_ne h5, hkeptP a ⟨h7, h8⟩]
    obtain ⟨pend', f7, s7, hf7, hstep7, hst7, hpend', hch7, hkept7, hr7⟩ :=
      sub_chObsW8_spec (src := H4MemLayout.tmpDigW) (ws := digestToRawDig tagD)
        hobs hcp hfail rfl
        (chMemInv_mem_congr_core hch0 (by dsimp only at hstep5 ⊢; omega) (fun a ha => by
          have hb := chCoreAddr_bounds ha
          dsimp only
          rw [mw_ne (by unfold H4MemLayout.arg0; omega),
            hkeep5 a (by unfold H4MemLayout.raL2; omega) (by unfold H4MemLayout.subI2; omega)
              (by unfold H4MemLayout.subT0; omega) (by unfold H4MemLayout.subT1; omega)
              (by unfold H4MemLayout.subT2; omega) (by unfold H4MemLayout.tmpSt; omega)
              (by unfold H4MemLayout.b2PairId; omega) (by unfold H4MemLayout.b2WCnt; omega)
              (by unfold H4MemLayout.tmpDigW; omega)]))
        (by dsimp only; rw [mw_eq]; rfl) (by decide)
        (memHasDigestW8_to_raw fun i hi => by dsimp only; rw [mw_ne (by unfold H4MemLayout.tmpDigW H4MemLayout.arg0; omega), hdig5 i hi])
        (fun k hk => by unfold H4MemLayout.tmpDigW H4MemLayout.chOutPos H4MemLayout.chOutHalf H4MemLayout.chPendCnt
                          H4MemLayout.arg0 H4MemLayout.arg1 H4MemLayout.subI0 H4MemLayout.raL0
                          H4MemLayout.chPend0W H4MemLayout.chPend1W; omega)
        (by dsimp only; rw [mw_ne (by decide), hkeep5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold H4MemLayout.raL0 H4MemLayout.tmpDigW; omega), hra0])
        hret hpcsObs hfail_lt hpcsCp hr6
    refine ⟨pend', f7, s7, by omega, by dsimp only at hstep5 hstep7; omega, hst7, hpend', hch7,
      b2NextHOk_preserved hnext0 (by dsimp only at hstep5 hstep7; omega)
        (by rw [hkept7 _ ⟨by decide, by decide, by decide, by decide, by decide,
              by unfold H4MemLayout.b2NextH H4MemLayout.chPend0W; omega,
              by unfold H4MemLayout.b2NextH H4MemLayout.chPend1W; omega⟩]
            dsimp only
            rw [mw_ne (by decide), hkeep5 _ (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide)
              (by unfold H4MemLayout.b2NextH H4MemLayout.tmpDigW; omega)]),
      fun a ha => by
        rw [hkept7 a ⟨ha.1.2.2.2.2.1, ha.1.2.2.2.2.2.2.1, ha.1.2.2.2.2.2.1, ha.2.2.1,
          ha.2.2.2.2.1, ha.1.2.2.2.2.2.2.2.2.1, ha.1.2.2.2.2.2.2.2.2.2.1⟩]; dsimp only
        rw [mw_ne ha.2.1, hkeep5 a ha.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.1
          ha.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2 ha.1.2.1 ha.1.1.2.2.2.2.1 ha.1.2.2.2.2.2.2.2.2.2.2.2, hkept0 a ha],
      hr7⟩
  have hq0_of_0 : (pushWords64 ws).size = 0 → q = 0 := fun h0 => by omega
  have hqpos_eq : (pushWords64 ws).size > 0 → q = ((pushWords64 ws).size - 1) / 128 := fun hpos => by omega
  have hblk0_of_0 : (pushWords64 ws).size = 0 → Blake2b.bytesBlock (pushWords64 ws) (128 * q) = Blake2b.Block.zero :=
    fun h0 => by rw [hq0_of_0 h0]; exact bytesBlock_of_size_zero h0
  have hchainHash := hashWithInit_of_chain (h0 := blake2bDomainH0 domId) (acc := pushWords64 ws) (q := q)
    (finalBlk := Blake2b.bytesBlock (pushWords64 ws) (128 * q)) (by omega) hq0_of_0 hqpos_eq hblk0_of_0 (fun _ => rfl)
  rw [hsubT2, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero] at hrd
  by_cases hq0 : q = 0
  · obtain ⟨fe, hfe, hre⟩ := elim_brEq_taken (by ps_at hc10, 24) (by omega)
      (by dsimp only; rw [mw_ne (by decide), hfP', hq0]; rfl) hrd
    dsimp only at hre
    obtain ⟨_, ff, hff, hrf⟩ := elim_loadA0_abs (by ps_at hc12, 0) (gl_lt_order_of_le_65536 (by decide)) hre
    dsimp only at hrf
    obtain ⟨fg, hfg, hrg⟩ := elim_movA1 (by ps_at hc12, 1) hrf
    dsimp only at hrg
    obtain ⟨_, fh, hfh, hrh⟩ := elim_loadE_abs (by ps_at hc12, 2) (gl_lt_order_of_le_65536 (by decide)) hrg
    dsimp only at hrh
    obtain ⟨_, fi, hfi, hri⟩ := elim_loadA0_abs (by ps_at hc12, 3) (gl_lt_order_of_le_65536 (by decide)) hrh
    dsimp only at hri
    obtain ⟨_, _, hb2Eq, fj, hfj, hrj⟩ := elim_b2Call (by ps_at hc12, 4) (by decide) (by decide) hri
    dsimp only at hb2Eq hrj
    rw [mw_ne (by decide), hhcP, mw_eq, mw_ne (by decide), hhpP, hp0 hq0] at hb2Eq
    dsimp only [GoldilocksExt5.embed] at hb2Eq
    rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hblkEq,
      gl_toNat_ofNat_lt (by unfold numBlake2bDomains Goldilocks.order at *; omega),
      gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at hb2Eq
    simp only [beq_self_eq_true, ↓reduceIte] at hb2Eq
    simp only [hq0, ↓reduceIte] at hchainHash
    have htagEq : tape.b2Table hCur = tagD := by
      dsimp only [tagD]; rw [← hpayload, blake2bDomain_hashBytes_eq, ← hchainHash]; rw [hq0] at hb2Eq; exact hb2Eq
    obtain ⟨pend', f', s', hf', hstep', hst', hpend', hch', hnext', hkept', hr'⟩ :=
      hunpObs rfl (by dsimp only; omega) rfl htagEq hrj
    exact ⟨pend', f', s', by omega, hstep', hst', hpend', hch', hnext', hkept', hr'⟩
  · have hqpos : q > 0 := Nat.pos_of_ne_zero hq0
    obtain ⟨fe, hfe, hre⟩ := elim_brEq_notTaken (by ps_at hc10, 24) (by omega)
      (by dsimp only; rw [mw_ne (by decide), hfP']; simp only [hq0, ↓reduceIte]
          exact gl_ofNat_ne_of_ne (by decide) (by decide) (by omega)) hrd
    dsimp only at hre
    obtain ⟨_, ff, hff, hrf⟩ := elim_loadA0_abs (by ps_at hc11, 0) (gl_lt_order_of_le_65536 (by decide)) hre
    dsimp only at hrf
    obtain ⟨fg, hfg, hrg⟩ := elim_movA1 (by ps_at hc11, 1) hrf
    dsimp only at hrg
    obtain ⟨_, fh, hfh, hrh⟩ := elim_loadE_abs (by ps_at hc11, 2) (gl_lt_order_of_le_65536 (by decide)) hrg
    dsimp only at hrh
    obtain ⟨_, fi, hfi, hri⟩ := elim_loadA0_abs (by ps_at hc11, 3) (gl_lt_order_of_le_65536 (by decide)) hrh
    dsimp only at hri
    obtain ⟨_, _, hb2Eq, fj, hfj, hrj⟩ := elim_b2Call (by ps_at hc11, 4) (by decide) (by decide) hri
    dsimp only at hb2Eq hrj
    rw [mw_ne (by decide), hhcP, mw_eq, mw_ne (by decide), hhpP] at hb2Eq
    dsimp only [GoldilocksExt5.embed] at hb2Eq
    rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hblkEq,
      gl_toNat_ofNat_lt hpLt, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hppos hqpos] at hb2Eq
    simp only [show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hb2Eq
    simp only [hq0, ↓reduceIte] at hchainHash
    have htagEq : tape.b2Table hCur = tagD := by
      dsimp only [tagD]; rw [← hpayload, blake2bDomain_hashBytes_eq, ← hchainHash]; exact hb2Eq
    obtain ⟨pend', f', s', hf', hstep', hst', hpend', hch', hnext', hkept', hr'⟩ :=
      hunpObs rfl (by dsimp only; omega) rfl htagEq hrj
    exact ⟨pend', f', s', by omega, hstep', hst', hpend', hch', hnext', hkept', hr'⟩

/-- Finalization tail of `sub_chObsExt5` starting at `b + 85` (`sote_fin`): emits any odd trailing
limb, pads to `b2WCnt = 16`, compresses `f0 = 1`, unpacks to `tmpDigW`, and tail-calls `chObsW8`! -/
private theorem sub_chObsExt5_fin {pcs : SubPc} {fuel retSt domId q pCnt par : Nat}
    {xs : Array GoldilocksExt5} {chBase : V7Challenger} {pend : ChPend} {s : FsmState}
    (hsub : PhaseSlice table pcs.chObsExt5 (emitSubChObsExt5 pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hobs : PhaseSlice table pcs.chObsW8 (emitSubChObsW8 pcs))
    (hcp : PhaseSlice table pcs.copyW8 (emitSubCopyW8 pcs))
    (hfail : IsFailTrap table pcs.failPc)
    (hst : s.st = pcs.chObsExt5 + 85)
    (hzero : s.mem H4MemLayout.constZero = GoldilocksExt5.zero)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hch : ChMemInv chBase pend s)
    (hsote : SoteStreamInv tape domId (ext5WordList xs) q pCnt s)
    (hpar : par < 2)
    (hparMem : (s.mem H4MemLayout.subT1).c0 = Goldilocks.ofNat par)
    (hparCnt : 16 * q + 2 * pCnt + par = 5 * xs.size)
    (hparOdd : par = 1 → pCnt < 8 ∧
      (s.mem H4MemLayout.b2ByteAcc).c0.val = (ext5WordList xs).getD (16 * q + 2 * pCnt) 0)
    (hne : q = 0 ∨ pCnt > 0 ∨ par = 1)
    (hi2 : (s.mem H4MemLayout.subI2).c0 = Goldilocks.ofNat (5 * xs.size))
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.chObsExt5 + 125 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hpcsObs : pcs.chObsW8 + 9 < Goldilocks.order)
    (hfail_lt : pcs.failPc < Goldilocks.order)
    (hpcsCp : pcs.copyW8 + 14 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let tagD := (blake2bDomainOfId domId).hashBytes (xs.foldl (fun buf x => x.pushBytes buf) ByteArray.empty)
    ∃ pend' f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (match pend with
       | .empty => pend' = .one (digestToRawDig tagD)
       | .one ws0 => pend' = .two ws0 (digestToRawDig tagD)
       | .two _ _ => False) ∧
      ChMemInv chBase pend' s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  intro tagD
  have hS := hsub; unfold emitSubChObsExt5 at hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨_, hc10⟩ := phaseSlice_seqEmit_split hS
  simp only [List.length_append, List.length_cons, List.length_nil,
    ↓reduceIte, Bool.false_eq_true, iIncMemTo, Nat.reduceAdd] at hc10
  set ws : List UInt64 := ext5WordList xs
  have hwsLen : ws.length = 5 * xs.size := ext5WordList_length xs
  have hpadFin : ∀ {p0 f0 : Nat} {s0 : FsmState},
      s0.st = pcs.chObsExt5 + 95 →
      s.step < s0.step →
      s0.mem H4MemLayout.constZero = GoldilocksExt5.zero →
      s0.mem H4MemLayout.constExtX2 = constExtX2Val →
      B2NextHOk s0 →
      ChMemInv chBase pend s0 →
      SoteStreamInv tape domId ws q p0 s0 →
      16 * q + 2 * p0 ≥ ws.length →
      (s0.mem H4MemLayout.subI2).c0 = Goldilocks.ofNat (5 * xs.size) →
      (s0.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
      MemKept s.mem s0.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) →
      runWhirVerFsmFuel table pubIo memSize tape f0 s0 = some true →
      ∃ pend' f' s', f' < f0 ∧ s.step < s'.step ∧ s'.st = retSt ∧
        (match pend with
         | .empty => pend' = .one (digestToRawDig tagD)
         | .one ws0 => pend' = .two ws0 (digestToRawDig tagD)
         | .two _ _ => False) ∧
        ChMemInv chBase pend' s' ∧
        B2NextHOk s' ∧
        MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧
          a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
          a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro p0 f0 s0 hst0 hstep0 hz0 hx2_0 hnext0 hch0 hsote0 hge0 hi2_0 hra0 hkept0 hr0
    obtain ⟨fP, sP, hfP, hstepP, hstP, hsP, hkeptP, hrP⟩ :=
      sub_chObsExt5_padLoop (domId := domId) (q := q) (ws := ws) hsub hpcs (8 - p0) (by omega)
        hst0 hz0 (by rw [Nat.sub_sub_self hsote0.2.2.1]; exact hsote0)
        (by rw [Nat.sub_sub_self hsote0.2.2.1]; exact hge0) hr0
    obtain ⟨pend', f', s', hf', hstep', hst', hpend', hch', hnext', hkept', hr'⟩ :=
      sub_chObsExt5_finTail (s := s) (s0 := s0) (sP := sP) hsub hunp hobs hcp hfail
        hstP hstep0 hstepP hx2_0 hnext0 hch0 hsP (by have := hsote0.2.2.1; change 16 * q + 16 ≥ ws.length; omega)
        (by rcases hne with hq | hp | hpa
            · exact Or.inl hq
            · exact Or.inr (by change 16 * q < ws.length; omega)
            · exact Or.inr (by change 16 * q < ws.length; omega))
        hi2_0 hra0 hkept0 hkeptP hret hpcs hpcsU hpcsObs hfail_lt hpcsCp hrP
    exact ⟨pend', f', s', by omega, hstep', hst', hpend', hch', hnext', hkept', hr'⟩
  -- Dispatch on `par = 0` vs `par = 1` at `b + 85 .. 94`:
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hc10, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  rcases (show par = 0 ∨ par = 1 by omega) with rfl | rfl
  · obtain ⟨f2, hf2, hr2⟩ := elim_brEq_taken (by ps_at hc10, 1) (by omega) hparMem hr1
    dsimp only at hr2
    let s2 : FsmState := { s with step := s.step + 1 + 1, st := pcs.chObsExt5 + 95, a0 := (s.mem H4MemLayout.subT1).c0 }
    obtain ⟨pend', f', s', hf', hstep', hst', hpend', hch', hnext', hkept', hr'⟩ :=
      hpadFin (p0 := pCnt) (s0 := s2) rfl (by dsimp only [s2]; omega) hzero hx2
        (b2NextHOk_preserved hnext (by dsimp only [s2]; omega) rfl)
        (chMemInv_mem_congr_core hch (by dsimp only [s2]; omega) (fun _ _ => rfl))
        hsote (by omega) hi2 hra (fun _ _ => rfl) hr2
    exact ⟨pend', f', s', by omega, hstep', hst', hpend', hch', hnext', hkept', hr'⟩
  · obtain ⟨hplt8, hodd⟩ := hparOdd rfl
    rcases hsote with ⟨hd, hsz, _, hf, ht, hw, ⟨hpv, hpvLt, hhpv, hp0, hppos⟩, ⟨hCur, hcLt, hhc, hpid, hpk⟩⟩
    obtain ⟨f2, hf2, hr2⟩ := elim_brEq_notTaken (by ps_at hc10, 1) (by omega)
      (by dsimp only; rw [hparMem]; exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hr1
    dsimp only at hr2
    obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by ps_at hc10, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
    dsimp only at hr3
    obtain ⟨f4, hf4, hr4⟩ := elim_movA1 (by ps_at hc10, 3) hr3
    dsimp only at hr4
    obtain ⟨_, f5, hf5, hr5⟩ := elim_loadE_abs (by ps_at hc10, 4) (gl_lt_order_of_le_65536 (by decide)) hr4
    dsimp only at hr5
    obtain ⟨_, f6, hf6, hr6⟩ := elim_loadA0_abs (by ps_at hc10, 5) (gl_lt_order_of_le_65536 (by decide)) hr5
    dsimp only at hr6
    obtain ⟨hpt, f7, hf7, hr7⟩ := elim_packValPair (by ps_at hc10, 6) hr6
    dsimp only at hpt hr7
    rw [hpid, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega), hzero] at hpt
    have hvOdd : (s.mem H4MemLayout.b2ByteAcc).c0.toNat.toUInt64 = (s.mem H4MemLayout.b2ByteAcc).c0.val := by
      apply UInt64.toNat_inj.mp; rw [nat_toUInt64_toNat]
      exact Nat.mod_eq_of_lt (s.mem H4MemLayout.b2ByteAcc).c0.val.toBitVec.isLt
    rw [hvOdd, hodd] at hpt
    obtain ⟨_, f8, hf8, hr8⟩ := elim_storeA0_abs (by ps_at hc10, 7) (gl_lt_order_of_le_65536 (by decide)) hr7
    dsimp only at hr8
    obtain ⟨_, f9, hf9, hr9⟩ := elim_loadA0_abs (by ps_at hc10, 8) (gl_lt_order_of_le_65536 (by decide)) hr8
    dsimp only at hr9
    obtain ⟨_, f10, hf10, hr10⟩ := elim_storeA0_abs (by ps_at hc10, 9) (gl_lt_order_of_le_65536 (by decide)) hr9
    dsimp only at hr10
    have hw1 : ws.getD (16 * q + 2 * pCnt + 1) 0 = 0 := by
      simp [List.getD, List.getElem?_eq_none (show ws.length ≤ 16 * q + 2 * pCnt + 1 by omega)]
    let m8 : Nat → GoldilocksExt5 := memWrite s.mem H4MemLayout.b2PairId
      (GoldilocksExt5.embed (((s.mem H4MemLayout.b2PairId).c0.add Goldilocks.one).add (Goldilocks.ofNat 0)))
    let s10 : FsmState :=
      { s with
        step := s.step + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, st := pcs.chObsExt5 + 95,
        a0 := (m8 H4MemLayout.b2WCnt).c0.add (Goldilocks.ofNat 2),
        a1 := (s.mem H4MemLayout.b2ByteAcc).c0,
        e := s.mem H4MemLayout.constZero,
        mem := memWrite m8 H4MemLayout.b2WCnt (GoldilocksExt5.embed ((m8 H4MemLayout.b2WCnt).c0.add (Goldilocks.ofNat 2))) }
    obtain ⟨pend', f', s', hf', hstep', hst', hpend', hch', hnext', hkept', hr'⟩ :=
      hpadFin (p0 := pCnt + 1) (s0 := s10) rfl (by dsimp only [s10]; omega)
        (by dsimp only [s10, m8]; rw [mw_ne (by decide), mw_ne (by decide), hzero])
        (by dsimp only [s10, m8]; rw [mw_ne (by decide), mw_ne (by decide), hx2])
        (b2NextHOk_preserved hnext (by dsimp only [s10]; omega) (by dsimp only [s10, m8]; rw [mw_ne (by decide), mw_ne (by decide)]))
        (chMemInv_mem_congr_core hch (by dsimp only [s10]; omega) (fun a ha => by
          have hb := chCoreAddr_bounds ha
          dsimp only [s10, m8]; rw [mw_ne (by unfold H4MemLayout.b2WCnt; omega), mw_ne (by unfold H4MemLayout.b2PairId; omega)]))
        ⟨hd, hsz, by omega,
          by dsimp only [s10, m8]; rw [mw_ne (by decide), mw_ne (by decide), hf],
          by dsimp only [s10, m8]; rw [mw_ne (by decide), mw_ne (by decide), ht],
          by dsimp only [s10, m8]; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
             rw [mw_ne (by decide), hw, gl_ofNat_add, show 2 * pCnt + 2 = 2 * (pCnt + 1) by omega],
          ⟨hpv, hpvLt, by dsimp only [s10, m8]; rw [mw_ne (by decide), mw_ne (by decide), hhpv], hp0, hppos⟩,
          ⟨hCur, hcLt, by dsimp only [s10, m8]; rw [mw_ne (by decide), mw_ne (by decide), hhc],
            by dsimp only [s10, m8]; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
               rw [hpid, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
                 show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, Nat.add_assoc],
            fun p hp => by
              by_cases hpeq : p = pCnt
              · rw [hpeq, hpt, hw1]; rfl
              · exact hpk p (by omega)⟩⟩
        (by omega)
        (by dsimp only [s10, m8]; rw [mw_ne (by decide), mw_ne (by decide), hi2])
        (by dsimp only [s10, m8]; rw [mw_ne (by decide), mw_ne (by decide), hra])
        (fun a ha => by dsimp only [s10, m8]; rw [mw_ne ha.1.1.2.2.2.2.1, mw_ne ha.1.2.1]) hr10
    exact ⟨pend', f', s', by omega, hstep', hst', hpend', hch', hnext', hkept', hr'⟩

/-- Helper 3 for `sub_chObsExt5`: `par = 0` iteration body (`b + 27 .. b + 54`), emitting 2 pairs
`(c0, c1)`, `(c2, c3)`, flushing if full, storing `c4` in `b2ByteAcc`, setting `subT1 := 1`,
and incrementing `subI0` back to `b + 16`. -/
private theorem sub_chObsExt5_par0 {pcs : SubPc} {fuel domId q pCnt idx : Nat}
    {xs : Array GoldilocksExt5} {s : FsmState}
    (hsub : PhaseSlice table pcs.chObsExt5 (emitSubChObsExt5 pcs))
    (hfl : PhaseSlice table pcs.soteFlush (emitSubSoteFlush pcs))
    (hst : s.st = pcs.chObsExt5 + 27)
    (hi : idx < xs.size)
    (he : s.e = xs[idx]'hi)
    (hnext : B2NextHOk s)
    (hsote : SoteStreamInv tape domId (ext5WordList xs) q pCnt s)
    (hcnt : 16 * q + 2 * pCnt = 5 * idx)
    (hi0 : (s.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat idx)
    (hpcs : pcs.chObsExt5 + 125 < Goldilocks.order)
    (hpcsFl : pcs.soteFlush + 28 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ q' pCnt' f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.chObsExt5 + 16 ∧
      pCnt' < 8 ∧ 16 * q' + 2 * pCnt' + 1 = 5 * (idx + 1) ∧
      (s'.mem H4MemLayout.subT1).c0 = Goldilocks.ofNat 1 ∧
      (s'.mem H4MemLayout.b2ByteAcc).c0.val = (ext5WordList xs).getD (16 * q' + 2 * pCnt') 0 ∧
      (s'.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat (idx + 1) ∧
      SoteStreamInv tape domId (ext5WordList xs) q' pCnt' s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem SoteLoopUntouched ∧
      s'.mem H4MemLayout.subI2 = s.mem H4MemLayout.subI2 ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hwsLen := ext5WordList_length xs
  have hS := hsub; unfold emitSubChObsExt5 at hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, hc4⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, hc3⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, hc2⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨_, hc1⟩ := phaseSlice_seqEmit_split hS
  simp only [List.length_cons, List.length_nil,
    ↓reduceIte, Bool.false_eq_true, iIncMemTo, List.cons_append, List.nil_append,
    Nat.reduceAdd] at hc1 hc2 hc3 hc4
  have h0 := ext5WordList_getD xs hi (l := 0) (by decide)
  have h1 := ext5WordList_getD xs hi (l := 1) (by decide)
  have h2 := ext5WordList_getD xs hi (l := 2) (by decide)
  have h3 := ext5WordList_getD xs hi (l := 3) (by decide)
  have h4 := ext5WordList_getD xs hi (l := 4) (by decide)
  -- `b+27`: load `b2WCnt`; `b+28..29`: flush if full
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hc1, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  let s1 : FsmState := { s with step := s.step + 1, st := pcs.chObsExt5 + (27 + (0 + 1)), a0 := (s.mem H4MemLayout.b2WCnt).c0 }
  obtain ⟨q1, p1, f2, s2, hf2, hstep2, hst2, hp1, hcnt1, he2, hsote2, hnext2, hkept2, hr2⟩ :=
    elim_soteFlushIfFull (pc := pcs.chObsExt5 + 28) (s := s1) (by ps_at hc1, 1) (by ps_at hc1, 2) hfl rfl
      hsote.2.2.2.2.2.1 (b2NextHOk_preserved hnext (by dsimp only [s1]; omega) rfl) hsote (by omega)
      (by omega) hpcsFl hr1
  -- `b+30..37`: emit `(c0, c1)`
  obtain ⟨f3, s3, hf3, hstep3, hst3, ha3, he3, hsote3, hnext3, hkept3, hr3⟩ :=
    elim_soteEmitPair (pc := pcs.chObsExt5 + 30) true
      (by ps_at hc1, 3) (by ps_at hc1, 4) (by ps_at hc1, 5) (by ps_at hc1, 6) (by ps_at hc1, 7)
      ⟨by ps_at hc1, 8, by ps_at hc1, 9, by ps_at hc1, 10⟩
      hst2 hp1 hsote2
      (by rw [he2]; dsimp only [s1]; rw [he, show 16 * q1 + 2 * p1 = 5 * idx + 0 by omega, h0]; rfl)
      (by rw [he2]; dsimp only [s1]; rw [he, show 16 * q1 + 2 * p1 + 1 = 5 * idx + 1 by omega, h1]; rfl)
      hnext2 hr2
  rcases he3 rfl with ⟨he3c0, he3c1, he3c2⟩
  -- `b+38..39`: flush if full
  obtain ⟨q2, p2, f4, s4, hf4, hstep4, hst4, hp2, hcnt2, he4, hsote4, hnext4, hkept4, hr4⟩ :=
    elim_soteFlushIfFull (pc := pcs.chObsExt5 + 38) (by ps_at hc2, 0) (by ps_at hc2, 1) hfl hst3
      ha3 hnext3 hsote3 (by omega) (by omega) hpcsFl hr3
  -- `b+40..47`: emit `(c2, c3)`
  obtain ⟨f5, s5, hf5, hstep5, hst5, ha5, he5, hsote5, hnext5, hkept5, hr5⟩ :=
    elim_soteEmitPair (pc := pcs.chObsExt5 + 40) true
      (by ps_at hc2, 2) (by ps_at hc2, 3) (by ps_at hc2, 4) (by ps_at hc2, 5) (by ps_at hc2, 6)
      ⟨by ps_at hc2, 7, by ps_at hc2, 8, by ps_at hc2, 9⟩
      hst4 hp2 hsote4
      (by rw [he4, he3c0, he2]; dsimp only [s1]; rw [he, show 16 * q2 + 2 * p2 = 5 * idx + 2 by omega, h2]; rfl)
      (by rw [he4, he3c1, he2]; dsimp only [s1]; rw [he, show 16 * q2 + 2 * p2 + 1 = 5 * idx + 3 by omega, h3]; rfl)
      hnext4 hr4
  rcases he5 rfl with ⟨he5c0, _, _⟩
  -- `b+48..49`: flush if full before saving `c4`
  obtain ⟨q3, p3, f6, s6, hf6, hstep6, hst6, hp3, hcnt3, he6, hsote6, hnext6, hkept6, hr6⟩ :=
    elim_soteFlushIfFull (pc := pcs.chObsExt5 + 48) (by ps_at hc3, 0) (by ps_at hc3, 1) hfl hst5
      ha5 hnext5 hsote5 (by omega) (by omega) hpcsFl hr5
  -- `b+50..54`: `eRotate`, `storeA0 b2ByteAcc`, `storeImm subT1 1`, `incMemTo subI0 (b+16)`
  obtain ⟨f7, hf7, hr7⟩ := elim_eRotate (by rw [hst6]; ps_at hc3, 2) hr6
  obtain ⟨_, f8, hf8, hr8⟩ := elim_storeA0_abs (by ps_at hc3, 3) (gl_lt_order_of_le_65536 (by decide)) hr7
  dsimp only at hr8
  obtain ⟨_, f9, hf9, hr9⟩ := elim_storeImm_abs (by ps_at hc3, 4) (gl_lt_order_of_le_65536 (by decide)) hr8
  dsimp only at hr9
  obtain ⟨_, f10, hf10, hr10⟩ := elim_incMem (by ps_at hc4, 0) (by ps_at hc4, 1)
    (gl_lt_order_of_le_65536 (by decide)) hr9
  dsimp only at hr10
  have hkeep6 : ∀ a, SoteFlushUntouched a → s6.mem a = s.mem a := fun a ha => by
    rw [hkept6 a ha, hkept5 a ⟨ha.2.2.2.2.2.2.1, ha.2.2.2.2.1⟩,
      hkept4 a ha, hkept3 a ⟨ha.2.2.2.2.2.2.1, ha.2.2.2.2.1⟩, hkept2 a ha]
  have hi0_6 : (s6.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat idx := by
    rw [hkeep6 _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, hi0]
  refine ⟨q3, p3, f10, _, by omega, ?_, rfl, hp3, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr10⟩
  · dsimp only [s1] at hstep2 hstep3 hstep4 hstep5 hstep6 ⊢; omega
  · dsimp only; rw [mw_ne (by decide), mw_eq]; rfl
  · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]
    dsimp only [GoldilocksExt5.embed]
    rw [show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, he6, he5c0, he4, he3c2, he2]
    dsimp only [s1]
    rw [he, show 16 * q3 + 2 * p3 = 5 * idx + 4 by omega, h4]; rfl
  · dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
    rw [mw_ne (by decide), mw_ne (by decide), hi0_6, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
  · exact soteStreamInv_mem_congr hsote6
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)])
  · exact b2NextHOk_preserved hnext6 (by dsimp only; omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide)])
  · intro a ha; dsimp only
    rw [mw_ne ha.2.2.1, mw_ne ha.2.2.2.2, mw_ne ha.2.1, hkeep6 a ha.1]
  · dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
      hkeep6 _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]

/-- Helper 4 for `sub_chObsExt5`: `par = 1` iteration body (`b + 55 .. b + 84`), pairing
`(b2ByteAcc, c0)` directly (`pCnt < 8`), emitting `(c1, c2)` and `(c3, c4)`, setting `subT1 := 0`,
and incrementing `subI0` back to `b + 16`. -/
private theorem sub_chObsExt5_par1 {pcs : SubPc} {fuel domId q pCnt idx : Nat}
    {xs : Array GoldilocksExt5} {s : FsmState}
    (hsub : PhaseSlice table pcs.chObsExt5 (emitSubChObsExt5 pcs))
    (hfl : PhaseSlice table pcs.soteFlush (emitSubSoteFlush pcs))
    (hst : s.st = pcs.chObsExt5 + 55)
    (hi : idx < xs.size)
    (he : s.e = xs[idx]'hi)
    (hnext : B2NextHOk s)
    (hsote : SoteStreamInv tape domId (ext5WordList xs) q pCnt s)
    (hplt8 : pCnt < 8)
    (hcnt : 16 * q + 2 * pCnt + 1 = 5 * idx)
    (hodd : (s.mem H4MemLayout.b2ByteAcc).c0.val = (ext5WordList xs).getD (16 * q + 2 * pCnt) 0)
    (hi0 : (s.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat idx)
    (hpcs : pcs.chObsExt5 + 125 < Goldilocks.order)
    (hpcsFl : pcs.soteFlush + 28 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    ∃ q' pCnt' f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = pcs.chObsExt5 + 16 ∧
      pCnt' > 0 ∧ 16 * q' + 2 * pCnt' = 5 * (idx + 1) ∧
      (s'.mem H4MemLayout.subT1).c0 = Goldilocks.ofNat 0 ∧
      (s'.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat (idx + 1) ∧
      SoteStreamInv tape domId (ext5WordList xs) q' pCnt' s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem SoteLoopUntouched ∧
      s'.mem H4MemLayout.subI2 = s.mem H4MemLayout.subI2 ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  have hwsLen := ext5WordList_length xs
  have hS := hsub; unfold emitSubChObsExt5 at hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, hc9⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, hc8⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, hc7⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, hc6⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨_, hc5⟩ := phaseSlice_seqEmit_split hS
  simp only [List.length_cons, List.length_nil,
    ↓reduceIte, Bool.false_eq_true, iIncMemTo, List.cons_append, List.nil_append,
    Nat.reduceAdd] at hc5 hc6 hc7 hc8 hc9
  have h0 := ext5WordList_getD xs hi (l := 0) (by decide)
  have h1 := ext5WordList_getD xs hi (l := 1) (by decide)
  have h2 := ext5WordList_getD xs hi (l := 2) (by decide)
  have h3 := ext5WordList_getD xs hi (l := 3) (by decide)
  have h4 := ext5WordList_getD xs hi (l := 4) (by decide)
  rcases hsote with ⟨hd, hsz, _, hf, ht, hw, ⟨hpv, hpvLt, hhpv, hp0, hppos⟩, ⟨hCur, hcLt, hhc, hpid, hpk⟩⟩
  -- `b+55..62`: pack `(b2ByteAcc, c0)`, rotate `e` to `(c1, c2, c3, c4, c0)`, `b2WCnt += 2`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hc5, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨f2, hf2, hr2⟩ := elim_movA1 (by ps_at hc5, 1) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_loadA0_abs (by ps_at hc5, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨hpt, f4, hf4, hr4⟩ := elim_packValPair (by ps_at hc5, 3) hr3
  dsimp only at hpt hr4
  rw [hpid, gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at hpt
  have hvOdd : (s.mem H4MemLayout.b2ByteAcc).c0.toNat.toUInt64 = (s.mem H4MemLayout.b2ByteAcc).c0.val := by
    apply UInt64.toNat_inj.mp; rw [nat_toUInt64_toNat]
    exact Nat.mod_eq_of_lt (s.mem H4MemLayout.b2ByteAcc).c0.val.toBitVec.isLt
  have hvC0 : s.e.c0.toNat.toUInt64 = s.e.c0.val := by
    apply UInt64.toNat_inj.mp; rw [nat_toUInt64_toNat]
    exact Nat.mod_eq_of_lt s.e.c0.val.toBitVec.isLt
  rw [hvOdd, hvC0, hodd, he] at hpt
  obtain ⟨_, f5, hf5, hr5⟩ := elim_storeA0_abs (by ps_at hc5, 4) (gl_lt_order_of_le_65536 (by decide)) hr4
  dsimp only at hr5
  obtain ⟨f6, hf6, hr6⟩ := elim_eRotate (by ps_at hc5, 5) hr5
  dsimp only at hr6
  obtain ⟨_, f7, hf7, hr7⟩ := elim_loadA0_abs (by ps_at hc5, 6) (gl_lt_order_of_le_65536 (by decide)) hr6
  dsimp only at hr7
  obtain ⟨_, f8, hf8, hr8⟩ := elim_storeA0_abs (by ps_at hc5, 7) (gl_lt_order_of_le_65536 (by decide)) hr7
  dsimp only at hr8
  have ha0_8 : (memWrite s.mem H4MemLayout.b2PairId
      (GoldilocksExt5.embed (((s.mem H4MemLayout.b2PairId).c0.add Goldilocks.one).add (Goldilocks.ofNat 0)))
      H4MemLayout.b2WCnt).c0.add (Goldilocks.ofNat 2) = Goldilocks.ofNat (2 * (pCnt + 1)) := by
    rw [mw_ne (by decide), hw, gl_ofNat_add, show 2 * pCnt + 2 = 2 * (pCnt + 1) by omega]
  let m5 : Nat → GoldilocksExt5 := memWrite s.mem H4MemLayout.b2PairId
    (GoldilocksExt5.embed (((s.mem H4MemLayout.b2PairId).c0.add Goldilocks.one).add (Goldilocks.ofNat 0)))
  let s8 : FsmState :=
    { s with
      step := s.step + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, st := pcs.chObsExt5 + (55 + (7 + 1)),
      a0 := (m5 H4MemLayout.b2WCnt).c0.add (Goldilocks.ofNat 2),
      a1 := (s.mem H4MemLayout.b2ByteAcc).c0,
      e := ⟨s.e.c1, s.e.c2, s.e.c3, s.e.c4, ((s.mem H4MemLayout.b2PairId).c0.add Goldilocks.one).add (Goldilocks.ofNat 0)⟩,
      mem := memWrite m5 H4MemLayout.b2WCnt (GoldilocksExt5.embed ((m5 H4MemLayout.b2WCnt).c0.add (Goldilocks.ofNat 2))) }
  have hsote8 : SoteStreamInv tape domId (ext5WordList xs) q (pCnt + 1) s8 := by
    refine ⟨hd, hsz, by omega,
      by dsimp only [s8, m5]; rw [mw_ne (by decide), mw_ne (by decide), hf],
      by dsimp only [s8, m5]; rw [mw_ne (by decide), mw_ne (by decide), ht],
      by dsimp only [s8, m5]; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]; exact ha0_8,
      ⟨hpv, hpvLt, by dsimp only [s8, m5]; rw [mw_ne (by decide), mw_ne (by decide), hhpv], hp0, hppos⟩,
      ⟨hCur, hcLt, by dsimp only [s8, m5]; rw [mw_ne (by decide), mw_ne (by decide), hhc],
        by dsimp only [s8, m5]; rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
           rw [hpid, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add,
             show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, Nat.add_assoc],
        fun p hp => by
          by_cases hpeq : p = pCnt
          · rw [hpeq, hpt, show 16 * q + 2 * pCnt + 1 = 5 * idx + 0 by omega, h0]; rfl
          · exact hpk p (by omega)⟩⟩
  -- `b+63..64`: flush if full
  obtain ⟨q1, p1, f9, s9, hf9, hstep9, hst9, hp1, hcnt1, he9, hsote9, hnext9, hkept9, hr9⟩ :=
    elim_soteFlushIfFull (pc := pcs.chObsExt5 + 63) (s := s8)
      (by ps_at hc6, 0) (by ps_at hc6, 1) hfl rfl ha0_8
      (b2NextHOk_preserved hnext (by dsimp only [s8]; omega)
        (by dsimp only [s8, m5]; rw [mw_ne (by decide), mw_ne (by decide)]))
      hsote8 (by omega) (by omega) hpcsFl hr8
  -- `b+65..72`: emit `(c1, c2)`
  obtain ⟨f10, s10, hf10, hstep10, hst10, ha10, he10, hsote10, hnext10, hkept10, hr10⟩ :=
    elim_soteEmitPair (pc := pcs.chObsExt5 + 65) true
      (by ps_at hc6, 2) (by ps_at hc6, 3) (by ps_at hc6, 4) (by ps_at hc6, 5) (by ps_at hc6, 6)
      ⟨by ps_at hc6, 7, by ps_at hc6, 8, by ps_at hc6, 9⟩
      hst9 hp1 hsote9
      (by rw [he9]; dsimp only [s8]; rw [he, show 16 * q1 + 2 * p1 = 5 * idx + 1 by omega, h1]; rfl)
      (by rw [he9]; dsimp only [s8]; rw [he, show 16 * q1 + 2 * p1 + 1 = 5 * idx + 2 by omega, h2]; rfl)
      hnext9 hr9
  rcases he10 rfl with ⟨he10c0, he10c1, _⟩
  -- `b+73..74`: flush if full
  obtain ⟨q2, p2, f11, s11, hf11, hstep11, hst11, hp2, hcnt2, he11, hsote11, hnext11, hkept11, hr11⟩ :=
    elim_soteFlushIfFull (pc := pcs.chObsExt5 + 73) (by ps_at hc7, 0) (by ps_at hc7, 1) hfl hst10
      ha10 hnext10 hsote10 (by omega) (by omega) hpcsFl hr10
  -- `b+75..81`: emit `(c3, c4)`
  obtain ⟨f12, s12, hf12, hstep12, hst12, _, _, hsote12, hnext12, hkept12, hr12⟩ :=
    elim_soteEmitPair (pc := pcs.chObsExt5 + 75) false
      (by ps_at hc7, 2) (by ps_at hc7, 3) (by ps_at hc7, 4) (by ps_at hc7, 5) (by ps_at hc7, 6)
      ⟨by ps_at hc7, 7, by ps_at hc7, 8⟩
      hst11 hp2 hsote11
      (by rw [he11, he10c0, he9]; dsimp only [s8]; rw [he, show 16 * q2 + 2 * p2 = 5 * idx + 3 by omega, h3]; rfl)
      (by rw [he11, he10c1, he9]; dsimp only [s8]; rw [he, show 16 * q2 + 2 * p2 + 1 = 5 * idx + 4 by omega, h4]; rfl)
      hnext11 hr11
  simp only [Bool.false_eq_true, ↓reduceIte] at hst12
  -- `b+82..84`: `storeImm subT1 0`, `incMemTo subI0 (b+16)`
  obtain ⟨_, f13, hf13, hr13⟩ := elim_storeImm_abs (by rw [hst12]; ps_at hc8, 0)
    (gl_lt_order_of_le_65536 (by decide)) hr12
  obtain ⟨_, f14, hf14, hr14⟩ := elim_incMem (by ps_at hc9, 0) (by ps_at hc9, 1)
    (gl_lt_order_of_le_65536 (by decide)) hr13
  dsimp only at hr14
  have hkeep12 : ∀ a, SoteFlushUntouched a → s12.mem a = s.mem a := fun a ha => by
    rw [hkept12 a ⟨ha.2.2.2.2.2.2.1, ha.2.2.2.2.1⟩, hkept11 a ha,
      hkept10 a ⟨ha.2.2.2.2.2.2.1, ha.2.2.2.2.1⟩, hkept9 a ha]
    dsimp only [s8, m5]; rw [mw_ne ha.2.2.2.2.1, mw_ne ha.2.2.2.2.2.2.1]
  have hi0_12 : (s12.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat idx := by
    rw [hkeep12 _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, hi0]
  refine ⟨q2, p2 + 1, f14, _, by omega, ?_, rfl, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, hr14⟩
  · dsimp only [s8] at hstep9 hstep10 hstep11 hstep12 ⊢; omega
  · dsimp only; rw [mw_ne (by decide), mw_eq]; rfl
  · dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]
    rw [mw_ne (by decide), hi0_12, show Goldilocks.one = Goldilocks.ofNat 1 from rfl, gl_ofNat_add]
  · exact soteStreamInv_mem_congr hsote12
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)])
  · exact b2NextHOk_preserved hnext12 (by dsimp only; omega)
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide)])
  · intro a ha; dsimp only; rw [mw_ne ha.2.2.1, mw_ne ha.2.2.2.2, hkeep12 a ha.1]
  · dsimp only; rw [mw_ne (by decide), mw_ne (by decide),
      hkeep12 _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩]

/-- `sub_ch_obs_ext5`: hashes `xs : Array GoldilocksExt5` (`MemHasExt5Array s.mem src xs`)
under `blake2bDomainOfId domId` via direct `opChPackValPair` streaming and observes the
resulting 64-byte digest into `chPend0W`/`chPend1W`, matching
`observeTaggedWith blake2bWhirOracle` bit-for-bit!
Notice `hdisj : ∀ k < xs.size, SoteLoopUntouched (src + k)` allows `src = b2U32Buf`,
`oodVals`, `scCoeffs`, or any other scratch/WHIR buffer! -/
theorem sub_chObsExt5_spec {pcs : SubPc} {fuel retSt domId src : Nat}
    {xs : Array GoldilocksExt5} {chBase : V7Challenger} {pend : ChPend} {s : FsmState}
    (hsub : PhaseSlice table pcs.chObsExt5 (emitSubChObsExt5 pcs))
    (hfl : PhaseSlice table pcs.soteFlush (emitSubSoteFlush pcs))
    (hunp : PhaseSlice table pcs.b2UnpackRaw (emitSubB2UnpackRaw pcs))
    (hobs : PhaseSlice table pcs.chObsW8 (emitSubChObsW8 pcs))
    (hcp : PhaseSlice table pcs.copyW8 (emitSubCopyW8 pcs))
    (hfail : IsFailTrap table pcs.failPc)
    (hst : s.st = pcs.chObsExt5)
    (hzero : s.mem H4MemLayout.constZero = GoldilocksExt5.zero)
    (hx2 : s.mem H4MemLayout.constExtX2 = constExtX2Val)
    (hnext : B2NextHOk s)
    (hch : ChMemInv chBase pend s)
    (hdom : domId < numBlake2bDomains)
    (harg0 : s.mem H4MemLayout.arg0 = GoldilocksExt5.embed (Goldilocks.ofNat domId))
    (harg1 : (s.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat src)
    (harg2 : s.mem H4MemLayout.arg2 = GoldilocksExt5.embed (Goldilocks.ofNat xs.size))
    (hsz : 40 * xs.size < 2 ^ 32)
    (hsrc_lt : src + xs.size < Goldilocks.order)
    (hxs : MemHasExt5Array s.mem src xs)
    (hdisj : ∀ k < xs.size, SoteLoopUntouched (src + k))
    (hra : (s.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt)
    (hret : retSt < Goldilocks.order)
    (hpcs : pcs.chObsExt5 + 125 < Goldilocks.order)
    (hpcsFl : pcs.soteFlush + 28 < Goldilocks.order)
    (hpcsU : pcs.b2UnpackRaw + 24 < Goldilocks.order)
    (hpcsObs : pcs.chObsW8 + 9 < Goldilocks.order)
    (hfail_lt : pcs.failPc < Goldilocks.order)
    (hpcsCp : pcs.copyW8 + 14 < Goldilocks.order)
    (hrun : runWhirVerFsmFuel table pubIo memSize tape fuel s = some true) :
    let tagD := (blake2bDomainOfId domId).hashBytes (xs.foldl (fun buf x => x.pushBytes buf) ByteArray.empty)
    ∃ pend' f' s', f' < fuel ∧ s.step < s'.step ∧ s'.st = retSt ∧
      (match pend with
       | .empty => pend' = .one (digestToRawDig tagD)
       | .one ws0 => pend' = .two ws0 (digestToRawDig tagD)
       | .two _ _ => False) ∧
      ChMemInv chBase pend' s' ∧
      B2NextHOk s' ∧
      MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
      runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
  intro tagD
  have hS := hsub; unfold emitSubChObsExt5 at hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hS, _⟩ := phaseSlice_seqEmit_split hS
  obtain ⟨hc0, _⟩ := phaseSlice_seqEmit_split hS
  have hwsLen := ext5WordList_length xs
  rcases hnext with ⟨h0, hh0, hh0Bd⟩
  -- `b+0..15`: setup `subI2 := 5*n`, `b2IsFirst := 1`, `b2TLo := 0`, `b2HPrev := domId`,
  -- `b2HCur := h0`, `b2NextH := h0 + 26`, `b2PairId := 8*h0`, `b2WCnt := 0`, `subT1 := 0`, `subI0 := 0`
  obtain ⟨_, f1, hf1, hr1⟩ := elim_loadA0_abs (by rw [hst]; ps_at hc0, 0) (gl_lt_order_of_le_65536 (by decide)) hrun
  obtain ⟨f2, hf2, hr2⟩ := elim_regLin_a0 (by ps_at hc0, 1) hr1
  dsimp only at hr2
  obtain ⟨_, f3, hf3, hr3⟩ := elim_storeA0_abs (by ps_at hc0, 2) (gl_lt_order_of_le_65536 (by decide)) hr2
  dsimp only at hr3
  obtain ⟨_, f4, hf4, hr4⟩ := elim_storeImm_abs (by ps_at hc0, 3) (gl_lt_order_of_le_65536 (by decide)) hr3
  dsimp only at hr4
  obtain ⟨_, f5, hf5, hr5⟩ := elim_storeImm_abs (by ps_at hc0, 4) (gl_lt_order_of_le_65536 (by decide)) hr4
  dsimp only at hr5
  obtain ⟨_, f6, hf6, hr6⟩ := elim_loadE_abs (by ps_at hc0, 5) (gl_lt_order_of_le_65536 (by decide)) hr5
  dsimp only at hr6
  obtain ⟨_, f7, hf7, hr7⟩ := elim_storeE_abs (by ps_at hc0, 6) (gl_lt_order_of_le_65536 (by decide)) hr6
  dsimp only at hr7
  obtain ⟨_, f8, hf8, hr8⟩ := elim_loadA0_abs (by ps_at hc0, 7) (gl_lt_order_of_le_65536 (by decide)) hr7
  dsimp only at hr8
  obtain ⟨_, f9, hf9, hr9⟩ := elim_storeA0_abs (by ps_at hc0, 8) (gl_lt_order_of_le_65536 (by decide)) hr8
  dsimp only at hr9
  obtain ⟨_, f10, hf10, hr10⟩ := elim_storeA0_abs (by ps_at hc0, 9) (gl_lt_order_of_le_65536 (by decide)) hr9
  dsimp only at hr10
  obtain ⟨_, f11, hf11, hr11⟩ := elim_loadA0_abs (by ps_at hc0, 10) (gl_lt_order_of_le_65536 (by decide)) hr10
  dsimp only at hr11
  obtain ⟨f12, hf12, hr12⟩ := elim_regLin_a0 (by ps_at hc0, 11) hr11
  dsimp only at hr12
  obtain ⟨_, f13, hf13, hr13⟩ := elim_storeA0_abs (by ps_at hc0, 12) (gl_lt_order_of_le_65536 (by decide)) hr12
  dsimp only at hr13
  obtain ⟨_, f14, hf14, hr14⟩ := elim_storeImm_abs (by ps_at hc0, 13) (gl_lt_order_of_le_65536 (by decide)) hr13
  dsimp only at hr14
  obtain ⟨_, f15, hf15, hr15⟩ := elim_storeImm_abs (by ps_at hc0, 14) (gl_lt_order_of_le_65536 (by decide)) hr14
  dsimp only at hr15
  obtain ⟨_, f16, hf16, hr16⟩ := elim_storeImm_abs (by ps_at hc0, 15) (gl_lt_order_of_le_65536 (by decide)) hr15
  dsimp only at hr16
  have hstep16_lt : s.step + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 < 2 ^ 24 :=
    step_lt_2p24_of_accept hr16
  -- Element loop (`b + 16 .. b + 84`) by induction on remaining elements `rem = xs.size - i`:
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ xs.size) {q pCnt par fL : Nat} {sL : FsmState},
      sL.st = pcs.chObsExt5 + 16 →
      s.step < sL.step →
      sL.mem H4MemLayout.constZero = GoldilocksExt5.zero →
      sL.mem H4MemLayout.constExtX2 = constExtX2Val →
      (sL.mem H4MemLayout.arg1).c0 = Goldilocks.ofNat src →
      sL.mem H4MemLayout.arg2 = GoldilocksExt5.embed (Goldilocks.ofNat xs.size) →
      (sL.mem H4MemLayout.subI0).c0 = Goldilocks.ofNat (xs.size - rem) →
      (sL.mem H4MemLayout.subI2).c0 = Goldilocks.ofNat (5 * xs.size) →
      (sL.mem H4MemLayout.raL0).c0 = Goldilocks.ofNat retSt →
      MemHasExt5Array sL.mem src xs →
      B2NextHOk sL →
      ChMemInv chBase pend sL →
      SoteStreamInv tape domId (ext5WordList xs) q pCnt sL →
      par < 2 →
      (sL.mem H4MemLayout.subT1).c0 = Goldilocks.ofNat par →
      16 * q + 2 * pCnt + par = 5 * (xs.size - rem) →
      (par = 1 → pCnt < 8 ∧
        (sL.mem H4MemLayout.b2ByteAcc).c0.val = (ext5WordList xs).getD (16 * q + 2 * pCnt) 0) →
      (q = 0 ∨ pCnt > 0 ∨ par = 1) →
      MemKept s.mem sL.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧
        a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
        a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) →
      runWhirVerFsmFuel table pubIo memSize tape fL sL = some true →
      ∃ pend' f' s', f' < fL ∧ s.step < s'.step ∧ s'.st = retSt ∧
        (match pend with
         | .empty => pend' = .one (digestToRawDig tagD)
         | .one ws0 => pend' = .two ws0 (digestToRawDig tagD)
         | .two _ _ => False) ∧
        ChMemInv chBase pend' s' ∧
        B2NextHOk s' ∧
        MemKept s.mem s'.mem (fun a => ChUnchanged a ∧ a ≠ H4MemLayout.arg0 ∧ a ≠ H4MemLayout.arg1 ∧
          a ≠ H4MemLayout.raL2 ∧ a ≠ H4MemLayout.subI0 ∧ a ≠ H4MemLayout.subI2 ∧
          a ≠ H4MemLayout.subT0 ∧ a ≠ H4MemLayout.subT1 ∧ a ≠ H4MemLayout.subT2 ∧ a ≠ H4MemLayout.tmpSt) ∧
        runWhirVerFsmFuel table pubIo memSize tape f' s' = some true := by
    intro rem
    induction rem with
    | zero =>
      intro _ q pCnt par fL sL hstL hstepL hzL hx2L _ harg2L hi0L hi2L hraL _ hnextL hchL
        hsoteL hparL hparMemL hparCntL hparOddL hneL hkeptL hrL
      obtain ⟨_, fa, hfa, hra'⟩ := elim_loadE_abs (by rw [hstL]; ps_at hc0, 16) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, fb, hfb, hrb⟩ := elim_subMem_abs (by ps_at hc0, 17) (gl_lt_order_of_le_65536 (by decide)) hra'
      dsimp only at hrb
      obtain ⟨fc, hfc, hrc⟩ := elim_getE0 (by ps_at hc0, 18) hrb
      dsimp only at hrc
      obtain ⟨fd, hfd, hrd⟩ := elim_brEq_taken (by ps_at hc0, 19) (by omega)
        (by dsimp only [GoldilocksExt5.sub]; rw [harg2L, hi0L]; dsimp only [GoldilocksExt5.embed]; exact gl_sub_self _) hrc
      dsimp only at hrd
      let sFin : FsmState :=
        { sL with
          step := sL.step + 1 + 1 + 1 + 1, st := pcs.chObsExt5 + 85,
          a0 := (sL.mem H4MemLayout.arg2).c0.sub (sL.mem H4MemLayout.subI0).c0,
          e := (sL.mem H4MemLayout.arg2).sub (sL.mem H4MemLayout.subI0) }
      obtain ⟨pend', f', s', hf', hstep', hst', hpend', hch', hnext', hkept', hr'⟩ :=
        sub_chObsExt5_fin (s := sFin) hsub hunp hobs hcp hfail rfl hzL hx2L
          (b2NextHOk_preserved hnextL (by dsimp only [sFin]; omega) rfl)
          (chMemInv_mem_congr_core hchL (by dsimp only [sFin]; omega) (fun _ _ => rfl))
          hsoteL hparL hparMemL (by omega) hparOddL hneL hi2L hraL hret hpcs hpcsU hpcsObs hfail_lt hpcsCp hrd
      exact ⟨pend', f', s', by omega, by dsimp only [sFin] at hstep'; omega, hst', hpend', hch', hnext',
        fun a ha => (hkept' a ha).trans (hkeptL a ha), hr'⟩
    | succ r ih =>
      intro hrle q pCnt par fL sL hstL hstepL hzL hx2L harg1L harg2L hi0L hi2L hraL hxsL hnextL hchL
        hsoteL hparL hparMemL hparCntL hparOddL hneL hkeptL hrL
      set idx : Nat := xs.size - (r + 1)
      have hidx_lt : idx < xs.size := by omega
      obtain ⟨_, fa, hfa, hra'⟩ := elim_loadE_abs (by rw [hstL]; ps_at hc0, 16) (gl_lt_order_of_le_65536 (by decide)) hrL
      obtain ⟨_, fb, hfb, hrb⟩ := elim_subMem_abs (by ps_at hc0, 17) (gl_lt_order_of_le_65536 (by decide)) hra'
      dsimp only at hrb
      obtain ⟨fc, hfc, hrc⟩ := elim_getE0 (by ps_at hc0, 18) hrb
      dsimp only at hrc
      obtain ⟨fd, hfd, hrd⟩ := elim_brEq_notTaken (by ps_at hc0, 19) (by omega)
        (by dsimp only [GoldilocksExt5.sub]; rw [harg2L, hi0L]; dsimp only [GoldilocksExt5.embed]
            intro hzeroEq
            have hEq := (gl_sub_eq_zero_iff _ _).mp hzeroEq
            have hNat := congrArg Goldilocks.toNat hEq
            rw [gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega),
              gl_toNat_ofNat_lt (by unfold Goldilocks.order; omega)] at hNat
            omega) hrc
      dsimp only at hrd
      obtain ⟨_, fe, hfe, hre⟩ := elim_loadA0_abs (by ps_at hc0, 20) (gl_lt_order_of_le_65536 (by decide)) hrd
      dsimp only at hre
      obtain ⟨ff, hff, hrf⟩ := elim_movA1 (by ps_at hc0, 21) hre
      dsimp only at hrf
      obtain ⟨_, fg, hfg, hrg⟩ := elim_loadA0_abs (by ps_at hc0, 22) (gl_lt_order_of_le_65536 (by decide)) hrf
      dsimp only at hrg
      obtain ⟨fh, hfh, hrh⟩ := elim_regLin_a1 (by ps_at hc0, 23) hrg
      dsimp only at hrh
      have haddr : (((sL.mem H4MemLayout.subI0).c0.add (Goldilocks.ofNat 0)).add
          ((Goldilocks.ofNat 1).mul (sL.mem H4MemLayout.arg1).c0)).toNat = src + idx := by
        rw [hi0L, harg1L, gl_regLin_add, gl_toNat_ofNat_lt (by omega)]; omega
      obtain ⟨_, fi, hfi, hri⟩ := elim_loadE_idx (by ps_at hc0, 24) (by rw [haddr]; omega) hrh
      dsimp only at hri
      rw [Nat.zero_add, haddr, hxsL idx hidx_lt] at hri
      obtain ⟨_, fj, hfj, hrj⟩ := elim_loadA0_abs (by ps_at hc0, 25) (gl_lt_order_of_le_65536 (by decide)) hri
      dsimp only at hrj
      rcases (show par = 0 ∨ par = 1 by omega) with rfl | rfl
      · obtain ⟨fk, hfk, hrk⟩ := elim_brEq_notTaken (by ps_at hc0, 26) (by omega)
          (by dsimp only; rw [hparMemL]; exact gl_ofNat_ne_of_ne (by decide) (by decide) (by decide)) hrj
        dsimp only at hrk
        let s27 : FsmState :=
          { sL with
            step := sL.step + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, st := pcs.chObsExt5 + 27,
            a0 := (sL.mem H4MemLayout.subT1).c0, a1 := (sL.mem H4MemLayout.arg1).c0, e := xs[idx]'hidx_lt }
        obtain ⟨q', p', fN, sN, hfN, hstepN, hstN, hp'lt, hcnt', hpar', hodd', hi0', hsote', hnext', hkept', hki2', hrN⟩ :=
          sub_chObsExt5_par0 (s := s27) hsub hfl rfl hidx_lt rfl
            (b2NextHOk_preserved hnextL (by dsimp only [s27]; omega) rfl) hsoteL (by omega) hi0L hpcs hpcsFl hrk
        have hstepN' : s.step < sN.step := by dsimp only [s27] at hstepN; omega
        have hkeptAll : ∀ a, SoteLoopUntouched a → sN.mem a = sL.mem a := fun a ha => hkept' a ha
        obtain ⟨pend', f', s', hf', hstep', hst', hpend', hch', hnext'', hkept'', hr'⟩ :=
          ih (by omega) hstN hstepN'
            (by rw [hkeptAll _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, hzL])
            (by rw [hkeptAll _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, hx2L])
            (by rw [hkeptAll _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, harg1L])
            (by rw [hkeptAll _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, harg2L])
            (by rw [hi0', show idx + 1 = xs.size - r by omega])
            (by rw [hki2', hi2L])
            (by rw [hkeptAll _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, hraL])
            (fun k hk => by rw [hkeptAll _ (hdisj k hk), hxsL k hk])
            hnext'
            (chMemInv_mem_congr_core hchL (by dsimp only [s27] at hstepN; omega) (fun a ha => hkeptAll a (chCoreAddr_soteLoopUntouched ha)))
            hsote' (by decide) hpar' (by omega) (fun _ => ⟨hp'lt, hodd'⟩) (Or.inr (Or.inr rfl))
            (fun a ha => (hkeptAll a (soteLoopUntouched_of_chUnchanged ha.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.1)).trans (hkeptL a ha))
            hrN
        exact ⟨pend', f', s', by omega, hstep', hst', hpend', hch', hnext'', hkept'', hr'⟩
      · obtain ⟨fk, hfk, hrk⟩ := elim_brEq_taken (by ps_at hc0, 26) (by omega) hparMemL hrj
        dsimp only at hrk
        obtain ⟨hplt8, hoddL⟩ := hparOddL rfl
        let s55 : FsmState :=
          { sL with
            step := sL.step + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, st := pcs.chObsExt5 + 55,
            a0 := (sL.mem H4MemLayout.subT1).c0, a1 := (sL.mem H4MemLayout.arg1).c0, e := xs[idx]'hidx_lt }
        obtain ⟨q', p', fN, sN, hfN, hstepN, hstN, hp'pos, hcnt', hpar', hi0', hsote', hnext', hkept', hki2', hrN⟩ :=
          sub_chObsExt5_par1 (s := s55) hsub hfl rfl hidx_lt rfl
            (b2NextHOk_preserved hnextL (by dsimp only [s55]; omega) rfl) hsoteL hplt8 (by omega) hoddL hi0L hpcs hpcsFl hrk
        have hstepN' : s.step < sN.step := by dsimp only [s55] at hstepN; omega
        have hkeptAll : ∀ a, SoteLoopUntouched a → sN.mem a = sL.mem a := fun a ha => hkept' a ha
        obtain ⟨pend', f', s', hf', hstep', hst', hpend', hch', hnext'', hkept'', hr'⟩ :=
          ih (by omega) hstN hstepN'
            (by rw [hkeptAll _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, hzL])
            (by rw [hkeptAll _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, hx2L])
            (by rw [hkeptAll _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, harg1L])
            (by rw [hkeptAll _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, harg2L])
            (by rw [hi0', show idx + 1 = xs.size - r by omega])
            (by rw [hki2', hi2L])
            (by rw [hkeptAll _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, hraL])
            (fun k hk => by rw [hkeptAll _ (hdisj k hk), hxsL k hk])
            hnext'
            (chMemInv_mem_congr_core hchL (by dsimp only [s55] at hstepN; omega) (fun a ha => hkeptAll a (chCoreAddr_soteLoopUntouched ha)))
            hsote' (by decide) hpar' (by omega) (fun h => by omega) (Or.inr (Or.inl hp'pos))
            (fun a ha => (hkeptAll a (soteLoopUntouched_of_chUnchanged ha.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.1)).trans (hkeptL a ha))
            hrN
        exact ⟨pend', f', s', by omega, hstep', hst', hpend', hch', hnext'', hkept'', hr'⟩
  -- Invoke `hloop` on the post-setup state at `b + 16`:
  have hmem16_kept : ∀ (v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : GoldilocksExt5) (a : Nat),
      SoteLoopUntouched a →
      (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite s.mem
        H4MemLayout.subI2 v1) H4MemLayout.b2IsFirst v2) H4MemLayout.b2TLo v3)
        H4MemLayout.b2HPrev v4) H4MemLayout.b2HCur v5) H4MemLayout.b2NextH v6)
        H4MemLayout.b2PairId v7) H4MemLayout.b2WCnt v8) H4MemLayout.subT1 v9)
        H4MemLayout.subI0 v10) a = s.mem a := by
    intro _ _ _ _ _ _ _ _ _ _ a ha
    rw [mw_ne ha.2.2.1, mw_ne ha.2.2.2.2, mw_ne ha.1.2.2.2.2.1, mw_ne ha.1.2.2.2.2.2.2.1,
      mw_ne ha.1.1, mw_ne ha.1.2.2.2.2.2.1, mw_ne ha.1.2.2.1, mw_ne ha.1.2.2.2.1,
      mw_ne ha.1.2.1, mw_ne ha.2.2.2.1]
  have hh0_lt : h0 < 2 ^ 60 := by omega
  obtain ⟨pend', f', s', hf', hstep', hst', hpend', hch', hnext', hkept', hr'⟩ :=
    hloop xs.size (le_refl _) (q := 0) (pCnt := 0) (par := 0) rfl (by dsimp only; omega)
      (by dsimp only; rw [hmem16_kept _ _ _ _ _ _ _ _ _ _ _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, hzero])
      (by dsimp only; rw [hmem16_kept _ _ _ _ _ _ _ _ _ _ _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, hx2])
      (by dsimp only; rw [hmem16_kept _ _ _ _ _ _ _ _ _ _ _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, harg1])
      (by dsimp only; rw [hmem16_kept _ _ _ _ _ _ _ _ _ _ _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, harg2])
      (by dsimp only; rw [mw_eq]; dsimp only [GoldilocksExt5.embed]; rw [Nat.sub_self])
      (by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
            mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]
          dsimp only [GoldilocksExt5.embed]; rw [harg2]; dsimp only [GoldilocksExt5.embed]
          rw [gl_regLin_scale_self, show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero])
      (by dsimp only; rw [hmem16_kept _ _ _ _ _ _ _ _ _ _ _ ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide⟩, hra])
      (fun k hk => by dsimp only; rw [hmem16_kept _ _ _ _ _ _ _ _ _ _ _ (hdisj k hk), hxs k hk])
      ⟨h0 + 26, by
        dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]
        dsimp only [GoldilocksExt5.embed]
        rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hh0,
          show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero, gl_ofNat_add],
        by dsimp only; omega⟩
      (chMemInv_mem_congr_core hch (by dsimp only; omega) (fun a ha => by
        dsimp only; exact hmem16_kept _ _ _ _ _ _ _ _ _ _ a (chCoreAddr_soteLoopUntouched ha)))
      ⟨hdom, by omega, by decide,
        by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
              mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl,
        by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
              mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl,
        by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_eq]; rfl,
        ⟨domId, by unfold numBlake2bDomains Goldilocks.order at *; omega,
          by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
                mw_ne (by decide), mw_ne (by decide), mw_eq, mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), harg0]; rfl,
          fun _ => rfl, fun h => by omega⟩,
        ⟨h0, hh0_lt,
          by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide),
                mw_ne (by decide), mw_eq]
             apply congrArg GoldilocksExt5.embed
             rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hh0,
               show Goldilocks.ofNat 0 = Goldilocks.zero from rfl, gl_add_zero],
          by dsimp only; rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_eq]
             dsimp only [GoldilocksExt5.embed]
             rw [mw_ne (by decide), mw_eq]; dsimp only [GoldilocksExt5.embed]
             rw [mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), mw_ne (by decide), hh0,
               show Goldilocks.ofNat 0 = Goldilocks.zero from rfl]
             simp only [gl_add_zero]
             rw [gl_ofNat_mul, gl_ofNat_add]; congr 1; omega,
          fun p hp => by omega⟩⟩
      (by decide)
      (by dsimp only; rw [mw_ne (by decide), mw_eq]; rfl)
      (by omega) (fun h => by omega) (Or.inl rfl)
      (fun a ha => by dsimp only; exact hmem16_kept _ _ _ _ _ _ _ _ _ _ a (soteLoopUntouched_of_chUnchanged ha.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.1))
      hr16
  exact ⟨pend', f', s', by omega, hstep', hst', hpend', hch', hnext', hkept', hr'⟩

end SoteSubs

end Cryptix.CertiWHIR.Exec.WhirVerSchedule
