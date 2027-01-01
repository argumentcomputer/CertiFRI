import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Seed

/-! # Hop 3 batch challenger initialization

The initializer in `whir-prover/src/vm_stdlib.rs:1811–1865` saves its
return address, streams nine zero words and the seed bytes under the
batch absorb domain, then installs the digest handle and empty buffers.
This covers the return to the first observation in the caller.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pcs : Hop3B2SubPcs} {pc sp ret : Nat}

namespace Initialize

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp
private abbrev room (sp : Nat) := Ram.CALL_STACK_BASE ≤ sp ∧ sp + 5 < Ram.CALL_STACK_BASE + 32

private def copy (fromAddr toAddr : Nat) := emitLoadAbs fromAddr ++ emitStoreR0Abs toAddr
private def setImm (val addr : Nat) := [insMoviNat val] ++ emitStoreR0Abs addr
private def inc (addr : Nat) := emitLoadAbs addr ++ ([insAddi 1] ++ emitStoreR0Abs addr)
private def test (addr val target : Nat) := emitLoadAbs addr ++ emitBeqImm val target
private def readByte :=
  emitLoadAbs Ram.CH_TMP0 ++ ([insMovFromR0 1, insLoadMem 0] ++ emitStoreR0Abs Ram.ARG0)

private def header (p : Hop3B2SubPcs) : List VmInstr :=
  emitPushRa ++ (copy Ram.ARG0 Ram.CH_ABS_DOM ++ (copy Ram.ARG1 Ram.CH_SQZ_DOM ++
  (copy Ram.ARG2 Ram.CH_TMP0 ++ (copy Ram.ARG3 Ram.CH_TMP1 ++
  (copy Ram.CH_ABS_DOM Ram.ARG0 ++ ([insJal p.initPc] ++ setImm 0 Ram.CH_TMP2))))))

private def zeros (atPc : Nat) (p : Hop3B2SubPcs) : List VmInstr :=
  test Ram.CH_TMP2 9 (atPc + 24) ++ (emitB2PushValImm 0 p.pushValPc ++
    (inc Ram.CH_TMP2 ++ [insJmp atPc]))

private def bytes (atPc : Nat) (p : Hop3B2SubPcs) : List VmInstr :=
  test Ram.CH_TMP1 0 (atPc + 34) ++ (([insSubi 1] ++ emitStoreR0Abs Ram.CH_TMP1) ++
    (readByte ++ (inc Ram.CH_TMP0 ++ [insJal p.pushBytePc, insJmp atPc])))

private def finish (p : Hop3B2SubPcs) : List VmInstr :=
  [insJal p.finPc] ++ (copy Ram.RET0 Ram.CH_STATE_H ++
    (setImm 0 Ram.CH_ROUND_ID ++ (emitStoreR0Abs Ram.CH_SQZ_CTR ++
    (emitStoreR0Abs Ram.CH_DIRTY ++ (emitStoreR0Abs Ram.CH_PEND_LEN ++
    (setImm 8 Ram.CH_OUT_POS ++ emitPopRaAndRet))))))

private theorem exec_copy {a b : Nat} (ha : a < Goldilocks.order) (hb : b < Goldilocks.order)
    (h : CodeAt prog pc (copy a b)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 8) (fun _ => True)
      (fun s u => u.mem = memWrite s.mem b (GoldilocksExt5.embed (s.mem a).c0)) := by
  intro f s hp _ run
  obtain ⟨g, t, hg, ht, pt, et, rt⟩ :=
    exec_emitLoadAbs ha (codeAt_append_left h) f s hp trivial run
  obtain ⟨j, u, hj, hu, pu, eu, ru⟩ :=
    exec_emitStoreR0Abs hb (codeAt_append_right h) g t pt trivial rt
  exact ⟨j, u, hj.trans hg, ht.trans hu, pu, by rw [eu, et], ru⟩

private theorem exec_set {a v : Nat} (ha : a < Goldilocks.order)
    (h : CodeAt prog pc (setImm v a)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 6) (fun _ => True)
      (fun s u => u.mem = memWrite s.mem a (cell v) ∧ u.r0 = Goldilocks.ofNat v) := by
  intro f s hp _ run
  obtain ⟨g, t, hg, ht, pt, et, rt⟩ := exec_moviNat v (codeAt_head h) f s hp trivial run
  obtain ⟨j, u, hj, hu, pu, eu, ru⟩ :=
    exec_emitStoreR0Abs ha (codeAt_append_right h) g t pt trivial rt
  exact ⟨j, u, hj.trans hg, ht.trans hu, pu, by rw [eu, et]; exact ⟨rfl, rfl⟩, ru⟩

private theorem exec_inc {a v : Nat} (ha : a < Goldilocks.order)
    (h : CodeAt prog pc (inc a)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 9) (fun s => s.mem a = cell v)
      (fun s u => u.mem = memWrite s.mem a (cell (v+1))) := by
  intro f s hp hv run
  unfold inc at h
  obtain ⟨g, t, hg, ht, pt, et, rt⟩ :=
    exec_emitLoadAbs ha (codeAt_append_left h) f s hp trivial run
  obtain ⟨i, w, hi, hw, pw, ew, rw'⟩ :=
    exec_addi 1 (codeAt_head (codeAt_append_right h)) g t pt trivial rt
  obtain ⟨j, u, hj, hu, pu, eu, ru⟩ :=
    exec_emitStoreR0Abs ha (codeAt_tail (codeAt_append_right h)) i w pw trivial rw'
  refine ⟨j, u, hj.trans (hi.trans hg), ht.trans (hw.trans hu), pu, ?_, ru⟩
  rw [eu, ew, et, hv]
  change memWrite s.mem a (GoldilocksExt5.embed ((Goldilocks.ofNat v).add (Goldilocks.ofNat 1))) = _
  rw [gl_add_ofNat_eq]

private theorem exec_test {a v n dst : Nat} (ha : a < Goldilocks.order)
    (hd : dst < Goldilocks.order) (hn : n < Goldilocks.order) (hv : v < Goldilocks.order)
    (h : CodeAt prog pc (test a v dst)) :
    ExecLeadsP prog pubIo memSize tape pc (if n = v then dst else pc + 7)
      (fun s => s.mem a = cell n)
      (fun s u => u.mem = s.mem ∧ u.r0 = Goldilocks.ofNat n) := by
  intro f s hp val run
  unfold test at h
  obtain ⟨g, t, hg, ht, pt, et, rt⟩ :=
    exec_emitLoadAbs ha (codeAt_append_left h) f s hp trivial run
  obtain ⟨j, u, hj, hu, ru, cases'⟩ := exec_emitBeqImm_split hd (codeAt_append_right h) pt rt
  have r : t.r0 = Goldilocks.ofNat n := by rw [et, val]; rfl
  rcases cases' with ⟨eq, eu⟩ | ⟨ne, eu⟩
  · have e := gl_ofNat_inj_of_lt hn hv (r.symm.trans eq)
    exact ⟨j, u, hj.trans hg, ht.trans hu, by rw [ite_eq_left e, eu],
      by rw [eu, et, e]; exact ⟨rfl, rfl⟩, ru⟩
  · have e : n ≠ v := fun he => ne (he ▸ r)
    exact ⟨j, u, hj.trans hg, ht.trans hu, by rw [ite_eq_right e, eu]; rfl,
      by rw [eu]; exact ⟨by rw [et], r⟩, ru⟩

private theorem exec_readByte {addr b : Nat} (ha : addr < Goldilocks.order)
    (h : CodeAt prog pc readByte) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 10)
      (fun s => s.mem Ram.CH_TMP0 = cell addr ∧ s.mem addr = cell b)
      (fun s u => u.mem = memWrite s.mem Ram.ARG0 (cell b)) := by
  intro f s hp val run
  unfold readByte at h
  obtain ⟨c, cr⟩ := codeAt_split h (n := 3) rfl
  obtain ⟨g, t, hg, ht, pt, et, rt⟩ := exec_emitLoadAbs (by decide) c f s hp trivial run
  obtain ⟨i, w, hi, hw, pw, ew, ri⟩ :=
    exec_movFromR0 1 (by decide) (codeAt_head cr) g t pt trivial rt
  obtain ⟨j, u, hj, hu, pu, ⟨_, eu⟩, ru⟩ :=
    exec_loadMem (off := 0) (codeAt_head (codeAt_tail cr)) i w pw trivial ri
  obtain ⟨k, x, hk, hx, px, ex, rx⟩ := exec_emitStoreR0Abs (addr := Ram.ARG0)
    (by decide) (codeAt_append_right cr) j u pu trivial ru
  have r1 : w.r1 = Goldilocks.ofNat addr := by rw [ew, et, val.1]; rfl
  have wmem : w.mem = s.mem := by rw [ew, et]; rfl
  refine ⟨k, x, by omega, by omega, px, ?_, rx⟩
  rw [ex, eu, r1, gl_ofNat_zero, gl_add_zero, gl_toNat_ofNat_of_lt ha, wmem, val.2]
  rfl

private def fixed (sp a : Nat) : Prop :=
  (10 ≤ a ∧ a < sp ∧ a < 42) ∨ (76 ≤ a ∧ a ≤ 77) ∨ (a = 42 ∨ StdRam.APP_BASE ≤ a)

private def held (sp a : Nat) : Prop := fixed sp a ∨ a = Ram.CH_TMP0 ∨ a = Ram.CH_TMP1

private theorem untouched {a : Nat} (ha : fixed sp a ∨ (83 ≤ a ∧ a ≤ 85)) :
    ¬ B2PushWordFootprint sp a := by
  unfold fixed StdRam.APP_BASE at ha
  intro hw
  unfold B2PushWordFootprint B2PushByteFootprint B2StreamFootprint at hw
  dsimp only [Ram.B2_NEXT_H, Ram.SCRATCH0, Ram.RET0, Ram.B2_S0, Ram.B2_S1, StdRam.S14,
    Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_LAST_H,
    Ram.BLK_WORD_IDX, Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_BYTE_MUL,
    Ram.BLK_TMP, Ram.BLK_W, Ram.ARG0, Ram.SP, Ram.CALL_STACK_BASE, StdRam.S15,
    StdRam.S12, StdRam.S13] at hw
  omega

private theorem held_safe {a : Nat} (ha : held sp a) : ¬ B2PushWordFootprint sp a := by
  rcases ha with h | rfl | rfl
  · exact untouched (.inl h)
  · exact untouched (.inr (by decide))
  · exact untouched (.inr (by decide))

private theorem hold {m m' : Mem}
    (keep : MemAgreeOn (fun a => a ≠ Ram.SP ∧ ¬ B2StreamFootprint a ∧
      ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE + 32)) m m') :
    MemAgreeOn (held sp) m m' := by
  intro a ha
  have ok := held_safe ha
  unfold B2PushWordFootprint B2PushByteFootprint at ok
  exact keep a (by tauto)

private theorem retain {m m' : Mem} {bs : List UInt8} (h : B2StreamInv tape m 14 bs)
    (frame : ∀ a, a < 76 → m' a = m a) : B2StreamInv tape m' 14 bs := by
  apply b2StreamInv_congr_blk _ h
  intro a ha
  apply frame
  dsimp only [Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_WORD_IDX,
    Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_BYTE_MUL, Ram.BLK_TMP, Ram.BLK_W] at ha
  omega


private theorem exec_zeros (sub : Hop3B2SubsCode prog pcs) (space : room sp)
    (ord : pc + 24 < Goldilocks.order) (code : CodeAt prog pc (zeros pc pcs))
    (n i : Nat) (sum : i + n = 9) (seen : List UInt8) (sz : seen.length + 8*n = 72) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 24)
      (fun s => stack s.mem sp ∧ s.mem Ram.CH_TMP2 = cell i ∧
        8 * (handle s.mem + 208*n) + 8 < Goldilocks.order ∧ B2StreamInv tape s.mem 14 seen)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 208*n ∧
        B2StreamInv tape u.mem 14 (seen ++ List.replicate (8*n) 0) ∧ MemAgreeOn (held sp) s.mem u.mem) := by
  unfold zeros at code
  obtain ⟨ct, cr⟩ := codeAt_split code (n := 7) rfl
  obtain ⟨cp, cr'⟩ := codeAt_split cr (n := 7) rfl
  obtain ⟨ci, cj⟩ := codeAt_split cr' (n := 9) rfl
  induction n generalizing i seen with
  | zero =>
    intro fuel s hp start run
    obtain ⟨f, t, hf, ht, pt, ⟨mt, _⟩, rt⟩ :=
      exec_test (a := Ram.CH_TMP2) (v := 9) (n := i) (by decide) ord
        (by rw [gl_order_val]; omega) (by decide) ct fuel s hp start.2.1 run
    rw [ite_eq_left (show i = 9 by omega)] at pt
    refine ⟨f, t, hf, ht, pt, ?_, rt⟩
    dsimp only
    rw [mt, Nat.mul_zero, List.replicate_zero, List.append_nil]
    exact ⟨start.1, le_rfl, start.2.2.2, memAgreeOn_refl⟩
  | succ n ih =>
    intro fuel s hp start run
    obtain ⟨f, t, hf, ht, pt, ⟨mt, _⟩, rt⟩ :=
      exec_test (a := Ram.CH_TMP2) (v := 9) (n := i) (by decide) ord
        (by rw [gl_order_val]; omega) (by decide) ct fuel s hp start.2.1 run
    rw [ite_eq_right (show i ≠ 9 by omega)] at pt
    obtain ⟨g, u, hg, hu, pu, ⟨su, cost, stream, keep⟩, ru⟩ :=
      exec_emitB2PushValImm (v := 0) (sp := sp) (domId := 14) (bs := seen)
        (by decide) (by omega) sub.pushValOrd sub.pushUWOrd sub.pushBOrd sub.flushOrd sub.zeroOrd
        sub.feed8Ord sub.feed5Ord space.1 space.2 (by omega) cp sub.cPushVal sub.cPushUW sub.cPushB
        sub.cFlush sub.cZero sub.cFeed8 sub.cFeed5 f t pt
        (by dsimp only; rw [mt]; exact ⟨start.1, by have := start.2.2.1; unfold handle at this; omega, start.2.2.2⟩) rt
    have count : u.mem Ram.CH_TMP2 = cell i := by
      rw [keep _ (untouched (.inr (by decide))), mt, start.2.1]
    obtain ⟨j, v, hj, hv, pv, mv, rv⟩ :=
      exec_inc (a := Ram.CH_TMP2) (v := i) (by decide) ci g u pu count ru
    obtain ⟨k, w, hk, hw, pw, ew, rk⟩ :=
      exec_jmp (target := pc) (by omega) (codeAt_head cj) j v pv trivial rv
    have mw : w.mem = memWrite u.mem Ram.CH_TMP2 (cell (i+1)) := by rw [ew]; exact mv
    have low : ∀ a, a < 76 → w.mem a = u.mem a := by
      intro a ha
      rw [mw, memWrite_ne (by unfold Ram.CH_TMP2; omega)]
    have charged : handle w.mem ≤ handle s.mem + 208 := by
      rw [mt] at cost
      unfold handle
      rw [low _ (by decide)]
      exact cost
    obtain ⟨l, x, hl, hx, px, ⟨sx, spent, stream', keep'⟩, rx⟩ :=
      ih (i+1) (by omega) (seen ++ Wire.encU64 0)
        (by rw [List.length_append, show (Wire.encU64 0).length = 8 by rfl]; omega)
        k w pw ⟨by unfold stack; rw [low _ (by decide)]; exact su,
          by rw [mw, memWrite_same], by have := start.2.2.1; omega, retain stream low⟩ rk
    refine ⟨l, x, by omega, by omega, px, ⟨sx, by omega, ?_, ?_⟩, rx⟩
    · rw [show 8*(n+1) = 8 + 8*n by omega, List.replicate_add, ← List.append_assoc]
      exact stream'
    · intro a ha
      have ne : a ≠ Ram.CH_TMP2 := by
        unfold held fixed StdRam.APP_BASE Ram.CH_TMP0 Ram.CH_TMP1 at ha
        unfold Ram.CH_TMP2
        omega
      rw [keep' _ ha, mw, memWrite_ne ne, keep _ (held_safe ha), mt]


private theorem sub_one (n : Nat) :
    (Goldilocks.ofNat (n+1)).sub (Goldilocks.ofNat 1) = Goldilocks.ofNat n := by
  apply toZMod_injective
  rw [gl_toZMod_sub, toZMod_ofNat, toZMod_ofNat, toZMod_ofNat]
  push_cast
  ring

private def inputBytes (m : Mem) (base : Nat) (bs : List UInt8) : Prop :=
  ∀ i (hi : i < bs.length), m (base+i) = cell (bs[i]'hi).toNat

private theorem exec_bytes (sub : Hop3B2SubsCode prog pcs) (space : room sp)
    (ord : pc + 34 < Goldilocks.order) (code : CodeAt prog pc (bytes pc pcs))
    (bs seen : List UInt8) (base : Nat) (lo : StdRam.APP_BASE ≤ base)
    (limit : base + bs.length ≤ 489) (sz : seen.length + bs.length = 161) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 34)
      (fun s => stack s.mem sp ∧ s.mem Ram.CH_TMP0 = cell base ∧
        s.mem Ram.CH_TMP1 = cell bs.length ∧ inputBytes s.mem base bs ∧
        8 * (handle s.mem + 26*bs.length) + 8 < Goldilocks.order ∧ B2StreamInv tape s.mem 14 seen)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 26*bs.length ∧
        B2StreamInv tape u.mem 14 (seen ++ bs) ∧ MemAgreeOn (fixed sp) s.mem u.mem) := by
  unfold bytes at code
  obtain ⟨ct, cr⟩ := codeAt_split code (n := 7) rfl
  obtain ⟨cd, cr'⟩ := codeAt_split cr (n := 6) rfl
  obtain ⟨cb, tail⟩ := codeAt_split cr' (n := 10) rfl
  obtain ⟨ci, cj⟩ := codeAt_split tail (n := 9) rfl
  induction bs generalizing seen base with
  | nil =>
    intro fuel s hp start run
    obtain ⟨f, t, hf, ht, pt, ⟨mt, _⟩, rt⟩ :=
      exec_test (a := Ram.CH_TMP1) (v := 0) (n := 0) (by decide) ord
        (by decide) (by decide) ct fuel s hp start.2.2.1 run
    refine ⟨f, t, hf, ht, pt, ?_, rt⟩
    dsimp only
    rw [mt, List.append_nil]
    exact ⟨start.1, le_rfl, start.2.2.2.2.2, memAgreeOn_refl⟩
  | cons b bs ih =>
    intro fuel s hp start run
    obtain ⟨ss, ptr, rem, data, budget, stream⟩ := start
    simp only [List.length_cons] at sz limit rem budget
    obtain ⟨f, t, hf, ht, pt, ⟨mt, r0⟩, rt⟩ :=
      exec_test (a := Ram.CH_TMP1) (v := 0) (n := bs.length+1) (by decide) ord
        (by rw [gl_order_val]; omega) (by decide) ct fuel s hp rem run
    rw [ite_eq_right (Nat.succ_ne_zero _)] at pt
    obtain ⟨g, u, hg, hu, pu, eu, ru⟩ := exec_subi 1 (codeAt_head cd) f t pt trivial rt
    obtain ⟨j, v, hj, hv, pv, ev, rv⟩ := exec_emitStoreR0Abs (addr := Ram.CH_TMP1)
      (by decide) (codeAt_append_right cd) g u pu trivial ru
    have mv : v.mem = memWrite s.mem Ram.CH_TMP1 (cell bs.length) := by
      rw [ev, eu, mt, r0, sub_one]
    have db : v.mem base = cell b.toNat := by
      rw [mv, memWrite_ne (by unfold StdRam.APP_BASE at lo; unfold Ram.CH_TMP1; omega)]
      exact data 0 (by simp)
    obtain ⟨k, w, hk, hw, pw, mw, rk⟩ := exec_readByte (addr := base) (b := b.toNat)
      (by rw [gl_order_val]; omega) cb j v pv
      ⟨by rw [mv, memWrite_ne (by decide), ptr], db⟩ rv
    obtain ⟨l, x, hl, hx, px, mx, rx⟩ := exec_inc (a := Ram.CH_TMP0) (v := base)
      (by decide) ci k w pw
      (by dsimp only; rw [mw, memWrite_ne (by decide), mv, memWrite_ne (by decide), ptr]) rk
    obtain ⟨q, y, hq, hy, py, ey, ry⟩ := exec_jal (target := pcs.pushBytePc)
      (by have := sub.pushBOrd; omega) (codeAt_head cj) l x px trivial rx
    have my : y.mem = memWrite (memWrite (memWrite s.mem Ram.CH_TMP1 (cell bs.length))
        Ram.ARG0 (cell b.toNat)) Ram.CH_TMP0 (cell (base+1)) := by rw [ey, mx, mw, mv]
    have low : ∀ a, a < 76 → y.mem a = s.mem a := by
      intro a ha
      rw [my, memWrite_ne (by unfold Ram.CH_TMP0; omega),
        memWrite_ne (by unfold Ram.ARG0; omega), memWrite_ne (by unfold Ram.CH_TMP1; omega)]
    have spY : stack y.mem sp := by unfold stack; rw [low _ (by decide)]; exact ss
    have arg : y.mem Ram.ARG0 = cell b.toNat := by rw [my, memWrite_ne (by decide), memWrite_same]
    have charge : 8 * (handle y.mem + 26) + 8 < Goldilocks.order := by
      unfold handle
      rw [low _ (by decide)]
      unfold handle at budget
      omega
    obtain ⟨r, z, hr, hz, pz, ⟨sz', _, cost, stream', keep⟩, rz⟩ :=
      exec_subB2PushByte (retPc := pc + 33) (sp := sp) (domId := 14) (b := b.toNat) (bs := seen)
        (by omega) sub.pushBOrd sub.flushOrd sub.zeroOrd sub.feed8Ord sub.feed5Ord
        space.1 (by have := space.2; omega) b.toBitVec.isLt (by omega)
        sub.cPushB sub.cFlush sub.cZero sub.cFeed8 sub.cFeed5 q y py
        ⟨by rw [ey], spY, arg, charge, retain stream low⟩ ry
    obtain ⟨r', z', hr', hz', pz', ez', rz'⟩ := exec_jmp (target := pc) (by omega)
      (codeAt_head (codeAt_tail cj)) r z pz trivial rz
    have saved : MemAgreeOn (held sp) y.mem z'.mem := by
      intro a ha
      rw [ez']
      exact keep a (fun h => held_safe ha (.inl h))
    have frame : MemAgreeOn (fixed sp) s.mem z'.mem := by
      intro a ha
      have h := ha
      unfold fixed StdRam.APP_BASE at h
      rw [saved a (.inl ha), my, memWrite_ne (by unfold Ram.CH_TMP0; omega),
        memWrite_ne (by unfold Ram.ARG0; omega), memWrite_ne (by unfold Ram.CH_TMP1; omega)]
    have data' : inputBytes z'.mem (base+1) bs := by
      intro a ha
      rw [frame _ (.inr (.inr (by omega))), show base + 1 + a = base + (a+1) by omega]
      exact data (a+1) (by simp [ha])
    have spent : handle z'.mem ≤ handle s.mem + 26 := by
      rw [low _ (by decide)] at cost
      rw [ez']
      exact cost
    rw [UInt8.ofNat_toNat] at stream'
    obtain ⟨f', out, hf', ho, po, ⟨so, finalCost, finalStream, finalFrame⟩, ro⟩ :=
      ih (seen ++ [b]) (base + 1) (by omega) (by omega)
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) r' z' pz'
        ⟨by rw [ez']; exact sz',
         by rw [saved _ (.inr (.inl rfl)), my, memWrite_same],
         by rw [saved _ (.inr (.inr rfl)), my, memWrite_ne (by decide),
           memWrite_ne (by decide), memWrite_same], data', by omega, by rw [ez']; exact stream'⟩ rz'
    rw [List.append_assoc] at finalStream
    exact ⟨f', out, by omega, by omega, po,
      ⟨so, by rw [List.length_cons]; omega, finalStream, memAgreeOn_trans frame finalFrame⟩, ro⟩


private theorem exec_header {fri : FriParams} (sub : Hop3B2SubsCode prog pcs)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (ord : pc + 61 < Goldilocks.order) (code : CodeAt prog pc (header pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 61)
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧ Hop3Phase3SeedArgs s.mem fri)
      (fun s u => stack u.mem (sp+1) ∧ u.mem sp = cell ret ∧
        u.mem Ram.CH_ABS_DOM = cell 14 ∧ u.mem Ram.CH_SQZ_DOM = cell 15 ∧
        u.mem Ram.CH_TMP0 = cell Hop3ProdRam.seedBytes ∧ u.mem Ram.CH_TMP1 = cell 89 ∧
        u.mem Ram.CH_TMP2 = cell 0 ∧ B2StreamInv tape u.mem 14 [] ∧
        handle u.mem = handle s.mem ∧ MemAgreeOn (fun a => a = 42 ∨ StdRam.APP_BASE ≤ a) s.mem u.mem) := by
  unfold header at code
  obtain ⟨cp, c1⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨ca, c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨cb, c3⟩ := codeAt_split c2 (n := 8) rfl
  obtain ⟨cc, c4⟩ := codeAt_split c3 (n := 8) rfl
  obtain ⟨cd, c5⟩ := codeAt_split c4 (n := 8) rfl
  obtain ⟨ce, c6⟩ := codeAt_split c5 (n := 8) rfl
  obtain ⟨cj, cz⟩ := codeAt_split c6 (n := 1) rfl
  intro fuel s hp ⟨ra, ss, args⟩ run
  obtain ⟨f0, t0, l0, h0, p0, m0, r0⟩ :=
    exec_emitPushRa_at (retPc := ret) lo (by omega) cp fuel s hp ⟨ra, ss⟩ run
  have spLo : 10 ≤ sp := lo
  have spHi : sp < 42 := by unfold Ram.CALL_STACK_BASE at hi; omega
  have app (a : Nat) (ha : 42 ≤ a) : t0.mem a = s.mem a := by
    rw [m0, memWrite_ne (by omega), memWrite_ne (by unfold Ram.SP; omega)]
  obtain ⟨f1, t1, l1, h1, p1, m1, r1⟩ := exec_copy (by decide) (by decide) ca f0 t0 p0 trivial r0
  rw [app _ (by decide), args.absorb] at m1
  obtain ⟨f2, t2, l2, h2, p2, m2, r2⟩ := exec_copy (by decide) (by decide) cb f1 t1 p1 trivial r1
  rw [m1, memWrite_ne (by decide), app _ (by decide), args.squeeze] at m2
  obtain ⟨f3, t3, l3, h3, p3, m3, r3⟩ := exec_copy (by decide) (by decide) cc f2 t2 p2 trivial r2
  rw [m2, memWrite_ne (by decide), memWrite_ne (by decide), app _ (by decide), args.base] at m3
  obtain ⟨f4, t4, l4, h4, p4, m4, r4⟩ := exec_copy (by decide) (by decide) cd f3 t3 p3 trivial r3
  rw [m3, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide),
    app _ (by decide), args.len] at m4
  obtain ⟨f5, t5, l5, h5, p5, m5, r5⟩ := exec_copy (by decide) (by decide) ce f4 t4 p4 trivial r4
  rw [m4, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same] at m5
  obtain ⟨f6, t6, l6, h6, p6, e6, r6⟩ := exec_jal (target := pcs.initPc)
    (by have := sub.initOrd; omega) (codeAt_head cj) f5 t5 p5 trivial r5
  have m6 : t6.mem = t5.mem := by rw [e6]
  have same (a : Nat) (ha : a < 76 ∨ (a = 42 ∨ StdRam.APP_BASE ≤ a)) : t6.mem a = t0.mem a := by
    unfold StdRam.APP_BASE at ha
    rw [m6, m5, memWrite_ne (by unfold Ram.ARG0; omega), memWrite_ne (by unfold Ram.CH_TMP1; omega),
      memWrite_ne (by unfold Ram.CH_TMP0; omega), memWrite_ne (by unfold Ram.CH_SQZ_DOM; omega),
      memWrite_ne (by unfold Ram.CH_ABS_DOM; omega)]
  have ss6 : stack t6.mem (sp+1) := by
    unfold stack
    rw [same _ (.inl (by decide)), m0, memWrite_ne (by unfold Ram.SP; omega), memWrite_same]
  obtain ⟨f7, t7, l7, h7, p7, ⟨stream, sp7, next7, frame⟩, r7⟩ :=
    exec_subB2Init_keepB2N (retPc := pc+55) (sp := sp+1) (domId := 14)
      (by omega) sub.initOrd sub.zeroOrd (by decide) (by omega) (by omega) sub.cZero sub.cInit
      f6 t6 p6 ⟨by rw [e6], by rw [m6, m5, memWrite_same]; rfl, ss6⟩ r6
  obtain ⟨f8, t8, l8, h8, p8, ⟨m8, _⟩, r8⟩ :=
    exec_set (by decide) cz f7 t7 p7 trivial r7
  have low : ∀ a, a < 76 → t8.mem a = t7.mem a := by
    intro a ha
    rw [m8, memWrite_ne (by unfold Ram.CH_TMP2; omega)]
  have saved : MemAgreeOn (held (sp+1)) t6.mem t8.mem := by
    intro a ha
    have ne : a ≠ Ram.CH_TMP2 := by
      unfold held fixed StdRam.APP_BASE Ram.CH_TMP0 Ram.CH_TMP1 at ha
      unfold Ram.CH_TMP2
      omega
    rw [m8, memWrite_ne ne, hold frame a ha]
  refine ⟨f8, t8, by omega, by omega, p8, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, retain stream low, ?_, ?_⟩, r8⟩
  · unfold stack
    rw [low _ (by decide), sp7]; exact ss6
  · rw [saved _ (.inl (.inl ⟨spLo, by omega, spHi⟩)), same _ (.inl (by omega)), m0, memWrite_same]
  · rw [saved _ (.inl (.inr (.inl (by decide)))), m6, m5]; rfl
  · rw [saved _ (.inl (.inr (.inl (by decide)))), m6, m5]; rfl
  · rw [saved _ (.inr (.inl rfl)), m6, m5]; rfl
  · rw [saved _ (.inr (.inr rfl)), m6, m5]; rfl
  · rw [m8, memWrite_same]
  · unfold handle
    rw [low _ (by decide), next7, same _ (.inl (by decide)), m0,
      memWrite_ne (by unfold Ram.B2_NEXT_H; omega), memWrite_ne (by decide)]
  · intro a ha
    rw [saved _ (.inl (.inr (.inr ha))), same _ (.inr ha), app _ (by unfold StdRam.APP_BASE at ha; omega)]

end Initialize

/-- Exact initializer body. Both loop branches target the first
instruction of the next block. -/
def emitSubChInitFromBytes (pc : Nat) (pcs : Hop3B2SubPcs) : List VmInstr :=
  Initialize.header pcs ++ (Initialize.zeros (pc+61) pcs ++
    (Initialize.bytes (pc+85) pcs ++ Initialize.finish pcs))

theorem emitSubChInitFromBytes_length (pc : Nat) (pcs : Hop3B2SubPcs) :
    (emitSubChInitFromBytes pc pcs).length = 165 := by rfl

/-- At initialization, no pending bytes or squeeze words are live.
The handle indexes the actual digest table on this execution's tape. -/
structure Hop3Phase3Initialized (tape : VmTape) (m : Nat → GoldilocksExt5) (fri : FriParams) : Prop where
  absorb : m Ram.CH_ABS_DOM = GoldilocksExt5.embed (Goldilocks.ofNat 14)
  squeeze : m Ram.CH_SQZ_DOM = GoldilocksExt5.embed (Goldilocks.ofNat 15)
  state : tape.b2Table (m Ram.CH_STATE_H).c0.toNat =
    (V7Challenger.init (v7BatchSeedBytes 0 fri) .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch).state
  round : m Ram.CH_ROUND_ID = GoldilocksExt5.embed (Goldilocks.ofNat 0)
  ctr : m Ram.CH_SQZ_CTR = GoldilocksExt5.embed (Goldilocks.ofNat 0)
  dirty : m Ram.CH_DIRTY = GoldilocksExt5.embed (Goldilocks.ofNat 0)
  pending : m Ram.CH_PEND_LEN = GoldilocksExt5.embed (Goldilocks.ofNat 0)
  output : m Ram.CH_OUT_POS = GoldilocksExt5.embed (Goldilocks.ofNat 8)

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.emitSubChInitFromBytes_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms emitSubChInitFromBytes_length

namespace Initialize

private theorem digest_eq (seed : ByteArray) :
    Blake2b.hashWithInit (blake2bDomainH0 14) ⟨(List.replicate 72 0 ++ seed.data.toList).toArray⟩ =
      (V7Challenger.init seed .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch).state := by
  have msg : (⟨(List.replicate 72 0 ++ seed.data.toList).toArray⟩ : ByteArray) =
      pushDigest64 (pushU64LE ByteArray.empty 0) V7Challenger.zeroDigest ++ seed := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [ByteArray.data_append, Array.toList_append, List.toList_toArray]
    rfl
  rw [msg]
  rfl

private theorem exec_zero {a : Nat} (ha : a < Goldilocks.order)
    (code : CodeAt prog pc (emitStoreR0Abs a)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+5) (fun s => s.r0 = Goldilocks.ofNat 0)
      (fun s u => u.mem = memWrite s.mem a (cell 0) ∧ u.r0 = Goldilocks.ofNat 0) := by
  intro f s hp hz run
  obtain ⟨g, t, hg, ht, pt, et, rt⟩ := exec_emitStoreR0Abs ha code f s hp trivial run
  exact ⟨g, t, hg, ht, pt, by rw [et, hz]; exact ⟨rfl, rfl⟩, rt⟩

private theorem exec_finish {fri : FriParams} (sub : Hop3B2SubsCode prog pcs)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (ord : pc + 46 < Goldilocks.order) (retOrd : ret < Goldilocks.order)
    (code : CodeAt prog pc (finish pcs)) :
    ExecLeadsP prog pubIo memSize tape pc ret
      (fun s => stack s.mem (sp+1) ∧ s.mem sp = cell ret ∧
        s.mem Ram.CH_ABS_DOM = cell 14 ∧ s.mem Ram.CH_SQZ_DOM = cell 15 ∧
        8 * handle s.mem + 8 < Goldilocks.order ∧
        B2StreamInv tape s.mem 14 (List.replicate 72 0 ++ (v7BatchSeedBytes 0 fri).data.toList))
      (fun s u => Hop3Phase3Initialized tape u.mem fri ∧ stack u.mem sp ∧
        handle u.mem = handle s.mem + 26 ∧ MemAgreeOn (fun a => a = 42 ∨ StdRam.APP_BASE ≤ a) s.mem u.mem) := by
  unfold finish at code
  obtain ⟨cj, c1⟩ := codeAt_split code (n := 1) rfl
  obtain ⟨cc, c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨cr, c3⟩ := codeAt_split c2 (n := 6) rfl
  obtain ⟨cs, c4⟩ := codeAt_split c3 (n := 5) rfl
  obtain ⟨cd, c5⟩ := codeAt_split c4 (n := 5) rfl
  obtain ⟨cp, c6⟩ := codeAt_split c5 (n := 5) rfl
  obtain ⟨co, pop⟩ := codeAt_split c6 (n := 6) rfl
  intro fuel s hp ⟨ss, saved, absorb, squeeze, budget, stream⟩ run
  obtain ⟨f0, t0, l0, h0, p0, e0, r0⟩ := exec_jal (target := pcs.finPc)
    (by have := sub.finOrd; omega) (codeAt_head cj) fuel s hp trivial run
  have m0 : t0.mem = s.mem := by rw [e0]
  obtain ⟨f1, t1, l1, h1, p1, ⟨digest, sp1, cost, frame⟩, r1⟩ :=
    exec_subB2Finalize (retPc := pc+1) (domId := 14) (sp := sp+1)
      (bs := List.replicate 72 0 ++ (v7BatchSeedBytes 0 fri).data.toList)
      (by omega) sub.finOrd sub.flushOrd sub.feed5Ord sub.feed8Ord sub.zeroOrd
      (by omega) (by omega) sub.cFeed5 sub.cFeed8 sub.cZero sub.cFlush sub.cFin
      f0 t0 p0 (by dsimp only; rw [m0]; exact ⟨by rw [e0], ss, budget, stream⟩) r0
  rw [digest_eq] at digest
  rw [m0] at sp1 cost frame
  obtain ⟨f2, t2, l2, h2, p2, m2, r2⟩ := exec_copy (by decide) (by decide) cc f1 t1 p1 trivial r1
  obtain ⟨f3, t3, l3, h3, p3, ⟨m3, z3⟩, r3⟩ :=
    exec_set (by decide) cr f2 t2 p2 trivial r2
  obtain ⟨f4, t4, l4, h4, p4, ⟨m4, z4⟩, r4⟩ :=
    exec_zero (by decide) cs f3 t3 p3 z3 r3
  obtain ⟨f5, t5, l5, h5, p5, ⟨m5, z5⟩, r5⟩ :=
    exec_zero (by decide) cd f4 t4 p4 z4 r4
  obtain ⟨f6, t6, l6, h6, p6, ⟨m6, _⟩, r6⟩ :=
    exec_zero (by decide) cp f5 t5 p5 z5 r5
  obtain ⟨f7, t7, l7, h7, p7, ⟨m7, _⟩, r7⟩ :=
    exec_set (by decide) co f6 t6 p6 trivial r6
  have same (a : Nat) (ha : a < 78 ∨ (a = 42 ∨ StdRam.APP_BASE ≤ a)) : t7.mem a = t1.mem a := by
    unfold StdRam.APP_BASE at ha
    rw [m7, m6, m5, m4, m3, m2, memWrite_ne (by unfold Ram.CH_OUT_POS; omega),
      memWrite_ne (by unfold Ram.CH_PEND_LEN; omega), memWrite_ne (by unfold Ram.CH_DIRTY; omega),
      memWrite_ne (by unfold Ram.CH_SQZ_CTR; omega), memWrite_ne (by unfold Ram.CH_ROUND_ID; omega),
      memWrite_ne (by unfold Ram.CH_STATE_H; omega)]
  have spHi : sp < 42 := by unfold Ram.CALL_STACK_BASE at hi; omega
  obtain ⟨f8, t8, l8, h8, p8, m8, r8⟩ :=
    exec_emitPopRaAndRet_at lo (by omega) retOrd pop f7 t7 p7
      ⟨by rw [same _ (.inl (by decide)), sp1]; exact ss,
       by rw [same _ (.inl (by omega)), hold frame sp (.inl (.inl ⟨lo, by omega, spHi⟩)), saved]; rfl⟩ r7
  refine ⟨f8, t8, by omega, by omega, p8, ⟨?_, ?_, ?_, ?_⟩, r8⟩
  · constructor
    · rw [m8, memWrite_ne (by decide), same _ (.inl (by decide)),
        hold frame _ (.inl (.inr (.inl (by decide)))), absorb]
    · rw [m8, memWrite_ne (by decide), same _ (.inl (by decide)),
        hold frame _ (.inl (.inr (.inl (by decide)))), squeeze]
    · rw [m8, m7, m6, m5, m4, m3, m2]
      exact digest
    all_goals rw [m8, m7, m6, m5, m4, m3, m2]; rfl
  · unfold stack
    rw [m8, memWrite_same]
  · unfold handle
    rw [m8, memWrite_ne (by decide), same _ (.inl (by decide)), cost]
  · intro a ha
    rw [m8, memWrite_ne (by unfold StdRam.APP_BASE at ha; unfold Ram.SP; omega),
      same _ (.inr ha), hold frame _ (.inl (.inr (.inr ha)))]

end Initialize


open Initialize in
/-- Run the entire seed initializer. The handle bounds are the sums of
the existing stream subroutine bounds for nine word pushes, 89 byte
pushes and one finalization. The stack pointer is restored on return. -/
theorem exec_subChInitFromBytes {fri : FriParams} (sub : Hop3B2SubsCode prog pcs)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 6 < Ram.CALL_STACK_BASE + 32)
    (ord : pc + 165 < Goldilocks.order) (retOrd : ret < Goldilocks.order)
    (code : CodeAt prog pc (emitSubChInitFromBytes pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧ Hop3Phase3SeedArgs s.mem fri ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + 4186) + 8 < Goldilocks.order)
      (fun s u => Hop3Phase3Initialized tape u.mem fri ∧
        u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 4212 ∧
        MemAgreeOn (fun a => a = 42 ∨ StdRam.APP_BASE ≤ a) s.mem u.mem) := by
  unfold emitSubChInitFromBytes at code
  obtain ⟨headCode, rest⟩ := codeAt_split code (n := 61) rfl
  obtain ⟨wordCode, tail⟩ := codeAt_split rest (n := 24) rfl
  obtain ⟨byteCode, endCode⟩ := codeAt_split tail (n := 34) rfl
  have space : room (sp+1) := ⟨by omega, hi⟩
  intro fuel s hp ⟨ra, stackS, args, budget⟩ run
  obtain ⟨f, t, hf, ht, pt, ⟨st, save, abs, sqz, ptr, len, z, stream, cost, app⟩, rt⟩ :=
    exec_header (ret := ret) (fri := fri) sub lo hi (by omega) headCode
      fuel s hp ⟨ra, stackS, args⟩ run
  obtain ⟨g, u, hg, hu, pu, ⟨su, hzero, empty, frame⟩, ru⟩ :=
    exec_zeros sub space (by omega) wordCode 9 0 rfl [] rfl f t pt
      ⟨st, z, by rw [cost]; unfold handle; omega, stream⟩ rt
  let seed := (v7BatchSeedBytes 0 fri).data.toList
  have seedLen : seed.length = 89 := args.size
  have appU : MemAgreeOn (fun a => a = 42 ∨ StdRam.APP_BASE ≤ a) s.mem u.mem := by
    intro a ha
    rw [frame _ (.inl (.inr (.inr ha))), app _ ha]
  have inputs : inputBytes u.mem Hop3ProdRam.seedBytes seed := by
    intro i hi'
    rw [appU _ (by unfold StdRam.APP_BASE Hop3ProdRam.seedBytes; omega)]
    exact args.bytes i hi'
  have inputsBound : 8 * (handle u.mem + 26 * seed.length) + 8 < Goldilocks.order := by
    unfold handle at cost hzero ⊢
    omega
  obtain ⟨j, v, hj, hv, pv, ⟨sv, hbyte, finalStream, frame'⟩, rv⟩ :=
    exec_bytes sub space (by omega) byteCode seed (List.replicate 72 0) Hop3ProdRam.seedBytes
      (by decide) (by rw [seedLen]; decide) (by rw [seedLen, List.length_replicate]) g u pu
      ⟨su, by rw [frame _ (.inr (.inl rfl)), ptr],
        by rw [frame _ (.inr (.inr rfl)), len, seedLen], inputs, inputsBound, empty⟩ ru
  have both : MemAgreeOn (fixed (sp+1)) t.mem v.mem :=
    memAgreeOn_trans (fun a ha => frame a (.inl ha)) frame'
  have stackSlot : fixed (sp+1) sp :=
    .inl ⟨lo, by omega, by unfold Ram.CALL_STACK_BASE at hi; omega⟩
  obtain ⟨k, w, hk, hw, pw, ⟨init, stackW, last, frameW⟩, rk⟩ :=
    exec_finish (fri := fri) sub lo hi ord retOrd endCode j v pv
      ⟨sv, by rw [both _ stackSlot, save],
        by rw [both _ (.inr (.inl (by decide))), abs],
        by rw [both _ (.inr (.inl (by decide))), sqz],
        by omega, finalStream⟩ rv
  refine ⟨k, w, by omega, by omega, pw, ⟨init, stackW, ?_, ?_⟩, rk⟩
  · unfold handle at cost hzero hbyte last
    omega
  · intro a ha
    rw [frameW _ ha, both _ (.inr (.inr ha)), app _ ha]

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_subChInitFromBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_subChInitFromBytes

end Cryptix.CertiWHIR.Exec.Hop3Rom
