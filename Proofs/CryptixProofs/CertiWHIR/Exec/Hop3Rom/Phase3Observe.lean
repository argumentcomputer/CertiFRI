import CryptixProofs.CertiWHIR.Exec.Hop3Rom.ProductionRom
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.PushDigestHandle
import Batteries.Tactic.OpenPrivate

/-! # Hop 3 Phase 3 initial observations

The production caller observes 5, 1 and 3 immediately after challenger
initialization. The first observation starts a stream with the round word
and the previous digest. A dirty challenger tail-calls the word streamer.
The following instruction loads the verifying key digest address.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2 checkAt checkAt_iff)
open private Initialize.exec_copy Initialize.exec_set Initialize.exec_inc Initialize.exec_test
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp ret : Nat} {fri : FriParams}

namespace Observe

def beginPc : Nat := 24206
def observePc : Nat := 24291
def digestPc : Nat := 22889

def main : List VmInstr :=
  emitB2PushValImm 5 observePc ++ (emitB2PushValImm 1 observePc ++ emitB2PushValImm 3 observePc)

private def moveArg (src dst : Nat) : List VmInstr :=
  emitSetReg 1 0 ++ [insLoadMem src, insStoreMem dst]

private def testDirty : List VmInstr :=
  emitSetReg 1 0 ++ [insLoadMem Ram.CH_DIRTY, insBeq 1 (observePc + 5)]

private def slow : List VmInstr :=
  emitPushRa ++ (moveArg Ram.ARG0 Ram.CH_S0 ++ [insJal beginPc])

private def restore : List VmInstr :=
  moveArg Ram.CH_S0 Ram.ARG0 ++ ([insJal b2.pushValPc] ++ emitPopRaAndRet)

def observeVal : List VmInstr :=
  testDirty ++ ([insJmp b2.pushValPc] ++ (slow ++ restore))

private def setImm (v addr : Nat) : List VmInstr :=
  [insMoviNat v] ++ emitStoreR0Abs addr

private def prepare : List VmInstr :=
  emitPushRa ++ ((emitLoadAbs Ram.CH_DIRTY ++ emitBeqImm 1 (beginPc + 75)) ++
    ((emitLoadAbs Ram.CH_ROUND_ID ++ ([insAddi 1] ++ emitStoreR0Abs Ram.CH_ROUND_ID)) ++
      (emitB2PushValAddr Ram.CH_ABS_DOM b2.initPc ++
        (emitB2PushValAddr Ram.CH_ROUND_ID b2.pushValPc ++
         emitB2PushValAddr Ram.CH_STATE_H digestPc))))

private def finish : List VmInstr :=
  setImm 1 Ram.CH_DIRTY ++ (setImm 0 Ram.CH_SQZ_CTR ++
    (setImm 8 Ram.CH_OUT_POS ++ emitPopRaAndRet))

def beginStream : List VmInstr := prepare ++ finish

end Observe

/-- Check the three caller instruction sequences and both shared observation
routines against the very instruction array used by the pinned ROM check. -/
def ProductionRom.checkObserve (prog : Array VmInstr) : Bool :=
  ProductionRom.check prog && checkAt prog 6561 Observe.main &&
    checkAt prog Observe.observePc Observe.observeVal && checkAt prog Observe.beginPc Observe.beginStream &&
    checkAt prog Observe.digestPc (emitSubB2PushDigestH b2.pushU32WPc)

open Observe

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp

private theorem move_arg {src dst : Nat} (hs : src < 300) (hd : dst < 300)
    (code : CodeAt prog pc (moveArg src dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 4) (fun _ => True)
      (fun s u => u.mem = memWrite s.mem dst (s.mem src)) := by
  unfold moveArg at code
  obtain ⟨a,b⟩ := codeAt_split code (n := 2) rfl
  intro fuel s hp _ run
  obtain ⟨f, t, hf, ht, pt, et, rt⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) a fuel s hp trivial run
  obtain ⟨g, u, hg, hu, pu, ⟨_, eu⟩, ru⟩ :=
    exec_loadMem (codeAt_head b) f t pt trivial rt
  obtain ⟨j, v, hj, hv, pv, ⟨_, ev⟩, rv⟩ :=
    exec_storeMem (codeAt_head (codeAt_tail b)) g u pu trivial ru
  refine ⟨j, v, by omega, by omega, pv, ?_, rv⟩
  rw [ev, eu, et]
  simp only [VmState.setReg, zero_add_p hs, zero_add_p hd]

private theorem dirty_test {dirty : Nat} (small : dirty < Goldilocks.order)
    (code : CodeAt prog observePc testDirty) :
    ExecLeadsP prog pubIo memSize tape observePc (if dirty = 0 then observePc+5 else observePc+4)
      (fun s => s.mem Ram.CH_DIRTY = cell dirty)
      (fun s u => u.mem = s.mem ∧ u.r3 = s.r3) := by
  unfold testDirty at code
  obtain ⟨a,b⟩ := codeAt_split code (n := 2) rfl
  intro fuel s hp hd run
  obtain ⟨f, t, hf, ht, pt, et, rt⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (val := 0) (by decide) (by decide) a fuel s hp trivial run
  obtain ⟨g, u, hg, hu, pu, ⟨_, eu⟩, ru⟩ :=
    exec_loadMem (codeAt_head b) f t pt trivial rt
  have eq : u.r0 = u.getReg 1 ↔ dirty = 0 := by
    rw [eu, et]
    simp only [VmState.setReg, VmState.getReg, zero_add_p (a := Ram.CH_DIRTY) (by decide), hd]
    exact ⟨gl_ofNat_inj_of_lt small (by decide), fun e => by rw [e]; rfl⟩
  obtain ⟨j, v, hj, hv, rv, branch⟩ := exec_beq_split (rs := 1) (target := observePc+5)
    (by decide) (by decide) (codeAt_head (codeAt_tail b)) pu ru
  refine ⟨j, v, by omega, by omega, ?_, ?_, rv⟩
  · rcases branch with ⟨yes, ev⟩ | ⟨no, ev⟩
    · rw [ite_eq_left (eq.mp yes), ev]
    · rw [ite_eq_right (mt eq.mpr no), ev]
  · rcases branch with ⟨_, ev⟩ | ⟨_, ev⟩ <;> rw [ev, eu, et] <;> exact ⟨rfl, rfl⟩

private def kept (sp a : Nat) : Prop :=
  (Ram.CALL_STACK_BASE ≤ a ∧ (a < sp ∨ a = 42)) ∨ (76 ≤ a ∧ a ≤ 99) ∨ StdRam.APP_BASE ≤ a

private theorem kept_app {a sp : Nat} (ha : a = 42 ∨ StdRam.APP_BASE ≤ a) : kept sp a := by
  unfold kept Ram.CALL_STACK_BASE
  omega

private theorem safe {a : Nat} (hi : sp ≤ 42) (ha : kept sp a) :
    ¬ B2PushWordFootprint sp a := by
  unfold kept StdRam.APP_BASE Ram.CALL_STACK_BASE at ha
  intro bad
  unfold B2PushWordFootprint B2PushByteFootprint B2StreamFootprint at bad
  dsimp only [Ram.B2_NEXT_H, Ram.SCRATCH0, Ram.RET0, Ram.B2_S0, Ram.B2_S1, StdRam.S14,
    Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_LAST_H,
    Ram.BLK_WORD_IDX, Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_BYTE_MUL,
    Ram.BLK_TMP, Ram.BLK_W, Ram.ARG0, Ram.SP, Ram.CALL_STACK_BASE, StdRam.S15,
    StdRam.S12, StdRam.S13] at bad
  omega

private theorem unchanged {m m' : Mem} {bs : List UInt8} (stream : B2StreamInv tape m 14 bs)
    (frame : ∀ a, 46 ≤ a → a < 72 → m' a = m a) : B2StreamInv tape m' 14 bs := by
  apply b2StreamInv_congr_blk _ stream
  intro a ha
  dsimp only [Ram.BLK_TOTAL_BYTES, Ram.BLK_IS_FIRST, Ram.BLK_DOM_OR_HPREV, Ram.BLK_WORD_IDX,
    Ram.BLK_BYTE_IN_WORD, Ram.BLK_CUR_LO, Ram.BLK_CUR_HI, Ram.BLK_BYTE_MUL, Ram.BLK_TMP,
    Ram.BLK_W] at ha
  exact frame a (by omega) (by omega)

private theorem call_imm {v : Nat} (code : CodeAt prog pc (emitB2PushValImm v observePc)) :
    ExecLeadsP prog pubIo memSize tape pc observePc (fun _ => True)
      (fun s u => u.r3 = Goldilocks.ofNat (pc+7) ∧ u.mem = memWrite s.mem Ram.ARG0 (cell v)) := by
  unfold emitB2PushValImm at code
  obtain ⟨set,jal⟩ := codeAt_split code (n := 6) rfl
  intro fuel s hp _ run
  obtain ⟨f, t, hf, ht, pt, ⟨et,_⟩, rt⟩ :=
    Initialize.exec_set (a := Ram.ARG0) (v := v) (by decide) set fuel s hp trivial run
  obtain ⟨g, u, hg, hu, pu, eu, ru⟩ :=
    exec_jal (target := observePc) (by decide) (codeAt_head jal) f t pt trivial rt
  exact ⟨g,u,hg.trans hf,ht.trans hu,pu,by rw [eu, et]; exact ⟨rfl,rfl⟩,ru⟩

private theorem call_addr {src dst : Nat} (hs : src < Goldilocks.order) (hd : dst < Goldilocks.order)
    (code : CodeAt prog pc (emitB2PushValAddr src dst)) :
    ExecLeadsP prog pubIo memSize tape pc dst (fun _ => True)
      (fun s u => u.r3 = Goldilocks.ofNat (pc+9) ∧
        u.mem = memWrite s.mem Ram.ARG0 (GoldilocksExt5.embed (s.mem src).c0)) := by
  unfold emitB2PushValAddr at code
  obtain ⟨copy,jal⟩ := codeAt_split code (n := 8) rfl
  intro fuel s hp _ run
  obtain ⟨f, t, hf, ht, pt, et, rt⟩ :=
    Initialize.exec_copy (a := src) (b := Ram.ARG0) hs (by decide) copy fuel s hp trivial run
  obtain ⟨g, u, hg, hu, pu, eu, ru⟩ :=
    exec_jal (target := dst) hd (codeAt_head jal) f t pt trivial rt
  exact ⟨g,u,hg.trans hf,ht.trans hu,pu,by rw [eu, et]; exact ⟨rfl,rfl⟩,ru⟩

/-- The first observation saves its return address and the value 5 while
the streaming prefix is built. -/
private theorem start_first (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (mainCode : CodeAt prog 6561 main) (subCode : CodeAt prog observePc observeVal) :
    ExecLeadsP prog pubIo memSize tape 6561 beginPc
      (fun s => stack s.mem sp ∧ s.mem Ram.CH_DIRTY = cell 0)
      (fun s u => u.r3 = Goldilocks.ofNat (observePc + 24) ∧
        stack u.mem (sp+1) ∧ u.mem sp = cell 6568 ∧ u.mem Ram.CH_S0 = cell 5 ∧
        handle u.mem = handle s.mem ∧
        MemAgreeOn (fun a => (76 ≤ a ∧ a ≤ 95) ∨ (a = 42 ∨ StdRam.APP_BASE ≤ a)) s.mem u.mem) := by
  unfold observeVal at subCode
  obtain ⟨cd, rest⟩ := codeAt_split subCode (n := 4) rfl
  obtain ⟨_, slowcode⟩ := codeAt_split rest (n := 1) rfl
  have sc := codeAt_append_left slowcode
  unfold slow at sc
  obtain ⟨cp, other⟩ := codeAt_split sc (n := 14) rfl
  obtain ⟨cm, cj⟩ := codeAt_split other (n := 4) rfl
  intro fuel s hp ⟨ss,clean⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨ra, mt⟩,rt⟩ :=
    call_imm (codeAt_append_left mainCode) fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,⟨mu,ru3⟩,ru⟩ :=
    dirty_test (dirty := 0) (by decide) cd f t pt
      (by dsimp only; rw [mt, memWrite_ne (by decide), clean]) rt
  obtain ⟨i,v,hi',hv,pv,mv,rv⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := 6568) lo (by unfold Ram.CALL_STACK_BASE; omega)
      cp g u pu ⟨ru3.trans ra, by rw [mu, mt, memWrite_ne (by decide)]; exact ss⟩ ru
  obtain ⟨j,w,hj,hw,pw,mw,rw'⟩ := move_arg (by decide) (by decide) cm i v pv trivial rv
  obtain ⟨k,x,hk,hx,px,ex,rx⟩ := exec_jal (target := beginPc) (by decide) (codeAt_head cj)
    j w pw trivial rw'
  have mx : x.mem = w.mem := by rw [ex]
  have same (a : Nat) (ha : a ≠ Ram.CH_S0 ∧ a ≠ sp ∧ a ≠ Ram.SP ∧ a ≠ Ram.ARG0) :
      x.mem a = s.mem a := by
    rw [mx, mw, memWrite_ne ha.1, mv, memWrite_ne ha.2.1, memWrite_ne ha.2.2.1, mu, mt,
      memWrite_ne ha.2.2.2]
  refine ⟨k,x,by omega,by omega,px,⟨by rw [ex],?_,?_,?_,?_,?_⟩,rx⟩
  · unfold stack
    rw [mx, mw, memWrite_ne (by decide), mv, memWrite_ne (by unfold Ram.SP; omega), memWrite_same]
  · rw [mx, mw, memWrite_ne (by unfold Ram.CH_S0; omega), mv, memWrite_same]
  · rw [mx, mw, memWrite_same, mv, memWrite_ne (by unfold Ram.ARG0; omega),
      memWrite_ne (by decide), mu, mt, memWrite_same]
  · unfold handle
    rw [same _ (by unfold Ram.B2_NEXT_H Ram.CH_S0 Ram.SP Ram.ARG0; omega)]
  · intro a ha
    exact same a (by unfold StdRam.APP_BASE at ha; unfold Ram.CH_S0 Ram.SP Ram.ARG0; omega)

private theorem begin_init (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (sub : Hop3B2SubsCode prog b2) (code : CodeAt prog beginPc beginStream) :
    ExecLeadsP prog pubIo memSize tape beginPc (beginPc+39)
      (fun s => s.r3 = Goldilocks.ofNat (observePc+24) ∧ stack s.mem (sp+1) ∧
        s.mem Ram.CH_DIRTY = cell 0 ∧ s.mem Ram.CH_ROUND_ID = cell 0 ∧ s.mem Ram.CH_ABS_DOM = cell 14)
      (fun s u => stack u.mem (sp+2) ∧ u.mem (sp+1) = cell (observePc+24) ∧
        u.mem Ram.CH_ROUND_ID = cell 1 ∧ B2StreamInv tape u.mem 14 [] ∧
        handle u.mem = handle s.mem ∧
        MemAgreeOn (fun a => kept (sp+1) a ∧ a ≠ Ram.CH_ROUND_ID) s.mem u.mem) := by
  have c := codeAt_append_left code
  unfold prepare at c
  obtain ⟨cp,c1⟩ := codeAt_split c (n := 14) rfl
  obtain ⟨ct,c2⟩ := codeAt_split c1 (n := 7) rfl
  obtain ⟨ci,c3⟩ := codeAt_split c2 (n := 9) rfl
  intro fuel s hp ⟨ra,ss,hd,hr,ha⟩ run
  obtain ⟨f,t,hf,ht,pt,mt,rt⟩ := exec_emitPushRa_at (sp := sp+1) (retPc := observePc+24)
    (by unfold Ram.CALL_STACK_BASE; omega) (by unfold Ram.CALL_STACK_BASE; omega)
    cp fuel s hp ⟨ra,ss⟩ run
  have high (a : Nat) (h : 76 ≤ a) : t.mem a = s.mem a := by
    rw [mt, memWrite_ne (by omega), memWrite_ne (by unfold Ram.SP; omega)]
  obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ :=
    Initialize.exec_test (a := Ram.CH_DIRTY) (v := 1) (n := 0) (dst := beginPc+75)
      (by decide) (by decide) (by decide) (by decide) ct f t pt
      (by dsimp only; rw [high _ (by decide), hd]) rt
  obtain ⟨i,v,hi',hv,pv,mv,rv⟩ := Initialize.exec_inc (a := Ram.CH_ROUND_ID) (v := 0)
    (by decide) ci g u pu (by dsimp only; rw [mu, high _ (by decide), hr]) ru
  obtain ⟨j,w,hj,hw,pw,⟨raW,mw⟩,rw'⟩ :=
    call_addr (by decide) (by decide) (codeAt_append_left c3) i v pv trivial rv
  have arg : w.mem Ram.ARG0 = cell 14 := by
    rw [mw, memWrite_same, mv, memWrite_ne (by decide), mu, high _ (by decide), ha]; rfl
  have same (a : Nat) (h : a ≠ Ram.ARG0 ∧ a ≠ Ram.CH_ROUND_ID) : w.mem a = t.mem a := by
    rw [mw, memWrite_ne h.1, mv, memWrite_ne h.2, mu]
  obtain ⟨k,x,hk,hx,px,⟨stream,sx,next,frame⟩,rx⟩ :=
    exec_subB2Init_keepB2N (retPc := beginPc+39) (sp := sp+2) (domId := 14)
      (by decide) sub.initOrd sub.zeroOrd (by decide)
      (by unfold Ram.CALL_STACK_BASE; omega) (by unfold Ram.CALL_STACK_BASE; omega) sub.cZero sub.cInit
      j w pw ⟨raW,arg,by rw [same _ (by decide), mt, memWrite_ne (by unfold Ram.SP; omega), memWrite_same]⟩ rw'
  have held (a : Nat) (ha' : kept (sp+2) a) : x.mem a = w.mem a := by
    have safe' := safe (by omega) ha'
    unfold B2PushWordFootprint B2PushByteFootprint at safe'
    exact frame a (by tauto)
  refine ⟨k,x,by omega,by omega,px,⟨?_,?_,?_,stream,?_,?_⟩,rx⟩
  · unfold stack
    rw [sx, same _ (by decide), mt, memWrite_ne (by unfold Ram.SP; omega), memWrite_same]
  · rw [held _ (.inl ⟨by unfold Ram.CALL_STACK_BASE; omega, by omega⟩),
      same _ (by unfold Ram.ARG0 Ram.CH_ROUND_ID; omega), mt, memWrite_same]
  · rw [held _ (.inr (.inl (by decide))), mw, memWrite_ne (by decide), mv, memWrite_same]
  · unfold handle
    rw [next, same _ (by decide), mt, memWrite_ne (by unfold Ram.B2_NEXT_H; omega),
      memWrite_ne (by decide)]
  · intro a ha'
    unfold kept Ram.CALL_STACK_BASE StdRam.APP_BASE at ha'
    rw [held _ (by unfold kept Ram.CALL_STACK_BASE StdRam.APP_BASE; omega),
      same _ ⟨by unfold Ram.ARG0; omega, ha'.2⟩, mt, memWrite_ne (by omega),
      memWrite_ne (by unfold Ram.SP; omega)]

/-- State at the call that appends the old challenger digest. The saved
return PCs identify both suspended calls, and the pending first observation
is still in its temporary cell. -/
structure DigestArgs (tape : VmTape) (m : Nat → GoldilocksExt5) (sp : Nat) (fri : FriParams) : Prop where
  stack : m Ram.SP = cell (sp+2)
  mainReturn : m sp = cell 6568
  nextReturn : m (sp+1) = cell (observePc+24)
  value : m Ram.CH_S0 = cell 5
  absorb : m Ram.CH_ABS_DOM = cell 14
  squeeze : m Ram.CH_SQZ_DOM = cell 15
  state : tape.b2Table (m Ram.CH_STATE_H).c0.toNat =
    (V7Challenger.init (v7BatchSeedBytes 0 fri) .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch).state
  round : m Ram.CH_ROUND_ID = cell 1
  pending : m Ram.CH_PEND_LEN = cell 0
  arg : (m Ram.ARG0).c0 = (m Ram.CH_STATE_H).c0
  stream : B2StreamInv tape m 14 (Wire.encU64 1)

private theorem begin_word (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (sub : Hop3B2SubsCode prog b2) (code : CodeAt prog beginPc beginStream) :
    ExecLeadsP prog pubIo memSize tape (beginPc+39) digestPc
      (fun s => stack s.mem (sp+2) ∧ s.mem Ram.CH_ROUND_ID = cell 1 ∧
        B2StreamInv tape s.mem 14 [] ∧ 8 * (handle s.mem + 208) + 8 < Goldilocks.order)
      (fun s u => u.r3 = Goldilocks.ofNat (beginPc+57) ∧ stack u.mem (sp+2) ∧
        (u.mem Ram.ARG0).c0 = (u.mem Ram.CH_STATE_H).c0 ∧
        B2StreamInv tape u.mem 14 (Wire.encU64 1) ∧ handle u.mem ≤ handle s.mem + 208 ∧
        MemAgreeOn (kept (sp+2)) s.mem u.mem) := by
  have c := codeAt_append_left code
  unfold prepare at c
  have tail := codeAt_append_right (codeAt_append_right (codeAt_append_right (codeAt_append_right c)))
  obtain ⟨pv, dg⟩ := codeAt_split tail (n := 9) rfl
  intro fuel s hp ⟨ss,rnd,stream,budget⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨st,cost,buf,frame⟩,rt⟩ :=
    exec_emitB2PushValAddr (pc := beginPc+39) (addr := Ram.CH_ROUND_ID) (domId := 14)
      (sp := sp+2) (bs := []) (by decide) (by decide) sub.pushValOrd sub.pushUWOrd
      sub.pushBOrd sub.flushOrd sub.zeroOrd sub.feed8Ord sub.feed5Ord
      (by unfold Ram.CALL_STACK_BASE; omega) (by unfold Ram.CALL_STACK_BASE; omega) (by decide)
      pv sub.cPushVal sub.cPushUW sub.cPushB sub.cFlush sub.cZero sub.cFeed8 sub.cFeed5
      fuel s hp ⟨ss,budget,stream⟩ run
  rw [rnd] at buf
  obtain ⟨g,u,hg,hu,pu,⟨ra,mu⟩,ru⟩ :=
    call_addr (src := Ram.CH_STATE_H) (dst := digestPc) (by decide) (by decide) dg f t pt trivial rt
  refine ⟨g,u,hg.trans hf,ht.trans hu,pu,⟨ra,?_,?_,?_,?_,?_⟩,ru⟩
  · unfold stack
    rw [mu, memWrite_ne (by decide), st]
  · rw [mu, memWrite_same, memWrite_ne (by decide)]; rfl
  · exact unchanged buf (fun a _ h => by rw [mu, memWrite_ne (by unfold Ram.ARG0; omega)])
  · unfold handle
    rw [mu, memWrite_ne (by decide)]
    exact cost
  · intro a ha
    have ne : a ≠ Ram.ARG0 := by
      unfold kept StdRam.APP_BASE at ha
      unfold Ram.ARG0
      omega
    rw [mu, memWrite_ne ne, frame _ (safe (by omega) ha)]

/-- Unconditional prefix from the first observation to the digest-handle
call, with the first eight stream bytes and both suspended return addresses. -/
theorem exec_observe_to_digest (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (sub : Hop3B2SubsCode prog b2) (mainCode : CodeAt prog 6561 main)
    (obs : CodeAt prog observePc observeVal) (beginCode : CodeAt prog beginPc beginStream) :
    ExecLeadsP prog pubIo memSize tape 6561 digestPc
      (fun s => stack s.mem sp ∧ Hop3Phase3Initialized tape s.mem fri ∧
        8 * (handle s.mem + 208) + 8 < Goldilocks.order)
      (fun s u => u.r3 = Goldilocks.ofNat (beginPc+57) ∧ DigestArgs tape u.mem sp fri ∧
        handle u.mem ≤ handle s.mem + 208 ∧ MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a)) s.mem u.mem) := by
  intro fuel s hp ⟨ss,init,budget⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨ra, st, mainRet, value, nt, ft⟩,rt⟩ :=
    start_first lo hi mainCode obs fuel s hp ⟨ss,init.dirty⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨su, nextRet, rnd, stream, nu, fu⟩,ru⟩ :=
    begin_init lo hi sub beginCode f t pt
      ⟨ra,st,by rw [ft _ (.inl (by decide)), init.dirty],
        by rw [ft _ (.inl (by decide)), init.round], by rw [ft _ (.inl (by decide)), init.absorb]⟩ rt
  obtain ⟨j,v,hj,hv,pv,⟨ret,sv,arg,buf,cost,fv⟩,rv⟩ :=
    begin_word lo hi sub beginCode g u pu ⟨su,rnd,stream,by rw [nu,nt]; exact budget⟩ ru
  have same (a : Nat) (ha : 76 ≤ a ∧ a ≤ 95 ∧ a ≠ Ram.CH_ROUND_ID) : v.mem a = s.mem a := by
    rw [fv _ (.inr (.inl ⟨ha.1,by omega⟩)), fu _ ⟨.inr (.inl ⟨ha.1,by omega⟩),ha.2.2⟩,
      ft _ (.inl ⟨ha.1,ha.2.1⟩)]
  refine ⟨j,v,by omega,by omega,pv,⟨ret,?_,by rw [nu,nt] at cost; exact cost,?_⟩,rv⟩
  · refine ⟨sv,?_,?_,?_,?_,?_,?_,?_,?_,arg,buf⟩
    · rw [fv _ (.inl ⟨lo,by omega⟩),
        fu _ ⟨.inl ⟨lo,by omega⟩,by unfold Ram.CH_ROUND_ID; omega⟩, mainRet]
    · rw [fv _ (.inl ⟨by unfold Ram.CALL_STACK_BASE; omega, by omega⟩), nextRet]
    · rw [fv _ (.inr (.inl (by decide))), fu _ ⟨.inr (.inl (by decide)),by decide⟩, value]
    · rw [same _ (by decide), init.absorb]
    · rw [same _ (by decide), init.squeeze]
    · rw [same _ (by decide), init.state]
    · rw [fv _ (.inr (.inl (by decide))), rnd]
    · rw [same _ (by decide), init.pending]
  · intro a ha
    rw [fv _ (kept_app ha), fu _ ⟨kept_app ha,
      by unfold StdRam.APP_BASE at ha; unfold Ram.CH_ROUND_ID; omega⟩, ft _ (.inr ha)]

/-- Round one begins with its little-endian counter followed by the
previous state digest. -/
def observationPrefix (fri : FriParams) : List UInt8 :=
  Wire.encU64 1 ++
    (V7Challenger.init (v7BatchSeedBytes 0 fri) .v7TranscriptAbsorbBatch
      .v7TranscriptSqueezeBatch).state.toBytes.data.toList

/-- The VM has begun a streaming absorb, with no pending squeeze output.
The state handle still denotes the initial digest until the next flush. -/
structure Hop3Phase3Absorbing (tape : VmTape) (m : Nat → GoldilocksExt5)
    (fri : FriParams) (pending : List UInt8) : Prop where
  absorb : m Ram.CH_ABS_DOM = cell 14
  squeeze : m Ram.CH_SQZ_DOM = cell 15
  state : tape.b2Table (m Ram.CH_STATE_H).c0.toNat =
    (V7Challenger.init (v7BatchSeedBytes 0 fri) .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch).state
  round : m Ram.CH_ROUND_ID = cell 1
  ctr : m Ram.CH_SQZ_CTR = cell 0
  dirty : m Ram.CH_DIRTY = cell 1
  buffered : m Ram.CH_PEND_LEN = cell 0
  output : m Ram.CH_OUT_POS = cell 8
  stream : B2StreamInv tape m 14 (observationPrefix fri ++ pending)

private theorem change_stream {m n : Mem} {seen more : List UInt8}
    (h : Hop3Phase3Absorbing tape m fri seen)
    (same : ∀ a, 76 ≤ a → a ≤ 99 → n a = m a)
    (stream : B2StreamInv tape n 14 (observationPrefix fri ++ more)) :
    Hop3Phase3Absorbing tape n fri more := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,stream⟩
  all_goals rw [same _ (by decide) (by decide)]
  exact h.absorb
  exact h.squeeze
  exact h.state
  exact h.round
  exact h.ctr
  exact h.dirty
  exact h.buffered
  exact h.output

private theorem prefix_length (fri : FriParams) : (observationPrefix fri).length = 72 := by
  rw [observationPrefix, List.length_append, Digest64.toBytes_length]
  rfl

private theorem finish_begin {original : Mem} (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (args : DigestArgs tape original sp fri) (code : CodeAt prog beginPc beginStream) :
    ExecLeadsP prog pubIo memSize tape (beginPc+57) (observePc+24)
      (fun s => stack s.mem (sp+2) ∧ B2StreamInv tape s.mem 14 (observationPrefix fri) ∧
        MemAgreeOn (kept (sp+2)) original s.mem)
      (fun s u => stack u.mem (sp+1) ∧ u.mem sp = cell 6568 ∧ u.mem Ram.CH_S0 = cell 5 ∧
        Hop3Phase3Absorbing tape u.mem fri [] ∧ handle u.mem = handle s.mem ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a)) s.mem u.mem) := by
  have c := codeAt_append_right code
  unfold finish at c
  obtain ⟨cd, c1⟩ := codeAt_split c (n := 6) rfl
  obtain ⟨cs, c2⟩ := codeAt_split c1 (n := 6) rfl
  obtain ⟨co, pop⟩ := codeAt_split c2 (n := 6) rfl
  intro fuel s hp ⟨ss, buf, held⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨mt,_⟩,rt⟩ :=
    Initialize.exec_set (a := Ram.CH_DIRTY) (v := 1) (by decide) cd fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ :=
    Initialize.exec_set (a := Ram.CH_SQZ_CTR) (v := 0) (by decide) cs f t pt trivial rt
  obtain ⟨i,v,hi',hv,pv,⟨mv,_⟩,rv⟩ :=
    Initialize.exec_set (a := Ram.CH_OUT_POS) (v := 8) (by decide) co g u pu trivial ru
  have same (a : Nat) (ha : a < 80 ∨ 82 < a) : v.mem a = s.mem a := by
    rw [mv, memWrite_ne (by unfold Ram.CH_OUT_POS; omega),
      mu, memWrite_ne (by unfold Ram.CH_SQZ_CTR; omega),
      mt, memWrite_ne (by unfold Ram.CH_DIRTY; omega)]
  obtain ⟨j,w,hj,hw,pw,mw,rw'⟩ :=
    exec_emitPopRaAndRet_at (sp := sp+1) (retPc := observePc+24)
      (by unfold Ram.CALL_STACK_BASE; omega) (by unfold Ram.CALL_STACK_BASE; omega)
      (by decide) pop i v pv
      ⟨by rw [same _ (.inl (by decide))]; exact ss,
       by rw [same _ (.inl (by omega)), held _ (.inl ⟨by unfold Ram.CALL_STACK_BASE; omega,
         by omega⟩), args.nextReturn]; rfl⟩ rv
  have stable (a : Nat) (h : 76 ≤ a ∧ a ≤ 99 ∧ (a < 80 ∨ 82 < a)) :
      w.mem a = original a := by
    rw [mw, memWrite_ne (by unfold Ram.SP; omega), same _ h.2.2,
      held _ (.inr (.inl ⟨h.1,h.2.1⟩))]
  refine ⟨j,w,by omega,by omega,pw,⟨?_,?_,?_,?_,?_,?_⟩,rw'⟩
  · unfold stack
    rw [mw, memWrite_same]
  · rw [mw, memWrite_ne (by unfold Ram.SP; omega), same _ (.inl (by omega)),
      held _ (.inl ⟨lo,by omega⟩), args.mainReturn]
  · rw [stable _ (by decide), args.value]
  · constructor
    · rw [stable _ (by decide), args.absorb]
    · rw [stable _ (by decide), args.squeeze]
    · rw [stable _ (by decide), args.state]
    · rw [stable _ (by decide), args.round]
    · rw [mw, memWrite_ne (by decide), mv, memWrite_ne (by decide), mu, memWrite_same]
    · rw [mw, memWrite_ne (by decide), mv, memWrite_ne (by decide),
        mu, memWrite_ne (by decide), mt, memWrite_same]
    · rw [stable _ (by decide), args.pending]
    · rw [mw, memWrite_ne (by decide), mv, memWrite_same]
    · rw [List.append_nil]
      exact unchanged buf fun a ha hb => by
        rw [mw, memWrite_ne (by unfold Ram.SP; omega), same _ (.inl (by omega))]
  · unfold handle
    rw [mw, memWrite_ne (by decide), same _ (.inl (by decide))]
  · intro a ha
    unfold StdRam.APP_BASE at ha
    rw [mw, memWrite_ne (by unfold Ram.SP; omega), same _ (by omega)]

private theorem apply_value {m : Mem} {seen : List UInt8} {value : Nat}
    (lo : 10 ≤ sp) (hi : sp + 5 < 42)
    (sub : Hop3B2SubsCode prog b2) (retOrd : ret < Goldilocks.order)
    (small : value < Goldilocks.order) (len : 72 + seen.length + 8 < 2^32)
    (state : Hop3Phase3Absorbing tape m fri seen) :
    ExecLeadsP prog pubIo memSize tape b2.pushValPc ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem = memWrite m Ram.ARG0 (cell value) ∧
        stack m sp ∧ 8 * (handle m + 208) + 8 < Goldilocks.order)
      (fun _ u => stack u.mem sp ∧ handle u.mem ≤ handle m + 208 ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ Wire.encU64 value) ∧
        MemAgreeOn (kept sp) m u.mem) := by
  intro fuel s hp ⟨ra,mem,ss,budget⟩ run
  have stream : B2StreamInv tape s.mem 14 (observationPrefix fri ++ seen) :=
    unchanged state.stream fun a _ ha => by rw [mem, memWrite_ne (by unfold Ram.ARG0; omega)]
  obtain ⟨f,t,hf,ht,pt,⟨st,cost,buf,frame⟩,rt⟩ :=
    exec_subB2PushVal (retPc := ret) (sp := sp) (a := Goldilocks.ofNat value)
      (domId := 14) (bs := observationPrefix fri ++ seen)
      retOrd sub.pushUWOrd sub.pushBOrd sub.flushOrd sub.zeroOrd sub.feed8Ord sub.feed5Ord
      lo hi (by rw [List.length_append, prefix_length]; exact len)
      sub.cPushVal sub.cPushUW sub.cPushB sub.cFlush sub.cZero sub.cFeed8 sub.cFeed5
      fuel s hp ⟨ra,by rw [mem, memWrite_ne (by decide)]; exact ss,by rw [mem, memWrite_same],
        by rw [mem, memWrite_ne (by decide)]; exact budget, stream⟩ run
  have enc : Wire.encFelt (Goldilocks.ofNat value) = Wire.encU64 value := by
    change Wire.encU64 (Goldilocks.ofNat value).toNat = _
    rw [gl_toNat_ofNat_of_lt small]
  rw [enc, List.append_assoc] at buf
  rw [mem, memWrite_ne (by decide)] at cost
  have same : MemAgreeOn (kept sp) m t.mem := by
    intro a ha
    have ne : a ≠ Ram.ARG0 := by
      unfold kept StdRam.APP_BASE at ha
      unfold Ram.ARG0
      omega
    rw [frame _ (safe (by omega) ha), mem, memWrite_ne ne]
  exact ⟨f,t,hf,ht,pt,⟨st,cost,change_stream state
    (fun a l h => same a (.inr (.inl ⟨l,h⟩))) buf,same⟩,rt⟩

private theorem restore_first (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal) :
    ExecLeadsP prog pubIo memSize tape (observePc+24) 6568
      (fun s => stack s.mem (sp+1) ∧ s.mem sp = cell 6568 ∧ s.mem Ram.CH_S0 = cell 5 ∧
        Hop3Phase3Absorbing tape s.mem fri [] ∧ 8 * (handle s.mem + 208) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 208 ∧
        Hop3Phase3Absorbing tape u.mem fri (Wire.encU64 5) ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a)) s.mem u.mem) := by
  have c := codeAt_append_right (codeAt_append_right (codeAt_append_right obs))
  unfold restore at c
  obtain ⟨cm, rest⟩ := codeAt_split c (n := 4) rfl
  obtain ⟨cj, pop⟩ := codeAt_split rest (n := 1) rfl
  intro fuel s hp ⟨ss,stored,value,state,budget⟩ run
  obtain ⟨f,t,hf,ht,pt,mt,rt⟩ := move_arg (by decide) (by decide) cm fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_jal (pc := observePc+28) (target := b2.pushValPc) (by decide) (codeAt_head cj) f t pt trivial rt
  obtain ⟨i,v,hi',hv,pv,⟨sv,cost,state',frame⟩,rv⟩ :=
    apply_value (value := 5) (ret := observePc + 29) (sp := sp+1) (by omega) (by omega)
      sub (by decide) (by decide) (by decide) state g u pu
      ⟨by rw [eu],by rw [eu,mt,value],ss,budget⟩ ru
  obtain ⟨j,w,hj,hw,pw,mw,rw'⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) (retPc := 6568) lo (by unfold Ram.CALL_STACK_BASE; omega)
      (by decide) pop i v pv ⟨sv,by rw [frame _ (.inl ⟨lo,by omega⟩), stored]; rfl⟩ rv
  have same (a : Nat) (ha : 42 ≤ a) : w.mem a = v.mem a := by
    rw [mw, memWrite_ne (by unfold Ram.SP; omega)]
  refine ⟨j,w,by omega,by omega,pw,⟨?_,?_,?_,?_⟩,rw'⟩
  · unfold stack
    rw [mw, memWrite_same]
  · unfold handle
    rw [mw, memWrite_ne (by decide)]
    exact cost
  · exact change_stream state' (fun a l _ => same a (by omega))
      (unchanged state'.stream (fun a l _ => same a (by omega)))
  · intro a ha
    rw [same _ (by unfold StdRam.APP_BASE at ha; omega), frame _ (kept_app ha)]

/-- Once the stream is dirty, the branch transfers directly to the
existing word streamer and returns to the next caller instruction. -/
theorem exec_observe_more {seen : List UInt8} {value : Nat}
    (lo : 10 ≤ sp) (hi : sp + 5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (caller : CodeAt prog pc (emitB2PushValImm value observePc))
    (ord : pc+7 < Goldilocks.order) (small : value < Goldilocks.order)
    (len : 72 + seen.length + 8 < 2^32) :
    ExecLeadsP prog pubIo memSize tape pc (pc+7)
      (fun s => stack s.mem sp ∧ Hop3Phase3Absorbing tape s.mem fri seen ∧
        8 * (handle s.mem + 208) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 208 ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ Wire.encU64 value) ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a)) s.mem u.mem) := by
  intro fuel s hp ⟨ss,state,budget⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨ra,mt⟩,rt⟩ := call_imm caller fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,⟨mu,r3⟩,ru⟩ :=
    dirty_test (dirty := 1) (by decide) (codeAt_append_left obs) f t pt
      (by dsimp only; rw [mt, memWrite_ne (by decide), state.dirty]) rt
  obtain ⟨i,v,hi',hv,pv,ev,rv⟩ := exec_jmp (target := b2.pushValPc) (by decide)
    (codeAt_head (codeAt_append_right obs)) g u pu trivial ru
  obtain ⟨j,w,hj,hw,pw,⟨sw,cost,state',frame⟩,rw'⟩ :=
    apply_value lo hi sub ord small len state i v pv
      ⟨by rw [ev, r3, ra], by rw [ev, mu, mt], ss, budget⟩ rv
  exact ⟨j,w,by omega,by omega,pw,
    ⟨sw,cost,state',fun a ha => frame a (kept_app ha)⟩,rw'⟩

/-- Batch transcript immediately before the verifying key digest. -/
def batchPrefix (fri : FriParams) : V7BatchChState :=
  let init : V7BatchChState := {
    inner := V7Challenger.init (v7BatchSeedBytes 0 fri)
      .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch
    ok := true }
  v7BatchChallenger.observeAll init [observeNat 5, observeNat 1, observeNat 3]

/-- The batch challenger will consume the verifying key next. -/
theorem batchPrefix_next (fri : FriParams) (d : Digest64) :
    v7BatchChallenger.observe (batchPrefix fri) (.digest d) =
      v7BatchInit (v7BatchSeedBytes 0 fri) d := rfl

private theorem pending_eq (fri : FriParams) :
    (batchPrefix fri).inner.pending.data.toList =
      (Wire.encU64 5 ++ Wire.encU64 1) ++ Wire.encU64 3 := by
  rfl

private theorem continue_observations (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (sub : Hop3B2SubsCode prog b2) (mainCode : CodeAt prog 6561 main)
    (obs : CodeAt prog observePc observeVal) :
    ExecLeadsP prog pubIo memSize tape 6568 6582
      (fun s => stack s.mem sp ∧ Hop3Phase3Absorbing tape s.mem fri (Wire.encU64 5) ∧
        8 * (handle s.mem + 416) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 416 ∧
        Hop3Phase3Absorbing tape u.mem fri (batchPrefix fri).inner.pending.data.toList ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a)) s.mem u.mem) := by
  obtain ⟨_, tail⟩ := codeAt_split mainCode (n := 7) rfl
  obtain ⟨one, three⟩ := codeAt_split tail (n := 7) rfl
  intro fuel s hp ⟨ss,state,budget⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨st,used,first,ft⟩,rt⟩ :=
    exec_observe_more (seen := Wire.encU64 5) (fri := fri) lo (by omega) sub obs one
      (by decide) (by decide) (by decide) fuel s hp ⟨ss,state,by omega⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨su,spent,last,fu⟩,ru⟩ :=
    exec_observe_more (seen := Wire.encU64 5 ++ Wire.encU64 1) (fri := fri)
      lo (by omega) sub obs three (by decide) (by decide) (by decide)
      f t pt ⟨st,first,by omega⟩ rt
  exact ⟨g,u,hg.trans hf,ht.trans hu,pu,⟨su,by omega,
    by rw [pending_eq]; exact last,memAgreeOn_trans ft fu⟩,ru⟩

private theorem resume {m : Mem} (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (sub : Hop3B2SubsCode prog b2) (mainCode : CodeAt prog 6561 main)
    (obs : CodeAt prog observePc observeVal) (beginCode : CodeAt prog beginPc beginStream)
    (args : DigestArgs tape m sp fri) :
    ExecLeadsP prog pubIo memSize tape (beginPc+57) 6582
      (fun s => stack s.mem (sp+2) ∧ B2StreamInv tape s.mem 14 (observationPrefix fri) ∧
        MemAgreeOn (kept (sp+2)) m s.mem ∧ 8 * (handle s.mem + 624) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 624 ∧
        Hop3Phase3Absorbing tape u.mem fri (batchPrefix fri).inner.pending.data.toList ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a)) s.mem u.mem) := by
  intro fuel s hp ⟨ss,stream,frame,budget⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨st,ra,saved,start,cost,ft⟩,rt⟩ :=
    finish_begin lo hi args beginCode fuel s hp ⟨ss,stream,frame⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨su,used,first,fu⟩,ru⟩ :=
    restore_first (fri := fri) lo hi sub obs f t pt ⟨st,ra,saved,start,by omega⟩ rt
  obtain ⟨j,v,hj,hv,pv,⟨sv,spent,last,fv⟩,rv⟩ :=
    continue_observations (fri := fri) lo hi sub mainCode obs g u pu ⟨su,first,by omega⟩ ru
  exact ⟨j,v,by omega,by omega,pv,
    ⟨sv,by omega,last,memAgreeOn_trans (memAgreeOn_trans ft fu) fv⟩,rv⟩

/-- Execute all three observations on a freshly initialized challenger.
The 2496-handle allowance covers one round word, eight words of the
digest at the saved handle, and the three observed values. -/
theorem ProductionRom.observe_prefix (ok : ProductionRom.checkObserve prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 8 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 6561 6582
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        Hop3Phase3Initialized tape s.mem fri ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + 2496) + 8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 2496 ∧
        Hop3Phase3Absorbing tape u.mem fri (batchPrefix fri).inner.pending.data.toList ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a)) s.mem u.mem) := by
  simp only [ProductionRom.checkObserve, Bool.and_eq_true, checkAt_iff] at ok
  obtain ⟨⟨⟨⟨checked, caller⟩, obs⟩, beginCode⟩, hashCode⟩ := ok
  obtain ⟨_, _, _, _, _, sub, _⟩ := ProductionRom.checked checked
  intro fuel s hp ⟨ss,init,budget⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨ra,args,first,ft⟩,rt⟩ :=
    exec_observe_to_digest (fri := fri) lo hi sub caller obs beginCode fuel s hp
      ⟨ss,init,by unfold handle; omega⟩ run
  unfold handle at first
  have digest := args.state
  rw [← args.arg] at digest
  obtain ⟨g,u,hg,hu,pu,⟨su,cost,buf,frame⟩,ru⟩ :=
    exec_subB2PushDigestH (ret := beginPc + 57) (sp := sp + 2) (domId := 14)
      (bs := Wire.encU64 1)
      (d := (V7Challenger.init (v7BatchSeedBytes 0 fri)
        .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch).state)
      sub (by omega) hi (by decide) (by decide) (by decide) hashCode f t pt
      ⟨ra,args.stack,digest,by omega,args.stream⟩ rt
  obtain ⟨j,v,hj,hv,pv,⟨sv,used,last,fv⟩,rv⟩ :=
    resume lo hi sub caller obs beginCode args g u pu
      ⟨su,buf,frame,by unfold handle; omega⟩ ru
  unfold handle at used
  refine ⟨j,v,by omega,by omega,pv,⟨sv,by omega,last,?_⟩,rv⟩
  intro a ha
  rw [fv _ ha, frame _ (kept_app ha), ft _ ha]

private theorem room_init {x : Nat} (room : 8 * (x + 140062) + 8 < Goldilocks.order) :
    8 * (x + 137540) + 8 < Goldilocks.order :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.mul_le_mul_left 8 (Nat.add_le_add_left (by decide : 137540 ≤ 140062) x)) 8) room

private theorem room_observe {x y : Nat} (room : 8 * (x + 140062) + 8 < Goldilocks.order)
    (used : y ≤ x + 137566) : 8 * (y + 2496) + 8 < Goldilocks.order := by
  have le : y + 2496 ≤ x + 140062 := calc
    _ ≤ x + 137566 + 2496 := Nat.add_le_add_right used _
    _ = _ := Nat.add_assoc x 137566 2496
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 le) 8) room

private theorem total_cost {x y z : Nat} (prev : y ≤ x + 137566) (last : z ≤ y + 2496) :
    z ≤ x + 140062 := calc
  _ ≤ x + 137566 + 2496 := last.trans (Nat.add_le_add_right prev _)
  _ = _ := Nat.add_assoc x 137566 2496

/-- The checked production run from Phase 2 to the instruction just before
the verifying-key digest observation. The decoded system and preamble, the
public claim authentication and the earlier frame are all preserved. -/
theorem ProductionRom.through_observations_with_tables {sys : System Goldilocks Digest64}
    {vkMeta : V7VkDigestMeta} {claimDig : Digest64} (ok : ProductionRom.checkObserve prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 8 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape ProductionRom.start 6582
      (fun s =>
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + 140062) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧ DigestLimbsAt s.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun s u =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2ClaimsAt u.mem pre.headers ∧
          Hop3Phase2MessagesAt u.mem pre.messages ∧
          Hop3Phase2MemInv u.mem sys pre ∧ Hop3Phase1MemInv u.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          Hop3Phase3Absorbing tape u.mem sys.fri (batchPrefix sys.fri).inner.pending.data.toList ∧
          (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 140062 ∧
          MemAgreeOn (fun a =>
            (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ a < Hop3ProdRam.hdrActive ∧
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaims ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) ∧
            phase3SeedFrame a) s.mem u.mem) := by
  have base := ok
  simp only [ProductionRom.checkObserve, Bool.and_eq_true] at base
  intro fuel s hp ⟨ss,budget,input,digest⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨pre,rows,tables,p2,p1,active,claim,st,init,cost,ft⟩,rt⟩ :=
    ProductionRom.through_init_with_tables (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig)
      base.1.1.1.1 lo (by clear * - hi; omega) fuel s hp ⟨ss,room_init budget,input,digest⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨su,used,observed,fu⟩,ru⟩ :=
    ProductionRom.observe_prefix (fri := sys.fri) ok lo hi f t pt ⟨st,init,room_observe budget cost⟩ rt
  have saved : MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ phase3SeedFrame a) t.mem u.mem :=
    fun a ha => fu a ha.1
  refine ⟨g,u,hg.trans hf,ht.trans hu,pu,
    ⟨pre,ProductionRom.keep_claims saved rows,ProductionRom.keep_messages saved tables,
      phase3_frame_phase2 saved p2,
      phase3_frame_phase1 saved p1,active,claim,su,observed,
      total_cost cost used,?_⟩,ru⟩
  exact fun a ha => (fu a ha.1).trans (ft a ha)

/-- The earlier postcondition follows by projecting away the claim index tables. -/
theorem ProductionRom.through_observations {sys : System Goldilocks Digest64}
    {vkMeta : V7VkDigestMeta} {claimDig : Digest64} (ok : ProductionRom.checkObserve prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 8 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape ProductionRom.start 6582
      (fun s =>
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + 140062) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧ DigestLimbsAt s.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun s u =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2MessagesAt u.mem pre.messages ∧
          Hop3Phase2MemInv u.mem sys pre ∧ Hop3Phase1MemInv u.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          Hop3Phase3Absorbing tape u.mem sys.fri (batchPrefix sys.fri).inner.pending.data.toList ∧
          (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 140062 ∧
          MemAgreeOn (fun a =>
            (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ a < Hop3ProdRam.hdrActive ∧
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaims ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) ∧
            phase3SeedFrame a) s.mem u.mem) := by
  intro fuel s hp init run
  obtain ⟨f, t, hf, ht, pt, ⟨pre, _, post⟩, rt⟩ :=
    ProductionRom.through_observations_with_tables (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig) ok lo hi fuel s hp init run
  exact ⟨f, t, hf, ht, pt, ⟨pre, post⟩, rt⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_observe_to_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_observe_to_digest

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_observe_more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_observe_more

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.batchPrefix_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchPrefix_next

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.observe_prefix

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_observations_with_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.through_observations_with_tables

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_observations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.through_observations

end Cryptix.CertiWHIR.Exec.Hop3Rom
