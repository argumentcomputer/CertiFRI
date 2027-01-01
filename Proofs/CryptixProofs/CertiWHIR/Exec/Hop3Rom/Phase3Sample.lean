import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Payload

/-! # First extension-field challenge

The first instruction at PC 7263 calls the extension sampler. Its first
base-field call needs a fresh word, so the VM enters the squeeze routine
and finalizes the in-progress absorption. See `vm_stdlib.rs:2141–2275`.

The ROM retries a noncanonical word by jumping back to PC 24647. The
bounded Lean sampler can return `none`. Reaching the flush and proving
its state transition does not assume success of the later sampler.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2 checkAt checkAt_iff)
open private Initialize.exec_copy Initialize.exec_set Initialize.exec_zero Initialize.exec_test
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private unchanged change_stream from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp ret : Nat} {fri : FriParams} {seen : List UInt8}

namespace Sample

def main : List VmInstr := [insJal 24678] ++ (emitLoadAbs Ram.RET0 ++ emitStoreAbs Hop3ProdRam.z0)

private def pushCall (target : Nat) := emitPushRa ++ [insJal target]
private def read (a : Nat) := emitSetReg 1 0 ++ [insLoadMem a]
private def set (v a : Nat) := [insMoviNat v] ++ emitStoreR0Abs a
private def copy (a b : Nat) := emitLoadAbs a ++ emitStoreR0Abs b

private def extract (hi : Nat) := [insExt5GetLimb hi,insMovFromR0 2,insExt5GetLimb (hi+1),
  insMovFromR0 3,insMovToR0 2,insExt5FromR0,insMovToR0 3,insExt5MulXAddR0]

private def place (j : Nat) := [insStoreMem Ram.SCRATCH1,insLoadMem Ram.B2_S2,insMovFromR0 2,
  insLoadMem Ram.SCRATCH1,insMovToR0 2,insMovFromR0 1,insStoreMem j]

private def lane (i : Nat) := read Ram.B2_S3 ++ ([insB2ReadOutLane i] ++
  (emitPackR0123 Ram.SCRATCH0 ++ (extract 0 ++ (emitSetReg 1 0 ++ (place (4+i) ++
    (read Ram.SCRATCH0 ++ (extract 2 ++ place i)))))))

def readState := emitPushRa ++ ((read Ram.ARG0 ++
  [insStoreMem Ram.B2_S3,insLoadMem Ram.ARG1,insStoreMem Ram.B2_S2]) ++
  ((List.range 4).flatMap lane ++ emitPopRaAndRet))

private def dirtyGuard := emitLoadAbs Ram.CH_DIRTY ++ emitBeqImm 0 24458

private def finish := [insJal b2.finPc] ++ (copy Ram.RET0 Ram.CH_STATE_H ++
  (set 0 Ram.CH_DIRTY ++ (emitStoreR0Abs Ram.CH_SQZ_CTR ++ set 8 Ram.CH_OUT_POS)))

def flush := emitPushRa ++ (dirtyGuard ++ (finish ++ emitPopRaAndRet))

private def blockWord (src i : Nat) :=
  emitLoadAbs src ++ ([insSplitU64 1,insMovFromR0 2,insMovToR0 1,insExt5FromR0,insMovToR0 2,
    insExt5MulXAddR0] ++ emitStoreAbs (Ram.BLK_W+i))

private def readTo (src dst : Nat) := read src ++
  [insStoreMem Ram.ARG0,insMoviNat dst,insExt5FromR0,insStoreMem Ram.ARG1,insJal 21561]

private def alloc := emitAllocB2H ++ (emitStoreR0Abs Ram.CH_TMP0 ++
  ([insScaleR0 8 0] ++ (emitStoreR0Abs Ram.B2_S1 ++ [insJal b2.feed5Pc])))

private def feedZero (i : Nat) := [insLoadMem Ram.B2_S1,insAddi i,insB2FeedValPair]

private def zeros := emitSetReg 1 0 ++ (emitSetReg 2 0 ++
  (feedZero 5 ++ (feedZero 6 ++ feedZero 7)))

private def compress := read Ram.CH_SQZ_DOM ++ ([insMovFromR0 3,insLoadMem Ram.CH_TMP0] ++
  (emitSetReg 1 80 ++ (emitSetReg 2 1 ++ [insExt5GetLimb 0,insB2CompressInit true])))

private def advanceCounter := read Ram.CH_SQZ_CTR ++ [insAddi 1,insExt5FromR0,
  insStoreMem Ram.CH_SQZ_CTR,insMoviNat 0,insExt5FromR0,insStoreMem Ram.CH_OUT_POS]

def blockBody := blockWord Ram.CH_ROUND_ID 0 ++ (readTo Ram.CH_STATE_H (Ram.BLK_W+1) ++
  (blockWord Ram.CH_SQZ_CTR 9 ++ (alloc ++ (zeros ++ (compress ++
    (readTo Ram.CH_TMP0 Ram.CH_WORDS ++ (advanceCounter ++ emitPopRaAndRet)))))))

def squeeze := pushCall 24411 ++ blockBody

private def posGuard := read Ram.CH_OUT_POS ++ emitBneImmSkip 8 24612 24608

private def takeWord := [insMovFromR0 2,insAddi Ram.CH_WORDS,insMovFromR0 1,insLoadMem 0] ++
  (emitSetReg 1 0 ++ [insStoreMem Ram.RET0,insMovToR0 2,insAddi 1,insExt5FromR0,
    insStoreMem Ram.CH_OUT_POS])

def sampleU64 := emitPushRa ++ (posGuard ++ ([insJal 24468] ++
  (read Ram.CH_OUT_POS ++ (takeWord ++ emitPopRaAndRet))))

private def retry := read Ram.RET0 ++
  ([insExt5GetLimb 1,insMovFromR0 3,insMoviNat 0xffffffff,insBne 3 24661,insExt5GetLimb 0] ++
    emitBneImmSkip 0 24647 24661)

private def canonical := [insMoviNat (2^32),insMulR 3,insMovFromR0 2,insExt5GetLimb 0,
  insAddR 2,insExt5FromR0,insStoreMem Ram.RET0]

def sampleBase := pushCall 24586 ++ (retry ++ (canonical ++ emitPopRaAndRet))

private def storeLimb (k : Nat) := read Ram.RET0 ++ [insStoreMem (Ram.STD_S0+k)]

private def packLimb (k : Nat) := [insLoadMem (Ram.STD_S0+k),insMovFromR0 2,
  insLoadMem Ram.RET0,insMovToR0 2,insExt5MulXAddR0,insStoreMem Ram.RET0]

def sampleExt := pushCall 24633 ++ (storeLimb 0 ++
  (([1,2,3,4].flatMap fun k => [insJal 24633] ++ storeLimb k) ++
    ([insLoadMem (Ram.STD_S0+4),insStoreMem Ram.RET0] ++
      ([3,2,1,0].flatMap packLimb ++ emitPopRaAndRet))))

theorem lengths : main.length = 7 ∧ readState.length = 226 ∧ flush.length = 57 ∧
    squeeze.length = 118 ∧ sampleU64.length = 47 ∧ sampleBase.length = 45 ∧ sampleExt.length = 75 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Sample

/-- Exact production instructions in the caller and all five sample routines,
including their shared state reader. -/
def ProductionRom.checkSample (prog : Array VmInstr) : Bool :=
  ProductionRom.checkMessages prog &&
  checkAt prog 7263 Sample.main &&
  checkAt prog 21561 Sample.readState &&
  checkAt prog 24411 Sample.flush &&
  checkAt prog 24468 Sample.squeeze &&
  checkAt prog 24586 Sample.sampleU64 &&
  checkAt prog 24633 Sample.sampleBase &&
  checkAt prog 24678 Sample.sampleExt

namespace Sample

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp

private def pushed (m : Mem) (sp ret : Nat) :=
  memWrite (memWrite m Ram.SP (cell (sp+1))) sp (cell ret)

private theorem push_same {m : Mem} {a : Nat} (ha : a ≠ sp) (ne : a ≠ Ram.SP) :
    pushed m sp ret a = m a := by
  rw [pushed,memWrite_ne ha,memWrite_ne ne]

private theorem push_sp {m : Mem} (lo : 10 ≤ sp) : stack (pushed m sp ret) (sp+1) := by
  unfold stack
  rw [pushed,memWrite_ne (by unfold Ram.SP; omega),memWrite_same]

private theorem push_preserved {m : Mem} {a : Nat} (lo : 10 ≤ sp) (hi : sp < 42)
    (ha : a < 9 ∨ 42 ≤ a) : pushed m sp ret a = m a :=
  push_same (by omega) (by unfold Ram.SP; omega)

private theorem push_absorb {m : Mem} (lo : 10 ≤ sp) (hi : sp < 42)
    (h : Hop3Phase3Absorbing tape m fri seen) :
    Hop3Phase3Absorbing tape (pushed m sp ret) fri seen :=
  change_stream h (fun _ ha _ => push_preserved lo hi (.inr (by omega)))
    (unchanged h.stream (fun _ ha _ => push_preserved lo hi (.inr (by omega))))

private theorem exec_push_call {target : Nat} (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (ord : target < Goldilocks.order) (code : CodeAt prog pc (pushCall target)) :
    ExecLeadsP prog pubIo memSize tape pc target
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp)
      (fun s u => u.r3 = Goldilocks.ofNat (pc+15) ∧ u.mem = pushed s.mem sp ret) := by
  obtain ⟨push,call⟩ := codeAt_split code (n := 14) rfl
  intro fuel s hp pair run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := ret) lo hi push fuel s hp pair run
  obtain ⟨g,v,hg,hv,pv,ev,rv⟩ := exec_jal ord (codeAt_head call) f u pu trivial ru
  exact ⟨g,v,hg.trans hf,hu.trans hv,pv,⟨by rw [ev],by rw [ev]; exact mu⟩,rv⟩

private theorem exec_read {a : Nat} (ord : a < Goldilocks.order)
    (code : CodeAt prog pc (read a)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+3) (fun _ => True)
      (fun s u => u.mem = s.mem ∧ u.r0 = (s.mem a).c0 ∧ u.r1 = Goldilocks.ofNat 0 ∧
        u.e = s.mem a ∧ u.r3 = s.r3) := by
  intro fuel s hp _ run
  obtain ⟨f,u,hf,hu,pu,eu,ru⟩ := exec_emitSetReg_ne0 (by decide) (by decide)
    (codeAt_append_left code) fuel s hp trivial run
  obtain ⟨g,v,hg,hv,pv,⟨_,ev⟩,rv⟩ :=
    exec_loadMem (off := a) (codeAt_head (codeAt_append_right code)) f u pu trivial ru
  have addr : (u.r1.add (Goldilocks.ofNat a)).toNat = a := by
    rw [eu]
    change ((Goldilocks.ofNat 0).add (Goldilocks.ofNat a)).toNat = _
    rw [gl_ofNat_zero,gl_zero_add,gl_toNat_ofNat_of_lt ord]
  rw [addr] at ev
  exact ⟨g,v,hg.trans hf,hu.trans hv,pv,by rw [ev,eu]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩,rv⟩

private theorem exec_first_word (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (code : CodeAt prog 24586 sampleU64) :
    ExecLeadsP prog pubIo memSize tape 24586 24468
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧ s.mem Ram.CH_OUT_POS = cell 8)
      (fun s u => u.r3 = Goldilocks.ofNat 24609 ∧ u.mem = pushed s.mem sp ret) := by
  unfold sampleU64 at code
  obtain ⟨push,c1⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨test,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨load,branch⟩ := codeAt_split test (n := 3) rfl
  intro fuel s hp ⟨ra,ss,pos⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := ret) lo hi push fuel s hp ⟨ra,ss⟩ run
  obtain ⟨g,v,hg,hv,pv,⟨mv,value,_⟩,rv⟩ :=
    exec_read (by decide) load f u pu trivial ru
  obtain ⟨j,w,hj,hw,rw',jump⟩ := exec_emitBneImmSkip_split
    (target := 24612) (val := 8) (by decide) (by decide) branch pv rv
  rcases jump with ⟨_,ew⟩ | ⟨ne,_⟩
  · obtain ⟨k,x,hk,hx,px,ex,rx⟩ :=
      exec_jal (target := 24468) (by decide) (codeAt_head c2) j w (by rw [ew]) trivial rw'
    exact ⟨k,x,by omega,by omega,px,⟨by rw [ex],by rw [ex,ew]; exact mv.trans mu⟩,rx⟩
  · apply False.elim
    apply ne
    rw [value,mu,memWrite_ne (by unfold Ram.CH_OUT_POS; omega),memWrite_ne (by decide),pos]
    rfl

/-- The digest after finalizing the already-started round-one absorption. -/
def absorbed (fri : FriParams) (pending : List UInt8) : Digest64 :=
  Blake2b.hashWithInit (blake2bDomainH0 14) ⟨(observationPrefix fri ++ pending).toArray⟩

/-- Exact challenger inputs to the first squeeze after the dirty flush. -/
structure Flushed (tape : VmTape) (m : Nat → GoldilocksExt5) (d : Digest64) : Prop where
  absorb : m Ram.CH_ABS_DOM = cell 14
  squeeze : m Ram.CH_SQZ_DOM = cell 15
  state : tape.b2Table (m Ram.CH_STATE_H).c0.toNat = d
  round : m Ram.CH_ROUND_ID = cell 1
  ctr : m Ram.CH_SQZ_CTR = cell 0
  dirty : m Ram.CH_DIRTY = cell 0
  buffered : m Ram.CH_PEND_LEN = cell 0
  output : m Ram.CH_OUT_POS = cell 8

/-- Lower call stack, constant one at address 42, saved extension limbs and application cells. -/
def frame (sp a : Nat) : Prop :=
  (Ram.CALL_STACK_BASE ≤ a ∧ (a < sp ∨ a = 42)) ∨
  (Ram.STD_S0 ≤ a ∧ a < Ram.STD_S0+5) ∨ StdRam.APP_BASE ≤ a

private theorem stream_safe {a : Nat} (hi : sp ≤ 42)
    (ha : frame sp a ∨ (76 ≤ a ∧ a ≤ 99)) :
    a ≠ Ram.SP ∧ ¬ B2StreamFootprint a ∧ ¬ (sp ≤ a ∧ a < Ram.CALL_STACK_BASE+32) := by
  unfold frame Ram.CALL_STACK_BASE Ram.STD_S0 StdRam.APP_BASE at ha
  unfold Ram.SP B2StreamFootprint Ram.CALL_STACK_BASE
  dsimp only [Ram.B2_NEXT_H,Ram.SCRATCH0,Ram.RET0,Ram.B2_S0,Ram.B2_S1,StdRam.S14,
    Ram.BLK_TOTAL_BYTES,Ram.BLK_IS_FIRST,Ram.BLK_DOM_OR_HPREV,Ram.BLK_LAST_H,
    Ram.BLK_WORD_IDX,Ram.BLK_BYTE_IN_WORD,Ram.BLK_CUR_LO,Ram.BLK_CUR_HI,Ram.BLK_BYTE_MUL,
    Ram.BLK_TMP,Ram.BLK_W]
  omega


private theorem exec_finish (lo : 10 ≤ sp) (hi : sp+4 < 42)
    (sub : Hop3B2SubsCode prog b2) (code : CodeAt prog 24432 finish) :
    ExecLeadsP prog pubIo memSize tape 24432 24458
      (fun s => stack s.mem sp ∧ Hop3Phase3Absorbing tape s.mem fri seen ∧
        8*handle s.mem+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem = handle s.mem+26 ∧
        Flushed tape u.mem (absorbed fri seen) ∧ MemAgreeOn (frame sp) s.mem u.mem) := by
  unfold finish at code
  obtain ⟨cj,c1⟩ := codeAt_split code (n := 1) rfl
  obtain ⟨cc,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨cd,c3⟩ := codeAt_split c2 (n := 6) rfl
  obtain ⟨cs,co⟩ := codeAt_split c3 (n := 5) rfl
  intro fuel s hp ⟨ss,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,eu,ru⟩ :=
    exec_jal (target := b2.finPc) (by decide) (codeAt_head cj) fuel s hp trivial run
  have mu : u.mem = s.mem := by rw [eu]
  obtain ⟨g,v,hg,hv,pv,⟨dig,sv,cost,kept⟩,rv⟩ :=
    exec_subB2Finalize (retPc := 24433) (domId := 14) (sp := sp)
      (bs := observationPrefix fri ++ seen)
      (by decide) sub.finOrd sub.flushOrd sub.feed5Ord sub.feed8Ord sub.zeroOrd lo hi
      sub.cFeed5 sub.cFeed8 sub.cZero sub.cFlush sub.cFin
      f u pu (by dsimp only; rw [mu]; exact ⟨by rw [eu],ss,budget,state.stream⟩) ru
  rw [mu] at sv cost kept
  obtain ⟨j,w,hj,hw,pw,mw,rw'⟩ :=
    Initialize.exec_copy (by decide) (by decide) cc g v pv trivial rv
  obtain ⟨k,x,hk,hx,px,⟨mx,zero⟩,rx⟩ :=
    Initialize.exec_set (a := Ram.CH_DIRTY) (v := 0) (by decide) cd j w pw trivial rw'
  obtain ⟨l,y,hl,hy,py,⟨my,_⟩,ry⟩ :=
    Initialize.exec_zero (by decide) cs k x px zero rx
  obtain ⟨n,z,hn,hz,pz,⟨mz,_⟩,rz⟩ :=
    Initialize.exec_set (a := Ram.CH_OUT_POS) (v := 8) (by decide) co l y py trivial ry
  have same (a : Nat) (ha : a < 78 ∨ a = 79 ∨ 83 ≤ a ∨ frame sp a) : z.mem a = v.mem a := by
    unfold frame Ram.CALL_STACK_BASE Ram.STD_S0 StdRam.APP_BASE at ha
    rw [mz,my,mx,mw,memWrite_ne (by unfold Ram.CH_OUT_POS; omega),
        memWrite_ne (by unfold Ram.CH_SQZ_CTR; omega),memWrite_ne (by unfold Ram.CH_DIRTY; omega),
        memWrite_ne (by unfold Ram.CH_STATE_H; omega)]
  have ch (a : Nat) (ha : 76 ≤ a ∧ a ≤ 99) : v.mem a = s.mem a :=
    kept a (stream_safe (by omega) (.inr ha))
  refine ⟨n,z,by omega,by omega,pz,⟨?_,?_,?_,?_⟩,rz⟩
  · unfold stack
    rw [same _ (.inl (by decide)),sv]
    exact ss
  · unfold handle
    rw [same _ (.inl (by decide)),cost]
  · constructor
    · rw [same _ (.inl (by decide)),ch _ (by decide),state.absorb]
    · rw [same _ (.inl (by decide)),ch _ (by decide),state.squeeze]
    · rw [mz,my,mx,mw]
      exact dig
    · rw [same Ram.CH_ROUND_ID (.inr (.inl rfl)),ch _ (by decide),state.round]
    · rw [mz,my,memWrite_ne (by decide),memWrite_same]
    · rw [mz,my,mx,memWrite_ne (by decide),memWrite_ne (by decide),memWrite_same]
    · rw [same _ (.inr (.inr (.inl (by decide)))),ch _ (by decide),state.buffered]
    · rw [mz,memWrite_same]
  · intro a ha
    rw [same _ (.inr (.inr (.inr ha))),kept _ (stream_safe (by omega) (.inl ha))]

/-- The dirty branch finalizes the exact streaming state. The old base
counter is charged once, and the saved extension limbs survive. -/
theorem exec_flush (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (retOrd : ret < Goldilocks.order) (sub : Hop3B2SubsCode prog b2)
    (code : CodeAt prog 24411 flush) :
    ExecLeadsP prog pubIo memSize tape 24411 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        Hop3Phase3Absorbing tape s.mem fri seen ∧
        8*(s.mem Ram.B2_NEXT_H).c0.toNat+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat = (s.mem Ram.B2_NEXT_H).c0.toNat+26 ∧
        Flushed tape u.mem (absorbed fri seen) ∧ MemAgreeOn (frame sp) s.mem u.mem) := by
  unfold flush at code
  obtain ⟨push,c1⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨test,c2⟩ := codeAt_split c1 (n := 7) rfl
  obtain ⟨body,pop⟩ := codeAt_split c2 (n := 26) rfl
  intro fuel s hp ⟨ra,ss,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := ret) lo (by unfold Ram.CALL_STACK_BASE; omega)
      push fuel s hp ⟨ra,ss⟩ run
  change u.mem = pushed s.mem sp ret at mu
  obtain ⟨g,v,hg,hv,pv,⟨mv,_⟩,rv⟩ :=
    Initialize.exec_test (a := Ram.CH_DIRTY) (n := 1) (v := 0) (dst := 24458)
      (by decide) (by decide) (by decide) (by decide) test f u pu
      (by dsimp only; rw [mu,push_preserved lo (by omega) (.inr (by decide)),state.dirty]) ru
  rw [mu] at mv
  obtain ⟨j,w,hj,hw,pw,⟨sw,cost,done,kept⟩,rw'⟩ :=
    exec_finish (sp := sp+1) (fri := fri) (seen := seen) (by omega) hi sub body g v pv
      (by dsimp only; rw [mv]; exact ⟨push_sp lo,push_absorb lo (by omega) state,by
            unfold handle
            rw [push_preserved lo (by omega) (.inl (by decide))]
            exact budget⟩) rv
  rw [mv] at kept cost
  have slot : frame (sp+1) sp := .inl ⟨lo,by omega⟩
  obtain ⟨k,x,hk,hx,px,mx,rx⟩ :=
    exec_emitPopRaAndRet_at lo (by unfold Ram.CALL_STACK_BASE; omega) retOrd pop j w pw
      ⟨sw,by rw [kept _ slot,pushed,memWrite_same]; rfl⟩ rw'
  refine ⟨k,x,by omega,by omega,px,⟨by rw [mx,memWrite_same],?_,?_,?_⟩,rx⟩
  · unfold handle at cost
    rw [push_preserved lo (by omega) (.inl (by decide))] at cost
    rw [mx,memWrite_ne (by decide)]
    exact cost
  · constructor
    all_goals rw [mx,memWrite_ne (by decide)]
    exact done.absorb
    exact done.squeeze
    exact done.state
    exact done.round
    exact done.ctr
    exact done.dirty
    exact done.buffered
    exact done.output
  · intro a ha
    have stable : frame (sp+1) a := by unfold frame at *; omega
    unfold frame Ram.CALL_STACK_BASE Ram.STD_S0 StdRam.APP_BASE at ha
    have neq : a ≠ Ram.SP := by unfold Ram.SP; omega
    rw [mx,memWrite_ne neq,kept _ stable,push_same (by omega) neq]

/-- The stack during the first squeeze, after the flush call returns. -/
structure Suspended (m : Nat → GoldilocksExt5) (sp : Nat) : Prop where
  pointer : m Ram.SP = cell (sp+4)
  extension : m sp = cell 7264
  base : m (sp+1) = cell 24693
  word : m (sp+2) = cell 24648
  block : m (sp+3) = cell 24609

private def callers (m : Mem) (sp : Nat) :=
  pushed (pushed (pushed (pushed m sp 7264) (sp+1) 24693) (sp+2) 24648) (sp+3) 24609

private theorem callers_saved (m : Mem) (lo : 10 ≤ sp) : Suspended (callers m sp) sp := by
  have ne (a : Nat) (h : sp ≤ a) : a ≠ Ram.SP := by unfold Ram.SP; omega
  unfold callers
  refine ⟨push_sp (by omega),?_,?_,?_,?_⟩
  · rw [push_same (by omega) (ne _ (by omega)),push_same (by omega) (ne _ (by omega)),
        push_same (by omega) (ne _ (by omega)),pushed,memWrite_same]
  · rw [push_same (by omega) (ne _ (by omega)),push_same (by omega) (ne _ (by omega)),
        pushed,memWrite_same]
  · rw [push_same (by omega) (ne _ (by omega)),pushed,memWrite_same]
  · rw [pushed,memWrite_same]

private theorem callers_keep {m : Mem} (hi : sp+4 < 42) (a : Nat)
    (ha : frame sp a) : callers m sp a = m a := by
  unfold frame Ram.CALL_STACK_BASE Ram.STD_S0 StdRam.APP_BASE at ha
  have ne : a ≠ Ram.SP := by unfold Ram.SP; omega
  rw [callers,push_same (by omega) ne,push_same (by omega) ne,push_same (by omega) ne,
    push_same (by omega) ne]

private theorem exec_enter (lo : 10 ≤ sp) (hi : sp+4 < 42)
    (caller : CodeAt prog 7263 main) (ext : CodeAt prog 24678 sampleExt)
    (base : CodeAt prog 24633 sampleBase) (word : CodeAt prog 24586 sampleU64)
    (sq : CodeAt prog 24468 squeeze) :
    ExecLeadsP prog pubIo memSize tape 7263 24411
      (fun s => stack s.mem sp ∧ s.mem Ram.CH_OUT_POS = cell 8)
      (fun s u => u.r3 = Goldilocks.ofNat 24483 ∧ u.mem = callers s.mem sp) := by
  intro fuel s hp ⟨ss,out⟩ run
  obtain ⟨f,u,hf,hu,pu,eu,ru⟩ := exec_jal (target := 24678) (by decide)
    (codeAt_head caller) fuel s hp trivial run
  obtain ⟨g,v,hg,hv,pv,⟨rv3,mv⟩,rv⟩ :=
    exec_push_call (ret := 7264) lo (by omega) (by decide) (codeAt_append_left ext)
      f u pu ⟨by rw [eu],by rw [eu]; exact ss⟩ ru
  obtain ⟨j,w,hj,hw,pw,⟨rw3,mw⟩,rw'⟩ :=
    exec_push_call (sp := sp+1) (ret := 24693) (by omega) (by omega) (by decide)
      (codeAt_append_left base) g v pv ⟨rv3,by rw [mv]; exact push_sp lo⟩ rv
  have pos : w.mem Ram.CH_OUT_POS = cell 8 := by
    rw [mw,push_preserved (by omega) (by omega) (.inr (by decide)),mv,
        push_preserved lo (by omega) (.inr (by decide)),eu]
    exact out
  obtain ⟨k,x,hk,hx,px,⟨rx3,mx⟩,rx⟩ :=
    exec_first_word (sp := sp+2) (ret := 24648) (by omega) (by omega) word
      j w pw ⟨rw3,by rw [mw]; exact push_sp (by omega),pos⟩ rw'
  obtain ⟨n,z,hn,hz,pz,⟨rz3,mz⟩,rz⟩ :=
    exec_push_call (sp := sp+3) (ret := 24609) (by omega) hi (by decide)
      (codeAt_append_left sq) k x px ⟨rx3,by rw [mx]; exact push_sp (by omega)⟩ rx
  exact ⟨n,z,by omega,by omega,pz,⟨rz3,by rw [mz,mx,mw,mv,eu]; rfl⟩,rz⟩

private theorem enter_preserves {m : Mem} (lo : 10 ≤ sp) (hi : sp+4 < 42)
    (state : Hop3Phase3Absorbing tape m fri seen) :
    Hop3Phase3Absorbing tape (callers m sp) fri seen :=
  push_absorb (by omega) (by omega) (push_absorb (by omega) (by omega)
    (push_absorb (by omega) (by omega) (push_absorb lo (by omega) state)))

private theorem through_flush (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (sub : Hop3B2SubsCode prog b2)
    (caller : CodeAt prog 7263 main) (ext : CodeAt prog 24678 sampleExt)
    (base : CodeAt prog 24633 sampleBase) (word : CodeAt prog 24586 sampleU64)
    (sq : CodeAt prog 24468 squeeze) (code : CodeAt prog 24411 flush) :
    ExecLeadsP prog pubIo memSize tape 7263 24483
      (fun s => stack s.mem sp ∧ Hop3Phase3Absorbing tape s.mem fri seen ∧
        8*handle s.mem+8 < Goldilocks.order)
      (fun s u => Suspended u.mem sp ∧ handle u.mem = handle s.mem+26 ∧
        Flushed tape u.mem (absorbed fri seen) ∧ MemAgreeOn (frame sp) s.mem u.mem) := by
  intro fuel s hp ⟨ss,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨ra,mu⟩,ru⟩ :=
    exec_enter lo (by omega) caller ext base word sq fuel s hp ⟨ss,state.output⟩ run
  have saved := callers_saved s.mem lo
  have next : u.mem Ram.B2_NEXT_H = s.mem Ram.B2_NEXT_H := by
    rw [mu,callers]
    iterate 4 rw [push_preserved (by omega) (by omega) (.inl (by decide))]
  obtain ⟨g,v,hg,hv,pv,⟨sv,cost,done,keep⟩,rv⟩ :=
    exec_flush (ret := 24483) (sp := sp+4) (seen := seen) (fri := fri)
      (by omega) hi (by decide) sub code f u pu
      ⟨ra,by rw [mu]; exact saved.pointer,by rw [mu]; exact enter_preserves lo (by omega) state,
        by rw [next]; exact budget⟩ ru
  rw [next] at cost
  rw [mu] at keep
  have slot (a : Nat) (h : sp ≤ a) (l : a < sp+4) : v.mem a = callers s.mem sp a :=
    keep _ (.inl ⟨by unfold Ram.CALL_STACK_BASE; omega,.inl l⟩)
  refine ⟨g,v,hg.trans hf,hu.trans hv,pv,⟨?_,cost,done,?_⟩,rv⟩
  · exact ⟨sv,(slot _ (by omega) (by omega)).trans saved.extension,
      (slot _ (by omega) (by omega)).trans saved.base,
      (slot _ (by omega) (by omega)).trans saved.word,
      (slot _ (by omega) (by omega)).trans saved.block⟩
  · intro a ha
    exact (keep _ (by unfold frame at ha ⊢; omega)).trans (callers_keep (by omega) _ ha)


/-- First challenge state of the installed batch verifier. -/
def beforeSample (sys : System Goldilocks Digest64) (pre : BatchPreamble Goldilocks Digest64)
    (d : Digest64) : V7BatchChState :=
  v7BatchChallenger.observeAll (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d) (batchFirstMessage sys pre)

open Cryptix.CertiWHIR.Exec.WhirVerSchedule
  (pushDigest64_eq_append digestWordsList_eq pushDigest64_empty_eq_toBytes) in
private theorem flush_message (fri : FriParams) (pending : ByteArray) :
    (⟨(observationPrefix fri ++ pending.data.toList).toArray⟩ : ByteArray) =
      pushDigest64 (pushU64LE ByteArray.empty 1)
        (V7Challenger.init (v7BatchSeedBytes 0 fri) .v7TranscriptAbsorbBatch
          .v7TranscriptSqueezeBatch).state ++ pending := by
  rw [pushDigest64_eq_append,← digestWordsList_eq,pushDigest64_empty_eq_toBytes]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_append,Array.toList_append,ByteArray.data_append,Array.toList_append,
    List.toList_toArray]
  rfl

private theorem flush_spec (c : V7Challenger)
    (init : c.state = (V7Challenger.init (v7BatchSeedBytes 0 fri)
      .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch).state)
    (rnd : c.round = 0) (dom : c.absorbDomain = .v7TranscriptAbsorbBatch)
    (sqz : c.squeezeDomain = .v7TranscriptSqueezeBatch)
    (nonempty : c.pending.size ≠ 0) :
    c.flushIfPending = {
      absorbDomain := .v7TranscriptAbsorbBatch
      squeezeDomain := .v7TranscriptSqueezeBatch
      state := absorbed fri c.pending.data.toList
      round := 1
      pending := ByteArray.empty
      squeezeCtr := 0
      outWords := #[]
      outPos := 8 } := by
  rw [V7Challenger.flushIfPending,ite_eq_right (by simpa using nonempty)]
  dsimp only
  rw [absorbed,flush_message,init,rnd,dom,sqz]
  rfl

/-- The exact logical state corresponding to `Flushed` in the first round. -/
theorem first_flush (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (d : Digest64) :
    let c := (beforeSample sys pre d).inner
    c.flushIfPending = {
      absorbDomain := .v7TranscriptAbsorbBatch
      squeezeDomain := .v7TranscriptSqueezeBatch
      state := absorbed sys.fri c.pending.data.toList
      round := 1
      pending := ByteArray.empty
      squeezeCtr := 0
      outWords := #[]
      outPos := 8 } := by
  obtain ⟨_,init,rnd,_,dom,sqz,_,_,nonempty⟩ := Messages.before_sample sys pre d
  exact flush_spec _ init rnd dom sqz nonempty

end Sample

/-- From the first call to sample an extension-field element through the
completed dirty flush. Four frames remain live on entry to counter-mode
compression. The pending buffer and its digest refer to the same preamble. -/
theorem ProductionRom.sample_flush {sys : System Goldilocks Digest64}
    {pre : BatchPreamble Goldilocks Digest64} {d : Digest64}
    (ok : ProductionRom.checkSample prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp+9 < Ram.CALL_STACK_BASE+32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 7263 24483
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        Hop3Phase3Absorbing tape s.mem sys.fri (Sample.beforeSample sys pre d).inner.pending.data.toList ∧
        8*(s.mem Ram.B2_NEXT_H).c0.toNat+8 < Goldilocks.order)
      (fun s u => Sample.Suspended u.mem sp ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat = (s.mem Ram.B2_NEXT_H).c0.toNat+26 ∧
        Sample.Flushed tape u.mem (Sample.beforeSample sys pre d).inner.flushIfPending.state ∧
        MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  simp only [ProductionRom.checkSample,ProductionRom.checkMessages,ProductionRom.checkObserve,
    Bool.and_eq_true,checkAt_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨baseOk,_⟩,_⟩,_⟩,_⟩,_⟩,caller⟩,_⟩,fl⟩,sq⟩,word⟩,base⟩,ext⟩ := ok
  obtain ⟨_,_,_,_,_,sub,_⟩ := ProductionRom.checked baseOk
  have h := Sample.first_flush sys pre d
  dsimp only at h
  rw [h]
  exact Sample.through_flush lo hi sub caller ext base word sq fl


/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.lengths

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.exec_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.exec_flush

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.first_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.first_flush

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.sample_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.sample_flush

end Cryptix.CertiWHIR.Exec.Hop3Rom
