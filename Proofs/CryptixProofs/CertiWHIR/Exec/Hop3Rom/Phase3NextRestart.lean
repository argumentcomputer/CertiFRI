import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3NextRestartState
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtPayload

/-! # Starting absorption after the β draw

The checked observer saves β, increments the round before writing the
header, and then appends the five coefficients in wire order. The proof
retains the caller's stack frame and all application cells. The round
bound ensures that the VM and the functional challenger use the same
round number in the eight-byte header.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2)
open Observe (beginPc digestPc beginStream)
open Restart (frame slow)
open private Initialize.exec_inc Initialize.exec_test
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private Observe.prepare kept safe move_arg call_addr unchanged
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe
open private Restart.enter Restart.finish_begin Restart.fixed Restart.saved
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Restart
open private BatchWord.counter_inc from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Word

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp ret r : Nat} {c : V7Challenger} {value v : GoldilocksExt5}

namespace NextRestart

private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp

private theorem begin_init {back : Nat} (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (sub : Hop3B2SubsCode prog b2) (code : CodeAt prog beginPc beginStream) :
    ExecLeadsP prog pubIo memSize tape beginPc (beginPc+39)
      (fun s => s.r3 = Goldilocks.ofNat back ∧ stack s.mem (sp+1) ∧
        s.mem Ram.CH_DIRTY = cell 0 ∧ s.mem Ram.CH_ROUND_ID = cell r ∧ s.mem Ram.CH_ABS_DOM = cell 14)
      (fun s u => stack u.mem (sp+2) ∧ u.mem (sp+1) = cell back ∧
        u.mem Ram.CH_ROUND_ID = cell (r+1) ∧ B2StreamInv tape u.mem 14 [] ∧
        handle u.mem = handle s.mem ∧
        MemAgreeOn (fun a => kept (sp+1) a ∧ a ≠ Ram.CH_ROUND_ID) s.mem u.mem) := by
  have c := codeAt_append_left code
  unfold Observe.prepare at c
  obtain ⟨cp,c1⟩ := codeAt_split c (n := 14) rfl
  obtain ⟨ct,c2⟩ := codeAt_split c1 (n := 7) rfl
  obtain ⟨ci,c3⟩ := codeAt_split c2 (n := 9) rfl
  intro fuel s hp ⟨ra,ss,hd,hr,ha⟩ run
  obtain ⟨f,t,hf,ht,pt,mt,rt⟩ := exec_emitPushRa_at (sp := sp+1) (retPc := back)
    (by unfold Ram.CALL_STACK_BASE; omega) (by unfold Ram.CALL_STACK_BASE; omega)
    cp fuel s hp ⟨ra,ss⟩ run
  have high (a : Nat) (h : 76 ≤ a) : t.mem a = s.mem a := by
    rw [mt, memWrite_ne (by omega), memWrite_ne (by unfold Ram.SP; omega)]
  obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ :=
    Initialize.exec_test (a := Ram.CH_DIRTY) (v := 1) (n := 0) (dst := beginPc+75)
      (by decide) (by decide) (by decide) (by decide) ct f t pt
      (by dsimp only; rw [high _ (by decide), hd]) rt
  obtain ⟨i,v,hi',hv,pv,mv,rv⟩ := Initialize.exec_inc (a := Ram.CH_ROUND_ID) (v := r)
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

private theorem begin_word (small : r+1 < Goldilocks.order) (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (sub : Hop3B2SubsCode prog b2) (code : CodeAt prog beginPc beginStream) :
    ExecLeadsP prog pubIo memSize tape (beginPc+39) digestPc
      (fun s => stack s.mem (sp+2) ∧ s.mem Ram.CH_ROUND_ID = cell (r+1) ∧
        B2StreamInv tape s.mem 14 [] ∧ 8 * (handle s.mem + 208) + 8 < Goldilocks.order)
      (fun s u => u.r3 = Goldilocks.ofNat (beginPc+57) ∧ stack u.mem (sp+2) ∧
        (u.mem Ram.ARG0).c0 = (u.mem Ram.CH_STATE_H).c0 ∧
        B2StreamInv tape u.mem 14 (Wire.encU64 (r+1)) ∧ handle u.mem ≤ handle s.mem + 208 ∧
        MemAgreeOn (kept (sp+2)) s.mem u.mem) := by
  have c := codeAt_append_left code
  unfold Observe.prepare at c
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
  have enc : Wire.encFelt (cell (r+1)).c0 = Wire.encU64 (r+1) :=
    congrArg Wire.encU64 (gl_toNat_ofNat_of_lt small)
  rw [rnd,enc] at buf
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

/-- The observer needs the saved transcript state and a clean pending buffer.
For a shard restart the old squeeze words, index and counter have been
discarded by the caller. None of them contributes to the next header. -/
structure Ready (tape : VmTape) (m : Mem) (c : V7Challenger) (r : Nat) : Prop where
  absorb : m Ram.CH_ABS_DOM = cell 14
  squeeze : m Ram.CH_SQZ_DOM = cell 15
  state : tape.b2Table (m Ram.CH_STATE_H).c0.toNat = c.state
  round : m Ram.CH_ROUND_ID = cell r
  dirty : m Ram.CH_DIRTY = cell 0
  pending : m Ram.CH_PEND_LEN = cell 0
  empty : c.pending = ByteArray.empty
  absorbDomain : c.absorbDomain = .v7TranscriptAbsorbBatch
  squeezeDomain : c.squeezeDomain = .v7TranscriptSqueezeBatch
  round_eq : c.round = r.toUInt64

theorem Ready.keep {m u : Mem} (h : Ready tape m c r)
    (same : ∀ a, 76 ≤ a → a ≤ 95 → u a = m a) : Ready tape u c r := by
  refine ⟨?_,?_,?_,?_,?_,?_,h.empty,h.absorbDomain,h.squeezeDomain,h.round_eq⟩
  all_goals rw [same _ (by decide) (by decide)]
  exact h.absorb
  exact h.squeeze
  exact h.state
  exact h.round
  exact h.dirty
  exact h.pending

private theorem exec_begin {back : Nat} (ord : back < Goldilocks.order)
    (small : r+1 < Goldilocks.order) (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (sub : Hop3B2SubsCode prog b2) (beginCode : CodeAt prog beginPc beginStream)
    (digCode : CodeAt prog digestPc (emitSubB2PushDigestH b2.pushU32WPc)) :
    ExecLeadsP prog pubIo memSize tape beginPc back
      (fun s => s.r3 = Goldilocks.ofNat back ∧ stack s.mem (sp+1) ∧
        Ready tape s.mem c r ∧ 8*(handle s.mem+1872)+8 < Goldilocks.order)
      (fun s u => stack u.mem (sp+1) ∧ Collecting tape u.mem c (r+1) [] ∧
        handle u.mem ≤ handle s.mem+1872 ∧ MemAgreeOn (Restart.fixed sp) s.mem u.mem) := by
  intro f s hp ⟨ra,ss,draw,budget⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨su,slot,rnd,stream,equal,keep⟩,ru⟩ :=
    begin_init (back := back) (r := r) lo hi sub beginCode f s hp ⟨ra,ss,draw.dirty,draw.round,draw.absorb⟩ run
  obtain ⟨j,v,hj,hv,pv,⟨call,sv,arg,buf,cost,app⟩,rv⟩ :=
    begin_word small lo hi sub beginCode g u pu ⟨su,rnd,stream,by omega⟩ ru
  have digest : tape.b2Table (v.mem Ram.ARG0).c0.toNat = c.state := by
    rw [arg,app _ (.inr (.inl (by decide))),keep _ ⟨.inr (.inl (by decide)),by decide⟩,draw.state]
  obtain ⟨k,w,hk,hw,pw,⟨sw,spent,pushed,app'⟩,rw'⟩ :=
    exec_subB2PushDigestH (domId := 14) (bs := Wire.encU64 (r+1)) (sp := sp+2)
      (ret := beginPc+57) (d := c.state) sub
      (by unfold Ram.CALL_STACK_BASE; omega) hi (by decide) (by decide) (by change 8+64 < 2^32; decide)
      digCode j v pv ⟨call,sv,digest,by unfold handle at equal cost budget; omega,buf⟩ rv
  have held : MemAgreeOn (kept (sp+2)) u.mem w.mem := memAgreeOn_trans app app'
  have savedSlot : w.mem (sp+1) = cell back :=
    (held _ (.inl ⟨by unfold Ram.CALL_STACK_BASE; omega,by omega⟩)).trans slot
  obtain ⟨l,z,hl,hz,pz,⟨sz,dirty,ctr,out,keptZ⟩,rz⟩ :=
    Restart.finish_begin ord lo hi beginCode k w pw ⟨sw,savedSlot⟩ rw'
  have same : MemAgreeOn (Restart.fixed sp) s.mem z.mem := by
    intro a ha
    unfold Restart.fixed frame Ram.CH_TMP0 Ram.CH_TMP1 Ram.CH_S0 Ram.CH_ABS_DOM Ram.CH_SQZ_DOM
      Ram.CH_STATE_H Ram.CH_PEND_LEN StdRam.APP_BASE at ha
    have low : kept (sp+1) a ∧ a ≠ Ram.CH_ROUND_ID := by
      unfold kept Ram.CALL_STACK_BASE StdRam.APP_BASE Ram.CH_ROUND_ID
      omega
    have high : kept (sp+2) a := by
      unfold kept Ram.CALL_STACK_BASE StdRam.APP_BASE
      omega
    rw [keptZ _ ⟨by unfold Ram.SP; omega,by omega⟩,held _ high,keep _ low]
  refine ⟨l,z,by omega,by omega,pz,⟨sz,?_,?_,same⟩,rz⟩
  · refine ⟨(same _ (.inr (.inr (.inr (.inl rfl))))).trans draw.absorb,
      (same _ (.inr (.inr (.inr (.inr (.inl rfl)))))).trans draw.squeeze,?_,?_,ctr,dirty,
      (same _ (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))).trans draw.pending,
      out,draw.empty,draw.absorbDomain,draw.squeezeDomain,by rw [draw.round_eq]; exact BatchWord.counter_inc small,?_⟩
    · rw [same _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),draw.state]
    · rw [keptZ _ (by decide),held _ (.inr (.inl (by decide))),rnd]
    · rw [List.append_nil]
      exact unchanged pushed (fun a low high => keptZ _ ⟨by unfold Ram.SP; omega,by omega⟩)
  · unfold handle at equal cost ⊢
    rw [keptZ _ (by decide)]
    omega

private theorem exec_restart (small : r+1 < Goldilocks.order) (lo : 10 ≤ sp) (hi : sp+8 < 42)
    (sub : Hop3B2SubsCode prog b2) (beginCode : CodeAt prog beginPc beginStream)
    (digCode : CodeAt prog digestPc (emitSubB2PushDigestH b2.pushU32WPc))
    (code : CodeAt prog 24335 slow) :
    ExecLeadsP prog pubIo memSize tape 24335 22729
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧ s.mem Ram.ARG0 = value ∧
        Ready tape s.mem c r ∧ 8*((s.mem Ram.B2_NEXT_H).c0.toNat+1872)+8 < Goldilocks.order)
      (fun s u => u.r3 = Goldilocks.ofNat 24359 ∧ u.mem Ram.SP = cell (sp+1) ∧
        u.mem sp = cell ret ∧ u.mem Ram.ARG0 = value ∧ Collecting tape u.mem c (r+1) [] ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat+1872 ∧
        MemAgreeOn (frame sp) s.mem u.mem) := by
  obtain ⟨_,tail⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨restore,jump⟩ := codeAt_split (codeAt_append_right tail) (n := 4) rfl
  intro f s hp ⟨ra,ss,arg,draw,budget⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨call,su,slot,hold,same,keep⟩,ru⟩ :=
    Restart.enter (ret := ret) (value := value) lo hi code f s hp ⟨ra,ss,arg⟩ run
  change handle u.mem = handle s.mem at same
  have live : Ready tape u.mem c r :=
    Ready.keep draw (fun a low high => keep _ (.inr (.inl ⟨low,high⟩)))
  obtain ⟨j,v,hj,hv,pv,⟨sv,collect,cost,app⟩,rv⟩ :=
    exec_begin (back := 24354) (by decide) (c := c) small lo hi sub beginCode digCode g u pu
      ⟨call,su,live,by rw [same]; exact budget⟩ ru
  obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ :=
    move_arg (by decide) (by decide) restore j v pv trivial rv
  obtain ⟨l,z,hl,hz,pz,ez,rz⟩ :=
    exec_jal (pc := 24358) (target := 22729) (by decide) (codeAt_head jump) k w pw trivial rw'
  have mz : z.mem = w.mem := by rw [ez]
  refine ⟨l,z,by omega,by omega,pz,
    ⟨by rw [ez],?_,?_,?_,congr collect ?_,?_,?_⟩,rz⟩
  · rw [mz,mw,memWrite_ne (by decide)]
    exact sv
  · rw [mz,mw,memWrite_ne (by unfold Ram.ARG0; omega),app _ (.inr (.inl rfl)),slot]
  · rw [mz,mw,memWrite_same,app _ (.inr (.inr (.inl rfl))),hold]
  · intro a _ high
    rw [mz,mw,memWrite_ne (by unfold Ram.ARG0; omega)]
  · rw [mz,mw,memWrite_ne (by decide)]
    rw [same] at cost
    exact cost
  · intro a ha
    have before : Restart.saved sp a := by
      unfold frame Ram.CH_TMP0 Ram.CH_TMP1 at ha
      unfold Restart.saved
      omega
    have ne : a ≠ Ram.ARG0 := by
      unfold frame Ram.CH_TMP0 Ram.CH_TMP1 StdRam.APP_BASE at ha
      unfold Ram.ARG0
      omega
    rw [mz,mw,memWrite_ne ne,app _ (.inl ha),keep _ before]

/-- Restart absorption from a clean state, including a restored shard fork. -/
theorem exec_ready (rom : ExtDispatch.Checked prog) (small : r+1 < Goldilocks.order)
    (lo : 10 ≤ sp) (hi : sp+8 < 42)
    (retOrd : ret < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 24330 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = v ∧ Ready tape s.mem c r ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat+2912)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = cell sp ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat+2912 ∧
        Collecting tape u.mem c (r+1) (ExtSlow.bytes v) ∧
        MemAgreeOn (Restart.frame sp) s.mem u.mem) := by
  obtain ⟨_,tail⟩ := codeAt_split rom.observer (n := 4) rfl
  obtain ⟨_,slow⟩ := codeAt_split tail (n := 1) rfl
  obtain ⟨startup,pop⟩ := codeAt_split slow (n := 24) rfl
  intro f s hp ⟨ra,ss,input,draw,budget⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨mt,rt3⟩,rt⟩ :=
    ExtDispatch.exec_dispatch (dirty := 0) (by decide) rom.observer f s hp draw.dirty run
  obtain ⟨j,u,hj,hu,pu,⟨ra',su,slot,held,collect,init,keep⟩,ru⟩ :=
    exec_restart (ret := ret) (value := v) (c := c) small lo hi rom.sub rom.beginCode
      rom.digest startup g t pt
      (by dsimp only; rw [mt]; exact ⟨rt3.trans ra,ss,input,draw,by omega⟩) rt
  rw [mt] at init keep
  have len : (header (r+1) c ++ []).length+40 < 2^32 := by
    rw [List.append_nil,header_length]
    decide
  obtain ⟨k,w,hk,hw,pw,⟨sw,cost,stream,same⟩,rw'⟩ :=
    ExtPush.exec_push (v := v) (sp := sp+1) (ret := 24359) (dom := 14)
      rom.sub (by omega) (by omega) (by decide) len rom.fast rom.slow j u pu
      ⟨ra',su,held,by omega,collect.stream⟩ ru
  obtain ⟨l,x,hl,hx,px,mx,rx⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) (retPc := ret) lo (by change sp+1 < 42; omega)
      retOrd pop k w pw ⟨sw,by rw [same _ (.inl ⟨lo,.inl (Nat.lt_succ_self _)⟩),slot]; rfl⟩ rw'
  have live : Collecting tape w.mem c (r+1) (ExtSlow.bytes v) := by
    rw [List.append_nil] at stream
    exact NextRestart.change collect (fun a low high => same _ (.inr (.inl ⟨low,by omega⟩))) stream
  refine ⟨l,x,by omega,by omega,px,⟨?_,?_,?_,?_⟩,rx⟩
  · rw [mx,memWrite_same]
  · rw [mx,memWrite_ne (by decide)]
    omega
  · apply NextRestart.congr live
    intro a low _
    rw [mx,memWrite_ne (by unfold Ram.SP; omega)]
  · intro a ha
    have old : ExtSlow.frame (sp+1) a := by
      unfold ExtSlow.frame Ram.CALL_STACK_BASE
      unfold Restart.frame Ram.CH_TMP0 Ram.CH_TMP1 at ha
      omega
    have ne : a ≠ Ram.SP := by
      unfold Restart.frame Ram.CH_TMP0 Ram.CH_TMP1 StdRam.APP_BASE at ha
      unfold Ram.SP
      omega
    rw [mx,memWrite_ne ne,same _ old,keep _ ha]

/-- A completed draw starts a new stream when the next extension is observed. -/
theorem exec_next (rom : ExtDispatch.Checked prog) (small : r+1 < Goldilocks.order)
    (lo : 10 ≤ sp) (hi : sp+8 < 42)
    (retOrd : ret < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 24330 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = v ∧ AfterDraw tape s.mem c r ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat+2912)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = cell sp ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat+2912 ∧
        Collecting tape u.mem c (r+1) (ExtSlow.bytes v) ∧
        MemAgreeOn (Restart.frame sp) s.mem u.mem) := by
  intro f s hp ⟨ra,ss,arg,draw,budget⟩ run
  exact exec_ready (ret := ret) (v := v) (c := c) rom small lo hi retOrd f s hp
    ⟨ra,ss,arg,⟨draw.absorb,draw.squeeze,draw.state,draw.round,draw.dirty,draw.pending,
      draw.empty,draw.absorbDomain,draw.squeezeDomain,draw.round_eq⟩,budget⟩ run

/-- A β observation follows the draw from round two. On return the
stream contains the new header and the exact 40 bytes of β. -/
theorem exec_beta (rom : ExtDispatch.Checked prog) (lo : 10 ≤ sp) (hi : sp+8 < 42)
    (retOrd : ret < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 24330 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = v ∧ AfterDraw tape s.mem c 2 ∧
        8*(handle s.mem+2912)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem+2912 ∧
        Collecting tape u.mem c 3 (ExtSlow.bytes v) ∧
        MemAgreeOn (Restart.frame sp) s.mem u.mem) :=
  exec_next (r := 2) (v := v) (c := c) rom (by decide) lo hi retOrd

/-- The installed batch challenger observes the same complete extension. -/
theorem pending_beta (c : V7Challenger) (v : GoldilocksExt5) (empty : c.pending = ByteArray.empty) :
    (v7BatchChallenger.observe ⟨c,true⟩ (.ext v)).inner.pending.data.toList = ExtSlow.bytes v := by
  change (c.pending ++ v.pushBytes ByteArray.empty).data.toList = _
  rw [empty,ByteArray.empty_append,Pins.ext_bytes]

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.exec_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_ready

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.exec_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_next

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.exec_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_beta

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.NextRestart.pending_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pending_beta

end NextRestart
end Cryptix.CertiWHIR.Exec.Hop3Rom
