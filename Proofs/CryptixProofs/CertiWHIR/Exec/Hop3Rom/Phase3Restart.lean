import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Word

/-! # Restarting the Hop 3 batch absorb stream

The clean extension observer saves the entire extension cell before
entering the stream initializer, which advances round one to round two.
It then restores all five limbs before the call at PC 24358. The logical
challenger parameter remains the state immediately after the first draw.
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
open private Initialize.exec_set Initialize.exec_inc Initialize.exec_test
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private Observe.moveArg Observe.prepare Observe.finish kept safe move_arg call_addr unchanged
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp ret : Nat} {c : V7Challenger} {value : GoldilocksExt5} {seen more : List UInt8}

namespace Restart

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat

/-- All instructions from the clean branch target through the second JAL. -/
def slow : List VmInstr :=
  emitPushRa ++ ((Observe.moveArg Ram.ARG0 Ram.CH_S0 ++ [insJal beginPc]) ++
    (Observe.moveArg Ram.CH_S0 Ram.ARG0 ++ [insJal 22729]))

theorem slow_length : slow.length = 24 := by rfl

def header (c : V7Challenger) := Wire.encU64 2 ++ c.state.toBytes.data.toList

theorem header_length (c : V7Challenger) : (header c).length = 72 := by
  rw [header,List.length_append,Digest64.toBytes_length]
  rfl

def frame (sp a : Nat) :=
  (10 ≤ a ∧ (a < sp ∨ a = 42)) ∨ a = Ram.CH_TMP0 ∨ a = Ram.CH_TMP1 ∨ StdRam.APP_BASE ≤ a

/-- A dirty, streaming round-two challenger. The VM's legacy pending
length is zero because the payload already lives in the B2 stream. -/
structure Collecting (tape : VmTape) (m : Mem) (c : V7Challenger) (seen : List UInt8) : Prop where
  absorb : m Ram.CH_ABS_DOM = cell 14
  squeeze : m Ram.CH_SQZ_DOM = cell 15
  state : tape.b2Table (m Ram.CH_STATE_H).c0.toNat = c.state
  round : m Ram.CH_ROUND_ID = cell 2
  ctr : m Ram.CH_SQZ_CTR = cell 0
  dirty : m Ram.CH_DIRTY = cell 1
  pending : m Ram.CH_PEND_LEN = cell 0
  index : m Ram.CH_OUT_POS = cell 8
  empty : c.pending = ByteArray.empty
  absorbDomain : c.absorbDomain = .v7TranscriptAbsorbBatch
  squeezeDomain : c.squeezeDomain = .v7TranscriptSqueezeBatch
  round_one : c.round = 1
  stream : B2StreamInv tape m 14 (header c ++ seen)

theorem change {m m' : Mem} (h : Collecting tape m c seen)
    (same : ∀ a, 76 ≤ a → a ≤ 95 → m' a = m a)
    (stream : B2StreamInv tape m' 14 (header c ++ more)) :
    Collecting tape m' c more := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,h.empty,h.absorbDomain,h.squeezeDomain,h.round_one,stream⟩
  all_goals rw [same _ (by decide) (by decide)]
  exact h.absorb
  exact h.squeeze
  exact h.state
  exact h.round
  exact h.ctr
  exact h.dirty
  exact h.pending
  exact h.index

theorem congr {m m' : Mem} (h : Collecting tape m c seen)
    (same : ∀ a, 46 ≤ a → a ≤ 95 → m' a = m a) : Collecting tape m' c seen :=
  change h (fun a lo hi => same a (by omega) hi)
    (unchanged h.stream (fun a lo hi => same a lo (by omega)))

end Restart

namespace Restart

private theorem begin_init (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (sub : Hop3B2SubsCode prog b2) (code : CodeAt prog beginPc beginStream) :
    ExecLeadsP prog pubIo memSize tape beginPc (beginPc+39)
      (fun s => s.r3 = Goldilocks.ofNat 24354 ∧ stack s.mem (sp+1) ∧
        s.mem Ram.CH_DIRTY = cell 0 ∧ s.mem Ram.CH_ROUND_ID = cell 1 ∧ s.mem Ram.CH_ABS_DOM = cell 14)
      (fun s u => stack u.mem (sp+2) ∧ u.mem (sp+1) = cell 24354 ∧
        u.mem Ram.CH_ROUND_ID = cell 2 ∧ B2StreamInv tape u.mem 14 [] ∧
        handle u.mem = handle s.mem ∧
        MemAgreeOn (fun a => kept (sp+1) a ∧ a ≠ Ram.CH_ROUND_ID) s.mem u.mem) := by
  have c := codeAt_append_left code
  unfold Observe.prepare at c
  obtain ⟨cp,c1⟩ := codeAt_split c (n := 14) rfl
  obtain ⟨ct,c2⟩ := codeAt_split c1 (n := 7) rfl
  obtain ⟨ci,c3⟩ := codeAt_split c2 (n := 9) rfl
  intro fuel s hp ⟨ra,ss,hd,hr,ha⟩ run
  obtain ⟨f,t,hf,ht,pt,mt,rt⟩ := exec_emitPushRa_at (sp := sp+1) (retPc := 24354)
    (by unfold Ram.CALL_STACK_BASE; omega) (by unfold Ram.CALL_STACK_BASE; omega)
    cp fuel s hp ⟨ra,ss⟩ run
  have high (a : Nat) (h : 76 ≤ a) : t.mem a = s.mem a := by
    rw [mt, memWrite_ne (by omega), memWrite_ne (by unfold Ram.SP; omega)]
  obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ :=
    Initialize.exec_test (a := Ram.CH_DIRTY) (v := 1) (n := 0) (dst := beginPc+75)
      (by decide) (by decide) (by decide) (by decide) ct f t pt
      (by dsimp only; rw [high _ (by decide), hd]) rt
  obtain ⟨i,v,hi',hv,pv,mv,rv⟩ := Initialize.exec_inc (a := Ram.CH_ROUND_ID) (v := 1)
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

private theorem begin_word (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (sub : Hop3B2SubsCode prog b2) (code : CodeAt prog beginPc beginStream) :
    ExecLeadsP prog pubIo memSize tape (beginPc+39) digestPc
      (fun s => stack s.mem (sp+2) ∧ s.mem Ram.CH_ROUND_ID = cell 2 ∧
        B2StreamInv tape s.mem 14 [] ∧ 8 * (handle s.mem + 208) + 8 < Goldilocks.order)
      (fun s u => u.r3 = Goldilocks.ofNat (beginPc+57) ∧ stack u.mem (sp+2) ∧
        (u.mem Ram.ARG0).c0 = (u.mem Ram.CH_STATE_H).c0 ∧
        B2StreamInv tape u.mem 14 (Wire.encU64 2) ∧ handle u.mem ≤ handle s.mem + 208 ∧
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

end Restart

namespace Restart

private def saved (sp a : Nat) :=
  (10 ≤ a ∧ (a < sp ∨ a = 42)) ∨ (76 ≤ a ∧ a ≤ 95) ∨ StdRam.APP_BASE ≤ a

private theorem clean_keep {m u : Mem} (draw : Sample.AfterDraw tape m c)
    (same : ∀ a, 76 ≤ a → a ≤ 95 → u a = m a) :
    Sample.AfterDraw tape u c := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,draw.pos_le,draw.full,draw.empty,draw.absorbDomain,
    draw.squeezeDomain,draw.round_one⟩
  · rw [same _ (by decide) (by decide),draw.absorb]
  · rw [same _ (by decide) (by decide),draw.squeeze]
  · rw [same _ (by decide) (by decide),draw.state]
  · rw [same _ (by decide) (by decide),draw.round]
  · rw [same _ (by decide) (by decide),draw.ctr]
  · rw [same _ (by decide) (by decide),draw.dirty]
  · rw [same _ (by decide) (by decide),draw.pending]
  · rw [same _ (by decide) (by decide),draw.index]
  · intro j hj
    rw [same _ (by unfold Ram.CH_WORDS; omega) (by unfold Ram.CH_WORDS; omega),draw.words j hj]

private theorem enter (lo : 10 ≤ sp) (hi : sp+8 < 42) (code : CodeAt prog 24335 slow) :
    ExecLeadsP prog pubIo memSize tape 24335 beginPc
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧ s.mem Ram.ARG0 = value)
      (fun s u => u.r3 = Goldilocks.ofNat 24354 ∧ stack u.mem (sp+1) ∧ u.mem sp = cell ret ∧
        u.mem Ram.CH_S0 = value ∧ handle u.mem = handle s.mem ∧ MemAgreeOn (saved sp) s.mem u.mem) := by
  obtain ⟨push,c1⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨copy,jump⟩ := codeAt_split (codeAt_append_left c1) (n := 4) rfl
  intro f s hp ⟨ra,ss,arg⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := exec_emitPushRa_at (sp := sp) (retPc := ret)
    lo (by unfold Ram.CALL_STACK_BASE; omega) push f s hp ⟨ra,ss⟩ run
  obtain ⟨j,v,hj,hv,pv,mv,rv⟩ := move_arg (by decide) (by decide) copy g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_jal (target := beginPc) (by decide) (codeAt_head jump) j v pv trivial rv
  have mw : w.mem = v.mem := by rw [ew]
  refine ⟨k,w,by omega,by omega,pw,⟨by rw [ew],?_,?_,?_,?_,?_⟩,rw'⟩
  · unfold stack
    rw [mw,mv,memWrite_ne (by decide),mu,memWrite_ne (by unfold Ram.SP; omega),memWrite_same]
  · rw [mw,mv,memWrite_ne (by unfold Ram.CH_S0; omega),mu,memWrite_same]
  · rw [mw,mv,memWrite_same,mu,memWrite_ne (by unfold Ram.ARG0; omega),
      memWrite_ne (by decide),arg]
  · unfold handle
    rw [mw,mv,memWrite_ne (by decide),mu,memWrite_ne (by unfold Ram.B2_NEXT_H; omega),
      memWrite_ne (by decide)]
  · intro a ha
    unfold saved StdRam.APP_BASE at ha
    rw [mw,mv,memWrite_ne (by unfold Ram.CH_S0; omega),mu,memWrite_ne (by omega),
      memWrite_ne (by unfold Ram.SP; omega)]

private theorem finish_begin {back : Nat} (ord : back < Goldilocks.order)
    (lo : 10 ≤ sp) (hi : sp+8 < 42)
    (code : CodeAt prog beginPc beginStream) :
    ExecLeadsP prog pubIo memSize tape (beginPc+57) back
      (fun s => stack s.mem (sp+2) ∧ s.mem (sp+1) = cell back)
      (fun s u => stack u.mem (sp+1) ∧ u.mem Ram.CH_DIRTY = cell 1 ∧
        u.mem Ram.CH_SQZ_CTR = cell 0 ∧ u.mem Ram.CH_OUT_POS = cell 8 ∧
        MemAgreeOn (fun a => a ≠ Ram.SP ∧ (a < 80 ∨ 82 < a)) s.mem u.mem) := by
  have c := codeAt_append_right code
  unfold Observe.finish at c
  obtain ⟨cd,c1⟩ := codeAt_split c (n := 6) rfl
  obtain ⟨cs,c2⟩ := codeAt_split c1 (n := 6) rfl
  obtain ⟨co,pop⟩ := codeAt_split c2 (n := 6) rfl
  intro fuel s hp ⟨ss,slot⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨mt,_⟩,rt⟩ :=
    Initialize.exec_set (a := Ram.CH_DIRTY) (v := 1) (by decide) cd fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ :=
    Initialize.exec_set (a := Ram.CH_SQZ_CTR) (v := 0) (by decide) cs f t pt trivial rt
  obtain ⟨i,v,hi',hv,pv,⟨mv,_⟩,rv⟩ :=
    Initialize.exec_set (a := Ram.CH_OUT_POS) (v := 8) (by decide) co g u pu trivial ru
  have same (a : Nat) (ha : a < 80 ∨ 82 < a) : v.mem a = s.mem a := by
    rw [mv,memWrite_ne (by unfold Ram.CH_OUT_POS; omega),
      mu,memWrite_ne (by unfold Ram.CH_SQZ_CTR; omega),
      mt,memWrite_ne (by unfold Ram.CH_DIRTY; omega)]
  obtain ⟨j,w,hj,hw,pw,mw,rw'⟩ :=
    exec_emitPopRaAndRet_at (sp := sp+1) (retPc := back)
      (by unfold Ram.CALL_STACK_BASE; omega) (by unfold Ram.CALL_STACK_BASE; omega)
      ord pop i v pv
      ⟨by rw [same _ (.inl (by decide))]; exact ss,by rw [same _ (.inl (by omega)),slot]; rfl⟩ rv
  refine ⟨j,w,by omega,by omega,pw,⟨?_,?_,?_,?_,?_⟩,rw'⟩
  · unfold stack
    rw [mw,memWrite_same]
  · rw [mw,memWrite_ne (by decide),mv,memWrite_ne (by decide),mu,memWrite_ne (by decide),
      mt,memWrite_same]
  · rw [mw,memWrite_ne (by decide),mv,memWrite_ne (by decide),mu,memWrite_same]
  · rw [mw,memWrite_ne (by decide),mv,memWrite_same]
  · intro a ha
    rw [mw,memWrite_ne ha.1,same _ ha.2]

end Restart

namespace Restart

private def fixed (sp a : Nat) : Prop :=
  frame sp a ∨ a = sp ∨ a = Ram.CH_S0 ∨ a = Ram.CH_ABS_DOM ∨
    a = Ram.CH_SQZ_DOM ∨ a = Ram.CH_STATE_H ∨ a = Ram.CH_PEND_LEN

private theorem exec_begin (lo : 10 ≤ sp) (hi : sp + 8 < 42)
    (sub : Hop3B2SubsCode prog b2) (beginCode : CodeAt prog beginPc beginStream)
    (digCode : CodeAt prog digestPc (emitSubB2PushDigestH b2.pushU32WPc)) :
    ExecLeadsP prog pubIo memSize tape beginPc 24354
      (fun s => s.r3 = Goldilocks.ofNat 24354 ∧ stack s.mem (sp+1) ∧
        Sample.AfterDraw tape s.mem c ∧ 8*(handle s.mem+1872)+8 < Goldilocks.order)
      (fun s u => stack u.mem (sp+1) ∧ Collecting tape u.mem c [] ∧
        handle u.mem ≤ handle s.mem+1872 ∧ MemAgreeOn (fixed sp) s.mem u.mem) := by
  intro f s hp ⟨ra,ss,draw,budget⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨su,slot,rnd,stream,equal,keep⟩,ru⟩ :=
    begin_init lo hi sub beginCode f s hp ⟨ra,ss,draw.dirty,draw.round,draw.absorb⟩ run
  obtain ⟨j,v,hj,hv,pv,⟨call,sv,arg,buf,cost,app⟩,rv⟩ :=
    begin_word lo hi sub beginCode g u pu ⟨su,rnd,stream,by omega⟩ ru
  have digest : tape.b2Table (v.mem Ram.ARG0).c0.toNat = c.state := by
    rw [arg,app _ (.inr (.inl (by decide))),keep _ ⟨.inr (.inl (by decide)),by decide⟩,draw.state]
  obtain ⟨k,w,hk,hw,pw,⟨sw,spent,pushed,app'⟩,rw'⟩ :=
    exec_subB2PushDigestH (domId := 14) (bs := Wire.encU64 2) (sp := sp+2)
      (ret := beginPc+57) (d := c.state) sub
      (by unfold Ram.CALL_STACK_BASE; omega) hi (by decide) (by decide) (by decide)
      digCode j v pv ⟨call,sv,digest,by unfold handle at equal cost budget; omega,buf⟩ rv
  have held : MemAgreeOn (kept (sp+2)) u.mem w.mem := memAgreeOn_trans app app'
  have savedSlot : w.mem (sp+1) = cell 24354 :=
    (held _ (.inl ⟨by unfold Ram.CALL_STACK_BASE; omega,by omega⟩)).trans slot
  obtain ⟨l,z,hl,hz,pz,⟨sz,dirty,ctr,out,keptZ⟩,rz⟩ :=
    finish_begin (back := 24354) (by decide) lo hi beginCode k w pw ⟨sw,savedSlot⟩ rw'
  have same : MemAgreeOn (fixed sp) s.mem z.mem := by
    intro a ha
    unfold fixed frame Ram.CH_TMP0 Ram.CH_TMP1 Ram.CH_S0 Ram.CH_ABS_DOM Ram.CH_SQZ_DOM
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
      out,draw.empty,draw.absorbDomain,draw.squeezeDomain,draw.round_one,?_⟩
    · rw [same _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),draw.state]
    · rw [keptZ _ (by decide),held _ (.inr (.inl (by decide))),rnd]
    · rw [List.append_nil]
      exact unchanged pushed (fun a low high => keptZ _ ⟨by unfold Ram.SP; omega,by omega⟩)
  · unfold handle at equal cost ⊢
    rw [keptZ _ (by decide)]
    omega

/-- Slow entry through the call to the extension streamer. The
initialization budget covers one round word and eight digest words.
The saved return address is for the outer observer, whose pop is after
the extension streamer's return at PC 24359. -/
theorem exec_restart (lo : 10 ≤ sp) (hi : sp+8 < 42)
    (sub : Hop3B2SubsCode prog b2) (beginCode : CodeAt prog beginPc beginStream)
    (digCode : CodeAt prog digestPc (emitSubB2PushDigestH b2.pushU32WPc))
    (code : CodeAt prog 24335 slow) :
    ExecLeadsP prog pubIo memSize tape 24335 22729
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧ s.mem Ram.ARG0 = value ∧
        Sample.AfterDraw tape s.mem c ∧ 8*((s.mem Ram.B2_NEXT_H).c0.toNat+1872)+8 < Goldilocks.order)
      (fun s u => u.r3 = Goldilocks.ofNat 24359 ∧ u.mem Ram.SP = cell (sp+1) ∧
        u.mem sp = cell ret ∧ u.mem Ram.ARG0 = value ∧ Collecting tape u.mem c [] ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat+1872 ∧
        MemAgreeOn (frame sp) s.mem u.mem) := by
  obtain ⟨_,tail⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨restore,jump⟩ := codeAt_split (codeAt_append_right tail) (n := 4) rfl
  intro f s hp ⟨ra,ss,arg,draw,budget⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨call,su,slot,hold,same,keep⟩,ru⟩ :=
    enter (ret := ret) (value := value) lo hi code f s hp ⟨ra,ss,arg⟩ run
  have live : Sample.AfterDraw tape u.mem c :=
    clean_keep draw (fun a low high => keep _ (.inr (.inl ⟨low,high⟩)))
  obtain ⟨j,v,hj,hv,pv,⟨sv,collect,cost,app⟩,rv⟩ :=
    exec_begin (c := c) lo hi sub beginCode digCode g u pu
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
    have before : saved sp a := by
      unfold frame Ram.CH_TMP0 Ram.CH_TMP1 at ha
      unfold saved
      omega
    have ne : a ≠ Ram.ARG0 := by
      unfold frame Ram.CH_TMP0 Ram.CH_TMP1 StdRam.APP_BASE at ha
      unfold Ram.ARG0
      omega
    rw [mz,mw,memWrite_ne ne,app _ (.inl ha),keep _ before]

end Restart

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Restart.slow_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Restart.slow_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Restart.header_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Restart.header_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Restart.change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Restart.change

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Restart.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Restart.congr

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Restart.exec_restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Restart.exec_restart

end Cryptix.CertiWHIR.Exec.Hop3Rom
