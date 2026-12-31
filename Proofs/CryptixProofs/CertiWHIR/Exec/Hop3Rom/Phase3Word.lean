import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Squeeze
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Ext

/-! # Sampling one raw batch challenge word

The initial call enters with a pending absorption. A subsequent call
either reads the next buffered word or refills the empty buffer without
absorbing the transcript again. The word routine returns every raw word,
including those rejected by the caller. The caller has a separate
bounded-sampling theorem.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2 checkAt_iff)
open private Initialize.exec_test from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private unchanged change_stream from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe
open private Sample.pushed Sample.push_sp Sample.push_same Sample.push_preserved Sample.dirtyGuard
  Sample.exec_push_call Sample.exec_read Sample.read
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Sample

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp ret n pos : Nat} {sys : System Goldilocks Digest64}
  {pre : BatchPreamble Goldilocks Digest64} {d : Digest64}

namespace BatchWord

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp

private abbrev first (sys : System Goldilocks Digest64) (pre : BatchPreamble Goldilocks Digest64)
    (d : Digest64) := (Sample.beforeSample sys pre d).inner
private abbrev digest (sys : System Goldilocks Digest64) (pre : BatchPreamble Goldilocks Digest64)
    (d : Digest64) := (first sys pre d).flushIfPending.state
private def blockWords (d : Digest64) (n : Nat) := digest64Words (Sample.counterDigest 1 n d)
private def word (d : Digest64) (n pos : Nat) := (blockWords d n).getD pos 0

private def clean (d : Digest64) (n pos : Nat) : V7Challenger := {
  absorbDomain := .v7TranscriptAbsorbBatch
  squeezeDomain := .v7TranscriptSqueezeBatch
  state := d
  round := 1
  pending := ByteArray.empty
  squeezeCtr := (n+1).toUInt64
  outWords := blockWords d n
  outPos := pos }

private structure Core (tape : VmTape) (m : Mem) (d : Digest64) : Prop where
  absorb : m Ram.CH_ABS_DOM = cell 14
  squeeze : m Ram.CH_SQZ_DOM = cell 15
  state : tape.b2Table (m Ram.CH_STATE_H).c0.toNat = d
  round : m Ram.CH_ROUND_ID = cell 1
  dirty : m Ram.CH_DIRTY = cell 0
  pending : m Ram.CH_PEND_LEN = cell 0

private structure Buffered (tape : VmTape) (m : Mem) (d : Digest64) (n pos : Nat) : Prop where
  core : Core tape m d
  ctr : m Ram.CH_SQZ_CTR = cell (n+1)
  index : m Ram.CH_OUT_POS = cell pos
  words : ∀ i, i < 8 → m (Ram.CH_WORDS+i) = u64AsWordCell (word d n i)

private abbrev region (a : Nat) := 46 ≤ a ∧ a ≤ 99

private theorem core_keep {m u : Mem} (h : Core tape m d)
    (keep : ∀ a, (76 ≤ a ∧ a ≤ 79) ∨ a = 82 ∨ a = 95 → u a = m a) :
    Core tape u d := by
  constructor
  all_goals rw [keep _ (by decide)]
  exact h.absorb
  exact h.squeeze
  exact h.state
  exact h.round
  exact h.dirty
  exact h.pending

private theorem store_keep {m u : Mem} (h : Buffered tape m d n pos)
    (keep : MemAgreeOn region m u) : Buffered tape u d n pos := by
  refine ⟨core_keep h.core (fun _ ha => keep _ (by unfold region; omega)),
    by rw [keep _ (by unfold region; decide),h.ctr],
    by rw [keep _ (by unfold region; decide),h.index],?_⟩
  intro i hi
  rw [keep _ (by unfold region Ram.CH_WORDS; omega),h.words i hi]

private theorem initial_keep {m u : Mem} {fri : FriParams} {seen : List UInt8}
    (h : Hop3Phase3Absorbing tape m fri seen) (keep : MemAgreeOn region m u) :
    Hop3Phase3Absorbing tape u fri seen :=
  change_stream h (fun _ lo hi => keep _ ⟨by omega,hi⟩)
    (unchanged h.stream (fun _ lo hi => keep _ ⟨lo,by omega⟩))

private theorem counter_nat (small : n < Goldilocks.order) : n.toUInt64.toNat = n := by
  unfold Goldilocks.order at small
  simp [Nat.toUInt64]
  omega

private theorem counter_inc (small : n+1 < Goldilocks.order) : n.toUInt64+1 = (n+1).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add,counter_nat small,counter_nat (by omega)]
  change (n+1) % 2^64 = n+1
  exact Nat.mod_eq_of_lt (by unfold Goldilocks.order at small; omega)

private theorem sample_first (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (d : Digest64) :
    (first sys pre d).sampleU64 =
      (clean (digest sys pre d) 0 1,word (digest sys pre d) 0 0) := by
  have eq := Sample.first_flush sys pre d
  dsimp only at eq
  unfold digest first
  rw [V7Challenger.sampleU64,eq]
  rfl

private theorem sample_inside (d : Digest64) (n : Nat) (lt : pos < 8) :
    (clean d n pos).sampleU64 = (clean d n (pos+1),word d n pos) := by
  have inside : pos < (blockWords d n).size := by simpa [blockWords,digest64Words] using lt
  have no : (clean d n pos).flushIfPending = clean d n pos := rfl
  rw [V7Challenger.sampleU64,no]
  simp only [clean,word,Array.getD,inside,↓reduceDIte]
  rfl

private theorem sample_again (d : Digest64) (small : n+2 < Goldilocks.order) :
    (clean d n 8).sampleU64 = (clean d (n+1) 1,word d (n+1) 0) := by
  have no : (clean d n 8).flushIfPending = clean d n 8 := rfl
  have full : ¬ (clean d n 8).outPos < (clean d n 8).outWords.size := by
    simp [clean,blockWords,digest64Words]
  rw [V7Challenger.sampleU64,no,dite_eq_right full]
  rw [V7Challenger.squeezeBlock,no]
  dsimp only [clean]
  rw [counter_inc small]
  rfl

end BatchWord

open BatchWord in
/-- The first draw has a pending transcript. Later draws have a concrete
eight-word buffer, a bounded cursor, and the next squeeze counter. -/
def Sample.BatchWord (tape : VmTape) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (d : Digest64)
    (m : Nat → GoldilocksExt5) (c : V7Challenger) : Prop :=
  (c = first sys pre d ∧ Hop3Phase3Absorbing tape m sys.fri c.pending.data.toList) ∨
  ∃ n pos, n+1 < Goldilocks.order ∧ pos ≤ 8 ∧ c = clean (digest sys pre d) n pos ∧
    Buffered tape m (digest sys pre d) n pos

theorem Sample.BatchWord.initial {m : Nat → GoldilocksExt5}
    (state : Hop3Phase3Absorbing tape m sys.fri (Sample.beforeSample sys pre d).inner.pending.data.toList) :
    Sample.BatchWord tape sys pre d m (Sample.beforeSample sys pre d).inner := .inl ⟨rfl,state⟩

theorem Sample.batchWord_stable : Sample.WordStable (Sample.BatchWord tape sys pre d) := by
  intro m u c state keep
  rcases state with ⟨eq,h⟩ | ⟨n,p,small,lim,eq,h⟩
  · exact .inl ⟨eq,BatchWord.initial_keep h keep⟩
  · exact .inr ⟨n,p,small,lim,eq,BatchWord.store_keep h keep⟩

namespace BatchWord

private def edge (tape : VmTape) (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (d : Digest64) (m : Mem) (n : Nat) : Prop :=
  (n = 0 ∧ Hop3Phase3Absorbing tape m sys.fri (first sys pre d).pending.data.toList) ∨
  (Core tape m (digest sys pre d) ∧ m Ram.CH_SQZ_CTR = cell n)

private theorem edge_push {m : Mem} (lo : 10 ≤ sp) (hi : sp < 42)
    (h : edge tape sys pre d m n) : edge tape sys pre d (Sample.pushed m sp ret) n := by
  have keep : MemAgreeOn region m (Sample.pushed m sp ret) :=
    fun _ ha => Sample.push_preserved lo hi (.inr (by unfold region at ha; omega))
  rcases h with ⟨eq,state⟩ | ⟨stored,ctr⟩
  · exact .inl ⟨eq,initial_keep state keep⟩
  · exact .inr ⟨core_keep stored (fun _ ha => keep _ (by unfold region; omega)),
      (keep _ (by unfold region; decide)).trans ctr⟩

private theorem frame_mono {a : Nat} (h : Sample.frame sp a) : Sample.frame (sp+1) a := by
  unfold Sample.frame at *
  omega

private theorem push_frame {m : Mem} (hi : sp < 42) :
    MemAgreeOn (Sample.frame sp) m (Sample.pushed m sp ret) := by
  intro a ha
  unfold Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 StdRam.APP_BASE at ha
  exact Sample.push_same (by omega) (by unfold Ram.SP; omega)

private theorem exec_idle (lo : 10 ≤ sp) (hi : sp+1 < 42) (code : CodeAt prog 24411 Sample.flush) :
    ExecLeadsP prog pubIo memSize tape 24411 24483
      (fun s => s.r3 = Goldilocks.ofNat 24483 ∧ stack s.mem sp ∧ s.mem Ram.CH_DIRTY = cell 0)
      (fun s u => stack u.mem sp ∧ handle u.mem = handle s.mem ∧
        MemAgreeOn region s.mem u.mem ∧ MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  unfold Sample.flush at code
  obtain ⟨push,c1⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨test,c2⟩ := codeAt_split c1 (n := 7) rfl
  obtain ⟨_,pop⟩ := codeAt_split c2 (n := 26) rfl
  intro fuel s hp ⟨ra,ss,clean⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := 24483) lo hi push fuel s hp ⟨ra,ss⟩ run
  change u.mem = Sample.pushed s.mem sp 24483 at mu
  obtain ⟨g,v,hg,hv,pv,⟨mv,_⟩,rv⟩ :=
    Initialize.exec_test (a := Ram.CH_DIRTY) (n := 0) (v := 0) (dst := 24458)
      (by decide) (by decide) (by decide) (by decide) test f u pu
      (by dsimp only; rw [mu,Sample.push_preserved lo (by omega) (.inr (by decide)),clean]) ru
  rw [mu] at mv
  obtain ⟨j,w,hj,hw,pw,mw,rw'⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) (retPc := 24483) lo hi (by decide) pop g v pv
      ⟨by rw [mv]; exact Sample.push_sp lo,by rw [mv,Sample.pushed,memWrite_same]; rfl⟩ rv
  rw [mv] at mw
  refine ⟨j,w,by omega,by omega,pw,⟨?_,?_,?_,?_⟩,rw'⟩
  · unfold stack
    rw [mw,memWrite_same]
  · unfold handle
    rw [mw,memWrite_ne (by decide),Sample.push_preserved lo (by omega) (.inl (by decide))]
  · intro a ha
    unfold region at ha
    rw [mw,memWrite_ne (by unfold Ram.SP; omega),Sample.push_preserved lo (by omega) (.inr (by omega))]
  · intro a ha
    have ne : a ≠ Ram.SP := by
      unfold Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 StdRam.APP_BASE at ha
      unfold Ram.SP
      omega
    rw [mw,memWrite_ne ne,push_frame (by omega) _ ha]

private theorem exec_edge (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (sub : Hop3B2SubsCode prog b2) (code : CodeAt prog 24411 Sample.flush) :
    ExecLeadsP prog pubIo memSize tape 24411 24483
      (fun s => s.r3 = Goldilocks.ofNat 24483 ∧ stack s.mem sp ∧
        edge tape sys pre d s.mem n ∧ 8*handle s.mem+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem+26 ∧
        Core tape u.mem (digest sys pre d) ∧ u.mem Ram.CH_SQZ_CTR = cell n ∧
        MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  intro fuel s hp ⟨ra,ss,which,budget⟩ run
  rcases which with ⟨rfl,state⟩ | ⟨stored,ctr⟩
  · obtain ⟨f,u,hf,hu,pu,⟨su,cost,done,keep⟩,ru⟩ :=
      Sample.exec_flush (ret := 24483) (fri := sys.fri)
        (seen := (first sys pre d).pending.data.toList)
        lo hi (by decide) sub code fuel s hp ⟨ra,ss,state,budget⟩ run
    have value : digest sys pre d = Sample.absorbed sys.fri (first sys pre d).pending.data.toList := by
      have x := Sample.first_flush sys pre d
      dsimp only at x
      exact congrArg V7Challenger.state x
    refine ⟨f,u,hf,hu,pu,⟨su,cost.le,?_,done.ctr,keep⟩,ru⟩
    rw [value]
    exact ⟨done.absorb,done.squeeze,done.state,done.round,done.dirty,done.buffered⟩
  · obtain ⟨f,u,hf,hu,pu,⟨su,cost,same,keep⟩,ru⟩ :=
      exec_idle lo (by omega) code fuel s hp ⟨ra,ss,stored.dirty⟩ run
    exact ⟨f,u,hf,hu,pu,⟨su,by omega,
      core_keep stored (fun _ ha => same _ (by unfold region; omega)),
      (same _ (by unfold region; decide)).trans ctr,keep⟩,ru⟩

private structure Code (prog : Array VmInstr) : Prop where
  sub : Hop3B2SubsCode prog b2
  reader : CodeAt prog 21561 Sample.readState
  flush : CodeAt prog 24411 Sample.flush
  squeeze : CodeAt prog 24468 Sample.squeeze
  raw : CodeAt prog 24586 Sample.sampleU64

private theorem exec_refill (lo : 10 ≤ sp) (hi : sp+6 < 42)
    (code : Code prog) (small : n < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 24468 24609
      (fun s => s.r3 = Goldilocks.ofNat 24609 ∧ stack s.mem sp ∧ edge tape sys pre d s.mem n ∧
        8*(handle s.mem+52)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem+52 ∧
        Buffered tape u.mem (digest sys pre d) n 0 ∧ MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  intro fuel s hp ⟨ra,ss,which,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨ru3,mu⟩,ru⟩ :=
    Sample.exec_push_call (ret := 24609) lo (by omega) (by decide)
      (codeAt_append_left code.squeeze) fuel s hp ⟨ra,ss⟩ run
  have next : handle u.mem = handle s.mem := by
    unfold handle
    rw [mu,Sample.push_preserved lo (by omega) (.inl (by decide))]
  obtain ⟨g,v,hg,hv,pv,⟨sv,cost,core,ctr,keep⟩,rv⟩ :=
    exec_edge (sys := sys) (pre := pre) (d := d) (n := n) (sp := sp+1)
      (by omega) hi code.sub code.flush f u pu
      ⟨ru3,by rw [mu]; exact Sample.push_sp lo,by rw [mu]; exact edge_push lo (by omega) which,by omega⟩ ru
  have slot : v.mem sp = cell 24609 := by
    rw [keep _ (.inl ⟨lo,by omega⟩),mu,Sample.pushed,memWrite_same]
  obtain ⟨j,w,hj,hw,pw,⟨sw,used,counter,pos,ws,app⟩,rw'⟩ :=
    Sample.exec_blockBody (ret := 24609) (round := 1) (d := digest sys pre d)
      lo (by omega) (by decide) (by decide) small code.reader code.sub.cFeed5
      (codeAt_append_right code.squeeze) g v pv
      ⟨sv,slot,core.round,ctr,core.squeeze,core.state,by rw [next] at cost; unfold handle at cost budget; omega⟩ rv
  have core' : Core tape w.mem (digest sys pre d) := by
    apply core_keep core
    intro a ha
    exact app a (.inr (by
      unfold Ram.CH_ABS_DOM Ram.CH_ROUND_ID Ram.CH_DIRTY Ram.CH_PEND_LEN
      omega))
  refine ⟨j,w,by omega,by omega,pw,⟨?_,?_,⟨core',counter,pos,ws⟩,?_⟩,rw'⟩
  · exact sw
  · unfold handle at cost next ⊢
    omega
  · intro a ha
    rw [app _ (.inl ha),keep _ (frame_mono ha),mu,push_frame (by omega) _ ha]


private theorem exec_take (lo : 10 ≤ sp) (hi : sp+1 < 42) (retOrd : ret < Goldilocks.order)
    (valid : pos < 8) (code : Code prog) :
    ExecLeadsP prog pubIo memSize tape 24612 ret
      (fun s => s.r0 = Goldilocks.ofNat pos ∧ stack s.mem (sp+1) ∧ s.mem sp = cell ret ∧
        Buffered tape s.mem d n pos)
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = u64AsWordCell (word d n pos) ∧
        Buffered tape u.mem d n (pos+1) ∧ handle u.mem = handle s.mem ∧
        MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  intro fuel s hp ⟨index,ss,slot,buf⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    Sample.exec_takeWord (w := word d n pos) lo hi retOrd valid code.raw
      fuel s hp ⟨index,buf.words _ valid,ss,slot⟩ run
  have same (a : Nat) (ha : a ≠ Ram.SP ∧ a ≠ Ram.RET0 ∧ a ≠ Ram.CH_OUT_POS) :
      u.mem a = s.mem a := by
    rw [mu,memWrite_ne ha.1,memWrite_ne ha.2.2,memWrite_ne ha.2.1]
  have core : Core tape u.mem d := core_keep buf.core (fun a ha => same _ (by
    unfold Ram.SP Ram.RET0 Ram.CH_OUT_POS
    omega))
  refine ⟨f,u,hf,hu,pu,⟨?_,?_,⟨core,?_,?_,?_⟩,?_,?_⟩,ru⟩
  · unfold stack
    rw [mu,memWrite_same]
  · rw [mu,memWrite_ne (by decide),memWrite_ne (by decide),memWrite_same]
  · rw [same _ (by decide),buf.ctr]
  · rw [mu,memWrite_ne (by decide),memWrite_same]
  · intro i lt
    rw [same _ (by unfold Ram.SP Ram.RET0 Ram.CH_OUT_POS Ram.CH_WORDS; omega),buf.words i lt]
  · unfold handle
    rw [same _ (by decide)]
  · intro a ha
    apply same
    unfold Sample.frame Ram.CALL_STACK_BASE Ram.STD_S0 StdRam.APP_BASE at ha
    unfold Ram.SP Ram.RET0 Ram.CH_OUT_POS
    omega

private theorem exec_buffered (lo : 10 ≤ sp) (hi : sp+7 < 42) (retOrd : ret < Goldilocks.order)
    (valid : pos < 8) (code : Code prog) :
    ExecLeadsP prog pubIo memSize tape 24586 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧ Buffered tape s.mem d n pos)
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = u64AsWordCell (word d n pos) ∧
        Buffered tape u.mem d n (pos+1) ∧ handle u.mem = handle s.mem ∧
        MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  intro fuel s hp ⟨ra,ss,buf⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨mu,r0⟩,ru⟩ := Sample.exec_word_prefix (ret := ret)
    lo (by omega) valid.le code.raw fuel s hp ⟨ra,ss,buf.index⟩ run
  rw [ite_eq_right valid.ne] at pu r0
  change u.mem = Sample.pushed s.mem sp ret at mu
  have live : Buffered tape u.mem d n pos := by
    apply store_keep buf
    intro a ha
    rw [mu,Sample.push_preserved lo (by omega) (.inr (by unfold region at ha; omega))]
  obtain ⟨g,v,hg,hv,pv,⟨sv,result,next,cost,keep⟩,rv⟩ :=
    exec_take (n := n) (d := d) lo (by omega) retOrd valid code f u pu
      ⟨r0,by rw [mu]; exact Sample.push_sp lo,by rw [mu,Sample.pushed,memWrite_same],live⟩ ru
  refine ⟨g,v,hg.trans hf,hu.trans hv,pv,⟨sv,result,next,?_,?_⟩,rv⟩
  · unfold handle at cost ⊢
    rw [cost,mu,Sample.push_preserved lo (by omega) (.inl (by decide))]
  · rw [mu] at keep
    exact memAgreeOn_trans (push_frame (by omega)) keep

private theorem exec_empty (lo : 10 ≤ sp) (hi : sp+7 < 42) (retOrd : ret < Goldilocks.order)
    (code : Code prog) (small : n < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 24586 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧ edge tape sys pre d s.mem n ∧
        s.mem Ram.CH_OUT_POS = cell 8 ∧ 8*(handle s.mem+52)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = u64AsWordCell (word (digest sys pre d) n 0) ∧
        Buffered tape u.mem (digest sys pre d) n 1 ∧ handle u.mem ≤ handle s.mem+52 ∧
        MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  intro fuel s hp ⟨ra,ss,which,pos,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨mu,call⟩,ru⟩ := Sample.exec_word_prefix (ret := ret) (pos := 8)
    lo (by omega) (by decide) code.raw fuel s hp ⟨ra,ss,pos⟩ run
  rw [ite_eq_left rfl] at pu call
  change u.mem = Sample.pushed s.mem sp ret at mu
  have next : handle u.mem = handle s.mem := by
    unfold handle
    rw [mu,Sample.push_preserved lo (by omega) (.inl (by decide))]
  obtain ⟨g,v,hg,hv,pv,⟨sv,cost,buf,keep⟩,rv⟩ :=
    exec_refill (sys := sys) (pre := pre) (d := d) (sp := sp+1) (by omega) hi code small f u pu
      ⟨call,by rw [mu]; exact Sample.push_sp lo,by rw [mu]; exact edge_push lo (by omega) which,
        by rw [next]; exact budget⟩ ru
  have load : CodeAt prog 24609 (Sample.read Ram.CH_OUT_POS) :=
    codeAt_append_left (codeAt_append_right (codeAt_append_right (codeAt_append_right code.raw)))
  obtain ⟨j,w,hj,hw,pw,⟨mw,value,_⟩,rw'⟩ := Sample.exec_read (by decide) load g v pv trivial rv
  have slot : v.mem sp = cell ret := by
    rw [keep _ (.inl ⟨lo,by omega⟩),mu,Sample.pushed,memWrite_same]
  obtain ⟨k,x,hk,hx,px,⟨sx,result,after,used,app⟩,rx⟩ :=
    exec_take (n := n) (d := digest sys pre d) (pos := 0)
      lo (by omega) retOrd (by decide) code j w pw
      ⟨by rw [value,buf.index]; rfl,by rw [mw]; exact sv,by rw [mw,slot],by rw [mw]; exact buf⟩ rw'
  rw [mw] at used app
  refine ⟨k,x,by omega,by omega,px,⟨sx,result,after,by omega,?_⟩,rx⟩
  intro a ha
  rw [app _ ha,keep _ (frame_mono ha),mu,push_frame (by omega) _ ha]

private theorem step (code : Code prog) :
    Sample.WordStep prog pubIo memSize tape (Sample.BatchWord tape sys pre d) := by
  intro sp ret c next w lo hi retOrd cap draw fuel s hp
  rintro ⟨ra,ss,mode,budget⟩ run
  rcases mode with ⟨rfl,h⟩ | ⟨n,pos,small,lim,rfl,h⟩
  · rw [sample_first] at draw
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj draw
    obtain ⟨f,u,hf,hu,pu,⟨su,val,buf,cost,keep⟩,ru⟩ :=
      exec_empty (sys := sys) (pre := pre) (d := d) (n := 0) lo hi retOrd code (by decide)
        fuel s hp ⟨ra,ss,.inl ⟨rfl,h⟩,h.output,budget⟩ run
    refine ⟨f,u,hf,hu,pu,⟨su,val,.inr ⟨0,1,by decide,by decide,rfl,buf⟩,?_,cost,keep⟩,ru⟩
    change 1 ≤ _ + 1
    omega
  · by_cases lt : pos < 8
    · rw [sample_inside _ _ lt] at draw
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj draw
      obtain ⟨f,u,hf,hu,pu,⟨su,val,buf,cost,keep⟩,ru⟩ :=
        exec_buffered (n := n) (d := digest sys pre d) lo hi retOrd lt code
          fuel s hp ⟨ra,ss,h⟩ run
      exact ⟨f,u,hf,hu,pu,⟨su,val,.inr ⟨n,pos+1,small,lt,rfl,buf⟩,Nat.le_succ _,
        cost.le.trans (Nat.le_add_right _ 52),keep⟩,ru⟩
    · have last : pos = 8 := by omega
      subst pos
      change (n+1).toUInt64.toNat+1 < Goldilocks.order at cap
      rw [counter_nat small] at cap
      rw [sample_again _ cap] at draw
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj draw
      obtain ⟨f,u,hf,hu,pu,⟨su,val,buf,cost,keep⟩,ru⟩ :=
        exec_empty (sys := sys) (pre := pre) (d := d) (n := n+1) lo hi retOrd code small
          fuel s hp ⟨ra,ss,.inr ⟨h.core,h.ctr⟩,h.index,budget⟩ run
      refine ⟨f,u,hf,hu,pu,⟨su,val,.inr ⟨n+1,1,cap,by decide,rfl,buf⟩,?_,cost,keep⟩,ru⟩
      change (n+2).toUInt64.toNat ≤ (n+1).toUInt64.toNat+1
      rw [counter_nat cap,counter_nat small]

end BatchWord

/-- The concrete production program supplies every raw draw used by the
bounded caller. Raw words that are not field elements remain visible. -/
theorem ProductionRom.word_step (ok : ProductionRom.checkSample prog = true) :
    Sample.WordStep prog pubIo hop3Cdhz25ProdConfig.memSize tape (Sample.BatchWord tape sys pre d) := by
  simp only [ProductionRom.checkSample,ProductionRom.checkMessages,ProductionRom.checkObserve,
    Bool.and_eq_true,checkAt_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨baseOk,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,reader⟩,flush⟩,sq⟩,raw⟩,_⟩,_⟩ := ok
  obtain ⟨_,_,_,_,_,sub,_⟩ := ProductionRom.checked baseOk
  exact BatchWord.step ⟨sub,reader,flush,sq,raw⟩

/-- Execute the first batch sample, including the store to Z₀, whenever
each of its five limbs succeeds within the verifier's 64-word bound. -/
theorem ProductionRom.sample_first {next : V7Challenger} {x : GoldilocksExt5}
    (ok : ProductionRom.checkSample prog = true) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (sample : (Sample.beforeSample sys pre d).inner.sampleExt5Aux 64 = (next,some x)) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 7263 7270
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        Hop3Phase3Absorbing tape s.mem sys.fri (Sample.beforeSample sys pre d).inner.pending.data.toList ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat+16640)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        u.mem Hop3ProdRam.z0 = x ∧ Sample.BatchWord tape sys pre d u.mem next ∧
        next.squeezeCtr.toNat ≤ 320 ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat+16640 ∧
        MemAgreeOn (Sample.firstFrame sp) s.mem u.mem) :=
  execLeadsP_conseq (ProductionRom.exec_first_ext (Inv := Sample.BatchWord tape sys pre d)
    Sample.batchWord_stable (ProductionRom.word_step ok) ok lo hi sample)
    (fun _ h => ⟨h.1,Sample.BatchWord.initial h.2.1,h.2.2⟩) (fun _ _ _ h => h)

namespace BatchWord

private theorem flush_empty (c : V7Challenger) : c.flushIfPending.pending.size = 0 := by
  unfold V7Challenger.flushIfPending
  split
  · rename_i h
    exact beq_iff_eq.mp h
  · rfl

private theorem word_empty (c : V7Challenger) : c.sampleU64.1.pending.size = 0 := by
  unfold V7Challenger.sampleU64
  dsimp only
  split
  · exact flush_empty c
  · exact flush_empty c.flushIfPending

private theorem base_empty (n : Nat) (c : V7Challenger) :
    (c.sampleBaseAux (n+1)).1.pending.size = 0 := by
  induction n generalizing c with
  | zero =>
    rw [V7Challenger.sampleBaseAux]
    dsimp only
    split <;> exact word_empty c
  | succ n ih =>
    rw [V7Challenger.sampleBaseAux]
    dsimp only
    split
    · exact word_empty c
    · exact ih _

private theorem ext_empty (c : V7Challenger) (n : Nat)
    (empty : ∀ ch : V7Challenger, (ch.sampleBaseAux n).1.pending.size = 0) :
    (c.sampleExt5Aux n).1.pending.size = 0 := by
  unfold V7Challenger.sampleExt5Aux
  dsimp only
  split <;> exact empty _

end BatchWord

/-- Concrete reusable RAM and challenger facts for a completed first draw. -/
structure Sample.AfterDraw (tape : VmTape) (m : Nat → GoldilocksExt5) (c : V7Challenger) : Prop where
  absorb : m Ram.CH_ABS_DOM = GoldilocksExt5.embed (Goldilocks.ofNat 14)
  squeeze : m Ram.CH_SQZ_DOM = GoldilocksExt5.embed (Goldilocks.ofNat 15)
  state : tape.b2Table (m Ram.CH_STATE_H).c0.toNat = c.state
  round : m Ram.CH_ROUND_ID = GoldilocksExt5.embed (Goldilocks.ofNat 1)
  ctr : m Ram.CH_SQZ_CTR = GoldilocksExt5.embed (Goldilocks.ofNat c.squeezeCtr.toNat)
  dirty : m Ram.CH_DIRTY = GoldilocksExt5.embed (Goldilocks.ofNat 0)
  pending : m Ram.CH_PEND_LEN = GoldilocksExt5.embed (Goldilocks.ofNat 0)
  index : m Ram.CH_OUT_POS = GoldilocksExt5.embed (Goldilocks.ofNat c.outPos)
  words : ∀ i, i < 8 → m (Ram.CH_WORDS+i) = u64AsWordCell (c.outWords.getD i 0)
  pos_le : c.outPos ≤ 8
  full : c.outWords.size = 8
  empty : c.pending = ByteArray.empty
  absorbDomain : c.absorbDomain = .v7TranscriptAbsorbBatch
  squeezeDomain : c.squeezeDomain = .v7TranscriptSqueezeBatch
  round_one : c.round = 1

theorem Sample.BatchWord.sampled {m : Nat → GoldilocksExt5}
    {next : V7Challenger} {x : GoldilocksExt5}
    (h : Sample.BatchWord tape sys pre d m next)
    (sample : (Sample.beforeSample sys pre d).inner.sampleExt5Aux 64 = (next,some x)) :
    Sample.AfterDraw tape m next := by
  rcases h with ⟨eq,_⟩ | ⟨n,p,small,lim,rfl,buf⟩
  · have empty := BatchWord.ext_empty (Sample.beforeSample sys pre d).inner 64 (BatchWord.base_empty 63)
    rw [sample,eq] at empty
    exact False.elim ((Messages.before_sample sys pre d).2.2.2.2.2.2.2.2 empty)
  · refine ⟨buf.core.absorb,buf.core.squeeze,buf.core.state,buf.core.round,?_,
      buf.core.dirty,buf.core.pending,buf.index,buf.words,lim,rfl,rfl,rfl,rfl,rfl⟩
    change m Ram.CH_SQZ_CTR = GoldilocksExt5.embed (Goldilocks.ofNat (n+1).toUInt64.toNat)
    rw [BatchWord.counter_nat small]
    exact buf.ctr

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.BatchWord.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.BatchWord.initial

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.batchWord_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.batchWord_stable

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.word_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.word_step

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.sample_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.sample_first

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Sample.BatchWord.sampled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sample.BatchWord.sampled

end Cryptix.CertiWHIR.Exec.Hop3Rom
