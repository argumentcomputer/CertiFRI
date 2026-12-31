import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3NextWordFlush

/-! # Sampling an extension after a new batch observation

The first raw word finalizes a nonempty transcript and squeezes a fresh
block. Further calls use the current block or refill it after checking
the clean flag. The same transitions work after the pinned evaluations
and after observing beta. Bounded rejection remains explicit in the
sampling equation.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2 checkAt_iff)
open private Sample.pushed Sample.push_sp Sample.push_preserved Sample.exec_push_call
  Sample.exec_read Sample.read from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Sample
open private BatchWord.exec_idle BatchWord.frame_mono BatchWord.push_frame
  BatchWord.counter_nat BatchWord.counter_inc BatchWord.base_empty BatchWord.ext_empty
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Word

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp ret n r pos : Nat} {seen : List UInt8} {c next : V7Challenger} {d : Digest64}
  {x : GoldilocksExt5}

namespace NextWord

open NextRestart (Mem cell handle Collecting AfterDraw)

private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp

/-- Normalize the old squeeze counter when there are pending bytes.
The first raw word flushes those bytes before inspecting that counter. -/
private def first (c : V7Challenger) (seen : List UInt8) : V7Challenger :=
  { c with pending := ⟨seen.toArray⟩, squeezeCtr := 0, outWords := #[], outPos := 8 }

private theorem nonempty (pending : seen ≠ []) :
    (⟨seen.toArray⟩ : ByteArray).size ≠ 0 := by
  simpa [ByteArray.size] using pending

private theorem reset (empty : c.pending = ByteArray.empty) (pending : seen ≠ []) :
    (c.observeBytes ⟨seen.toArray⟩).sampleExt5Aux 64 = (first c seen).sampleExt5Aux 64 := by
  have same : (c.observeBytes ⟨seen.toArray⟩).flushIfPending = (first c seen).flushIfPending := by
    simp only [V7Challenger.flushIfPending,V7Challenger.observeBytes,first,empty,
      ByteArray.empty_append,beq_iff_eq,nonempty pending,↓reduceIte]
  have raw : (c.observeBytes ⟨seen.toArray⟩).sampleU64 = (first c seen).sampleU64 := by
    unfold V7Challenger.sampleU64
    rw [same]
  have base : (c.observeBytes ⟨seen.toArray⟩).sampleBaseAux 64 =
      (first c seen).sampleBaseAux 64 := by
    rw [show 64 = 63+1 from rfl,V7Challenger.sampleBaseAux,raw]
    rfl
  simp only [V7Challenger.sampleExt5Aux,base]

open Cryptix.CertiWHIR.Exec.WhirVerSchedule
  (pushDigest64_eq_append digestWordsList_eq pushDigest64_empty_eq_toBytes
    pushU64LE_eq_pushWord64) in
private theorem flush_message (c : V7Challenger) (seen : List UInt8)
    (round : r < Goldilocks.order) :
    (⟨(NextRestart.header r c ++ seen).toArray⟩ : ByteArray) =
      pushDigest64 (pushU64LE ByteArray.empty r.toUInt64) c.state ++ ⟨seen.toArray⟩ := by
  rw [pushDigest64_eq_append,← digestWordsList_eq,pushDigest64_empty_eq_toBytes]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_append,Array.toList_append,ByteArray.data_append,Array.toList_append,
    List.toList_toArray,pushU64LE_eq_pushWord64,pushWord64_eq_append_encU64,
    BatchWord.counter_nat round]
  change _ = (_ ++ seen.toArray.toList)
  rw [List.toList_toArray]
  rfl

private theorem first_flush {m : Mem} (state : Collecting tape m c r seen)
    (round : r < Goldilocks.order) (pending : seen ≠ []) :
    (first c seen).flushIfPending = {
      absorbDomain := .v7TranscriptAbsorbBatch
      squeezeDomain := .v7TranscriptSqueezeBatch
      state := absorbed r c seen
      round := r.toUInt64
      pending := ByteArray.empty
      squeezeCtr := 0
      outWords := #[]
      outPos := 8 } := by
  have ne : (first c seen).pending.size ≠ 0 := nonempty pending
  rw [V7Challenger.flushIfPending,ite_eq_right (by simpa using ne)]
  dsimp only [first]
  rw [absorbed,flush_message c seen round,state.round_eq,state.absorbDomain,state.squeezeDomain]
  rfl

private def blockWords (r : Nat) (d : Digest64) (n : Nat) := digest64Words (Sample.counterDigest r n d)
private def word (r : Nat) (d : Digest64) (n pos : Nat) := (blockWords r d n).getD pos 0

private def clean (r : Nat) (d : Digest64) (n pos : Nat) : V7Challenger := {
  absorbDomain := .v7TranscriptAbsorbBatch
  squeezeDomain := .v7TranscriptSqueezeBatch
  state := d
  round := r.toUInt64
  pending := ByteArray.empty
  squeezeCtr := (n+1).toUInt64
  outWords := blockWords r d n
  outPos := pos }

private structure Core (tape : VmTape) (m : Mem) (r : Nat) (d : Digest64) : Prop where
  absorb : m Ram.CH_ABS_DOM = cell 14
  squeeze : m Ram.CH_SQZ_DOM = cell 15
  state : tape.b2Table (m Ram.CH_STATE_H).c0.toNat = d
  round : m Ram.CH_ROUND_ID = cell r
  dirty : m Ram.CH_DIRTY = cell 0
  pending : m Ram.CH_PEND_LEN = cell 0

private structure Buffered (tape : VmTape) (m : Mem) (r : Nat) (d : Digest64) (n pos : Nat) : Prop where
  core : Core tape m r d
  ctr : m Ram.CH_SQZ_CTR = cell (n+1)
  index : m Ram.CH_OUT_POS = cell pos
  words : ∀ i, i < 8 → m (Ram.CH_WORDS+i) = u64AsWordCell (word r d n i)

private abbrev region (a : Nat) := 46 ≤ a ∧ a ≤ 99

private theorem core_keep {m u : Mem} (h : Core tape m r d)
    (keep : ∀ a, (76 ≤ a ∧ a ≤ 79) ∨ a = 82 ∨ a = 95 → u a = m a) :
    Core tape u r d := by
  constructor
  all_goals rw [keep _ (by decide)]
  exact h.absorb
  exact h.squeeze
  exact h.state
  exact h.round
  exact h.dirty
  exact h.pending

private theorem store_keep {m u : Mem} (h : Buffered tape m r d n pos)
    (keep : MemAgreeOn region m u) : Buffered tape u r d n pos := by
  refine ⟨core_keep h.core (fun _ ha => keep _ (by unfold region; omega)),
    by rw [keep _ (by unfold region; decide),h.ctr],
    by rw [keep _ (by unfold region; decide),h.index],?_⟩
  intro i hi
  rw [keep _ (by unfold region Ram.CH_WORDS; omega),h.words i hi]

private theorem sample_first {m : Mem} (state : Collecting tape m c r seen)
    (round : r < Goldilocks.order) (pending : seen ≠ []) :
    (first c seen).sampleU64 =
      (clean r (absorbed r c seen) 0 1,word r (absorbed r c seen) 0 0) := by
  rw [V7Challenger.sampleU64,first_flush state round pending]
  rfl

private theorem sample_inside (d : Digest64) (n : Nat) (lt : pos < 8) :
    (clean r d n pos).sampleU64 = (clean r d n (pos+1),word r d n pos) := by
  have inside : pos < (blockWords r d n).size := by simpa [blockWords,digest64Words] using lt
  have no : (clean r d n pos).flushIfPending = clean r d n pos := rfl
  rw [V7Challenger.sampleU64,no]
  simp only [clean,word,Array.getD,inside,↓reduceDIte]
  rfl

private theorem sample_again (d : Digest64) (small : n+2 < Goldilocks.order) :
    (clean r d n 8).sampleU64 = (clean r d (n+1) 1,word r d (n+1) 0) := by
  have no : (clean r d n 8).flushIfPending = clean r d n 8 := rfl
  have full : ¬ (clean r d n 8).outPos < (clean r d n 8).outWords.size := by
    simp [clean,blockWords,digest64Words]
  rw [V7Challenger.sampleU64,no,dite_eq_right full]
  rw [V7Challenger.squeezeBlock,no]
  dsimp only [clean]
  rw [BatchWord.counter_inc small]
  rfl

private def Inv (tape : VmTape) (c : V7Challenger) (r : Nat) (seen : List UInt8)
    (m : Mem) (q : V7Challenger) : Prop :=
  (q = first c seen ∧ Collecting tape m c r seen) ∨
  ∃ n pos, n+1 < Goldilocks.order ∧ pos ≤ 8 ∧ q = clean r (absorbed r c seen) n pos ∧
    Buffered tape m r (absorbed r c seen) n pos

private theorem stable : Sample.WordStable (Inv tape c r seen) := by
  intro m u q state keep
  rcases state with ⟨eq,h⟩ | ⟨n,p,small,lim,eq,h⟩
  · exact .inl ⟨eq,NextRestart.congr h (fun _ low high => keep _ ⟨low,by omega⟩)⟩
  · exact .inr ⟨n,p,small,lim,eq,store_keep h keep⟩

private def edge (tape : VmTape) (c : V7Challenger) (r : Nat) (seen : List UInt8)
    (m : Mem) (n : Nat) : Prop :=
  (n = 0 ∧ Collecting tape m c r seen) ∨
  (Core tape m r (absorbed r c seen) ∧ m Ram.CH_SQZ_CTR = cell n)

private theorem edge_push {m : Mem} (lo : 10 ≤ sp) (hi : sp < 42)
    (h : edge tape c r seen m n) : edge tape c r seen (Sample.pushed m sp ret) n := by
  have keep : MemAgreeOn region m (Sample.pushed m sp ret) :=
    fun _ ha => Sample.push_preserved lo hi (.inr (by unfold region at ha; omega))
  rcases h with ⟨eq,state⟩ | ⟨stored,ctr⟩
  · exact .inl ⟨eq,NextRestart.congr state (fun _ low high => keep _ ⟨low,by omega⟩)⟩
  · exact .inr ⟨core_keep stored (fun _ ha => keep _ (by unfold region; omega)),
      (keep _ (by unfold region; decide)).trans ctr⟩

private theorem exec_edge (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (sub : Hop3B2SubsCode prog b2) (code : CodeAt prog 24411 Sample.flush) :
    ExecLeadsP prog pubIo memSize tape 24411 24483
      (fun s => s.r3 = Goldilocks.ofNat 24483 ∧ stack s.mem sp ∧
        edge tape c r seen s.mem n ∧ 8*handle s.mem+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem+26 ∧
        Core tape u.mem r (absorbed r c seen) ∧ u.mem Ram.CH_SQZ_CTR = cell n ∧
        MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  intro fuel s hp ⟨ra,ss,which,budget⟩ run
  rcases which with ⟨rfl,state⟩ | ⟨stored,ctr⟩
  · obtain ⟨f,u,hf,hu,pu,⟨su,cost,done,keep⟩,ru⟩ :=
      exec_flush (ret := 24483) (c := c) (r := r) (seen := seen)
        lo hi (by decide) sub code fuel s hp ⟨ra,ss,state,budget⟩ run
    exact ⟨f,u,hf,hu,pu,⟨su,cost.le,
      ⟨done.absorb,done.squeeze,done.state,done.round,done.dirty,done.buffered⟩,done.ctr,keep⟩,ru⟩
  · obtain ⟨f,u,hf,hu,pu,⟨su,cost,same,keep⟩,ru⟩ :=
      BatchWord.exec_idle lo (by omega) code fuel s hp ⟨ra,ss,stored.dirty⟩ run
    exact ⟨f,u,hf,hu,pu,⟨su,cost.le.trans (Nat.le_add_right _ 26),
      core_keep stored (fun a ha => same a (by change 46 ≤ a ∧ a ≤ 99; omega)),
      (same _ (by decide)).trans ctr,keep⟩,ru⟩

private structure Code (prog : Array VmInstr) : Prop where
  sub : Hop3B2SubsCode prog b2
  reader : CodeAt prog 21561 Sample.readState
  flush : CodeAt prog 24411 Sample.flush
  squeeze : CodeAt prog 24468 Sample.squeeze
  raw : CodeAt prog 24586 Sample.sampleU64

private theorem exec_refill (round : r < Goldilocks.order) (lo : 10 ≤ sp) (hi : sp+6 < 42)
    (code : Code prog) (small : n < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 24468 24609
      (fun s => s.r3 = Goldilocks.ofNat 24609 ∧ stack s.mem sp ∧ edge tape c r seen s.mem n ∧
        8*(handle s.mem+52)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem+52 ∧
        Buffered tape u.mem r (absorbed r c seen) n 0 ∧ MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  intro fuel s hp ⟨ra,ss,which,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨ru3,mu⟩,ru⟩ :=
    Sample.exec_push_call (ret := 24609) lo (by omega) (by decide)
      (codeAt_append_left code.squeeze) fuel s hp ⟨ra,ss⟩ run
  have next : handle u.mem = handle s.mem := by
    unfold handle
    rw [mu,Sample.push_preserved lo (by omega) (.inl (by decide))]
  obtain ⟨g,v,hg,hv,pv,⟨sv,cost,core,ctr,keep⟩,rv⟩ :=
    exec_edge (c := c) (r := r) (seen := seen) (n := n) (sp := sp+1)
      (by omega) hi code.sub code.flush f u pu
      ⟨ru3,by rw [mu]; exact Sample.push_sp lo,by rw [mu]; exact edge_push lo (by omega) which,by omega⟩ ru
  have slot : v.mem sp = cell 24609 := by
    rw [keep _ (.inl ⟨lo,by omega⟩),mu,Sample.pushed,memWrite_same]
  obtain ⟨j,w,hj,hw,pw,⟨sw,used,counter,pos,ws,app⟩,rw'⟩ :=
    Sample.exec_blockBody (ret := 24609) (round := r) (d := absorbed r c seen)
      lo (by omega) (by decide) round small code.reader code.sub.cFeed5
      (codeAt_append_right code.squeeze) g v pv
      ⟨sv,slot,core.round,ctr,core.squeeze,core.state,by rw [next] at cost; unfold handle at cost budget; omega⟩ rv
  have core' : Core tape w.mem r (absorbed r c seen) := by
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
    rw [app _ (.inl ha),keep _ (BatchWord.frame_mono ha),mu,BatchWord.push_frame (by omega) _ ha]


private theorem exec_take (lo : 10 ≤ sp) (hi : sp+1 < 42) (retOrd : ret < Goldilocks.order)
    (valid : pos < 8) (code : Code prog) :
    ExecLeadsP prog pubIo memSize tape 24612 ret
      (fun s => s.r0 = Goldilocks.ofNat pos ∧ stack s.mem (sp+1) ∧ s.mem sp = cell ret ∧
        Buffered tape s.mem r d n pos)
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = u64AsWordCell (word r d n pos) ∧
        Buffered tape u.mem r d n (pos+1) ∧ handle u.mem = handle s.mem ∧
        MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  intro fuel s hp ⟨index,ss,slot,buf⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    Sample.exec_takeWord (w := word r d n pos) lo hi retOrd valid code.raw
      fuel s hp ⟨index,buf.words _ valid,ss,slot⟩ run
  have same (a : Nat) (ha : a ≠ Ram.SP ∧ a ≠ Ram.RET0 ∧ a ≠ Ram.CH_OUT_POS) :
      u.mem a = s.mem a := by
    rw [mu,memWrite_ne ha.1,memWrite_ne ha.2.2,memWrite_ne ha.2.1]
  have core : Core tape u.mem r d := core_keep buf.core (fun a ha => same _ (by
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
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧ Buffered tape s.mem r d n pos)
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = u64AsWordCell (word r d n pos) ∧
        Buffered tape u.mem r d n (pos+1) ∧ handle u.mem = handle s.mem ∧
        MemAgreeOn (Sample.frame sp) s.mem u.mem) := by
  intro fuel s hp ⟨ra,ss,buf⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨mu,r0⟩,ru⟩ := Sample.exec_word_prefix (ret := ret)
    lo (by omega) valid.le code.raw fuel s hp ⟨ra,ss,buf.index⟩ run
  rw [ite_eq_right valid.ne] at pu r0
  change u.mem = Sample.pushed s.mem sp ret at mu
  have live : Buffered tape u.mem r d n pos := by
    apply store_keep buf
    intro a ha
    rw [mu,Sample.push_preserved lo (by omega) (.inr (by unfold region at ha; omega))]
  obtain ⟨g,v,hg,hv,pv,⟨sv,result,next,cost,keep⟩,rv⟩ :=
    exec_take (r := r) (n := n) (d := d) lo (by omega) retOrd valid code f u pu
      ⟨r0,by rw [mu]; exact Sample.push_sp lo,by rw [mu,Sample.pushed,memWrite_same],live⟩ ru
  refine ⟨g,v,hg.trans hf,hu.trans hv,pv,⟨sv,result,next,?_,?_⟩,rv⟩
  · unfold handle at cost ⊢
    rw [cost,mu,Sample.push_preserved lo (by omega) (.inl (by decide))]
  · rw [mu] at keep
    exact memAgreeOn_trans (BatchWord.push_frame (by omega)) keep

private theorem exec_empty (round : r < Goldilocks.order) (lo : 10 ≤ sp) (hi : sp+7 < 42) (retOrd : ret < Goldilocks.order)
    (code : Code prog) (small : n < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 24586 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ stack s.mem sp ∧ edge tape c r seen s.mem n ∧
        s.mem Ram.CH_OUT_POS = cell 8 ∧ 8*(handle s.mem+52)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem Ram.RET0 = u64AsWordCell (word r (absorbed r c seen) n 0) ∧
        Buffered tape u.mem r (absorbed r c seen) n 1 ∧ handle u.mem ≤ handle s.mem+52 ∧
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
    exec_refill (c := c) (r := r) (seen := seen) (sp := sp+1) round (by omega) hi code small f u pu
      ⟨call,by rw [mu]; exact Sample.push_sp lo,by rw [mu]; exact edge_push lo (by omega) which,
        by rw [next]; exact budget⟩ ru
  have load : CodeAt prog 24609 (Sample.read Ram.CH_OUT_POS) :=
    codeAt_append_left (codeAt_append_right (codeAt_append_right (codeAt_append_right code.raw)))
  obtain ⟨j,w,hj,hw,pw,⟨mw,value,_⟩,rw'⟩ := Sample.exec_read (by decide) load g v pv trivial rv
  have slot : v.mem sp = cell ret := by
    rw [keep _ (.inl ⟨lo,by omega⟩),mu,Sample.pushed,memWrite_same]
  obtain ⟨k,x,hk,hx,px,⟨sx,result,after,used,app⟩,rx⟩ :=
    exec_take (r := r) (n := n) (d := absorbed r c seen) (pos := 0)
      lo (by omega) retOrd (by decide) code j w pw
      ⟨by rw [value,buf.index]; rfl,by rw [mw]; exact sv,by rw [mw,slot],by rw [mw]; exact buf⟩ rw'
  rw [mw] at used app
  refine ⟨k,x,by omega,by omega,px,⟨sx,result,after,by omega,?_⟩,rx⟩
  intro a ha
  rw [app _ ha,keep _ (BatchWord.frame_mono ha),mu,BatchWord.push_frame (by omega) _ ha]

private theorem step (round : r < Goldilocks.order) (pending : seen ≠ []) (code : Code prog) :
    Sample.WordStep prog pubIo memSize tape (Inv tape c r seen) := by
  intro sp ret q next w lo hi retOrd cap draw fuel s hp
  rintro ⟨ra,ss,mode,budget⟩ run
  rcases mode with ⟨rfl,h⟩ | ⟨n,pos,small,lim,rfl,h⟩
  · rw [sample_first h round pending] at draw
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj draw
    obtain ⟨f,u,hf,hu,pu,⟨su,val,buf,cost,keep⟩,ru⟩ :=
      exec_empty (c := c) (r := r) (seen := seen) (n := 0) round lo hi retOrd code (by decide)
        fuel s hp ⟨ra,ss,.inl ⟨rfl,h⟩,h.index,budget⟩ run
    refine ⟨f,u,hf,hu,pu,⟨su,val,.inr ⟨0,1,by decide,by decide,rfl,buf⟩,?_,cost,keep⟩,ru⟩
    change 1 ≤ _ + 1
    omega
  · by_cases lt : pos < 8
    · rw [sample_inside _ _ lt] at draw
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj draw
      obtain ⟨f,u,hf,hu,pu,⟨su,val,buf,cost,keep⟩,ru⟩ :=
        exec_buffered (r := r) (n := n) (d := absorbed r c seen) lo hi retOrd lt code
          fuel s hp ⟨ra,ss,h⟩ run
      exact ⟨f,u,hf,hu,pu,⟨su,val,.inr ⟨n,pos+1,small,lt,rfl,buf⟩,Nat.le_succ _,
        cost.le.trans (Nat.le_add_right _ 52),keep⟩,ru⟩
    · have last : pos = 8 := by omega
      subst pos
      change (n+1).toUInt64.toNat+1 < Goldilocks.order at cap
      rw [BatchWord.counter_nat small] at cap
      rw [sample_again _ cap] at draw
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj draw
      obtain ⟨f,u,hf,hu,pu,⟨su,val,buf,cost,keep⟩,ru⟩ :=
        exec_empty (c := c) (r := r) (seen := seen) (n := n+1) round lo hi retOrd code small
          fuel s hp ⟨ra,ss,.inr ⟨h.core,h.ctr⟩,h.index,budget⟩ run
      refine ⟨f,u,hf,hu,pu,⟨su,val,.inr ⟨n+1,1,cap,by decide,rfl,buf⟩,?_,cost,keep⟩,ru⟩
      change (n+2).toUInt64.toNat ≤ (n+1).toUInt64.toNat+1
      rw [BatchWord.counter_nat cap,BatchWord.counter_nat small]

private theorem sampled {m : Mem} (pending : seen ≠ [])
    (h : Inv tape c r seen m next)
    (sample : (first c seen).sampleExt5Aux 64 = (next,some x)) :
    AfterDraw tape m next r := by
  rcases h with ⟨eq,_⟩ | ⟨n,p,small,lim,rfl,buf⟩
  · have empty := BatchWord.ext_empty (first c seen) 64 (BatchWord.base_empty 63)
    rw [sample,eq] at empty
    exact False.elim (nonempty pending empty)
  · refine ⟨buf.core.absorb,buf.core.squeeze,buf.core.state,buf.core.round,?_,
      buf.core.dirty,buf.core.pending,buf.index,buf.words,lim,rfl,rfl,rfl,rfl,rfl⟩
    change m Ram.CH_SQZ_CTR = cell (n+1).toUInt64.toNat
    rw [BatchWord.counter_nat small]
    exact buf.ctr

end NextWord

open NextRestart (cell handle)

/-- A successful bounded extension draw from a nonempty observation.
The original counter has no effect because the next raw word flushes
the pending transcript. Each limb uses at most 64 word calls. -/
theorem ProductionRom.sample_next (ok : ProductionRom.checkSample prog = true)
    (lo : 10 ≤ sp) (hi : sp+9 < 42) (retOrd : ret < Goldilocks.order)
    (round : r < Goldilocks.order) (pending : seen ≠ [])
    (sample : (c.observeBytes ⟨seen.toArray⟩).sampleExt5Aux 64 = (next,some x)) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 24678 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        NextRestart.Collecting tape s.mem c r seen ∧
        8*(handle s.mem+16640)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Ram.RET0 = x ∧
        NextRestart.AfterDraw tape u.mem next r ∧ next.squeezeCtr.toNat ≤ 320 ∧
        handle u.mem ≤ handle s.mem+16640 ∧ MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  simp only [ProductionRom.checkSample,ProductionRom.checkMessages,ProductionRom.checkObserve,
    Bool.and_eq_true,checkAt_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨baseOk,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,reader⟩,flush⟩,sq⟩,raw⟩,base⟩,ext⟩ := ok
  obtain ⟨_,_,_,_,_,sub,_⟩ := ProductionRom.checked baseOk
  intro fuel s hp ⟨ra,ss,state,budget⟩ run
  have words : Sample.WordStep prog pubIo hop3Cdhz25ProdConfig.memSize tape
      (NextWord.Inv tape c r seen) :=
    NextWord.step round pending ⟨sub,reader,flush,sq,raw⟩
  have normalized := (NextWord.reset state.empty pending).symm.trans sample
  obtain ⟨f,u,hf,hu,pu,⟨su,value,live,count,cost,keep⟩,ru⟩ :=
    Sample.exec_ext (n := 64) (ret := ret) (c := NextWord.first c seen)
      (Inv := NextWord.Inv tape c r seen) NextWord.stable words lo hi retOrd base ext
      (by change 0+5*64 < Goldilocks.order; decide) normalized
      fuel s hp ⟨ra,ss,.inl ⟨rfl,state⟩,budget⟩ run
  exact ⟨f,u,hf,hu,pu,⟨su,value,NextWord.sampled pending live normalized,count,cost,keep⟩,ru⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.sample_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.sample_next

end Cryptix.CertiWHIR.Exec.Hop3Rom
