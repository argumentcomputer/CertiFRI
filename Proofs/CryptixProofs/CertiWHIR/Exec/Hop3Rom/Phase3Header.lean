import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Shape
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages

/-! # Hop 3 Phase 3 preprocessing and shard headers

The optional digest and shard count lead into the header loop. Each
nonterminal iteration observes the active flags, the stage-one commitment,
the log-degree list and the claim count before loading the claim cursor.
The terminal branch jumps to the separate message block.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2 checkAt checkAt_iff)
open Observe (beginPc observePc observeVal beginStream)
open private Initialize.exec_set Initialize.exec_test Initialize.exec_copy
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private call_addr unchanged prefix_length
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe

open ObserveVk (digestObserverPc digestObserver)
open private ObserveVk.saved ObserveVk.begin_dirty ObserveVk.app_saved
  ObserveVk.digest_preserved ObserveVk.outside room_left room_right total_bound
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk
open private Messages.zero Messages.test Messages.readTo Messages.exec_test Messages.exec_read
  Messages.low from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp j : Nat} {fri : FriParams} {d : Digest64} {sys : System Goldilocks Digest64}
  {vkMeta : V7VkDigestMeta} {pre : BatchPreamble Goldilocks Digest64} {seen : List UInt8}

namespace Header

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp
private abbrev t := Hop3ProdRam.t

private def optionalCode :=
  (emitLoadAbs Hop3ProdRam.hasPrep ++ emitBeqImm 0 6820) ++
    emitB2PushValImm Hop3ProdRam.prepCommit digestObserverPc

private def startCode := optionalCode ++
  (emitB2PushValAddr Hop3ProdRam.nShards observePc ++ Messages.zero (t 0))

private def scale (k off dst : Nat) :=
  emitLoadAbs (t 0) ++ ([insScaleR0 k off] ++ emitStoreR0Abs dst)

private def test := Messages.test Hop3ProdRam.nShards (t 0) 7138

private def activeCode :=
  scale Hop3ProdRam.maxCirc 0 (t 1) ++ (Messages.zero (t 2) ++
    Messages.sliceCode 6858 Hop3ProdRam.hdrActive Hop3ProdRam.nCirc (t 1) (t 2) (t 3))

private def digestCode := scale 16 Hop3ProdRam.hdrS1Com Ram.ARG0 ++ [insJal digestObserverPc]

private def countCode (base : Nat) :=
  Messages.readTo base (t 0) (t 2) ++ emitB2PushValAddr (t 2) observePc

private def logsCode := countCode Hop3ProdRam.hdrNAct ++ (Messages.zero (t 3) ++
  Messages.sliceCode 6937 Hop3ProdRam.hdrLogDeg (t 2) (t 1) (t 3) (t 4))

private def claimsCode := countCode Hop3ProdRam.claimsCnt ++
  (Messages.readTo Hop3ProdRam.claimsOff (t 0) (t 3) ++ Messages.zero (t 4))

/-- All instructions from the shape loop exit to the first claim-loop test. -/
def main := startCode ++ (test ++ (activeCode ++ (digestCode ++ (logsCode ++ claimsCode))))

theorem main_length : main.length = 211 := by rfl

end Header

def ProductionRom.checkHeader (prog : Array VmInstr) : Bool :=
  ProductionRom.checkShape prog && checkAt prog 6806 Header.main

namespace Header

private structure Checked (prog : Array VmInstr) : Prop where
  sub : Hop3B2SubsCode prog b2
  obs : CodeAt prog observePc observeVal
  beginCode : CodeAt prog beginPc beginStream
  digest : CodeAt prog digestObserverPc digestObserver
  start : CodeAt prog 6806 startCode
  branch : CodeAt prog 6835 test
  active : CodeAt prog 6843 activeCode
  stage1 : CodeAt prog 6901 digestCode
  logs : CodeAt prog 6911 logsCode
  claims : CodeAt prog 6980 claimsCode

private theorem checked (ok : ProductionRom.checkHeader prog = true) : Checked prog := by
  obtain ⟨prev,caller⟩ := Bool.and_eq_true_iff.mp ok
  simp only [ProductionRom.checkShape, ProductionRom.checkVkAuth, ProductionRom.checkVk,
    ProductionRom.checkObserve, Bool.and_eq_true, checkAt_iff] at prev
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨base,_⟩,obs⟩,beg⟩,_⟩,_⟩,dig⟩,_⟩,_⟩,_⟩ := prev
  obtain ⟨_,_,_,_,_,sub,_⟩ := ProductionRom.checked base
  obtain ⟨start,a⟩ := codeAt_split (checkAt_iff.mp caller) (n := 29) rfl
  obtain ⟨branch,b⟩ := codeAt_split a (n := 8) rfl
  obtain ⟨active,c⟩ := codeAt_split b (n := 58) rfl
  obtain ⟨stage1,e⟩ := codeAt_split c (n := 10) rfl
  obtain ⟨logs,claims⟩ := codeAt_split e (n := 69) rfl
  exact ⟨sub,obs,beg,dig,start,branch,active,stage1,logs,claims⟩

end Header

namespace Header

private theorem call_digest {m : Mem} {base ret : Nat} (lo : 10 ≤ sp) (hi : sp + 7 < 42)
    (code : CodeAt prog digestObserverPc digestObserver)
    (beginCode : CodeAt prog beginPc beginStream) :
    ExecLeadsP prog pubIo memSize tape digestObserverPc b2.pushDigPc
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem = memWrite m Ram.ARG0 (cell base) ∧
        stack m sp ∧ m Ram.CH_DIRTY = cell 1)
      (fun _ u => u.r3 = Goldilocks.ofNat (digestObserverPc+32) ∧ stack u.mem (sp+1) ∧
        u.mem sp = cell ret ∧ u.mem Ram.ARG0 = cell base ∧
        MemAgreeOn (ObserveVk.saved sp) m u.mem) := by
  unfold digestObserver at code
  obtain ⟨cp,c1⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨save,c2⟩ := codeAt_split c1 (n := 9) rfl
  obtain ⟨copy,jal⟩ := codeAt_split save (n := 8) rfl
  intro g u pu ⟨returnAddr,mu,ss,dirty⟩ ru
  obtain ⟨i,v,hi',hv,pv,mv,rv⟩ := exec_emitPushRa_at (sp := sp) (retPc := ret)
    lo (by unfold Ram.CALL_STACK_BASE; omega) cp g u pu
    ⟨returnAddr,by rw [mu, memWrite_ne (by decide)]; exact ss⟩ ru
  obtain ⟨j,w,hj,hw,pw,mw,rw'⟩ := Initialize.exec_copy (a := Ram.ARG0) (b := Ram.CH_S0)
    (by decide) (by decide) copy i v pv trivial rv
  obtain ⟨k,x,hk,hx,px,ex,rx⟩ := exec_jal (target := beginPc)
    (by decide) (codeAt_head jal) j w pw trivial rw'
  have mx : x.mem = w.mem := by rw [ex]
  have sx : stack x.mem (sp+1) := by
    unfold stack
    rw [mx, mw, memWrite_ne (by decide), mv, memWrite_ne (by unfold Ram.SP; omega), memWrite_same]
  have dx : x.mem Ram.CH_DIRTY = cell 1 := by
    rw [mx, mw, memWrite_ne (by decide), mv, memWrite_ne (by unfold Ram.CH_DIRTY; omega),
      memWrite_ne (by decide), mu, memWrite_ne (by decide), dirty]
  obtain ⟨l,y,hl,hy,py,⟨sy,fy⟩,ry⟩ :=
    ObserveVk.begin_dirty lo hi beginCode k x px ⟨by rw [ex],sx,dx⟩ rx
  obtain ⟨n,z,hn,hz,pz,⟨ra,mz⟩,rz⟩ :=
    call_addr (pc := digestObserverPc+23) (src := Ram.CH_S0) (dst := b2.pushDigPc)
      (by decide) (by decide) (codeAt_append_left c2) l y py trivial ry
  refine ⟨n,z,by omega,by omega,pz,⟨ra,?_,?_,?_,?_⟩,rz⟩
  · unfold stack
    rw [mz, memWrite_ne (by decide)]
    exact sy
  · rw [mz, memWrite_ne (by unfold Ram.ARG0; omega), fy _ ⟨by unfold Ram.SP; omega,by omega⟩,
      mx, mw, memWrite_ne (by unfold Ram.CH_S0; omega), mv, memWrite_same]
  · rw [mz, memWrite_same, fy _ ⟨by decide,by unfold Ram.CH_S0; omega⟩,
      mx, mw, memWrite_same, mv, memWrite_ne (by unfold Ram.ARG0; omega),
      memWrite_ne (by decide), mu, memWrite_same]
    rfl
  · intro a ha
    obtain ⟨spNe,slotNe,nextNe,tmpNe,argNe⟩ := ha
    rw [mz, memWrite_ne argNe, fy _ ⟨spNe,nextNe⟩, mx, mw, memWrite_ne tmpNe,
      mv, memWrite_ne slotNe, memWrite_ne spNe, mu, memWrite_ne argNe]

private theorem exec_digest {m : Mem} {base ret : Nat}
    (lo : 10 ≤ sp) (hi : sp+7 < 42) (rom : Checked prog)
    (ord : ret < Goldilocks.order) (start : StdRam.APP_BASE ≤ base)
    (bound : base+16 < Goldilocks.order) (len : 72+seen.length+64 < 2^32)
    (state : Hop3Phase3Absorbing tape m fri seen)
    (digest : DigestLimbsAt m base d) (ss : stack m sp)
    (budget : 8 * (handle m + 1664) + 8 < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape digestObserverPc ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem = memWrite m Ram.ARG0 (cell base))
      (fun _ u => stack u.mem sp ∧ handle u.mem ≤ handle m + 1664 ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ d.toBytes.data.toList) ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a)) m u.mem) := by
  intro fuel s hp ⟨retAddr,argMem⟩ run
  have sub := rom.sub
  obtain ⟨f,t,hf,ht,pt,⟨ra,st,slot,arg,ft⟩,rt⟩ :=
    call_digest (ret := ret) (base := base) lo hi rom.digest rom.beginCode
      fuel s hp ⟨retAddr,argMem,ss,state.dirty⟩ run
  have digestT : DigestLimbsAt t.mem base d :=
    ObserveVk.digest_preserved (fun j _ => ft _ (ObserveVk.app_saved hi (by
      omega))) digest
  have stream := unchanged (m' := t.mem) state.stream (fun a l h => ft _ (by
    unfold ObserveVk.saved Ram.ARG0 Ram.SP Ram.CH_S0
    omega))
  have size : (observationPrefix fri ++ seen).length + 64 <
      2^32 := by
    rw [List.length_append, prefix_length]
    exact len
  have ctr : t.mem Ram.B2_NEXT_H = m Ram.B2_NEXT_H := ft _ (by
    unfold ObserveVk.saved Ram.ARG0 Ram.SP Ram.CH_S0 Ram.B2_NEXT_H
    omega)
  obtain ⟨g,u,hg,hu,pu,⟨su,cost,buf,fu⟩,ru⟩ :=
    exec_subB2PushDigestLimbs (retPc := digestObserverPc+32) (sp := sp+1)
      (domId := 14) (base := base) (d := d)
      (bs := observationPrefix fri ++ seen)
      (by decide) sub.pushDigOrd sub.pushUWOrd sub.pushBOrd sub.flushOrd sub.zeroOrd
      sub.feed8Ord sub.feed5Ord bound (by unfold Ram.CALL_STACK_BASE; omega) hi
      size (fun i _ => not_b2PushFootprint_of_ge (by
        omega)) sub.cPushDig sub.cPushUW sub.cPushB sub.cFlush sub.cZero sub.cFeed8 sub.cFeed5
      f t pt ⟨ra,st,arg,by rw [ctr]; exact budget,digestT,stream⟩ rt
  have pop := codeAt_append_right (codeAt_append_right (codeAt_append_right rom.digest))
  obtain ⟨i,v,hi',hv,pv,mv,rv⟩ :=
    exec_emitPopRaAndRet_at (pc := digestObserverPc+32) (sp := sp) (retPc := ret)
      lo (by unfold Ram.CALL_STACK_BASE; omega) ord pop g u pu
      ⟨su,by rw [fu _ (ObserveVk.outside hi _ (.inl rfl) lo), slot]; rfl⟩ ru
  have same (a : Nat) (h : 76 ≤ a ∧ a ≤ 95) : v.mem a = m a := by
    rw [mv, memWrite_ne (by unfold Ram.SP; omega), fu _ (ObserveVk.outside hi _ (.inr h) lo),
      ft _ (by unfold ObserveVk.saved Ram.ARG0 Ram.SP Ram.CH_S0; omega)]
  refine ⟨i,v,by omega,by omega,pv,⟨?_,?_,?_,?_⟩,rv⟩
  · unfold stack
    rw [mv, memWrite_same]
  · unfold handle
    rw [mv, memWrite_ne (by decide)]
    rw [ctr] at cost
    exact cost
  · constructor
    · rw [same _ (by decide), state.absorb]
    · rw [same _ (by decide), state.squeeze]
    · rw [same _ (by decide), state.state]
    · rw [same _ (by decide), state.round]
    · rw [same _ (by decide), state.ctr]
    · rw [same _ (by decide), state.dirty]
    · rw [same _ (by decide), state.buffered]
    · rw [same _ (by decide), state.output]
    · rw [← List.append_assoc]
      exact unchanged buf (fun a l _ => by rw [mv, memWrite_ne (by unfold Ram.SP; omega)])
  · intro a ha
    rw [mv, memWrite_ne (by unfold StdRam.APP_BASE at ha; unfold Ram.SP; omega),
      fu _ (VkSaved.not_push ha), ft _ (ObserveVk.app_saved hi ha)]

end Header

namespace Header

def prepBytes (sys : System Goldilocks Digest64) : List UInt8 :=
  match sys.preprocessedCommit with
  | none => []
  | some digest => digest.toBytes.data.toList

def startBytes (sys : System Goldilocks Digest64) (pre : BatchPreamble Goldilocks Digest64) :=
  prepBytes sys ++ Wire.encU64 pre.headers.size

private theorem prep_bound (sys : System Goldilocks Digest64) : (prepBytes sys).length ≤ 64 := by
  unfold prepBytes
  cases sys.preprocessedCommit with
  | none => decide
  | some d => exact le_of_eq (Digest64.toBytes_length d)

theorem startBytes_bound (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) : (startBytes sys pre).length ≤ 72 := by
  rw [startBytes,List.length_append]
  exact Nat.add_le_add_right (prep_bound sys) 8

private theorem optional (lo : 10 ≤ sp) (hi : sp+7 < 42) (rom : Checked prog)
    (len : 72+seen.length+64 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 6806 6820
      (fun s => stack s.mem sp ∧ Hop3Phase1MemInv s.mem sys vkMeta ∧
        Hop3Phase3Absorbing tape s.mem sys.fri seen ∧ 8*(handle s.mem+1664)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem+1664 ∧
        Hop3Phase3Absorbing tape u.mem sys.fri (seen ++ prepBytes sys) ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a)) s.mem u.mem) := by
  obtain ⟨cond,push⟩ := codeAt_split (codeAt_append_left rom.start) (n := 7) rfl
  intro fuel s hp ⟨ss,p1,state,budget⟩ run
  have prep := p1.prepCommit_ok
  unfold prepBytes
  cases e : sys.preprocessedCommit with
  | none =>
    rw [e] at prep
    obtain ⟨f,u,hf,hu,pu,⟨mu,_⟩,ru⟩ :=
      Initialize.exec_test (a := Hop3ProdRam.hasPrep) (v := 0) (n := 0) (dst := 6820)
        (by decide) (by decide) (by decide) (by decide) cond fuel s hp prep.1 run
    refine ⟨f,u,hf,hu,pu,?_,ru⟩
    dsimp only
    rw [mu]
    exact ⟨ss,Nat.le_add_right _ _,by simpa only [List.append_nil] using state,memAgreeOn_refl⟩
  | some dig =>
    rw [e] at prep
    obtain ⟨f,u,hf,hu,pu,⟨mu,_⟩,ru⟩ :=
      Initialize.exec_test (a := Hop3ProdRam.hasPrep) (v := 0) (n := 1) (dst := 6820)
        (by decide) (by decide) (by decide) (by decide) cond fuel s hp prep.1 run
    obtain ⟨set,jump⟩ := codeAt_split push (n := 6) rfl
    obtain ⟨g,v,hg,hv,pv,⟨mv,_⟩,rv⟩ :=
      Initialize.exec_set (a := Ram.ARG0) (v := Hop3ProdRam.prepCommit)
        (by decide) set f u pu trivial ru
    obtain ⟨i,w,hi',hw,pw,ew,rw'⟩ := exec_jal (target := digestObserverPc)
      (by decide) (codeAt_head jump) g v pv trivial rv
    obtain ⟨k,x,hk,hx,px,post,rx⟩ :=
      exec_digest (base := Hop3ProdRam.prepCommit) (ret := 6820) (d := dig)
        lo hi rom (by decide) (by decide) (by decide) len state prep.2.1 ss budget i w pw
        ⟨by rw [ew],by rw [ew,mv,mu]⟩ rw'
    exact ⟨k,x,by omega,by omega,px,post,rx⟩

private theorem away {a i : Nat} (ha : Shape.frame a) (hi : i < 5) : a ≠ t i := by
  unfold Shape.frame at ha
  unfold t Hop3ProdRam.t
  omega

end Header

open Header

/-- Observe the preprocessing commitment precisely when present, observe
the shard count and initialize the outer loop counter. -/
theorem ProductionRom.header_start (ok : ProductionRom.checkHeader prog = true)
    (lo : 10 ≤ sp) (hi : sp+7 < 42) (len : 72+seen.length+72 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 6806 6835
      (fun s => stack s.mem sp ∧ Hop3Phase1MemInv s.mem sys vkMeta ∧
        Hop3Phase2MemInv s.mem sys pre ∧ Hop3Phase3Absorbing tape s.mem sys.fri seen ∧
        8*(handle s.mem+1872)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (t 0) = cell 0 ∧ handle u.mem ≤ handle s.mem+1872 ∧
        Hop3Phase3Absorbing tape u.mem sys.fri (seen ++ startBytes sys pre) ∧
        MemAgreeOn Shape.frame s.mem u.mem) := by
  have rom := Header.checked ok
  obtain ⟨count,zero⟩ := codeAt_split (codeAt_append_right rom.start) (n := 9) rfl
  intro fuel s hp ⟨ss,p1,p2,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨su,cost,next,app⟩,ru⟩ :=
    Header.optional (sys := sys) (vkMeta := vkMeta) (seen := seen) lo hi rom
      (by omega) fuel s hp ⟨ss,p1,state,by omega⟩ run
  unfold handle at budget cost
  obtain ⟨g,v,hg,hv,pv,⟨sv,spent,last,app'⟩,rv⟩ :=
    exec_observe_addr (addr := Hop3ProdRam.nShards) (value := pre.headers.size)
      (seen := seen ++ prepBytes sys) (fri := sys.fri)
      lo (by omega) rom.sub rom.obs count (by decide) (by decide)
      (lt_of_le_of_lt p2.shards_le (by decide))
      (by rw [List.length_append]; have := prep_bound sys; omega)
      f u pu ⟨su,by rw [app _ (by decide),p2.mem_nShards]; rfl,next,by omega⟩ ru
  obtain ⟨i,w,hi',hw,pw,⟨mw,_⟩,rw'⟩ :=
    Initialize.exec_set (a := t 0) (v := 0) (by decide) zero g v pv trivial rv
  refine ⟨i,w,by omega,by omega,pw,⟨?_,?_,?_,?_,?_⟩,rw'⟩
  · unfold stack
    rw [mw,memWrite_ne (by decide)]
    exact sv
  · rw [mw,memWrite_same]
  · unfold handle at *
    rw [mw,memWrite_ne (by decide)]
    omega
  · rw [startBytes,← List.append_assoc]
    exact Messages.low (fun a ha => by
      rw [mw,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]) last
  · intro a ha
    rw [mw,memWrite_ne (away ha (by decide)),app' _ ha.1,app _ ha.1]

/-- Once all shards are exhausted the branch leaves memory unchanged. -/
theorem ProductionRom.header_done (ok : ProductionRom.checkHeader prog = true) :
    ExecLeadsP prog pubIo memSize tape 6835 7138
      (fun s => s.mem (t 0) = cell pre.headers.size ∧ Hop3Phase2MemInv s.mem sys pre)
      (fun s u => u.mem = s.mem) := by
  intro fuel s hp ⟨idx,p2⟩ run
  have branch := Messages.exec_test (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (i := pre.headers.size) (n := pre.headers.size)
    (by decide) (by decide) (by decide) (Header.checked ok).branch le_rfl
    (lt_of_le_of_lt p2.shards_le (by decide))
  rw [ite_eq_left rfl] at branch
  exact branch fuel s hp ⟨idx,p2.mem_nShards⟩ run

namespace Header

def activeWords (h : ShardHeader Goldilocks Digest64) :=
  h.active.map (fun b => Goldilocks.ofNat (if b then 1 else 0))

def logWords (h : ShardHeader Goldilocks Digest64) := h.logDegrees.map Goldilocks.ofNat

def activeBytes (h : ShardHeader Goldilocks Digest64) :=
  (activeWords h).toList.flatMap Wire.encFelt

def logBytes (h : ShardHeader Goldilocks Digest64) :=
  Wire.encFelt (Goldilocks.ofNat h.logDegrees.size) ++ (logWords h).toList.flatMap Wire.encFelt

/-- The observed part of a single header before entering its claim loop. -/
def beforeClaims (h : ShardHeader Goldilocks Digest64) :=
  activeBytes h ++ h.stage1Commit.toBytes.data.toList ++ logBytes h ++
    Wire.encFelt (Goldilocks.ofNat h.claims.size)

private theorem enc_len (n : Goldilocks) : (Wire.encFelt n).length = 8 := rfl

private theorem words_len (xs : List Goldilocks) :
    (xs.flatMap Wire.encFelt).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,enc_len,ih,List.length_cons]; omega

private theorem count_le {m : Mem} (p1 : Hop3Phase1MemInv m sys vkMeta)
    (p2 : Hop3Phase2MemInv m sys pre) (hj : j < pre.headers.size) :
    (activeWords pre.headers[j]).size ≤ 32 ∧ (logWords pre.headers[j]).size ≤ 32 := by
  obtain ⟨act,logs,_⟩ := p2.shards_ok j hj
  simp only [activeWords,logWords,Array.size_map,logs.1,act.1]
  refine ⟨p1.ncirc_le,?_⟩
  unfold activeIndices
  exact (List.length_filter_le _ _).trans (by rw [List.length_range,act.1]; exact p1.ncirc_le)

theorem beforeClaims_bound {m : Nat → GoldilocksExt5} (p1 : Hop3Phase1MemInv m sys vkMeta)
    (p2 : Hop3Phase2MemInv m sys pre) (hj : j < pre.headers.size) :
    (beforeClaims pre.headers[j]).length ≤ 592 := by
  obtain ⟨a,b⟩ := count_le p1 p2 hj
  simp only [beforeClaims,activeBytes,logBytes,List.length_append,words_len,
    Digest64.toBytes_length,enc_len]
  simp only [Array.length_toList]
  omega

private theorem exec_scale {k off dst : Nat} (hd : dst < Goldilocks.order)
    (code : CodeAt prog pc (scale k off dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+9)
      (fun s => s.mem (t 0) = cell j)
      (fun s u => u.mem = memWrite s.mem dst (cell (off+k*j))) := by
  obtain ⟨load,rest⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨mul,store⟩ := codeAt_split rest (n := 1) rfl
  intro fuel s hp idx run
  obtain ⟨f,u,hf,hu,pu,eu,ru⟩ :=
    exec_emitLoadAbs (by decide) load fuel s hp trivial run
  obtain ⟨g,v,hg,hv,pv,ev,rv⟩ := exec_scaleR0 k off (codeAt_head mul) f u pu trivial ru
  obtain ⟨l,w,hl,hw,pw,ew,rw'⟩ := exec_emitStoreR0Abs hd store g v pv trivial rv
  refine ⟨l,w,by omega,by omega,pw,?_,rw'⟩
  rw [ew,ev,eu,idx]
  simp only [cell,GoldilocksExt5.embed,gl_mul_ofNat_eq,gl_add_ofNat_eq,Nat.add_comm (k*j) off]

private theorem zero_slice {base count offset index scratch off : Nat} {xs : Array Goldilocks}
    (lo : 10 ≤ sp) (hi : sp+7 < 42) (rom : Checked prog)
    (code : CodeAt prog pc (Messages.zero index ++
      Messages.sliceCode (pc+6) base count offset index scratch))
    (ord : pc+49 < Goldilocks.order)
    (layout : StdRam.APP_BASE ≤ count ∧ StdRam.APP_BASE ≤ offset ∧ count < index ∧
      offset < index ∧ index < scratch ∧ scratch < base)
    (span : base+off+xs.size < Goldilocks.order) (len : 72+seen.length+8*xs.size < 2^32) :
    ExecLeadsP prog pubIo memSize tape pc (pc+49)
      (fun s => stack s.mem sp ∧ s.mem count = cell xs.size ∧ s.mem offset = cell off ∧
        (∀ i (h : i < xs.size), s.mem (base+off+i) = GoldilocksExt5.embed (xs[i]'h)) ∧
        Hop3Phase3Absorbing tape s.mem fri seen ∧ 8*(handle s.mem + 208*xs.size)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 208*xs.size ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ xs.toList.flatMap Wire.encFelt) ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ a ≠ index ∧ a ≠ scratch) s.mem u.mem) := by
  obtain ⟨zero,slice⟩ := codeAt_split code (n := 6) rfl
  have floor : 100 ≤ index := by unfold StdRam.APP_BASE at layout; omega
  intro fuel s hp ⟨ss,cnt,addr,vals,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨mu,_⟩,ru⟩ := Initialize.exec_set (a := index) (v := 0)
    (by omega) zero fuel s hp trivial run
  obtain ⟨g,v,hg,hv,pv,⟨sv,cost,last,app⟩,rv⟩ :=
    Messages.exec_slice (xs := xs) (off := off) (seen := seen) (fri := fri)
      lo (by omega) rom.sub rom.obs slice ord layout span len f u pu
      ⟨by rw [mu,memWrite_ne (by unfold Ram.SP; omega)]; exact ss,
       by rw [mu,memWrite_ne (by omega),cnt],
       by rw [mu,memWrite_ne (by omega),addr],
       by rw [mu,memWrite_same],
       fun i h => by rw [mu,memWrite_ne (by omega),vals i h],
       Messages.low (fun a ha => by rw [mu,memWrite_ne (by omega)]) state,
       by rw [mu,memWrite_ne (by unfold Ram.B2_NEXT_H; omega)]; exact budget⟩ ru
  rw [mu,memWrite_ne (by unfold Ram.B2_NEXT_H; omega)] at cost
  exact ⟨g,v,hg.trans hf,hu.trans hv,pv,⟨sv,cost,last,
    fun a ha => by rw [app _ ha,mu,memWrite_ne ha.2.1]⟩,rv⟩

private theorem exec_count {base n : Nat} (lo : 10 ≤ sp) (hi : sp+7 < 42)
    (rom : Checked prog) (code : CodeAt prog pc (countCode base))
    (ord : pc+20 < Goldilocks.order) (bound : base+j < Goldilocks.order)
    (len : 72+seen.length+8 < 2^32) :
    ExecLeadsP prog pubIo memSize tape pc (pc+20)
      (fun s => stack s.mem sp ∧ s.mem (t 0) = cell j ∧ s.mem (base+j) = cell n ∧
        Hop3Phase3Absorbing tape s.mem fri seen ∧ 8*(handle s.mem+208)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (t 2) = cell n ∧ handle u.mem ≤ handle s.mem+208 ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ Wire.encFelt (Goldilocks.ofNat n)) ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ a ≠ t 2) s.mem u.mem) := by
  obtain ⟨read,obs⟩ := codeAt_split code (n := 11) rfl
  intro fuel s hp ⟨ss,idx,value,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    Messages.exec_read (val := Goldilocks.ofNat n) (by decide) (by decide) bound read
      fuel s hp ⟨idx,value⟩ run
  obtain ⟨g,v,hg,hv,pv,⟨sv,cost,last,app⟩,rv⟩ :=
    exec_observe_addr (addr := t 2) (value := (Goldilocks.ofNat n).toNat)
      (seen := seen) (fri := fri) lo (by omega) rom.sub rom.obs obs ord
      (by decide) (gl_toNat_lt_order _) len f u pu
      ⟨by rw [mu,memWrite_ne (by decide)]; exact ss,
       by rw [mu,memWrite_same,gl_ofNat_toNat]; rfl,
       Messages.low (fun a ha => by
         rw [mu,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]) state,
       by rw [mu,memWrite_ne (by decide)]; exact budget⟩ ru
  rw [mu,memWrite_ne (by decide)] at cost
  exact ⟨g,v,hg.trans hf,hu.trans hv,pv,
    ⟨sv,by rw [app _ (by decide),mu,memWrite_same],cost,last,
      fun a ha => by rw [app _ ha.1,mu,memWrite_ne ha.2]⟩,rv⟩

end Header

namespace Header

private theorem active_block (lo : 10 ≤ sp) (hi : sp+7 < 42) (rom : Checked prog)
    (hj : j < pre.headers.size) (len : 72+seen.length+256 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 6843 6901
      (fun s => stack s.mem sp ∧ s.mem (t 0) = cell j ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧ Hop3Phase2MemInv s.mem sys pre ∧
        Hop3Phase3Absorbing tape s.mem sys.fri seen ∧ 8*(handle s.mem+6656)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (t 0) = cell j ∧
        u.mem (t 1) = cell (j*Hop3ProdRam.maxCirc) ∧ handle u.mem ≤ handle s.mem+6656 ∧
        Hop3Phase3Absorbing tape u.mem sys.fri (seen ++ activeBytes pre.headers[j]) ∧
        MemAgreeOn Shape.frame s.mem u.mem) := by
  obtain ⟨scaleCode,slice⟩ := codeAt_split rom.active (n := 9) rfl
  intro fuel s hp ⟨ss,idx,p1,p2,state,budget⟩ run
  have small := (count_le p1 p2 hj).1
  obtain ⟨act,_,_,_,vals,_⟩ := p2.shards_ok j hj
  have size : (activeWords pre.headers[j]).size = sys.circuits.size := by
    rw [activeWords,Array.size_map,act.1]
  have cells : ∀ i (h : i < (activeWords pre.headers[j]).size),
      s.mem (Hop3ProdRam.hdrActive + j*Hop3ProdRam.maxCirc + i) =
        GoldilocksExt5.embed ((activeWords pre.headers[j])[i]'h) := by
    intro i h
    have lim : i < sys.circuits.size := h.trans_eq size
    have valid : i < pre.headers[j].active.size := by rw [act.1]; exact lim
    rw [vals i lim]
    simp [activeWords,Array.getD,valid]
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    exec_scale (j := j) (by decide) scaleCode fuel s hp idx run
  rw [Nat.zero_add,Nat.mul_comm Hop3ProdRam.maxCirc j] at mu
  obtain ⟨g,v,hg,hv,pv,⟨sv,cost,last,app⟩,rv⟩ :=
    zero_slice (xs := activeWords pre.headers[j]) (off := j*Hop3ProdRam.maxCirc)
      (pc := 6852) (seen := seen) (fri := sys.fri)
      lo hi rom slice (by decide) (by decide)
      (by have := p2.shards_le; unfold Hop3ProdRam.hdrActive Hop3ProdRam.maxCirc Goldilocks.order; omega)
      (by omega) f u pu
      ⟨by unfold stack; rw [mu,memWrite_ne (by decide)]; exact ss,
       by rw [mu,memWrite_ne (by decide),p1.mem_nCirc,size],
       by rw [mu,memWrite_same],
       fun i h => by
         rw [mu,memWrite_ne (by unfold Hop3ProdRam.hdrActive t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
           cells i h],
       Messages.low (fun a ha => by
         rw [mu,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]) state,
       by unfold handle; rw [mu,memWrite_ne (by decide)]; unfold handle at budget; omega⟩ ru
  unfold handle at cost
  rw [mu,memWrite_ne (by decide)] at cost
  refine ⟨g,v,hg.trans hf,hu.trans hv,pv,⟨sv,?_,?_,?_,last,?_⟩,rv⟩
  · rw [app _ (by decide),mu,memWrite_ne (by decide),idx]
  · rw [app _ (by decide),mu,memWrite_same]
  · unfold handle; omega
  · intro a ha
    rw [app _ ⟨ha.1,away ha (by decide),away ha (by decide)⟩,mu,memWrite_ne (away ha (by decide))]

private theorem stage_block (lo : 10 ≤ sp) (hi : sp+7 < 42) (rom : Checked prog)
    (hj : j < pre.headers.size) (len : 72+seen.length+64 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 6901 6911
      (fun s => stack s.mem sp ∧ s.mem (t 0) = cell j ∧ Hop3Phase2MemInv s.mem sys pre ∧
        Hop3Phase3Absorbing tape s.mem sys.fri seen ∧ 8*(handle s.mem+1664)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem+1664 ∧
        Hop3Phase3Absorbing tape u.mem sys.fri
          (seen ++ pre.headers[j].stage1Commit.toBytes.data.toList) ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a)) s.mem u.mem) := by
  obtain ⟨scaleCode,jump⟩ := codeAt_split rom.stage1 (n := 9) rfl
  intro fuel s hp ⟨ss,idx,p2,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    exec_scale (j := j) (by decide) scaleCode fuel s hp idx run
  obtain ⟨g,v,hg,hv,pv,ev,rv⟩ :=
    exec_jal (target := digestObserverPc) (by decide) (codeAt_head jump) f u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,post,rw'⟩ :=
    exec_digest (base := Hop3ProdRam.hdrS1Com + 16*j) (ret := 6911)
      lo hi rom (by decide) (by unfold Hop3ProdRam.hdrS1Com StdRam.APP_BASE; omega)
      (by have := p2.shards_le; unfold Hop3ProdRam.hdrS1Com Goldilocks.order; omega)
      len state (p2.shards_ok j hj).2.2.1 ss budget g v pv ⟨by rw [ev],by rw [ev,mu]⟩ rv
  exact ⟨k,w,by omega,by omega,pw,post,rw'⟩

private theorem logs_block (lo : 10 ≤ sp) (hi : sp+7 < 42) (rom : Checked prog)
    (hj : j < pre.headers.size) (len : 72+seen.length+264 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 6911 6980
      (fun s => stack s.mem sp ∧ s.mem (t 0) = cell j ∧ s.mem (t 1) = cell (j*Hop3ProdRam.maxCirc) ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧ Hop3Phase2MemInv s.mem sys pre ∧
        Hop3Phase3Absorbing tape s.mem sys.fri seen ∧ 8*(handle s.mem+6864)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (t 0) = cell j ∧ handle u.mem ≤ handle s.mem+6864 ∧
        Hop3Phase3Absorbing tape u.mem sys.fri (seen ++ logBytes pre.headers[j]) ∧
        MemAgreeOn Shape.frame s.mem u.mem) := by
  obtain ⟨count,slice⟩ := codeAt_split rom.logs (n := 20) rfl
  intro fuel s hp ⟨ss,idx,offset,p1,p2,state,budget⟩ run
  have small := (count_le p1 p2 hj).2
  obtain ⟨_,logs,_,nact,_,vals⟩ := p2.shards_ok j hj
  have size : (logWords pre.headers[j]).size = pre.headers[j].logDegrees.size := by
    rw [logWords,Array.size_map]
  obtain ⟨f,u,hf,hu,pu,⟨su,cnt,cost,next,app⟩,ru⟩ :=
    exec_count (j := j) (n := pre.headers[j].logDegrees.size)
      (seen := seen) (fri := sys.fri) lo hi rom count (by decide)
      (by have := p2.shards_le; unfold Hop3ProdRam.hdrNAct Goldilocks.order; omega)
      (by omega) fuel s hp ⟨ss,idx,by rw [logs.1]; exact nact,state,by omega⟩ run
  obtain ⟨g,v,hg,hv,pv,⟨sv,spent,last,app'⟩,rv⟩ :=
    zero_slice (xs := logWords pre.headers[j]) (off := j*Hop3ProdRam.maxCirc) (pc := 6931)
      (seen := seen ++ Wire.encFelt (Goldilocks.ofNat pre.headers[j].logDegrees.size))
      (fri := sys.fri) lo hi rom slice (by decide) (by decide)
      (by have := p2.shards_le; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.maxCirc Goldilocks.order; omega)
      (by rw [List.length_append,enc_len]; omega) f u pu
      ⟨su,by rw [size,cnt],by rw [app _ (by decide),offset],
       fun i h => by
         rw [app _ (by unfold Hop3ProdRam.hdrLogDeg StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
           vals i (h.trans_eq size)]
         simp only [logWords,Array.getElem_map],
       next,by omega⟩ ru
  refine ⟨g,v,hg.trans hf,hu.trans hv,pv,
    ⟨sv,by rw [app' _ (by decide),app _ (by decide),idx],by omega,?_,?_⟩,rv⟩
  · rw [logBytes,← List.append_assoc]
    exact last
  · intro a ha
    rw [app' _ ⟨ha.1,away ha (by decide),away ha (by decide)⟩,app _ ⟨ha.1,away ha (by decide)⟩]

end Header

namespace Header

private theorem claims_block {ccur0 n : Nat}
    (lo : 10 ≤ sp) (hi : sp+7 < 42) (rom : Checked prog)
    (small : j < 8) (len : 72+seen.length+8 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 6980 7017
      (fun s => stack s.mem sp ∧ s.mem (t 0) = cell j ∧
        s.mem (Hop3ProdRam.claimsCnt+j) = cell n ∧
        s.mem (Hop3ProdRam.claimsOff+j) = cell ccur0 ∧
        Hop3Phase3Absorbing tape s.mem fri seen ∧ 8*(handle s.mem+208)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (t 0) = cell j ∧ u.mem (t 2) = cell n ∧
        u.mem (t 3) = cell ccur0 ∧ u.mem (t 4) = cell 0 ∧ handle u.mem ≤ handle s.mem+208 ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ Wire.encFelt (Goldilocks.ofNat n)) ∧
        MemAgreeOn Shape.frame s.mem u.mem) := by
  obtain ⟨count,rest⟩ := codeAt_split rom.claims (n := 20) rfl
  obtain ⟨read,zero⟩ := codeAt_split rest (n := 11) rfl
  intro fuel s hp ⟨ss,idx,num,offset,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨su,cnt,cost,next,app⟩,ru⟩ :=
    exec_count (j := j) (n := n) (seen := seen) (fri := fri)
      lo hi rom count (by decide) (by unfold Hop3ProdRam.claimsCnt Goldilocks.order; omega)
      len fuel s hp ⟨ss,idx,num,state,budget⟩ run
  obtain ⟨g,v,hg,hv,pv,mv,rv⟩ :=
    Messages.exec_read (i := j) (val := Goldilocks.ofNat ccur0)
      (by decide) (by decide) (by unfold Hop3ProdRam.claimsOff Goldilocks.order; omega)
      read f u pu
      ⟨by rw [app _ (by decide),idx], by
        rw [app _ (by unfold Hop3ProdRam.claimsOff StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          offset]⟩ ru
  obtain ⟨k,w,hk,hw,pw,⟨mw,_⟩,rw'⟩ :=
    Initialize.exec_set (a := t 4) (v := 0) (by decide) zero g v pv trivial rv
  refine ⟨k,w,by omega,by omega,pw,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,rw'⟩
  · unfold stack
    rw [mw,memWrite_ne (by decide),mv,memWrite_ne (by decide)]
    exact su
  · rw [mw,memWrite_ne (by decide),mv,memWrite_ne (by decide),app _ (by decide),idx]
  · rw [mw,memWrite_ne (by decide),mv,memWrite_ne (by decide),cnt]
  · rw [mw,memWrite_ne (by decide),mv,memWrite_same]
  · rw [mw,memWrite_same]
  · unfold handle
    rw [mw,memWrite_ne (by decide),mv,memWrite_ne (by decide)]
    exact cost
  · apply Messages.low _ next
    intro a ha
    rw [mw,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
        mv,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  · intro a ha
    rw [mw,memWrite_ne (away ha (by decide)),mv,memWrite_ne (away ha (by decide)),
      app _ ⟨ha.1,away ha (by decide)⟩]

private theorem body (lo : 10 ≤ sp) (hi : sp+7 < 42) (rom : Checked prog)
    (hj : j < pre.headers.size) (len : 72+seen.length+584 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 6843 6980
      (fun s => stack s.mem sp ∧ s.mem (t 0) = cell j ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧ Hop3Phase2MemInv s.mem sys pre ∧
        Hop3Phase3Absorbing tape s.mem sys.fri seen ∧ 8*(handle s.mem+15184)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (t 0) = cell j ∧ handle u.mem ≤ handle s.mem+15184 ∧
        Hop3Phase3Absorbing tape u.mem sys.fri
          (seen ++ activeBytes pre.headers[j] ++
            pre.headers[j].stage1Commit.toBytes.data.toList ++ logBytes pre.headers[j]) ∧
        MemAgreeOn Shape.frame s.mem u.mem) := by
  intro fuel s hp ⟨ss,idx,p1,p2,state,budget⟩ run
  have small := (count_le p1 p2 hj).1
  have aLen : (activeBytes pre.headers[j]).length ≤ 256 := by
    rw [activeBytes,words_len,Array.length_toList]
    omega
  change 8 * (handle s.mem + (6656 + (1664 + 6864))) + 8 < Goldilocks.order at budget
  obtain ⟨f,u,hf,hu,pu,⟨su,idxU,offset,cost,next,app⟩,ru⟩ :=
    active_block (sys := sys) (vkMeta := vkMeta) (seen := seen) lo hi rom hj
      (by omega) fuel s hp ⟨ss,idx,p1,p2,state,room_left budget⟩ run
  obtain ⟨g,v,hg,hv,pv,⟨sv,costV,nextV,appV⟩,rv⟩ :=
    stage_block (sys := sys) (seen := seen ++ activeBytes pre.headers[j]) lo hi rom hj
      (by rw [List.length_append]; omega) f u pu
      ⟨su,idxU,Shape.keep_phase2 app p2,next,room_left (room_right budget cost)⟩ ru
  have kept : MemAgreeOn Shape.frame s.mem v.mem :=
    memAgreeOn_trans app (fun a ha => appV a ha.1)
  obtain ⟨k,w,hk,hw,pw,⟨sw,idxW,costW,nextW,appW⟩,rw'⟩ :=
    logs_block (sys := sys) (vkMeta := vkMeta)
      (seen := seen ++ activeBytes pre.headers[j] ++ pre.headers[j].stage1Commit.toBytes.data.toList)
      lo hi rom hj
      (by rw [List.length_append,List.length_append,Digest64.toBytes_length]; omega) g v pv
      ⟨sv,by rw [appV _ (by decide),idxU],by rw [appV _ (by decide),offset],
       Shape.keep_phase1 kept p1,Shape.keep_phase2 kept p2,nextV,room_right (room_right budget cost) costV⟩ rv
  exact ⟨k,w,by omega,by omega,pw,
    ⟨sw,idxW,total_bound cost (total_bound costV costW),nextW,memAgreeOn_trans kept appW⟩,rw'⟩

end Header

/-- One nonterminal iteration, through the entry to the claim loop. The
two claim-table cells come from Phase 2. The active flags, commitment and
log degrees are all derived from its shard invariant. -/
theorem ProductionRom.header_step {ccur0 : Nat} (ok : ProductionRom.checkHeader prog = true)
    (lo : 10 ≤ sp) (hi : sp+7 < 42) (hj : j < pre.headers.size)
    (len : 72+seen.length+592 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 6835 7017
      (fun s => stack s.mem sp ∧ s.mem (t 0) = cell j ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧ Hop3Phase2MemInv s.mem sys pre ∧
        s.mem (Hop3ProdRam.claimsCnt+j) = cell pre.headers[j].claims.size ∧
        s.mem (Hop3ProdRam.claimsOff+j) = cell ccur0 ∧
        Hop3Phase3Absorbing tape s.mem sys.fri seen ∧ 8*(handle s.mem+15392)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (t 0) = cell j ∧
        u.mem (t 2) = cell pre.headers[j].claims.size ∧ u.mem (t 3) = cell ccur0 ∧
        u.mem (t 4) = cell 0 ∧ handle u.mem ≤ handle s.mem+15392 ∧
        Hop3Phase3Absorbing tape u.mem sys.fri (seen ++ beforeClaims pre.headers[j]) ∧
        MemAgreeOn Shape.frame s.mem u.mem) := by
  have rom := Header.checked ok
  intro fuel s hp ⟨ss,idx,p1,p2,num,offset,state,budget⟩ run
  change 8 * (handle s.mem + (15184 + 208)) + 8 < Goldilocks.order at budget
  have branch := Messages.exec_test (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (by decide) (by decide) (by decide) rom.branch hj.le
    (lt_of_le_of_lt p2.shards_le (by decide))
  rw [ite_eq_right (Nat.ne_of_lt hj)] at branch
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ := branch fuel s hp ⟨idx,p2.mem_nShards⟩ run
  obtain ⟨g,v,hg,hv,pv,⟨sv,idxV,cost,next,app⟩,rv⟩ :=
    Header.body (sys := sys) (vkMeta := vkMeta) (seen := seen) lo hi rom hj (by omega)
      f u pu (by dsimp only; rw [mu]; exact ⟨ss,idx,p1,p2,state,room_left budget⟩) ru
  rw [mu] at cost app
  have bytes := Header.beforeClaims_bound p1 p2 hj
  simp only [beforeClaims,List.length_append,enc_len] at bytes
  obtain ⟨k,w,hk,hw,pw,⟨sw,idxW,countW,offW,zW,spent,last,appW⟩,rw'⟩ :=
    claims_block (n := pre.headers[j].claims.size) (ccur0 := ccur0)
      (seen := seen ++ activeBytes pre.headers[j] ++
        pre.headers[j].stage1Commit.toBytes.data.toList ++ logBytes pre.headers[j])
      (fri := sys.fri) lo hi rom (hj.trans_le p2.shards_le)
      (by simp only [List.length_append]; omega) g v pv
      ⟨sv,idxV,
       by rw [app _ (by unfold Shape.frame StdRam.APP_BASE Hop3ProdRam.tBase Hop3ProdRam.claimsCnt; omega),
         num],
       by rw [app _ (by unfold Shape.frame StdRam.APP_BASE Hop3ProdRam.tBase Hop3ProdRam.claimsOff; omega),
         offset],
       next,room_right budget cost⟩ rv
  exact ⟨k,w,by omega,by omega,pw,⟨sw,idxW,countW,offW,zW,total_bound cost spent,
    by simp only [beforeClaims,← List.append_assoc]; exact last,memAgreeOn_trans app appW⟩,rw'⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Header.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Header.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Header.startBytes_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Header.startBytes_bound

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.header_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.header_start

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.header_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.header_done

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Header.beforeClaims_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Header.beforeClaims_bound

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.header_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.header_step

end Cryptix.CertiWHIR.Exec.Hop3Rom
