import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ReadState

/-! # Pinned Hop 3 execution through the first batch message

The shard loop observes the optional preprocessing commitment, the
shard count, and every header and claim in order. The last loop consumes
the authenticated preamble's message table. The postcondition is the
pending transcript of the verifier on that very preamble, immediately
before sampling the first extension-field challenge.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open private room_left room_right total_bound ObserveVk.digest_preserved
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {sp j : Nat} {seen : List UInt8} {sys : System Goldilocks Digest64}
  {vkMeta : V7VkDigestMeta} {pre : BatchPreamble Goldilocks Digest64}
  {d innerVk claimDig : Digest64}

/-- The checks share the exact same instruction array. -/
def ProductionRom.checkFirst (prog : Array VmInstr) : Bool :=
  ProductionRom.checkHeader prog && ProductionRom.checkClaimRows prog &&
    ProductionRom.checkMessages prog

namespace First

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp
private abbrev t := Hop3ProdRam.t
private abbrev runTo (prog : Array VmInstr) (pubIo : PubIoMap) (tape : VmTape) :=
  ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape

/-- The ten application scratch cells are shared by the nested loops. -/
def frame (a : Nat) : Prop :=
  StdRam.APP_BASE ≤ a ∧ ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)

private theorem shape_app {m n : Mem} (app : MemAgreeOn Shape.frame m n) :
    MemAgreeOn frame m n := by
  intro a ha
  exact app _ (by unfold Shape.frame; unfold frame at ha; omega)

private theorem row_app {m n : Mem}
    (app : MemAgreeOn (fun a => ClaimRows.frame a ∧ a ≠ Hop3ProdRam.t 0) m n) :
    MemAgreeOn frame m n := by
  intro a ha
  apply app
  change (StdRam.APP_BASE ≤ a ∧ ¬ (Hop3ProdRam.t 4 ≤ a ∧ a < Hop3ProdRam.t 10)) ∧
    a ≠ Hop3ProdRam.t 0
  unfold frame at ha
  unfold Hop3ProdRam.t
  omega

private theorem high {m n : Mem} (app : MemAgreeOn frame m n) (base : Nat)
    (valid : Hop3ProdRam.hdrActive ≤ base) (k : Nat) : n (base+k) = m (base+k) := by
  apply app
  unfold frame StdRam.APP_BASE Hop3ProdRam.tBase
  unfold Hop3ProdRam.hdrActive at valid
  omega

private theorem table {m n : Mem} (app : MemAgreeOn frame m n) (base : Nat)
    (valid : Hop3ProdRam.hdrActive ≤ base) (i k : Nat) :
    n (base+i+k) = m (base+i+k) := by
  rw [Nat.add_assoc, high app base valid]

private theorem keep_phase2 {m n : Mem} (app : MemAgreeOn frame m n)
    (p : Hop3Phase2MemInv m sys pre) : Hop3Phase2MemInv n sys pre := by
  refine ⟨p.shards_pos,p.shards_le,p.fixedActive_ok,?_,?_,p.msgs_le,p.totalClaims_le,p.totalClaimVals_le,?_,?_,?_,?_,?_⟩
  · rw [app _ (by unfold frame; decide), p.mem_nShards]
  · rw [app _ (by unfold frame; decide), p.mem_nMsgs]
  · rw [app _ (by unfold frame; decide), p.mem_totalClaims]
  · intro i hi
    rw [high app Hop3ProdRam.claimArgoff (by decide)]
    exact p.claimArgoff_ok i hi
  · intro i hi
    rw [high app Hop3ProdRam.claimArglen (by decide)]
    exact p.claimArglen_ok i hi
  · intro i hi
    have com := table app Hop3ProdRam.hdrS1Com (by decide)
    have active := table app Hop3ProdRam.hdrActive (by decide)
    have deg := table app Hop3ProdRam.hdrLogDeg (by decide)
    have cnt := high app Hop3ProdRam.hdrNAct (by decide)
    simpa only [DigestLimbsAt,Nat.add_assoc (Hop3ProdRam.hdrS1Com + 16*i),
      com,active,deg,cnt] using p.shards_ok i hi
  · intro i hi
    rw [high app Hop3ProdRam.claimVals (by decide)]
    exact p.claimVals_ok i hi

/-- All inputs refer to the same system and preamble. -/
structure Tables (m : Mem) (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
    (pre : BatchPreamble Goldilocks Digest64) : Prop where
  phase1 : Hop3Phase1MemInv m sys vkMeta
  phase2 : Hop3Phase2MemInv m sys pre
  claims : Hop3Phase2ClaimsAt m pre.headers
  messages : Hop3Phase2MessagesAt m pre.messages

theorem Tables.keep {m n : Mem} (input : Tables m sys vkMeta pre) (app : MemAgreeOn frame m n) :
    Tables n sys vkMeta pre := by
  refine ⟨hop3Phase1MemInv_congr_p2 ?_ input.phase1,keep_phase2 app input.phase2,
    input.claims.congr ?_,input.messages.congr ?_⟩
  · intro a ha
    exact app _ ⟨Nat.le_trans (by decide) ha.1,ha.2.2.2.2.2⟩
  · intro a ha
    apply app
    unfold frame StdRam.APP_BASE Hop3ProdRam.tBase
    unfold Hop3ProdRam.claimsOff at ha
    omega
  · intro a ha
    apply app
    unfold frame StdRam.APP_BASE Hop3ProdRam.tBase
    unfold Hop3ProdRam.msgArgoff at ha
    omega

private def shard (h : ShardHeader Goldilocks Digest64) :=
  Header.beforeClaims h ++ ClaimRows.payload h.claims

/-- One length per claim and at most 512 values per batch. A conservative
per-shard allowance suffices because the program accepts at most eight shards. -/
def maxBytes : Nat := 592 + 8*640
def maxHandles : Nat := 15392 + 208*640

private theorem limits {m : Mem} (input : Tables m sys vkMeta pre)
    (hj : j < pre.headers.size) :
    ClaimRows.words pre.headers[j].claims ≤ 640 ∧ (shard pre.headers[j]).length ≤ maxBytes := by
  obtain ⟨c,v,cb,vb,_⟩ := input.claims.cells j hj
  have words : ClaimRows.words pre.headers[j].claims ≤ 640 := by
    unfold Hop3ProdRam.maxClaims at cb
    unfold Hop3ProdRam.maxClaimVals at vb
    unfold ClaimRows.words
    omega
  refine ⟨words,?_⟩
  have header := Header.beforeClaims_bound input.phase1 input.phase2 hj
  rw [shard,List.length_append,ClaimRows.payload_length,maxBytes]
  omega

private theorem step (ok : ProductionRom.checkFirst prog = true)
    (lo : 10 ≤ sp) (hi : sp+7 < 42) (hj : j < pre.headers.size)
    (len : 72+seen.length+maxBytes < 2^32) :
    runTo prog pubIo tape 6835 6835
      (fun s => stack s.mem sp ∧ s.mem (t 0) = cell j ∧ Tables s.mem sys vkMeta pre ∧
        Hop3Phase3Absorbing tape s.mem sys.fri seen ∧
        8*(handle s.mem + maxHandles)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (t 0) = cell (j+1) ∧
        handle u.mem ≤ handle s.mem + maxHandles ∧
        Hop3Phase3Absorbing tape u.mem sys.fri (seen ++ shard pre.headers[j]) ∧
        MemAgreeOn frame s.mem u.mem) := by
  simp only [ProductionRom.checkFirst,Bool.and_eq_true] at ok
  intro fuel s hp ⟨ss,idx,tables,state,budget⟩ run
  obtain ⟨c,v,cb,vb,base,count,slices⟩ := tables.claims.cells j hj
  have headLen := Header.beforeClaims_bound tables.phase1 tables.phase2 hj
  have words := (limits tables hj).1
  unfold maxBytes at len
  unfold maxHandles handle at budget
  obtain ⟨f,u,hf,hu,pu,⟨su,idxU,num,start,zero,cost,pushed,app⟩,ru⟩ :=
    ProductionRom.header_step (sys := sys) (vkMeta := vkMeta) (pre := pre)
      (seen := seen) (ccur0 := c) ok.1.1 lo hi hj (by omega) fuel s hp
      ⟨ss,idx,tables.phase1,tables.phase2,count,base,state,room_left budget⟩ run
  change (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 15392 at cost
  have slicesU : Hop3ClaimSlicesAt u.mem c v pre.headers[j].claims := by
    apply slices.congr
    intro a ha
    apply app
    unfold Shape.frame StdRam.APP_BASE Hop3ProdRam.tBase
    unfold claimSliceRange Hop3ProdRam.claimArgoff Hop3ProdRam.claimArglen Hop3ProdRam.claimVals at ha
    omega
  obtain ⟨g,w,hg,hw,pw,⟨sw,inc,used,final,stable⟩,rw'⟩ :=
    ProductionRom.observe_claim_rows (j := j) (fri := sys.fri)
      (seen := seen ++ Header.beforeClaims pre.headers[j])
      ok.1.2 lo (by change sp+5 < 42; omega) cb vb (by rw [List.length_append]; omega) f u pu
      ⟨su,idxU,num,start,zero,slicesU,pushed,by omega⟩ ru
  refine ⟨g,w,hg.trans hf,hu.trans hw,pw,
    ⟨sw,inc,?_,?_,memAgreeOn_trans (shape_app app) (row_app stable)⟩,rw'⟩
  · unfold handle maxHandles
    omega
  · rw [shard,← List.append_assoc]
    exact final

private theorem drop_shard (hj : j < pre.headers.size) :
    pre.headers.toList.drop j =
      pre.headers[j] :: pre.headers.toList.drop (j+1) := by
  have h : j < pre.headers.toList.length := by simpa using hj
  rw [List.drop_eq_getElem_cons h,Array.getElem_toList]

private theorem loop (ok : ProductionRom.checkFirst prog = true)
    (lo : 10 ≤ sp) (hi : sp+7 < 42)
    (remaining : Nat) (n : j + remaining = pre.headers.size)
    (len : 72+seen.length + maxBytes * remaining < 2^32) :
    runTo prog pubIo tape 6835 7138
      (fun s => stack s.mem sp ∧ s.mem (t 0) = cell j ∧ Tables s.mem sys vkMeta pre ∧
        Hop3Phase3Absorbing tape s.mem sys.fri seen ∧
        8*(handle s.mem + maxHandles * remaining)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + maxHandles * remaining ∧
        Hop3Phase3Absorbing tape u.mem sys.fri (seen ++ (pre.headers.toList.drop j).flatMap shard) ∧
        MemAgreeOn frame s.mem u.mem) := by
  induction remaining generalizing j seen with
  | zero =>
    intro fuel s hp ⟨ss,idx,tables,state,_⟩ run
    have done : j = pre.headers.size := n
    subst j
    simp only [ProductionRom.checkFirst,Bool.and_eq_true] at ok
    obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
      ProductionRom.header_done (sys := sys) (pre := pre) ok.1.1 fuel s hp ⟨idx,tables.phase2⟩ run
    refine ⟨f,u,hf,hu,pu,?_,ru⟩
    dsimp only
    rw [mu,List.drop_eq_nil_of_le (by simp),List.flatMap_nil,List.append_nil,
        Nat.mul_zero,Nat.add_zero]
    exact ⟨ss,le_rfl,state,memAgreeOn_refl⟩
  | succ rem ih =>
    intro fuel s hp ⟨ss,idx,tables,state,budget⟩ run
    have lt : j < pre.headers.size := by omega
    rw [Nat.mul_succ] at budget len
    obtain ⟨f,u,hf,hu,pu,⟨su,index,cost,pushed,app⟩,ru⟩ :=
      step (sys := sys) (vkMeta := vkMeta) (seen := seen) ok lo hi lt
        (by omega) fuel s hp ⟨ss,idx,tables,state,by omega⟩ run
    have size := (limits tables lt).2
    obtain ⟨g,w,hg,hw,pw,⟨sw,spent,final,stable⟩,rw'⟩ :=
      ih (j := j+1) (seen := seen ++ shard pre.headers[j]) (by omega)
        (by rw [List.length_append]; omega) f u pu
        ⟨su,index,tables.keep app,pushed,by omega⟩ ru
    refine ⟨g,w,hg.trans hf,hu.trans hw,pw,⟨sw,?_,?_,memAgreeOn_trans app stable⟩,rw'⟩
    · rw [Nat.mul_succ]
      omega
    · rw [drop_shard lt,List.flatMap_cons,← List.append_assoc]
      exact final

/-- This bound uses only the production limits, so it is known before
reading any untrusted preamble fields. -/
def headerBudget : Nat := 1872 + maxHandles * 8

private theorem headers (ok : ProductionRom.checkFirst prog = true)
    (lo : 10 ≤ sp) (hi : sp+7 < 42) :
    runTo prog pubIo tape 6806 7138
      (fun s => stack s.mem sp ∧ Tables s.mem sys vkMeta pre ∧
        Hop3Phase3Absorbing tape s.mem sys.fri (Shape.afterShape sys d).inner.pending.data.toList ∧
        8*(handle s.mem + headerBudget)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + headerBudget ∧
        Hop3Phase3Absorbing tape u.mem sys.fri (Messages.beforeMessages sys pre d).inner.pending.data.toList ∧
        MemAgreeOn frame s.mem u.mem) := by
  intro fuel s hp ⟨ss,tables,state,budget⟩ run
  obtain ⟨size,cap,_⟩ := Shape.buffer tables.phase1 state
  have headLen : (Shape.afterShape sys d).inner.pending.data.toList.length ≤ 1888 := by
    rw [Array.length_toList]
    change (Shape.afterShape sys d).inner.pending.size ≤ 1888
    omega
  have checked := ok
  simp only [ProductionRom.checkFirst,Bool.and_eq_true] at checked
  unfold headerBudget at budget
  obtain ⟨f,u,hf,hu,pu,⟨su,init,cost,pushed,app⟩,ru⟩ :=
    ProductionRom.header_start (sys := sys) (pre := pre) (vkMeta := vkMeta)
      (seen := (Shape.afterShape sys d).inner.pending.data.toList)
      checked.1.1 lo hi (by omega) fuel s hp
      ⟨ss,tables.phase1,tables.phase2,state,room_left budget⟩ run
  change handle u.mem ≤ handle s.mem + 1872 at cost
  have count := tables.phase2.shards_le
  have size' := Header.startBytes_bound sys pre
  have app' := shape_app app
  obtain ⟨g,w,hg,hw,pw,⟨sw,spent,final,stable⟩,rw'⟩ :=
    loop (sys := sys) (pre := pre) (vkMeta := vkMeta)
      (seen := (Shape.afterShape sys d).inner.pending.data.toList ++ Header.startBytes sys pre)
      (j := 0) ok lo hi pre.headers.size (Nat.zero_add _)
      (by rw [List.length_append]; unfold maxBytes; omega) f u pu
      ⟨su,init,tables.keep app',pushed,by unfold maxHandles at budget ⊢; omega⟩ ru
  refine ⟨g,w,hg.trans hf,hu.trans hw,pw,⟨sw,?_,?_,memAgreeOn_trans app' stable⟩,rw'⟩
  · unfold headerBudget
    unfold maxHandles at spent ⊢
    omega
  · rw [Messages.beforeMessages_eq _ _ _ (lt_of_le_of_lt count (by decide))]
    exact final

def tailBudget : Nat := headerBudget + 208 * 385

private theorem run_tail (ok : ProductionRom.checkFirst prog = true)
    (lo : 10 ≤ sp) (hi : sp+7 < 42) :
    runTo prog pubIo tape 6806 7263
      (fun s => stack s.mem sp ∧ Tables s.mem sys vkMeta pre ∧
        Hop3Phase3Absorbing tape s.mem sys.fri (Shape.afterShape sys d).inner.pending.data.toList ∧
        8*(handle s.mem + tailBudget)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + tailBudget ∧
        Hop3Phase3Absorbing tape u.mem sys.fri (Sample.beforeSample sys pre d).inner.pending.data.toList ∧
        MemAgreeOn frame s.mem u.mem) := by
  intro fuel s hp ⟨ss,tables,state,budget⟩ run
  unfold tailBudget at budget
  obtain ⟨f,u,hf,hu,pu,⟨su,cost,pushed,app⟩,ru⟩ :=
    headers (d := d) (sys := sys) (pre := pre) (vkMeta := vkMeta) ok lo hi
      fuel s hp ⟨ss,tables,state,room_left budget⟩ run
  have saved := tables.keep app
  have len := Messages.batch_room tables.phase1 tables.phase2 tables.claims tables.messages d
  have count := Messages.words_le tables.messages
  have room := room_right budget cost
  have smaller := Nat.add_le_add_left (Nat.mul_le_mul_left 208 count) (handle u.mem)
  have enough := Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.mul_le_mul_left 8 smaller) 8) room
  obtain ⟨g,w,hg,hw,pw,⟨sw,spent,final,stable⟩,rw'⟩ :=
    ProductionRom.observe_batch_tail (sys := sys) (pre := pre) (d := d)
      (Bool.and_eq_true_iff.mp ok).2 lo (by change sp+5 < 42; omega) len f u pu
      ⟨su,saved.phase2.mem_nMsgs,saved.messages,pushed,enough⟩ ru
  refine ⟨g,w,hg.trans hf,hu.trans hw,pw,⟨sw,?_,final,memAgreeOn_trans app (shape_app stable)⟩,rw'⟩
  exact total_bound cost (spent.trans smaller)

def handleBudget (n : Nat) : Nat := Shape.handleBudget n + tailBudget

private theorem before {m n : Mem} (app : MemAgreeOn frame m n) :
    MemAgreeOn ObserveVk.authFrame m n :=
  fun a ha => app a ⟨ha.1.1,ha.1.2.2.2.2.2.1⟩

private theorem keep_digest {m n : Mem} {base : Nat} (app : MemAgreeOn frame m n)
    (low : StdRam.APP_BASE ≤ base) (high : base+16 ≤ Hop3ProdRam.tBase)
    (h : DigestLimbsAt m base d) : DigestLimbsAt n base d := by
  apply ObserveVk.digest_preserved _ h
  intro i hi
  exact app _ (by unfold frame; omega)

end First

/-- From the parsed system at the VK-hash entry to the first challenge.
All key and claim equations and the pending transcript refer to the same
execution and decoded preamble. The PC is before rejection sampling. -/
theorem ProductionRom.through_first (ok : ProductionRom.checkFirst prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 8 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 3624 7263
      (fun s =>
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + First.handleBudget sys.circuits.size) + 8 <
          Goldilocks.order ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧
        DigestLimbsAt s.mem Hop3ProdRam.pubInnerVk innerVk ∧
        DigestLimbsAt s.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun s u =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          First.Tables u.mem sys vkMeta pre ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7VkAuthDigest64 sys vkMeta = innerVk ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubInnerVk innerVk ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubClaimDig claimDig ∧
          DigestLimbsAt u.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta) ∧
          u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          Hop3Phase3Absorbing tape u.mem sys.fri
            (v7BatchChallenger.observeAll
              (v7BatchInit (v7BatchSeedBytes 0 sys.fri) (v7VkDigest64 sys vkMeta))
              (batchFirstMessage sys pre)).inner.pending.data.toList ∧
          (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat +
            First.handleBudget sys.circuits.size ∧
          MemAgreeOn ObserveVk.authFrame s.mem u.mem) := by
  intro fuel s hp ⟨ss,budget,input,inner,claim⟩ run
  have check := ok
  simp only [ProductionRom.checkFirst,ProductionRom.checkHeader,Bool.and_eq_true] at check
  unfold First.handleBudget at budget
  obtain ⟨f,t,hf,ht,pt,⟨pre,rows,messages,p2,p1,active,auth,claimOk,iv,cv,vk,st,_,state,_,_,cost,ft⟩,rt⟩ :=
    ProductionRom.through_shape_with_tables (sys := sys) (vkMeta := vkMeta)
      (innerVk := innerVk) (claimDig := claimDig) check.1.1.1 lo hi fuel s hp
      ⟨ss,room_left budget,input,inner,claim⟩ run
  have tables : First.Tables t.mem sys vkMeta pre := ⟨p1,p2,rows,messages⟩
  obtain ⟨g,u,hg,hu,pu,⟨su,spent,observed,fu⟩,ru⟩ :=
    First.run_tail (sys := sys) (vkMeta := vkMeta) (pre := pre) (d := v7VkDigest64 sys vkMeta)
      ok lo (by change sp+8 < 42 at hi; omega) f t pt
      ⟨st,tables,state,room_right budget cost⟩ rt
  exact ⟨g,u,hg.trans hf,ht.trans hu,pu,
    ⟨pre,tables.keep fu,active,auth,claimOk,
      First.keep_digest fu (by decide) (by decide) iv, First.keep_digest fu (by decide) (by decide) cv,
      First.keep_digest fu (by decide) (by decide) vk,su,observed,
      total_bound cost spent,memAgreeOn_trans ft (First.before fu)⟩,ru⟩

/-- The production program from key hashing through the first challenger
flush. This ends before squeeze compression and rejection sampling. -/
theorem ProductionRom.through_first_flush (ok : ProductionRom.checkFirst prog = true)
    (sample : ProductionRom.checkSample prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp + 9 < Ram.CALL_STACK_BASE + 32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 3624 24483
      (fun s =>
        s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((s.mem Ram.B2_NEXT_H).c0.toNat + First.handleBudget sys.circuits.size) + 8 <
          Goldilocks.order ∧
        Hop3Phase1MemInv s.mem sys vkMeta ∧
        DigestLimbsAt s.mem Hop3ProdRam.pubInnerVk innerVk ∧
        DigestLimbsAt s.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun s u =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          First.Tables u.mem sys vkMeta pre ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7VkAuthDigest64 sys vkMeta = innerVk ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubInnerVk innerVk ∧
          DigestLimbsAt u.mem Hop3ProdRam.pubClaimDig claimDig ∧
          DigestLimbsAt u.mem Hop3ProdRam.v7VkDig (v7VkDigest64 sys vkMeta) ∧
          Sample.Suspended u.mem sp ∧
          Sample.Flushed tape u.mem (Sample.beforeSample sys pre (v7VkDigest64 sys vkMeta)).inner.flushIfPending.state ∧
          (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat +
            (First.handleBudget sys.circuits.size + 26) ∧
          MemAgreeOn ObserveVk.authFrame s.mem u.mem) := by
  intro fuel s hp init run
  obtain ⟨f,t,hf,ht,pt,⟨pre,tables,active,auth,claimOk,iv,cv,vk,st,state,cost,ft⟩,rt⟩ :=
    ProductionRom.through_first (sys := sys) (vkMeta := vkMeta) (innerVk := innerVk)
      (claimDig := claimDig) ok lo (by omega) fuel s hp init run
  have room := Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8 cost) 8) init.2.1
  obtain ⟨g,u,hg,hu,pu,⟨saved,used,flushed,app⟩,ru⟩ :=
    ProductionRom.sample_flush (sys := sys) (pre := pre) (d := v7VkDigest64 sys vkMeta)
      sample lo hi f t pt ⟨st,state,room⟩ rt
  have same : MemAgreeOn First.frame t.mem u.mem := fun a ha => app a (.inr (.inr ha.1))
  exact ⟨g,u,hg.trans hf,ht.trans hu,pu,
    ⟨pre,tables.keep same,active,auth,claimOk,
      First.keep_digest same (by decide) (by decide) iv,First.keep_digest same (by decide) (by decide) cv,
      First.keep_digest same (by decide) (by decide) vk,saved,flushed,
      total_bound cost used.le,memAgreeOn_trans ft (First.before same)⟩,ru⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_first_flush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.through_first_flush

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.First.Tables.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms First.Tables.keep

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.through_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.through_first

end Cryptix.CertiWHIR.Exec.Hop3Rom
