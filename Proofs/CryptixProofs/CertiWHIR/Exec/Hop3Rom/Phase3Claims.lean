import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase2Shards

/-! # Hop 3 Phase 3 per-shard claim observations

At PC 7017 the shard's claim count has already been observed. Each
iteration reads a saved row length and offset, observes the length, and
streams precisely the cells written by the corresponding Phase 2 read.
The code advances the shard counter only after all rows, including empty
ones, and jumps back to the shard guard at PC 6835.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (b2 checkAt checkAt_iff)
open Observe (observePc observeVal)
open private Initialize.exec_set from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private Messages.test Messages.exec_test Messages.sumTo Messages.exec_sum
  Messages.readTo Messages.exec_read Messages.advance Messages.exec_advance Messages.zero
  Messages.low Messages.encode Messages.encode_eq Messages.encode_len Messages.enc_length_all
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {sp i c v off : Nat} {fri : FriParams} {seen : List UInt8} {xs : Array (Array Goldilocks)}

namespace ClaimRows

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp
private abbrev t := Hop3ProdRam.t

private def headCode := Messages.readTo Hop3ProdRam.claimArglen (t 5) (t 6) ++
  (emitB2PushValAddr (t 6) observePc ++
    (Messages.readTo Hop3ProdRam.claimArgoff (t 5) (t 7) ++ Messages.zero (t 8)))

private def argsCode := Messages.sliceCode 7075 Hop3ProdRam.claimVals (t 6) (t 7) (t 8) (t 9)

private def loop := Messages.test (t 2) (t 4) 7128 ++
  (Messages.sumTo (t 3) (t 4) (t 5) ++
    (headCode ++ (argsCode ++ Messages.advance (t 4) 7017)))

def main := loop ++ Messages.advance (t 0) 6835

/-- Scratch space for a single claim. The shard index and claim table
start and size are preserved across the loop. -/
def frame (a : Nat) : Prop :=
  (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ ¬ (t 4 ≤ a ∧ a < t 10)

theorem main_length : main.length = 121 := by rfl

end ClaimRows

def ProductionRom.checkClaimRows (prog : Array VmInstr) : Bool :=
  ProductionRom.checkObserve prog && checkAt prog 7017 ClaimRows.main

namespace ClaimRows

private abbrev headFrame (a : Nat) :=
  (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ a ≠ t 6 ∧ a ≠ t 7 ∧ a ≠ t 8

private theorem exec_head {n : Nat}
    (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (code : CodeAt prog 7038 headCode) (idx : i < Hop3ProdRam.maxClaims)
    (size : n ≤ Hop3ProdRam.maxClaimVals) (len : 72+seen.length+8 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 7038 7075
      (fun s => stack s.mem sp ∧ s.mem (t 5) = cell i ∧
        s.mem (Hop3ProdRam.claimArglen+i) = cell n ∧
        s.mem (Hop3ProdRam.claimArgoff+i) = cell off ∧
        Hop3Phase3Absorbing tape s.mem fri seen ∧ 8*(handle s.mem+208)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (t 6) = cell n ∧ u.mem (t 7) = cell off ∧
        u.mem (t 8) = cell 0 ∧ handle u.mem ≤ handle s.mem+208 ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ Messages.encode n) ∧ MemAgreeOn headFrame s.mem u.mem) := by
  unfold headCode at code
  obtain ⟨ca,c1⟩ := codeAt_split code (n := 11) rfl
  obtain ⟨cb,c2⟩ := codeAt_split c1 (n := 9) rfl
  obtain ⟨cc,cd⟩ := codeAt_split c2 (n := 11) rfl
  have ns : n < Goldilocks.order := size.trans_lt (by decide)
  unfold Hop3ProdRam.maxClaims at idx
  intro fuel s hp ⟨ss,atI,num,start,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    Messages.exec_read (val := Goldilocks.ofNat n) (i := i) (by decide) (by decide)
      (by rw [gl_order_val]; unfold Hop3ProdRam.claimArglen; omega) ca fuel s hp ⟨atI,num⟩ run
  have before (a : Nat) (ha : a < 100) : u.mem a = s.mem a := by
    rw [mu,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  obtain ⟨g,v,hg,hv,pv,⟨sv,cost,pushed,app⟩,rv⟩ :=
    exec_observe_addr (fri := fri) (seen := seen)
      lo hi sub obs cb (by decide) (by decide) ns len f u pu
      ⟨(before _ (by decide)).trans ss,by rw [mu,memWrite_same]; rfl,
        Messages.low before state,by rw [before _ (by decide)]; exact budget⟩ ru
  obtain ⟨j,w,hj,hw,pw,mw,rw'⟩ :=
    Messages.exec_read (val := Goldilocks.ofNat off) (i := i) (by decide) (by decide)
      (by rw [gl_order_val]; unfold Hop3ProdRam.claimArgoff; omega) cc g v pv
      ⟨by rw [app _ (by decide),mu,memWrite_ne (by decide),atI],
       by rw [app _ (by unfold StdRam.APP_BASE Hop3ProdRam.claimArgoff; omega),mu,
         memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega)]
          exact start⟩ rv
  obtain ⟨k,x,hk,hx,px,⟨mx,_⟩,rx⟩ :=
    Initialize.exec_set (a := t 8) (v := 0) (by decide) cd j w pw trivial rw'
  have after (a : Nat) (ha : a < 100) : x.mem a = v.mem a := by
    rw [mx,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
        mw,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  rw [before _ (by decide)] at cost
  rw [← Messages.encode_eq ns] at pushed
  refine ⟨k,x,by omega,by omega,px,⟨(after _ (by decide)).trans sv,?_,?_,?_,?_,Messages.low after pushed,?_⟩,rx⟩
  · rw [mx,memWrite_ne (by decide),mw,memWrite_ne (by decide),app _ (by decide),mu,memWrite_same]
  · rw [mx,memWrite_ne (by decide),mw,memWrite_same]
  · rw [mx,memWrite_same]
  · unfold handle
    rw [after _ (by decide)]
    exact cost
  · intro a ha
    rw [mx,memWrite_ne ha.2.2.2,mw,memWrite_ne ha.2.2.1,app _ ha.1,mu,memWrite_ne ha.2.1]


/-- Each row begins with its length, even if it contains no field elements. -/
def row (r : Array Goldilocks) :=
  Wire.encFelt (Goldilocks.ofNat r.size) ++ r.toList.flatMap Wire.encFelt

/-- Row lengths and values, excluding the count already emitted by the header. -/
def payload (xs : Array (Array Goldilocks)) := xs.toList.flatMap row

private theorem row_length (r : Array Goldilocks) : (row r).length = 8*(1+r.size) := by
  rw [row,List.length_append,Messages.enc_length_all,Array.length_toList,Nat.mul_add]
  rfl

private theorem exec_row {r : Array Goldilocks}
    (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (code : CodeAt prog 7017 loop) (idx : c+i < Hop3ProdRam.maxClaims)
    (span : off + r.size ≤ Hop3ProdRam.maxClaimVals)
    (len : 72+seen.length+8*(1+r.size) < 2^32) :
    ExecLeadsP prog pubIo memSize tape 7025 7017
      (fun s => stack s.mem sp ∧ s.mem (t 3) = cell c ∧ s.mem (t 4) = cell i ∧
        s.mem (Hop3ProdRam.claimArgoff+c+i) = cell off ∧
        s.mem (Hop3ProdRam.claimArglen+c+i) = cell r.size ∧
        (∀ j (hj : j < r.size),
          s.mem (Hop3ProdRam.claimVals+off+j) = GoldilocksExt5.embed (r[j]'hj)) ∧
        Hop3Phase3Absorbing tape s.mem fri seen ∧
        8*(handle s.mem+208*(1+r.size))+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (t 4) = cell (i+1) ∧
        handle u.mem ≤ handle s.mem+208*(1+r.size) ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ row r) ∧ MemAgreeOn frame s.mem u.mem) := by
  unfold loop at code
  obtain ⟨_,c1⟩ := codeAt_split code (n := 8) rfl
  obtain ⟨ca,c2⟩ := codeAt_split c1 (n := 13) rfl
  obtain ⟨cb,c3⟩ := codeAt_split c2 (n := 37) rfl
  obtain ⟨cc,cd⟩ := codeAt_split c3 (n := 43) rfl
  intro fuel s hp ⟨ss,base,index,start,num,vals,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    Messages.exec_sum (x := c) (y := i) (by decide) (by decide) (by decide)
      ca fuel s hp ⟨base,index⟩ run
  have before (a : Nat) (ha : a < 100) : u.mem a = s.mem a := by
    rw [mu,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  obtain ⟨g,w,hg,hw,pw,⟨sw,n,offset,zero',first,afterHead,head⟩,rw'⟩ :=
    exec_head (i := c+i) (off := off) (n := r.size) (seen := seen) (fri := fri)
      lo hi sub obs cb idx (by omega) (by omega) f u pu
      ⟨(before _ (by decide)).trans ss,by rw [mu,memWrite_same],
        by rw [mu,memWrite_ne (by unfold Hop3ProdRam.claimArglen t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          ← Nat.add_assoc]; exact num,
        by rw [mu,memWrite_ne (by unfold Hop3ProdRam.claimArgoff t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          ← Nat.add_assoc]; exact start,
        Messages.low before state,by unfold handle at budget ⊢; rw [before _ (by decide)]; omega⟩ ru
  have aligned (j : Nat) (hj : j < r.size) :
      w.mem (Hop3ProdRam.claimVals+off+j) = GoldilocksExt5.embed (r[j]'hj) := by
    rw [head _ (by unfold headFrame StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega),
      mu,memWrite_ne (by unfold Hop3ProdRam.claimVals t Hop3ProdRam.t Hop3ProdRam.tBase; omega),vals j hj]
  unfold handle at first budget
  rw [before _ (by decide)] at first
  obtain ⟨j,y,hj,hy,py,⟨sy,used,afterArgs,app⟩,ry⟩ :=
    Messages.exec_slice (xs := r) (off := off) (seen := seen ++ Messages.encode r.size) (fri := fri)
      lo hi sub obs cc (by decide) (by decide)
      (by rw [gl_order_val]; unfold Hop3ProdRam.claimVals; unfold Hop3ProdRam.maxClaimVals at span; omega)
      (by rw [List.length_append,Messages.encode_len]; omega)
      g w pw ⟨sw,n,offset,zero',aligned,afterHead,by omega⟩ rw'
  obtain ⟨k,x,hk,hx,px,mx,rx⟩ :=
    Messages.exec_advance (i := i) (by decide) (by decide) cd j y py
      (by dsimp only; rw [app _ (by decide),head _ (by decide),mu,memWrite_ne (by decide),index]) ry
  have after (a : Nat) (ha : a < 100) : x.mem a = y.mem a := by
    rw [mx,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  refine ⟨k,x,by omega,by omega,px,⟨(after _ (by decide)).trans sy,by rw [mx,memWrite_same],
    ?_,?_,?_⟩,rx⟩
  · unfold handle
    rw [after _ (by decide)]
    omega
  · rw [row,← List.append_assoc]
    exact Messages.low after afterArgs
  · intro a ha
    unfold frame t Hop3ProdRam.t at ha
    rw [mx,memWrite_ne (by unfold t Hop3ProdRam.t; omega),
      app _ (by unfold t Hop3ProdRam.t; omega),head _ (by unfold headFrame t Hop3ProdRam.t; omega),
      mu,memWrite_ne (by unfold t Hop3ProdRam.t; omega)]

private def weight (rs : List (Array Goldilocks)) :=
  rs.length + (rs.flatMap Array.toList).length

private theorem weight_cons (r : Array Goldilocks) (rs : List (Array Goldilocks)) :
    weight (r :: rs) = 1+r.size + weight rs := by
  simp only [weight, List.length_cons, List.flatMap_cons, List.length_append, Array.length_toList]
  omega

private theorem length_rows (rs : List (Array Goldilocks)) :
    (rs.flatMap row).length = 8 * weight rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,row_length,ih,weight_cons,Nat.mul_add 8 (1+r.size)]

def words (xs : Array (Array Goldilocks)) :=
  xs.size + (xs.toList.flatMap Array.toList).length

theorem payload_length (xs : Array (Array Goldilocks)) :
    (payload xs).length = 8 * words xs := by
  simp only [payload,length_rows,weight,words,Array.length_toList]

private theorem drop_row (lt : i < xs.size) :
    xs.toList.drop i = xs[i] :: xs.toList.drop (i+1) := by
  have h : i < xs.toList.length := by simpa using lt
  rw [List.drop_eq_getElem_cons h,Array.getElem_toList]

private theorem keep_tables {m n : Mem} (app : MemAgreeOn frame m n)
    (tables : Hop3ClaimSlicesAt m c v xs) : Hop3ClaimSlicesAt n c v xs := by
  apply tables.congr
  intro a ha
  apply app
  unfold frame StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase
  unfold claimSliceRange Hop3ProdRam.claimArgoff Hop3ProdRam.claimArglen Hop3ProdRam.claimVals at ha
  omega

private theorem exec_rows (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (code : CodeAt prog 7017 loop)
    (cb : c + xs.size ≤ Hop3ProdRam.maxClaims)
    (vb : v + (xs.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals)
    (remaining : Nat) (n : i + remaining = xs.size)
    (len : 72+seen.length+8*weight (xs.toList.drop i) < 2^32) :
    ExecLeadsP prog pubIo memSize tape 7017 7128
      (fun s => stack s.mem sp ∧ s.mem (t 4) = cell i ∧ s.mem (t 2) = cell xs.size ∧
        s.mem (t 3) = cell c ∧ Hop3ClaimSlicesAt s.mem c v xs ∧
        Hop3Phase3Absorbing tape s.mem fri seen ∧
        8*(handle s.mem + 208*weight (xs.toList.drop i))+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 208*weight (xs.toList.drop i) ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ (xs.toList.drop i).flatMap row) ∧
        MemAgreeOn frame s.mem u.mem) := by
  have small : xs.size < Goldilocks.order :=
    lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ c) cb) (by decide)
  induction remaining generalizing i seen with
  | zero =>
    intro fuel s hp ⟨ss,idx,num,_,_,state,_⟩ run
    have eq : i = xs.size := n
    obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
      Messages.exec_test (by decide) (by decide) (by decide) (codeAt_append_left code)
        eq.le small fuel s hp ⟨idx,num⟩ run
    rw [ite_eq_left eq] at pu
    refine ⟨f,u,hf,hu,pu,?_,ru⟩
    dsimp only
    rw [mu,eq,List.drop_eq_nil_of_le (by simp),List.flatMap_nil,List.append_nil]
    exact ⟨ss,le_rfl,state,memAgreeOn_refl⟩
  | succ rem ih =>
    intro fuel s hp ⟨ss,idx,num,base,tables,state,budget⟩ run
    have lt : i < xs.size := by omega
    obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
      Messages.exec_test (by decide) (by decide) (by decide) (codeAt_append_left code)
        lt.le small fuel s hp ⟨idx,num⟩ run
    rw [ite_eq_right lt.ne] at pu
    rw [drop_row lt,weight_cons] at len budget
    obtain ⟨off,_,stop,start,length,vals⟩ := tables i lt
    obtain ⟨g,w,hg,hw,pw,⟨sw,inc,cost,pushed,app⟩,rw'⟩ :=
      exec_row (r := xs[i]) (off := off) (seen := seen) (fri := fri)
        (c := c) (i := i) lo hi sub obs code (by omega) (stop.trans vb)
        (by omega) f u pu
        (by dsimp only; rw [mu]; exact ⟨ss,base,idx,start,length,vals,state,by omega⟩) ru
    rw [mu] at cost app
    obtain ⟨j,y,hj,hy,py,⟨sy,spent,final,stable⟩,ry⟩ :=
      ih (i := i+1) (seen := seen ++ row xs[i]) (by omega)
        (by rw [List.length_append,row_length]; omega) g w pw
        ⟨sw,inc,by rw [app _ (by unfold frame; decide),num],
          by rw [app _ (by unfold frame; decide),base],
          keep_tables app tables,pushed,by omega⟩ rw'
    refine ⟨j,y,by omega,by omega,py,⟨sy,?_,?_,memAgreeOn_trans app stable⟩,ry⟩
    · rw [drop_row lt,weight_cons]
      omega
    · rw [drop_row lt,List.flatMap_cons,← List.append_assoc]
      exact final

/-- Claim index arithmetic stays in range, and the shard counter is
incremented exactly once, including for a shard with zero claims. -/
theorem exec_all {j : Nat} (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (code : CodeAt prog 7017 main)
    (cb : c + xs.size ≤ Hop3ProdRam.maxClaims)
    (vb : v + (xs.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals)
    (len : 72+seen.length+8*words xs < 2^32) :
    ExecLeadsP prog pubIo memSize tape 7017 6835
      (fun s => stack s.mem sp ∧ s.mem (t 0) = cell j ∧ s.mem (t 2) = cell xs.size ∧
        s.mem (t 3) = cell c ∧ s.mem (t 4) = cell 0 ∧ Hop3ClaimSlicesAt s.mem c v xs ∧
        Hop3Phase3Absorbing tape s.mem fri seen ∧
        8*(handle s.mem + 208*words xs)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (t 0) = cell (j+1) ∧
        handle u.mem ≤ handle s.mem + 208*words xs ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ payload xs) ∧
        MemAgreeOn (fun a => frame a ∧ a ≠ t 0) s.mem u.mem) := by
  intro fuel s hp ⟨ss,shard,num,base,index,tables,state,budget⟩ run
  obtain ⟨body,tail⟩ := codeAt_split code (n := 111) rfl
  have cost_eq : weight (xs.toList.drop 0) = words xs := by
    simp only [weight,List.drop_zero,Array.length_toList,words]
  rw [← cost_eq] at len budget
  obtain ⟨f,u,hf,hu,pu,⟨su,spent,obsU,app⟩,ru⟩ :=
    exec_rows (fri := fri) (i := 0) (seen := seen) lo hi sub obs body cb vb
      xs.size (Nat.zero_add _) len fuel s hp ⟨ss,index,num,base,tables,state,budget⟩ run
  obtain ⟨g,w,hg,hw,pw,mw,rw'⟩ :=
    Messages.exec_advance (i := j) (by decide) (by decide) tail f u pu
      (by dsimp only; rw [app _ (by unfold frame; decide),shard]) ru
  have after (a : Nat) (ha : a < 100) : w.mem a = u.mem a := by
    rw [mw,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  rw [cost_eq] at spent
  refine ⟨g,w,hg.trans hf,hu.trans hw,pw,
    ⟨(after _ (by decide)).trans su, by rw [mw,memWrite_same],?_,Messages.low after obsU,?_⟩,rw'⟩
  · unfold handle
    rw [after _ (by decide)]
    exact spent
  · intro a ha
    rw [mw,memWrite_ne ha.2,app a ha.1]

end ClaimRows

/-- Execute the checked nested row and field loops on the same program as
the observation subroutine. The shard guard is the continuation. -/
theorem ProductionRom.observe_claim_rows {j : Nat} (ok : ProductionRom.checkClaimRows prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp+5 < Ram.CALL_STACK_BASE+32)
    (cb : c + xs.size ≤ Hop3ProdRam.maxClaims)
    (vb : v + (xs.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals)
    (len : 72+seen.length+8*ClaimRows.words xs < 2^32) :
    ExecLeadsP prog pubIo memSize tape 7017 6835
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        s.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat j) ∧
        s.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat xs.size) ∧
        s.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat c) ∧
        s.mem (Hop3ProdRam.t 4) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        Hop3ClaimSlicesAt s.mem c v xs ∧ Hop3Phase3Absorbing tape s.mem fri seen ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat + 208*ClaimRows.words xs)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        u.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat (j+1)) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 208*ClaimRows.words xs ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ ClaimRows.payload xs) ∧
        MemAgreeOn (fun a => ClaimRows.frame a ∧ a ≠ Hop3ProdRam.t 0) s.mem u.mem) := by
  simp only [ProductionRom.checkClaimRows,ProductionRom.checkObserve,Bool.and_eq_true,checkAt_iff] at ok
  obtain ⟨⟨⟨⟨⟨baseOk,_⟩,obs⟩,_⟩,_⟩,code⟩ := ok
  obtain ⟨_,_,_,_,_,sub,_⟩ := ProductionRom.checked baseOk
  exact ClaimRows.exec_all lo hi sub obs code cb vb len

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimRows.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClaimRows.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimRows.payload_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClaimRows.payload_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimRows.exec_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClaimRows.exec_all

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_claim_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.observe_claim_rows

end Cryptix.CertiWHIR.Exec.Hop3Rom
