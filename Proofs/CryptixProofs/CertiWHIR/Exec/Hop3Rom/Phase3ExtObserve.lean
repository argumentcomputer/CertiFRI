import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtLong
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtTail
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtPayload

/-! # Observing the exact pinned extension message

The shared observer handles a prefix, optional complete groups of
sixteen extensions, and a scalar tail. Its stack and the application's
memory survive both paths. -/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {base sp ret : Nat} {seen : List UInt8} {xs : List GoldilocksExt5} {c : V7Challenger}

namespace ExtSlice

private theorem room_of_le {a b : Nat} (le : a ≤ b)
    (room : 8*b+8 < Goldilocks.order) : 8*a+8 < Goldilocks.order :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _) room

/-- After eleven scalar writes the header and data fill exactly 512 bytes.
Follow the bulk guard, its optional direct writes and the final scalar tail.
There are at most sixteen scalar writes after returning from the bulk loop. -/
theorem exec_suffix (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+6 < 42)
    (low : StdRam.APP_BASE ≤ base) (span : base+xs.length < Goldilocks.order)
    (bound : xs.length ≤ 2037) (size : seen.length = 440) :
    ExecLeadsP prog pubIo memSize tape 19090 19726
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.CH_TMP0 = cell base ∧ s.mem Ram.CH_TMP1 = cell xs.length ∧
        Cells s.mem base xs ∧ s.mem Ram.BLK_WORD_IDX = cell 16 ∧
        8*(handle s.mem+33176)+8 < Goldilocks.order ∧ Restart.Collecting tape s.mem c seen)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem+33176 ∧
        Restart.Collecting tape u.mem c (seen ++ xs.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨zero,stack,ptr,num,data,index,room,state⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨used,tail,eq,small,st,cur,left,rest,cost,mid,keep⟩,rt⟩ :=
    exec_long (c := c) rom lo hi low span bound size f s hp
      ⟨zero,stack,ptr,num,data,index,room_of_le (Nat.add_le_add_left (by decide) _) room,state⟩ run
  have total := congrArg List.length eq
  rw [List.length_append] at total
  have len : (Restart.header c ++ (seen ++ used.flatMap ExtSlow.bytes)).length +
      40*tail.length < 2^32 := by
    rw [List.length_append,List.length_append,Restart.header_length,size,payload_length]
    omega
  obtain ⟨k,u,hk,hu,pu,⟨su,_,_,spent,final,agree⟩,ru⟩ :=
    exec_tail (xs := tail) (base := base+used.length) rom lo hi (by omega) (by omega)
      small len g t pt ⟨st,cur,left,rest,room_of_le (by omega) room,mid⟩ rt
  refine ⟨k,u,hk.trans hg,ht.trans hu,pu,⟨su,by omega,?_,memAgreeOn_trans keep agree⟩,ru⟩
  rw [eq,List.flatMap_append,← List.append_assoc]
  exact final

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.exec_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_suffix

/-- Execute the checked branch and unwind the saved caller's frame.
The safety margin is the cost of the direct writes and sixteen ordinary writes. -/
private theorem finish (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (low : StdRam.APP_BASE ≤ base) (span : base+xs.length < Goldilocks.order)
    (bound : xs.length ≤ 2048) (retOrd : ret < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape (if xs.length ≤ 11 then 19726 else 19090) ret
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.SP = cell (sp+1) ∧
        s.mem sp = cell ret ∧ s.mem Ram.CH_TMP0 = cell (base+(xs.take 11).length) ∧
        s.mem Ram.CH_TMP1 = cell (xs.drop 11).length ∧
        Cells s.mem (base+(xs.take 11).length) (xs.drop 11) ∧
        (11 < xs.length → s.mem Ram.BLK_WORD_IDX = cell 16) ∧
        8*(handle s.mem+33176)+8 < Goldilocks.order ∧
        Restart.Collecting tape s.mem c ((xs.take 11).flatMap ExtSlow.bytes))
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem+33176 ∧
        Restart.Collecting tape u.mem c (xs.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨zero,stack,saved,ptr,num,data,index,room,state⟩ run
  by_cases short : xs.length ≤ 11
  · rw [ite_eq_left short] at hp
    rw [List.take_of_length_le short] at state
    obtain ⟨g,t,hg,ht,pt,⟨st,cost,stream,frame⟩,rt⟩ :=
      exec_done rom lo (by omega) retOrd f s hp ⟨stack,saved,state⟩ run
    exact ⟨g,t,hg,ht,pt,⟨st,Nat.le_trans cost.le (Nat.le_add_right _ _),stream,frame⟩,rt⟩
  rw [ite_eq_right short] at hp
  have len : ((xs.take 11).flatMap ExtSlow.bytes).length = 440 := by
    rw [payload_length,List.length_take,Nat.min_eq_left (by omega)]
  obtain ⟨g,t,hg,ht,pt,⟨st,cost,stream,frame⟩,rt⟩ :=
    exec_suffix (xs := xs.drop 11) (sp := sp+1) (base := base+(xs.take 11).length)
      rom (by omega) (by omega) (by omega)
      (by rw [List.length_take,List.length_drop]; omega)
      (by rw [List.length_drop]; omega) len f s hp
      ⟨zero,stack,ptr,num,data,index (by omega),room,state⟩ run
  rw [← List.flatMap_append,List.take_append_drop] at stream
  have slot : t.mem sp = cell ret := (frame sp (.inl ⟨lo,.inl (Nat.lt_succ_self _)⟩)).trans saved
  obtain ⟨k,u,hk,hu,pu,⟨su,spent,final,keep⟩,ru⟩ :=
    exec_done rom lo (by omega) retOrd g t pt ⟨st,slot,stream⟩ rt
  refine ⟨k,u,hk.trans hg,ht.trans hu,pu,⟨su,spent.le.trans cost,final,?_⟩,ru⟩
  apply memAgreeOn_trans _ keep
  apply memAgreeOn_mono _ frame
  intro a ha
  exact ha.imp_left fun h => ⟨h.1,h.2.imp_left Nat.lt_succ_of_lt⟩

/-- Consume all the elements supplied by the caller, for every nonempty
slice up to the actual pinned-table capacity. The returned state retains
the application cells and the earlier stack frames. -/
theorem exec_slice (rom : Checked prog) (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (low : StdRam.APP_BASE ≤ base) (span : base+xs.length < Goldilocks.order)
    (pos : 0 < xs.length) (bound : xs.length ≤ 2048) (retOrd : ret < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 19040 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = cell base ∧ s.mem Ram.ARG1 = cell xs.length ∧
        Cells s.mem base xs ∧ 8*(handle s.mem+46488)+8 < Goldilocks.order ∧
        Sample.AfterDraw tape s.mem c)
      (fun s u => u.mem Ram.SP = cell sp ∧ handle u.mem ≤ handle s.mem+46488 ∧
        Restart.Collecting tape u.mem c (xs.flatMap ExtSlow.bytes) ∧
        MemAgreeOn (Sample.extFrame sp) s.mem u.mem) := by
  intro f s hp ⟨ra,stack,ptr,num,data,room,draw⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨zero,st,slot,cur,rem,rest,idx,cost,mid,agree⟩,rt⟩ :=
    exec_prefix (c := c) (ret := ret) rom lo hi low span pos bound f s hp
      ⟨ra,stack,ptr,num,data,room_of_le (Nat.add_le_add_left (by decide) _) room,draw⟩ run
  have reserve : handle t.mem+33176 ≤ handle s.mem+46488 := by omega
  obtain ⟨k,u,hk,hu,pu,⟨su,spent,final,keep⟩,ru⟩ :=
    finish (c := c) rom lo hi low span bound retOrd g t pt
      ⟨zero,st,slot,cur,rem,rest,idx,room_of_le reserve room,mid⟩ rt
  exact ⟨k,u,hk.trans hg,ht.trans hu,pu,
    ⟨su,spent.trans reserve,final,memAgreeOn_trans agree keep⟩,ru⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtSlice.exec_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_slice

end ExtSlice

def ProductionRom.checkPinnedMessage (prog : Array VmInstr) : Bool :=
  ProductionRom.checkPinned prog && ProductionRom.checkExtSlice prog

variable {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {d : Digest64} {vkMeta : V7VkDigestMeta} {next : V7Challenger} {z0 : GoldilocksExt5}

namespace Pins

/-- State at the return from observing the pinned evaluations, before β.
The same rows are checked, stored, and observed on the installed challenger. -/
structure Observed (tape : VmTape) (m u : Mem)
    (sys : System Goldilocks Digest64) (pre : BatchPreamble Goldilocks Digest64)
    (next : V7Challenger) (z0 : GoldilocksExt5) (sp : Nat) (pins : Batch) : Prop where
  valid : pinsOk sys pre pins = true
  stored : Stored u pins
  positive : 0 < (flat pins).size
  stack : u Ram.SP = cell sp
  challenge : u Hop3ProdRam.z0 = z0
  stream : Restart.Collecting tape u next
    (v7BatchChallenger.observeAll ⟨next,true⟩
      (pinnedMessage (F := Goldilocks) (D := Digest64) pins)).inner.pending.data.toList
  counter : next.squeezeCtr.toNat ≤ 320
  handles : (u Ram.B2_NEXT_H).c0.toNat ≤ (m Ram.B2_NEXT_H).c0.toNat+63128
  keep : MemAgreeOn firstFrame m u

end Pins

open Pins

/-- The typed pin data from this particular execution enters the second
transcript. No independent observation, memory or execution witness is required. -/
theorem ProductionRom.observe_pinned (ok : ProductionRom.checkPinnedMessage prog = true)
    (lo : 10 ≤ sp) (hi : sp+9 < 42)
    (sample : (Sample.beforeSample sys pre d).inner.sampleExt5Aux 64 = (next,some z0)) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 7263 7482
      (fun s => Hop3Phase1MemInv s.mem sys vkMeta ∧ Hop3Phase2MemInv s.mem sys pre ∧
        s.mem Ram.SP = cell sp ∧
        Hop3Phase3Absorbing tape s.mem sys.fri (Sample.beforeSample sys pre d).inner.pending.data.toList ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat+63128)+8 < Goldilocks.order)
      (fun s u => ∃ pins, Observed tape s.mem u.mem sys pre next z0 sp pins) := by
  obtain ⟨pinsOk,dispatch⟩ := Bool.and_eq_true_iff.mp ok
  intro f s hp ⟨p1,p2,ss,absorb,room⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨pins,read⟩,rt⟩ :=
    ProductionRom.first_pinned_success (sys := sys) (pre := pre) (d := d)
      (vkMeta := vkMeta) pinsOk lo hi sample f s hp
      ⟨p1,p2,ss,absorb,ExtSlice.room_of_le (Nat.add_le_add_left (by decide) _) room⟩ run
  let xs := (flat pins).toList
  have len : xs.length = (flat pins).size := Array.length_toList
  have pos : 0 < xs.length := len.symm ▸ read.positive
  have bound : xs.length ≤ 2048 := by rw [len]; exact read.stored.cap
  have span : Hop3ProdRam.pinnedVals+xs.length < Goldilocks.order :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left bound _) (by decide)
  have cost : ExtSlice.handle t.mem ≤ ExtSlice.handle s.mem+16640 := read.handles
  have reserve : ExtSlice.handle t.mem+46488 ≤ ExtSlice.handle s.mem+63128 := by omega
  obtain ⟨k,u,hk,hu,pu,⟨su,spent,stream,keep⟩,ru⟩ :=
    ExtSlice.exec_slice (c := next) (ret := 7482) (base := Hop3ProdRam.pinnedVals)
      (ExtSlice.checked dispatch) lo hi (by decide) span pos bound (by decide) g t pt
      ⟨read.returnAddr,read.stack,read.arg0,by rw [len]; exact read.arg1,
        input_cells read.stored,ExtSlice.room_of_le reserve room,read.afterDraw⟩ rt
  refine ⟨k,u,hk.trans hg,ht.trans hu,pu,⟨pins,read.valid,?_,read.positive,su,?_,?_,
    read.counter,spent.trans reserve,?_⟩,ru⟩
  · exact keep_stored (fun a ha => keep a (.inr (Nat.le_trans (by decide) ha))) read.stored
  · exact (keep _ (.inr (by decide))).trans read.challenge
  · rw [pending_pinned pins next read.afterDraw.empty]
    exact stream
  · exact fun a ha => (keep _ (Pins.firstFrame.ext ha)).trans (read.keep a ha)

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.observe_pinned

end Cryptix.CertiWHIR.Exec.Hop3Rom
