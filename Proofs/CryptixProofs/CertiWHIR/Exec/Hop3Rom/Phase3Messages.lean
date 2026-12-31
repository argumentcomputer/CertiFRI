import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk
import CryptixProofs.CertiFRI.Exec.Stark.Arith

/-! # Hop 3 batch message observations

This block starts at `p3_oh_done`, after the optional commitment and
shard observations. It consumes the arrays retained by the Phase 2 proof.
The exit is the call to sample the first extension value. See
`whir-prover/src/hop3_v7_aggr_air.rs:3611–3655`.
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
open private Initialize.exec_set Initialize.exec_inc
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private kept_app dirty_test unchanged apply_value change_stream
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp : Nat} {fri : FriParams} {seen : List UInt8}
  {msgs : Array (BatchMessage Goldilocks)}

namespace Messages

private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
private abbrev handle (m : Mem) := (m Ram.B2_NEXT_H).c0.toNat
private abbrev stack (m : Mem) (sp : Nat) := m Ram.SP = cell sp
private abbrev t := Hop3ProdRam.t

private def test (count index dst : Nat) :=
  emitLoadAbs count ++ ([insMovFromR0 2] ++ (emitLoadAbs index ++ [insBeq 2 dst]))

private def advance (index dst : Nat) := (emitLoadAbs index ++ ([insAddi 1] ++
  emitStoreR0Abs index)) ++ [insJmp dst]

private def readTo (base index dst : Nat) := emitLoadIdx base index ++ emitStoreR0Abs dst

private def observeAt (base index : Nat) := readTo base index Ram.ARG0 ++ [insJal observePc]

private def sumTo (a b dst : Nat) :=
  emitLoadAbs a ++ ([insMovFromR0 2] ++ (emitLoadAbs b ++ ([insAddR 2] ++ emitStoreR0Abs dst)))

private def zero (addr : Nat) := [insMoviNat 0] ++ emitStoreR0Abs addr

/-- Observe a slice indexed by an offset, a length and a running counter.
`scratch` holds the sum of the offset and the running counter. -/
def sliceCode (start base count offset index scratch : Nat) : List VmInstr :=
  test count index (start+43) ++ (sumTo offset index scratch ++
    (observeAt base scratch ++ advance index start))

private def headCode := readTo Hop3ProdRam.msgArglen (t 0) (t 1) ++
  (emitB2PushValAddr (t 1) observePc ++
    (readTo Hop3ProdRam.msgArgoff (t 0) (t 2) ++ zero (t 3)))

private def argsCode := sliceCode 7198 Hop3ProdRam.msgVals (t 1) (t 2) (t 3) (t 4)

private def loop := test Hop3ProdRam.nMsgs (t 0) 7263 ++ (headCode ++
  (argsCode ++ (observeAt Hop3ProdRam.msgMult (t 0) ++ advance (t 0) 7153)))

/-- Actual instructions at PCs 7138–7262, including both exit branches. -/
def main := emitB2PushValAddr Hop3ProdRam.nMsgs observePc ++ (zero (t 0) ++ loop)

def frame (a : Nat) : Prop :=
  (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 5)

theorem main_length : main.length = 125 := by rfl

end Messages

/-- Check the production ROM and the message block independently of the
intervening shard and claim code. -/
def ProductionRom.checkMessages (prog : Array VmInstr) : Bool :=
  ProductionRom.checkObserve prog && checkAt prog 7138 Messages.main

namespace Messages

private theorem low {m n : Mem} (same : ∀ a, a < 100 → n a = m a)
    (state : Hop3Phase3Absorbing tape m fri seen) :
    Hop3Phase3Absorbing tape n fri seen :=
  change_stream state (fun a _ ha => same a (by omega))
    (unchanged state.stream (fun a _ ha => same a (by omega)))

private theorem exec_test {a b dst i n : Nat} (ha : a < Goldilocks.order)
    (hb : b < Goldilocks.order) (hd : dst < Goldilocks.order)
    (code : CodeAt prog pc (test a b dst)) (hi : i ≤ n) (hn : n < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape pc (if i = n then dst else pc+8)
      (fun s => s.mem b = cell i ∧ s.mem a = cell n)
      (fun s u => u.mem = s.mem) := by
  unfold test at code
  obtain ⟨ca,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨cb,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨cc,cd⟩ := codeAt_split c2 (n := 3) rfl
  intro fuel s hp ⟨index,count⟩ run
  obtain ⟨f,u,hf,hu,pu,eu,ru⟩ := exec_emitLoadAbs ha ca fuel s hp trivial run
  obtain ⟨g,v,hg,hv,pv,ev,rv⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head cb) f u pu trivial ru
  obtain ⟨j,w,hj,hw,pw,ew,rw'⟩ := exec_emitLoadAbs hb cc g v pv trivial rv
  have same : w.mem = s.mem := by rw [ew,ev,eu]; rfl
  have branch : w.r0 = w.getReg 2 ↔ i = n := by
    rw [ew,ev,eu]
    simp only [VmState.getReg, VmState.setReg, index, count]
    exact ⟨gl_ofNat_inj_of_lt (hi.trans_lt hn) hn, fun h => by rw [h]⟩
  obtain ⟨k,x,hk,hx,rx,jump⟩ :=
    exec_beq_split (rs := 2) (by decide) hd (codeAt_head cd) pw rw'
  rcases jump with ⟨eq,ex⟩ | ⟨ne,ex⟩
  · exact ⟨k,x,by omega,by omega,by rw [ite_eq_left (branch.mp eq),ex],
      by rw [ex]; exact same,rx⟩
  · exact ⟨k,x,by omega,by omega,by rw [ite_eq_right (mt branch.mpr ne),ex],
      by rw [ex]; exact same,rx⟩

private theorem exec_advance {index dst i : Nat}
    (hi : index < Goldilocks.order) (hd : dst < Goldilocks.order)
    (code : CodeAt prog pc (advance index dst)) :
    ExecLeadsP prog pubIo memSize tape pc dst
      (fun s => s.mem index = cell i)
      (fun s u => u.mem = memWrite s.mem index (cell (i+1))) := by
  obtain ⟨inc,jump⟩ := codeAt_split code (n := 9) rfl
  intro fuel s hp value run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ := Initialize.exec_inc (v := i) hi inc fuel s hp value run
  obtain ⟨g,v,hg,hv,pv,ev,rv⟩ := exec_jmp hd (codeAt_head jump) f u pu trivial ru
  exact ⟨g,v,hg.trans hf,hu.trans hv,pv,by rw [ev]; exact mu,rv⟩

private theorem exec_sum {a b dst x y : Nat}
    (ha : a < Goldilocks.order) (hb : b < Goldilocks.order) (hd : dst < Goldilocks.order)
    (code : CodeAt prog pc (sumTo a b dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+13)
      (fun s => s.mem a = cell x ∧ s.mem b = cell y)
      (fun s u => u.mem = memWrite s.mem dst (cell (x+y))) := by
  unfold sumTo at code
  obtain ⟨ca,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨cb,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨cc,c3⟩ := codeAt_split c2 (n := 3) rfl
  obtain ⟨cd,ce⟩ := codeAt_split c3 (n := 1) rfl
  intro fuel s hp ⟨v1,v2⟩ run
  obtain ⟨f,u,hf,hu,pu,eu,ru⟩ := exec_emitLoadAbs ha ca fuel s hp trivial run
  obtain ⟨g,v,hg,hv,pv,ev,rv⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head cb) f u pu trivial ru
  obtain ⟨j,w,hj,hw,pw,ew,rw'⟩ := exec_emitLoadAbs hb cc g v pv trivial rv
  obtain ⟨k,x',hk,hx,px,ex,rx⟩ :=
    exec_addR 2 (by decide) (codeAt_head cd) j w pw trivial rw'
  obtain ⟨l,z,hl,hz,pz,ez,rz⟩ := exec_emitStoreR0Abs hd ce k x' px trivial rx
  refine ⟨l,z,by omega,by omega,pz,?_,rz⟩
  rw [ez,ex,ew,ev,eu]
  simp only [VmState.getReg, VmState.setReg, v1,v2,cell,GoldilocksExt5.embed,gl_add_ofNat_eq,
    Nat.add_comm y x]

private theorem exec_read {base index dst i : Nat} {val : Goldilocks}
    (hi : index < Goldilocks.order) (hd : dst < Goldilocks.order)
    (bound : base+i < Goldilocks.order) (code : CodeAt prog pc (readTo base index dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+11)
      (fun s => s.mem index = cell i ∧ s.mem (base+i) = GoldilocksExt5.embed val)
      (fun s u => u.mem = memWrite s.mem dst (GoldilocksExt5.embed val)) := by
  intro fuel s hp ⟨idx,value⟩ run
  have eq : (s.mem index).c0.toNat + base = base + i := by
    rw [idx]
    change (Goldilocks.ofNat i).toNat + base = _
    rw [gl_toNat_ofNat_of_lt (by omega), Nat.add_comm]
  obtain ⟨f,u,hf,hu,pu,⟨_,_,get,keep,_,_⟩,ru⟩ :=
    exec_emitLoadIdx hi (codeAt_append_left code) fuel s hp (by dsimp only; rw [eq]; exact bound) run
  obtain ⟨g,v,hg,hv,pv,ev,rv⟩ :=
    exec_emitStoreR0Abs hd (codeAt_append_right code) f u pu trivial ru
  exact ⟨g,v,by omega,by omega,pv,by rw [ev,keep,get,eq,value]; rfl,rv⟩

private theorem exec_observe {base index i : Nat} {val : Goldilocks}
    (lo : 10 ≤ sp) (hi : sp + 5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (idx : index < Goldilocks.order) (bound : base+i < Goldilocks.order)
    (ord : pc+12 < Goldilocks.order) (len : 72+seen.length+8 < 2^32)
    (code : CodeAt prog pc (observeAt base index)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+12)
      (fun s => stack s.mem sp ∧ s.mem index = cell i ∧
        s.mem (base+i) = GoldilocksExt5.embed val ∧ Hop3Phase3Absorbing tape s.mem fri seen ∧
        8 * (handle s.mem + 208) + 8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 208 ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ Wire.encFelt val) ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a)) s.mem u.mem) := by
  obtain ⟨read,call⟩ := codeAt_split code (n := 11) rfl
  intro fuel s hp ⟨ss,indexed,value,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    exec_read (val := val) idx (by decide) bound read fuel s hp ⟨indexed,value⟩ run
  obtain ⟨g,v,hg,hv,pv,ev,rv⟩ :=
    exec_jal (target := observePc) (by decide) (codeAt_head call) f u pu trivial ru
  obtain ⟨j,w,hj,hw,pw,⟨mw,reg⟩,rw'⟩ :=
    dirty_test (dirty := 1) (by decide) (codeAt_append_left obs) g v pv
      (by dsimp only; rw [ev,mu,memWrite_ne (by decide),state.dirty]) rv
  obtain ⟨k,x,hk,hx,px,ex,rx⟩ := exec_jmp (target := b2.pushValPc) (by decide)
    (codeAt_head (codeAt_append_right obs)) j w pw trivial rw'
  obtain ⟨l,z,hl,hz,pz,⟨sz,cost,next,keep⟩,rz⟩ :=
    apply_value lo hi sub ord (gl_toNat_lt_order val) len state k x px
      ⟨by rw [ex,reg,ev],by
        rw [ex,mw,ev,mu]
        change _ = memWrite s.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat val.toNat))
        rw [gl_ofNat_toNat],ss,budget⟩ rx
  exact ⟨l,z,by omega,by omega,pz,
    ⟨sz,cost,next,fun a ha => keep a (kept_app ha)⟩,rz⟩

private abbrev sliceFrame (index scratch a : Nat) :=
  (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ a ≠ index ∧ a ≠ scratch

private abbrev sliceLayout (base count offset index scratch : Nat) :=
  StdRam.APP_BASE ≤ count ∧ StdRam.APP_BASE ≤ offset ∧ count < index ∧
    offset < index ∧ index < scratch ∧ scratch < base

variable {base count offset index scratch off i : Nat} {xs : Array Goldilocks}

private theorem exec_slice_step {value : Goldilocks}
    (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (code : CodeAt prog pc (sliceCode pc base count offset index scratch))
    (ord : pc+43 < Goldilocks.order) (layout : sliceLayout base count offset index scratch)
    (span : base+off+i < Goldilocks.order) (len : 72+seen.length+8 < 2^32) :
    ExecLeadsP prog pubIo memSize tape (pc+8) pc
      (fun s => stack s.mem sp ∧ s.mem offset = cell off ∧ s.mem index = cell i ∧
        s.mem (base+off+i) = GoldilocksExt5.embed value ∧
        Hop3Phase3Absorbing tape s.mem fri seen ∧ 8*(handle s.mem+208)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem index = cell (i+1) ∧
        handle u.mem ≤ handle s.mem+208 ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ Wire.encFelt value) ∧
        MemAgreeOn (sliceFrame index scratch) s.mem u.mem) := by
  unfold sliceCode at code
  obtain ⟨_,c1⟩ := codeAt_split code (n := 8) rfl
  obtain ⟨ca,c2⟩ := codeAt_split c1 (n := 13) rfl
  obtain ⟨cb,cc⟩ := codeAt_split c2 (n := 12) rfl
  unfold sliceLayout StdRam.APP_BASE at layout
  intro fuel s hp ⟨ss,start,idx,val,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    exec_sum (x := off) (y := i) (by omega) (by omega) (by omega) ca fuel s hp ⟨start,idx⟩ run
  have before (a : Nat) (ha : a < 100) : u.mem a = s.mem a := by
    rw [mu,memWrite_ne (by omega)]
  obtain ⟨g,v,hg,hv,pv,⟨sv,cost,pushed,keep⟩,rv⟩ :=
    exec_observe (val := value) (i := off+i) (seen := seen) (fri := fri)
      lo hi sub obs (by omega) (by omega) (by omega) len cb f u pu
      ⟨(before _ (by decide)).trans ss,by rw [mu,memWrite_same],
        by rw [mu,memWrite_ne (by omega),← Nat.add_assoc,val],
        low before state,by unfold handle; rw [before _ (by decide)]; exact budget⟩ ru
  obtain ⟨j,w,hj,hw,pw,mw,rw'⟩ :=
    exec_advance (i := i) (by omega) (by omega) cc g v pv
      (by dsimp only; rw [keep _ (by unfold StdRam.APP_BASE; omega),mu,memWrite_ne (by omega),idx]) rv
  have after (a : Nat) (ha : a < 100) : w.mem a = v.mem a := by
    rw [mw,memWrite_ne (by omega)]
  refine ⟨j,w,by omega,by omega,pw,⟨(after _ (by decide)).trans sv,
    by rw [mw,memWrite_same],?_,low after pushed,?_⟩,rw'⟩
  · unfold handle at cost ⊢
    rw [after _ (by decide)]
    rw [before _ (by decide)] at cost
    exact cost
  · intro a ha
    rw [mw,memWrite_ne ha.2.1,keep _ ha.1,mu,memWrite_ne ha.2.2]

private theorem rest_args (xs : Array Goldilocks) (lt : i < xs.size) :
    (xs.toList.drop i).flatMap Wire.encFelt =
      Wire.encFelt xs[i] ++ (xs.toList.drop (i+1)).flatMap Wire.encFelt := by
  have h : i < xs.toList.length := by simpa using lt
  rw [List.drop_eq_getElem_cons h, List.flatMap_cons, Array.getElem_toList]

private theorem enc_length (v : Goldilocks) : (Wire.encFelt v).length = 8 := rfl

private theorem exec_slice_rest
    (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (code : CodeAt prog pc (sliceCode pc base count offset index scratch))
    (ord : pc+43 < Goldilocks.order) (layout : sliceLayout base count offset index scratch)
    (span : base+off+xs.size < Goldilocks.order)
    (remaining : Nat) (n : i + remaining = xs.size)
    (len : 72+seen.length+8*remaining < 2^32) :
    ExecLeadsP prog pubIo memSize tape pc (pc+43)
      (fun s => stack s.mem sp ∧ s.mem count = cell xs.size ∧ s.mem offset = cell off ∧
        s.mem index = cell i ∧ (∀ j (hj : j < xs.size),
          s.mem (base+off+j) = GoldilocksExt5.embed (xs[j]'hj)) ∧
        Hop3Phase3Absorbing tape s.mem fri seen ∧
        8*(handle s.mem + 208*remaining)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 208*remaining ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ (xs.toList.drop i).flatMap Wire.encFelt) ∧
        MemAgreeOn (sliceFrame index scratch) s.mem u.mem) := by
  have limits := layout
  unfold sliceLayout at limits
  induction remaining generalizing i seen with
  | zero =>
    intro fuel s hp ⟨ss,num,_,idx,_,state,_⟩ run
    have eq : i = xs.size := n
    obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
      exec_test (by omega) (by omega) ord (codeAt_append_left code) eq.le (by omega)
        fuel s hp ⟨idx,num⟩ run
    rw [ite_eq_left eq] at pu
    refine ⟨f,u,hf,hu,pu,?_,ru⟩
    dsimp only
    rw [mu,eq,List.drop_eq_nil_of_le (by simp),List.flatMap_nil,List.append_nil]
    exact ⟨ss,le_rfl,state,memAgreeOn_refl⟩
  | succ rem ih =>
    intro fuel s hp ⟨ss,num,start,idx,vals,state,budget⟩ run
    have lt : i < xs.size := by omega
    obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
      exec_test (by omega) (by omega) ord (codeAt_append_left code) lt.le (by omega)
        fuel s hp ⟨idx,num⟩ run
    rw [ite_eq_right lt.ne] at pu
    obtain ⟨g,v,hg,hv,pv,⟨sv,step,cost,pushed,app⟩,rv⟩ :=
      exec_slice_step (value := xs[i]) (i := i) (off := off) (seen := seen) (fri := fri)
        lo hi sub obs code ord layout (by omega) (by omega) f u pu
        (by dsimp only; rw [mu]; exact ⟨ss,start,idx,vals i lt,state,by omega⟩) ru
    rw [mu] at app cost
    obtain ⟨j,w,hj,hw,pw,⟨sw,spent,final,frame'⟩,rw'⟩ :=
      ih (i := i+1) (seen := seen ++ Wire.encFelt xs[i]) (by omega)
        (by rw [List.length_append,enc_length]; omega) g v pv
        ⟨sv,by rw [app _ (by unfold sliceFrame; omega),num],
           by rw [app _ (by unfold sliceFrame; omega),start],step,
           fun k hk => by rw [app _ (by unfold sliceFrame; omega),vals k hk],
           pushed,by omega⟩ rv
    exact ⟨j,w,by omega,by omega,pw,⟨sw,by omega,
      by rw [rest_args xs lt,← List.append_assoc]; exact final,memAgreeOn_trans app frame'⟩,rw'⟩

/-- Generic checked 43-instruction argument loop, also used for active bits,
log degrees and claim values. Only the counter and scratch cell may change
in application memory. -/
theorem exec_slice
    (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (code : CodeAt prog pc (sliceCode pc base count offset index scratch))
    (ord : pc+43 < Goldilocks.order)
    (layout : StdRam.APP_BASE ≤ count ∧ StdRam.APP_BASE ≤ offset ∧ count < index ∧
      offset < index ∧ index < scratch ∧ scratch < base)
    (span : base+off+xs.size < Goldilocks.order)
    (len : 72+seen.length+8*xs.size < 2^32) :
    ExecLeadsP prog pubIo memSize tape pc (pc+43)
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        s.mem count = GoldilocksExt5.embed (Goldilocks.ofNat xs.size) ∧
        s.mem offset = GoldilocksExt5.embed (Goldilocks.ofNat off) ∧
        s.mem index = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        (∀ j (hj : j < xs.size), s.mem (base+off+j) = GoldilocksExt5.embed (xs[j]'hj)) ∧
        Hop3Phase3Absorbing tape s.mem fri seen ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat + 208*xs.size)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 208*xs.size ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ xs.toList.flatMap Wire.encFelt) ∧
        MemAgreeOn (fun a => (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ a ≠ index ∧ a ≠ scratch) s.mem u.mem) :=
  exec_slice_rest (i := 0) lo hi sub obs code ord layout span xs.size (Nat.zero_add _) len


private abbrev headFrame (a : Nat) :=
  (a = 42 ∨ StdRam.APP_BASE ≤ a) ∧ a ≠ t 1 ∧ a ≠ t 2 ∧ a ≠ t 3

private def encode (n : Nat) := Wire.encFelt (Goldilocks.ofNat n)

private theorem encode_eq {n : Nat} (small : n < Goldilocks.order) :
    encode n = Wire.encU64 n := by
  change Wire.encU64 (Goldilocks.ofNat n).toNat = _
  rw [gl_toNat_ofNat_of_lt small]

private theorem encode_len (n : Nat) : (encode n).length = 8 := rfl

private theorem enc_length_all (xs : List Goldilocks) :
    (xs.flatMap Wire.encFelt).length = 8*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,enc_length,ih,List.length_cons]; omega

private theorem exec_head {n : Nat}
    (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (code : CodeAt prog 7161 headCode) (idx : i < Hop3ProdRam.maxMsgs)
    (size : n ≤ Hop3ProdRam.maxMsgVals) (len : 72+seen.length+8 < 2^32) :
    ExecLeadsP prog pubIo memSize tape 7161 7198
      (fun s => stack s.mem sp ∧ s.mem (t 0) = cell i ∧
        s.mem (Hop3ProdRam.msgArglen+i) = cell n ∧
        s.mem (Hop3ProdRam.msgArgoff+i) = cell off ∧
        Hop3Phase3Absorbing tape s.mem fri seen ∧ 8*(handle s.mem+208)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (t 1) = cell n ∧ u.mem (t 2) = cell off ∧
        u.mem (t 3) = cell 0 ∧ handle u.mem ≤ handle s.mem+208 ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ encode n) ∧ MemAgreeOn headFrame s.mem u.mem) := by
  unfold headCode at code
  obtain ⟨ca,c1⟩ := codeAt_split code (n := 11) rfl
  obtain ⟨cb,c2⟩ := codeAt_split c1 (n := 9) rfl
  obtain ⟨cc,cd⟩ := codeAt_split c2 (n := 11) rfl
  have ns : n < Goldilocks.order := size.trans_lt (by decide)
  unfold Hop3ProdRam.maxMsgs at idx
  intro fuel s hp ⟨ss,atI,num,start,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
    exec_read (val := Goldilocks.ofNat n) (i := i) (by decide) (by decide)
      (by rw [gl_order_val]; unfold Hop3ProdRam.msgArglen; omega) ca fuel s hp ⟨atI,num⟩ run
  have before (a : Nat) (ha : a < 100) : u.mem a = s.mem a := by
    rw [mu,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  obtain ⟨g,v,hg,hv,pv,⟨sv,cost,pushed,app⟩,rv⟩ :=
    exec_observe_addr (fri := fri) (seen := seen)
      lo hi sub obs cb (by decide) (by decide) ns len f u pu
      ⟨(before _ (by decide)).trans ss,by rw [mu,memWrite_same]; rfl,
        low before state,by rw [before _ (by decide)]; exact budget⟩ ru
  obtain ⟨j,w,hj,hw,pw,mw,rw'⟩ :=
    exec_read (val := Goldilocks.ofNat off) (i := i) (by decide) (by decide)
      (by rw [gl_order_val]; unfold Hop3ProdRam.msgArgoff; omega) cc g v pv
      ⟨by rw [app _ (by decide),mu,memWrite_ne (by decide),atI],
       by rw [app _ (by unfold StdRam.APP_BASE Hop3ProdRam.msgArgoff; omega),mu,
         memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.msgArgoff; omega)]
          exact start⟩ rv
  obtain ⟨k,x,hk,hx,px,⟨mx,_⟩,rx⟩ :=
    Initialize.exec_set (a := t 3) (v := 0) (by decide) cd j w pw trivial rw'
  have after (a : Nat) (ha : a < 100) : x.mem a = v.mem a := by
    rw [mx,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega),
        mw,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  rw [before _ (by decide)] at cost
  rw [← encode_eq ns] at pushed
  refine ⟨k,x,by omega,by omega,px,⟨(after _ (by decide)).trans sv,?_,?_,?_,?_,low after pushed,?_⟩,rx⟩
  · rw [mx,memWrite_ne (by decide),mw,memWrite_ne (by decide),app _ (by decide),mu,memWrite_same]
  · rw [mx,memWrite_ne (by decide),mw,memWrite_same]
  · rw [mx,memWrite_same]
  · unfold handle
    rw [after _ (by decide)]
    exact cost
  · intro a ha
    rw [mx,memWrite_ne ha.2.2.2,mw,memWrite_ne ha.2.2.1,app _ ha.1,mu,memWrite_ne ha.2.1]

private def row (m : BatchMessage Goldilocks) :=
  encode m.args.size ++ (m.args.toList.flatMap Wire.encFelt ++ Wire.encFelt m.multiplicity)

private theorem row_length (m : BatchMessage Goldilocks) :
    (row m).length = 8*(m.args.size+2) := by
  rw [row,List.length_append,List.length_append,encode_len,enc_length_all,enc_length,Array.length_toList]
  omega

private def weight (ms : List (BatchMessage Goldilocks)) :=
  2*ms.length + (ms.flatMap (fun m => m.args.toList)).length

private theorem weight_cons (m : BatchMessage Goldilocks) (ms : List (BatchMessage Goldilocks)) :
    weight (m::ms) = m.args.size + 2 + weight ms := by
  unfold weight
  rw [List.length_cons,List.flatMap_cons,List.length_append,show m.args.toList.length = m.args.size by simp]
  omega

private theorem exec_row {m : BatchMessage Goldilocks}
    (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (code : CodeAt prog 7153 loop) (idx : i < Hop3ProdRam.maxMsgs)
    (span : off + m.args.size ≤ Hop3ProdRam.maxMsgVals)
    (len : 72+seen.length+8*(m.args.size+2) < 2^32) :
    ExecLeadsP prog pubIo memSize tape 7161 7153
      (fun s => stack s.mem sp ∧ s.mem (t 0) = cell i ∧
        s.mem (Hop3ProdRam.msgArgoff+i) = cell off ∧
        s.mem (Hop3ProdRam.msgArglen+i) = cell m.args.size ∧
        s.mem (Hop3ProdRam.msgMult+i) = GoldilocksExt5.embed m.multiplicity ∧
        (∀ j (hj : j < m.args.size),
          s.mem (Hop3ProdRam.msgVals+off+j) = GoldilocksExt5.embed (m.args[j]'hj)) ∧
        Hop3Phase3Absorbing tape s.mem fri seen ∧
        8*(handle s.mem+208*(m.args.size+2))+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ u.mem (t 0) = cell (i+1) ∧
        handle u.mem ≤ handle s.mem+208*(m.args.size+2) ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ row m) ∧ MemAgreeOn frame s.mem u.mem) := by
  unfold loop at code
  obtain ⟨_,c1⟩ := codeAt_split code (n := 8) rfl
  obtain ⟨ca,c2⟩ := codeAt_split c1 (n := 37) rfl
  obtain ⟨cb,c3⟩ := codeAt_split c2 (n := 43) rfl
  obtain ⟨cc,cd⟩ := codeAt_split c3 (n := 12) rfl
  intro fuel s hp ⟨ss,atI,start,num,mult,vals,state,budget⟩ run
  obtain ⟨f,u,hf,hu,pu,⟨su,n,offset,zero',first,afterHead,head⟩,ru⟩ :=
    exec_head (i := i) (off := off) (n := m.args.size) (seen := seen) (fri := fri)
      lo hi sub obs ca idx (by omega) (by omega) fuel s hp ⟨ss,atI,num,start,state,by omega⟩ run
  have aligned (j : Nat) (hj : j < m.args.size) :
      u.mem (Hop3ProdRam.msgVals+off+j) = GoldilocksExt5.embed (m.args[j]'hj) := by
    rw [head _ (by unfold headFrame StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.msgVals; omega),vals j hj]
  obtain ⟨g,v,hg,hv,pv,⟨sv,used,afterArgs,app⟩,rv⟩ :=
    exec_slice (xs := m.args) (off := off) (seen := seen ++ encode m.args.size) (fri := fri)
      lo hi sub obs cb (by decide) (by decide)
      (by rw [gl_order_val]; unfold Hop3ProdRam.msgVals; unfold Hop3ProdRam.maxMsgVals at span; omega)
      (by rw [List.length_append,encode_len]; omega)
      f u pu ⟨su,n,offset,zero',aligned,afterHead,by unfold handle at first budget; omega⟩ ru
  have indexV : v.mem (t 0) = cell i := by rw [app _ (by decide),head _ (by decide),atI]
  have val : v.mem (Hop3ProdRam.msgMult+i) = GoldilocksExt5.embed m.multiplicity := by
    rw [app _ (by unfold StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.msgMult; omega),
        head _ (by unfold headFrame StdRam.APP_BASE t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.msgMult; omega),mult]
  unfold handle at first budget
  obtain ⟨j,w,hj,hw,pw,⟨sw,cost,pushed,stable⟩,rw'⟩ :=
    exec_observe (i := i) (val := m.multiplicity)
      (seen := seen ++ encode m.args.size ++ m.args.toList.flatMap Wire.encFelt) (fri := fri)
      lo hi sub obs (by decide)
      (by rw [gl_order_val]; unfold Hop3ProdRam.msgMult; unfold Hop3ProdRam.maxMsgs at idx; omega)
      (by decide)
      (by rw [List.length_append,List.length_append,encode_len,enc_length_all,show m.args.toList.length = m.args.size by simp]; omega)
      cc g v pv ⟨sv,indexV,val,afterArgs,by unfold handle; omega⟩ rv
  obtain ⟨k,x,hk,hx,px,mx,rx⟩ :=
    exec_advance (i := i) (by decide) (by decide) cd j w pw
      (by dsimp only; rw [stable _ (by decide),indexV]) rw'
  have after (a : Nat) (ha : a < 100) : x.mem a = w.mem a := by
    rw [mx,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  refine ⟨k,x,by omega,by omega,px,⟨(after _ (by decide)).trans sw,by rw [mx,memWrite_same],
    ?_,?_,?_⟩,rx⟩
  · unfold handle at cost ⊢
    rw [after _ (by decide)]
    omega
  · rw [row,← List.append_assoc,← List.append_assoc]
    exact low after pushed
  · intro a ha
    unfold frame at ha
    rw [mx,memWrite_ne (by unfold t Hop3ProdRam.t; omega),stable _ ha.1,
      app _ (by unfold t Hop3ProdRam.t; omega),head _ (by unfold headFrame t Hop3ProdRam.t; omega)]

private theorem drop_row (msgs : Array (BatchMessage Goldilocks)) (lt : i < msgs.size) :
    msgs.toList.drop i = msgs[i] :: msgs.toList.drop (i+1) := by
  have h : i < msgs.toList.length := by simpa using lt
  rw [List.drop_eq_getElem_cons h,Array.getElem_toList]

private theorem keep_tables {m n : Mem} (app : MemAgreeOn frame m n)
    (tables : Hop3Phase2MessagesAt m msgs) : Hop3Phase2MessagesAt n msgs :=
  tables.congr (fun a ha => app _ (by
    unfold frame StdRam.APP_BASE Hop3ProdRam.tBase
    unfold Hop3ProdRam.msgArgoff at ha
    omega))

private theorem exec_rows (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (code : CodeAt prog 7153 loop)
    (remaining : Nat) (n : i + remaining = msgs.size)
    (len : 72+seen.length+8*weight (msgs.toList.drop i) < 2^32) :
    ExecLeadsP prog pubIo memSize tape 7153 7263
      (fun s => stack s.mem sp ∧ s.mem (t 0) = cell i ∧ s.mem Hop3ProdRam.nMsgs = cell msgs.size ∧
        Hop3Phase2MessagesAt s.mem msgs ∧ Hop3Phase3Absorbing tape s.mem fri seen ∧
        8*(handle s.mem + 208*weight (msgs.toList.drop i))+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 208*weight (msgs.toList.drop i) ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ (msgs.toList.drop i).flatMap row) ∧
        MemAgreeOn frame s.mem u.mem) := by
  induction remaining generalizing i seen with
  | zero =>
    intro fuel s hp ⟨ss,idx,num,tables,state,_⟩ run
    have eq : i = msgs.size := n
    obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
      exec_test (by decide) (by decide) (by decide) (codeAt_append_left code)
        eq.le (tables.count_le.trans_lt (by decide)) fuel s hp ⟨idx,num⟩ run
    rw [ite_eq_left eq] at pu
    refine ⟨f,u,hf,hu,pu,?_,ru⟩
    dsimp only
    rw [mu,eq,List.drop_eq_nil_of_le (by simp),List.flatMap_nil,List.append_nil]
    exact ⟨ss,le_rfl,state,memAgreeOn_refl⟩
  | succ rem ih =>
    intro fuel s hp ⟨ss,idx,num,tables,state,budget⟩ run
    have lt : i < msgs.size := by omega
    obtain ⟨f,u,hf,hu,pu,mu,ru⟩ :=
      exec_test (by decide) (by decide) (by decide) (codeAt_append_left code)
        lt.le (tables.count_le.trans_lt (by decide)) fuel s hp ⟨idx,num⟩ run
    rw [ite_eq_right lt.ne] at pu
    rw [drop_row msgs lt,weight_cons] at len budget
    obtain ⟨span,start,length,mult,vals⟩ := tables.cells i lt
    obtain ⟨g,v,hg,hv,pv,⟨sv,inc,cost,pushed,app⟩,rv⟩ :=
      exec_row (m := msgs[i]) (off := msgArgOffset msgs i) (seen := seen) (fri := fri)
        lo hi sub obs code (lt.trans_le tables.count_le) (span.trans tables.total_le)
        (by omega) f u pu
        (by dsimp only; rw [mu]; exact ⟨ss,idx,start,length,mult,vals,state,by omega⟩) ru
    rw [mu] at cost app
    obtain ⟨j,w,hj,hw,pw,⟨sw,spent,final,stable⟩,rw'⟩ :=
      ih (i := i+1) (seen := seen ++ row msgs[i]) (by omega)
        (by rw [List.length_append,row_length]; omega) g v pv
        ⟨sv,inc,by rw [app _ (by unfold frame; decide),num],
          keep_tables app tables,pushed,by omega⟩ rv
    refine ⟨j,w,by omega,by omega,pw,⟨sw,?_,?_,memAgreeOn_trans app stable⟩,rw'⟩
    · rw [drop_row msgs lt,weight_cons]
      omega
    · rw [drop_row msgs lt,List.flatMap_cons,← List.append_assoc]
      exact final

/-- Pending bytes from the message count through the last multiplicity. -/
def payload (msgs : Array (BatchMessage Goldilocks)) :=
  encode msgs.size ++ msgs.toList.flatMap row

/-- One field for the count, two per message and one per argument. -/
def words (msgs : Array (BatchMessage Goldilocks)) :=
  1 + 2 * msgs.size + msgArgCount msgs

private theorem words_eq (msgs : Array (BatchMessage Goldilocks)) :
    words msgs = 1 + weight msgs.toList := by
  unfold words weight msgArgCount
  rw [show msgs.toList.length = msgs.size by simp,Nat.add_assoc]

private theorem size_rows (ms : List (BatchMessage Goldilocks)) :
    (ms.flatMap row).length = 8 * weight ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons,List.length_append,row_length,ih,weight_cons]
    omega

theorem payload_length (msgs : Array (BatchMessage Goldilocks)) :
    (payload msgs).length = 8 * words msgs := by
  rw [payload,List.length_append,encode_len,size_rows,words_eq]
  omega

theorem words_le {m : Nat → GoldilocksExt5} (h : Hop3Phase2MessagesAt m msgs) :
    words msgs ≤ 385 := by
  have sizes := h.count_le
  have vals := h.total_le
  unfold Hop3ProdRam.maxMsgs at sizes
  unfold Hop3ProdRam.maxMsgVals at vals
  unfold words
  omega

private theorem exec_all (lo : 10 ≤ sp) (hi : sp+5 < 42)
    (sub : Hop3B2SubsCode prog b2) (obs : CodeAt prog observePc observeVal)
    (code : CodeAt prog 7138 main)
    (len : 72+seen.length+8*words msgs < 2^32) :
    ExecLeadsP prog pubIo memSize tape 7138 7263
      (fun s => stack s.mem sp ∧ s.mem Hop3ProdRam.nMsgs = cell msgs.size ∧
        Hop3Phase2MessagesAt s.mem msgs ∧ Hop3Phase3Absorbing tape s.mem fri seen ∧
        8*(handle s.mem + 208*words msgs)+8 < Goldilocks.order)
      (fun s u => stack u.mem sp ∧ handle u.mem ≤ handle s.mem + 208*words msgs ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ payload msgs) ∧
        MemAgreeOn frame s.mem u.mem) := by
  unfold main at code
  obtain ⟨ca,c1⟩ := codeAt_split code (n := 9) rfl
  obtain ⟨cb,cc⟩ := codeAt_split c1 (n := 6) rfl
  intro fuel s hp ⟨ss,num,tables,state,budget⟩ run
  rw [words_eq] at len budget
  have small := tables.count_le.trans_lt (by decide : Hop3ProdRam.maxMsgs < Goldilocks.order)
  obtain ⟨f,u,hf,hu,pu,⟨su,cost,pushed,app⟩,ru⟩ :=
    exec_observe_addr (fri := fri) (seen := seen)
      lo hi sub obs ca (by decide) (by decide) small (by omega) fuel s hp
      ⟨ss,by rw [num]; rfl,state,by unfold handle at budget; omega⟩ run
  obtain ⟨g,v,hg,hv,pv,⟨mv,_⟩,rv⟩ :=
    Initialize.exec_set (a := t 0) (v := 0) (by decide) cb f u pu trivial ru
  have before (a : Nat) (ha : a < 100) : v.mem a = u.mem a := by
    rw [mv,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  have stable : MemAgreeOn frame s.mem v.mem := fun a ha => by
    rw [mv,memWrite_ne (by unfold frame at ha; unfold t Hop3ProdRam.t; omega),app _ ha.1]
  rw [← encode_eq small] at pushed
  obtain ⟨j,w,hj,hw,pw,⟨sw,spent,final,keep⟩,rw'⟩ :=
    exec_rows (msgs := msgs) (i := 0) (seen := seen ++ encode msgs.size) (fri := fri)
      lo hi sub obs cc msgs.size (Nat.zero_add _)
      (by rw [List.length_append,encode_len,List.drop_zero]; omega)
      g v pv ⟨(before _ (by decide)).trans su,by rw [mv,memWrite_same],
        by rw [stable _ (by unfold frame; decide),num],keep_tables stable tables,
        low before pushed,by
          unfold handle at budget ⊢
          rw [before _ (by decide),List.drop_zero]
          omega⟩ rv
  refine ⟨j,w,by omega,by omega,pw,⟨sw,?_,?_,memAgreeOn_trans stable keep⟩,rw'⟩
  · unfold handle at spent ⊢
    rw [before _ (by decide),List.drop_zero] at spent
    rw [words_eq]
    omega
  · rw [payload,← List.append_assoc]
    exact final

end Messages

/-- From the end of header observation to the first call sampling Z₀.
The pending stream at entry is arbitrary subject to the word streamer's
length and handle bounds. -/
theorem ProductionRom.observe_messages (ok : ProductionRom.checkMessages prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp+5 < Ram.CALL_STACK_BASE+32)
    (len : 72+seen.length+8*Messages.words msgs < 2^32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 7138 7263
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        s.mem Hop3ProdRam.nMsgs = GoldilocksExt5.embed (Goldilocks.ofNat msgs.size) ∧
        Hop3Phase2MessagesAt s.mem msgs ∧ Hop3Phase3Absorbing tape s.mem fri seen ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat + 208*Messages.words msgs)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 208*Messages.words msgs ∧
        Hop3Phase3Absorbing tape u.mem fri (seen ++ Messages.payload msgs) ∧
        MemAgreeOn Messages.frame s.mem u.mem) := by
  simp only [ProductionRom.checkMessages,ProductionRom.checkObserve,Bool.and_eq_true,checkAt_iff] at ok
  obtain ⟨⟨⟨⟨⟨baseOk,_⟩,obs⟩,_⟩,_⟩,code⟩ := ok
  obtain ⟨_,_,_,_,_,sub,_⟩ := ProductionRom.checked baseOk
  exact Messages.exec_all lo hi sub obs code len


namespace Messages

private abbrev Obs := Observation Goldilocks GoldilocksExt5 Digest64

/-- The prefix preceding the message count in the verifier's first batch message. -/
def headers (sys : System Goldilocks Digest64) (pre : BatchPreamble Goldilocks Digest64) :
    List (Observation Goldilocks GoldilocksExt5 Digest64) :=
  shapeMessage sys ++ fixedMessage sys
    ++ observeNat pre.headers.size :: pre.headers.toList.flatMap (fun h =>
      activeMessage h.active ++ [.digest h.stage1Commit]
        ++ observeNat h.logDegrees.size :: h.logDegrees.toList.map observeNat
        ++ claimsMessage h.claims)

/-- Challenger state required at the start of the checked message block. -/
def beforeMessages (sys : System Goldilocks Digest64) (pre : BatchPreamble Goldilocks Digest64)
    (d : Digest64) : V7BatchChState :=
  v7BatchChallenger.observeAll (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d) (headers sys pre)

private def rowValues (m : BatchMessage Goldilocks) : List Goldilocks :=
  fieldOfNat m.args.size :: m.args.toList ++ [m.multiplicity]

private def values (msgs : Array (BatchMessage Goldilocks)) : List Goldilocks :=
  fieldOfNat msgs.size :: msgs.toList.flatMap rowValues

private theorem first_split (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) :
    batchFirstMessage sys pre = headers sys pre ++ (values pre.messages).map .base := by
  simp only [batchFirstMessage, headers, values, List.map_cons, List.map_flatMap]
  simp only [rowValues, List.map_append, List.map_cons, List.map_nil]
  rfl

private theorem cast_nat (n : Nat) : (fieldOfNat n : Goldilocks) = Goldilocks.ofNat n := by
  apply toZMod_injective
  rw [toZMod_ofNat]
  exact Cryptix.CertiFRI.Exec.Stark.toModel_fieldOfNat goldilocks_refines n

private theorem row_enc (ms : List (BatchMessage Goldilocks)) :
    (ms.flatMap rowValues).flatMap Wire.encFelt = ms.flatMap row := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.flatMap_cons,List.flatMap_append,ih,List.flatMap_cons]
    simp [rowValues,row,encode,cast_nat,List.flatMap_append]

private theorem valid (c : V7BatchChState) (ok : c.ok = true) (obs : List Obs) :
    (v7BatchChallenger.observeAll c obs).ok = true := by
  induction obs generalizing c with
  | nil => exact ok
  | cons o obs ih =>
    apply ih (v7BatchChallenger.observe c o)
    cases o <;> simp [v7BatchChallenger,ok]

private theorem pending_values (c : V7BatchChState) (ok : c.ok = true) (vs : List Goldilocks) :
    (v7BatchChallenger.observeAll c (vs.map .base)).inner.pending.data.toList =
      c.inner.pending.data.toList ++ vs.flatMap Wire.encFelt := by
  induction vs generalizing c with
  | nil => simp [Challenger.observeAll]
  | cons x xs ih =>
    let next := v7BatchChallenger.observe c (.base x)
    have nextOk : next.ok = true := by simp [next,v7BatchChallenger,ok]
    have step : next.inner.pending.data.toList = c.inner.pending.data.toList ++ Wire.encFelt x := by
      simp only [next,v7BatchChallenger,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,
        V7Challenger.observeBase,V7Challenger.observeBytes,ByteArray.data_append,Array.toList_append]
      exact congrArg (c.inner.pending.data.toList ++ ·)
        (pushWord64_eq_append_encU64 ByteArray.empty x.val)
    rw [List.map_cons,List.flatMap_cons]
    change (v7BatchChallenger.observeAll next (xs.map .base)).inner.pending.data.toList = _
    rw [ih next nextOk,step,List.append_assoc]

/-- The emitted bytes are exactly the suffix the verifier observes before
sampling Z₀, including all multiplicities and empty argument arrays. -/
theorem pending_eq (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (d : Digest64) :
    (v7BatchChallenger.observeAll (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d)
      (batchFirstMessage sys pre)).inner.pending.data.toList =
      (beforeMessages sys pre d).inner.pending.data.toList ++ payload pre.messages := by
  have ok : (beforeMessages sys pre d).ok = true := valid _ (by rfl) _
  rw [first_split,Challenger.observeAll,List.foldl_append]
  change (v7BatchChallenger.observeAll (beforeMessages sys pre d)
    ((values pre.messages).map .base)).inner.pending.data.toList = _
  rw [pending_values _ ok,values,List.flatMap_cons,row_enc,cast_nat]
  rfl

end Messages

/-- Specialize the checked VM loop to the exact installed verifier transcript.
The optional commitment and header observations precede this interval. -/
theorem ProductionRom.observe_batch_tail {sys : System Goldilocks Digest64}
    {pre : BatchPreamble Goldilocks Digest64} {d : Digest64}
    (ok : ProductionRom.checkMessages prog = true)
    (lo : Ram.CALL_STACK_BASE ≤ sp) (hi : sp+5 < Ram.CALL_STACK_BASE+32)
    (len : 72+(Messages.beforeMessages sys pre d).inner.pending.data.toList.length+
      8*Messages.words pre.messages < 2^32) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 7138 7263
      (fun s => s.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        s.mem Hop3ProdRam.nMsgs = GoldilocksExt5.embed (Goldilocks.ofNat pre.messages.size) ∧
        Hop3Phase2MessagesAt s.mem pre.messages ∧
        Hop3Phase3Absorbing tape s.mem sys.fri (Messages.beforeMessages sys pre d).inner.pending.data.toList ∧
        8*((s.mem Ram.B2_NEXT_H).c0.toNat + 208*Messages.words pre.messages)+8 < Goldilocks.order)
      (fun s u => u.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (u.mem Ram.B2_NEXT_H).c0.toNat ≤ (s.mem Ram.B2_NEXT_H).c0.toNat + 208*Messages.words pre.messages ∧
        Hop3Phase3Absorbing tape u.mem sys.fri
          (v7BatchChallenger.observeAll (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d)
            (batchFirstMessage sys pre)).inner.pending.data.toList ∧
        MemAgreeOn Messages.frame s.mem u.mem) := by
  rw [Messages.pending_eq]
  exact ProductionRom.observe_messages ok lo hi len


/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Messages.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.exec_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Messages.exec_slice

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.payload_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Messages.payload_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.words_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Messages.words_le

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_messages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.observe_messages

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.pending_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Messages.pending_eq

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.observe_batch_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.observe_batch_tail

end Cryptix.CertiWHIR.Exec.Hop3Rom
