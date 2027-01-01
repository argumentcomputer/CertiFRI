import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtSlow

/-! # Streaming sixteen extension elements directly from the Hop 3 VM

The production caller in `whir-prover/src/hop3_v7_aggr_air.rs` emits
five feeds, each consuming sixteen base-field words. A pair can cross
the boundary between two five-limb cells. These instructions retain E
when both limbs are in the same cell and otherwise load the next cell.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.LittleEndian Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc base idx pid h b p : Nat}

abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)
abbrev handle (m : Nat → GoldilocksExt5) := (m Ram.B2_NEXT_H).c0.toNat

private def loadCell (i : Nat) := [insLoadMem Ram.CH_TMP0,insMovFromR0 1,insLoadMem i]

private def first (idx p : Nat) :=
  if p = 0 then loadCell (idx/5) else if idx%5 = 0 then
    emitSetReg 1 0 ++ loadCell (idx/5)
  else []

private def normal (idx : Nat) :=
  [insExt5GetLimb (idx%5),insMovFromR0 1,insExt5GetLimb ((idx+1)%5),insMovFromR0 2]

private def cross (idx : Nat) :=
  [insExt5GetLimb 4,insMovFromR0 2] ++ (emitSetReg 1 0 ++ (loadCell ((idx+1)/5) ++
    [insMovToR0 2, insMovFromR0 1, insExt5GetLimb 0, insMovFromR0 2]))

private def pair (b p : Nat) :=
  let idx := 16*b+2*p
  first idx p ++ ((if idx%5 = 4 then cross idx else normal idx) ++
    ([insMovToR0 3,insB2FeedValPair] ++ if p < 7 then [insAddi 1,insMovFromR0 3] else []))

def feed (b : Nat) : Nat → List VmInstr
  | 0 => []
  | p+1 => feed b p ++ pair b p

def setup := [insLoadMem Ram.BLK_TOTAL_BYTES,insAddi 128,insExt5FromR0,insStoreMem Ram.BLK_TOTAL_BYTES] ++
  (emitAllocB2H ++ [insExt5FromR0,insStoreMem Ram.BLK_LAST_H,insScaleR0 8 0,insMovFromR0 3])

def finish := emitB2CompressInitClean Ram.BLK_LAST_H Ram.BLK_TOTAL_BYTES false false Ram.BLK_DOM_OR_HPREV ++
  (emitSetReg 1 0 ++ [insLoadMem Ram.BLK_LAST_H,insStoreMem Ram.BLK_DOM_OR_HPREV])

def block (b : Nat) := (if b = 0 then [] else emitSetReg 1 0) ++
  (setup ++ (feed b 8 ++ finish))

def blocks : Nat → List VmInstr
  | 0 => []
  | b+1 => blocks b ++ block b

def test := emitSetReg 1 0 ++ [insLoadMem Ram.CH_TMP1,insSubi 17,
  insSplitU64 splitModeU32,insMoviNat 0,insBne 1 19706]

def advance := [insLoadMem Ram.CH_TMP0,insAddi 16,insExt5FromR0,insStoreMem Ram.CH_TMP0,
  insLoadMem Ram.CH_TMP1,insSubi 16,insExt5FromR0,insStoreMem Ram.CH_TMP1,insJmp 19101]

/-- All instructions of the bulk loop at PCs 19101 through 19705. -/
def main := test ++ (blocks 5 ++ advance)

theorem main_length : main.length = 605 := by rfl

private abbrev Mem := Nat → GoldilocksExt5
private abbrev readAt (m : Mem) (base idx : Nat) := m (base + idx/5)
private abbrev val (m : Mem) (base idx : Nat) := ext5GetLimb (readAt m base idx) (idx%5)

private theorem exec_load {offset : Nat} (ord : base + offset < Goldilocks.order)
    (code : CodeAt prog pc (loadCell offset)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+3)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem Ram.CH_TMP0 = cell base)
      (fun s u => u.mem = s.mem ∧ u.e = s.mem (base+offset) ∧
        u.r2 = s.r2 ∧ u.r3 = s.r3) := by
  intro fuel s hp ⟨zero,addr⟩ run
  obtain ⟨f,t,hf,ht,pt,⟨_,et⟩,rt⟩ := exec_loadMem (codeAt_head code) fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_movFromR0 1 (by decide) (code 1 (by simp [loadCell])) f t pt trivial rt
  obtain ⟨j,v,hj,hv,pv,⟨_,ev⟩,rv⟩ :=
    exec_loadMem (off := offset) (code 2 (by simp [loadCell])) g u pu trivial ru
  refine ⟨j,v,by omega,by omega,pv,?_,rv⟩
  have eq : u.r1 = Goldilocks.ofNat base := by
    rw [eu,et]; simp [VmState.setReg,zero,zero_add_p (a := Ram.CH_TMP0) (by decide),addr,cell,
      GoldilocksExt5.embed]
  rw [ev,eq,gl_add_ofNat_eq,gl_toNat_ofNat_of_lt ord,eu,et]
  simp [VmState.setReg]

private theorem exec_reload {offset : Nat} (ord : base+offset < Goldilocks.order)
    (code : CodeAt prog pc (emitSetReg 1 0 ++ loadCell offset)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+5)
      (fun s => s.mem Ram.CH_TMP0 = cell base)
      (fun s u => u.mem = s.mem ∧ u.e = s.mem (base+offset) ∧ u.r2 = s.r2 ∧ u.r3 = s.r3) := by
  intro fuel s hp addr run
  obtain ⟨f,t,hf,ht,pt,et,rt⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0)
    (by decide) (by decide) (codeAt_append_left code) fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,⟨mu,eu,hi,tag⟩,ru⟩ := exec_load ord (codeAt_append_right code)
    f t pt ⟨by rw [et]; rfl,by rw [et]; exact addr⟩ rt
  refine ⟨g,u,hg.trans hf,ht.trans hu,pu,?_ ,ru⟩
  rw [et] at mu eu hi tag
  exact ⟨mu,eu,hi,tag⟩

private def cache (s : VmState) (base idx p : Nat) : Prop :=
  if p = 0 then s.r1 = Goldilocks.ofNat 0 else s.e = readAt s.mem base (idx-1)

private theorem exec_first (ord : base+idx/5 < Goldilocks.order) (positive : p ≠ 0 → 0 < idx)
    (code : CodeAt prog pc (first idx p)) :
    ExecLeadsS prog pubIo memSize tape pc (pc+(first idx p).length)
      (fun s => s.mem Ram.CH_TMP0 = cell base ∧ cache s base idx p)
      (fun s u => u.mem = s.mem ∧ u.e = readAt s.mem base idx ∧ u.r3 = s.r3) := by
  unfold first at code ⊢
  intro f s hp ⟨addr,cached⟩ run
  unfold cache at cached
  by_cases firstPair : p = 0
  · rw [ite_eq_left firstPair] at code cached ⊢
    obtain ⟨g,u,hg,hu,pu,⟨mem,e,_,r3⟩,ru⟩ := exec_load ord code f s hp ⟨cached,addr⟩ run
    exact ⟨g,u,hg.le,hu.le,pu,⟨mem,e,r3⟩,ru⟩
  · rw [ite_eq_right firstPair] at code cached ⊢
    by_cases fresh : idx%5 = 0
    · rw [ite_eq_left fresh] at code ⊢
      obtain ⟨g,u,hg,hu,pu,⟨mem,e,_,r3⟩,ru⟩ := exec_reload ord code f s hp addr run
      exact ⟨g,u,hg.le,hu.le,pu,⟨mem,e,r3⟩,ru⟩
    · rw [ite_eq_right fresh]
      have lt := positive firstPair
      unfold readAt at cached
      rw [show (idx-1)/5 = idx/5 by omega] at cached
      exact ⟨f,s,le_rfl,le_rfl,hp,⟨rfl,cached,rfl⟩,run⟩

private def pairState (s u : VmState) (base idx : Nat) : Prop :=
  u.mem = s.mem ∧ u.r1 = val s.mem base idx ∧ u.r2 = val s.mem base (idx+1) ∧
    u.r3 = s.r3 ∧ u.e = readAt s.mem base (idx+1)

private theorem exec_normal (same : idx%5 ≠ 4) (code : CodeAt prog pc (normal idx)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+4)
      (fun s => s.e = readAt s.mem base idx)
      (fun s u => pairState s u base idx) := by
  intro fuel s hp current run
  obtain ⟨f,t,hf,ht,pt,et,rt⟩ :=
    exec_ext5GetLimb (idx%5) (by omega) (codeAt_head code) fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_movFromR0 1 (by decide) (code 1 (by simp [normal])) f t pt trivial rt
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ :=
    exec_ext5GetLimb ((idx+1)%5) (by omega) (code 2 (by simp [normal])) g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_movFromR0 2 (by decide) (code 3 (by simp [normal])) j v pv trivial rv
  refine ⟨k,w,by omega,by omega,pw,?_,rw'⟩
  unfold pairState val readAt
  rw [ew,ev,eu,et,show (idx+1)/5 = idx/5 by omega]
  simp [VmState.setReg,current,readAt]

private theorem exec_cross (crossing : idx%5 = 4) (ord : base+(idx+1)/5 < Goldilocks.order)
    (code : CodeAt prog pc (cross idx)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+11)
      (fun s => s.e = readAt s.mem base idx ∧ s.mem Ram.CH_TMP0 = cell base)
      (fun s u => pairState s u base idx) := by
  unfold cross at code
  rw [← List.append_assoc (emitSetReg 1 0)] at code
  obtain ⟨old,c1⟩ := codeAt_split code (n := 2) rfl
  obtain ⟨load,new⟩ := codeAt_split c1 (n := 5) rfl
  intro fuel s hp ⟨current,addr⟩ run
  obtain ⟨f,t,hf,ht,pt,et,rt⟩ := exec_ext5GetLimb 4 (by decide) (codeAt_head old) fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_movFromR0 2 (by decide) (old 1 (by decide)) f t pt trivial rt
  obtain ⟨i,y,hi,hy,py,⟨my,ey,prev,r3⟩,ry⟩ :=
    exec_reload ord load g u pu (by rw [eu,et]; exact addr) ru
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ :=
    exec_movToR0 2 (by decide) (codeAt_head new) i y py trivial ry
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_movFromR0 1 (by decide) (new 1 (by decide)) j v pv trivial rv
  obtain ⟨l,x,hl,hx,px,ex,rx⟩ :=
    exec_ext5GetLimb 0 (by decide) (new 2 (by decide)) k w pw trivial rw'
  obtain ⟨a,z,ha,hz,pz,ez,rz⟩ :=
    exec_movFromR0 2 (by decide) (new 3 (by decide)) l x px trivial rx
  refine ⟨a,z,by omega,by omega,pz,?_,rz⟩
  unfold pairState val readAt
  rw [ez,ex,ew,ev,crossing,show (idx+1)%5 = 0 by omega]
  simp [VmState.setReg,VmState.getReg,prev,ey,my,r3,eu,et,current,readAt]

private theorem exec_data (ord : base+(idx+1)/5 < Goldilocks.order)
    (code : CodeAt prog pc (if idx%5 = 4 then cross idx else normal idx)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+(if idx%5 = 4 then cross idx else normal idx).length)
      (fun s => s.e = readAt s.mem base idx ∧ s.mem Ram.CH_TMP0 = cell base)
      (fun s u => pairState s u base idx) := by
  by_cases eq : idx%5 = 4
  · rw [ite_eq_left eq] at code ⊢
    exact exec_cross eq ord code
  · rw [ite_eq_right eq] at code ⊢
    intro f s hp input run
    exact exec_normal eq code f s hp input.1 run

private theorem exec_put (ord : pid < Goldilocks.order)
    (code : CodeAt prog pc [insMovToR0 3,insB2FeedValPair]) :
    ExecLeadsP prog pubIo memSize tape pc (pc+2)
      (fun s => s.r3 = Goldilocks.ofNat pid)
      (fun s u => u.mem = s.mem ∧ u.r0 = Goldilocks.ofNat pid ∧
        u.r3 = Goldilocks.ofNat pid ∧ u.e = s.e ∧ tape.packTable pid = (s.r1.val,s.r2.val)) := by
  intro f s hp id run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ :=
    exec_movToR0 3 (by decide) (codeAt_head code) f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,⟨packed,eu⟩,ru⟩ := exec_b2FeedValPair (code 1 (by decide)) g t pt trivial rt
  have eq (x : Goldilocks) : x.toNat.toUInt64 = x.val := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change x.toNat.toUInt64.toNat = x.val.toNat
    simp [Nat.toUInt64,Goldilocks.toNat]
  refine ⟨j,u,hj.trans hg,ht.trans hu,pu,?_,ru⟩
  rw [eu,et]
  simp only [et,VmState.getReg,id,gl_toNat_ofNat_of_lt ord,eq] at packed
  exact ⟨rfl,id,id,rfl,packed⟩

private theorem exec_next (code : CodeAt prog pc (if p < 7 then [insAddi 1,insMovFromR0 3] else [])) :
    ExecLeadsS prog pubIo memSize tape pc (pc+(if p < 7 then 2 else 0))
      (fun s => s.r0 = Goldilocks.ofNat pid)
      (fun s u => u.mem = s.mem ∧ u.e = s.e ∧ (p < 7 → u.r3 = Goldilocks.ofNat (pid+1))) := by
  intro f s hp id run
  by_cases more : p < 7
  · rw [ite_eq_left more] at code ⊢
    obtain ⟨g,t,hg,ht,pt,et,rt⟩ := exec_addi 1 (codeAt_head code) f s hp trivial run
    obtain ⟨j,u,hj,hu,pu,eu,ru⟩ :=
      exec_movFromR0 3 (by decide) (code 1 (by decide)) g t pt trivial rt
    refine ⟨j,u,by omega,by omega,pu,?_,ru⟩
    rw [eu,et]
    simp [VmState.setReg,id,gl_add_ofNat_eq]
  · rw [ite_eq_right more]
    exact ⟨f,s,le_rfl,le_rfl,hp,⟨rfl,rfl,fun h => (more h).elim⟩,run⟩

private def values (m : Mem) (base idx : Nat) :=
  ((val m base idx).val,(val m base (idx+1)).val)

private theorem exec_pair (span : base+(16*b+2*p+1)/5 < Goldilocks.order)
    (ord : pid < Goldilocks.order) (code : CodeAt prog pc (pair b p)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+(pair b p).length)
      (fun s => s.mem Ram.CH_TMP0 = cell base ∧ s.r3 = Goldilocks.ofNat pid ∧
        cache s base (16*b+2*p) p)
      (fun s u => u.mem = s.mem ∧ (p < 7 → u.r3 = Goldilocks.ofNat (pid+1)) ∧
        u.e = readAt s.mem base (16*b+2*p+1) ∧
        tape.packTable pid = values s.mem base (16*b+2*p)) := by
  unfold pair at code ⊢
  dsimp only at code ⊢
  let i := 16*b+2*p
  obtain ⟨load,c1⟩ := codeAt_split code (n := (first i p).length) rfl
  obtain ⟨read,c2⟩ := codeAt_split c1 (n := (if i%5 = 4 then cross i else normal i).length) rfl
  obtain ⟨put,next⟩ := codeAt_split c2 (n := 2) rfl
  intro f s hp ⟨addr,id,cacheIn⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨mt,et,r3⟩,rt⟩ :=
    exec_first (idx := i) (p := p) (base := base) (by unfold i; omega)
      (by unfold i; omega) load f s hp ⟨addr,cacheIn⟩ run
  obtain ⟨j,u,hj,hu,pu,⟨mu,left,right,uid,e⟩,ru⟩ :=
    exec_data span read g t pt ⟨by rw [mt]; exact et,mt ▸ addr⟩ rt
  obtain ⟨k,w,hk,hw,pw,⟨mw,tag,_,ew,pack⟩,rw'⟩ :=
    exec_put ord put j u pu (uid.trans (r3.trans id)) ru
  obtain ⟨l,x,hl,hx,px,⟨mx,ex,inc⟩,rx⟩ :=
    exec_next (pid := pid) next k w pw tag rw'
  rw [left,right,mt] at pack
  rw [mt] at e
  refine ⟨l,x,by omega,by omega,?_,⟨mx.trans (mw.trans (mu.trans mt)),inc,ex.trans (ew.trans e),pack⟩,rx⟩
  rw [List.length_append,List.length_append,List.length_append]
  have step : (if p < 7 then [insAddi 1,insMovFromR0 3] else []).length =
      (if p < 7 then 2 else 0) := by split <;> rfl
  rw [step,show [insMovToR0 3,insB2FeedValPair].length = 2 from rfl]
  simpa only [i,Nat.add_assoc] using px

private theorem exec_pairs (n : Nat) (lim : n ≤ 8) (blockLt : b < 5)
    (span : base+16 < Goldilocks.order) (ord : 8*h+8 < Goldilocks.order)
    (code : CodeAt prog pc (feed b n)) :
    ExecLeadsS prog pubIo memSize tape pc (pc+(feed b n).length)
      (fun s => s.mem Ram.CH_TMP0 = cell base ∧ s.r1 = Goldilocks.ofNat 0 ∧
        s.r3 = Goldilocks.ofNat (8*h))
      (fun s u => u.mem = s.mem ∧
        (n < 8 → u.r3 = Goldilocks.ofNat (8*h+n)) ∧ cache u base (16*b+2*n) n ∧
        ∀ p < n, tape.packTable (8*h+p) = values s.mem base (16*b+2*p)) := by
  induction n with
  | zero =>
    intro f s hp ⟨_,zero,id⟩ run
    exact ⟨f,s,le_rfl,le_rfl,hp,⟨rfl,fun _ => id,by simpa [cache] using zero,
      fun _ bad => False.elim (Nat.not_lt_zero _ bad)⟩,run⟩
  | succ n ih =>
    rw [feed] at code ⊢
    intro f s hp input run
    obtain ⟨g,t,hg,ht,pt,⟨mt,id,current,earlier⟩,rt⟩ :=
      ih (by omega) (codeAt_append_left code) f s hp input run
    obtain ⟨j,u,hj,hu,pu,⟨mu,inc,eu,packed⟩,ru⟩ :=
      exec_pair (b := b) (p := n) (base := base) (pid := 8*h+n) (by omega) (by omega)
        (codeAt_append_right code) g t pt ⟨by rw [mt]; exact input.1,id (by omega),current⟩ rt
    rw [mt] at packed eu mu
    refine ⟨j,u,by omega,by omega,by rw [List.length_append,← Nat.add_assoc]; exact pu,
      ⟨mu,fun small => inc (by omega),?_,?_⟩,ru⟩
    · unfold cache
      rw [ite_eq_right (Nat.succ_ne_zero n),mu,show 16*b+2*(n+1)-1 = 16*b+2*n+1 by omega]
      exact eu
    · intro q hq
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with lt | rfl
      · exact earlier q lt
      · exact packed

private def fields (v : GoldilocksExt5) := [v.c0,v.c1,v.c2,v.c3,v.c4]

private theorem fields_length (xs : List GoldilocksExt5) :
    (xs.flatMap fields).length = 5 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,show (fields x).length = 5 from rfl]
    omega

private theorem bytes_length (xs : List Goldilocks) :
    (xs.flatMap Wire.encFelt).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
      show (Wire.encFelt x).length = 8 from rfl]
    omega

private theorem fields_get (xs : List GoldilocksExt5) (lt : idx < (xs.flatMap fields).length) :
    (xs.flatMap fields)[idx]'lt =
      ext5GetLimb (xs[idx/5]'(by rw [fields_length] at lt; omega)) (idx%5) := by
  induction xs generalizing idx with
  | nil => simp at lt
  | cons x xs ih =>
    by_cases lo : idx < 5
    · have alternatives : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 := by omega
      rcases alternatives with rfl|rfl|rfl|rfl|rfl <;> rfl
    · have prev : idx-5 < (xs.flatMap fields).length := by
        rw [List.flatMap_cons,List.length_append,show (fields x).length = 5 from rfl] at lt
        omega
      have le : (fields x).length ≤ idx := by change 5 ≤ idx; omega
      simp only [List.flatMap_cons,List.getElem_append_right le,show (fields x).length = 5 from rfl,
        ih prev,show idx/5 = (idx-5)/5+1 by omega, List.getElem_cons_succ,show (idx-5)%5 = idx%5 by omega]

private theorem read_word (pre : List UInt8) (x : Goldilocks) :
    word64 ⟨(pre ++ Wire.encFelt x).toArray⟩ pre.length = x.val := by
  have eq : (⟨(pre ++ Wire.encFelt x).toArray⟩ : ByteArray) =
      Goldilocks.pushBytes ⟨pre.toArray⟩ x := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    change (pre ++ Wire.encFelt x).toArray.toList =
      (pushWord64 ⟨pre.toArray⟩ x.val).data.toList
    rw [pushWord64_eq_append_encU64,List.toList_toArray]
    simp only [Wire.encFelt]
  rw [eq]
  have size : (⟨pre.toArray⟩ : ByteArray).size = pre.length := List.size_toArray
  simpa only [size] using word64_pushBytes_here ⟨pre.toArray⟩ x

private theorem read_words (bs : List UInt8) (xs : List Goldilocks) (lt : idx < xs.length) :
    word64 ⟨(bs ++ xs.flatMap Wire.encFelt).toArray⟩ (bs.length+8*idx) = (xs[idx]'lt).val := by
  let pre := bs ++ (xs.take idx).flatMap Wire.encFelt
  have size : pre.length = bs.length+8*idx := by
    unfold pre
    rw [List.length_append,bytes_length,List.length_take,Nat.min_eq_left lt.le]
  have split : bs ++ xs.flatMap Wire.encFelt =
      (pre ++ Wire.encFelt xs[idx]) ++ (xs.drop (idx+1)).flatMap Wire.encFelt := by
    have eq := congrArg (fun ys => List.flatMap Wire.encFelt ys) (List.take_append_drop (idx+1) xs)
    rw [List.take_succ_eq_append_getElem lt,List.flatMap_append,List.flatMap_append,
      List.flatMap_singleton] at eq
    unfold pre
    rw [← eq,List.append_assoc,List.append_assoc,List.append_assoc]
  rw [split,← size,word64_append_eq (by
    conv_rhs => rw [List.length_append]
    exact le_rfl),read_word]

/-- The byte prefix after feeding the first `n` blocks of the sixteen-cell input. -/
def sent (xs : List GoldilocksExt5) (n : Nat) :=
  ((xs.flatMap fields).take (16*n)).flatMap Wire.encFelt

/-- The exact sixteen words fed for block `b`. -/
def part (xs : List GoldilocksExt5) (b : Nat) :=
  (((xs.flatMap fields).drop (16*b)).take 16).flatMap Wire.encFelt

theorem part_length {xs : List GoldilocksExt5} (size : xs.length = 16) (lt : b < 5) :
    (part xs b).length = 128 := by
  rw [part,bytes_length,List.length_take,List.length_drop,fields_length,size]
  omega

theorem sent_length {xs : List GoldilocksExt5} (size : xs.length = 16) (le : b ≤ 5) :
    (sent xs b).length = 128*b := by
  rw [sent,bytes_length,List.length_take,fields_length,size]
  omega

theorem sent_succ (xs : List GoldilocksExt5) (n : Nat) :
    sent xs (n+1) = sent xs n ++ part xs n := by
  rw [sent,sent,part,Nat.mul_succ,List.take_add,List.flatMap_append]

theorem sent_all {xs : List GoldilocksExt5} (size : xs.length = 16) :
    sent xs 5 = xs.flatMap ExtSlow.bytes := by
  rw [sent,List.take_of_length_le (by rw [fields_length,size])]
  rw [List.flatMap_assoc]; rfl

variable {xs : List GoldilocksExt5} {bs : List UInt8}

/-- The two values of each fed pair are the corresponding consecutive
little-endian words in the exact block that extends the byte stream. -/
private theorem packed_word {m : Mem} (size : xs.length = 16) (blockLt : b < 5)
    (data : ∀ i (hi : i < xs.length), m (base+i) = xs[i]'hi)
    (w : Nat) (lt : w < 16) :
    blockWord (bytesBlock ⟨(bs ++ part xs b).toArray⟩ bs.length) w =
      (val m base (16*b+w)).val := by
  have room : w < (((xs.flatMap fields).drop (16*b)).take 16).length := by
    rw [List.length_take,List.length_drop,fields_length,size]
    omega
  have bound : 16*b+w < (xs.flatMap fields).length := by rw [fields_length,size]; omega
  rw [blockWord_bytesBlock _ _ _ lt,part,read_words _ _ room,List.getElem_take,List.getElem_drop,
    fields_get _ bound]
  unfold val readAt
  rw [data _ (by rw [size]; omega)]

theorem exec_feed (bs : List UInt8) (size : xs.length = 16) (blockLt : b < 5)
    (span : base+16 < Goldilocks.order) (ord : 8*h+8 < Goldilocks.order)
    (code : CodeAt prog pc (feed b 8)) :
    ExecLeadsS prog pubIo memSize tape pc (pc+(feed b 8).length)
      (fun s => s.mem Ram.CH_TMP0 = cell base ∧ s.r1 = Goldilocks.ofNat 0 ∧
        s.r3 = Goldilocks.ofNat (8*h) ∧
        ∀ i (hi : i < xs.length), s.mem (base+i) = xs[i]'hi)
      (fun s u => u.mem = s.mem ∧
        packTableBlock tape.packTable h = bytesBlock ⟨(bs ++ part xs b).toArray⟩ bs.length) := by
  intro f s hp ⟨addr,zero,id,data⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,_,_,pairs⟩,ru⟩ :=
    exec_pairs 8 le_rfl blockLt span ord code f s hp ⟨addr,zero,id⟩ run
  refine ⟨g,u,hg,hu,pu,⟨mu,packTableBlock_eq_of_pairs _ _ _ ?_⟩,ru⟩
  intro q lt
  rw [packed_word size blockLt data _ (by omega),packed_word size blockLt data _ (by omega),
      ← Nat.add_assoc (16*b) (2*q) 1]
  exact pairs q lt

private theorem guard_eq {rem : Nat} (small : rem < 2^32) :
    Goldilocks.ofNat 0 = Goldilocks.ofNat
      (((Goldilocks.ofNat rem).sub (Goldilocks.ofNat 17)).toNat / 2^32) ↔ 17 ≤ rem := by
  have remOrd := small.trans (show 2^32 < Goldilocks.order by decide)
  let x := (Goldilocks.ofNat rem).sub (Goldilocks.ofNat 17)
  have qOrd : x.toNat / 2^32 < Goldilocks.order := by
    have := gl_toNat_lt_order x
    omega
  have h : Goldilocks.ofNat 0 = Goldilocks.ofNat (x.toNat / 2^32) ↔ x.toNat / 2^32 = 0 := by
    constructor
    · intro eq
      have n := congrArg Goldilocks.toNat eq
      rw [gl_toNat_ofNat_of_lt (by decide),gl_toNat_ofNat_of_lt qOrd] at n
      exact n.symm
    · intro eq; rw [eq]
  rw [h]
  unfold x
  rw [gl_sub_div_two32_eq_zero_iff (by rw [gl_toNat_ofNat_of_lt remOrd]; exact small) (by decide),
    gl_toNat_ofNat_of_lt remOrd,gl_toNat_ofNat_of_lt (by decide)]

/-- The guard leaves the last 1–16 elements to the ordinary observer,
so a fully consumed bulk chunk is always non-final. -/
theorem exec_guard {rem : Nat} (small : rem < 2^32) (code : CodeAt prog 19101 test) :
    ExecLeadsP prog pubIo memSize tape 19101 (if rem < 17 then 19706 else 19108)
      (fun s => s.mem Ram.CH_TMP1 = cell rem)
      (fun s u => u.mem = s.mem ∧ (17 ≤ rem → u.r1 = Goldilocks.ofNat 0)) := by
  obtain ⟨clear,body⟩ := codeAt_split code (n := 2) rfl
  intro fuel s hp num run
  obtain ⟨f,t,hf,ht,pt,et,rt⟩ := exec_emitSetReg_ne0 (dst := 1) (val := 0)
    (by decide) (by decide) clear fuel s hp trivial run
  obtain ⟨g,u,hg,hu,pu,⟨_,eu⟩,ru⟩ := exec_loadMem (codeAt_head body) f t pt trivial rt
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_subi 17 (body 1 (by decide)) g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_splitU64_u32 (body 2 (by decide)) j v pv trivial rv
  obtain ⟨l,x,hl,hx,px,ex,rx⟩ := exec_moviNat 0 (body 3 (by decide)) k w pw trivial rw'
  have branch : x.r0 = x.getReg 1 ↔ 17 ≤ rem := by
    rw [ex,ew,ev,eu,et]
    simp only [VmState.getReg,VmState.setReg,zero_add_p (a := Ram.CH_TMP1) (by decide),num,
      cell,GoldilocksExt5.embed,guard_eq small]
  have mx : x.mem = s.mem := by rw [ex,ew,ev,eu,et]; rfl
  obtain ⟨r,y,hr,hy,ry,choice⟩ :=
    exec_bne_split (rs := 1) (target := 19706) (by decide) (by decide) (body 4 (by decide)) px rx
  rcases choice with ⟨ne,ey⟩ | ⟨eq,ey⟩
  · have lt := Nat.lt_of_not_ge (mt branch.mpr ne)
    rw [ite_eq_left lt]
    exact ⟨r,y,by omega,by omega,by rw [ey],⟨by rw [ey]; exact mx,by omega⟩,ry⟩
  · rw [ite_eq_right (Nat.not_lt.mpr (branch.mp eq))]
    refine ⟨r,y,by omega,by omega,by rw [ey],⟨by rw [ey]; exact mx,?_⟩,ry⟩
    intro _
    have read : x.r1 = x.r0 := eq.symm
    rw [ey]
    exact read.trans (by rw [ex])

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk.part_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms part_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk.sent_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sent_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk.sent_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sent_succ

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk.sent_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sent_all

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk.exec_feed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_feed

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk.exec_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_guard

end Cryptix.CertiWHIR.Exec.Hop3Rom.ExtBulk
