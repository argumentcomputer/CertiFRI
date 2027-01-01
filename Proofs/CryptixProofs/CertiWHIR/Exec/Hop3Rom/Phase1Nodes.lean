import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Entry
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ReadState

/-! # Hop 3 Phase 1 typed node decoder

The source dispatches tags 0 through 9, validates each arm and packs
the resulting five limbs into the node table. A stage-two column gets its
width check during the later lookup scan, after the lookup count is known.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (checkAt checkAt_iff)
open Entry (pcs)
open private Initialize.exec_set Initialize.exec_copy Initialize.exec_inc
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private ReadState.get_zero ReadState.put_zero ReadState.load
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ReadState
open private Entry.checked Entry.Checked
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Entry

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc ci i nodeCur ranked sp : Nat} {fri : FriParams} {h : P1CircHeaderRes}

namespace Nodes

private abbrev t := Hop3ProdRam.t
private abbrev Mem := Nat → GoldilocksExt5
private abbrev cell (n : Nat) := GoldilocksExt5.embed (Goldilocks.ofNat n)

private def guardCode := emitSetReg 1 0 ++ [insLoadMem StdRam.S8,insMovFromR0 2,
  insLoadMem (t 12),insBeq 2 2359]

private def prefixCode :=
  [insMovFromR0 2,insLoadMem StdRam.S9,insSubR 2,insBeq 1 1808,
   insSplitU64 splitModeU32,insMoviNat 0,insBne 1 1808,insMoviNat 1,insExt5FromR0,
   insStoreMem (t 13),insJmp 1813] ++
  (emitSetReg 1 0 ++ [insMoviNat 0,insExt5FromR0,insStoreMem (t 13)])

private def tagCode :=
  [insMoviNat 0,insExt5FromR0,insStoreMem (t 15),insStoreMem (t 16),insStoreMem (t 17),
   insStoreMem (t 18),insStoreMem (t 19),insReadWitScalar,insExt5FromR0,insStoreMem (t 14)]

private def casesCode := [insBeq 1 1844,insMovFromR0 2,
  insMoviNat 1,insBeq 2 1892,insMoviNat 2,insBeq 2 2006,
  insMoviNat 3,insBeq 2 2034,insMoviNat 4,insBeq 2 2034,
  insMoviNat 5,insBeq 2 2047,insMoviNat 6,insBeq 2 2054,
  insMoviNat 7,insBeq 2 2054,insMoviNat 8,insBeq 2 2176,
  insMoviNat 9,insBeq 2 2277,insJmp pcs.failPc]

private def scalar (dst : Nat) := [insReadWitScalar] ++ emitStoreR0Abs dst
private def copy (a b : Nat) := emitLoadAbs a ++ emitStoreR0Abs b
private def set (v dst : Nat) := [insMoviNat v] ++ emitStoreR0Abs dst
private def finish := [insJmp 2317]

private def constantCode := emitAssertLtImm pcs.assertU32LtPc (t 2) Hop3ProdRam.maxConsts ++
  (scalar StdRam.S0 ++ (emitStoreR0IdxFrom Hop3ProdRam.constPool (t 2) StdRam.S0 ++
    (copy (t 2) (t 15) ++ ([insAddi 1] ++ (emitStoreR0Abs (t 2) ++ finish)))))

private def nextCode := emitBeqImm 0 1913 ++ (emitBeqImm 1 1913 ++ [insJmp pcs.failPc])

private def sourceCode := emitLoadAbs (t 15) ++ (emitBeqImm 0 1941 ++
  (emitBeqImm 1 1970 ++ (emitBeqImm 2 1999 ++ [insJmp pcs.failPc])))

private def widthCode (field : Nat) :=
  emitLoadCm Hop3ProdRam.circMeta (t 0) field ++ (emitStoreR0Abs StdRam.S0 ++
    (emitAssertLtAddr pcs.assertU32LtPc (t 17) StdRam.S0 ++ finish))

private def noPrefix := emitLoadAbs (t 13) ++ emitBneImmFail 0 pcs.failPc

private def varCode := scalar (t 15) ++ (scalar (t 16) ++ (nextCode ++ (scalar (t 17) ++
  (set 1 (t 18) ++ (sourceCode ++ (widthCode CmOff.PREP_W ++ (widthCode CmOff.MAIN_W ++
    (noPrefix ++ finish))))))))

private def publicCode := noPrefix ++ (scalar (t 15) ++
  (emitAssertLtImm pcs.assertU32LtPc (t 15) 20 ++ finish))

private def edgeCode := noPrefix ++ (set 1 (t 18) ++ finish)
private def transCode := noPrefix ++ finish

private def operand (slot : Nat) := scalar (t slot) ++
  emitAssertLtAddr pcs.assertU32LtPc (t slot) (t 12)

private def degree (slot : Nat) := emitLoadAbs (t 1) ++ ([insMovFromR0 2] ++
  (emitLoadAbs (t slot) ++ [insAddR 2,insAddi Hop3ProdRam.nodeMeta,insMovFromR0 1,
    insLoadMem 0,insExt5GetLimb 4]))

private def saveDegree (slot dst : Nat) := degree slot ++ emitStoreR0Abs dst

private def binary := operand 15 ++ (operand 16 ++ saveDegree 15 StdRam.S0)

private def larger := copy StdRam.S0 Ram.ARG0 ++ (copy StdRam.S1 Ram.ARG1 ++
  ([insJal pcs.u32LtBoolPc] ++ (emitLoadAbs Ram.RET0 ++ (emitBeqImm 0 2167 ++
    ((copy StdRam.S1 (t 18) ++ finish) ++ (copy StdRam.S0 (t 18) ++ finish))))))

private def addCode := binary ++ (saveDegree 16 StdRam.S1 ++ larger)

private def mulCode := binary ++ (degree 16 ++ ([insMovFromR0 2] ++
  (emitLoadAbs StdRam.S0 ++ ([insAddR 2] ++ (emitStoreR0Abs (t 18) ++
    (emitAssertLtImm pcs.assertU32LtPc (t 18) 1024 ++ finish))))))

private def negCode := operand 15 ++ saveDegree 15 (t 18)

private def packLimb (slot : Nat) := [insLoadMem (t slot),insMovFromR0 2,insLoadMem StdRam.S0,
  insMovToR0 2,insExt5MulXAddR0,insStoreMem StdRam.S0]

private def packCode := (emitSetReg 1 0 ++
  [insLoadMem (t 18),insExt5FromR0,insStoreMem StdRam.S0]) ++
    (packLimb 17 ++ (packLimb 16 ++ (packLimb 15 ++ packLimb 14)))

private def storeCode :=
  [insLoadMem (t 12),insMovFromR0 2,insAddi 1,insExt5FromR0,insStoreMem (t 12),
   insLoadMem (t 1),insAddR 2,insMovFromR0 2,insLoadMem StdRam.S0,insMovToR0 2,
   insMovFromR0 1,insStoreMem Hop3ProdRam.nodeMeta,insJmp 1791]

def main := guardCode ++ (prefixCode ++ (tagCode ++ (casesCode ++
  (constantCode ++ (varCode ++ (publicCode ++ (edgeCode ++ (transCode ++
    (addCode ++ (mulCode ++ (negCode ++ (packCode ++ storeCode))))))))))))

theorem main_length : main.length = 568 := by rfl

end Nodes

def ProductionRom.checkNodes (prog : Array VmInstr) : Bool :=
  ProductionRom.checkEntry prog && checkAt prog 1791 Nodes.main

namespace Nodes

private structure Checked (prog : Array VmInstr) : Prop where
  sub : Hop3Phase1ParseSubsCode prog pcs
  guardAt : CodeAt prog 1791 guardCode
  prefixAt : CodeAt prog 1797 prefixCode
  tagAt : CodeAt prog 1813 tagCode
  casesAt : CodeAt prog 1823 casesCode
  constantAt : CodeAt prog 1844 constantCode
  varAt : CodeAt prog 1892 varCode
  publicAt : CodeAt prog 2006 publicCode
  edgeAt : CodeAt prog 2034 edgeCode
  transAt : CodeAt prog 2047 transCode
  addAt : CodeAt prog 2054 addCode
  mulAt : CodeAt prog 2176 mulCode
  negAt : CodeAt prog 2277 negCode
  packAt : CodeAt prog 2317 packCode
  storeAt : CodeAt prog 2346 storeCode

private theorem checked (ok : ProductionRom.checkNodes prog = true) : Checked prog := by
  obtain ⟨prev,rom⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sub,_,_,_,_,_⟩ := Entry.checked prev
  have c0 := checkAt_iff.mp rom
  obtain ⟨a0,c1⟩ := codeAt_split c0 (n := 6) rfl
  obtain ⟨a1,c2⟩ := codeAt_split c1 (n := 16) rfl
  obtain ⟨a2,c3⟩ := codeAt_split c2 (n := 10) rfl
  obtain ⟨a3,c4⟩ := codeAt_split c3 (n := 21) rfl
  obtain ⟨a4,c5⟩ := codeAt_split c4 (n := 48) rfl
  obtain ⟨a5,c6⟩ := codeAt_split c5 (n := 114) rfl
  obtain ⟨a6,c7⟩ := codeAt_split c6 (n := 28) rfl
  obtain ⟨a7,c8⟩ := codeAt_split c7 (n := 13) rfl
  obtain ⟨a8,c9⟩ := codeAt_split c8 (n := 7) rfl
  obtain ⟨a9,c10⟩ := codeAt_split c9 (n := 122) rfl
  obtain ⟨a10,c11⟩ := codeAt_split c10 (n := 101) rfl
  obtain ⟨a11,c12⟩ := codeAt_split c11 (n := 40) rfl
  obtain ⟨a12,a13⟩ := codeAt_split c12 (n := 29) rfl
  exact ⟨sub,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩

end Nodes

namespace Nodes

/-- The node currently staged in the five argument slots. -/
def packed (m : Nat → GoldilocksExt5) : GoldilocksExt5 :=
  ⟨(m (t 14)).c0,(m (t 15)).c0,(m (t 16)).c0,(m (t 17)).c0,(m (t 18)).c0⟩

/-- Stage-two columns carry their unreduced canonical column number until
the subsequent scan can compare it to the computed lookup width. -/
def Decoded (m : Nat → GoldilocksExt5) (v : GoldilocksExt5) (nd : Node Goldilocks)
    (deg : Nat) : Prop :=
  NodeCellOk m v nd deg ∨
    ∃ next col, nd = .var ⟨.stage2,next,col⟩ ∧ col < Goldilocks.order ∧
      v = ⟨Goldilocks.ofNat 1,Goldilocks.ofNat 2,
        Goldilocks.ofNat (if next then 1 else 0),Goldilocks.ofNat col,Goldilocks.ofNat 1⟩ ∧
      deg = 1

/-- This is precisely the additional column check required for a deferred
variable. Other nodes already meet the final RAM invariant. -/
theorem decoded_checked {m : Nat → GoldilocksExt5} {v : GoldilocksExt5}
    {nd : Node Goldilocks} {deg width : Nat} (raw : Decoded m v nd deg)
    (limit : width ≤ Hop3ProdRam.maxWidth)
    (scan : v.c0 = Goldilocks.ofNat 1 → v.c1 = Goldilocks.ofNat 2 → v.c3.toNat < width) :
    NodeCellOk m v nd deg := by
  rcases raw with ready | ⟨next,col,rfl,small,rfl,rfl⟩
  · exact ready
  · have idx : (Goldilocks.ofNat col).toNat < width := scan rfl rfl
    rw [gl_toNat_ofNat_of_lt small] at idx
    exact ⟨rfl,by decide,rfl,rfl,rfl,rfl,idx.trans_le limit⟩

private def regular (a : Nat) : Prop :=
  (a = Ram.B2_NEXT_H ∨ a = Ram.CONST_ONE) ∨ a = Ram.SP ∨ a = StdRam.S8 ∨ a = StdRam.S9 ∨ StdRam.APP_BASE ≤ a

/-- Persistent RAM outside the argument staging area. -/
def frame (a : Nat) : Prop :=
  regular a ∧ ¬ (Hop3ProdRam.tBase+13 ≤ a ∧ a < Hop3ProdRam.tBase+20)

private theorem regular_neq {a : Nat} (ha : regular a) :
    a ≠ StdRam.S0 ∧ a ≠ StdRam.S1 ∧ a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1 ∧ a ≠ Ram.RET0 := by
  unfold regular Ram.B2_NEXT_H Ram.CONST_ONE Ram.SP StdRam.S8 StdRam.S9 StdRam.APP_BASE at ha
  unfold StdRam.S0 StdRam.S1 Ram.ARG0 Ram.ARG1 Ram.RET0
  omega

private theorem outside_tmp {a j : Nat} (ha : frame a) (lo : 13 ≤ j) (hi : j < 20) :
    a ≠ t j := by
  unfold frame at ha
  unfold t Hop3ProdRam.t
  omega

private theorem exec_scalar {dst : Nat} (small : dst < Goldilocks.order)
    (code : CodeAt prog pc (scalar dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+6) (fun _ => True)
      (fun s u => ∃ x : Goldilocks, u.r0 = x ∧ u.mem = memWrite s.mem dst (GoldilocksExt5.embed x)) := by
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,⟨v,eu⟩,ru⟩ :=
    exec_readWitScalar_ex_p1 (codeAt_head code) f s hp trivial run
  obtain ⟨j,z,hj,hz,pz,ez,rz⟩ :=
    exec_emitStoreR0Abs small (codeAt_append_right code) g u pu trivial ru
  exact ⟨j,z,hj.trans hg,hu.trans hz,pz,⟨v,by rw [ez,eu],by rw [ez,eu]⟩,rz⟩

private theorem exec_bit (rom : Checked prog) (code : CodeAt prog 1904 nextCode) :
    ExecLeadsP prog pubIo memSize tape 1904 1913 (fun _ => True)
      (fun s u => u.mem = s.mem ∧ ∃ next : Bool, s.r0 = Goldilocks.ofNat (if next then 1 else 0)) := by
  obtain ⟨zero,tail⟩ := codeAt_split code (n := 4) rfl
  obtain ⟨one,fail⟩ := codeAt_split tail (n := 4) rfl
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,ru,jump⟩ := exec_emitBeqImm_split (by decide) zero hp run
  rcases jump with ⟨eq,eu⟩ | ⟨_,eu⟩
  · exact ⟨g,u,hg,hu,by rw [eu],⟨by rw [eu],false,eq⟩,ru⟩
  · obtain ⟨j,v,hj,hv,rv,test⟩ := exec_emitBeqImm_split (by decide) one (by rw [eu]) ru
    rcases test with ⟨eq,ev⟩ | ⟨_,ev⟩
    · exact ⟨j,v,hj.trans hg,hu.trans hv,by rw [ev],⟨by rw [ev,eu],true,by rw [eu] at eq; exact eq⟩,rv⟩
    · obtain ⟨_,_,_,_,pz,_,rz⟩ :=
        exec_jmp rom.sub.failTrap.lt_order (codeAt_head fail) j v (by rw [ev]) trivial rv
      exact False.elim (rom.sub.failTrap.never_accepts pz rz)

private def varWrites (m : Mem) (src : Goldilocks) (next : Bool) (col : Goldilocks) :=
  memWrite (memWrite (memWrite (memWrite m (t 15) (GoldilocksExt5.embed src))
    (t 16) (cell (if next then 1 else 0))) (t 17) (GoldilocksExt5.embed col)) (t 18) (cell 1)

private theorem exec_var_reads (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 1892 1925 (fun _ => True)
      (fun s u => ∃ src next col, u.mem = varWrites s.mem src next col) := by
  obtain ⟨source,c1⟩ := codeAt_split rom.varAt (n := 6) rfl
  obtain ⟨next,c2⟩ := codeAt_split c1 (n := 6) rfl
  obtain ⟨test,c3⟩ := codeAt_split c2 (n := 9) rfl
  obtain ⟨column,c4⟩ := codeAt_split c3 (n := 6) rfl
  obtain ⟨set,_⟩ := codeAt_split c4 (n := 6) rfl
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,⟨src,_,mu⟩,ru⟩ := exec_scalar (by decide) source f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨b,val,mv⟩,rv⟩ := exec_scalar (by decide) next g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,⟨mw,bit,enc⟩,rw'⟩ := exec_bit rom test j v pv trivial rv
  obtain ⟨l,z,hl,hz,pz,⟨col,_,mz⟩,rz⟩ := exec_scalar (by decide) column k w pw trivial rw'
  obtain ⟨r,q,hr,hq,pq,⟨mq,_⟩,rq⟩ := Initialize.exec_set (v := 1) (a := t 18)
    (by decide) set l z pz trivial rz
  rw [val] at enc
  exact ⟨r,q,by omega,by omega,pq,⟨src,bit,col,by rw [mq,mz,mw,mv,enc,mu]; rfl⟩,rq⟩

end Nodes

namespace Nodes

private def sourcePC (v : Goldilocks) :=
  if v = Goldilocks.ofNat 0 then 1941 else if v = Goldilocks.ofNat 1 then 1970 else 1999

private theorem exec_source {src : Goldilocks} (rom : Checked prog)
    (code : CodeAt prog 1925 sourceCode) :
    ExecLeadsP prog pubIo memSize tape 1925 (sourcePC src)
      (fun s => (s.mem (t 15)).c0 = src)
      (fun s u => u.mem = s.mem ∧
        (src = Goldilocks.ofNat 0 ∨ src = Goldilocks.ofNat 1 ∨ src = Goldilocks.ofNat 2)) := by
  obtain ⟨read,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨b0,c2⟩ := codeAt_split c1 (n := 4) rfl
  obtain ⟨b1,c3⟩ := codeAt_split c2 (n := 4) rfl
  obtain ⟨b2,fail⟩ := codeAt_split c3 (n := 4) rfl
  intro f s hp srcEq run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitLoadAbs (by decide) read f s hp trivial run
  obtain ⟨j,v,hj,hv,rv,go0⟩ := exec_emitBeqImm_split (by decide) b0 pu ru
  have vu : u.r0 = src := by rw [eu]; exact srcEq
  rcases go0 with ⟨eq,ev⟩ | ⟨ne,ev⟩
  · have hit := vu.symm.trans eq
    exact ⟨j,v,by omega,by omega,by rw [sourcePC,ite_eq_left hit,ev],
      ⟨by rw [ev,eu],.inl hit⟩,rv⟩
  rw [vu] at ne
  obtain ⟨k,w,hk,hw,rw',go1⟩ := exec_emitBeqImm_split (by decide) b1 (by rw [ev]) rv
  have vv : v.r0 = src := by rw [ev]; exact vu
  rcases go1 with ⟨eq,ew⟩ | ⟨ne1,ew⟩
  · have hit := vv.symm.trans eq
    exact ⟨k,w,by omega,by omega,by rw [sourcePC,ite_eq_right ne,ite_eq_left hit,ew],
      ⟨by rw [ew,ev,eu],.inr (.inl hit)⟩,rw'⟩
  rw [vv] at ne1
  obtain ⟨r,z,hr,hz,rz,go2⟩ := exec_emitBeqImm_split (by decide) b2 (by rw [ew]) rw'
  rcases go2 with ⟨eq,ez⟩ | ⟨_,ez⟩
  · have hit : src = Goldilocks.ofNat 2 := by rw [ew] at eq; exact vv.symm.trans eq
    exact ⟨r,z,by omega,by omega,by rw [sourcePC,ite_eq_right ne,ite_eq_right ne1,ez],
      ⟨by rw [ez,ew,ev,eu],.inr (.inr hit)⟩,rz⟩
  · obtain ⟨_,_,_,_,pq,_,rq⟩ :=
      exec_jmp rom.sub.failTrap.lt_order (codeAt_head fail) r z (by rw [ez]) trivial rz
    exact False.elim (rom.sub.failTrap.never_accepts pq rq)

private theorem exec_width {field width : Nat} {col : Goldilocks} (rom : Checked prog)
    (idx : ci < Hop3ProdRam.maxCirc) (off : field < 16)
    (ord : pc+28 < Goldilocks.order) (small : width ≤ Hop3ProdRam.maxWidth)
    (code : CodeAt prog pc (widthCode field)) :
    ExecLeadsP prog pubIo memSize tape pc 2317
      (fun s => s.mem (t 0) = cell ci ∧
        s.mem (Hop3ProdRam.circMeta+16*ci+field) = cell width ∧
        (s.mem (t 17)).c0 = col)
      (fun s u => col.toNat < width ∧ MemAgreeOn regular s.mem u.mem) := by
  obtain ⟨rd,c1⟩ := codeAt_split code (n := 6) rfl
  obtain ⟨st,c2⟩ := codeAt_split c1 (n := 5) rfl
  obtain ⟨test,jump⟩ := codeAt_split c2 (n := 17) rfl
  intro f s hp ⟨index,stored,column⟩ run
  have addr : 16*(s.mem (t 0)).c0.toNat + (Hop3ProdRam.circMeta+field) =
      Hop3ProdRam.circMeta+16*ci+field := by
    rw [index]
    change 16*(Goldilocks.ofNat ci).toNat + _ = _
    rw [gl_toNat_ofNat_of_lt (idx.trans (by decide))]
    omega
  obtain ⟨g,u,hg,hu,pu,⟨_,_,read,mu,_⟩,ru⟩ :=
    exec_emitLoadCm (by decide) rd f s hp
      (by dsimp only; rw [addr]; unfold Hop3ProdRam.maxCirc at idx
          unfold Hop3ProdRam.circMeta Goldilocks.order; omega) run
  rw [addr,stored] at read
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_emitStoreR0Abs (by decide) st g u pu trivial ru
  have mv : v.mem = memWrite s.mem StdRam.S0 (cell width) := by rw [ev,mu,read]; rfl
  obtain ⟨k,w,hk,hw,pw,⟨lt,_,keep⟩,rw'⟩ :=
    exec_emitAssertLtAddr rom.sub.failTrap rom.sub.assertOrd ord (by decide) (by decide)
      (by decide) rom.sub.cAssertU32Lt test j v pv trivial rv
  rw [mv,memWrite_ne (by decide),column,memWrite_same] at lt
  change col.toNat < (Goldilocks.ofNat width).toNat at lt
  rw [gl_toNat_ofNat_of_lt (small.trans_lt (by decide))] at lt
  obtain ⟨l,z,hl,hz,pz,ez,rz⟩ :=
    exec_jmp (target := 2317) (by decide) (codeAt_head jump) k w pw trivial rw'
  refine ⟨l,z,by omega,by omega,pz,⟨lt,?_⟩,rz⟩
  intro a ha
  obtain ⟨s0,_,a0,a1,_⟩ := regular_neq ha
  have mz : z.mem = w.mem := by rw [ez]
  rw [mz,keep _ ⟨a0,a1⟩,mv,memWrite_ne s0]

private theorem exec_not_prefix (rom : Checked prog) (code : CodeAt prog pc noPrefix) :
    ExecLeadsP prog pubIo memSize tape pc (pc+6) (fun _ => True)
      (fun s u => (s.mem (t 13)).c0 = Goldilocks.ofNat 0 ∧ u.mem = s.mem) := by
  obtain ⟨read,test⟩ := codeAt_split code (n := 3) rfl
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitLoadAbs (by decide) read f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨zero,ev⟩,rv⟩ :=
    exec_emitBneImmFail rom.sub.failTrap test g u pu trivial ru
  rw [eu] at zero
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨zero,by rw [ev,eu]⟩,rv⟩

private def sourceValid (h : P1CircHeaderRes) (prefixFlag : Goldilocks) (col : Nat) : Source → Prop
  | .preprocessed => col < h.prepW
  | .main => col < h.mainW
  | .stage2 => prefixFlag = Goldilocks.ofNat 0

private theorem exec_choose {src col : Goldilocks} (rom : Checked prog)
    (idx : ci < Hop3ProdRam.maxCirc) (prep : h.prepW ≤ Hop3ProdRam.maxWidth)
    (main : h.mainW ≤ Hop3ProdRam.maxWidth) :
    ExecLeadsP prog pubIo memSize tape 1925 2317
      (fun s => s.mem (t 0) = cell ci ∧
        s.mem (Hop3ProdRam.circMeta+16*ci+CmOff.PREP_W) = cell h.prepW ∧
        s.mem (Hop3ProdRam.circMeta+16*ci+CmOff.MAIN_W) = cell h.mainW ∧
        (s.mem (t 15)).c0 = src ∧ (s.mem (t 17)).c0 = col)
      (fun s u => (∃ source, src = Goldilocks.ofNat (v7SourceCode source) ∧
        sourceValid h (s.mem (t 13)).c0 col.toNat source) ∧ MemAgreeOn regular s.mem u.mem) := by
  have tail := codeAt_append_right (codeAt_append_right (codeAt_append_right
    (codeAt_append_right (codeAt_append_right rom.varAt))))
  obtain ⟨branch,c1⟩ := codeAt_split tail (n := 16) rfl
  obtain ⟨pre,c2⟩ := codeAt_split c1 (n := 29) rfl
  obtain ⟨mn,c3⟩ := codeAt_split c2 (n := 29) rfl
  obtain ⟨test,jump⟩ := codeAt_split c3 (n := 6) rfl
  intro f s hp ⟨index,pw,mw,source,column⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,choices⟩,ru⟩ :=
    exec_source (src := src) rom branch f s hp source run
  rcases choices with rfl|rfl|rfl
  · obtain ⟨j,v,hj,hv,pv,⟨bound,app⟩,rv⟩ :=
      exec_width (pc := 1941) (col := col) rom idx (by decide) (by decide) prep pre g u
        (by rw [show sourcePC (Goldilocks.ofNat 0) = 1941 by decide] at pu; exact pu)
        (by dsimp only; rw [mu]; exact ⟨index,pw,column⟩) ru
    rw [mu] at app
    exact ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨⟨.preprocessed,rfl,bound⟩,app⟩,rv⟩
  · obtain ⟨j,v,hj,hv,pv,⟨bound,app⟩,rv⟩ :=
      exec_width (pc := 1970) (col := col) rom idx (by decide) (by decide) main mn g u
        (by rw [show sourcePC (Goldilocks.ofNat 1) = 1970 by decide] at pu; exact pu)
        (by dsimp only; rw [mu]; exact ⟨index,mw,column⟩) ru
    rw [mu] at app
    exact ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨⟨.main,rfl,bound⟩,app⟩,rv⟩
  · obtain ⟨j,v,hj,hv,pv,⟨zero,mv⟩,rv⟩ :=
      exec_not_prefix (pc := 1999) rom test g u
        (by rw [show sourcePC (Goldilocks.ofNat 2) = 1999 by decide] at pu; exact pu) trivial ru
    obtain ⟨k,w,hk,hw,pw',ew,rw'⟩ :=
      exec_jmp (target := 2317) (by decide) (codeAt_head jump) j v pv trivial rv
    rw [mu] at zero
    exact ⟨k,w,by omega,by omega,pw',⟨⟨.stage2,rfl,zero⟩,
      fun a _ => by rw [ew]; exact congrFun (mv.trans mu) a⟩,rw'⟩

end Nodes

namespace Nodes

/-- The live columns of the circuit before lookup widths have been computed. -/
structure Widths (m : Nat → GoldilocksExt5) (ci : Nat) (h : P1CircHeaderRes) : Prop where
  index : ci < Hop3ProdRam.maxCirc
  prep_le : h.prepW ≤ Hop3ProdRam.maxWidth
  main_le : h.mainW ≤ Hop3ProdRam.maxWidth
  mem_ci : m (t 0) = cell ci
  prep : m (Hop3ProdRam.circMeta+16*ci+CmOff.PREP_W) = cell h.prepW
  main : m (Hop3ProdRam.circMeta+16*ci+CmOff.MAIN_W) = cell h.mainW

private theorem var_keep {m : Mem} {source col : Goldilocks} {next : Bool} {a : Nat}
    (ha : ¬ (t 15 ≤ a ∧ a ≤ t 18)) : varWrites m source next col a = m a := by
  unfold t Hop3ProdRam.t at ha
  rw [varWrites,memWrite_ne (by unfold t Hop3ProdRam.t; omega),
    memWrite_ne (by unfold t Hop3ProdRam.t; omega),memWrite_ne (by unfold t Hop3ProdRam.t; omega),
    memWrite_ne (by unfold t Hop3ProdRam.t; omega)]

private theorem packed_var {m u : Mem} {src : Source} {col : Goldilocks} {next : Bool}
    (tag : m (t 14) = cell 1)
    (keep : MemAgreeOn regular (varWrites m (Goldilocks.ofNat (v7SourceCode src)) next col) u) :
    packed u = ⟨Goldilocks.ofNat 1,Goldilocks.ofNat (v7SourceCode src),
      Goldilocks.ofNat (if next then 1 else 0),col,Goldilocks.ofNat 1⟩ := by
  unfold packed
  rw [keep _ (.inr (.inr (.inr (.inr (by decide))))),var_keep (by decide),tag,
    keep _ (.inr (.inr (.inr (.inr (by decide))))),
    keep _ (.inr (.inr (.inr (.inr (by decide))))),
    keep _ (.inr (.inr (.inr (.inr (by decide))))),
    keep _ (.inr (.inr (.inr (.inr (by decide)))))]
  simp only [varWrites,memWrite_same,memWrite_ne (show t 15 ≠ t 18 by decide),
    memWrite_ne (show t 15 ≠ t 17 by decide),memWrite_ne (show t 15 ≠ t 16 by decide),
    memWrite_ne (show t 16 ≠ t 18 by decide),memWrite_ne (show t 16 ≠ t 17 by decide),
    memWrite_ne (show t 17 ≠ t 18 by decide)]
  rfl

/-- The exact validated source and next-row bit. Stage-two variables are
forbidden in the prefix and their column check is deferred. -/
def VariableValid (h : P1CircHeaderRes) (flag : Goldilocks) (col : ColRef) : Prop :=
  sourceValid h flag col.index col.source

private theorem exec_var (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 1892 2317
      (fun s => Widths s.mem ci h ∧ s.mem (t 14) = cell 1)
      (fun s u => (∃ col, VariableValid h (s.mem (t 13)).c0 col ∧
        Decoded u.mem (packed u.mem) (.var col) 1) ∧ MemAgreeOn frame s.mem u.mem) := by
  intro f s hp ⟨width,tag⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨src,next,col,mu⟩,ru⟩ := exec_var_reads rom f s hp trivial run
  have cm (off : Nat) : u.mem (Hop3ProdRam.circMeta+16*ci+off) =
      s.mem (Hop3ProdRam.circMeta+16*ci+off) := by
    rw [mu,var_keep (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.circMeta; omega)]
  obtain ⟨j,v,hj,hv,pv,⟨⟨source,eq,valid⟩,app⟩,rv⟩ :=
    exec_choose (h := h) (src := src) (col := col) rom width.index width.prep_le width.main_le
      g u pu ⟨by rw [mu,var_keep (by decide),width.mem_ci],(cm _).trans width.prep,
        (cm _).trans width.main,by
          rw [mu,varWrites,memWrite_ne (by decide),memWrite_ne (by decide),
            memWrite_ne (by decide),memWrite_same]; rfl,
        by rw [mu,varWrites,memWrite_ne (by decide),memWrite_same]; rfl⟩ ru
  rw [mu,var_keep (by decide)] at valid
  rw [eq] at mu
  rw [mu] at app
  refine ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨⟨⟨source,next,col.toNat⟩,valid,?_⟩,?_⟩,rv⟩
  · rw [packed_var tag app]
    cases source with
    | preprocessed =>
      exact .inl ⟨rfl,by decide,rfl,rfl,rfl,(gl_ofNat_toNat col).symm,
        Nat.lt_of_lt_of_le valid width.prep_le⟩
    | main =>
      exact .inl ⟨rfl,by decide,rfl,rfl,rfl,(gl_ofNat_toNat col).symm,
        Nat.lt_of_lt_of_le valid width.main_le⟩
    | stage2 =>
      exact .inr ⟨next,col.toNat,rfl,gl_toNat_lt_order col,by rw [gl_ofNat_toNat]; rfl,rfl⟩
  · intro a ha
    rw [app _ ha.1,var_keep (by unfold frame at ha; unfold t Hop3ProdRam.t; omega)]

end Nodes

namespace Nodes

variable {k : Nat}

private def prepend (v : Goldilocks) (y : GoldilocksExt5) : GoldilocksExt5 :=
  ⟨v,y.c0,y.c1,y.c2,y.c3⟩

private theorem start_pack (code : CodeAt prog pc (emitSetReg 1 0 ++
    [insLoadMem (t 18),insExt5FromR0,insStoreMem StdRam.S0])) :
    ExecLeadsP prog pubIo memSize tape pc (pc+5) (fun _ => True)
      (fun s u => u.r1 = Goldilocks.ofNat 0 ∧
        u.mem = memWrite s.mem StdRam.S0 (GoldilocksExt5.embed (s.mem (t 18)).c0)) := by
  obtain ⟨init,moves⟩ := codeAt_split code (n := 2) rfl
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_emitSetReg_ne0 (by decide) (by decide) init f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨mv,zv,_,val,_⟩,rv⟩ :=
    ReadState.get_zero (by decide) (codeAt_head moves) g u pu (by rw [eu]; rfl) ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_ext5FromR0 (moves 1 (by decide)) j v pv trivial rv
  obtain ⟨l,z,hl,hz,pz,⟨mz,zz⟩,rz⟩ :=
    ReadState.put_zero (a := StdRam.S0) (by decide) (moves 2 (by decide))
      k w pw (by rw [ew]; exact zv) rw'
  exact ⟨l,z,by omega,by omega,pz,⟨zz,by rw [mz,ew,mv,val,eu]; rfl⟩,rz⟩

private theorem pack_one (small : k < 18) (code : CodeAt prog pc (packLimb k)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+6)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ (s.mem StdRam.S0).c4 = Goldilocks.zero)
      (fun s u => u.r1 = Goldilocks.ofNat 0 ∧ u.mem = memWrite s.mem StdRam.S0
        (prepend (s.mem (t k)).c0 (s.mem StdRam.S0))) := by
  unfold packLimb at code
  intro f s hp ⟨zero,room⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,⟨m1,z1,_,a1,_⟩,r1⟩ :=
    ReadState.get_zero (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Goldilocks.order; omega)
      (codeAt_head code) f s hp zero run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ :=
    exec_movFromR0 2 (by decide) (code 1 (by simp)) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,⟨m3,z3,v3,_,a3⟩,r3⟩ :=
    ReadState.get_zero (a := StdRam.S0) (by decide) (code 2 (by simp)) f2 s2 p2
      (by rw [e2]; exact z1) r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ :=
    exec_movToR0 2 (by decide) (code 3 (by simp)) f3 s3 p3 trivial r3
  have m2 : s2.mem = s.mem := by rw [e2]; exact m1
  rw [m2] at v3 m3
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ :=
    exec_ext5MulXAddR0 (code 4 (by simp)) f4 s4 p4
      (by rw [e4,v3]; exact room) r4
  obtain ⟨g,u,hg,hu,pu,⟨mu,zu⟩,ru⟩ :=
    ReadState.put_zero (a := StdRam.S0) (by decide) (code 5 (by simp)) f5 s5 p5
      (by rw [e5,e4]; exact z3) r5
  refine ⟨g,u,by omega,by omega,pu,⟨zu,?_⟩,ru⟩
  simp only [mu,e5,e4,VmState.getReg,m3,v3,a3,e2,VmState.setReg,a1,prepend]

private theorem overwrite (m : Mem) (x y : GoldilocksExt5) :
    memWrite (memWrite m StdRam.S0 x) StdRam.S0 y = memWrite m StdRam.S0 y := by
  funext a
  by_cases eq : a = StdRam.S0
  · rw [eq,memWrite_same,memWrite_same]
  · rw [memWrite_ne eq,memWrite_ne eq,memWrite_ne eq]

private theorem pack_next {m : Mem} {y : GoldilocksExt5}
    (small : k < 18) (code : CodeAt prog pc (packLimb k))
    (room : y.c4 = Goldilocks.zero) :
    ExecLeadsP prog pubIo memSize tape pc (pc+6)
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem = memWrite m StdRam.S0 y)
      (fun _ u => u.r1 = Goldilocks.ofNat 0 ∧ u.mem = memWrite m StdRam.S0 (prepend (m (t k)).c0 y)) := by
  intro f s hp ⟨zero,mem⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨zu,mu⟩,ru⟩ := pack_one small code f s hp
    ⟨zero,by rw [mem,memWrite_same,room]⟩ run
  rw [mem,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.S0; omega),memWrite_same,overwrite] at mu
  exact ⟨g,u,hg,hu,pu,⟨zu,mu⟩,ru⟩

private theorem exec_pack (code : CodeAt prog 2317 packCode) :
    ExecLeadsP prog pubIo memSize tape 2317 2346 (fun _ => True)
      (fun s u => u.r1 = Goldilocks.ofNat 0 ∧
        u.mem = memWrite s.mem StdRam.S0 (packed s.mem)) := by
  obtain ⟨first,c1⟩ := codeAt_split code (n := 5) rfl
  obtain ⟨b3,c2⟩ := codeAt_split c1 (n := 6) rfl
  obtain ⟨b2,c3⟩ := codeAt_split c2 (n := 6) rfl
  obtain ⟨b1,b0⟩ := codeAt_split c3 (n := 6) rfl
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,postU,ru⟩ := start_pack first f s hp trivial run
  let x4 := GoldilocksExt5.embed (s.mem (t 18)).c0
  let x3 := prepend (s.mem (t 17)).c0 x4
  let x2 := prepend (s.mem (t 16)).c0 x3
  let x1 := prepend (s.mem (t 15)).c0 x2
  obtain ⟨j,v,hj,hv,pv,postV,rv⟩ :=
    pack_next (m := s.mem) (y := x4) (by decide) b3 rfl g u pu postU ru
  obtain ⟨l,w,hl,hw,pw,postW,rw'⟩ :=
    pack_next (m := s.mem) (y := x3) (by decide) b2 rfl j v pv postV rv
  obtain ⟨r,z,hr,hz,pz,postZ,rz⟩ :=
    pack_next (m := s.mem) (y := x2) (by decide) b1 rfl l w pw postW rw'
  obtain ⟨a,q,ha,hq,pq,postQ,rq⟩ :=
    pack_next (m := s.mem) (y := x1) (by decide) b0 rfl r z pz postZ rz
  exact ⟨a,q,by omega,by omega,pq,postQ,rq⟩

end Nodes

namespace Nodes

private theorem exec_store (code : CodeAt prog 2346 storeCode)
    (ord : Hop3ProdRam.nodeMeta+nodeCur+i < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 2346 1791
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ s.mem (t 1) = cell nodeCur ∧ s.mem (t 12) = cell i)
      (fun s u => Hop3ProdRam.nodeMeta+nodeCur+i < memSize ∧
        u.mem = memWrite (memWrite s.mem (t 12) (cell (i+1)))
          (Hop3ProdRam.nodeMeta+nodeCur+i) (s.mem StdRam.S0)) := by
  unfold storeCode at code
  intro f s hp ⟨zero,base,index⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,⟨m1,z1,_,val,_⟩,r1⟩ :=
    ReadState.get_zero (by decide) (codeAt_head code) f s hp zero run
  rw [index] at val
  change s1.r0 = Goldilocks.ofNat i at val
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ :=
    exec_movFromR0 2 (by decide) (code 1 (by decide)) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ :=
    exec_addi 1 (code 2 (by decide)) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ :=
    exec_ext5FromR0 (code 3 (by decide)) f3 s3 p3 trivial r3
  obtain ⟨f5,s5,hf5,hs5,p5,⟨_,e5⟩,r5⟩ :=
    exec_storeMem (off := t 12) (code 4 (by decide)) f4 s4 p4 trivial r4
  have a4 : (s4.r1.add (Goldilocks.ofNat (t 12))).toNat = t 12 := by
    rw [e4,e3,e2]
    change (s1.r1.add _).toNat = _
    rw [z1]; rfl
  rw [a4] at e5
  have m5 : s5.mem = memWrite s.mem (t 12) (cell (i+1)) := by
    simp only [e5,e4,e3,e2,VmState.setReg,val,m1,cell,gl_add_ofNat_eq]
  have idx : s5.r2 = Goldilocks.ofNat i := by rw [e5,e4,e3,e2]; exact val
  obtain ⟨f6,s6,hf6,hs6,p6,⟨m6,z6,_,cur,idx6⟩,r6⟩ :=
    ReadState.get_zero (a := t 1) (by decide) (code 5 (by decide)) f5 s5 p5
      (by rw [e5,e4,e3,e2]; exact z1) r5
  rw [m5,memWrite_ne (by decide),base] at cur
  change s6.r0 = Goldilocks.ofNat nodeCur at cur
  obtain ⟨f7,s7,hf7,hs7,p7,e7,r7⟩ :=
    exec_addR 2 (by decide) (code 6 (by decide)) f6 s6 p6 trivial r6
  obtain ⟨f8,s8,hf8,hs8,p8,e8,r8⟩ :=
    exec_movFromR0 2 (by decide) (code 7 (by decide)) f7 s7 p7 trivial r7
  obtain ⟨f9,s9,hf9,hs9,p9,⟨m9,_,payload,_,idx9⟩,r9⟩ :=
    ReadState.get_zero (a := StdRam.S0) (by decide) (code 8 (by decide)) f8 s8 p8
      (by rw [e8,e7]; exact z6) r8
  obtain ⟨f10,s10,hf10,hs10,p10,e10,r10⟩ :=
    exec_movToR0 2 (by decide) (code 9 (by decide)) f9 s9 p9 trivial r9
  obtain ⟨f11,s11,hf11,hs11,p11,e11,r11⟩ :=
    exec_movFromR0 1 (by decide) (code 10 (by decide)) f10 s10 p10 trivial r10
  obtain ⟨f12,s12,hf12,hs12,p12,⟨inside,e12⟩,r12⟩ :=
    exec_storeMem (off := Hop3ProdRam.nodeMeta) (code 11 (by decide)) f11 s11 p11 trivial r11
  have address : (s11.r1.add (Goldilocks.ofNat Hop3ProdRam.nodeMeta)).toNat =
      Hop3ProdRam.nodeMeta+nodeCur+i := by
    simp only [e11,e10,VmState.setReg,VmState.getReg,idx9,e8,e7,cur,idx6,idx,gl_add_ofNat_eq]
    rw [gl_toNat_ofNat_of_lt (by omega)]
    omega
  rw [address] at inside e12
  have same : s8.mem = memWrite s.mem (t 12) (cell (i+1)) := by
    rw [e8,e7]; exact m6.trans m5
  rw [same,memWrite_ne (by decide)] at payload
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_jmp (target := 1791) (by decide) (code 12 (by decide)) f12 s12 p12 trivial r12
  refine ⟨g,u,by omega,by omega,pu,⟨inside,?_⟩,ru⟩
  simp only [eu,e12,e11,e10,VmState.setReg,m9,same,payload]

def storedFrame (nodeCur i a : Nat) : Prop :=
  frame a ∧ a ≠ t 12 ∧ a ≠ Hop3ProdRam.nodeMeta+nodeCur+i

private theorem store_packed (rom : Checked prog)
    (ord : Hop3ProdRam.nodeMeta+nodeCur+i < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 2317 1791
      (fun s => s.mem (t 1) = cell nodeCur ∧ s.mem (t 12) = cell i)
      (fun s u => Hop3ProdRam.nodeMeta+nodeCur+i < memSize ∧
        u.mem (Hop3ProdRam.nodeMeta+nodeCur+i) = packed s.mem ∧
        u.mem (t 12) = cell (i+1) ∧ MemAgreeOn (storedFrame nodeCur i) s.mem u.mem) := by
  intro f s hp ⟨base,idx⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨zero,mu⟩,ru⟩ := exec_pack rom.packAt f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨inside,mv⟩,rv⟩ :=
    exec_store rom.storeAt ord g u pu
      ⟨zero,by rw [mu,memWrite_ne (by decide),base],by rw [mu,memWrite_ne (by decide),idx]⟩ ru
  refine ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨inside,?_,?_,?_⟩,rv⟩
  · rw [mv,memWrite_same,mu,memWrite_same]
  · rw [mv,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeMeta; omega),
      memWrite_same]
  · intro a ha
    rw [mv,memWrite_ne ha.2.2,memWrite_ne ha.2.1,mu,memWrite_ne (regular_neq ha.1.1).1]

private theorem var_congr {m n : Mem} {v : GoldilocksExt5} {col : ColRef}
    (h : Decoded m v (.var col) 1) : Decoded n v (.var col) 1 := by
  rcases h with known|pend
  · exact .inl known
  · exact .inr pend

end Nodes

open Nodes

/-- An actual variable instruction sequence from the dispatch target
through the common pack and store. The source code and Boolean are
derived from the accepting continuation, including the Stage2 guard. -/
theorem ProductionRom.variable_node (ok : ProductionRom.checkNodes prog = true)
    (ord : Hop3ProdRam.nodeMeta+nodeCur+i < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 1892 1791
      (fun s => Widths s.mem ci h ∧ s.mem (t 14) = cell 1 ∧
        s.mem (t 1) = cell nodeCur ∧ s.mem (t 12) = cell i)
      (fun s u => Hop3ProdRam.nodeMeta+nodeCur+i < memSize ∧
        (∃ col, VariableValid h (s.mem (t 13)).c0 col ∧
          Decoded u.mem (u.mem (Hop3ProdRam.nodeMeta+nodeCur+i)) (.var col) 1) ∧
        u.mem (t 12) = cell (i+1) ∧ MemAgreeOn (storedFrame nodeCur i) s.mem u.mem) := by
  have rom := Nodes.checked ok
  intro f s hp ⟨widths,tag,base,idx⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨⟨col,valid,raw⟩,app⟩,ru⟩ :=
    exec_var (ci := ci) (h := h) rom f s hp ⟨widths,tag⟩ run
  obtain ⟨j,v,hj,hv,pv,⟨inside,stored,updated,kept⟩,rv⟩ :=
    store_packed rom ord g u pu
      ⟨by rw [app _ (by unfold Nodes.frame regular; decide),base],
       by rw [app _ (by unfold Nodes.frame regular; decide),idx]⟩ ru
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,
    ⟨inside,⟨col,valid,by rw [stored]; exact var_congr raw⟩,updated,
      fun a ha => (kept a ha).trans (app _ ha.1)⟩,rv⟩

namespace Nodes

private theorem exec_guard {len : Goldilocks} (rom : Checked prog)
    (idx : i < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 1791 (if i = len.toNat then 2359 else 1797)
      (fun s => s.mem (t 12) = cell i ∧ s.mem StdRam.S8 = GoldilocksExt5.embed len)
      (fun s u => u.mem = s.mem ∧ u.r1 = Goldilocks.ofNat 0 ∧ u.r0 = Goldilocks.ofNat i) := by
  obtain ⟨init,ops⟩ := codeAt_split rom.guardAt (n := 2) rfl
  intro f s hp ⟨index,num⟩ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_emitSetReg_ne0 (by decide) (by decide) init f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨mv,zv,_,read,_⟩,rv⟩ :=
    ReadState.get_zero (by decide) (codeAt_head ops) g u pu (by rw [eu]; rfl) ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_movFromR0 2 (by decide) (ops 1 (by decide)) j v pv trivial rv
  obtain ⟨l,x,hl,hx,px,⟨mx,zx,_,count,reg⟩,rx⟩ :=
    ReadState.get_zero (a := t 12) (by decide) (ops 2 (by decide)) k w pw
      (by rw [ew]; exact zv) rw'
  have mu : u.mem = s.mem := by rw [eu]; rfl
  have mw : w.mem = s.mem := by rw [ew]; exact mv.trans mu
  rw [mu,num] at read
  rw [mw,index] at count
  rw [mw] at mx
  have cmp : x.r0 = x.getReg 2 ↔ i = len.toNat := by
    have rx2 : x.r2 = len := by rw [reg,ew]; exact read
    change x.r0 = x.r2 ↔ _
    rw [rx2,count]
    change Goldilocks.ofNat i = len ↔ _
    exact ⟨fun e => by rw [← e,gl_toNat_ofNat_of_lt idx],fun e => by rw [e,gl_ofNat_toNat]⟩
  obtain ⟨r,z,hr,hz,rz,jump⟩ :=
    exec_beq_split (rs := 2) (target := 2359) (by decide) (by decide) (ops 3 (by decide)) px rx
  rcases jump with ⟨eq,ez⟩|⟨ne,ez⟩
  · exact ⟨r,z,by omega,by omega,by rw [ite_eq_left (cmp.mp eq),ez],
      by rw [ez]; exact ⟨mx,zx,count⟩,rz⟩
  · exact ⟨r,z,by omega,by omega,by rw [ite_eq_right (mt cmp.mpr ne),ez],
      by rw [ez]; exact ⟨mx,zx,count⟩,rz⟩

private theorem not_prefix (code : CodeAt prog 1808
    (emitSetReg 1 0 ++ [insMoviNat 0,insExt5FromR0,insStoreMem (t 13)])) :
    ExecLeadsP prog pubIo memSize tape 1808 1813 (fun _ => True)
      (fun s u => u.mem = memWrite s.mem (t 13) (cell 0) ∧ u.r1 = Goldilocks.ofNat 0) := by
  obtain ⟨init,ops⟩ := codeAt_split code (n := 2) rfl
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ :=
    exec_emitSetReg_ne0 (by decide) (by decide) init f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_moviNat 0 (codeAt_head ops) g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_ext5FromR0 (ops 1 (by decide)) j v pv trivial rv
  obtain ⟨l,z,hl,hz,pz,⟨mz,zz⟩,rz⟩ :=
    ReadState.put_zero (a := t 13) (by decide) (ops 2 (by decide)) k w pw
      (by rw [ew,ev,eu]; rfl) rw'
  exact ⟨l,z,by omega,by omega,pz,⟨by rw [mz,ew,ev,eu]; rfl,zz⟩,rz⟩

private def prefixBit (pref idx : Goldilocks) : Nat :=
  if pref.sub idx = Goldilocks.ofNat 0 then 0
  else if Goldilocks.ofNat ((pref.sub idx).toNat/2^32) = Goldilocks.ofNat 0 then 1 else 0

private theorem exec_prefix (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 1797 1813
      (fun s => s.r1 = Goldilocks.ofNat 0)
      (fun s u => u.mem = memWrite s.mem (t 13) (cell (prefixBit (s.mem StdRam.S9).c0 s.r0)) ∧
        u.r1 = Goldilocks.ofNat 0) := by
  obtain ⟨ops,skip⟩ := codeAt_split rom.prefixAt (n := 11) rfl
  intro f s hp zero run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_movFromR0 2 (by decide) (codeAt_head ops) f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨mv,zv,_,read,reg⟩,rv⟩ :=
    ReadState.get_zero (a := StdRam.S9) (by decide) (ops 1 (by decide)) g u pu
      (by rw [eu]; exact zero) ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_subR 2 (by decide) (ops 2 (by decide)) j v pv trivial rv
  have same : w.mem = s.mem := by rw [ew,mv,eu]; rfl
  have zero1 : w.r1 = Goldilocks.ofNat 0 := by rw [ew]; exact zv
  have diff : w.r0 = (s.mem StdRam.S9).c0.sub s.r0 := by
    simp only [ew,VmState.getReg,read,reg,eu,VmState.setReg]
  obtain ⟨l,x,hl,hx,rx,test⟩ := exec_beq_split (rs := 1) (target := 1808)
    (by decide) (by decide) (ops 3 (by decide)) pw rw'
  unfold prefixBit
  rcases test with ⟨eq,ex⟩|⟨ne,ex⟩
  · have eq0 := diff.symm.trans (eq.trans zero1)
    obtain ⟨r,z,hr,hz,pz,⟨mz,zz⟩,rz⟩ := not_prefix skip l x (by rw [ex]) trivial rx
    exact ⟨r,z,by omega,by omega,pz,⟨by rw [mz,ex,same,ite_eq_left eq0],zz⟩,rz⟩
  · have neq : (s.mem StdRam.S9).c0.sub s.r0 ≠ Goldilocks.ofNat 0 :=
      fun h => ne (diff.trans (h.trans zero1.symm))
    obtain ⟨r,z,hr,hz,pz,ez,rz⟩ :=
      exec_splitU64_u32 (ops 4 (by decide)) l x (by rw [ex]) trivial rx
    obtain ⟨r1,z1,hr1,hz1,pz1,ez1,rz1⟩ :=
      exec_moviNat 0 (ops 5 (by decide)) r z pz trivial rz
    have same1 : z1.mem = s.mem := by rw [ez1,ez,ex]; exact same
    have hi : z1.r1 = Goldilocks.ofNat (((s.mem StdRam.S9).c0.sub s.r0).toNat/2^32) := by
      rw [ez1,ez,ex,diff]
    have val : z1.r0 = Goldilocks.ofNat 0 := by rw [ez1]
    obtain ⟨r2,z2,hr2,hz2,rz2,jump⟩ := exec_bne_split (rs := 1) (target := 1808)
      (by decide) (by decide) (ops 6 (by decide)) pz1 rz1
    rcases jump with ⟨bad,ez2⟩|⟨good,ez2⟩
    · obtain ⟨r3,z3,hr3,hz3,pz3,⟨mz3,zz3⟩,rz3⟩ := not_prefix skip r2 z2 (by rw [ez2]) trivial rz2
      have big : Goldilocks.ofNat (((s.mem StdRam.S9).c0.sub s.r0).toNat/2^32) ≠ Goldilocks.ofNat 0 :=
        fun h => bad (val.trans (hi.trans h).symm)
      exact ⟨r3,z3,by omega,by omega,pz3,
        ⟨by rw [mz3,ez2,same1,ite_eq_right neq,ite_eq_right big],zz3⟩,rz3⟩
    · have low := hi.symm.trans (good.symm.trans val)
      obtain ⟨r3,z3,hr3,hz3,pz3,ez3,rz3⟩ :=
        exec_moviNat 1 (ops 7 (by decide)) r2 z2 (by rw [ez2]) trivial rz2
      obtain ⟨r4,z4,hr4,hz4,pz4,ez4,rz4⟩ :=
        exec_ext5FromR0 (ops 8 (by decide)) r3 z3 pz3 trivial rz3
      obtain ⟨r5,z5,hr5,hz5,pz5,⟨mz5,zz5⟩,rz5⟩ :=
        ReadState.put_zero (a := t 13) (by decide) (ops 9 (by decide)) r4 z4 pz4
          (by rw [ez4,ez3,ez2]; exact hi.trans low) rz4
      obtain ⟨r6,z6,hr6,hz6,pz6,ez6,rz6⟩ :=
        exec_jmp (target := 1813) (by decide) (ops 10 (by decide)) r5 z5 pz5 trivial rz5
      exact ⟨r6,z6,by omega,by omega,pz6,
        ⟨by rw [ez6,mz5,ez4,ez3,ez2,same1,ite_eq_right neq,ite_eq_left low],
         by rw [ez6]; exact zz5⟩,rz6⟩

end Nodes

namespace Nodes

private theorem exec_tag (code : CodeAt prog 1813 tagCode) :
    ExecLeadsP prog pubIo memSize tape 1813 1823
      (fun s => s.r1 = Goldilocks.ofNat 0)
      (fun s u => u.r1 = Goldilocks.ofNat 0 ∧ u.mem (t 14) = GoldilocksExt5.embed u.r0 ∧
        u.mem (t 18) = cell 0 ∧ MemAgreeOn (fun a => ¬ (t 14 ≤ a ∧ a ≤ t 19)) s.mem u.mem) := by
  unfold tagCode at code
  intro f s hp zero run
  obtain ⟨f1,s1,hf1,hs1,p1,e1,r1⟩ := exec_moviNat 0 (codeAt_head code) f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ := exec_ext5FromR0 (code 1 (by decide)) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,⟨_,e3⟩,r3⟩ :=
    exec_storeMem (off := t 15) (code 2 (by decide)) f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,⟨_,e4⟩,r4⟩ :=
    exec_storeMem (off := t 16) (code 3 (by decide)) f3 s3 p3 trivial r3
  obtain ⟨f5,s5,hf5,hs5,p5,⟨_,e5⟩,r5⟩ :=
    exec_storeMem (off := t 17) (code 4 (by decide)) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,⟨_,e6⟩,r6⟩ :=
    exec_storeMem (off := t 18) (code 5 (by decide)) f5 s5 p5 trivial r5
  obtain ⟨f7,s7,hf7,hs7,p7,⟨_,e7⟩,r7⟩ :=
    exec_storeMem (off := t 19) (code 6 (by decide)) f6 s6 p6 trivial r6
  obtain ⟨f8,s8,hf8,hs8,p8,e8,r8⟩ := exec_readWitScalar (code 7 (by decide)) f7 s7 p7 trivial r7
  obtain ⟨f9,s9,hf9,hs9,p9,e9,r9⟩ := exec_ext5FromR0 (code 8 (by decide)) f8 s8 p8 trivial r8
  obtain ⟨g,u,hg,hu,pu,⟨_,eu⟩,ru⟩ :=
    exec_storeMem (off := t 14) (code 9 (by decide)) f9 s9 p9 trivial r9
  have addr (a : Nat) (ha : a < Goldilocks.order) :
      ((Goldilocks.ofNat 0).add (Goldilocks.ofNat a)).toNat = a := by
    rw [gl_add_ofNat_eq,Nat.zero_add,gl_toNat_ofNat_of_lt ha]
  refine ⟨g,u,by omega,by omega,pu,?_,ru⟩
  simp only [eu,e9,e8,e7,e6,e5,e4,e3,e2,e1,zero,
    addr _ (by decide : t 14 < Goldilocks.order),
    addr _ (by decide : t 15 < Goldilocks.order),
    addr _ (by decide : t 16 < Goldilocks.order),
    addr _ (by decide : t 17 < Goldilocks.order),
    addr _ (by decide : t 18 < Goldilocks.order),
    addr _ (by decide : t 19 < Goldilocks.order)]
  refine ⟨trivial,memWrite_same _ _ _,?_,?_⟩
  · rw [memWrite_ne (by decide),memWrite_ne (by decide),memWrite_same]
  · intro a ha
    unfold t Hop3ProdRam.t at ha
    rw [memWrite_ne (by unfold t Hop3ProdRam.t; omega),
      memWrite_ne (by unfold t Hop3ProdRam.t; omega),
      memWrite_ne (by unfold t Hop3ProdRam.t; omega),
      memWrite_ne (by unfold t Hop3ProdRam.t; omega),
      memWrite_ne (by unfold t Hop3ProdRam.t; omega),
      memWrite_ne (by unfold t Hop3ProdRam.t; omega)]

private def arms : List (Nat × Nat) :=
  [(1,1892),(2,2006),(3,2034),(4,2034),(5,2047),(6,2054),(7,2054),(8,2176),(9,2277)]

private def tests : List (Nat × Nat) → List VmInstr
  | [] => [insJmp pcs.failPc]
  | (tag,dst)::more => [insMoviNat tag,insBeq 2 dst] ++ tests more

private theorem choose {ps : List (Nat × Nat)} {f : Nat} {s : VmState}
    (rom : Checked prog) (ord : ∀ p ∈ ps, p.2 < Goldilocks.order)
    (code : CodeAt prog pc (tests ps)) (hp : s.pc = pc)
    (run : runMicroVmFuel prog pubIo memSize tape f s = some true) :
    ∃ (g : Nat) (u : VmState) (p : Nat × Nat),
      g < f ∧ s.step < u.step ∧ p ∈ ps ∧ u.pc = p.2 ∧ s.r2 = Goldilocks.ofNat p.1 ∧
      u.mem = s.mem ∧ runMicroVmFuel prog pubIo memSize tape g u = some true := by
  induction ps generalizing pc f s with
  | nil =>
    obtain ⟨_,_,_,_,pu,_,ru⟩ :=
      exec_jmp rom.sub.failTrap.lt_order (codeAt_head code) f s hp trivial run
    exact False.elim (rom.sub.failTrap.never_accepts pu ru)
  | cons p ps ih =>
    obtain ⟨tag,dst⟩ := p
    obtain ⟨test,rest⟩ := codeAt_split code (n := 2) rfl
    obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_moviNat tag (codeAt_head test) f s hp trivial run
    obtain ⟨j,v,hj,hv,rv,jump⟩ := exec_beq_split (rs := 2) (target := dst)
      (by decide) (ord _ List.mem_cons_self) (test 1 (by simp)) pu ru
    rcases jump with ⟨hit,ev⟩|⟨_,ev⟩
    · rw [eu] at hit
      exact ⟨j,v,(tag,dst),hj.trans hg,hu.trans hv,List.mem_cons_self,
        by rw [ev],hit.symm,by rw [ev,eu],rv⟩
    · obtain ⟨k,w,p,hk,hw,mem,pw,eq,mw,rw'⟩ :=
        ih (fun a ha => ord _ (List.mem_cons_of_mem _ ha)) rest (by rw [ev]) rv
      rw [ev,eu] at eq mw
      exact ⟨k,w,p,by omega,by omega,List.mem_cons_of_mem _ mem,pw,eq,mw,rw'⟩

private theorem dispatch {f : Nat} {s : VmState}
    (rom : Checked prog) (hp : s.pc = 1823) (zero : s.r1 = Goldilocks.ofNat 0)
    (run : runMicroVmFuel prog pubIo memSize tape f s = some true) :
    ∃ (g : Nat) (u : VmState) (p : Nat × Nat),
      g < f ∧ s.step < u.step ∧ p ∈ (0,1844)::arms ∧ u.pc = p.2 ∧
      s.r0 = Goldilocks.ofNat p.1 ∧ u.mem = s.mem ∧
      runMicroVmFuel prog pubIo memSize tape g u = some true := by
  have code : CodeAt prog 1823 ([insBeq 1 1844,insMovFromR0 2] ++ tests arms) := rom.casesAt
  obtain ⟨first,rest⟩ := codeAt_split code (n := 2) rfl
  obtain ⟨g,u,hg,hu,ru,test⟩ := exec_beq_split (rs := 1) (target := 1844)
    (by decide) (by decide) (codeAt_head first) hp run
  rcases test with ⟨hit,eu⟩|⟨_,eu⟩
  · exact ⟨g,u,(0,1844),hg,hu,List.mem_cons_self,by rw [eu],hit.trans zero,by rw [eu],ru⟩
  · obtain ⟨j,v,hj,hv,pv,ev,rv⟩ :=
      exec_movFromR0 2 (by decide) (first 1 (by decide)) g u (by rw [eu]) trivial ru
    have bound : ∀ p ∈ arms, p.2 < Goldilocks.order := by decide
    obtain ⟨k,w,p,hk,hw,mem,pw,eq,mw,rw'⟩ := choose rom bound rest pv rv
    rw [ev,eu] at eq mw
    exact ⟨k,w,p,by omega,by omega,List.mem_cons_of_mem _ mem,pw,eq,mw,rw'⟩

end Nodes

namespace Nodes

private def literalBound (v : GoldilocksExt5) (nd : Node Goldilocks) (n : Nat) : Prop :=
  match nd with
  | .const _ => v.c1.toNat < n
  | _ => True

private def staged (m : Mem) (n : Nat) :=
  ∃ nd deg, Decoded m (packed m) nd deg ∧ literalBound (packed m) nd n

private def stagedFrame (n n' a : Nat) :=
  frame a ∧ a ≠ t 2 ∧ ¬ (Hop3ProdRam.constPool+n ≤ a ∧ a < Hop3ProdRam.constPool+n')

/-- Even before the node pool bound has been recovered, a write to the
constant pool stores an embedded scalar with zero high limb. -/
private def writtenScalar (m : Mem) (n n' : Nat) : Prop :=
  ∀ a, Hop3ProdRam.constPool+n ≤ a → a < Hop3ProdRam.constPool+n' → (m a).c4.toNat < 1024

private theorem Decoded.degree {m : Mem} {v : GoldilocksExt5} {nd : Node Goldilocks} {d : Nat}
    (valid : Decoded m v nd d) : v.c4.toNat < 1024 := by
  rcases valid with ⟨eq,bound,_⟩ | ⟨_,_,_,_,rfl,_⟩
  · rw [eq,gl_toNat_ofNat_of_lt (bound.trans (by decide))]
    exact bound
  · exact (show (Goldilocks.ofNat 1).toNat < 1024 by decide)

/-- A successful branch always yields a bounded degree. The typed
interpretation of operands follows once the node index is in the pool.
This separation lets us prove that the caller cannot run past RAM. -/
private def stagedAt (m : Mem) (n i : Nat) :=
  (packed m).c4.toNat < 1024 ∧ (i < Hop3ProdRam.maxNodes → staged m n)

private theorem stagedAt_of_staged {m : Mem} {n i : Nat} (h : staged m n) : stagedAt m n i := by
  refine ⟨?_,fun _ => h⟩
  obtain ⟨_,_,raw,_⟩ := h
  exact raw.degree

private def stagedOut (n i : Nat) (m m' : Mem) :=
  ∃ n', n ≤ n' ∧ n' ≤ Hop3ProdRam.maxConsts ∧ m' (t 2) = cell n' ∧
    stagedAt m' n' i ∧ writtenScalar m' n n' ∧ MemAgreeOn (stagedFrame n n') m m'

private theorem nonconst {m m' : Mem} {n : Nat} (cap : n ≤ Hop3ProdRam.maxConsts)
    (num : m (t 2) = cell n) (app : MemAgreeOn frame m m') (valid : stagedAt m' n i) :
    stagedOut n i m m' :=
  ⟨n,le_rfl,cap,(app _ (by unfold frame regular; decide)).trans num,valid,
    fun _ lo hi => False.elim (Nat.not_le_of_lt hi lo),fun a ha => app a ha.1⟩

private theorem regular_tmp (i : Nat) : regular (t i) := by
  exact .inr (.inr (.inr (.inr (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.APP_BASE; omega))))

private theorem exec_const {n : Nat} (rom : Checked prog) (cap : n ≤ Hop3ProdRam.maxConsts) :
    ExecLeadsP prog pubIo memSize tape 1844 2317
      (fun s => s.mem (t 2) = cell n ∧ s.mem (t 14) = cell 0 ∧ s.mem (t 18) = cell 0)
      (fun s u => stagedOut n i s.mem u.mem) := by
  obtain ⟨test,c1⟩ := codeAt_split rom.constantAt (n := 15) rfl
  obtain ⟨read,c2⟩ := codeAt_split c1 (n := 6) rfl
  obtain ⟨pool,c3⟩ := codeAt_split c2 (n := 12) rfl
  obtain ⟨save,c4⟩ := codeAt_split c3 (n := 8) rfl
  obtain ⟨inc,c5⟩ := codeAt_split c4 (n := 1) rfl
  obtain ⟨store,jump⟩ := codeAt_split c5 (n := 5) rfl
  intro f s hp ⟨num,tag,deg⟩ run
  have small := cap.trans_lt (by decide : Hop3ProdRam.maxConsts < Goldilocks.order)
  obtain ⟨g,u,hg,hu,pu,⟨bound,app⟩,ru⟩ :=
    exec_emitAssertLtImm rom.sub.failTrap rom.sub.assertOrd (by decide) (by decide)
      (by decide) rom.sub.cAssertU32Lt test f s hp trivial run
  rw [num] at bound
  change (Goldilocks.ofNat n).toNat < Hop3ProdRam.maxConsts at bound
  rw [gl_toNat_ofNat_of_lt small] at bound
  obtain ⟨j,v,hj,hv,pv,⟨value,_,mv⟩,rv⟩ := exec_scalar (by decide) read g u pu trivial ru
  have numV : v.mem (t 2) = cell n := by
    rw [mv,memWrite_ne (by decide),app _ (by decide),num]
  have addr : (v.mem (t 2)).c0.toNat + Hop3ProdRam.constPool = Hop3ProdRam.constPool + n := by
    rw [numV]
    change (Goldilocks.ofNat n).toNat + _ = _
    rw [gl_toNat_ofNat_of_lt small,Nat.add_comm]
  obtain ⟨k,w,hk,hw,pw,⟨_,mw,_⟩,rw'⟩ :=
    exec_emitStoreR0IdxFrom (by decide) (by decide) pool j v pv
      (by dsimp only; rw [addr]; unfold Hop3ProdRam.maxConsts at cap
          unfold Hop3ProdRam.constPool Goldilocks.order; omega) rv
  have mw' : w.mem = memWrite v.mem (Hop3ProdRam.constPool+n) (GoldilocksExt5.embed value) := by
    rw [mw,addr,mv,memWrite_same]; rfl
  have numW : w.mem (t 2) = cell n := by
    rw [mw',memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.constPool; omega),numV]
  obtain ⟨rd,put⟩ := codeAt_split save (n := 3) rfl
  obtain ⟨l,x,hl,hx,px,ex,rx⟩ := exec_emitLoadAbs (by decide) rd k w pw trivial rw'
  obtain ⟨r,z,hr,hz,pz,ez,rz⟩ := exec_emitStoreR0Abs (by decide) put l x px trivial rx
  obtain ⟨a,y,ha,hy,py,ey,ry⟩ := exec_addi 1 (codeAt_head inc) r z pz trivial rz
  obtain ⟨b,q,hb,hq,pq,eq,rq⟩ := exec_emitStoreR0Abs (by decide) store a y py trivial ry
  obtain ⟨d,o,hd,ho,po,eo,ro⟩ :=
    exec_jmp (target := 2317) (by decide) (codeAt_head jump) b q pq trivial rq
  have out : o.mem = memWrite (memWrite w.mem (t 15) (cell n)) (t 2) (cell (n+1)) := by
    simp only [eo,eq,ey,ez,ex,numW,cell,GoldilocksExt5.embed,gl_add_ofNat_eq]
  have same (a : Nat) (reg : regular a) (a2 : a ≠ t 2) (a15 : a ≠ t 15)
      (fresh : a ≠ Hop3ProdRam.constPool+n) : o.mem a = s.mem a := by
    obtain ⟨s0,_,a0,a1,_⟩ := regular_neq reg
    rw [out,memWrite_ne a2,memWrite_ne a15,mw',memWrite_ne fresh,mv,memWrite_ne s0,app _ ⟨a0,a1⟩]
  have tagO := (same _ (regular_tmp 14) (by decide) (by decide)
    (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.constPool; omega)).trans tag
  have degO := (same _ (regular_tmp 18) (by decide) (by decide)
    (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.constPool; omega)).trans deg
  have valO : o.mem (t 15) = cell n := by rw [out,memWrite_ne (by decide),memWrite_same]
  have literal : (o.mem (Hop3ProdRam.constPool+n)).c0 = value := by
    rw [out,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.constPool; omega),
        memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.constPool; omega),
        mw',memWrite_same]; rfl
  refine ⟨d,o,by omega,by omega,po,⟨n+1,by omega,bound,by rw [out,memWrite_same],
    stagedAt_of_staged ⟨.const value,0,.inl ⟨?_,by decide,?_,n,bound,?_,literal⟩,?_⟩,?_,?_⟩,ro⟩
  · exact congrArg GoldilocksExt5.c0 degO
  · exact congrArg GoldilocksExt5.c0 tagO
  · exact congrArg GoldilocksExt5.c0 valO
  · change (o.mem (t 15)).c0.toNat < n+1
    rw [valO]
    change (Goldilocks.ofNat n).toNat < _
    rw [gl_toNat_ofNat_of_lt small]; omega
  · intro a lo hi
    have eq : a = Hop3ProdRam.constPool+n := by omega
    rw [eq,out,memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.constPool; omega),
        memWrite_ne (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.constPool; omega),
        mw',memWrite_same]
    change Goldilocks.zero.toNat < 1024
    decide
  · intro z hz'
    obtain ⟨fr,a2,no⟩ := hz'
    exact same _ fr.1 a2 (outside_tmp fr (by decide) (by decide)) (by omega)

private theorem exec_public (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 2006 2317
      (fun s => s.mem (t 14) = cell 2 ∧ s.mem (t 18) = cell 0)
      (fun s u => (∃ idx, NodeCellOk u.mem (packed u.mem) (.pub idx) 0) ∧
        MemAgreeOn frame s.mem u.mem) := by
  obtain ⟨skip,c1⟩ := codeAt_split rom.publicAt (n := 6) rfl
  obtain ⟨rd,c2⟩ := codeAt_split c1 (n := 6) rfl
  obtain ⟨test,jump⟩ := codeAt_split c2 (n := 15) rfl
  intro f s hp ⟨tag,deg⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨_,mu⟩,ru⟩ := exec_not_prefix rom skip f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨idx,_,mv⟩,rv⟩ := exec_scalar (by decide) rd g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,⟨lt,app⟩,rw'⟩ := exec_emitAssertLtImm rom.sub.failTrap
    rom.sub.assertOrd (by decide) (by decide) (by decide) rom.sub.cAssertU32Lt test j v pv trivial rv
  obtain ⟨l,z,hl,hz,pz,ez,rz⟩ :=
    exec_jmp (target := 2317) (by decide) (codeAt_head jump) k w pw trivial rw'
  have mz : z.mem = w.mem := by rw [ez]
  rw [mv,memWrite_same] at lt
  refine ⟨l,z,by omega,by omega,pz,⟨⟨idx.toNat,?_,by decide,?_,?_,lt⟩,?_⟩,rz⟩
  · change (z.mem (t 18)).c0 = _
    rw [mz,app _ (by decide),mv,memWrite_ne (by decide),mu,deg]; rfl
  · change (z.mem (t 14)).c0 = _
    rw [mz,app _ (by decide),mv,memWrite_ne (by decide),mu,tag]; rfl
  · change (z.mem (t 15)).c0 = _
    rw [mz,app _ (by decide),mv,memWrite_same,gl_ofNat_toNat]; rfl
  · intro a ha
    obtain ⟨_,_,a0,a1,_⟩ := regular_neq ha.1
    rw [mz,app _ ⟨a0,a1⟩,mv,memWrite_ne (outside_tmp ha (by decide) (by decide)),mu]

private theorem exec_edge (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 2034 2317 (fun _ => True)
      (fun s u => u.mem = memWrite s.mem (t 18) (cell 1)) := by
  obtain ⟨skip,c1⟩ := codeAt_split rom.edgeAt (n := 6) rfl
  obtain ⟨set,jump⟩ := codeAt_split c1 (n := 6) rfl
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,⟨_,mu⟩,ru⟩ := exec_not_prefix rom skip f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨mv,_⟩,rv⟩ :=
    Initialize.exec_set (v := 1) (a := t 18) (by decide) set g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_jmp (target := 2317) (by decide) (codeAt_head jump) j v pv trivial rv
  rw [mu] at mv
  exact ⟨k,w,by omega,by omega,pw,by rw [ew]; exact mv,rw'⟩

private theorem exec_trans (rom : Checked prog) :
    ExecLeadsP prog pubIo memSize tape 2047 2317 (fun _ => True)
      (fun s u => u.mem = s.mem) := by
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,⟨_,mu⟩,ru⟩ :=
    exec_not_prefix rom (codeAt_append_left rom.transAt) f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_jmp (target := 2317) (by decide)
    (codeAt_head (codeAt_append_right rom.transAt)) g u pu trivial ru
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,by rw [ev]; exact mu,rv⟩

end Nodes

namespace Nodes

variable {slot a b : Nat}

/-- The degree values available to backward references. -/
def Degrees (m : Nat → GoldilocksExt5) (nodeCur i : Nat) : Prop :=
  ∀ a < i, (m (Hop3ProdRam.nodeMeta+nodeCur+a)).c4.toNat < 1024

private def argsFrame (q : Nat) := regular q ∧ q ≠ t 15 ∧ q ≠ t 16

private theorem nodesFrame (k : Nat) : argsFrame (Hop3ProdRam.nodeMeta+k) := by
  unfold argsFrame regular t Hop3ProdRam.t Hop3ProdRam.tBase StdRam.APP_BASE Hop3ProdRam.nodeMeta
  omega

private theorem degrees_keep {m n : Mem} (keep : MemAgreeOn argsFrame m n)
    (ready : Degrees m nodeCur i) : Degrees n nodeCur i := by
  intro j hj
  rw [Nat.add_assoc,keep _ (nodesFrame _),← Nat.add_assoc]
  exact ready j hj

private theorem exec_operand (rom : Checked prog) (lim : slot = 15 ∨ slot = 16)
    (ord : pc+23 < Goldilocks.order) (small : i < Goldilocks.order)
    (code : CodeAt prog pc (operand slot)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+23)
      (fun s => s.mem (t 12) = cell i)
      (fun s u => (∃ j < i, u.mem (t slot) = cell j) ∧
        MemAgreeOn (fun a => regular a ∧ a ≠ t slot) s.mem u.mem) := by
  obtain ⟨rd,test⟩ := codeAt_split code (n := 6) rfl
  have addr : t slot < Goldilocks.order := by rcases lim with rfl|rfl <;> decide
  intro f s hp idx run
  obtain ⟨g,u,hg,hu,pu,⟨val,_,mu⟩,ru⟩ := exec_scalar addr rd f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,⟨lt,_,keep⟩,rv⟩ :=
    exec_emitAssertLtAddr rom.sub.failTrap rom.sub.assertOrd ord addr (by decide)
      (by decide) rom.sub.cAssertU32Lt test g u pu trivial ru
  rw [mu,memWrite_same,memWrite_ne (by rcases lim with rfl|rfl <;> decide),idx] at lt
  change val.toNat < (Goldilocks.ofNat i).toNat at lt
  rw [gl_toNat_ofNat_of_lt small] at lt
  refine ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨⟨val.toNat,lt,?_⟩,?_⟩,rv⟩
  · rw [keep _ (by rcases lim with rfl|rfl <;> decide),mu,memWrite_same,cell,gl_ofNat_toNat]
  · intro a ha
    obtain ⟨_,_,a0,a1,_⟩ := regular_neq ha.1
    rw [keep _ ⟨a0,a1⟩,mu,memWrite_ne ha.2]

private theorem exec_degree (lim : slot = 15 ∨ slot = 16) (idx : a < i)
    (span : Hop3ProdRam.nodeMeta+nodeCur+i < Goldilocks.order)
    (code : CodeAt prog pc (degree slot)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+12)
      (fun s => s.mem (t 1) = cell nodeCur ∧ s.mem (t slot) = cell a ∧ Degrees s.mem nodeCur i)
      (fun s u => u.mem = s.mem ∧ u.r0.toNat < 1024) := by
  obtain ⟨base,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨mov,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨rd,ops⟩ := codeAt_split c2 (n := 3) rfl
  intro f s hp ⟨cur,operandVal,ready⟩ run
  obtain ⟨f1,s1,hf1,hs1,p1,e1,r1⟩ := exec_emitLoadAbs (by decide) base f s hp trivial run
  obtain ⟨f2,s2,hf2,hs2,p2,e2,r2⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) f1 s1 p1 trivial r1
  obtain ⟨f3,s3,hf3,hs3,p3,e3,r3⟩ :=
    exec_emitLoadAbs (by rcases lim with rfl|rfl <;> decide) rd f2 s2 p2 trivial r2
  obtain ⟨f4,s4,hf4,hs4,p4,e4,r4⟩ :=
    exec_addR 2 (by decide) (codeAt_head ops) f3 s3 p3 trivial r3
  obtain ⟨f5,s5,hf5,hs5,p5,e5,r5⟩ :=
    exec_addi Hop3ProdRam.nodeMeta (ops 1 (by decide)) f4 s4 p4 trivial r4
  obtain ⟨f6,s6,hf6,hs6,p6,e6,r6⟩ :=
    exec_movFromR0 1 (by decide) (ops 2 (by decide)) f5 s5 p5 trivial r5
  obtain ⟨f7,s7,hf7,hs7,p7,⟨_,e7⟩,r7⟩ :=
    exec_loadMem (off := 0) (ops 3 (by decide)) f6 s6 p6 trivial r6
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_ext5GetLimb 4 (by decide) (ops 4 (by decide)) f7 s7 p7 trivial r7
  have addr : (s6.r1.add (Goldilocks.ofNat 0)).toNat = Hop3ProdRam.nodeMeta+nodeCur+a := by
    simp only [e6,e5,e4,e3,e2,e1,VmState.setReg,VmState.getReg,cur,operandVal,
      cell,GoldilocksExt5.embed,gl_add_ofNat_eq,Nat.add_zero]
    rw [gl_toNat_ofNat_of_lt (by omega)]
    omega
  rw [addr] at e7
  have m6 : s6.mem = s.mem := by rw [e6,e5,e4,e3,e2,e1]; rfl
  exact ⟨g,u,by omega,by omega,pu,by rw [eu,e7,m6]; exact ⟨rfl,ready a idx⟩,ru⟩

private theorem save_degree {dst : Nat} (lim : slot = 15 ∨ slot = 16) (idx : a < i)
    (span : Hop3ProdRam.nodeMeta+nodeCur+i < Goldilocks.order) (dstOrd : dst < Goldilocks.order)
    (code : CodeAt prog pc (saveDegree slot dst)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+17)
      (fun s => s.mem (t 1) = cell nodeCur ∧ s.mem (t slot) = cell a ∧ Degrees s.mem nodeCur i)
      (fun s u => ∃ degree < 1024, u.mem = memWrite s.mem dst (cell degree)) := by
  obtain ⟨ld,put⟩ := codeAt_split code (n := 12) rfl
  intro f s hp input run
  obtain ⟨g,u,hg,hu,pu,⟨mu,small⟩,ru⟩ :=
    exec_degree lim idx span ld f s hp input run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_emitStoreR0Abs dstOrd put g u pu trivial ru
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,
    ⟨u.r0.toNat,small,by rw [ev,mu,cell,gl_ofNat_toNat]⟩,rv⟩

private theorem exec_binary (rom : Checked prog)
    (span : Hop3ProdRam.nodeMeta+nodeCur+i < Goldilocks.order)
    (ord : pc+46 < Goldilocks.order) (code : CodeAt prog pc binary) :
    ExecLeadsP prog pubIo memSize tape pc (pc+63)
      (fun s => s.mem (t 1) = cell nodeCur ∧ s.mem (t 12) = cell i ∧ Degrees s.mem nodeCur i)
      (fun s u => (∃ a < i, u.mem (t 15) = cell a) ∧ (∃ b < i, u.mem (t 16) = cell b) ∧
        (u.mem StdRam.S0).c0.toNat < 1024 ∧ MemAgreeOn argsFrame s.mem u.mem) := by
  obtain ⟨first,c1⟩ := codeAt_split code (n := 23) rfl
  obtain ⟨second,load⟩ := codeAt_split c1 (n := 23) rfl
  intro f s hp ⟨cur,idx,ready⟩ run
  have small : i < Goldilocks.order := by omega
  obtain ⟨g,u,hg,hu,pu,⟨⟨a,ha,ma⟩,app⟩,ru⟩ :=
    exec_operand rom (.inl rfl) (by omega) small first f s hp idx run
  obtain ⟨j,v,hj,hv,pv,⟨⟨b,hb,mb⟩,app'⟩,rv⟩ :=
    exec_operand rom (.inr rfl) ord small second g u pu
      ((app _ ⟨regular_tmp _,by decide⟩).trans idx) ru
  have same : MemAgreeOn argsFrame s.mem v.mem :=
    fun q hq => (app' _ ⟨hq.1,hq.2.2⟩).trans (app _ ⟨hq.1,hq.2.1⟩)
  have firstVal := (app' _ ⟨regular_tmp _,by decide⟩).trans ma
  obtain ⟨k,w,hk,hw,pw,⟨deg,hd,mw⟩,rw'⟩ :=
    save_degree (.inl rfl) ha span (by decide) load j v pv
      ⟨(same _ ⟨regular_tmp _,by decide⟩).trans cur,firstVal,degrees_keep same ready⟩ rv
  refine ⟨k,w,by omega,by omega,pw,⟨⟨a,ha,?_⟩,⟨b,hb,?_⟩,?_,?_⟩,rw'⟩
  · rw [mw,memWrite_ne (by decide),firstVal]
  · rw [mw,memWrite_ne (by decide),mb]
  · rw [mw,memWrite_same]
    change (Goldilocks.ofNat deg).toNat < _
    rw [gl_toNat_ofNat_of_lt (hd.trans (by decide))]
    exact hd
  · intro q hq
    rw [mw,memWrite_ne (regular_neq hq.1).1,same _ hq]

end Nodes

namespace Nodes

private def degFrame (q : Nat) : Prop := regular q ∧ q ≠ t 18

private theorem choose_degree {src : Nat} (small : src < Goldilocks.order)
    (code : CodeAt prog pc (copy src (t 18) ++ finish)) :
    ExecLeadsP prog pubIo memSize tape pc 2317 (fun s => (s.mem src).c0.toNat < 1024)
      (fun s u => (u.mem (t 18)).c0.toNat < 1024 ∧ MemAgreeOn degFrame s.mem u.mem) := by
  obtain ⟨save,jump⟩ := codeAt_split code (n := 8) rfl
  intro f s hp valid run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    Initialize.exec_copy small (by decide) save f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ :=
    exec_jmp (target := 2317) (by decide) (codeAt_head jump) g u pu trivial ru
  have mv : v.mem = u.mem := by rw [ev]
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,
    ⟨by rw [mv,mu,memWrite_same]; exact valid,fun q hq => by rw [mv,mu,memWrite_ne hq.2]⟩,rv⟩

private theorem exec_larger (rom : Checked prog) (code : CodeAt prog 2134 larger) :
    ExecLeadsP prog pubIo memSize tape 2134 2317
      (fun s => (s.mem StdRam.S0).c0.toNat < 1024 ∧ (s.mem StdRam.S1).c0.toNat < 1024)
      (fun s u => (u.mem (t 18)).c0.toNat < 1024 ∧ MemAgreeOn degFrame s.mem u.mem) := by
  obtain ⟨a,c1⟩ := codeAt_split code (n := 8) rfl
  obtain ⟨b,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨jal,c3⟩ := codeAt_split c2 (n := 1) rfl
  obtain ⟨load,c4⟩ := codeAt_split c3 (n := 3) rfl
  obtain ⟨test,c5⟩ := codeAt_split c4 (n := 4) rfl
  obtain ⟨right,left⟩ := codeAt_split c5 (n := 9) rfl
  intro f s hp ⟨aSmall,bSmall⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := Initialize.exec_copy (by decide) (by decide) a f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,mv,rv⟩ := Initialize.exec_copy (by decide) (by decide) b g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_jal (target := pcs.u32LtBoolPc) (by decide)
    (codeAt_head jal) j v pv trivial rv
  have mw : w.mem = v.mem := by rw [ew]
  obtain ⟨l,z,hl,hz,pz,⟨mz,_⟩,rz⟩ :=
    exec_subH3U32LtBool (retPc := 2151) (by decide) (by decide) rom.sub.cU32LtBool k w pw
      ⟨by rw [ew],
       by rw [mw,mv,memWrite_ne (by decide),mu,memWrite_same]; exact aSmall.trans (by decide),
       by rw [mw,mv,memWrite_same,mu,memWrite_ne (by decide)]; exact bSmall.trans (by decide)⟩ rw'
  obtain ⟨r,x,hr,hx,px,ex,rx⟩ := exec_emitLoadAbs (by decide) load l z pz trivial rz
  obtain ⟨t',y,ht,hy,ry,jump⟩ := exec_emitBeqImm_split (by decide) test px rx
  have same (q : Nat) (hq : q ≠ Ram.RET0 ∧ q ≠ Ram.ARG0 ∧ q ≠ Ram.ARG1) : x.mem q = s.mem q := by
    have mx : x.mem = z.mem := by rw [ex]
    rw [mx,mz,memWrite_ne hq.1,mw,mv,memWrite_ne hq.2.2,mu,memWrite_ne hq.2.1]
  have app : MemAgreeOn degFrame s.mem x.mem := by
    intro q hq
    obtain ⟨_,_,a0,a1,result⟩ := regular_neq hq.1
    exact same _ ⟨result,a0,a1⟩
  rcases jump with ⟨_,ey⟩ | ⟨_,ey⟩
  · obtain ⟨b',q,hb,hq,pq,⟨deg,keep⟩,rq⟩ := choose_degree (by decide) left t' y (by rw [ey])
      (by dsimp only; have m : y.mem = x.mem := by rw [ey]
          rw [m,same _ (by decide)]; exact aSmall) ry
    have m : y.mem = x.mem := by rw [ey]
    rw [m] at keep
    exact ⟨b',q,by omega,by omega,pq,⟨deg,memAgreeOn_trans app keep⟩,rq⟩
  · obtain ⟨b',q,hb,hq,pq,⟨deg,keep⟩,rq⟩ := choose_degree (by decide) right t' y (by rw [ey])
      (by dsimp only; have m : y.mem = x.mem := by rw [ey]
          rw [m,same _ (by decide)]; exact bSmall) ry
    have m : y.mem = x.mem := by rw [ey]
    rw [m] at keep
    exact ⟨b',q,by omega,by omega,pq,⟨deg,memAgreeOn_trans app keep⟩,rq⟩

private theorem exec_mul_tail (rom : Checked prog)
    (code : CodeAt prog 2251 ([insMovFromR0 2] ++
      (emitLoadAbs StdRam.S0 ++ ([insAddR 2] ++ (emitStoreR0Abs (t 18) ++
        (emitAssertLtImm pcs.assertU32LtPc (t 18) 1024 ++ finish)))))) :
    ExecLeadsP prog pubIo memSize tape 2251 2317 (fun _ => True)
      (fun s u => (u.mem (t 18)).c0.toNat < 1024 ∧ MemAgreeOn degFrame s.mem u.mem) := by
  obtain ⟨mov,c1⟩ := codeAt_split code (n := 1) rfl
  obtain ⟨load,c2⟩ := codeAt_split c1 (n := 3) rfl
  obtain ⟨add,c3⟩ := codeAt_split c2 (n := 1) rfl
  obtain ⟨store,c4⟩ := codeAt_split c3 (n := 5) rfl
  obtain ⟨test,jump⟩ := codeAt_split c4 (n := 15) rfl
  intro f s hp _ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_movFromR0 2 (by decide) (codeAt_head mov) f s hp trivial run
  obtain ⟨j,v,hj,hv,pv,ev,rv⟩ := exec_emitLoadAbs (by decide) load g u pu trivial ru
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_addR 2 (by decide) (codeAt_head add) j v pv trivial rv
  obtain ⟨l,z,hl,hz,pz,ez,rz⟩ := exec_emitStoreR0Abs (by decide) store k w pw trivial rw'
  obtain ⟨r,x,hr,hx,px,⟨bound,app⟩,rx⟩ :=
    exec_emitAssertLtImm rom.sub.failTrap rom.sub.assertOrd (by decide) (by decide)
      (by decide) rom.sub.cAssertU32Lt test l z pz trivial rz
  obtain ⟨b,y,hb,hy,py,ey,ry⟩ := exec_jmp (target := 2317) (by decide) (codeAt_head jump) r x px trivial rx
  have my : y.mem = x.mem := by rw [ey]
  have mz : z.mem = memWrite s.mem (t 18) (GoldilocksExt5.embed w.r0) := by
    rw [ez,ew,ev,eu]; rfl
  refine ⟨b,y,by omega,by omega,py,⟨by rw [my,app _ (by decide)]; exact bound,?_⟩,ry⟩
  intro q hq
  obtain ⟨_,_,a0,a1,_⟩ := regular_neq hq.1
  rw [my,app _ ⟨a0,a1⟩,mz,memWrite_ne hq.2]

end Nodes

namespace Nodes

private theorem exec_add_deg {a : Nat} (rom : Checked prog)
    (span : Hop3ProdRam.nodeMeta+nodeCur+i < Goldilocks.order) (ref : a < i) :
    ExecLeadsP prog pubIo memSize tape 2117 2317
      (fun s => s.mem (t 1) = cell nodeCur ∧ s.mem (t 16) = cell a ∧ Degrees s.mem nodeCur i ∧
        (s.mem StdRam.S0).c0.toNat < 1024)
      (fun s u => (u.mem (t 18)).c0.toNat < 1024 ∧ MemAgreeOn degFrame s.mem u.mem) := by
  obtain ⟨load,last⟩ := codeAt_split (codeAt_append_right rom.addAt) (n := 17) rfl
  intro f s hp ⟨cur,arg,ready,bound⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨deg,small,mu⟩,ru⟩ :=
    save_degree (pc := 2117) (.inr rfl) ref span (by decide) load f s hp ⟨cur,arg,ready⟩ run
  have size : (u.mem StdRam.S1).c0.toNat < 1024 := by
    rw [mu,memWrite_same]
    change (Goldilocks.ofNat deg).toNat < _
    rw [gl_toNat_ofNat_of_lt (small.trans (by decide))]
    exact small
  obtain ⟨j,v,hj,hv,pv,⟨lim,app⟩,rv⟩ := exec_larger rom last g u pu
    ⟨by rw [mu,memWrite_ne (by decide)]; exact bound,size⟩ ru
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,
    ⟨lim,fun q hq => by rw [app _ hq,mu,memWrite_ne (regular_neq hq.1).2.1]⟩,rv⟩

private theorem exec_mul_deg {a : Nat} (rom : Checked prog)
    (span : Hop3ProdRam.nodeMeta+nodeCur+i < Goldilocks.order) (ref : a < i) :
    ExecLeadsP prog pubIo memSize tape 2239 2317
      (fun s => s.mem (t 1) = cell nodeCur ∧ s.mem (t 16) = cell a ∧ Degrees s.mem nodeCur i)
      (fun s u => (u.mem (t 18)).c0.toNat < 1024 ∧ MemAgreeOn degFrame s.mem u.mem) := by
  obtain ⟨load,last⟩ := codeAt_split (codeAt_append_right rom.mulAt) (n := 12) rfl
  intro f s hp input run
  obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ :=
    exec_degree (pc := 2239) (.inr rfl) ref span load f s hp input run
  obtain ⟨j,v,hj,hv,pv,⟨lim,app⟩,rv⟩ := exec_mul_tail rom last g u pu trivial ru
  rw [mu] at app
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨lim,app⟩,rv⟩

private theorem staged_binary {m : Mem} {a b tag n : Nat}
    (which : tag = 6 ∨ tag = 7 ∨ tag = 8)
    (tagged : m (t 14) = cell tag) (left : m (t 15) = cell a) (right : m (t 16) = cell b)
    (la : a < Hop3ProdRam.maxNodes) (lb : b < Hop3ProdRam.maxNodes)
    (bound : (m (t 18)).c0.toNat < 1024) : staged m n := by
  have eq : (packed m).c4 = Goldilocks.ofNat (m (t 18)).c0.toNat := (gl_ofNat_toNat _).symm
  have one : (packed m).c1 = Goldilocks.ofNat a := congrArg GoldilocksExt5.c0 left
  have two : (packed m).c2 = Goldilocks.ofNat b := congrArg GoldilocksExt5.c0 right
  have tg : (packed m).c0 = Goldilocks.ofNat tag := congrArg GoldilocksExt5.c0 tagged
  rcases which with rfl|rfl|rfl
  · exact ⟨.add a b,_,.inl ⟨eq,bound,tg,one,two,la,lb⟩,trivial⟩
  · exact ⟨.sub a b,_,.inl ⟨eq,bound,tg,one,two,la,lb⟩,trivial⟩
  · exact ⟨.mul a b,_,.inl ⟨eq,bound,tg,one,two,la,lb⟩,trivial⟩

private theorem exec_arith {tag n : Nat} (rom : Checked prog)
    (span : Hop3ProdRam.nodeMeta+nodeCur+i < Goldilocks.order)
    (which : tag = 6 ∨ tag = 7 ∨ tag = 8) :
    ExecLeadsP prog pubIo memSize tape (if tag = 8 then 2176 else 2054) 2317
      (fun s => s.mem (t 14) = cell tag ∧ s.mem (t 1) = cell nodeCur ∧
        s.mem (t 12) = cell i ∧ Degrees s.mem nodeCur i)
      (fun s u => stagedAt u.mem n i ∧ MemAgreeOn frame s.mem u.mem) := by
  let start := if tag = 8 then 2176 else 2054
  have code : CodeAt prog start binary := by
    unfold start
    split
    · exact codeAt_append_left rom.mulAt
    · exact codeAt_append_left rom.addAt
  intro f s hp ⟨tagged,cur,index,ready⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨⟨a,ha,left⟩,⟨b,hb,right⟩,degree,keep⟩,ru⟩ :=
    exec_binary rom span (by unfold start; split <;> decide) code f s hp ⟨cur,index,ready⟩ run
  have off : u.mem (t 1) = cell nodeCur := (keep _ (by unfold argsFrame regular; decide)).trans cur
  have live := degrees_keep keep ready
  have tail : ExecLeadsP prog pubIo memSize tape (start+63) 2317
      (fun z => z.mem (t 1) = cell nodeCur ∧ z.mem (t 16) = cell b ∧ Degrees z.mem nodeCur i ∧
        (z.mem StdRam.S0).c0.toNat < 1024)
      (fun z v => (v.mem (t 18)).c0.toNat < 1024 ∧ MemAgreeOn degFrame z.mem v.mem) := by
    unfold start
    split
    · intro steps z pz ⟨v1,v2,v3,_⟩ rz
      exact exec_mul_deg rom span hb steps z pz ⟨v1,v2,v3⟩ rz
    · exact exec_add_deg rom span hb
  obtain ⟨j,v,hj,hv,pv,⟨small,app⟩,rv⟩ := tail g u pu ⟨off,right,live,degree⟩ ru
  refine ⟨j,v,hj.trans hg,hu.trans hv,pv,
    ⟨⟨small,fun low => staged_binary (a := a) (b := b) which ?_ ?_ ?_
      (ha.trans low) (hb.trans low) small⟩,?_⟩,rv⟩
  · rw [app _ (by unfold degFrame regular; decide),keep _ (by unfold argsFrame regular; decide),tagged]
  · rw [app _ (by unfold degFrame regular; decide),left]
  · rw [app _ (by unfold degFrame regular; decide),right]
  · intro q hq
    rw [app _ ⟨hq.1,outside_tmp hq (by decide) (by decide)⟩,
        keep _ ⟨hq.1,outside_tmp hq (by decide) (by decide),outside_tmp hq (by decide) (by decide)⟩]

private theorem exec_neg {n : Nat} (rom : Checked prog) (span : Hop3ProdRam.nodeMeta+nodeCur+i < Goldilocks.order) :
    ExecLeadsP prog pubIo memSize tape 2277 2317
      (fun s => s.mem (t 14) = cell 9 ∧ s.mem (t 1) = cell nodeCur ∧
        s.mem (t 12) = cell i ∧ Degrees s.mem nodeCur i)
      (fun s u => stagedAt u.mem n i ∧ MemAgreeOn frame s.mem u.mem) := by
  obtain ⟨arg,read⟩ := codeAt_split rom.negAt (n := 23) rfl
  intro f s hp ⟨tag,cur,idx,ready⟩ run
  have small : i < Goldilocks.order := by omega
  obtain ⟨g,u,hg,hu,pu,⟨⟨a,ha,left⟩,app⟩,ru⟩ :=
    exec_operand rom (.inl rfl) (by decide) small arg f s hp idx run
  have same : MemAgreeOn argsFrame s.mem u.mem := fun q hq => app _ ⟨hq.1,hq.2.1⟩
  obtain ⟨j,v,hj,hv,pv,⟨degree,lim,mv⟩,rv⟩ :=
    save_degree (.inl rfl) ha span (by decide) read g u pu
      ⟨(same _ ⟨regular_tmp _,by decide⟩).trans cur,left,degrees_keep same ready⟩ ru
  refine ⟨j,v,hj.trans hg,hu.trans hv,pv,
    ⟨⟨?_,fun low => ⟨.neg a,degree,.inl ⟨?_,lim,?_,?_,ha.trans low⟩,trivial⟩⟩,?_⟩,rv⟩
  · change (v.mem (t 18)).c0.toNat < 1024
    rw [mv,memWrite_same]
    change (Goldilocks.ofNat degree).toNat < 1024
    rwa [gl_toNat_ofNat_of_lt (lim.trans (by decide))]
  · change (v.mem (t 18)).c0 = _
    rw [mv,memWrite_same]; rfl
  · change (v.mem (t 14)).c0 = _
    rw [mv,memWrite_ne (by decide),app _ ⟨regular_tmp _,by decide⟩,tag]; rfl
  · change (v.mem (t 15)).c0 = _
    rw [mv,memWrite_ne (by decide),left]; rfl
  · intro q hq
    rw [mv,memWrite_ne (outside_tmp hq (by decide) (by decide)),
      app _ ⟨hq.1,outside_tmp hq (by decide) (by decide)⟩]

end Nodes

namespace Nodes

private theorem exec_arm {p : Nat × Nat} {n : Nat} (rom : Checked prog)
    (span : Hop3ProdRam.nodeMeta+nodeCur+i < Goldilocks.order) (cap : n ≤ Hop3ProdRam.maxConsts)
    (choice : p ∈ (0,1844)::arms) :
    ExecLeadsP prog pubIo memSize tape p.2 2317
      (fun s => Widths s.mem ci h ∧ s.mem (t 1) = cell nodeCur ∧ s.mem (t 2) = cell n ∧
        s.mem (t 12) = cell i ∧ s.mem (t 14) = cell p.1 ∧ s.mem (t 18) = cell 0 ∧
        Degrees s.mem nodeCur i)
      (fun s u => stagedOut n i s.mem u.mem) := by
  intro f s hp ⟨width,cur,num,index,tag,zero,ready⟩ run
  simp only [arms,List.mem_cons,List.not_mem_nil,or_false] at choice
  rcases choice with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exec_const rom cap f s hp ⟨num,tag,zero⟩ run
  · obtain ⟨g,u,hg,hu,pu,⟨⟨col,_,raw⟩,app⟩,ru⟩ :=
      exec_var (ci := ci) (h := h) rom f s hp ⟨width,tag⟩ run
    exact ⟨g,u,hg,hu,pu,nonconst cap num app (stagedAt_of_staged ⟨.var col,1,raw,trivial⟩),ru⟩
  · obtain ⟨g,u,hg,hu,pu,⟨⟨j,raw⟩,app⟩,ru⟩ := exec_public rom f s hp ⟨tag,zero⟩ run
    exact ⟨g,u,hg,hu,pu,nonconst cap num app (stagedAt_of_staged ⟨.pub j,0,.inl raw,trivial⟩),ru⟩
  · obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := exec_edge rom f s hp trivial run
    have app : MemAgreeOn frame s.mem u.mem :=
      fun a ha => by rw [mu,memWrite_ne (outside_tmp ha (by decide) (by decide))]
    refine ⟨g,u,hg,hu,pu,nonconst cap num app (stagedAt_of_staged ⟨.isFirstRow,1,.inl ⟨?_,by decide,?_⟩,trivial⟩),ru⟩
    · change (u.mem (t 18)).c0 = _
      rw [mu,memWrite_same]; rfl
    · change (u.mem (t 14)).c0 = _
      rw [mu,memWrite_ne (by decide),tag]; rfl
  · obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := exec_edge rom f s hp trivial run
    have app : MemAgreeOn frame s.mem u.mem :=
      fun a ha => by rw [mu,memWrite_ne (outside_tmp ha (by decide) (by decide))]
    refine ⟨g,u,hg,hu,pu,nonconst cap num app (stagedAt_of_staged ⟨.isLastRow,1,.inl ⟨?_,by decide,?_⟩,trivial⟩),ru⟩
    · change (u.mem (t 18)).c0 = _
      rw [mu,memWrite_same]; rfl
    · change (u.mem (t 14)).c0 = _
      rw [mu,memWrite_ne (by decide),tag]; rfl
  · obtain ⟨g,u,hg,hu,pu,mu,ru⟩ := exec_trans rom f s hp trivial run
    have app : MemAgreeOn frame s.mem u.mem := fun a _ => congrFun mu a
    refine ⟨g,u,hg,hu,pu,nonconst cap num app (stagedAt_of_staged ⟨.isTransition,0,.inl ⟨?_,by decide,?_⟩,trivial⟩),ru⟩
    · change (u.mem (t 18)).c0 = _
      rw [mu,zero]; rfl
    · change (u.mem (t 14)).c0 = _
      rw [mu,tag]; rfl
  · obtain ⟨g,u,hg,hu,pu,⟨valid,app⟩,ru⟩ :=
      exec_arith (tag := 6) (n := n) rom span (by decide) f s hp ⟨tag,cur,index,ready⟩ run
    exact ⟨g,u,hg,hu,pu,nonconst cap num app valid,ru⟩
  · obtain ⟨g,u,hg,hu,pu,⟨valid,app⟩,ru⟩ :=
      exec_arith (tag := 7) (n := n) rom span (by decide) f s hp ⟨tag,cur,index,ready⟩ run
    exact ⟨g,u,hg,hu,pu,nonconst cap num app valid,ru⟩
  · obtain ⟨g,u,hg,hu,pu,⟨valid,app⟩,ru⟩ :=
      exec_arith (tag := 8) (n := n) rom span (by decide) f s hp ⟨tag,cur,index,ready⟩ run
    exact ⟨g,u,hg,hu,pu,nonconst cap num app valid,ru⟩
  · obtain ⟨g,u,hg,hu,pu,⟨valid,app⟩,ru⟩ :=
      exec_neg (n := n) rom span f s hp ⟨tag,cur,index,ready⟩ run
    exact ⟨g,u,hg,hu,pu,nonconst cap num app valid,ru⟩

private theorem width_keep {m m' : Mem} (app : MemAgreeOn frame m m') (w : Widths m ci h) :
    Widths m' ci h := by
  have cm (off : Nat) : frame (Hop3ProdRam.circMeta+16*ci+off) := by
    unfold frame regular Hop3ProdRam.tBase StdRam.APP_BASE Hop3ProdRam.circMeta
    omega
  exact ⟨w.index,w.prep_le,w.main_le,(app _ (by unfold frame regular; decide)).trans w.mem_ci,
    (app _ (cm _)).trans w.prep,(app _ (cm _)).trans w.main⟩

private theorem exec_dispatch {n : Nat} (rom : Checked prog)
    (span : Hop3ProdRam.nodeMeta+nodeCur+i < Goldilocks.order) (cap : n ≤ Hop3ProdRam.maxConsts) :
    ExecLeadsP prog pubIo memSize tape 1813 2317
      (fun s => s.r1 = Goldilocks.ofNat 0 ∧ Widths s.mem ci h ∧ s.mem (t 1) = cell nodeCur ∧
        s.mem (t 2) = cell n ∧ s.mem (t 12) = cell i ∧ Degrees s.mem nodeCur i)
      (fun s u => stagedOut n i s.mem u.mem) := by
  intro f s hp ⟨zero,width,cur,num,index,ready⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨zu,tag,deg,keep⟩,ru⟩ := exec_tag rom.tagAt f s hp zero run
  obtain ⟨j,v,p,hj,hv,choice,pv,eq,mv,rv⟩ := dispatch rom pu zu ru
  have app : MemAgreeOn frame s.mem v.mem := by
    intro a ha
    rw [mv,keep _ (by unfold frame at ha; unfold t Hop3ProdRam.t; omega)]
  have old : Degrees v.mem nodeCur i := by
    intro b hb
    rw [app _ (by unfold frame regular Hop3ProdRam.nodeMeta StdRam.APP_BASE Hop3ProdRam.tBase; omega)]
    exact ready b hb
  obtain ⟨k,w,hk,hw,pw,⟨n',le,lim,count,staged',scalarWrite,app'⟩,rw'⟩ :=
    exec_arm (ci := ci) (h := h) rom span cap choice j v pv
      ⟨width_keep app width,by rw [app _ (by unfold frame regular; decide),cur],
       by rw [app _ (by unfold frame regular; decide),num],
       by rw [app _ (by unfold frame regular; decide),index],by rw [mv,tag,eq],by rw [mv,deg],old⟩ rv
  exact ⟨k,w,by omega,by omega,pw,⟨n',le,lim,count,staged',scalarWrite,
    fun a ha => (app' _ ha).trans (app _ ha.1)⟩,rw'⟩

private theorem exec_begin {n : Nat} {len : Goldilocks} (rom : Checked prog)
    (span : Hop3ProdRam.nodeMeta+nodeCur+i < Goldilocks.order) (cap : n ≤ Hop3ProdRam.maxConsts)
    (more : i < len.toNat) :
    ExecLeadsP prog pubIo memSize tape 1791 2317
      (fun s => Widths s.mem ci h ∧ s.mem (t 1) = cell nodeCur ∧
        s.mem (t 2) = cell n ∧ s.mem (t 12) = cell i ∧
        s.mem StdRam.S8 = GoldilocksExt5.embed len ∧ Degrees s.mem nodeCur i)
      (fun s u => stagedOut n i s.mem u.mem) := by
  intro f s hp ⟨width,cur,num,index,length,ready⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,zero,_⟩,ru⟩ :=
    exec_guard (len := len) rom (more.trans (gl_toNat_lt_order _)) f s hp ⟨index,length⟩ run
  rw [ite_eq_right (Nat.ne_of_lt more)] at pu
  obtain ⟨j,v,hj,hv,pv,⟨mv,zv⟩,rv⟩ := exec_prefix rom g u pu zero ru
  have app : MemAgreeOn frame s.mem v.mem := by
    intro a ha
    rw [mv,memWrite_ne (outside_tmp ha (by decide) (by decide)),mu]
  have old : Degrees v.mem nodeCur i := by
    intro b hb
    rw [app _ (by unfold frame regular Hop3ProdRam.nodeMeta StdRam.APP_BASE Hop3ProdRam.tBase; omega)]
    exact ready b hb
  obtain ⟨k,w,hk,hw,pw,⟨n',le,lim,count,valid,scalarWrite,app'⟩,rw'⟩ :=
    exec_dispatch (ci := ci) (h := h) rom span cap j v pv
      ⟨zv,width_keep app width,by rw [app _ (by unfold frame regular; decide),cur],
       by rw [app _ (by unfold frame regular; decide),num],
       by rw [app _ (by unfold frame regular; decide),index],old⟩ rv
  exact ⟨k,w,by omega,by omega,pw,⟨n',le,lim,count,valid,scalarWrite,
    fun a ha => (app' _ ha).trans (app _ ha.1)⟩,rw'⟩

end Nodes

namespace Nodes

/-- A node table with references to the allocated portion of the constant
pool. This allocation bound ensures that appending a literal cannot
replace a previous node's value. -/
def Table (m : Nat → GoldilocksExt5) (nodeCur constants : Nat) (xs : Array (Node Goldilocks)) : Prop :=
  ∀ j (hj : j < xs.size),
    let v := m (Hop3ProdRam.nodeMeta+nodeCur+j)
    ∃ d, Decoded m v (xs[j]'hj) d ∧ literalBound v (xs[j]'hj) constants

/-- Only the indexed node range, allocated literal range, two cursors and
the staging cells can change in application RAM. -/
def rangeFrame (nodeCur start stop n n' a : Nat) : Prop :=
  frame a ∧ a ≠ t 12 ∧ a ≠ t 2 ∧
  ¬ (Hop3ProdRam.nodeMeta+nodeCur+start ≤ a ∧ a < Hop3ProdRam.nodeMeta+nodeCur+stop) ∧
  ¬ (Hop3ProdRam.constPool+n ≤ a ∧ a < Hop3ProdRam.constPool+n')

variable {n n' : Nat} {xs : Array (Node Goldilocks)}

private theorem Table.degrees {m : Mem} (valid : Table m nodeCur n xs) :
    Degrees m nodeCur xs.size := by
  intro j hj
  obtain ⟨_,raw,_⟩ := valid j hj
  exact raw.degree

private theorem move_cell {m m' : Mem} {v : GoldilocksExt5} {nd : Node Goldilocks} {d : Nat}
    (valid : Decoded m v nd d) (bound : literalBound v nd n) (le : n ≤ n')
    (keep : ∀ j < n, m' (Hop3ProdRam.constPool+j) = m (Hop3ProdRam.constPool+j)) :
    Decoded m' v nd d ∧ literalBound v nd n' := by
  rcases valid with ready|⟨next,col,rfl,lim,rfl,rfl⟩
  · cases nd with
    | const x =>
      obtain ⟨deg,small,tag,j,hj,idx,val⟩ := ready
      have index : v.c1.toNat = j := by
        rw [idx,gl_toNat_ofNat_of_lt (hj.trans (by decide))]
      change v.c1.toNat < n at bound
      exact ⟨.inl ⟨deg,small,tag,j,hj,idx,by rw [keep _ (index ▸ bound),val]⟩,bound.trans_le le⟩
    | _ => exact ⟨.inl ready,trivial⟩
  · exact ⟨.inr ⟨next,col,rfl,lim,rfl,rfl⟩,trivial⟩

private theorem extend {m m' : Mem} {nd : Node Goldilocks} {d : Nat}
    (span : nodeCur+xs.size < Hop3ProdRam.maxNodes) (le : n ≤ n')
    (tab : Table m nodeCur n xs) (app : MemAgreeOn (rangeFrame nodeCur xs.size (xs.size+1) n n') m m')
    (valid : Decoded m' (m' (Hop3ProdRam.nodeMeta+nodeCur+xs.size)) nd d)
    (bound : literalBound (m' (Hop3ProdRam.nodeMeta+nodeCur+xs.size)) nd n') :
    Table m' nodeCur n' (xs.push nd) := by
  unfold Hop3ProdRam.maxNodes at span
  intro j hj
  rw [Array.size_push] at hj
  dsimp only
  by_cases prior : j < xs.size
  · obtain ⟨deg,raw,lit⟩ := tab j prior
    have old : rangeFrame nodeCur xs.size (xs.size+1) n n' (Hop3ProdRam.nodeMeta+nodeCur+j) := by
      unfold rangeFrame frame regular t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeMeta
        Hop3ProdRam.constPool StdRam.APP_BASE
      omega
    rw [Array.getElem_push_lt prior,app _ old]
    refine ⟨deg,move_cell raw lit le ?_⟩
    intro k hk
    apply app
    unfold rangeFrame frame regular t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeMeta
      Hop3ProdRam.constPool StdRam.APP_BASE
    omega
  · have eq : j = xs.size := by omega
    subst j
    rw [Array.getElem_push_eq]
    exact ⟨d,valid,bound⟩

private theorem exec_step {len : Goldilocks} (rom : Checked prog)
    (span : nodeCur+xs.size < Hop3ProdRam.maxNodes) (cap : n ≤ Hop3ProdRam.maxConsts)
    (more : xs.size < len.toNat) :
    ExecLeadsP prog pubIo memSize tape 1791 1791
      (fun s => Widths s.mem ci h ∧ s.mem (t 1) = cell nodeCur ∧
        s.mem (t 2) = cell n ∧ s.mem (t 12) = cell xs.size ∧
        s.mem StdRam.S8 = GoldilocksExt5.embed len ∧ Table s.mem nodeCur n xs)
      (fun s u => ∃ n' nd, n ≤ n' ∧ n' ≤ Hop3ProdRam.maxConsts ∧ u.mem (t 2) = cell n' ∧
        u.mem (t 12) = cell (xs.size+1) ∧ Table u.mem nodeCur n' (xs.push nd) ∧
        MemAgreeOn (rangeFrame nodeCur xs.size (xs.size+1) n n') s.mem u.mem) := by
  intro f s hp ⟨width,cur,num,idx,length,tab⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨n',le,lim,count,⟨_,data⟩,_,app⟩,ru⟩ :=
    exec_begin (ci := ci) (h := h) rom (by
      unfold Hop3ProdRam.maxNodes at span
      unfold Hop3ProdRam.nodeMeta Goldilocks.order; omega) cap more f s hp
      ⟨width,cur,num,idx,length,tab.degrees⟩ run
  obtain ⟨nd,deg,raw,ref⟩ := data (by omega)
  unfold Hop3ProdRam.maxNodes at span
  have low (j : Nat) (hj : j < 13) (ne : j ≠ 2) : stagedFrame n n' (t j) := by
    unfold stagedFrame frame regular t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.constPool
      StdRam.APP_BASE
    omega
  obtain ⟨j,v,hj,hv,pv,⟨_,stored,new,app'⟩,rv⟩ :=
    store_packed (nodeCur := nodeCur) (i := xs.size) rom
      (by unfold Hop3ProdRam.nodeMeta Goldilocks.order; omega) g u pu
      ⟨by rw [app _ (low _ (by decide) (by decide)),cur],
       by rw [app _ (low _ (by decide) (by decide)),idx]⟩ ru
  have same : MemAgreeOn (rangeFrame nodeCur xs.size (xs.size+1) n n') s.mem v.mem := by
    intro a ha
    obtain ⟨p1,p2,p3,p4,p5⟩ := ha
    rw [app' _ ⟨p1,p2,by omega⟩,app _ ⟨p1,p3,p5⟩]
  have keep (k : Nat) (_ : k < n') :
      v.mem (Hop3ProdRam.constPool+k) = u.mem (Hop3ProdRam.constPool+k) := by
    apply app'
    unfold storedFrame frame regular t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeMeta
      Hop3ProdRam.constPool StdRam.APP_BASE
    omega
  obtain ⟨valid,bounded⟩ := move_cell raw ref le_rfl keep
  rw [← stored] at valid bounded
  have c2 : storedFrame nodeCur xs.size (t 2) := by
    unfold storedFrame frame regular t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeMeta
      StdRam.APP_BASE
    omega
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,
    ⟨n',nd,le,lim,(app' _ c2).trans count,new,extend span le tab same valid bounded,same⟩,rv⟩

end Nodes

namespace Nodes

variable {n n' start stop : Nat} {xs : Array (Node Goldilocks)}

private theorem stable_low {q : Nat} (small : q < 12) (ne : q ≠ 2) :
    rangeFrame nodeCur start stop n n' (t q) := by
  unfold rangeFrame frame regular t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeMeta
    Hop3ProdRam.constPool StdRam.APP_BASE
  omega

private theorem keep_widths {m m' : Mem}
    (app : MemAgreeOn (rangeFrame nodeCur start stop n n') m m') (width : Widths m ci h) :
    Widths m' ci h := by
  have metaOk (off : Nat) (small : off < 16) :
      rangeFrame nodeCur start stop n n' (Hop3ProdRam.circMeta+16*ci+off) := by
    have lower := width.index
    unfold Hop3ProdRam.maxCirc at lower
    unfold rangeFrame frame regular t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeMeta
      Hop3ProdRam.constPool StdRam.APP_BASE Hop3ProdRam.circMeta
    omega
  exact ⟨width.index,width.prep_le,width.main_le,
    (app _ (stable_low (by decide) (by decide))).trans width.mem_ci,
    (app _ (metaOk _ (by decide))).trans width.prep,(app _ (metaOk _ (by decide))).trans width.main⟩

private theorem keep_len : rangeFrame nodeCur start stop n n' StdRam.S8 := by
  unfold rangeFrame frame regular t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.nodeMeta
    Hop3ProdRam.constPool StdRam.S8
  omega

private theorem exec_loop (rom : Checked prog) (remaining : Nat)
    (span : nodeCur+h.nodeLenRaw.toNat ≤ Hop3ProdRam.maxNodes)
    (eq : xs.size+remaining = h.nodeLenRaw.toNat) (cap : n ≤ Hop3ProdRam.maxConsts) :
    ExecLeadsP prog pubIo memSize tape 1791 2359
      (fun s => Widths s.mem ci h ∧ s.mem (t 1) = cell nodeCur ∧
        s.mem (t 2) = cell n ∧ s.mem (t 12) = cell xs.size ∧
        s.mem StdRam.S8 = GoldilocksExt5.embed h.nodeLenRaw ∧ Table s.mem nodeCur n xs)
      (fun s u => ∃ n' ys, n ≤ n' ∧ n' ≤ Hop3ProdRam.maxConsts ∧ u.mem (t 2) = cell n' ∧
        u.mem (t 12) = cell h.nodeLenRaw.toNat ∧ ys.size = h.nodeLenRaw.toNat ∧
        Table u.mem nodeCur n' ys ∧
        MemAgreeOn (rangeFrame nodeCur xs.size h.nodeLenRaw.toNat n n') s.mem u.mem) := by
  induction remaining generalizing xs n with
  | zero =>
    intro f s hp ⟨_,_,count,idx,length,table⟩ run
    have full : xs.size = h.nodeLenRaw.toNat := eq
    rw [full] at idx
    obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ :=
      exec_guard (len := h.nodeLenRaw) rom (gl_toNat_lt_order _) f s hp ⟨idx,length⟩ run
    rw [ite_eq_left rfl] at pu
    refine ⟨g,u,hg,hu,pu,⟨n,xs,le_rfl,cap,?_,?_,full,?_,?_⟩,ru⟩
    all_goals rw [mu]
    exact count
    exact idx
    exact table
    exact memAgreeOn_refl
  | succ r ih =>
    intro f s hp input run
    have more : xs.size < h.nodeLenRaw.toNat := by omega
    obtain ⟨g,u,hg,hu,pu,⟨k,nd,le,lim,ctr,idx,tab,app⟩,ru⟩ :=
      exec_step (ci := ci) (h := h) rom (by omega) cap more f s hp input run
    have step : (xs.push nd).size = xs.size+1 := Array.size_push _
    obtain ⟨j,v,hj,hv,pv,⟨n',ys,le',lim',count,idx',size,final,kept⟩,rv⟩ :=
      ih (xs := xs.push nd) (n := k) (by omega) lim g u pu
        ⟨keep_widths app input.1,(app _ (stable_low (by decide) (by decide))).trans input.2.1,
          ctr,by rw [step]; exact idx,(app _ keep_len).trans input.2.2.2.2.1,tab⟩ ru
    refine ⟨j,v,hj.trans hg,hu.trans hv,pv,
      ⟨n',ys,le.trans le',lim',count,idx',size,final,?_⟩,rv⟩
    intro a ha
    obtain ⟨h1,h2,h3,h4,h5⟩ := ha
    rw [kept _ ⟨h1,h2,h3,by omega,by omega⟩,app _ ⟨h1,h2,h3,by omega,by omega⟩]

/-- A completed node table with all constants protected by its
allocation cursor and all stage-two column obligations retained. -/
structure Done (m : Nat → GoldilocksExt5) (nodeCur n : Nat) (h : P1CircHeaderRes)
    (xs : Array (Node Goldilocks)) : Prop where
  length : xs.size = h.nodeLenRaw.toNat
  span : nodeCur+xs.size ≤ Hop3ProdRam.maxNodes
  constants : n ≤ Hop3ProdRam.maxConsts
  counter : m (t 2) = cell n
  cursor : m (t 12) = cell xs.size
  cells : Table m nodeCur n xs

end Nodes

/-- Execute all ten node forms, including the empty-table exit. This
version takes the ordinary span bound for a general starting offset. -/
theorem ProductionRom.decode_nodes {count romB2Start n : Nat} {innerVk claimDig : Digest64}
    (ok : ProductionRom.checkNodes prog = true)
    (span : nodeCur+h.nodeLenRaw.toNat ≤ Hop3ProdRam.maxNodes) (cap : n ≤ Hop3ProdRam.maxConsts) :
    ExecLeadsP prog pubIo memSize tape 1791 2359
      (fun s => Entry.NodeState s.mem romB2Start innerVk claimDig fri count ci nodeCur ranked h ∧
        s.mem (t 2) = cell n)
      (fun s u => ∃ n' xs, n ≤ n' ∧ Done u.mem nodeCur n' h xs ∧
        MemAgreeOn (rangeFrame nodeCur 0 xs.size n n') s.mem u.mem) := by
  intro f s hp ⟨ready,num⟩ run
  have width : Widths s.mem ci h := ⟨ready.index_lt.trans_le ready.live.ncirc_le,
    ready.header.prep_le,ready.header.main_le,ready.mem_index,ready.header.prep_width,ready.header.main⟩
  obtain ⟨g,u,hg,hu,pu,⟨n',xs,le,lim,count',idx,size,tab,app⟩,ru⟩ :=
    exec_loop (ci := ci) (xs := #[]) (Nodes.checked ok) h.nodeLenRaw.toNat span
      (Nat.zero_add _) cap f s hp
      ⟨width,ready.mem_node,num,ready.zero,ready.node_len,fun _ h' => by simp at h'⟩ run
  exact ⟨g,u,hg,hu,pu,⟨n',xs,le,
    ⟨size,by rw [size]; exact span,lim,count',by rw [size]; exact idx,tab⟩,
    by rw [size]; exact app⟩,ru⟩

/-- The first circuit requires no extra span hypothesis or literal
allocation premise. Both come from the checked entry proof. -/
theorem ProductionRom.first_nodes {romB2Start : Nat} {innerVk claimDig : Digest64}
    (ok : ProductionRom.checkNodes prog = true) :
    ExecLeadsP prog pubIo memSize tape 1160 2359
      (fun s => Hop3StartupRamInv s.mem romB2Start innerVk claimDig fri)
      (fun s u => ∃ count h n xs before,
        Entry.First before romB2Start innerVk claimDig fri count h ∧
        Done u.mem 0 n h xs ∧ MemAgreeOn Entry.initialFrame s.mem before ∧
        MemAgreeOn (rangeFrame 0 0 xs.size 0 n) before u.mem) := by
  intro f s hp init run
  obtain ⟨g,u,hg,hu,pu,⟨num,h,first,app⟩,ru⟩ :=
    ProductionRom.first_circuit (romB2Start := romB2Start) (innerVk := innerVk)
      (claimDig := claimDig) (fri := fri) (Bool.and_eq_true_iff.mp ok).1 f s hp init run
  obtain ⟨j,v,hj,hv,pv,⟨n,xs,_,done,keep⟩,rv⟩ :=
    ProductionRom.decode_nodes (n := 0) (ci := 0) (ranked := 0) (count := num)
      (romB2Start := romB2Start) (innerVk := innerVk) (claimDig := claimDig)
      (fri := fri) (nodeCur := 0) (h := h) ok (by rw [Nat.zero_add]; exact first.node_bound)
      (by decide) g u pu ⟨first.ready,first.cursors _ (by decide)⟩ ru
  exact ⟨j,v,hj.trans hg,hu.trans hv,pv,⟨num,h,n,xs,u.mem,first,done,app,keep⟩,rv⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Nodes.main_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nodes.main_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Nodes.decoded_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nodes.decoded_checked

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.variable_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.variable_node

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.decode_nodes

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.first_nodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.first_nodes

end Cryptix.CertiWHIR.Exec.Hop3Rom
