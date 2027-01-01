import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupPayload
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.ArithSubs

/-! # The message and claim fingerprint in the installed Hop 3 ROM

The subroutine at PC 18158 traverses argument cells in reverse. Each
iteration embeds the low limb and performs one Horner step with the
actual gamma register. It leaves the full field result in RET0.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (checkAt checkAt_iff addresses)
open NextRestart (Mem cell handle)
open private Initialize.copy Initialize.exec_copy Initialize.test Initialize.exec_test
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc sp base ret n : Nat} {x y acc : GoldilocksExt5} {xs : Array Goldilocks}

namespace MessageFp

def clear (a : Nat) := [insMoviNat 0,insExt5FromR0] ++ emitStoreAbs a

private def start := emitPushRa ++ (Initialize.copy Ram.ARG0 StdRam.S0 ++
  (Initialize.copy Ram.ARG1 StdRam.S1 ++ clear Ram.RET0))

private def dec := [insSubi 1] ++ emitStoreR0Abs StdRam.S1

private def read := [insMovFromR0 2] ++ (emitLoadAbs StdRam.S0 ++
  ([insAddR 2,insMovFromR0 1,insLoadMem 0,insExt5FromR0] ++ emitStoreAbs StdRam.S2))

private def horner := emitLoadAbs Ram.RET0 ++ (emitExt5MulAbs Hop3ProdRam.gamma ++
  (emitExt5AddAbs StdRam.S2 ++ emitStoreAbs Ram.RET0))

private def loop := Initialize.test StdRam.S1 0 18230 ++
  (dec ++ (read ++ (horner ++ [insJmp 18193])))

def main := start ++ (loop ++ emitPopRaAndRet)

theorem main_length : main.length = 82 := by rfl

/-- Non-scratch memory, including previously saved return addresses. -/
def frame (sp a : Nat) := a ≠ Ram.SP ∧ a ≠ sp ∧ a ≠ StdRam.S0 ∧
  a ≠ StdRam.S1 ∧ a ≠ StdRam.S2 ∧ a ≠ Ram.RET0

def Cells (m : Mem) (base : Nat) (xs : Array Goldilocks) :=
  ∀ i (hi : i < xs.size), (m (base+i)).c0 = xs[i]'hi

theorem exec_clear {a : Nat} (ord : a < Goldilocks.order) (code : CodeAt prog pc (clear a)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+5) (fun _ => True)
      (fun s u => u.mem = memWrite s.mem a GoldilocksExt5.zero) := by
  obtain ⟨pair,save⟩ := codeAt_split code (n := 2) rfl
  intro f s hp _ run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ := exec_moviNat 0 (codeAt_head pair) f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,eu,ru⟩ := exec_ext5FromR0 (pair 1 (by decide)) g t pt trivial rt
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ := exec_emitStoreAbs ord save j u pu trivial ru
  exact ⟨k,w,by omega,by omega,pw,by rw [ew,eu,et]; rfl,rw'⟩

theorem exec_add {a : Nat} (ord : a < Goldilocks.order)
    (code : CodeAt prog pc (emitExt5AddAbs a)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+3) (fun _ => True)
      (fun s u => u.mem = s.mem ∧ u.e = s.e.add (s.mem a)) := by
  intro f s hp _ run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (by decide) (by decide) (codeAt_append_left code) f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,⟨_,eu⟩,ru⟩ :=
    exec_ext5AddMem (codeAt_head (codeAt_append_right code)) g t pt trivial rt
  refine ⟨j,u,hj.trans hg,ht.trans hu,pu,?_,ru⟩
  rw [eu,et]
  simp only [VmState.setReg,gl_ofNat_zero,gl_add_zero,gl_toNat_ofNat_of_lt ord,and_self]

private theorem exec_mul {a : Nat} (ord : a < Goldilocks.order)
    (code : CodeAt prog pc (emitExt5MulAbs a)) :
    ExecLeadsP prog pubIo memSize tape pc (pc+3) (fun _ => True)
      (fun s u => u.mem = s.mem ∧ u.e = s.e.mul (s.mem a)) := by
  intro f s hp _ run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ :=
    exec_emitSetReg_ne0 (dst := 1) (by decide) (by decide) (codeAt_append_left code) f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,⟨_,eu⟩,ru⟩ :=
    exec_ext5MulMem (codeAt_head (codeAt_append_right code)) g t pt trivial rt
  refine ⟨j,u,hj.trans hg,ht.trans hu,pu,?_,ru⟩
  rw [eu,et]
  simp only [VmState.setReg,gl_ofNat_zero,gl_add_zero,gl_toNat_ofNat_of_lt ord,and_self]

private theorem exec_dec (small : n+1 < Goldilocks.order) (code : CodeAt prog 18200 dec) :
    ExecLeadsP prog pubIo memSize tape 18200 18206
      (fun s => s.r0 = Goldilocks.ofNat (n+1))
      (fun s u => u.mem = memWrite s.mem StdRam.S1 (cell n) ∧ u.r0 = Goldilocks.ofNat n) := by
  intro f s hp value run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ := exec_subi 1 (codeAt_head code) f s hp trivial run
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_emitStoreR0Abs (addr := StdRam.S1) (by decide) (codeAt_append_right code)
      g t pt trivial rt
  have sub : s.r0.sub (Goldilocks.ofNat 1) = Goldilocks.ofNat n := by
    rw [value]
    apply gl_eq_of_toNat_eq
    have a := gl_toNat_ofNat_of_lt small
    have b : (Goldilocks.ofNat 1).toNat = 1 := by decide
    rw [gl_sub_toNat_of_le (by rw [a,b]; omega),a,b,
      gl_toNat_ofNat_of_lt (show n < Goldilocks.order by omega),Nat.add_sub_cancel]
  refine ⟨k,w,hk.trans hg,ht.trans hw,pw,?_,rw'⟩
  rw [ew,et]
  exact ⟨by simp only [sub,cell],sub⟩

private theorem exec_read (ord : base+n < Goldilocks.order) (code : CodeAt prog 18206 read) :
    ExecLeadsP prog pubIo memSize tape 18206 18217
      (fun s => s.r0 = Goldilocks.ofNat n ∧ s.mem StdRam.S0 = cell base)
      (fun s u => u.mem = memWrite s.mem StdRam.S2 (GoldilocksExt5.embed (s.mem (base+n)).c0)) := by
  obtain ⟨a,c1⟩ := codeAt_split code (n := 1) rfl
  obtain ⟨b,c2⟩ := codeAt_split c1 (n := 3) rfl
  obtain ⟨d,e⟩ := codeAt_split c2 (n := 4) rfl
  intro f s hp ⟨idx,ptr⟩ run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head a) f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,eu,ru⟩ := exec_emitLoadAbs (by decide) b g t pt trivial rt
  obtain ⟨k,w,hk,hw,pw,ew,rw'⟩ :=
    exec_addR 2 (by decide) (codeAt_head d) j u pu trivial ru
  obtain ⟨l,z,hl,hz,pz,ez,rz⟩ :=
    exec_movFromR0 1 (by decide) (d 1 (by decide)) k w pw trivial rw'
  obtain ⟨f1,v,h1,hv,pv,⟨_,ev⟩,rv⟩ :=
    exec_loadMem (off := 0) (d 2 (by decide)) l z pz trivial rz
  have addr : (z.r1.add (Goldilocks.ofNat 0)).toNat = base+n := by
    rw [ez,ew,eu,et]
    simp only [VmState.setReg,VmState.getReg,idx,ptr,cell,GoldilocksExt5.embed,
      gl_ofNat_zero,gl_add_zero,gl_add_ofNat_eq,gl_toNat_ofNat_of_lt ord]
  rw [addr] at ev
  obtain ⟨f2,v2,h2,hv2,pv2,ev2,rv2⟩ :=
    exec_ext5FromR0 (d 3 (by decide)) f1 v pv trivial rv
  obtain ⟨f3,v3,h3,hv3,pv3,ev3,rv3⟩ :=
    exec_emitStoreAbs (by decide) e f2 v2 pv2 trivial rv2
  exact ⟨f3,v3,by omega,by omega,pv3,by rw [ev3,ev2,ev,ez,ew,eu,et]; rfl,rv3⟩

private theorem exec_horner (code : CodeAt prog 18217 horner) :
    ExecLeadsP prog pubIo memSize tape 18217 18229 (fun _ => True)
      (fun s u => u.mem = memWrite s.mem Ram.RET0
        (((s.mem Ram.RET0).mul (s.mem Hop3ProdRam.gamma)).add (s.mem StdRam.S2))) := by
  obtain ⟨a,c1⟩ := codeAt_split code (n := 3) rfl
  obtain ⟨b,c2⟩ := codeAt_split c1 (n := 3) rfl
  obtain ⟨d,e⟩ := codeAt_split c2 (n := 3) rfl
  intro f s hp _ run
  obtain ⟨g,t,hg,ht,pt,et,rt⟩ := exec_emitLoadAbs (by decide) a f s hp trivial run
  obtain ⟨j,u,hj,hu,pu,⟨mu,eu⟩,ru⟩ := exec_mul (by decide) b g t pt trivial rt
  obtain ⟨k,w,hk,hw,pw,⟨mw,ew⟩,rw'⟩ := exec_add (by decide) d j u pu trivial ru
  obtain ⟨l,z,hl,hz,pz,ez,rz⟩ := exec_emitStoreAbs (by decide) e k w pw trivial rw'
  exact ⟨l,z,by omega,by omega,pz,by rw [ez,mw,ew,mu,eu,et],rz⟩

private def saved (a : Nat) := a ≠ StdRam.S1 ∧ a ≠ StdRam.S2 ∧ a ≠ Ram.RET0

private def feed (y : GoldilocksExt5) (v : Goldilocks) (a : GoldilocksExt5) :=
  (a.mul y).add (GoldilocksExt5.embed v)

private theorem exec_iter (small : n+1 < Goldilocks.order) (low : StdRam.APP_BASE ≤ base)
    (ord : base+n < Goldilocks.order) (code : CodeAt prog 18193 loop) :
    ExecLeadsP prog pubIo memSize tape 18193 18193
      (fun s => s.mem StdRam.S0 = cell base ∧ s.mem StdRam.S1 = cell (n+1) ∧
        s.mem Ram.RET0 = acc ∧ s.mem Hop3ProdRam.gamma = y)
      (fun s u => u.mem StdRam.S1 = cell n ∧
        u.mem Ram.RET0 = feed y (s.mem (base+n)).c0 acc ∧ MemAgreeOn saved s.mem u.mem) := by
  obtain ⟨test,c1⟩ := codeAt_split code (n := 7) rfl
  obtain ⟨sub,c2⟩ := codeAt_split c1 (n := 6) rfl
  obtain ⟨load,c3⟩ := codeAt_split c2 (n := 11) rfl
  obtain ⟨step,back⟩ := codeAt_split c3 (n := 12) rfl
  intro f s hp ⟨ptr,count,last,gamma⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨mt,value⟩,rt⟩ :=
    Initialize.exec_test (a := StdRam.S1) (dst := 18230) (v := 0)
      (by decide) (by decide) small (by decide) test f s hp count run
  rw [ite_eq_right (Nat.succ_ne_zero n)] at pt
  obtain ⟨j,u,hj,hu,pu,⟨mu,idx⟩,ru⟩ := exec_dec small sub g t pt value rt
  rw [mt] at mu
  obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ := exec_read ord load j u pu
    ⟨idx,by rw [mu,memWrite_ne (by decide),ptr]⟩ ru
  obtain ⟨l,z,hl,hz,pz,mz,rz⟩ := exec_horner step k w pw trivial rw'
  obtain ⟨i,v,hi,hv,pv,ev,rv⟩ :=
    exec_jmp (target := 18193) (by decide) (codeAt_head back) l z pz trivial rz
  have data : u.mem (base+n) = s.mem (base+n) := by
    rw [mu,memWrite_ne (by unfold StdRam.APP_BASE at low; unfold StdRam.S1; omega)]
  rw [data] at mw
  refine ⟨i,v,by omega,by omega,pv,?_,rv⟩
  rw [ev]
  refine ⟨?_,?_,?_⟩
  · change z.mem StdRam.S1 = _
    rw [mz,memWrite_ne (by decide),mw,memWrite_ne (by decide),mu,memWrite_same]
  · change z.mem Ram.RET0 = _
    rw [mz,memWrite_same,mw,memWrite_same,
      memWrite_ne (show Ram.RET0 ≠ StdRam.S2 by decide),
      memWrite_ne (show Hop3ProdRam.gamma ≠ StdRam.S2 by decide),mu,
      memWrite_ne (show Ram.RET0 ≠ StdRam.S1 by decide),
      memWrite_ne (show Hop3ProdRam.gamma ≠ StdRam.S1 by decide),last,gamma]
    rfl
  · intro a ha
    change z.mem a = _
    rw [mz,memWrite_ne ha.2.2,mw,memWrite_ne ha.2.1,mu,memWrite_ne ha.1]

private theorem exec_loop (low : StdRam.APP_BASE ≤ base)
    (ord : base+xs.size < Goldilocks.order) (lim : n ≤ xs.size)
    (code : CodeAt prog 18193 loop) :
    ExecLeadsP prog pubIo memSize tape 18193 18230
      (fun s => s.mem StdRam.S0 = cell base ∧ s.mem StdRam.S1 = cell n ∧
        s.mem Ram.RET0 = acc ∧ s.mem Hop3ProdRam.gamma = y ∧ Cells s.mem base xs)
      (fun s u => u.mem Ram.RET0 = (xs.toList.take n).foldr (feed y) acc ∧
        MemAgreeOn saved s.mem u.mem) := by
  induction n generalizing acc with
  | zero =>
    intro f s hp ⟨_,count,last,_,_⟩ run
    obtain ⟨g,t,hg,ht,pt,⟨mt,_⟩,rt⟩ :=
      Initialize.exec_test (a := StdRam.S1) (v := 0) (n := 0) (dst := 18230)
        (by decide) (by decide) (by decide) (by decide) (codeAt_append_left code)
        f s hp count run
    exact ⟨g,t,hg,ht,pt,⟨by rw [mt]; exact last,by rw [mt]; exact memAgreeOn_refl⟩,rt⟩
  | succ n ih =>
    intro f s hp ⟨ptr,count,last,gamma,data⟩ run
    obtain ⟨g,t,hg,ht,pt,⟨next,val,kept⟩,rt⟩ :=
      exec_iter (n := n) (y := y) (acc := acc) (by omega) low (by omega)
        code f s hp ⟨ptr,count,last,gamma⟩ run
    rw [data n lim] at val
    have later : Cells t.mem base xs := by
      intro i hi
      rw [kept _ (by
        unfold StdRam.APP_BASE at low
        unfold saved StdRam.S1 StdRam.S2 Ram.RET0
        omega),data i hi]
    obtain ⟨j,u,hj,hu,pu,⟨result,stable⟩,ru⟩ :=
      ih (acc := feed y xs[n] acc) (by omega) g t pt
        ⟨(kept _ (by unfold saved; decide)).trans ptr,next,val,
          (kept _ (by unfold saved; decide)).trans gamma,later⟩ rt
    refine ⟨j,u,hj.trans hg,ht.trans hu,pu,⟨?_,memAgreeOn_trans kept stable⟩,ru⟩
    rw [List.take_succ_eq_append_getElem (by rw [Array.length_toList]; exact lim),
      List.foldr_append,Array.getElem_toList]
    exact result

private theorem exec_start (lo : 10 ≤ sp) (hi : sp+1 < 42)
    (code : CodeAt prog 18158 start) :
    ExecLeadsP prog pubIo memSize tape 18158 18193
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = cell base ∧ s.mem Ram.ARG1 = cell n)
      (fun s u => u.mem Ram.SP = cell (sp+1) ∧ u.mem sp = cell ret ∧
        u.mem StdRam.S0 = cell base ∧ u.mem StdRam.S1 = cell n ∧
        u.mem Ram.RET0 = GoldilocksExt5.zero ∧ MemAgreeOn (frame sp) s.mem u.mem) := by
  obtain ⟨a,c1⟩ := codeAt_split code (n := 14) rfl
  obtain ⟨b,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨d,e⟩ := codeAt_split c2 (n := 8) rfl
  intro f s hp ⟨ra,stack,ptr,count⟩ run
  obtain ⟨g,t,hg,ht,pt,mt,rt⟩ :=
    exec_emitPushRa_at (sp := sp) (retPc := ret) lo hi a f s hp ⟨ra,stack⟩ run
  obtain ⟨j,u,hj,hu,pu,mu,ru⟩ :=
    Initialize.exec_copy (a := Ram.ARG0) (b := StdRam.S0) (by decide) (by decide) b
      g t pt trivial rt
  obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ :=
    Initialize.exec_copy (a := Ram.ARG1) (b := StdRam.S1) (by decide) (by decide) d
      j u pu trivial ru
  obtain ⟨l,z,hl,hz,pz,mz,rz⟩ := exec_clear (by decide) e k w pw trivial rw'
  have a0 : t.mem Ram.ARG0 = cell base := by
    rw [mt,memWrite_ne (by unfold Ram.ARG0; omega),memWrite_ne (by decide),ptr]
  have a1 : u.mem Ram.ARG1 = cell n := by
    rw [mu,memWrite_ne (by decide),mt,memWrite_ne (by unfold Ram.ARG1; omega),
      memWrite_ne (by decide),count]
  refine ⟨l,z,by omega,by omega,pz,⟨?_,?_,?_,?_,?_,?_⟩,rz⟩
  · rw [mz,memWrite_ne (by decide),mw,memWrite_ne (by decide),mu,memWrite_ne (by decide),
      mt,memWrite_ne (by unfold Ram.SP; omega),memWrite_same]
  · rw [mz,memWrite_ne (by unfold Ram.RET0; omega),mw,memWrite_ne (by unfold StdRam.S1; omega),
      mu,memWrite_ne (by unfold StdRam.S0; omega),mt,memWrite_same]
  · rw [mz,memWrite_ne (by decide),mw,memWrite_ne (by decide),mu,memWrite_same,a0]
    rfl
  · rw [mz,memWrite_ne (by decide),mw,memWrite_same,a1]
    rfl
  · rw [mz,memWrite_same]
  · intro i h
    rw [mz,memWrite_ne h.2.2.2.2.2,mw,memWrite_ne h.2.2.2.1,mu,memWrite_ne h.2.2.1,
      mt,memWrite_ne h.2.1,memWrite_ne h.1]

/-- A successful call returns the verifier's complete extension fingerprint
for the arguments at the actual caller-supplied address. -/
theorem exec_fp (lo : 10 ≤ sp) (hi : sp+1 < 42) (retOrd : ret < Goldilocks.order)
    (low : StdRam.APP_BASE ≤ base) (ord : base+xs.size < Goldilocks.order)
    (code : CodeAt prog 18158 main) :
    ExecLeadsP prog pubIo memSize tape 18158 ret
      (fun s => s.r3 = Goldilocks.ofNat ret ∧ s.mem Ram.SP = cell sp ∧
        s.mem Ram.ARG0 = cell base ∧ s.mem Ram.ARG1 = cell xs.size ∧
        s.mem Hop3ProdRam.gamma = y ∧ Cells s.mem base xs)
      (fun s u => u.mem Ram.SP = cell sp ∧ u.mem Ram.RET0 = fingerprint y xs ∧
        MemAgreeOn (frame sp) s.mem u.mem) := by
  obtain ⟨a,c1⟩ := codeAt_split code (n := 35) rfl
  obtain ⟨b,pop⟩ := codeAt_split c1 (n := 37) rfl
  intro f s hp ⟨ra,stack,ptr,count,gamma,data⟩ run
  obtain ⟨g,t,hg,ht,pt,⟨st,slot,src,num,init,keep⟩,rt⟩ :=
    exec_start (ret := ret) (base := base) (n := xs.size) lo hi a f s hp ⟨ra,stack,ptr,count⟩ run
  have safe (i : Nat) (ha : StdRam.APP_BASE ≤ i) : frame sp i := by
    unfold frame Ram.SP StdRam.S0 StdRam.S1 StdRam.S2 Ram.RET0
    unfold StdRam.APP_BASE at ha
    omega
  have read : Cells t.mem base xs := by
    intro i hi
    rw [keep _ (safe _ (by omega)),data i hi]
  obtain ⟨j,u,hj,hu,pu,⟨result,held⟩,ru⟩ :=
    exec_loop (y := y) (acc := GoldilocksExt5.zero) low ord le_rfl b g t pt
      ⟨src,num,init,(keep _ (safe _ (by decide))).trans gamma,read⟩ rt
  obtain ⟨k,w,hk,hw,pw,mw,rw'⟩ :=
    exec_emitPopRaAndRet_at (sp := sp) lo hi retOrd pop j u pu
      ⟨(held _ (by unfold saved; decide)).trans st,by
        rw [held sp (by unfold saved StdRam.S1 StdRam.S2 Ram.RET0; omega),slot]; rfl⟩ ru
  refine ⟨k,w,by omega,by omega,pw,⟨?_,?_,?_⟩,rw'⟩
  · rw [mw,memWrite_same]
  · rw [mw,memWrite_ne (by decide),result,List.take_of_length_le (by simp),Array.foldr_toList]
    rfl
  · intro i h
    rw [mw,memWrite_ne h.1,held _ ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩,keep _ h]

end MessageFp

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.MessageFp.exec_fp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MessageFp.exec_fp

end Cryptix.CertiWHIR.Exec.Hop3Rom
