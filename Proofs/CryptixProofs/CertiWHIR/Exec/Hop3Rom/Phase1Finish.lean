import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Passes

/-! # Hop 3 Phase 1 circuit degree and cursor advance

After both lookup passes, the program compares the maximum of the user
degree and the lookup degree with the original circuit header. It then
advances the node and circuit cursors and jumps to PC 1227.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open Entry (pcs)
open Zeros (protectedRam)
open Chunks
open private Initialize.exec_set Initialize.exec_copy Initialize.exec_inc
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private Nodes.copy Nodes.set from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Nodes
open private Messages.advance Messages.exec_advance Messages.test Messages.exec_test
  Messages.sumTo Messages.exec_sum from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open private Zeros.read Zeros.exec_read Zeros.scratch Zeros.reg Zeros.metadata Zeros.apart
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Zeros
open private Widths.sub_nat from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Widths

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {pc ci i nodeCur count start stop group len off j total peak md : Nat}

namespace Finish

private theorem exec_guard (rom : Checked prog) (lo : start ≤ len) :
    exec prog pubIo tape 3034 (if start < len then 3069 else 3510)
      (fun s => View s.mem ci nodeCur count off len group ∧ s.mem (t 12) = cell start)
      (fun s u => u.mem StdRam.S0 = cell len ∧ MemAgreeOn protectedRam s.mem u.mem) := by
  obtain ⟨read,c1⟩ := codeAt_split rom.groupGuardAt (n := 6) rfl
  obtain ⟨put,c2⟩ := codeAt_split c1 (n := 5) rfl
  obtain ⟨compareCode,branch⟩ := codeAt_split c2 (n := 20) rfl
  intro f s hp ⟨view,index⟩ run
  have size := view.rows
  unfold Hop3ProdRam.maxLookups at size
  obtain ⟨g,u,hg,hu,pu,⟨mu,val⟩,ru⟩ :=
    Zeros.exec_read (value := Goldilocks.ofNat len) view.small (by decide) read f s hp
      ⟨view.index,view.size⟩ run
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ := exec_emitStoreR0Abs (by decide) put g u pu trivial ru
  have mv : v.mem = memWrite s.mem StdRam.S0 (cell len) := by rw [ev,mu,val]
  obtain ⟨l,w,hl,hw,pw,⟨test,app⟩,rw'⟩ :=
    exec_less (x := start) (y := len) rom (by decide) (by decide) (by decide)
      (.inr (by decide)) (by omega) (by omega) compareCode k v pv
      ⟨by rw [mv,memWrite_ne (by decide),index],by rw [mv,memWrite_same]⟩ rv
  obtain ⟨r,z,hr,hz,rz,jump⟩ := exec_emitBeqImm_split (by decide) branch pw rw'
  have same : MemAgreeOn protectedRam s.mem w.mem :=
    fun a ha => by rw [app _ (.inl ha),mv,memWrite_ne (Zeros.scratch ha).1]
  have sizeW : w.mem StdRam.S0 = cell len := by rw [app _ (.inr (by decide)),mv,memWrite_same]
  rcases jump with ⟨eq,ez⟩|⟨ne,ez⟩
  · have done : ¬ start < len := by
      intro h
      rw [test,ite_eq_left h] at eq
      exact (by decide : Goldilocks.ofNat 1 ≠ Goldilocks.ofNat 0) eq
    exact ⟨r,z,by omega,by omega,by rw [ite_eq_right done,ez],by rw [ez]; exact ⟨sizeW,same⟩,rz⟩
  · have more : start < len := by
      by_contra bad
      exact ne (by rw [test,ite_eq_right bad])
    exact ⟨r,z,by omega,by omega,by rw [ite_eq_left more,ez],by rw [ez]; exact ⟨sizeW,same⟩,rz⟩

private def endFrame (a : Nat) := protectedRam a ∧ a ≠ t 16

private theorem exec_limit {cand : Nat} (rom : Checked prog) (small : cand < 1024) (bounded : len < 1024) :
    exec prog pubIo tape 3085 3115
      (fun s => s.r0 = Goldilocks.ofNat cand ∧ s.mem (t 16) = cell cand ∧ s.mem StdRam.S0 = cell len)
      (fun s u => u.mem (t 16) = cell (min cand len) ∧ MemAgreeOn endFrame s.mem u.mem) := by
  have tail := codeAt_append_right (codeAt_append_right (codeAt_append_right
    (codeAt_append_right (codeAt_append_right rom.endCodeAt))))
  change CodeAt prog 3085 _ at tail
  obtain ⟨put,c1⟩ := codeAt_split tail (n := 5) rfl
  obtain ⟨copy,c2⟩ := codeAt_split c1 (n := 8) rfl
  obtain ⟨call,c3⟩ := codeAt_split c2 (n := 1) rfl
  obtain ⟨read,c4⟩ := codeAt_split c3 (n := 3) rfl
  obtain ⟨branch,save⟩ := codeAt_split c4 (n := 5) rfl
  intro f s hp ⟨val,index,num⟩ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitStoreR0Abs (by decide) put f s hp trivial run
  have mu : u.mem = memWrite s.mem Ram.ARG0 (cell cand) := by rw [eu,val]
  obtain ⟨k,v,hk,hv,pv,mv,rv⟩ := Initialize.exec_copy (by decide) (by decide) copy g u pu trivial ru
  obtain ⟨l,w,hl,hw,pw,ew,rw'⟩ :=
    exec_jal (pc := 3098) (target := pcs.u32LtBoolPc) (by decide) (codeAt_head call) k v pv trivial rv
  have mw : w.mem = v.mem := by rw [ew]
  have a0 : (w.mem Ram.ARG0).c0.toNat = cand := by
    rw [mw,mv,memWrite_ne (by decide),mu,memWrite_same]
    exact gl_toNat_ofNat_of_lt (small.trans (by decide))
  have a1 : (w.mem Ram.ARG1).c0.toNat = len := by
    rw [mw,mv,memWrite_same,mu,memWrite_ne (by decide),num]
    exact gl_toNat_ofNat_of_lt (bounded.trans (by decide))
  obtain ⟨r,z,hr,hz,pz,⟨mz,_⟩,rz⟩ :=
    exec_subH3U32LtBool (retPc := 3099) (by decide) (by decide) rom.sub.cU32LtBool l w pw
      ⟨by rw [ew],by rw [a0]; omega,by rw [a1]; omega⟩ rw'
  rw [a0,a1] at mz
  obtain ⟨b,x,hb,hx,px,ex,rx⟩ := exec_emitLoadAbs (by decide) read r z pz trivial rz
  have same (a : Nat) (ha : persistent a) : x.mem a = s.mem a := by
    obtain ⟨arg0,arg1,ret⟩ := away ha
    have mx : x.mem = z.mem := by rw [ex]
    rw [mx,mz,memWrite_ne ret,mw,mv,memWrite_ne arg1,mu,memWrite_ne arg0]
  have cmp : x.r0 = Goldilocks.ofNat (if cand < len then 1 else 0) := by rw [ex,mz,memWrite_same]; rfl
  obtain ⟨d,y,hd,hy,ry,jump⟩ := exec_emitBneImmSkip_split (pc := 3102)
    (val := 0) (target := 3115) (by decide) (by decide) branch px rx
  rcases jump with ⟨eq,ey⟩|⟨ne,ey⟩
  · have le : len ≤ cand := by
      by_contra! h
      rw [cmp,ite_eq_left h] at eq
      exact (by decide : Goldilocks.ofNat 1 ≠ Goldilocks.ofNat 0) eq
    have my : y.mem = x.mem := by rw [ey]
    obtain ⟨o,q,ho,hq,pq,mq,rq⟩ := Initialize.exec_copy (by decide) (by decide)
      save d y (by rw [ey]) trivial ry
    exact ⟨o,q,by omega,by omega,pq,
      ⟨by rw [mq,memWrite_same,my,same _ (.inr (by decide)),num,min_eq_right le]; rfl,
       fun a ha => by rw [mq,memWrite_ne ha.2,my,same _ (.inl ha.1)]⟩,rq⟩
  · have le : cand ≤ len := by
      by_contra! h
      exact ne (by rw [cmp,ite_eq_right (by omega)])
    have my : y.mem = x.mem := by rw [ey]
    exact ⟨d,y,by omega,by omega,by rw [ey],⟨by rw [my,same _ (tmp _),index,min_eq_left le],
      fun a ha => by rw [my,same _ (.inl ha.1)]⟩,ry⟩

private theorem exec_end (rom : Checked prog) (more : start < len) :
    exec prog pubIo tape 3069 3115
      (fun s => View s.mem ci nodeCur count off len group ∧ s.mem (t 12) = cell start ∧
        s.mem StdRam.S0 = cell len)
      (fun s u => u.mem (t 16) = cell (min (start+group) len) ∧ MemAgreeOn endFrame s.mem u.mem) := by
  obtain ⟨read,c1⟩ := codeAt_split rom.endCodeAt (n := 6) rfl
  obtain ⟨mov,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨load,c3⟩ := codeAt_split c2 (n := 3) rfl
  obtain ⟨add,c4⟩ := codeAt_split c3 (n := 1) rfl
  obtain ⟨put,_⟩ := codeAt_split c4 (n := 5) rfl
  intro f s hp ⟨live,startAt,num⟩ run
  have bound := live.rows
  have cap := live.limit
  unfold Hop3ProdRam.maxLookups at bound
  obtain ⟨g,u,hg,hu,pu,⟨mu,gs⟩,ru⟩ :=
    Zeros.exec_read (value := Goldilocks.ofNat group) live.small (by decide) read f s hp
      ⟨live.index,live.groups⟩ run
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) g u pu trivial ru
  obtain ⟨l,w,hl,hw,pw,ew,rw'⟩ := exec_emitLoadAbs (by decide) load k v pv trivial rv
  obtain ⟨r,z,hr,hz,pz,ez,rz⟩ := exec_addR 2 (by decide) (codeAt_head add) l w pw trivial rw'
  obtain ⟨b,x,hb,hx,px,ex,rx⟩ := exec_emitStoreR0Abs (by decide) put r z pz trivial rz
  have reg : x.r0 = Goldilocks.ofNat (start+group) := by
    simp only [ex,ez,ew,ev,VmState.getReg,VmState.setReg,mu,gs,startAt,cell,GoldilocksExt5.embed,
      gl_add_ofNat_eq]
  have mx : x.mem = memWrite s.mem (t 16) (cell (start+group)) := by
    simp only [ex,ez,ew,ev,VmState.getReg,VmState.setReg,mu,gs,startAt,cell,GoldilocksExt5.embed,
      gl_add_ofNat_eq]
  obtain ⟨d,y,hd,hy,py,⟨result,app⟩,ry⟩ :=
    exec_limit (cand := start+group) (len := len) rom (by omega) (by omega) b x px
      ⟨reg,by rw [mx,memWrite_same],by rw [mx,memWrite_ne (by decide),num]⟩ rx
  exact ⟨d,y,by omega,by omega,py,
    ⟨result,fun a ha => by rw [app _ ha,mx,memWrite_ne ha.2]⟩,ry⟩

end Finish

namespace Finish

private theorem exec_group (rom : Checked prog) (more : start < len) (small : peak < 1024) :
    exec prog pubIo tape 3069 3034
      (fun s => View s.mem ci nodeCur count off len group ∧ s.mem (t 12) = cell start ∧
        s.mem StdRam.S0 = cell len ∧ s.mem (t 15) = cell peak)
      (fun s u => ∃ best < 1024, peak ≤ best ∧ u.mem (t 15) = cell best ∧
        u.mem (t 12) = cell (min (start+group) len) ∧ MemAgreeOn frame s.mem u.mem) := by
  intro f s hp ⟨live,index,num,prev⟩ run
  let last := min (start+group) len
  have endLe : last ≤ len := min_le_right _ _
  have nonempty : start < last := lt_min (Nat.lt_add_of_pos_right live.pos) more
  have width : last ≤ start+8 := (min_le_left _ _).trans (Nat.add_le_add_left live.limit _)
  obtain ⟨g,u,hg,hu,pu,⟨stopAt,app⟩,ru⟩ :=
    exec_end (ci := ci) (nodeCur := nodeCur) (count := count) (off := off)
      (group := group) rom more f s hp ⟨live,index,num⟩ run
  have prior : MemAgreeOn frame s.mem u.mem := by
    intro a ha
    have lim := ha.2.2.1
    unfold t Hop3ProdRam.t at lim
    exact app a ⟨ha.1,by unfold t Hop3ProdRam.t; omega⟩
  obtain ⟨k,v,hk,hv,pv,⟨best,bound,le,maxAt,endAt,keep⟩,rv⟩ :=
    exec_passes (ci := ci) (nodeCur := nodeCur) (count := count) (off := off) (group := group)
      rom nonempty.le endLe width small g u pu
      ⟨view_keep live (fun a ha => prior _ (view_frame ha)),
       (app _ ⟨Zeros.reg _,by decide⟩).trans index,stopAt,(app _ ⟨Zeros.reg _,by decide⟩).trans prev⟩ ru
  obtain ⟨copy,jump⟩ := codeAt_split rom.advanceAt (n := 8) rfl
  obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ := Initialize.exec_copy (by decide) (by decide) copy k v pv trivial rv
  obtain ⟨r,z,hr,hz,pz,ez,rz⟩ := exec_jmp (target := 3034) (by decide) (codeAt_head jump) l w pw trivial rw'
  have mz : z.mem = memWrite v.mem (t 12) (cell last) := by rw [ez,mw,endAt]; rfl
  exact ⟨r,z,by omega,by omega,pz,⟨best,bound,le,
    by rw [mz,memWrite_ne (by decide),maxAt],by rw [mz,memWrite_same],
    fun a ha => by rw [mz,memWrite_ne ha.2.1,keep _ ha,prior _ ha]⟩,rz⟩

private theorem exec_loop (rom : Checked prog) (lo : start ≤ len) (small : peak < 1024)
    (remaining : Nat) (room : len ≤ start+remaining) :
    exec prog pubIo tape 3034 3510
      (fun s => View s.mem ci nodeCur count off len group ∧ s.mem (t 12) = cell start ∧
        s.mem (t 15) = cell peak)
      (fun s u => ∃ best < 1024, peak ≤ best ∧ u.mem (t 15) = cell best ∧
        MemAgreeOn frame s.mem u.mem) := by
  induction remaining generalizing start peak with
  | zero =>
    intro f s hp ⟨view,idx,initial⟩ run
    obtain ⟨g,u,hg,hu,pu,⟨_,app⟩,ru⟩ :=
      exec_guard (ci := ci) (nodeCur := nodeCur) (count := count) (off := off) (group := group)
        rom lo f s hp ⟨view,idx⟩ run
    rw [ite_eq_right (show ¬ start < len by omega)] at pu
    exact ⟨g,u,hg,hu,pu,⟨peak,small,le_rfl,(app _ (Zeros.reg _)).trans initial,
      fun a ha => app _ ha.1⟩,ru⟩
  | succ left ih =>
    intro f s hp ⟨view,idx,initial⟩ run
    obtain ⟨g,u,hg,hu,pu,⟨num,app⟩,ru⟩ :=
      exec_guard (ci := ci) (nodeCur := nodeCur) (count := count) (off := off) (group := group)
        rom lo f s hp ⟨view,idx⟩ run
    by_cases more : start < len
    · rw [ite_eq_left more] at pu
      have nextView := view_keep view (m' := u.mem) (fun _ ha => app _ (view_frame ha).1)
      obtain ⟨k,v,hk,hv,pv,⟨next,bound,le,maxAt,startAt,keep⟩,rv⟩ :=
        exec_group (ci := ci) (nodeCur := nodeCur) (count := count) (off := off) (group := group)
          rom more small g u pu
          ⟨nextView,(app _ (Zeros.reg _)).trans idx,num,(app _ (Zeros.reg _)).trans initial⟩ ru
      have pos := view.pos
      obtain ⟨l,w,hl,hw,pw,⟨best,lim,le',result,kept⟩,rw'⟩ :=
        ih (start := min (start+group) len) (min_le_right _ _) bound (by omega)
          k v pv ⟨view_keep nextView (fun _ ha => keep _ (view_frame ha)),startAt,maxAt⟩ rv
      exact ⟨l,w,by omega,by omega,pw,⟨best,lim,le.trans le',result,
        fun a ha => by rw [kept _ ha,keep _ ha,app _ ha.1]⟩,rw'⟩
    · rw [ite_eq_right more] at pu
      exact ⟨g,u,hg,hu,pu,⟨peak,small,le_rfl,(app _ (Zeros.reg _)).trans initial,
        fun a ha => app _ ha.1⟩,ru⟩

private theorem exec_all (rom : Checked prog) :
    exec prog pubIo tape 3022 3510 (fun s => View s.mem ci nodeCur count off len group)
      (fun s u => ∃ best < 1024, 1 ≤ best ∧ u.mem (t 15) = cell best ∧
        MemAgreeOn frame s.mem u.mem) := by
  obtain ⟨init,zero⟩ := codeAt_split rom.headerAt (n := 6) rfl
  intro f s hp view run
  obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ :=
    Initialize.exec_set (a := t 15) (v := 1) (by decide) init f s hp trivial run
  obtain ⟨k,v,hk,hv,pv,⟨mv,_⟩,rv⟩ :=
    Initialize.exec_set (a := t 12) (v := 0) (by decide) zero g u pu trivial ru
  have app : MemAgreeOn frame s.mem v.mem := by
    intro a ha
    have outside := ha.2.2.1
    unfold t Hop3ProdRam.t at outside
    rw [mv,memWrite_ne ha.2.1,mu,memWrite_ne (by unfold t Hop3ProdRam.t; omega)]
  obtain ⟨l,w,hl,hw,pw,⟨best,lim,pos,result,keep⟩,rw'⟩ :=
    exec_loop (ci := ci) (nodeCur := nodeCur) (count := count) (off := off) (group := group)
      (peak := 1) (start := 0) (len := len) rom (by omega) (by decide) len (by omega) k v pv
      ⟨view_keep view (fun _ ha => app _ (view_frame ha)),by rw [mv,memWrite_same],
       by rw [mv,memWrite_ne (by decide),mu,memWrite_same]⟩ rv
  exact ⟨l,w,by omega,by omega,pw,⟨best,lim,pos,result,memAgreeOn_trans app keep⟩,rw'⟩

end Finish

namespace Finish

variable {user maxDeg : Nat}

private theorem exec_maximum (rom : Checked prog) (hu : user < 1024) (hp : peak < 1024) :
    exec prog pubIo tape 3510 3551
      (fun s => s.mem (t 13) = cell user ∧ s.mem (t 15) = cell peak)
      (fun s u => u.mem StdRam.S0 = cell (max user peak) ∧ MemAgreeOn protectedRam s.mem u.mem) := by
  obtain ⟨test,c1⟩ := codeAt_split rom.finalMaxAt (n := 20) rfl
  obtain ⟨branch,c2⟩ := codeAt_split c1 (n := 4) rfl
  obtain ⟨first,last⟩ := codeAt_split c2 (n := 9) rfl
  obtain ⟨save,jump⟩ := codeAt_split first (n := 8) rfl
  intro f s pc ⟨userAt,lookupAt⟩ run
  obtain ⟨g,u,hg,stepU,pu,⟨val,app⟩,ru⟩ :=
    exec_less rom (by decide) (by decide) (by decide) (tmp _) hu hp test f s pc ⟨userAt,lookupAt⟩ run
  obtain ⟨k,v,hk,hv,rv,taken⟩ := exec_emitBeqImm_split (by decide) branch pu ru
  rcases taken with ⟨eq,ev⟩ | ⟨ne,ev⟩
  · have le : peak ≤ user := by
      by_contra! h
      rw [val,ite_eq_left h] at eq
      exact (by decide : Goldilocks.ofNat 1 ≠ Goldilocks.ofNat 0) eq
    obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ :=
      Initialize.exec_copy (by decide) (by decide) last k v (by rw [ev]) trivial rv
    have mv : v.mem = u.mem := by rw [ev]
    exact ⟨l,w,by omega,by omega,pw,
      ⟨by rw [mw,memWrite_same,mv,app _ (tmp _),userAt,max_eq_left le]; rfl,
       fun a ha => by rw [mw,memWrite_ne (Zeros.scratch ha).1,mv,app _ (.inl ha)]⟩,rw'⟩
  · have lt : user < peak := by
      by_contra h
      exact ne (by rw [val,ite_eq_right h])
    obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ :=
      Initialize.exec_copy (by decide) (by decide) save k v (by rw [ev]) trivial rv
    obtain ⟨r,z,hr,hz,pz,ez,rz⟩ :=
      exec_jmp (target := 3551) (by decide) (codeAt_head jump) l w pw trivial rw'
    have mv : v.mem = u.mem := by rw [ev]
    have mz : z.mem = w.mem := by rw [ez]
    exact ⟨r,z,by omega,by omega,pz,
      ⟨by rw [mz,mw,memWrite_same,mv,app _ (tmp _),lookupAt,max_eq_right lt.le]; rfl,
       fun a ha => by rw [mz,mw,memWrite_ne (Zeros.scratch ha).1,mv,app _ (.inl ha)]⟩,rz⟩

private theorem exec_degree_guard (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc)
    (hu : user < 1024) (hp : peak < 1024) (hd : maxDeg < 1024) :
    exec prog pubIo tape 3551 3562
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (cm ci CmOff.MAX_DEG) = cell maxDeg ∧
        s.mem StdRam.S0 = cell (max user peak))
      (fun s u => max user peak = maxDeg ∧ u.mem = s.mem) := by
  obtain ⟨read,c1⟩ := codeAt_split rom.finalGuardAt (n := 6) rfl
  obtain ⟨mov,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨load,branch⟩ := codeAt_split c2 (n := 3) rfl
  intro f s pc ⟨index,stored,computed⟩ run
  obtain ⟨g,u,hg,stepU,pu,⟨mu,degree⟩,ru⟩ :=
    Zeros.exec_read (value := Goldilocks.ofNat maxDeg) small (by decide) read f s pc
      ⟨index,stored⟩ run
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) g u pu trivial ru
  obtain ⟨l,w,hl,hw,pw,ew,rw'⟩ := exec_emitLoadAbs (by decide) load k v pv trivial rv
  obtain ⟨r,z,hr,hz,pz,⟨eq,ez⟩,rz⟩ :=
    exec_bne_fail (rs := 2) (by decide) rom.sub.failTrap (codeAt_head branch) l w pw trivial rw'
  simp only [ew,ev,VmState.getReg,VmState.setReg,mu,computed,degree,cell,GoldilocksExt5.embed] at eq
  exact ⟨r,z,by omega,by omega,pz,
    ⟨gl_ofNat_inj_of_lt (by unfold Goldilocks.order; omega) (hd.trans (by decide)) eq,
      by rw [ez,ew,ev]; exact mu⟩,rz⟩

private theorem exec_advance (rom : Checked prog) (small : ci < Hop3ProdRam.maxCirc) :
    exec prog pubIo tape 3562 1227
      (fun s => s.mem (t 0) = cell ci ∧ s.mem (t 1) = cell nodeCur ∧
        s.mem (cm ci CmOff.NODE_LEN) = cell count)
      (fun s u => u.mem = memWrite (memWrite s.mem (t 1) (cell (nodeCur+count)))
        (t 0) (cell (ci+1))) := by
  obtain ⟨read,c1⟩ := codeAt_split rom.advanceCircuitAt (n := 6) rfl
  obtain ⟨mov,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨load,c3⟩ := codeAt_split c2 (n := 3) rfl
  obtain ⟨add,c4⟩ := codeAt_split c3 (n := 1) rfl
  obtain ⟨store,inc⟩ := codeAt_split c4 (n := 5) rfl
  intro f s hp ⟨index,base,num⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,len⟩,ru⟩ :=
    Zeros.exec_read (value := Goldilocks.ofNat count) small (by decide) read f s hp
      ⟨index,num⟩ run
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) g u pu trivial ru
  obtain ⟨l,w,hl,hw,pw,ew,rw'⟩ := exec_emitLoadAbs (by decide) load k v pv trivial rv
  obtain ⟨r,z,hr,hz,pz,ez,rz⟩ := exec_addR 2 (by decide) (codeAt_head add) l w pw trivial rw'
  obtain ⟨b,x,hb,hx,px,ex,rx⟩ := exec_emitStoreR0Abs (by decide) store r z pz trivial rz
  have mx : x.mem = memWrite s.mem (t 1) (cell (nodeCur+count)) := by
    simp only [ex,ez,ew,ev,VmState.getReg,VmState.setReg,mu,base,len,cell,GoldilocksExt5.embed,
      gl_add_ofNat_eq]
  obtain ⟨d,y,hd,hy,py,my,ry⟩ := Messages.exec_advance (i := ci) (by decide) (by decide) inc b x px
    (by dsimp only; rw [mx,memWrite_ne (by decide),index]) rx
  rw [mx] at my
  exact ⟨d,y,by omega,by omega,py,my,ry⟩

end Finish

def Chunks.finishedFrame (a : Nat) := Chunks.frame a ∧ a ≠ t 0 ∧ a ≠ t 1

/-- Finish a circuit, compare the two computed degree bounds with the
decoded header, and return to the circuit guard. No condition about the
outcome of the degree comparison is needed. -/
theorem ProductionRom.finish_circuit {user maxDeg : Nat}
    (ok : ProductionRom.checkChunks prog = true)
    (hu : user < 1024) (hd : maxDeg < 1024) :
    exec prog pubIo tape 3022 1227
      (fun s => View s.mem ci nodeCur count off len group ∧ s.mem (t 13) = cell user ∧
        s.mem (cm ci CmOff.MAX_DEG) = cell maxDeg ∧ s.mem (cm ci CmOff.NODE_LEN) = cell count)
      (fun s u => u.mem (t 0) = cell (ci+1) ∧ u.mem (t 1) = cell (nodeCur+count) ∧
        (∃ best, 1 ≤ best ∧ best < 1024 ∧ max user best = maxDeg ∧ u.mem (t 15) = cell best) ∧
        MemAgreeOn Chunks.finishedFrame s.mem u.mem) := by
  have rom := Chunks.checked ok
  intro f s hp ⟨view,prev,degree,nodes⟩ run
  obtain ⟨g,u,hg,stepU,pu,⟨best,lim,pos,lookupAt,app⟩,ru⟩ :=
    Finish.exec_all (ci := ci) (nodeCur := nodeCur) (count := count) (off := off)
      (len := len) (group := group) rom f s hp view run
  obtain ⟨k,v,hk,hv,pv,⟨value,keep⟩,rv⟩ :=
    Finish.exec_maximum rom hu lim g u pu
      ⟨(app _ (by unfold frame protectedRam; decide)).trans prev,lookupAt⟩ ru
  have stable : MemAgreeOn frame s.mem v.mem := fun a ha => (keep _ ha.1).trans (app _ ha)
  have viewV := view_keep view (m' := v.mem) (fun _ h => stable _ (view_frame h))
  have metaOk (field : Nat) : frame (cm ci field) :=
    view_frame (.inr (.inr (by unfold cm; omega)))
  obtain ⟨l,w,hl,hw,pw,⟨eq,mw⟩,rw'⟩ :=
    Finish.exec_degree_guard rom view.small hu lim hd k v pv
      ⟨viewV.index,(stable _ (metaOk _)).trans degree,value⟩ rv
  obtain ⟨r,z,hr,hz,pz,mz,rz⟩ :=
    Finish.exec_advance (nodeCur := nodeCur) (count := count) rom view.small l w pw
      (by dsimp only; rw [mw]
          exact ⟨viewV.index,viewV.node,(stable _ (metaOk _)).trans nodes⟩) rw'
  rw [mw] at mz
  exact ⟨r,z,by omega,by omega,pz,⟨by rw [mz,memWrite_same],
    by rw [mz,memWrite_ne (by decide),memWrite_same],
    ⟨best,pos,lim,eq,by rw [mz,memWrite_ne (by decide),memWrite_ne (by decide),
      keep _ (Zeros.reg _),lookupAt]⟩,
    fun a ha => by rw [mz,memWrite_ne ha.2.1,memWrite_ne ha.2.2,stable _ ha.1]⟩,rz⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.finish_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.finish_circuit

end Cryptix.CertiWHIR.Exec.Hop3Rom
