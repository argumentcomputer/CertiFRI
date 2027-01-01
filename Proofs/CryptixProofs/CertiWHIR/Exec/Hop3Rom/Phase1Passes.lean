import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Chunks

/-! # Hop 3 Phase 1 two-pass lookup degree checks

Each group stores up to eight per-lookup maxima. The first pass checks
every partial sum. The second pass reads those same saved maxima, so the
subtraction in the candidate degree is ordinary natural subtraction.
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

namespace Passes

private abbrev saved (i : Nat) := Hop3ProdRam.friRow+i

private def scores (m : Mem) (n total : Nat) := ∀ k < n, ∃ d ≤ total, m (saved k) = cell d

private def firstFrame (a : Nat) := protectedRam a ∧ a ≠ t 17 ∧ a ≠ t 18 ∧ a ≠ t 19 ∧
  ¬ (Hop3ProdRam.friRow ≤ a ∧ a < Hop3ProdRam.friRow+8)

private theorem first_view {a : Nat} (ha : viewFrame a) : firstFrame a := by
  obtain ⟨ram,_,ne,buf⟩ := view_frame ha
  unfold t Hop3ProdRam.t at ne
  refine ⟨ram,?_,?_,?_,buf⟩
  all_goals unfold t Hop3ProdRam.t; omega

private theorem first_slot {i : Nat} (hi : i < 17) : firstFrame (t i) := by
  refine ⟨Zeros.reg _,?_,?_,?_,?_⟩
  all_goals dsimp only [t,Hop3ProdRam.t,Hop3ProdRam.tBase,Hop3ProdRam.friRow]; omega

private theorem before_tmp (j : Nat) (hj : j < 8) (k : Nat) : saved j ≠ t k := by
  unfold saved Hop3ProdRam.friRow t Hop3ProdRam.t Hop3ProdRam.tBase
  omega

private theorem score_mem (j : Nat) : persistent (saved j) :=
  .inl (.inr (.inr (by unfold saved Hop3ProdRam.friRow StdRam.APP_BASE; omega)))

private structure FirstState (m : Mem) (ci nodeCur count off len group start stop j total : Nat) : Prop where
  view : View m ci nodeCur count off len group
  beginAt : m (t 12) = cell start
  endAt : m (t 16) = cell stop
  index : m (t 18) = cell j
  sum : m (t 17) = cell total
  prior : scores m (j-start) total

private theorem exec_first_store (rom : Checked prog) (lo : start ≤ j)
    (bound : j ≤ Hop3ProdRam.maxLookups) (fit : j-start < 8) :
    exec prog pubIo tape 3246 3271
      (fun s => s.mem (t 12) = cell start ∧ s.mem (t 18) = cell j ∧ s.mem (t 19) = cell md)
      (fun s u => u.mem = memWrite (memWrite s.mem StdRam.S2 (cell (j-start)))
        (saved (j-start)) (cell md)) := by
  obtain ⟨diff,c1⟩ := codeAt_split rom.firstCommitAt (n := 13) rfl
  obtain ⟨put,_⟩ := codeAt_split c1 (n := 12) rfl
  intro f s hp ⟨beginAt,index,value⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    exec_difference (by decide) lo bound diff f s hp ⟨beginAt,index⟩ run
  have addr : (u.mem StdRam.S2).c0.toNat+Hop3ProdRam.friRow = saved (j-start) := by
    rw [mu,memWrite_same]
    change (Goldilocks.ofNat (j-start)).toNat+_ = _
    rw [gl_toNat_ofNat_of_lt (fit.trans (by decide)),Nat.add_comm]
  obtain ⟨k,v,hk,hv,pv,⟨_,mv,_⟩,rv⟩ :=
    exec_emitStoreR0IdxFrom (by decide) (by decide) put g u pu (by
      dsimp only; rw [addr]; unfold saved Hop3ProdRam.friRow Goldilocks.order; omega) ru
  rw [addr,mu,memWrite_ne (by decide),value] at mv
  exact ⟨k,v,hk.trans hg,hu.trans hv,pv,mv,rv⟩

private theorem exec_first_commit (rom : Checked prog) (lo : start ≤ j)
    (bound : j ≤ Hop3ProdRam.maxLookups) (fit : j-start < 8)
    (partialBound : total < 1024) (small : md < 1024) :
    exec prog pubIo tape 3246 3129
      (fun s => s.mem (t 12) = cell start ∧ s.mem (t 18) = cell j ∧ s.mem (t 19) = cell md ∧
        s.mem (t 17) = cell total ∧ scores s.mem (j-start) total)
      (fun s u => total+md < 1024 ∧ u.mem (t 17) = cell (total+md) ∧
        u.mem (t 18) = cell (j+1) ∧ scores u.mem (j+1-start) (total+md) ∧
        MemAgreeOn firstFrame s.mem u.mem) := by
  have tail := codeAt_append_right (codeAt_append_right rom.firstCommitAt)
  obtain ⟨add,c1⟩ := codeAt_split tail (n := 13) rfl
  obtain ⟨test,inc⟩ := codeAt_split c1 (n := 15) rfl
  intro f s hp ⟨beginAt,idx,degree,sum,prior⟩ run
  obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
    exec_first_store (md := md) rom lo bound fit f s hp ⟨beginAt,idx,degree⟩ run
  have low (k : Nat) : u.mem (t k) = s.mem (t k) := by
    rw [mu,memWrite_ne (before_tmp _ fit _).symm,
        memWrite_ne (by unfold StdRam.S2 t Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
  obtain ⟨k,v,hk,hv,pv,mv,rv⟩ :=
    Messages.exec_sum (x := md) (y := total) (by decide) (by decide) (by decide) add g u pu
      ⟨(low _).trans degree,(low _).trans sum⟩ ru
  rw [Nat.add_comm md total] at mv
  obtain ⟨l,w,hl,hw,pw,⟨lim,app⟩,rw'⟩ :=
    exec_check (total := total+md) rom (by decide) (by decide)
      (by unfold Goldilocks.order; omega) test k v pv (by dsimp only; rw [mv,memWrite_same]) rv
  obtain ⟨r,z,hr,hz,pz,mz,rz⟩ :=
    Messages.exec_advance (i := j) (by decide) (by decide) inc l w pw
      (by dsimp only; rw [app _ (tmp _),mv,memWrite_ne (by decide),low,idx]) rw'
  have atScore (q : Nat) (hq : q < 8) :
      z.mem (saved q) = memWrite s.mem (saved (j-start)) (cell md) (saved q) := by
    rw [mz,memWrite_ne (before_tmp _ hq _),app _ (score_mem _),mv,memWrite_ne (before_tmp _ hq _),mu]
    by_cases eq : q = j-start
    · subst q; rw [memWrite_same,memWrite_same]
    · have ne : saved q ≠ saved (j-start) := by unfold saved; omega
      rw [memWrite_ne ne,memWrite_ne ne,memWrite_ne (by unfold saved Hop3ProdRam.friRow StdRam.S2; omega)]
  refine ⟨r,z,by omega,by omega,pz,⟨lim,
    by rw [mz,memWrite_ne (by decide),app _ (tmp _),mv,memWrite_same],
    by rw [mz,memWrite_same],?_,?_⟩,rz⟩
  · intro q hq
    rw [atScore _ (by omega)]
    by_cases eq : q = j-start
    · subst q; exact ⟨md,by omega,memWrite_same _ _ _⟩
    · obtain ⟨d,b,read⟩ := prior q (by omega)
      exact ⟨d,by omega,by rw [memWrite_ne (by unfold saved; omega),read]⟩
  · intro a ha
    obtain ⟨ram,n17,n18,_,outside⟩ := ha
    unfold protectedRam Ram.B2_NEXT_H Ram.CONST_ONE Ram.SP StdRam.APP_BASE at ram
    rw [mz,memWrite_ne n18,app _ (.inl ram),mv,memWrite_ne n17,mu,
        memWrite_ne (by unfold saved; omega),memWrite_ne (by unfold StdRam.S2; omega)]

end Passes

namespace Passes

private theorem exec_first_step (rom : Checked prog) (lo : start ≤ j) (more : j < stop)
    (hi : stop ≤ len) (width : stop ≤ start+8) (small : total < 1024) :
    exec prog pubIo tape 3137 3129
      (fun s => FirstState s.mem ci nodeCur count off len group start stop j total)
      (fun s u => ∃ sum < 1024, FirstState u.mem ci nodeCur count off len group start stop (j+1) sum ∧
        MemAgreeOn firstFrame s.mem u.mem) := by
  intro f s hp live run
  have rows := live.view.rows
  obtain ⟨g,u,hg,hu,pu,⟨d,lim,val,keep⟩,ru⟩ :=
    exec_arguments (ci := ci) (nodeCur := nodeCur) (count := count) (off := off)
      (group := group) rom (more.trans_le hi) f s hp ⟨live.view,live.index⟩ run
  have prior : scores u.mem (j-start) total := by
    intro q hq
    rw [keep _ ⟨.inr (.inr (by unfold saved Hop3ProdRam.friRow StdRam.APP_BASE; omega)),
      before_tmp _ (by omega) _⟩]
    exact live.prior q hq
  obtain ⟨k,v,hk,hv,pv,⟨bound,sum,index,cells,app⟩,rv⟩ :=
    exec_first_commit rom lo (by omega) (by omega) small lim g u pu
      ⟨(keep _ ⟨Zeros.reg _,by decide⟩).trans live.beginAt,
       (keep _ ⟨Zeros.reg _,by decide⟩).trans live.index,val,
       (keep _ ⟨Zeros.reg _,by decide⟩).trans live.sum,prior⟩ ru
  have same : MemAgreeOn firstFrame s.mem v.mem :=
    fun a ha => (app _ ha).trans (keep _ ⟨ha.1,ha.2.2.2.1⟩)
  exact ⟨k,v,hk.trans hg,hu.trans hv,pv,
    ⟨total+d,bound,⟨view_keep live.view (fun _ h => same _ (first_view h)),
      (same _ (first_slot (by decide))).trans live.beginAt,(same _ (first_slot (by decide))).trans live.endAt,
      index,sum,cells⟩,same⟩,rv⟩

private theorem exec_first_loop (rom : Checked prog) (lo : start ≤ j)
    (hi : stop ≤ len) (width : stop ≤ start+8) (small : total < 1024)
    (remaining : Nat) (eq : j+remaining = stop) :
    exec prog pubIo tape 3129 3309
      (fun s => FirstState s.mem ci nodeCur count off len group start stop j total)
      (fun s u => ∃ sum < 1024, FirstState u.mem ci nodeCur count off len group start stop stop sum ∧
        MemAgreeOn firstFrame s.mem u.mem) := by
  induction remaining generalizing j total with
  | zero =>
    have finished : j = stop := eq
    subst j
    intro f s hp live run
    have rows := live.view.rows
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (n := stop) (by decide) (by decide) (by decide) rom.guard1 le_rfl
        ((show stop ≤ Hop3ProdRam.maxLookups by omega).trans_lt (by decide))
        f s hp ⟨live.index,live.endAt⟩ run
    rw [ite_eq_left rfl] at pu
    exact ⟨g,u,hg,hu,pu,⟨total,small,by rw [mu]; exact live,by rw [mu]; exact memAgreeOn_refl⟩,ru⟩
  | succ r ih =>
    intro f s hp live run
    have rows := live.view.rows
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (i := j) (n := stop) (by decide) (by decide) (by decide)
        rom.guard1 (by omega) ((show stop ≤ Hop3ProdRam.maxLookups by omega).trans_lt (by decide))
        f s hp ⟨live.index,live.endAt⟩ run
    rw [ite_eq_right (show j ≠ stop by omega)] at pu
    obtain ⟨k,v,hk,hv,pv,⟨sum,lim,ready,app⟩,rv⟩ :=
      exec_first_step (ci := ci) (nodeCur := nodeCur) (count := count) (off := off) (group := group)
        rom lo (by omega) hi width small g u pu (by dsimp only; rw [mu]; exact live) ru
    rw [mu] at app
    obtain ⟨l,z,hl,hz,pz,⟨final,cap,done,kept⟩,rz⟩ :=
      ih (j := j+1) (by omega) lim (by omega) k v pv ready rv
    exact ⟨l,z,by omega,by omega,pz,⟨final,cap,done,memAgreeOn_trans app kept⟩,rz⟩

private theorem exec_first (rom : Checked prog)
    (lo : start ≤ stop) (hi : stop ≤ len) (width : stop ≤ start+8) :
    exec prog pubIo tape 3115 3309
      (fun s => View s.mem ci nodeCur count off len group ∧ s.mem (t 12) = cell start ∧
        s.mem (t 16) = cell stop)
      (fun s u => ∃ sum < 1024, FirstState u.mem ci nodeCur count off len group start stop stop sum ∧
        MemAgreeOn firstFrame s.mem u.mem) := by
  obtain ⟨init,copy⟩ := codeAt_split rom.firstInitAt (n := 6) rfl
  intro f s hp ⟨view,beginAt,endAt⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨mu,_⟩,ru⟩ :=
    Initialize.exec_set (a := t 17) (v := 0) (by decide) init f s hp trivial run
  obtain ⟨k,v,hk,hv,pv,mv,rv⟩ :=
    Initialize.exec_copy (by decide) (by decide) copy g u pu trivial ru
  have same : MemAgreeOn firstFrame s.mem v.mem :=
    fun a ha => by rw [mv,memWrite_ne ha.2.2.1,mu,memWrite_ne ha.2.1]
  have startV := (same _ (first_slot (by decide))).trans beginAt
  have stopV := (same _ (first_slot (by decide))).trans endAt
  have live : FirstState v.mem ci nodeCur count off len group start stop start 0 :=
    ⟨view_keep view (fun _ h => same _ (first_view h)),startV,stopV,
     by rw [mv,memWrite_same,mu,memWrite_ne (by decide),beginAt]; rfl,
     by rw [mv,memWrite_ne (by decide),mu,memWrite_same],fun q h => by omega⟩
  obtain ⟨l,z,hl,hz,pz,⟨sum,lim,done,app⟩,rz⟩ :=
    exec_first_loop (ci := ci) (nodeCur := nodeCur) (count := count) (off := off) (group := group)
      (total := 0) (j := start) rom le_rfl hi width (by decide) (stop-start) (by omega)
      k v pv live rv
  exact ⟨l,z,by omega,by omega,pz,⟨sum,lim,done,memAgreeOn_trans same app⟩,rz⟩

end Passes

namespace Passes

private def secondFrame (a : Nat) := protectedRam a ∧ a ≠ t 15 ∧ a ≠ t 18

private theorem second_view {a : Nat} (ha : viewFrame a) : secondFrame a := by
  obtain ⟨ram,_,ne,_⟩ := view_frame ha
  unfold t Hop3ProdRam.t at ne
  exact ⟨ram,by unfold t Hop3ProdRam.t; omega,by unfold t Hop3ProdRam.t; omega⟩

private theorem second_score {k : Nat} (hi : k < 8) : secondFrame (saved k) :=
  ⟨.inr (.inr (by unfold saved Hop3ProdRam.friRow StdRam.APP_BASE; omega)),
    before_tmp _ hi _,before_tmp _ hi _⟩

private theorem score_keep {m n : Mem} (width : stop ≤ start+8) (prior : scores m (stop-start) total)
    (app : MemAgreeOn secondFrame m n) : scores n (stop-start) total := by
  intro a ha
  rw [app _ (second_score (by omega))]
  exact prior a ha

private structure SecondState (m : Mem) (ci nodeCur count off len group start stop j total peak : Nat) :
    Prop where
  view : View m ci nodeCur count off len group
  beginAt : m (t 12) = cell start
  endAt : m (t 16) = cell stop
  index : m (t 18) = cell j
  sum : m (t 17) = cell total
  prior : scores m (stop-start) total
  value : m (t 15) = cell peak
  valid : total+1 ≤ peak

private theorem exec_second_init (rom : Checked prog) (width : stop ≤ start+8)
    (sum : total < 1024) (small : peak < 1024) :
    exec prog pubIo tape 3309 3373
      (fun s => FirstState s.mem ci nodeCur count off len group start stop stop total ∧
        s.mem (t 15) = cell peak)
      (fun s u => ∃ best < 1024, peak ≤ best ∧
        SecondState u.mem ci nodeCur count off len group start stop start total best ∧
        MemAgreeOn secondFrame s.mem u.mem) := by
  obtain ⟨inc,c1⟩ := codeAt_split rom.secondInitAt (n := 9) rfl
  obtain ⟨ld,tail⟩ := codeAt_split inc (n := 3) rfl
  obtain ⟨add,store⟩ := codeAt_split tail (n := 1) rfl
  obtain ⟨test,c2⟩ := codeAt_split c1 (n := 15) rfl
  obtain ⟨update,init⟩ := codeAt_split c2 (n := 32) rfl
  intro f s hp ⟨live,maximum⟩ run
  obtain ⟨g,u,hg,hu,pu,eu,ru⟩ := exec_emitLoadAbs (by decide) ld f s hp trivial run
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ := exec_addi 1 (codeAt_head add) g u pu trivial ru
  obtain ⟨l,w,hl,hw,pw,ew,rw'⟩ := exec_emitStoreR0Abs (by decide) store k v pv trivial rv
  have mw : w.mem = memWrite s.mem StdRam.S2 (cell (total+1)) := by
    simp only [ew,ev,eu,live.sum,cell,GoldilocksExt5.embed,gl_add_ofNat_eq]
  obtain ⟨r,z,hr,hz,pz,⟨bound,app⟩,rz⟩ :=
    exec_check (total := total+1) rom (by decide) (by decide) (by unfold Goldilocks.order; omega)
      test l w pw (by dsimp only; rw [mw,memWrite_same]) rw'
  obtain ⟨b,x,hb,hx,px,⟨value,kept⟩,rx⟩ :=
    exec_max (pc := 3333) rom (by decide) (by decide) (by decide) (.inr (by decide)) (tmp _)
      small bound update r z pz
      ⟨by rw [app _ (tmp _),mw,memWrite_ne (by decide),maximum],
       by rw [app _ (.inr (by decide)),mw,memWrite_same]⟩ rz
  obtain ⟨d,y,hd,hy,py,my,ry⟩ :=
    Initialize.exec_copy (by decide) (by decide) init b x px trivial rx
  have same (a : Nat) (ha : protectedRam a) (ne : a ≠ t 15) : x.mem a = s.mem a := by
    rw [kept _ ⟨.inl ha,ne⟩,app _ (.inl ha),mw,memWrite_ne (by
      unfold protectedRam StdRam.APP_BASE Ram.SP Ram.B2_NEXT_H Ram.CONST_ONE at ha
      unfold StdRam.S2
      omega)]
  have frame : MemAgreeOn secondFrame s.mem y.mem :=
    fun a ha => by rw [my,memWrite_ne ha.2.2,same _ ha.1 ha.2.1]
  exact ⟨d,y,by omega,by omega,py,⟨max peak (total+1),by omega,by omega,
    ⟨view_keep live.view (fun _ h => frame _ (second_view h)),
      (frame _ ⟨Zeros.reg _,by decide⟩).trans live.beginAt,
      (frame _ ⟨Zeros.reg _,by decide⟩).trans live.endAt,
      by rw [my,memWrite_same,same _ (Zeros.reg _) (by decide),live.beginAt]; rfl,
      (frame _ ⟨Zeros.reg _,by decide⟩).trans live.sum,score_keep width live.prior frame,
      by rw [my,memWrite_ne (by decide),value],by omega⟩,frame⟩,ry⟩

private theorem exec_candidate {deg : Nat} (code : CodeAt prog 3423 candidate)
    (lim : j < 8) (smaller : md ≤ total) (bound : total < 1024) :
    exec prog pubIo tape 3423 3444
      (fun s => s.mem StdRam.S3 = cell j ∧ s.mem (saved j) = cell md ∧
        s.mem (t 17) = cell total ∧ s.mem StdRam.S2 = cell deg)
      (fun s u => u.mem = memWrite s.mem StdRam.S4 (cell (deg+(total-md)))) := by
  obtain ⟨ld,c1⟩ := codeAt_split code (n := 6) rfl
  obtain ⟨mov,c2⟩ := codeAt_split c1 (n := 1) rfl
  obtain ⟨read,c3⟩ := codeAt_split c2 (n := 3) rfl
  obtain ⟨ops,c4⟩ := codeAt_split c3 (n := 2) rfl
  obtain ⟨source,c5⟩ := codeAt_split c4 (n := 3) rfl
  obtain ⟨add,put⟩ := codeAt_split c5 (n := 1) rfl
  intro f s hp ⟨off,val,sum,mult⟩ run
  have addr : (s.mem StdRam.S3).c0.toNat + Hop3ProdRam.friRow = saved j := by
    rw [off]
    change (Goldilocks.ofNat j).toNat + _ = _
    rw [gl_toNat_ofNat_of_lt (lim.trans (by decide)),Nat.add_comm]
  obtain ⟨g,u,hg,hu,pu,⟨_,_,get,mu,_⟩,ru⟩ :=
    exec_emitLoadIdx (by decide) ld f s hp (by
      dsimp only; rw [addr]; unfold saved Hop3ProdRam.friRow Goldilocks.order; omega) run
  rw [addr,val] at get
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ :=
    exec_movFromR0 2 (by decide) (codeAt_head mov) g u pu trivial ru
  obtain ⟨l,w,hl,hw,pw,ew,rw'⟩ := exec_emitLoadAbs (by decide) read k v pv trivial rv
  obtain ⟨r,z,hr,hz,pz,ez,rz⟩ := exec_subR 2 (by decide) (codeAt_head ops) l w pw trivial rw'
  obtain ⟨b,x,hb,hx,px,ex,rx⟩ := exec_movFromR0 2 (by decide) (ops 1 (by decide)) r z pz trivial rz
  obtain ⟨d,y,hd,hy,py,ey,ry⟩ := exec_emitLoadAbs (by decide) source b x px trivial rx
  obtain ⟨o,q,ho,hq,pq,eq,rq⟩ := exec_addR 2 (by decide) (codeAt_head add) d y py trivial ry
  obtain ⟨a,p,ha,ht,pp,ep,rp⟩ := exec_emitStoreR0Abs (by decide) put o q pq trivial rq
  refine ⟨a,p,by omega,by omega,pp,?_,rp⟩
  simp only [ep,eq,ey,ex,ez,ew,ev,VmState.getReg,VmState.setReg,mu,get,sum,mult,cell,
    GoldilocksExt5.embed,Widths.sub_nat (bound.trans (by decide)) smaller,gl_add_ofNat_eq]

end Passes

namespace Passes

private theorem exec_second_step (rom : Checked prog) (lo : start ≤ j) (more : j < stop)
    (hi : stop ≤ len) (width : stop ≤ start+8) (small : peak < 1024) :
    exec prog pubIo tape 3381 3373
      (fun s => SecondState s.mem ci nodeCur count off len group start stop j total peak)
      (fun s u => ∃ best < 1024, peak ≤ best ∧
        SecondState u.mem ci nodeCur count off len group start stop (j+1) total best ∧
        MemAgreeOn secondFrame s.mem u.mem) := by
  have tail := codeAt_append_right (codeAt_append_right rom.secondRowAt)
  obtain ⟨diff,c1⟩ := codeAt_split tail (n := 13) rfl
  obtain ⟨compute,c2⟩ := codeAt_split c1 (n := 21) rfl
  obtain ⟨test,c3⟩ := codeAt_split c2 (n := 15) rfl
  obtain ⟨update,inc⟩ := codeAt_split c3 (n := 32) rfl
  intro f s hp live run
  have valid := live.valid
  have rows := live.view.rows
  have fit : j-start < 8 := by omega
  obtain ⟨md,bound,score⟩ := live.prior (j-start) (by omega)
  obtain ⟨g,u,hg,hu,pu,⟨deg,lim,mu⟩,ru⟩ :=
    exec_multiplicity (ci := ci) (nodeCur := nodeCur) (count := count) (off := off)
      (group := group) rom (more.trans_le hi) f s hp ⟨live.view,live.index⟩ run
  obtain ⟨k,v,hk,hv,pv,mv,rv⟩ :=
    exec_difference (by decide) lo (by omega) diff g u pu
      ⟨by rw [mu,memWrite_ne (by decide),live.beginAt],
       by rw [mu,memWrite_ne (by decide),live.index]⟩ ru
  rw [mu] at mv
  obtain ⟨l,w,hl,hw,pw,mw,rw'⟩ :=
    exec_candidate (deg := deg) compute fit bound (by omega) k v pv
      ⟨by rw [mv,memWrite_same],
       by rw [mv,memWrite_ne (by unfold saved Hop3ProdRam.friRow StdRam.S3; omega),
         memWrite_ne (by unfold saved Hop3ProdRam.friRow StdRam.S2; omega),score],
       by rw [mv,memWrite_ne (by decide),memWrite_ne (by decide),live.sum],
       by rw [mv,memWrite_ne (by decide),memWrite_same]⟩ rv
  rw [mv] at mw
  obtain ⟨r,z,hr,hz,pz,⟨cap,app⟩,rz⟩ :=
    exec_check (total := deg+(total-md)) rom (by decide) (by decide)
      (by unfold Goldilocks.order; omega) test l w pw (by dsimp only; rw [mw,memWrite_same]) rw'
  have earlier (a : Nat) (ha : protectedRam a) : z.mem a = s.mem a := by
    rw [app _ (.inl ha),mw]
    unfold protectedRam Ram.B2_NEXT_H Ram.CONST_ONE Ram.SP StdRam.APP_BASE at ha
    rw [memWrite_ne (by unfold StdRam.S4; omega),memWrite_ne (by unfold StdRam.S3; omega),
        memWrite_ne (by unfold StdRam.S2; omega)]
  obtain ⟨b,x,hb,hx,px,⟨newMax,kept⟩,rx⟩ :=
    exec_max (pc := 3459) rom (by decide) (by decide) (by decide) (.inr (by decide)) (tmp _)
      small cap update r z pz
      ⟨by rw [earlier _ (Zeros.reg _),live.value],
       by rw [app _ (.inr (by decide)),mw,memWrite_same]⟩ rz
  obtain ⟨d,y,hd,hy,py,my,ry⟩ := Messages.exec_advance (i := j) (by decide) (by decide)
    inc b x px (by dsimp only; rw [kept _ ⟨tmp _,by decide⟩,earlier _ (Zeros.reg _),live.index]) rx
  have frame : MemAgreeOn secondFrame s.mem y.mem := fun a ha => by
    rw [my,memWrite_ne ha.2.2,kept _ ⟨.inl ha.1,ha.2.1⟩,earlier _ ha.1]
  exact ⟨d,y,by omega,by omega,py,⟨max peak (deg+(total-md)),by omega,by omega,
    ⟨view_keep live.view (fun _ h => frame _ (second_view h)),
      (frame _ ⟨Zeros.reg _,by decide⟩).trans live.beginAt,
      (frame _ ⟨Zeros.reg _,by decide⟩).trans live.endAt,by rw [my,memWrite_same],
      (frame _ ⟨Zeros.reg _,by decide⟩).trans live.sum,score_keep width live.prior frame,
      by rw [my,memWrite_ne (by decide),newMax],by omega⟩,frame⟩,ry⟩

private theorem exec_second_loop (rom : Checked prog) (lo : start ≤ j)
    (hi : stop ≤ len) (width : stop ≤ start+8) (small : peak < 1024)
    (remaining : Nat) (eq : j+remaining = stop) :
    exec prog pubIo tape 3373 3501
      (fun s => SecondState s.mem ci nodeCur count off len group start stop j total peak)
      (fun s u => ∃ best < 1024, peak ≤ best ∧ u.mem (t 15) = cell best ∧
        MemAgreeOn secondFrame s.mem u.mem) := by
  induction remaining generalizing j peak with
  | zero =>
    have finished : j = stop := eq
    subst j
    intro f s hp live run
    have rows := live.view.rows
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (n := stop) (by decide) (by decide) (by decide) rom.guard2 le_rfl
        ((show stop ≤ Hop3ProdRam.maxLookups by omega).trans_lt (by decide))
        f s hp ⟨live.index,live.endAt⟩ run
    rw [ite_eq_left rfl] at pu
    exact ⟨g,u,hg,hu,pu,⟨peak,small,le_rfl,by rw [mu,live.value],by rw [mu]; exact memAgreeOn_refl⟩,ru⟩
  | succ r ih =>
    intro f s hp live run
    have rows := live.view.rows
    obtain ⟨g,u,hg,hu,pu,mu,ru⟩ :=
      Messages.exec_test (i := j) (n := stop) (by decide) (by decide) (by decide)
        rom.guard2 (by omega) ((show stop ≤ Hop3ProdRam.maxLookups by omega).trans_lt (by decide))
        f s hp ⟨live.index,live.endAt⟩ run
    rw [ite_eq_right (show j ≠ stop by omega)] at pu
    obtain ⟨k,v,hk,hv,pv,⟨best,lim,le,ready,app⟩,rv⟩ :=
      exec_second_step (ci := ci) (nodeCur := nodeCur) (count := count) (off := off)
        (group := group) (total := total) rom lo (by omega) hi width small g u pu
        (by dsimp only; rw [mu]; exact live) ru
    rw [mu] at app
    obtain ⟨l,z,hl,hz,pz,⟨final,cap,le',result,kept⟩,rz⟩ :=
      ih (j := j+1) (by omega) lim (by omega) k v pv ready rv
    exact ⟨l,z,by omega,by omega,pz,⟨final,cap,le.trans le',result,memAgreeOn_trans app kept⟩,rz⟩

private theorem both (rom : Checked prog)
    (lo : start ≤ stop) (hi : stop ≤ len) (width : stop ≤ start+8) (small : peak < 1024) :
    exec prog pubIo tape 3115 3501
      (fun s => View s.mem ci nodeCur count off len group ∧ s.mem (t 12) = cell start ∧
        s.mem (t 16) = cell stop ∧ s.mem (t 15) = cell peak)
      (fun s u => ∃ best < 1024, peak ≤ best ∧ u.mem (t 15) = cell best ∧ u.mem (t 16) = cell stop ∧
        MemAgreeOn frame s.mem u.mem) := by
  intro f s hp ⟨view,first,last,initial⟩ run
  obtain ⟨g,u,hg,hu,pu,⟨sum,lim,live,app⟩,ru⟩ :=
    exec_first (ci := ci) (nodeCur := nodeCur) (count := count) (off := off) (group := group)
      rom lo hi width f s hp ⟨view,first,last⟩ run
  obtain ⟨k,v,hk,hv,pv,⟨next,cap,le,ready,keep⟩,rv⟩ :=
    exec_second_init (ci := ci) (nodeCur := nodeCur) (count := count) (off := off) (group := group)
      (len := len) rom width lim small g u pu
      ⟨live,(app _ (first_slot (by decide))).trans initial⟩ ru
  obtain ⟨l,w,hl,hw,pw,⟨best,bound,le',result,kept⟩,rw'⟩ :=
    exec_second_loop (ci := ci) (nodeCur := nodeCur) (count := count) (off := off) (group := group)
      (j := start) (total := sum) rom le_rfl hi width cap (stop-start) (by omega) k v pv ready rv
  have same := memAgreeOn_trans keep kept
  refine ⟨l,w,by omega,by omega,pw,⟨best,bound,le.trans le',result,
    (kept _ ⟨Zeros.reg _,by decide⟩).trans ready.endAt,?_⟩,rw'⟩
  intro a ha
  obtain ⟨ram,_,ne,buf⟩ := ha
  unfold t Hop3ProdRam.t at ne
  rw [same _ ⟨ram,by unfold t Hop3ProdRam.t; omega,by unfold t Hop3ProdRam.t; omega⟩,
    app _ ⟨ram,by unfold t Hop3ProdRam.t; omega,by unfold t Hop3ProdRam.t; omega,
      by unfold t Hop3ProdRam.t; omega,buf⟩]

end Passes

/-- Both lookup-degree passes for one group. All reads are from the
stored argument ranges and the same node table. -/
theorem Chunks.exec_passes (rom : Checked prog)
    (lo : start ≤ stop) (hi : stop ≤ len) (width : stop ≤ start+8) (small : peak < 1024) :
    exec prog pubIo tape 3115 3501
      (fun s => View s.mem ci nodeCur count off len group ∧ s.mem (t 12) = cell start ∧
        s.mem (t 16) = cell stop ∧ s.mem (t 15) = cell peak)
      (fun s u => ∃ best < 1024, peak ≤ best ∧ u.mem (t 15) = cell best ∧ u.mem (t 16) = cell stop ∧
        MemAgreeOn frame s.mem u.mem) :=
  Passes.both rom lo hi width small

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Chunks.exec_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Chunks.exec_passes

end Cryptix.CertiWHIR.Exec.Hop3Rom
