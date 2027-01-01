import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4BatchRead

/-! # The sixteen-limb BAT_COM loops

Each loop copies exactly sixteen words and preserves the original
source. The guard checks the current counter before each read. The
frame is precise enough for the three neighboring outputs to coexist.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open ProductionRom (checkAt checkAt_iff)
open MessageAcc (t)
open NextRestart (Mem cell handle)
open private Initialize.test Initialize.exec_test Initialize.setImm Initialize.exec_set
  Initialize.copy Initialize.exec_copy
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Init
open private Messages.advance Messages.exec_advance Messages.test Messages.exec_test
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages
open private ObserveVk.digest_preserved from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}
  {pc i sh : Nat} {m u : Mem} {d : Digest64}

namespace BatchCom

variable {slot : Slot}

def frame (slot : Slot) (a : Nat) := a ≠ t 7 ∧ a ≠ t 8 ∧
  (a < dest slot ∨ dest slot+16 ≤ a)

private def safe (slot : Slot) (i a : Nat) := a ≠ t 7 ∧ a ≠ t 8 ∧ a ≠ dest slot+i

private theorem target (slot : Slot) : 336 ≤ dest slot ∧ dest slot ≤ 368 := by
  cases slot <;> decide

private theorem origin {j : Nat} (lt : j < 16) : frame slot (source slot sh+j) := by
  have lim := target slot
  unfold frame t Hop3ProdRam.t Hop3ProdRam.tBase
  cases slot <;> simp only [source,Hop3ProdRam.s2Commit,Hop3ProdRam.qCommit,Hop3ProdRam.hdrS1Com] <;> omega

private theorem keep {a : Nat} (lt : i < 16) (h : frame slot a) : safe slot i a :=
  ⟨h.1,h.2.1,by have := h.2.2; omega⟩

private theorem prior {j : Nat} (lt : i < 16) (before : j < i) : safe slot i (dest slot+j) := by
  have lim := target slot
  unfold safe t Hop3ProdRam.t Hop3ProdRam.tBase
  omega

private theorem counter (lt : i < 16) (slot : Slot) : dest slot+i < t 7 := by
  have lim := target slot
  unfold t Hop3ProdRam.t Hop3ProdRam.tBase
  omega

/-- Full embedded cells are produced even when the source has arbitrary
higher extension coordinates. -/
def Copied (m : Mem) (slot : Slot) (sh n : Nat) :=
  ∀ j, j < n → m (dest slot+j) = GoldilocksExt5.embed (m (source slot sh+j)).c0

private theorem write (valid : sh < 8) (lt : i < 16) (ord : pc < Goldilocks.order)
    (code : CodeAt prog (pc+7) (step pc slot)) :
    ExecLeadsP prog pubIo memSize tape (pc+7) pc
      (fun s => s.mem (t 0) = cell sh ∧ s.mem (t 7) = cell i)
      (fun s u => u.mem (t 7) = cell (i+1) ∧
        u.mem (dest slot+i) = GoldilocksExt5.embed (s.mem (source slot sh+i)).c0 ∧
        MemAgreeOn (safe slot i) s.mem u.mem) := by
  obtain ⟨get,c1⟩ := codeAt_split code (read_length slot)
  obtain ⟨save,c2⟩ := codeAt_split c1 (n := 5) rfl
  obtain ⟨put,advance⟩ := codeAt_split c2 (n := 12) rfl
  intro f s hp ⟨shard,idx⟩ run
  obtain ⟨j,p,hj,ht,pp,⟨mp,value⟩,rp⟩ := exec_read valid lt get f s hp ⟨shard,idx⟩ run
  obtain ⟨k,v,hk,hv,pv,ev,rv⟩ := exec_emitStoreR0Abs (by decide) save j p pp trivial rp
  have mv : v.mem = memWrite s.mem (t 8) (GoldilocksExt5.embed (s.mem (source slot sh+i)).c0) := by
    rw [ev,mp,value]
  have idxV : v.mem (t 7) = cell i := by rw [mv,memWrite_ne (by decide),idx]
  have addr : (v.mem (t 7)).c0.toNat + dest slot = dest slot+i := by
    rw [idxV]
    change (Goldilocks.ofNat i).toNat + _ = _
    rw [gl_toNat_ofNat_of_lt (lt.trans (by decide)),Nat.add_comm]
  have lower := counter lt slot
  obtain ⟨l,w,hl,hw,pw,⟨_,mw,_⟩,rw'⟩ :=
    exec_emitStoreR0IdxFrom (by decide) (by decide) put k v pv
      (by dsimp only; rw [addr]; exact lower.trans (by decide)) rv
  rw [addr] at mw
  obtain ⟨b,q,hb,hq,pq,mq,rq⟩ :=
    Messages.exec_advance (i := i) (by decide) ord advance l w pw
      (by dsimp only; rw [mw,memWrite_ne lower.ne',idxV]) rw'
  refine ⟨b,q,by omega,by omega,pq,⟨by rw [mq,memWrite_same],?_,?_⟩,rq⟩
  · rw [mq,memWrite_ne lower.ne,mw,memWrite_same,mv,memWrite_same]
    rfl
  · rintro a ⟨n7,n8,other⟩
    rw [mq,memWrite_ne n7,mw,memWrite_ne other,mv,memWrite_ne n8]

private theorem loop (valid : sh < 8) (ord : exitPc pc slot < Goldilocks.order)
    (guard : CodeAt prog pc (Initialize.test (t 7) 16 (exitPc pc slot)))
    (body : CodeAt prog (pc+7) (step pc slot)) (rem : Nat) (eq : i+rem = 16) :
    ExecLeadsP prog pubIo memSize tape pc (exitPc pc slot)
      (fun s => s.mem (t 0) = cell sh ∧ s.mem (t 7) = cell i ∧ Copied s.mem slot sh i)
      (fun s u => Copied u.mem slot sh 16 ∧ MemAgreeOn (frame slot) s.mem u.mem) := by
  induction rem generalizing i with
  | zero =>
    intro f s hp ⟨_,idx,data⟩ run
    have full : i = 16 := eq
    subst i
    obtain ⟨j,p,hj,ht,pp,⟨mp,_⟩,rp⟩ := Initialize.exec_test (n := 16)
      (by decide) ord (by decide) (by decide) guard f s hp idx run
    rw [ite_eq_left rfl] at pp
    exact ⟨j,p,hj,ht,pp,by dsimp only; rw [mp]; exact ⟨data,memAgreeOn_refl⟩,rp⟩
  | succ r ih =>
    intro f s hp ⟨shard,idx,data⟩ run
    have lt : i < 16 := by omega
    obtain ⟨j,p,hj,ht,pp,⟨mp,_⟩,rp⟩ := Initialize.exec_test (n := i)
      (by decide) ord (lt.trans (by decide)) (by decide) guard f s hp idx run
    rw [ite_eq_right lt.ne] at pp
    obtain ⟨k,v,hk,hv,pv,⟨next,word,kept⟩,rv⟩ :=
      write valid lt (by unfold exitPc at ord; omega) body j p pp
        (by dsimp only; rw [mp]; exact ⟨shard,idx⟩) rp
    rw [mp] at word kept
    have app : MemAgreeOn (frame slot) s.mem v.mem := fun a ha => kept _ (keep lt ha)
    have extended : Copied v.mem slot sh (i+1) := by
      intro j hj
      rw [app _ (origin (j := j) (by omega))]
      by_cases last : j = i
      · subst j; exact word
      · have before : j < i := by omega
        rw [kept _ (prior lt before),data j before]
    have wh : frame slot (t 0) := by
      have := target slot
      unfold frame t Hop3ProdRam.t Hop3ProdRam.tBase
      omega
    obtain ⟨l,w,hl,hw,pw,⟨done,pass⟩,rw'⟩ :=
      ih (i := i+1) (by omega) k v pv ⟨(app _ wh).trans shard,next,extended⟩ rv
    exact ⟨l,w,by omega,by omega,pw,⟨done,memAgreeOn_trans app pass⟩,rw'⟩

theorem exec_copy (valid : sh < 8) (ord : exitPc (pc+6) slot < Goldilocks.order)
    (code : CodeAt prog pc (copy pc slot)) :
    ExecLeadsP prog pubIo memSize tape pc (exitPc (pc+6) slot)
      (fun s => s.mem (t 0) = cell sh ∧ DigestLimbsAt s.mem (source slot sh) d)
      (fun s u => DigestLimbsAt u.mem (dest slot) d ∧ MemAgreeOn (frame slot) s.mem u.mem) := by
  obtain ⟨reset,c1⟩ := codeAt_split code (n := 6) rfl
  obtain ⟨guard,body⟩ := codeAt_split c1 (n := 7) rfl
  intro f s hp ⟨shard,digest⟩ run
  obtain ⟨j,p,hj,ht,pp,⟨mp,_⟩,rp⟩ :=
    Initialize.exec_set (by decide) reset f s hp trivial run
  obtain ⟨k,v,hk,hv,pv,⟨words,kept⟩,rv⟩ :=
    loop (i := 0) valid ord guard body 16 rfl j p pp
      ⟨by rw [mp,memWrite_ne (by decide),shard],by rw [mp,memWrite_same],by simp [Copied]⟩ rp
  have same : MemAgreeOn (frame slot) s.mem v.mem :=
    fun a ha => by rw [kept _ ha,mp,memWrite_ne ha.1]
  have live : DigestLimbsAt v.mem (source slot sh) d :=
    ObserveVk.digest_preserved (fun j h => same _ (origin h)) digest
  refine ⟨k,v,hk.trans hj,ht.trans hv,pv,⟨?_,same⟩,rv⟩
  intro i hi
  rw [words (2*i) (by omega),Nat.add_assoc (dest slot),words (2*i+1) (by omega)]
  have data := live i hi
  rw [Nat.add_assoc (source slot sh)] at data
  exact data

end BatchCom

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.BatchCom.exec_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BatchCom.exec_copy

end Cryptix.CertiWHIR.Exec.Hop3Rom
