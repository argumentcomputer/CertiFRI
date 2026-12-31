import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Prefix
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1Complete

/-! # Hop 3 production system decoding

Accumulate the circuit table in execution order. Only already allocated
slices have to survive each later iteration. After the terminating guard,
the optional preprocessing commitment is checked against the accumulated
preprocessing rank. The resulting system and digest metadata satisfy the
full input invariant of the checked VK hash.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open Chunks (cell cm t Mem)
open CircuitStep
open private ObserveVk.digest_preserved from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {fri : FriParams} {start count : Nat} {key claim : Digest64}
  {m u : Mem} {p : Pos} {items : Array Item}

namespace CircuitStep

private theorem check_entry (ok : ProductionRom.checkDecoder prog = true) :
    ProductionRom.checkEntry prog = true := by
  simp only [ProductionRom.checkDecoder,ProductionRom.checkChunks,ProductionRom.checkWidths,
    ProductionRom.checkLookups,ProductionRom.checkZeros,ProductionRom.checkNodes,
    Bool.and_eq_true] at ok
  exact ok.1.1.1.1.1.1

private theorem kept {a : Nat} (ha : prior p a) : Prep.frame a := by
  unfold prior Hop3ProdRam.circMeta Hop3ProdRam.nodeMeta Hop3ProdRam.constPool
    Hop3ProdRam.zeros Hop3ProdRam.lkpMeta Hop3ProdRam.lkpArgs at ha
  unfold Prep.frame Zeros.protectedRam StdRam.APP_BASE Hop3ProdRam.hasPrep Hop3ProdRam.prepCommit
  omega

private theorem fri_kept (keep : MemAgreeOn Prep.frame m u) (input : Hop3FriRamInv m fri) :
    Hop3FriRamInv u fri := by
  unfold Hop3FriRamInv
  rw [keep Hop3ProdRam.pLb (by unfold Prep.frame Zeros.protectedRam; decide),
    keep Hop3ProdRam.pLfp (by unfold Prep.frame Zeros.protectedRam; decide),
    keep Hop3ProdRam.pMla (by unfold Prep.frame Zeros.protectedRam; decide),
    keep Hop3ProdRam.pNq (by unfold Prep.frame Zeros.protectedRam; decide),
    keep Hop3ProdRam.pCpow (by unfold Prep.frame Zeros.protectedRam; decide),
    keep Hop3ProdRam.pQpow (by unfold Prep.frame Zeros.protectedRam; decide),
    keep Hop3ProdRam.pLogFinH (by unfold Prep.frame Zeros.protectedRam; decide),
    keep Hop3ProdRam.pFinPolyLen (by unfold Prep.frame Zeros.protectedRam; decide)]
  exact input

private theorem prepared (pre : Prefix m fri p items) (pos : 0 < p.rank) :
    ∃ i < items.size, ((items.map Item.prep).getD i none).isSome := by
  by_contra absent
  have zero := pre.rank.mpr (by
    intro i hi
    have bad := fun (h : ((items.map Item.prep).getD i none).isSome) => absent ⟨i,hi,h⟩
    cases eq : items[i].prep with
    | none => rfl
    | some j => exact False.elim (bad (by simp [Array.getD,hi,eq])))
  omega

/-- The terminating iteration and commitment read produce precisely the
input required at the key hash. All `getD` reads are in bounds. -/
private theorem assembled (pre : Prefix m fri p items) (done : p.ci = count)
    (live : Entry.Live m start key claim fri count) (keep : MemAgreeOn Prep.frame m u)
    (commitment : Prep.Result u p.rank) :
    ∃ d, Hop3Phase1MemInv u (system items fri d) (keyMeta items) := by
  have length : items.size = count := pre.size.trans done
  have valid (d : Option Digest64) : (system items fri d).circuits.size = count := by
    simp [system,length]
  have app : MemAgreeOn (prior p) m u := fun _ ha => keep _ (kept ha)
  have same := (keep _ (by unfold Prep.frame Zeros.protectedRam; decide)).trans live.mem_nCirc
  rcases commitment with ⟨zero,absent⟩ | ⟨pos,present,d,digest⟩
  · refine ⟨none,fri_kept keep live.fri_ok,rfl,by rw [valid]; exact live.ncirc_pos,
      by rw [valid]; exact live.ncirc_le,by simp [system],by simp [keyMeta,system],
      by simp [keyMeta,system],by rw [valid]; exact same,pre.circuit app none,absent,?_⟩
    intro i hi
    have lt : i < items.size := by simpa [system] using hi
    simp [system,Array.getD,lt,pre.rank.mp zero i lt]
  · obtain ⟨i,hi,found⟩ := prepared pre pos
    exact ⟨some d,fri_kept keep live.fri_ok,rfl,by rw [valid]; exact live.ncirc_pos,
      by rw [valid]; exact live.ncirc_le,by simp [system],by simp [keyMeta,system],
      by simp [keyMeta,system],by rw [valid]; exact same,pre.circuit app (some d),
      present,digest,i,by simpa [system] using hi,found⟩

private theorem public_kept (keep : MemAgreeOn Prep.frame m u) {base : Nat} {d : Digest64}
    (low : StdRam.APP_BASE ≤ base) (high : base+16 ≤ Hop3ProdRam.prepCommit)
    (input : DigestLimbsAt m base d) : DigestLimbsAt u base d := by
  apply ObserveVk.digest_preserved _ input
  intro j hj
  apply keep
  unfold Prep.frame Zeros.protectedRam Hop3ProdRam.hasPrep Hop3ProdRam.prepCommit
  unfold Hop3ProdRam.prepCommit at high
  omega

/-- Output of the system decoder before hashing the VK. -/
def Decoded (m : Mem) (start : Nat) (key claim : Digest64) (fri : FriParams) : Prop :=
  ∃ (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta),
    sys.fri = fri ∧ Hop3Phase1MemInv m sys vkMeta ∧
    m Ram.SP = cell Ram.CALL_STACK_BASE ∧ m Ram.B2_NEXT_H = cell start ∧
    DigestLimbsAt m Hop3ProdRam.pubInnerVk key ∧ DigestLimbsAt m Hop3ProdRam.pubClaimDig claim

private theorem loop (ok : ProductionRom.checkDecoder prog = true)
    (remaining : Nat) (todo : p.ci + remaining = count) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 1227 3624
      (fun s => Ready s.mem start key claim fri count p ∧ Prefix s.mem fri p items)
      (fun s u => Decoded u.mem start key claim fri ∧ u.mem Ram.CONST_ONE = s.mem Ram.CONST_ONE ∧
        u.mem Hop3ProdRam.constInv7 = s.mem Hop3ProdRam.constInv7) := by
  induction remaining generalizing p items with
  | zero =>
    intro f s pc ⟨ready,pre⟩ run
    have eq : p.ci = count := todo
    have live := ready.live
    have guard := ProductionRom.circuit_guard (pubIo := pubIo) (tape := tape)
      (memSize := hop3Cdhz25ProdConfig.memSize) (check_entry ok) eq.le live.ncirc_le
    rw [ite_eq_left eq] at guard
    obtain ⟨g,b,hg,hb,pb,mb,rb⟩ := guard f s pc ⟨ready.index,live.mem_nCirc⟩ run
    have rank := ready.rank_le.trans (ready.ci_le.trans live.ncirc_le)
    obtain ⟨j,u,hj,hu,pu,⟨commit,keep⟩,ru⟩ :=
      ProductionRom.commitment ok rank g b pb
        (by dsimp only; rw [mb]; exact ⟨ready.rank,live.mem_sp⟩) rb
    rw [mb] at keep
    obtain ⟨d,inv⟩ := assembled pre eq live keep commit
    exact ⟨j,u,hj.trans hg,hb.trans hu,pu,
      ⟨⟨system items fri d,keyMeta items,rfl,inv,
        (keep _ (by unfold Prep.frame Zeros.protectedRam; decide)).trans live.mem_sp,
        (keep _ (by unfold Prep.frame Zeros.protectedRam; decide)).trans live.mem_b2Next,
        public_kept keep (by decide) (by decide) live.pubInnerVk_ok,
        public_kept keep (by decide) (by decide) live.pubClaimDig_ok⟩,
        keep _ (by unfold Prep.frame Zeros.protectedRam; decide),
        keep _ (by unfold Prep.frame Zeros.protectedRam; decide)⟩,ru⟩
  | succ rem ih =>
    intro f s pc ⟨ready,pre⟩ run
    have more : p.ci < count := by omega
    obtain ⟨g,b,hg,hb,pb,⟨h,xs,n,zs,user,ls,last,step⟩,rb⟩ :=
      ProductionRom.circuit_step (start := start) (key := key) (claim := claim)
        (fri := fri) (Bool.and_eq_true_iff.mp ok).1 more f s pc ready run
    have next : (p.next h xs n zs ls last).ci + rem = count := by
      simp only [Pos.next]; omega
    obtain ⟨j,u,hj,hu,pu,out,ru⟩ :=
      ih (items := items.push (item h xs zs ls user)) next g b pb
        ⟨step.ready,Prefix.advance step pre⟩ rb
    exact ⟨j,u,hj.trans hg,hb.trans hu,pu,
      ⟨out.1,out.2.1.trans step.one,out.2.2.trans step.inv7⟩,ru⟩

end CircuitStep

/-- Decode the full system and retain the startup one and inverse coset
shift on that same execution. -/
theorem ProductionRom.decode_system_with_one (ok : ProductionRom.checkDecoder prog = true) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 1160 3624
      (fun s => Hop3StartupRamInv s.mem start key claim fri)
      (fun _ u => CircuitStep.Decoded u.mem start key claim fri ∧
        u.mem Ram.CONST_ONE = GoldilocksExt5.embed (Goldilocks.ofNat 1) ∧
        u.mem Hop3ProdRam.constInv7 = GoldilocksExt5.embed inv7Gl) := by
  intro f s pc init run
  obtain ⟨g,b,hg,hb,pb,⟨count,live,cursors,keep⟩,rb⟩ :=
    ProductionRom.circuit_start (romB2Start := start) (innerVk := key)
      (claimDig := claim) (fri := fri) (CircuitStep.check_entry ok) f s pc init run
  have ready : Ready b.mem start key claim fri count initial :=
    ⟨live,cursors 0 (by decide),cursors 1 (by decide),cursors 2 (by decide),cursors 3 (by decide),
      cursors 4 (by decide),cursors 5 (by decide),cursors 6 (by decide),Nat.zero_le _,
      Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,le_rfl⟩
  obtain ⟨j,u,hj,hu,pu,out,ru⟩ := CircuitStep.loop (start := start)
    (key := key) (claim := claim) (fri := fri) (count := count) (p := initial)
    (items := #[]) ok count (Nat.zero_add _) g b pb ⟨ready,Prefix.empty⟩ rb
  exact ⟨j,u,hj.trans hg,hb.trans hu,pu,⟨out.1,
    out.2.1.trans ((keep _ (by decide)).trans init.mem_c1),
    out.2.2.trans ((keep _ (by decide)).trans init.mem_inv7)⟩,ru⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_system_with_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.decode_system_with_one

/-- All production circuits, including those after nonempty pools.
The caller supplies neither decoded system data nor cursor bounds. -/
theorem ProductionRom.decode_system (ok : ProductionRom.checkDecoder prog = true) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 1160 3624
      (fun s => Hop3StartupRamInv s.mem start key claim fri)
      (fun _ u => CircuitStep.Decoded u.mem start key claim fri) := by
  intro f s pc init run
  obtain ⟨g,u,hg,hu,pu,⟨decoded,_⟩,ru⟩ :=
    ProductionRom.decode_system_with_one (start := start) (key := key) (claim := claim)
      (fri := fri) ok f s pc init run
  exact ⟨g,u,hg,hu,pu,decoded,ru⟩

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.decode_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProductionRom.decode_system


end Cryptix.CertiWHIR.Exec.Hop3Rom
