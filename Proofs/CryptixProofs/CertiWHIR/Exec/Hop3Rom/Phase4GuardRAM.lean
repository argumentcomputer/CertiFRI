import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4GuardLoop

/-! # The actual inputs of the first shard's point checks

Recover the arithmetic constants, the decoded blowup and the first
shard's log degrees through the observation, lookup, accumulator and
challenge frames. No new table, degree or inverse is supplied to the
production verifier.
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
open ProductionRom (addresses)

variable {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
  {sp fuel : Nat} {d q : Digest64} {g b c : V7Challenger}
  {x y z0 a zeta : GoldilocksExt5} {pins : Pins.Batch} {steps : List Nat}
  {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
  {vkMeta : V7VkDigestMeta}
  {m v u w k p z h r j : Mem}

namespace PointCheck

/-- The addresses that carry the constant one, inverse shift, blowup,
stage-one commitments and log degrees are untouched from PC 7263 through PC 8089. -/
def needed (addr : Nat) :=
  addr = 42 ∨ (490 ≤ addr ∧ addr ≤ 2672) ∨ (11984 ≤ addr ∧ addr < 12376)

theorem through_stage (hi : sp+1 < 42)
    (draw : LookupCalls.Drawn tape m v u sys pre b g z0 x y sp pins)
    (msgs : MessageAcc.Finished tape u w pre g z0 x y sp pins)
    (claims : ClaimAcc.Finished tape w k pre g z0 x y sp pins)
    (entry : ShardStart.Entered tape m k p sys pre c g z0 x y sp pins)
    (maps : ActiveMap.Finished tape m p z sys pre g z0 x y sp pins)
    (stage : StageTwo.Finished tape m z h sys pre c g z0 x y sp pins d) :
    MemAgreeOn needed m h := by
  intro addr ha
  unfold needed at ha
  have publicCell : VkSaved addr := by unfold VkSaved Ram.CONST_ONE StdRam.APP_BASE; omega
  have old : Pins.firstFrame addr ∧ LookupCalls.frame sp addr ∧ LookupLimbs.frame addr := by
    unfold Pins.firstFrame LookupCalls.frame LookupLimbs.frame Sample.extFrame
      StdRam.APP_BASE Hop3ProdRam.tBase Hop3ProdRam.beta Hop3ProdRam.gamma
      Hop3ProdRam.betaC Hop3ProdRam.gammaC Hop3ProdRam.forkStateH Hop3ProdRam.forkRoundId
      Hop3ProdRam.z0 Hop3ProdRam.pinnedOff Ram.CALL_STACK_BASE
    omega
  have call : MessageAcc.callFrame sp addr :=
    publicCell.elim (fun one => one.symm ▸ MessageAcc.call_one hi) (MessageAcc.call_app hi)
  have msg : MessageAcc.frame sp addr :=
    ⟨call,by unfold Hop3ProdRam.totalLogup; omega,by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩
  have claim : ClaimAcc.frame sp addr :=
    ⟨⟨call,by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩,
      by unfold Hop3ProdRam.hdrShardAcc; omega⟩
  have start : ShardStart.firstFrame addr := by
    unfold ShardStart.firstFrame ShardStart.frame ShardStart.setupFrame t Hop3ProdRam.t Hop3ProdRam.tBase
    exact ⟨⟨publicCell,by omega⟩,by omega⟩
  have mapped : ActiveMap.frame addr := by
    unfold ActiveMap.frame t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.shardActCi
    omega
  have second : StageTwo.frame addr :=
    ⟨publicCell,by unfold Hop3ProdRam.s2Commit; omega⟩
  rw [stage.same _ second,maps.same _ mapped,entry.same _ start,claims.same _ claim,
    msgs.same _ msg,draw.keep _ old]

theorem through_alpha (prior : MemAgreeOn needed m h)
    (alpha : Alpha.Finished tape m h r sys pre z0 x y pins d steps) :
    MemAgreeOn needed m r := by
  intro addr ha
  have live : Alpha.kept addr := by
    unfold needed at ha
    unfold Alpha.kept Intermediate.frame VkSaved Ram.CONST_ONE StdRam.APP_BASE
      t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.shardInterm Hop3ProdRam.alpha
    omega
  exact (alpha.same _ live).trans (prior _ ha)

theorem through_zeta (prior : MemAgreeOn needed m r)
    (out : Zeta.Finished tape m r j sys pre z0 x y a zeta pins d q steps) :
    MemAgreeOn needed m j := by
  intro addr ha
  have live : Zeta.kept addr := by
    unfold needed at ha
    unfold Zeta.kept Quotient.frame VkSaved Ram.CONST_ONE StdRam.APP_BASE
      Hop3ProdRam.qCommit Hop3ProdRam.zeta
    omega
  exact (out.same _ live).trans (prior _ ha)

theorem inputs (start : First.Tables m sys vkMeta pre)
    (one : m Ram.CONST_ONE = GoldilocksExt5.one)
    (out : Zeta.Finished tape m r j sys pre z0 x y a zeta pins d q steps)
    (same : MemAgreeOn needed m j) :
    Inputs j 0 sys.fri.logBlowup (pre.headers[0]'out.header).logDegrees zeta z0 := by
  have first := out.header
  obtain ⟨active,logs,_,_,_,values⟩ := start.phase2.shards_ok 0 first
  have size : pre.headers[0].logDegrees.size ≤ 32 := by
    rw [logs.1]
    exact (List.length_filter_le _ _).trans (List.length_range.le.trans
      (active.1.le.trans out.active.cap))
  refine ⟨out.point,out.challenges.2.2,(same _ (by unfold needed; decide)).trans one,
    (same _ (by unfold needed; decide)).trans start.phase1.fri_ok.1,out.base,
    by rw [out.position,out.logCount],?_,size,by omega⟩
  intro i hi
  have inside : needed (Hop3ProdRam.hdrLogDeg+0+i) := by
    unfold needed Hop3ProdRam.hdrLogDeg
    omega
  obtain ⟨_,_,_,bound,_⟩ := logs.2 i hi (hi.trans_eq logs.1)
  exact ⟨(same _ inside).trans (values i hi),bound⟩

/-- Both executable predicates on a shard with this decoded header. -/
def Accepted (header : ShardHeader Goldilocks Digest64) (lb : Nat)
    (zeta z0 : GoldilocksExt5) :=
  ∀ {IP CP : Type} (proof : Proof Goldilocks GoldilocksExt5 Digest64 IP CP),
    proof.active = header.active → proof.logDegrees = header.logDegrees →
    zetaOk proof zeta = true ∧ pinningPointOk lb proof z0 = true

private theorem nonzero_bit {x : GoldilocksExt5} (nz : x ≠ GoldilocksExt5.zero) :
    (!(x == 0)) = true := by
  change (!decide (x = GoldilocksExt5.zero)) = true
  rw [decide_eq_false nz]; rfl

private theorem not_one {x : GoldilocksExt5} (ne : x ≠ GoldilocksExt5.one) :
    (!(x == 1)) = true := by
  change (!decide (x = GoldilocksExt5.one)) = true
  rw [decide_eq_false ne]; rfl

theorem accepted {header : ShardHeader Goldilocks Digest64} {lb : Nat}
    (size : header.logDegrees.size = (Cryptix.CertiFRI.Stark.activeIndices header.active).length)
    (all : Valid header.logDegrees lb zeta z0) : Accepted header lb zeta z0 := by
  intro IP CP proof bits logs
  have every (i : Nat) (hi : i ∈ List.range (Cryptix.CertiFRI.Stark.activeIndices header.active).length) :
      Pass zeta z0 (header.logDegrees.getD i 0) lb := by
    have h := (List.mem_range.mp hi).trans_eq size.symm
    rw [show header.logDegrees.getD i 0 = header.logDegrees[i] by simp [Array.getD,h]]
    exact all.every i h
  unfold zetaOk pinningPointOk
  rw [bits,logs]
  refine ⟨Bool.and_eq_true_iff.mpr ⟨nonzero_bit all.point,List.all_eq_true.mpr ?_⟩,
    Bool.and_eq_true_iff.mpr ⟨nonzero_bit all.pin,List.all_eq_true.mpr ?_⟩⟩
  · intro i hi
    exact not_one (every i hi).1
  · intro i hi
    exact Bool.and_eq_true_iff.mpr ⟨not_one (every i hi).2.1,not_one (every i hi).2.2⟩

end PointCheck

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PointCheck.inputs

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PointCheck.accepted

end Cryptix.CertiWHIR.Exec.Hop3Rom
