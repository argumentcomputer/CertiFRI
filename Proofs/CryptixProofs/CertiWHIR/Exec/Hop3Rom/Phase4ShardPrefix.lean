import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4StaticCarry
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4BatchPayload

/-!
# Arbitrary-Shard Phase 4 Prefix (`7832..8556`)

Generalizes the shard-0-only prefix proofs (`Phase4ShardPayload`..`Phase4BatchPayload`)
to **any shard index `sh < pre.headers.size`** (`sh < 8`), composing:

1. `ShardStart.exec_shard` (`7832..7909`): restores the round-3 fork, observes `γ` and `sh`,
   and initializes `t[1] = 0`, `t[2] = sh * 32`, `t[3] = 0`.
2. `ActiveMap.exec_map` (`7909..8001`): builds the forward (`shardActCi`) and inverse
   (`ciActPos`) active-circuit tables for `pre.headers[sh].active`.
3. `StageTwo.exec_commit` (`8001..8015`): reads and observes the 16-limb `stage2Commit` `d`.
4. `Intermediate.exec_all` (`8015..8061`): reads and observes the `n_act` intermediate
   accumulators into `shardInterm[0..n_act - 1]`.
5. `ShardPrefix.exec_alpha_draw` (`8061..8068`): arbitrary-shard `α` rejection sampler
   (either records bounded sampler exhaustion or stores `α`).
6. `Quotient.exec_commit` (`8068..8082`): reads and observes the 16-limb `quotientCommit` `q`.
7. `Zeta.exec_draw` (`8082..8089`): arbitrary-shard `ζ` rejection sampler and
   `mainChallenges` transcript alignment.
8. `PointCheck.exec_all` (`8089..8375`): checks `ζ ≠ 0`, `z0 ≠ 0`, and all per-active-circuit
   domain disjointness guards (`zetaOk` and `pinningPointOk`).
9. `BatchCom.exec_open` (`8375..8556`): loads `(stage1Commit, stage2Commit, quotientCommit)`
   into `batCom[0..47]`, initializes opening-batch cursors, and enters the shard body at PC `8556`.

Preserves `Hop3StaticTablesInv`, `First.Tables`, `Phase4LoopPersistentAddr`, `totalLogup`,
`t[0] = sh`, `SP = 10`, and tracks the exact per-shard handle budget `74880`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open Cryptix.CertiWHIR.Exec.WhirVerSchedule (pushDigest64_empty_eq_toBytes)
open ProductionRom (addresses checkAt checkAt_iff)
open MessageAcc (t)
open NextRestart (Mem cell handle)
open private LookupCalls.exec_move LookupCalls.call_sample
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupCalls
open private LookupMessage.after_head from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3LookupMessage
open private sample_cases from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Ext
open private ExtSlice.room_of_le from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3ExtObserve
open private ObserveVk.digest_preserved from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk
open private BatchCom.resetFrame BatchCom.copies BatchCom.lastFrame
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase4BatchOpen

/-! ## 1. Sharp Congruence Lemmas on `Phase4LoopPersistentAddr` -/

theorem staticTableAddr_of_phase4Loop {a : Nat} (h : Hop3StaticTablesInv.addr a) :
    Phase4LoopPersistentAddr a :=
  .inl (staticTableAddr_of_phase3Persistent h)

theorem claimResults_congr_phase4Loop {m u : Mem}
    {headers : Array (ShardHeader Goldilocks Digest64)} {x y : GoldilocksExt5} {n : Nat}
    (hCap : n ≤ 8) (h : MemAgreeOn Phase4LoopPersistentAddr m u)
    (res : ClaimAcc.Results m headers x y n) :
    ClaimAcc.Results u headers x y n := by
  intro j hj hlt
  have hmem : Phase4LoopPersistentAddr (Hop3ProdRam.hdrShardAcc + j) := by
    right; right; right; left
    unfold Hop3ProdRam.hdrShardAcc Hop3ProdRam.claimsOff
    omega
  rw [h _ hmem]
  exact res j hj hlt

private theorem rowOffsets_congr {m u : Mem} {base cursor : Nat} {rows : List Pins.Row}
    (h : MemAgreeOn Phase4LoopPersistentAddr m u)
    (hbound : base + rows.length ≤ 256)
    (ho : Pins.RowOffsets m base cursor rows) :
    Pins.RowOffsets u base cursor rows := by
  induction rows generalizing base cursor with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨hcell, hrest⟩ := ho
    simp only [List.length_cons] at hbound
    have ha : Phase4LoopPersistentAddr (Hop3ProdRam.pinnedOff + base) := by
      right; right; right; right
      unfold Hop3ProdRam.pinnedOff Hop3ProdRam.shardActCi
      omega
    exact ⟨(h _ ha).trans hcell, ih (by omega) hrest⟩

private theorem offsets_congr {m u : Mem} {base cursor : Nat} {shards : List Pins.Shard}
    (h : MemAgreeOn Phase4LoopPersistentAddr m u)
    (hbound : base + Hop3ProdRam.maxCirc * shards.length ≤ 256)
    (hrows : ∀ s ∈ shards, s.size ≤ Hop3ProdRam.maxCirc)
    (ho : Pins.Offsets m base cursor shards) :
    Pins.Offsets u base cursor shards := by
  induction shards generalizing base cursor with
  | nil => trivial
  | cons s ss ih =>
    obtain ⟨hrow, hrest⟩ := ho
    simp only [List.length_cons, Hop3ProdRam.maxCirc] at hbound ⊢
    have hs : s.toList.length ≤ 32 := by
      have := hrows s (.head _); unfold Hop3ProdRam.maxCirc at this
      simpa [Array.length_toList] using this
    exact ⟨rowOffsets_congr h (by omega) hrow,
      ih (by unfold Hop3ProdRam.maxCirc; omega) (fun s' hs' => hrows s' (.tail _ hs')) hrest⟩

theorem pinsStored_congr_phase4Loop {m u : Mem}
    {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
    {pins : Pins.Batch}
    (hCircLe : sys.circuits.size ≤ Hop3ProdRam.maxCirc)
    (hShardsLe : pre.headers.size ≤ 8)
    (hActSz : ∀ sh (hsh : sh < pre.headers.size), (pre.headers[sh]'hsh).active.size = sys.circuits.size)
    (hValid : pinsOk sys pre pins = true)
    (h : MemAgreeOn Phase4LoopPersistentAddr m u)
    (stored : Pins.Stored m pins) :
    Pins.Stored u pins := by
  unfold pinsOk at hValid
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hValid
  obtain ⟨hPinSz, hEach⟩ := hValid
  have hbound : 0 + Hop3ProdRam.maxCirc * pins.toList.length ≤ 256 := by
    rw [Array.length_toList, hPinSz]; unfold Hop3ProdRam.maxCirc; omega
  have hrows : ∀ s ∈ pins.toList, s.size ≤ Hop3ProdRam.maxCirc := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hi' : i < pins.size := by simpa using hi
    have hiH : i < pre.headers.size := hPinSz ▸ hi'
    have hmem : (pre.headers[i]'hiH, pins[i]'hi') ∈ pre.headers.toList.zip pins.toList := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp [hiH, hi'], by simp⟩
    have hshOk := hEach _ hmem
    unfold shardPinsOk at hshOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hshOk
    have hlen : (Stark.activeIndices (pre.headers[i]'hiH).active).length ≤
        (pre.headers[i]'hiH).active.size := by
      unfold Stark.activeIndices
      exact (List.length_filter_le _ _).trans List.length_range.le
    have hszEq : (pre.headers[i]'hiH).active.size = sys.circuits.size := hActSz i hiH
    have hszPin : (pins.toList[i]'hi).size = (Stark.activeIndices (pre.headers[i]'hiH).active).length :=
      hshOk.1
    omega
  refine ⟨stored.cap, fun i hi => ?_, offsets_congr h hbound hrows stored.offsets⟩
  have hcap := stored.cap
  have ha : Phase4LoopPersistentAddr (Hop3ProdRam.pinnedVals + i) := by
    right; right; right; right
    unfold Hop3ProdRam.pinnedOff Hop3ProdRam.pinnedVals Hop3ProdRam.maxPinned
      Hop3ProdRam.shardActCi at *
    omega
  exact (h _ ha).trans (stored.cells i hi)

theorem lookupLimbs_congr_phase4Loop {m u : Mem} {x y : GoldilocksExt5}
    (h : MemAgreeOn Phase4LoopPersistentAddr m u)
    (slots : LookupLimbs.Slots m x y) :
    LookupLimbs.Slots u x y := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have ha : Phase4LoopPersistentAddr (Hop3ProdRam.betaC + j.val) := by
      right; right; left
      unfold Hop3ProdRam.betaC Hop3ProdRam.gammaC
      omega
    exact (h _ ha).trans (slots.1 j)
  · have ha : Phase4LoopPersistentAddr (Hop3ProdRam.gammaC + j.val) := by
      right; right; left
      unfold Hop3ProdRam.betaC Hop3ProdRam.gammaC
      omega
    exact (h _ ha).trans (slots.2 j)

namespace ShardPrefix

/-! ## 2. Frame Implication Lemmas (`Phase4LoopPersistentAddr` + `totalLogup`) -/

private def loopAndTotal (a : Nat) : Prop :=
  Phase4LoopPersistentAddr a ∨ a = Hop3ProdRam.totalLogup

private theorem vkSaved_of_loopAndTotal {a : Nat} (h : loopAndTotal a) : VkSaved a := by
  simp only [loopAndTotal, Phase4LoopPersistentAddr, Phase3PersistentAddr,
    Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX, Hop3ProdRam.forkStateH,
    Hop3ProdRam.gamma, Hop3ProdRam.betaC, Hop3ProdRam.gammaC, Hop3ProdRam.circMeta,
    Hop3ProdRam.hdrShardAcc, Hop3ProdRam.claimsOff, Hop3ProdRam.pinnedOff,
    Hop3ProdRam.shardActCi, Hop3ProdRam.totalLogup] at h
  unfold VkSaved Ram.CONST_ONE StdRam.APP_BASE
  omega

private theorem shardStart_frame_of_lt {a : Nat} (h : loopAndTotal a) : ShardStart.frame a := by
  refine ⟨vkSaved_of_loopAndTotal h, ?_⟩
  simp only [loopAndTotal, Phase4LoopPersistentAddr, Phase3PersistentAddr,
    Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX, Hop3ProdRam.forkStateH,
    Hop3ProdRam.gamma, Hop3ProdRam.betaC, Hop3ProdRam.gammaC, Hop3ProdRam.circMeta,
    Hop3ProdRam.hdrShardAcc, Hop3ProdRam.claimsOff, Hop3ProdRam.pinnedOff,
    Hop3ProdRam.shardActCi, Hop3ProdRam.totalLogup] at h
  simp only [ShardStart.setupFrame, t, Hop3ProdRam.t, Hop3ProdRam.tBase]
  omega

private theorem activeMap_frame_of_lt {a : Nat} (h : loopAndTotal a) : ActiveMap.frame a := by
  simp only [loopAndTotal, Phase4LoopPersistentAddr, Phase3PersistentAddr,
    Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX, Hop3ProdRam.forkStateH,
    Hop3ProdRam.gamma, Hop3ProdRam.betaC, Hop3ProdRam.gammaC, Hop3ProdRam.circMeta,
    Hop3ProdRam.hdrShardAcc, Hop3ProdRam.claimsOff, Hop3ProdRam.pinnedOff,
    Hop3ProdRam.shardActCi, Hop3ProdRam.totalLogup] at h
  simp only [ActiveMap.frame, t, Hop3ProdRam.t, Hop3ProdRam.tBase,
    Hop3ProdRam.shardActCi, Hop3ProdRam.shardInterm]
  omega

private theorem stageTwo_frame_of_lt {a : Nat} (h : loopAndTotal a) : StageTwo.frame a := by
  refine ⟨vkSaved_of_loopAndTotal h, ?_⟩
  simp only [loopAndTotal, Phase4LoopPersistentAddr, Phase3PersistentAddr,
    Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX, Hop3ProdRam.forkStateH,
    Hop3ProdRam.gamma, Hop3ProdRam.betaC, Hop3ProdRam.gammaC, Hop3ProdRam.circMeta,
    Hop3ProdRam.hdrShardAcc, Hop3ProdRam.claimsOff, Hop3ProdRam.pinnedOff,
    Hop3ProdRam.shardActCi, Hop3ProdRam.totalLogup] at h
  unfold Hop3ProdRam.s2Commit
  omega

private theorem intermediate_frame_of_lt {a : Nat} (h : loopAndTotal a) : Intermediate.frame 0 a := by
  refine ⟨vkSaved_of_loopAndTotal h, ?_, ?_, ?_⟩
  all_goals
    simp only [loopAndTotal, Phase4LoopPersistentAddr, Phase3PersistentAddr,
      Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX, Hop3ProdRam.forkStateH,
      Hop3ProdRam.gamma, Hop3ProdRam.betaC, Hop3ProdRam.gammaC, Hop3ProdRam.circMeta,
      Hop3ProdRam.hdrShardAcc, Hop3ProdRam.claimsOff, Hop3ProdRam.pinnedOff,
      Hop3ProdRam.shardActCi, Hop3ProdRam.totalLogup] at h
    simp only [t, Hop3ProdRam.t, Hop3ProdRam.tBase, Hop3ProdRam.shardInterm]
    omega

private theorem alpha_frame_of_lt {a : Nat} (h : loopAndTotal a) : Alpha.frame a := by
  refine ⟨vkSaved_of_loopAndTotal h, ?_⟩
  simp only [loopAndTotal, Phase4LoopPersistentAddr, Phase3PersistentAddr,
    Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX, Hop3ProdRam.forkStateH,
    Hop3ProdRam.gamma, Hop3ProdRam.betaC, Hop3ProdRam.gammaC, Hop3ProdRam.circMeta,
    Hop3ProdRam.hdrShardAcc, Hop3ProdRam.claimsOff, Hop3ProdRam.pinnedOff,
    Hop3ProdRam.shardActCi, Hop3ProdRam.totalLogup] at h
  unfold Hop3ProdRam.alpha
  omega

private theorem quotient_frame_of_lt {a : Nat} (h : loopAndTotal a) : Quotient.frame a := by
  refine ⟨vkSaved_of_loopAndTotal h, ?_⟩
  simp only [loopAndTotal, Phase4LoopPersistentAddr, Phase3PersistentAddr,
    Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX, Hop3ProdRam.forkStateH,
    Hop3ProdRam.gamma, Hop3ProdRam.betaC, Hop3ProdRam.gammaC, Hop3ProdRam.circMeta,
    Hop3ProdRam.hdrShardAcc, Hop3ProdRam.claimsOff, Hop3ProdRam.pinnedOff,
    Hop3ProdRam.shardActCi, Hop3ProdRam.totalLogup] at h
  unfold Hop3ProdRam.qCommit
  omega

private theorem zeta_frame_of_lt {a : Nat} (h : loopAndTotal a) : Zeta.frame a := by
  refine ⟨vkSaved_of_loopAndTotal h, ?_⟩
  simp only [loopAndTotal, Phase4LoopPersistentAddr, Phase3PersistentAddr,
    Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX, Hop3ProdRam.forkStateH,
    Hop3ProdRam.gamma, Hop3ProdRam.betaC, Hop3ProdRam.gammaC, Hop3ProdRam.circMeta,
    Hop3ProdRam.hdrShardAcc, Hop3ProdRam.claimsOff, Hop3ProdRam.pinnedOff,
    Hop3ProdRam.shardActCi, Hop3ProdRam.totalLogup] at h
  unfold Hop3ProdRam.zeta
  omega

private theorem pointCheck_frame_of_lt {a : Nat} (h : loopAndTotal a) : PointCheck.frame a := by
  simp only [loopAndTotal, Phase4LoopPersistentAddr, Phase3PersistentAddr,
    Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX, Hop3ProdRam.forkStateH,
    Hop3ProdRam.gamma, Hop3ProdRam.betaC, Hop3ProdRam.gammaC, Hop3ProdRam.circMeta,
    Hop3ProdRam.hdrShardAcc, Hop3ProdRam.claimsOff, Hop3ProdRam.pinnedOff,
    Hop3ProdRam.shardActCi, Hop3ProdRam.totalLogup] at h
  simp only [PointCheck.frame, PointCheck.powerFrame, StdRam.APP_BASE,
    t, Hop3ProdRam.t, Hop3ProdRam.tBase]
  omega

private theorem batchCom_kept_of_lt {a : Nat} (h : loopAndTotal a) : BatchCom.kept a := by
  simp only [loopAndTotal, Phase4LoopPersistentAddr, Phase3PersistentAddr,
    Ram.CONST_ONE, Hop3ProdRam.prepCommit, Hop3ProdRam.constX, Hop3ProdRam.forkStateH,
    Hop3ProdRam.gamma, Hop3ProdRam.betaC, Hop3ProdRam.gammaC, Hop3ProdRam.circMeta,
    Hop3ProdRam.hdrShardAcc, Hop3ProdRam.claimsOff, Hop3ProdRam.pinnedOff,
    Hop3ProdRam.shardActCi, Hop3ProdRam.totalLogup] at h
  simp only [BatchCom.kept, BatchCom.resetFrame, BatchCom.copies, BatchCom.lastFrame,
    BatchCom.frame, BatchCom.dest, t, Hop3ProdRam.t, Hop3ProdRam.tBase,
    Hop3ProdRam.batCom, Hop3ProdRam.batMatStart]
  omega

/-! ## 3. Arbitrary-Shard Transcript Alignment (`α`, `ζ`, `mainChallenges`) -/

/-- Installed challenger input for shard `sh`'s `α` draw (arbitrary `sh`). -/
def alphaInput (c : V7Challenger) (pins : Pins.Batch) (sh : Nat)
    (d : Digest64) (vs : List GoldilocksExt5) : V7BatchChState :=
  v7BatchChallenger.observeAll
    (v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat sh))
    (.digest d :: vs.map .ext)

theorem alphaInput_of_proof {IP CP : Type} (c : V7Challenger) (pins : Pins.Batch) (sh : Nat)
    (p : Proof Goldilocks GoldilocksExt5 Digest64 IP CP) :
    alphaInput c pins sh p.stage2Commit p.intermediateAccumulators.toList =
      v7BatchChallenger.observeAll
        (v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat sh))
        (secondMessage p) := rfl

/-- Exact pending byte stream for shard `sh`'s `α` draw. -/
def alphaPayload (y : GoldilocksExt5) (sh : Nat) (d : Digest64) (vs : List GoldilocksExt5) :
    List UInt8 :=
  StageTwo.payload y sh d ++ vs.flatMap ExtSlow.bytes

theorem alphaPayload_nonempty (y : GoldilocksExt5) (sh : Nat) (d : Digest64)
    (vs : List GoldilocksExt5) : alphaPayload y sh d vs ≠ [] := by
  intro empty
  have len : (alphaPayload y sh d vs).length = 112 + 40 * vs.length := by
    rw [alphaPayload, List.length_append, StageTwo.payload_length, ExtSlice.payload_length]
  rw [empty, List.length_nil] at len
  omega

theorem stageTwo_observed {c g : V7Challenger} {pins : Pins.Batch} {x y : GoldilocksExt5}
    {sh : Nat} {d : Digest64}
    (lookup : LookupMessage.installed c pins = (x, y, v7BatchChallenger.observe ⟨g, true⟩ (.ext y)))
    (small : sh < Goldilocks.order) :
    v7BatchChallenger.observe
      (v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat sh)) (.digest d) =
      ⟨g.observeBytes ⟨(StageTwo.payload y sh d).toArray⟩, true⟩ := by
  rw [ShardStart.observe_shard lookup small]
  have join : (⟨(ShardStart.payload y sh).toArray⟩ : ByteArray) ++ d.toBytes =
      ⟨(StageTwo.payload y sh d).toArray⟩ := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [StageTwo.payload, ByteArray.data_append]
  simp only [v7BatchChallenger, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    V7Challenger.observeDigest64, pushDigest64_empty_eq_toBytes, V7Challenger.observeBytes,
    ByteArray.append_assoc, join]

theorem alphaObserved {c g : V7Challenger} {pins : Pins.Batch} {x y : GoldilocksExt5}
    {sh : Nat} {d : Digest64}
    (lookup : LookupMessage.installed c pins = (x, y, v7BatchChallenger.observe ⟨g, true⟩ (.ext y)))
    (small : sh < Goldilocks.order) (vs : List GoldilocksExt5) :
    alphaInput c pins sh d vs = ⟨g.observeBytes ⟨(alphaPayload y sh d vs).toArray⟩, true⟩ := by
  rw [alphaInput, Challenger.observeAll, List.foldl_cons, stageTwo_observed lookup small]
  exact LookupMessage.after_head g _ vs

/-- Installed challenger input for shard `sh`'s `ζ` draw (arbitrary `sh`). -/
def zetaInput (c : V7Challenger) (pins : Pins.Batch) (sh : Nat)
    (d : Digest64) (vs : List GoldilocksExt5) (q : Digest64) : V7BatchChState :=
  v7BatchChallenger.observe (v7BatchChallenger.sampleExt (alphaInput c pins sh d vs)).2 (.digest q)

theorem zetaObserved {c g : V7Challenger} {pins : Pins.Batch} {sh : Nat}
    {d : Digest64} {vs : List GoldilocksExt5} {a : GoldilocksExt5} (q : Digest64)
    (alpha : v7BatchChallenger.sampleExt (alphaInput c pins sh d vs) = (a, ⟨g, true⟩)) :
    zetaInput c pins sh d vs q = ⟨g.observeBytes ⟨q.toBytes.data.toList.toArray⟩, true⟩ := by
  have buffer : (⟨q.toBytes.data.toList.toArray⟩ : ByteArray) = q.toBytes := by
    apply ByteArray.ext; simp
  rw [zetaInput, alpha, buffer]
  simp only [v7BatchChallenger, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    V7Challenger.observeDigest64, pushDigest64_empty_eq_toBytes]

/-- Exact `mainChallenges` agreement for shard `sh` (arbitrary `sh`). -/
def MainChallengesAgrees (c : V7Challenger) (pins : Pins.Batch) (sh : Nat)
    (d : Digest64) (vs : List GoldilocksExt5) (q : Digest64)
    (a zeta : GoldilocksExt5) (next : V7Challenger) : Prop :=
  ∀ {IP CP : Type} (p : Proof Goldilocks GoldilocksExt5 Digest64 IP CP),
    p.stage2Commit = d → p.intermediateAccumulators.toList = vs → p.quotientCommit = q →
    mainChallenges v7BatchChallenger
      (v7BatchChallenger.observe (LookupMessage.installed c pins).2.2 (observeNat sh)) p =
      ⟨a, zeta, ⟨next, true⟩⟩

theorem mainChallengesAgrees_of_draws {c g next : V7Challenger} {pins : Pins.Batch} {sh : Nat}
    {d q : Digest64} {vs : List GoldilocksExt5} {a zeta : GoldilocksExt5}
    (alpha : v7BatchChallenger.sampleExt (alphaInput c pins sh d vs) = (a, ⟨g, true⟩))
    (draw : v7BatchChallenger.sampleExt (zetaInput c pins sh d vs q) = (zeta, ⟨next, true⟩)) :
    MainChallengesAgrees c pins sh d vs q a zeta next := by
  intro IP CP p stage inter quot
  simp only [zetaInput, alpha] at draw
  simp only [mainChallenges, ← alphaInput_of_proof c pins sh p, stage, inter, quot, alpha, draw]

/-- Arbitrary-shard `α` draw execution (`8061 → 8068`), identical to `Alpha.exec_draw`
with arbitrary shard index `sh`. -/
theorem exec_alpha_draw {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    {sp sh : Nat} {d : Digest64} {g next : V7Challenger} {y a : GoldilocksExt5}
    {vs : List GoldilocksExt5}
    (rom : Intermediate.Checked prog) (lo : 10 ≤ sp) (hi : sp + 9 < 42)
    (sample : (g.observeBytes ⟨(alphaPayload y sh d vs).toArray⟩).sampleExt5Aux 64 = (next, some a)) :
    ExecLeadsP prog pubIo hop3Cdhz25ProdConfig.memSize tape 8061 8068
      (fun s => s.mem Ram.SP = cell sp ∧
        NextRestart.Collecting tape s.mem g 4 (alphaPayload y sh d vs) ∧
        8 * (handle s.mem + 16640) + 8 < Goldilocks.order)
      (fun s u => Alpha.Drawn tape s.mem u.mem next a sp) := by
  intro f s pc ⟨ss, live, room⟩ run
  obtain ⟨j, p, hj, ht, pp, ⟨ra, mp⟩, rp⟩ := LookupCalls.call_sample rom.draw f s pc trivial run
  obtain ⟨k, v, hk, hv, pv, ⟨sv, val, after, count, cost, kept⟩, rv⟩ :=
    ProductionRom.sample_next (c := g) (ret := 8062) (r := 4) rom.sample lo hi
      (by decide) (by decide) (alphaPayload_nonempty y sh d vs) sample j p pp
      (by dsimp only; rw [mp]; exact ⟨ra, ss, live, room⟩) rp
  rw [mp] at cost kept
  obtain ⟨l, w, hl, hw, pw, mw, rw'⟩ :=
    LookupCalls.exec_move (by decide) (by decide) rom.save k v pv trivial rv
  rw [val] at mw
  have pass (b : Nat) (h : b ≠ Hop3ProdRam.alpha) : w.mem b = v.mem b := by rw [mw, memWrite_ne h]
  refine ⟨l, w, by omega, by omega, pw, ⟨(pass _ (by decide)).trans sv, by rw [mw, memWrite_same],
    NextRestart.keep_draw after ?_, count, ?_, ?_⟩, rw'⟩
  · intro b _ hb
    exact pass b (by unfold Hop3ProdRam.alpha; omega)
  · unfold handle
    rw [pass _ (by decide)]
    exact cost
  · rintro b ⟨hb, ne⟩
    apply (pass _ ne).trans
    apply kept
    unfold Sample.extFrame Ram.CALL_STACK_BASE
    unfold VkSaved Ram.CONST_ONE at hb
    omega

/-! ## 4. Exact Loop Invariant (`7832`) & Post-Prefix State (`8556`) -/

/-- Conservative handle budget for one complete shard prefix (`7832 → 8556`):
`3120` (`ShardStart`) + `1664` (`StageTwo`) + `1040 * 32` (`Intermediate`) + `16640` (`α`) +
`3536` (`Quotient`) + `16640` (`ζ`) = `74880`. -/
def shardPrefixHandleBudget : Nat := 74880

/-- Bounded rejection-sampler exhaustion during shard `sh`'s prefix (`α` or `ζ`). -/
def ShardPrefixExhausted (c1 : V7Challenger) (pins : Pins.Batch) (sh : Nat) : Prop :=
  ∃ (d : Digest64) (vs : List GoldilocksExt5),
    Alpha.Exhausted (alphaInput c1 pins sh d vs) ∨
    ∃ q : Digest64, Alpha.Exhausted (zetaInput c1 pins sh d vs q)

/-- Exact loop invariant at PC `7832` (`p4_sh_loop`) for ANY shard index `sh ≤ pre.headers.size`. -/
structure ShardLoopInv (tape : VmTape) (m : Mem)
    (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
    (pre : BatchPreamble Goldilocks Digest64)
    (c1 g : V7Challenger) (z0 x y : GoldilocksExt5) (pins : Pins.Batch)
    (sh : Nat) (totalAcc : GoldilocksExt5) (handleCap : Nat) : Prop where
  tables : First.Tables m sys vkMeta pre
  staticTables : Hop3StaticTablesInv m
  fixedActive : Admissible.fixedActiveOk sys pre = true
  pinsValid : pinsOk sys pre pins = true
  z0Sample :
    (Sample.beforeSample sys pre (v7VkDigest64 sys vkMeta)).inner.sampleExt5Aux 64 = (c1, some z0)
  z0Installed :
    v7BatchChallenger.sampleExt (Sample.beforeSample sys pre (v7VkDigest64 sys vkMeta)) =
      (z0, ⟨c1, true⟩)
  lookupInstalled :
    LookupMessage.installed c1 pins = (x, y, v7BatchChallenger.observe ⟨g, true⟩ (.ext y))
  stack : m Ram.SP = cell Ram.CALL_STACK_BASE
  shardIdx : m (t 0) = cell sh
  totalLogup : m Hop3ProdRam.totalLogup = totalAcc
  claimResults : ClaimAcc.Results m pre.headers x y pre.headers.size
  pinsStored : Pins.Stored m pins
  beta : m Hop3ProdRam.beta = x
  gamma : m Hop3ProdRam.gamma = y
  z0Cell : m Hop3ProdRam.z0 = z0
  fork : ShardStart.Fork tape m g
  lookupLimbs : LookupLimbs.Slots m x y
  handles : handle m ≤ handleCap

/-- Complete state guaranteed at PC `8556` (entry to the shard opening-batch & constraint/FRI
body) for ANY shard `sh < pre.headers.size`, ready to hand off directly to `ShardBodySpec`. -/
structure ReadyAt8556 (tape : VmTape) (m0 m : Mem)
    (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta)
    (pre : BatchPreamble Goldilocks Digest64)
    (c1 g next : V7Challenger) (z0 x y a zeta : GoldilocksExt5)
    (pins : Pins.Batch) (sh : Nat) (hsh : sh < pre.headers.size)
    (totalAcc : GoldilocksExt5) (handleCap : Nat)
    (d q : Digest64) (steps : List Nat) : Prop where
  tables : First.Tables m sys vkMeta pre
  staticTables : Hop3StaticTablesInv m
  persistentSame : MemAgreeOn Phase4LoopPersistentAddr m0 m
  stack : m Ram.SP = cell Ram.CALL_STACK_BASE
  shardIdx : m (t 0) = cell sh
  activeCount : m (t 1) = cell steps.length
  activeLenEq : steps.length = (Stark.activeIndices (pre.headers[sh]'hsh).active).length
  activePos : 0 < steps.length
  activeLe : steps.length ≤ 32
  shardBase : m (t 2) = cell (sh * Hop3ProdRam.maxCirc)
  totalLogup : m Hop3ProdRam.totalLogup = totalAcc
  digests : BatchCom.Digests m (pre.headers[sh]'hsh).stage1Commit d q
  s2Commit : DigestLimbsAt m Hop3ProdRam.s2Commit d
  qCommit : DigestLimbsAt m Hop3ProdRam.qCommit q
  cursorsZero : m (t 3) = cell 0 ∧ m (t 4) = cell 0 ∧ m (t 5) = cell 0 ∧ m (t 7) = cell 0
  batMatStartZero : m Hop3ProdRam.batMatStart = cell 0
  order : BatchCom.Ordered sys zeta z0 (pre.headers[sh]'hsh).stage1Commit d q
  paired : ∀ j k, (Stark.activeIndices (pre.headers[sh]'hsh).active)[j]? = some k →
    m (Hop3ProdRam.shardActCi + j) = cell k ∧ m (Hop3ProdRam.ciActPos + k) = cell j
  inactive : ∀ k, k < (pre.headers[sh]'hsh).active.size →
    (pre.headers[sh]'hsh).active.getD k false = false →
    m (Hop3ProdRam.ciActPos + k) = cell ActiveMap.absent
  intermediates : Intermediate.Stored tape m 0 steps
  alphaCell : m Hop3ProdRam.alpha = a
  zetaCell : m Hop3ProdRam.zeta = zeta
  afterZeta : NextRestart.AfterDraw tape m next 5
  counterLe : next.squeezeCtr.toNat ≤ 320
  mainChallengesEq : MainChallengesAgrees c1 pins sh d (Intermediate.values tape steps) q a zeta next
  pointsValid : PointCheck.Valid (pre.headers[sh]'hsh).logDegrees sys.fri.logBlowup zeta z0
  pointsAccepted : PointCheck.Accepted (pre.headers[sh]'hsh) sys.fri.logBlowup zeta z0
  claimResults : ClaimAcc.Results m pre.headers x y pre.headers.size
  pinsStored : Pins.Stored m pins
  beta : m Hop3ProdRam.beta = x
  gamma : m Hop3ProdRam.gamma = y
  z0Cell : m Hop3ProdRam.z0 = z0
  forkState : tape.b2Table (m Hop3ProdRam.forkStateH).c0.toNat = g.state
  forkRound : m Hop3ProdRam.forkRoundId = cell 3
  lookupLimbs : LookupLimbs.Slots m x y
  handles : handle m ≤ handleCap + shardPrefixHandleBudget

/-! ## 5. Complete Arbitrary-Shard Prefix Theorem (`7832 → 8556`) -/

/-- **Arbitrary-Shard Prefix (`7832 → 8556`):**
For ANY shard index `sh < pre.headers.size` (`sh < 8`), starting from `ShardLoopInv` at PC `7832`
on an accepting run with `8 * (handleCap + 74880) + 8 < Goldilocks.order`, either the shard's
`α` or `ζ` rejection sampler exhausts (`ShardPrefixExhausted`) or execution reaches PC `8556`
with complete `ReadyAt8556`, preserving `Hop3StaticTablesInv`, `First.Tables`,
`Phase4LoopPersistentAddr`, `totalLogup`, `t[0] = sh`, `SP = 10`, and `handle ≤ handleCap + 74880`. -/
theorem exec_shard_prefix {prog : Array VmInstr} {pubIo : PubIoMap} {tape : VmTape}
    {fuel : Nat} {st0 : VmState}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    {pre : BatchPreamble Goldilocks Digest64}
    {c1 g : V7Challenger} {z0 x y : GoldilocksExt5} {pins : Pins.Batch}
    {sh : Nat} {totalAcc : GoldilocksExt5} {handleCap : Nat}
    (ok : ProductionRom.checkBatchCom prog = true)
    (hsh : sh < pre.headers.size)
    (hroom : 8 * (handleCap + shardPrefixHandleBudget) + 8 < Goldilocks.order)
    (hpc : st0.pc = 7832)
    (hinv : ShardLoopInv tape st0.mem sys vkMeta pre c1 g z0 x y pins sh totalAcc handleCap)
    (hrun : runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fuel st0 = some true) :
    ShardPrefixExhausted c1 pins sh ∨
    ∃ (next : V7Challenger) (a zeta : GoldilocksExt5) (d q : Digest64) (steps : List Nat)
      (fEnd : Nat) (stEnd : VmState),
      fEnd < fuel ∧ st0.step < stEnd.step ∧ stEnd.pc = 8556 ∧
      ReadyAt8556 tape st0.mem stEnd.mem sys vkMeta pre c1 g next z0 x y a zeta
        pins sh hsh totalAcc handleCap d q steps ∧
      runMicroVmFuel prog pubIo hop3Cdhz25ProdConfig.memSize tape fEnd stEnd = some true := by
  -- Unpack all checked ROM components from `ProductionRom.checkBatchCom prog = true`:
  have okPoints : ProductionRom.checkPoints prog = true := (Bool.and_eq_true_iff.mp ok).1
  have okZeta : ProductionRom.checkZeta prog = true := (Bool.and_eq_true_iff.mp okPoints).1
  have okAlpha : ProductionRom.checkAlpha prog = true := (Bool.and_eq_true_iff.mp okZeta).1
  have okStage2 : ProductionRom.checkStageTwo prog = true := (Bool.and_eq_true_iff.mp okAlpha).1
  have okActMap : ProductionRom.checkActiveMap prog = true := (Bool.and_eq_true_iff.mp okStage2).1
  have okStart : ProductionRom.checkShardStart prog = true := (Bool.and_eq_true_iff.mp okActMap).1
  have romStart := ShardStart.checked okStart
  have romAct := ActiveMap.checked okActMap
  have romStage2 := StageTwo.checked okStage2
  have romInter := Intermediate.checked okAlpha
  have romQuot := Quotient.checked okZeta
  have romPoints := PointCheck.checked okPoints
  have romBatch := BatchCom.checked ok
  -- Header bounds for arbitrary shard `sh < pre.headers.size`:
  have hnShardsLe : pre.headers.size ≤ 8 := hinv.tables.phase2.shards_le
  have hsh8 : sh < 8 := hsh.trans_le hnShardsLe
  have hshOrd : sh < Goldilocks.order := hsh8.trans (by decide)
  obtain ⟨hActInv, hLogInv, hS1Dig0, hNAct0, hActBits0, hLogDegs0⟩ :=
    hinv.tables.phase2.shards_ok sh hsh
  have hCircLe : sys.circuits.size ≤ Hop3ProdRam.maxCirc := hinv.tables.phase1.ncirc_le
  have hActSizeEq : (pre.headers[sh]'hsh).active.size = sys.circuits.size := hActInv.1
  have hActSizeLe : (pre.headers[sh]'hsh).active.size ≤ Hop3ProdRam.maxCirc :=
    hActSizeEq ▸ hCircLe
  have hBaseFit : sh * Hop3ProdRam.maxCirc + (pre.headers[sh]'hsh).active.size ≤ 256 := by
    unfold Hop3ProdRam.maxCirc at hActSizeLe ⊢; omega
  have hNActPos : 0 < (Stark.activeIndices (pre.headers[sh]'hsh).active).length := hActInv.2.1
  have hNActLe : (Stark.activeIndices (pre.headers[sh]'hsh).active).length ≤ 32 := by
    have h1 : (Stark.activeIndices (pre.headers[sh]'hsh).active).length ≤
        (pre.headers[sh]'hsh).active.size := by
      unfold Stark.activeIndices
      exact (List.length_filter_le _ _).trans List.length_range.le
    unfold Hop3ProdRam.maxCirc at hActSizeLe
    omega
  -- Step 1 (`7832 → 7909`): `ShardStart.exec_shard`
  have hRoom1 : 8 * (handle st0.mem + 3120) + 8 < Goldilocks.order :=
    ExtSlice.room_of_le (by have := hinv.handles; unfold shardPrefixHandleBudget; omega) hroom
  obtain ⟨f1, st1, hf1, hs1, hpc1,
      ⟨hSP1, hSh1, hT1_1, hT2_1, hT3_1, hCol1, hCost1, hKeep1⟩, hrun1⟩ :=
    ShardStart.exec_shard (sp := Ram.CALL_STACK_BASE) (i := sh) (n := pre.headers.size)
      (y := y) (g := g) romStart le_rfl (by decide) hsh hnShardsLe fuel st0 hpc
      ⟨hinv.stack, hinv.shardIdx, hinv.tables.phase2.mem_nShards, hinv.gamma,
        hinv.fork, hRoom1⟩ hrun
  have hLT01 : MemAgreeOn loopAndTotal st0.mem st1.mem :=
    fun a ha => hKeep1 a (shardStart_frame_of_lt ha)
  -- Step 2 (`7909 → 8001`): `ActiveMap.exec_map`
  have hActInputs1 : ActiveMap.Inputs st1.mem (sh * Hop3ProdRam.maxCirc) (pre.headers[sh]'hsh).active := by
    refine ⟨?_, hT2_1, ?_, hActSizeLe, hBaseFit⟩
    · have ha : loopAndTotal Hop3ProdRam.nCirc := .inl (.inl (.inr (.inr (.inl (by
        unfold Hop3ProdRam.constX Hop3ProdRam.nCirc Hop3ProdRam.forkStateH; omega)))))
      rw [hLT01 _ ha, hActSizeEq]
      exact hinv.tables.phase1.mem_nCirc
    · intro i hi
      have hfit : sh * Hop3ProdRam.maxCirc + i < 256 := by omega
      have ha : loopAndTotal (Hop3ProdRam.hdrActive + sh * Hop3ProdRam.maxCirc + i) :=
        .inl (.inl (.inr (.inr (.inr (.inl (by
          unfold Hop3ProdRam.circMeta Hop3ProdRam.hdrActive Hop3ProdRam.hdrShardAcc; omega))))))
      rw [hLT01 _ ha]
      have hb := hActBits0 i (hActSizeEq ▸ hi)
      simpa only [Nat.add_assoc] using hb
  obtain ⟨f2, st2, hf2, hs2, hpc2, ⟨hMaps2, hKeep2⟩, hrun2⟩ :=
    ActiveMap.exec_map (base := sh * Hop3ProdRam.maxCirc) (bits := (pre.headers[sh]'hsh).active)
      romAct f1 st1 hpc1 ⟨hActInputs1, hT1_1, hT3_1⟩ hrun1
  have hLT02 : MemAgreeOn loopAndTotal st0.mem st2.mem :=
    memAgreeOn_trans hLT01 (fun a ha => hKeep2 a (activeMap_frame_of_lt ha))
  have hLow12 : ∀ a, a < Hop3ProdRam.shardActCi → a ≠ t 1 → a ≠ t 3 → a ≠ t 4 → st2.mem a = st1.mem a :=
    fun a hlt n1 n3 n4 => hKeep2 a ⟨n1, n3, n4, .inl hlt⟩
  have hSP2 : st2.mem Ram.SP = cell Ram.CALL_STACK_BASE :=
    (hLow12 _ (by decide) (by decide) (by decide) (by decide)).trans hSP1
  have hSh2 : st2.mem (t 0) = cell sh :=
    (hLow12 _ (by decide) (by decide) (by decide) (by decide)).trans hSh1
  have hT2_2 : st2.mem (t 2) = cell (sh * Hop3ProdRam.maxCirc) :=
    (hLow12 _ (by decide) (by decide) (by decide) (by decide)).trans hT2_1
  have hCost2 : handle st2.mem = handle st1.mem := by
    unfold handle; rw [hLow12 _ (by decide) (by decide) (by decide) (by decide)]
  have hCol2 : NextRestart.Collecting tape st2.mem g 4 (ShardStart.payload y sh) :=
    NextRestart.congr hCol1 (fun a _ hb => hLow12 a (by unfold Hop3ProdRam.shardActCi; omega)
      (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)
      (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega)
      (by unfold t Hop3ProdRam.t Hop3ProdRam.tBase; omega))
  -- Step 3 (`8001 → 8015`): `StageTwo.exec_commit`
  have hRoom2 : 8 * (handle st2.mem + 1664) + 8 < Goldilocks.order :=
    ExtSlice.room_of_le (by have := hinv.handles; unfold shardPrefixHandleBudget; omega) hroom
  obtain ⟨f3, st3, hf3, hs3, hpc3, ⟨d, hS2Dig3, hSP3, hCost3, hCol3, hKeep3⟩, hrun3⟩ :=
    StageTwo.exec_commit (sp := Ram.CALL_STACK_BASE) (y := y) (i := sh) (g := g)
      romStage2 le_rfl (by decide) f2 st2 hpc2 ⟨hSP2, hCol2, hRoom2⟩ hrun2
  have hLT03 : MemAgreeOn loopAndTotal st0.mem st3.mem :=
    memAgreeOn_trans hLT02 (fun a ha => hKeep3 a (stageTwo_frame_of_lt ha))
  have hHigh23 : ∀ a, Hop3ProdRam.tBase ≤ a → st3.mem a = st2.mem a := fun a ha =>
    hKeep3 a ⟨.inr (Nat.le_trans (by decide) ha), by unfold Hop3ProdRam.s2Commit Hop3ProdRam.tBase at *; omega⟩
  have hSh3 : st3.mem (t 0) = cell sh := (hHigh23 _ (by decide)).trans hSh2
  have hT1_3 : st3.mem (t 1) = cell (Stark.activeIndices (pre.headers[sh]'hsh).active).length :=
    (hHigh23 _ (by decide)).trans hMaps2.position
  have hT2_3 : st3.mem (t 2) = cell (sh * Hop3ProdRam.maxCirc) :=
    (hHigh23 _ (by decide)).trans hT2_2
  -- Step 4 (`8015 → 8061`): `Intermediate.exec_all`
  set nAct := (Stark.activeIndices (pre.headers[sh]'hsh).active).length
  have hRoom3 : 8 * (handle st3.mem + 1040 * nAct) + 8 < Goldilocks.order :=
    ExtSlice.room_of_le (by have := hinv.handles; unfold shardPrefixHandleBudget; omega) hroom
  have hLen3 : 72 + (StageTwo.payload y sh d).length + 40 * nAct < 2 ^ 32 := by
    rw [StageTwo.payload_length]; omega
  obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨steps, hInter4⟩, hrun4⟩ :=
    Intermediate.exec_all (sp := Ram.CALL_STACK_BASE) (n := nAct) (g := g)
      (seen := StageTwo.payload y sh d) romInter le_rfl (by decide) hNActLe hLen3
      f3 st3 hpc3 ⟨hSP3, hT1_3, hCol3, hRoom3⟩ hrun3
  have hLT04 : MemAgreeOn loopAndTotal st0.mem st4.mem :=
    memAgreeOn_trans hLT03 (fun a ha => hInter4.same a (intermediate_frame_of_lt ha))
  have hStepsLen : steps.length = nAct := by simpa using hInter4.length
  have hCost4 : handle st4.mem ≤ handleCap + 38064 := by
    have := hInter4.handles; have := hinv.handles; omega
  -- Step 5 (`8061 → 8068`): arbitrary-shard `α` rejection sampler
  set vs := Intermediate.values tape steps
  have hAlphaEq : alphaInput c1 pins sh d vs =
      ⟨g.observeBytes ⟨(alphaPayload y sh d vs).toArray⟩, true⟩ :=
    alphaObserved hinv.lookupInstalled hshOrd vs
  have hAlphaOk : (alphaInput c1 pins sh d vs).ok = true := by rw [hAlphaEq]
  rcases sample_cases (alphaInput c1 pins sh d vs) hAlphaOk with
    ⟨gAfterA, a, hSampA, hInstA⟩ | hFailA
  · have hSampANorm : (g.observeBytes ⟨(alphaPayload y sh d vs).toArray⟩).sampleExt5Aux 64 =
        (gAfterA, some a) := by
      rw [hAlphaEq] at hSampA; exact hSampA
    have hRoom4 : 8 * (handle st4.mem + 16640) + 8 < Goldilocks.order :=
      ExtSlice.room_of_le (by unfold shardPrefixHandleBudget; omega) hroom
    obtain ⟨f5, st5, hf5, hs5, hpc5, hDrawn5, hrun5⟩ :=
      exec_alpha_draw (sp := Ram.CALL_STACK_BASE) (sh := sh) (d := d) (g := g) (next := gAfterA)
        (y := y) (a := a) (vs := vs) romInter le_rfl (by decide) hSampANorm
        f4 st4 hpc4 ⟨hInter4.stack, hInter4.stream, hRoom4⟩ hrun4
    have hLT05 : MemAgreeOn loopAndTotal st0.mem st5.mem :=
      memAgreeOn_trans hLT04 (fun a ha => hDrawn5.same a (alpha_frame_of_lt ha))
    have hCost5 : handle st5.mem ≤ handleCap + 54704 := by
      have := hDrawn5.handles; omega
    -- Step 6 (`8068 → 8082`): `Quotient.exec_commit`
    have hRoom5 : 8 * (handle st5.mem + 3536) + 8 < Goldilocks.order :=
      ExtSlice.room_of_le (by unfold shardPrefixHandleBudget; omega) hroom
    obtain ⟨f6, st6, hf6, hs6, hpc6, ⟨q, hQDig6, hSP6, hCost6, hCol6, hKeep6⟩, hrun6⟩ :=
      Quotient.exec_commit (sp := Ram.CALL_STACK_BASE) (g := gAfterA) romQuot le_rfl (by decide)
        f5 st5 hpc5 ⟨hDrawn5.stack, hDrawn5.state, hRoom5⟩ hrun5
    have hLT06 : MemAgreeOn loopAndTotal st0.mem st6.mem :=
      memAgreeOn_trans hLT05 (fun a ha => hKeep6 a (quotient_frame_of_lt ha))
    have hCost6' : handle st6.mem ≤ handleCap + 58240 := by omega
    -- Step 7 (`8082 → 8089`): arbitrary-shard `ζ` rejection sampler
    have hZetaEq : zetaInput c1 pins sh d vs q =
        ⟨gAfterA.observeBytes ⟨q.toBytes.data.toList.toArray⟩, true⟩ :=
      zetaObserved q hInstA
    have hZetaOk : (zetaInput c1 pins sh d vs q).ok = true := by rw [hZetaEq]
    rcases sample_cases (zetaInput c1 pins sh d vs q) hZetaOk with
      ⟨next, zeta, hSampZ, hInstZ⟩ | hFailZ
    · have hSampZNorm : (gAfterA.observeBytes ⟨q.toBytes.data.toList.toArray⟩).sampleExt5Aux 64 =
          (next, some zeta) := by
        rw [hZetaEq] at hSampZ; exact hSampZ
      have hRoom6 : 8 * (handle st6.mem + 16640) + 8 < Goldilocks.order :=
        ExtSlice.room_of_le (by unfold shardPrefixHandleBudget; omega) hroom
      obtain ⟨f7, st7, hf7, hs7, hpc7, hDrawn7, hrun7⟩ :=
        Zeta.exec_draw (sp := Ram.CALL_STACK_BASE) (g := gAfterA) (q := q)
          (next := next) (zeta := zeta) romQuot le_rfl (by decide) hSampZNorm
          f6 st6 hpc6 ⟨hSP6, hCol6, hRoom6⟩ hrun6
      have hLT07 : MemAgreeOn loopAndTotal st0.mem st7.mem :=
        memAgreeOn_trans hLT06 (fun a ha => hDrawn7.same a (zeta_frame_of_lt ha))
      have hCost7 : handle st7.mem ≤ handleCap + shardPrefixHandleBudget := by
        have := hDrawn7.handles; unfold shardPrefixHandleBudget; omega
      -- Helper: carry values across `st3 → st7`:
      have hKeep37 : ∀ a, ((Hop3ProdRam.s2Commit ≤ a ∧ a < Hop3ProdRam.s2Commit + 16) ∨
          a = t 0 ∨ a = t 1 ∨ a = t 2 ∨ (Hop3ProdRam.shardActCi ≤ a ∧ a < Hop3ProdRam.shardInterm)) →
          st7.mem a = st3.mem a := by
        intro a ha
        have h34 : st4.mem a = st3.mem a := hInter4.same a (by
          refine ⟨?_, ?_, ?_, ?_⟩
          all_goals
            simp only [VkSaved, Ram.CONST_ONE, StdRam.APP_BASE, t, Hop3ProdRam.t,
              Hop3ProdRam.tBase, Hop3ProdRam.s2Commit, Hop3ProdRam.shardActCi,
              Hop3ProdRam.shardInterm] at ha ⊢
            omega)
        have h45 : st5.mem a = st4.mem a := hDrawn5.same a (by
          simp only [Alpha.frame, VkSaved, Ram.CONST_ONE, StdRam.APP_BASE, t, Hop3ProdRam.t,
            Hop3ProdRam.tBase, Hop3ProdRam.s2Commit, Hop3ProdRam.shardActCi,
            Hop3ProdRam.shardInterm, Hop3ProdRam.alpha] at ha ⊢
          omega)
        have h56 : st6.mem a = st5.mem a := hKeep6 a (by
          simp only [Quotient.frame, VkSaved, Ram.CONST_ONE, StdRam.APP_BASE, t, Hop3ProdRam.t,
            Hop3ProdRam.tBase, Hop3ProdRam.s2Commit, Hop3ProdRam.shardActCi,
            Hop3ProdRam.shardInterm, Hop3ProdRam.qCommit] at ha ⊢
          omega)
        have h67 : st7.mem a = st6.mem a := hDrawn7.same a (by
          simp only [Zeta.frame, VkSaved, Ram.CONST_ONE, StdRam.APP_BASE, t, Hop3ProdRam.t,
            Hop3ProdRam.tBase, Hop3ProdRam.s2Commit, Hop3ProdRam.shardActCi,
            Hop3ProdRam.shardInterm, Hop3ProdRam.zeta] at ha ⊢
          omega)
        rw [h67, h56, h45, h34]
      have hSh7 : st7.mem (t 0) = cell sh := (hKeep37 _ (by simp)).trans hSh3
      have hT1_7 : st7.mem (t 1) = cell nAct := (hKeep37 _ (by simp)).trans hT1_3
      have hT2_7 : st7.mem (t 2) = cell (sh * Hop3ProdRam.maxCirc) :=
        (hKeep37 _ (by simp)).trans hT2_3
      have hInterKeep47 : ∀ a, Hop3ProdRam.shardInterm ≤ a → st7.mem a = st4.mem a := fun a ha => by
        have h45 : st5.mem a = st4.mem a := hDrawn5.same a ⟨.inr (Nat.le_trans (by decide) ha),
          by unfold Hop3ProdRam.alpha Hop3ProdRam.shardInterm at *; omega⟩
        have h56 : st6.mem a = st5.mem a := hKeep6 a ⟨.inr (Nat.le_trans (by decide) ha),
          by unfold Hop3ProdRam.qCommit Hop3ProdRam.shardInterm at *; omega⟩
        have h67 : st7.mem a = st6.mem a := hDrawn7.same a ⟨.inr (Nat.le_trans (by decide) ha),
          by unfold Hop3ProdRam.zeta Hop3ProdRam.shardInterm at *; omega⟩
        rw [h67, h56, h45]
      have hAlpha7 : st7.mem Hop3ProdRam.alpha = a := by
        rw [hDrawn7.same _ (by unfold Zeta.frame VkSaved; decide),
          hKeep6 _ (by unfold Quotient.frame VkSaved; decide), hDrawn5.alpha]
      have hS2Dig7 : DigestLimbsAt st7.mem Hop3ProdRam.s2Commit d :=
        ObserveVk.digest_preserved (fun j hj => hKeep37 _ (.inl (by omega))) hS2Dig3
      have hQDig7 : DigestLimbsAt st7.mem Hop3ProdRam.qCommit q :=
        ObserveVk.digest_preserved (fun j hj => hDrawn7.same _ (by
          unfold Zeta.frame VkSaved StdRam.APP_BASE Hop3ProdRam.qCommit Hop3ProdRam.zeta; omega)) hQDig6
      -- Step 8 (`8089 → 8375`): `PointCheck.exec_all` for shard `sh`
      have hLogSize : (pre.headers[sh]'hsh).logDegrees.size = nAct := hLogInv.1
      have hPCInputs7 : PointCheck.Inputs st7.mem (sh * Hop3ProdRam.maxCirc)
          sys.fri.logBlowup (pre.headers[sh]'hsh).logDegrees zeta z0 := by
        refine ⟨hDrawn7.point, ?_, ?_, ?_, hT2_7, ?_, ?_, hLogSize ▸ hNActLe, ?_⟩
        · have ha : loopAndTotal Hop3ProdRam.z0 := .inl (.inr (.inl (by decide)))
          exact (hLT07 _ ha).trans hinv.z0Cell
        · have ha : loopAndTotal Ram.CONST_ONE := .inl (.inl (.inl rfl))
          exact (hLT07 _ ha).trans hinv.staticTables.constOne
        · have ha : loopAndTotal Hop3ProdRam.pLb := .inl (.inl (.inr (.inr (.inl (by decide)))))
          exact (hLT07 _ ha).trans hinv.tables.phase1.fri_ok.1
        · rw [hLogSize]; exact hT1_7
        · intro j hj
          have hjAct : j < nAct := hj.trans_eq hLogSize
          have hfit : sh * Hop3ProdRam.maxCirc + j < 256 := by
            unfold Hop3ProdRam.maxCirc; omega
          have ha : loopAndTotal (Hop3ProdRam.hdrLogDeg + sh * Hop3ProdRam.maxCirc + j) :=
            .inl (.inl (.inr (.inr (.inr (.inl (by
              unfold Hop3ProdRam.circMeta Hop3ProdRam.hdrLogDeg Hop3ProdRam.hdrShardAcc; omega))))))
          obtain ⟨_, _, _, hCap, _⟩ := hLogInv.2 j hj hjAct
          exact ⟨(hLT07 _ ha).trans (hLogDegs0 j hj), hCap⟩
        · rw [hLogSize]; unfold Hop3ProdRam.maxCirc; omega
      have hInv7_7 : st7.mem Hop3ProdRam.constInv7 = GoldilocksExt5.embed inv7Gl := by
        have ha : loopAndTotal Hop3ProdRam.constInv7 := .inl (.inl (.inr (.inr (.inl (by decide)))))
        exact (hLT07 _ ha).trans hinv.staticTables.tables.2.1
      obtain ⟨f8, st8, hf8, hs8, hpc8, ⟨hSP8, _, hValid8, hKeep8⟩, hrun8⟩ :=
        PointCheck.exec_all (sp := Ram.CALL_STACK_BASE) (base := sh * Hop3ProdRam.maxCirc)
          (lb := sys.fri.logBlowup) (logs := (pre.headers[sh]'hsh).logDegrees)
          (zeta := zeta) (z0 := z0) romPoints le_rfl (by decide)
          f7 st7 hpc7 ⟨hDrawn7.stack, hPCInputs7, hInv7_7⟩ hrun7
      have hLT08 : MemAgreeOn loopAndTotal st0.mem st8.mem :=
        memAgreeOn_trans hLT07 (fun a ha => hKeep8 a (pointCheck_frame_of_lt ha))
      have hSh8 : st8.mem (t 0) = cell sh :=
        (hKeep8 _ (by unfold PointCheck.frame PointCheck.powerFrame; decide)).trans hSh7
      have hT1_8 : st8.mem (t 1) = cell nAct :=
        (hKeep8 _ (by unfold PointCheck.frame PointCheck.powerFrame; decide)).trans hT1_7
      have hT2_8 : st8.mem (t 2) = cell (sh * Hop3ProdRam.maxCirc) :=
        (hKeep8 _ (by unfold PointCheck.frame PointCheck.powerFrame; decide)).trans hT2_7
      have hS1Dig8 : DigestLimbsAt st8.mem (Hop3ProdRam.hdrS1Com + 16 * sh)
          (pre.headers[sh]'hsh).stage1Commit :=
        ObserveVk.digest_preserved (fun j hj => hLT08 _ (.inl (.inl (.inr (.inr (.inr (.inl (by
          unfold Hop3ProdRam.circMeta Hop3ProdRam.hdrS1Com Hop3ProdRam.hdrShardAcc; omega)))))))) hS1Dig0
      have hS2Dig8 : DigestLimbsAt st8.mem Hop3ProdRam.s2Commit d :=
        ObserveVk.digest_preserved (fun j hj => hKeep8 _ (by
          unfold PointCheck.frame PointCheck.powerFrame StdRam.APP_BASE
            t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.s2Commit; omega)) hS2Dig7
      have hQDig8 : DigestLimbsAt st8.mem Hop3ProdRam.qCommit q :=
        ObserveVk.digest_preserved (fun j hj => hKeep8 _ (by
          unfold PointCheck.frame PointCheck.powerFrame StdRam.APP_BASE
            t Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.qCommit; omega)) hQDig7
      -- Step 9 (`8375 → 8556`): `BatchCom.exec_open` for shard `sh`
      obtain ⟨f9, st9, hf9, hs9, hpc9, hOpen9, hrun9⟩ :=
        BatchCom.exec_open (sh := sh) (n := nAct) (f := (pre.headers[sh]'hsh).stage1Commit)
          (d := d) (q := q) romBatch hsh8 hNActPos hNActLe f8 st8 hpc8
          ⟨hSh8, hT1_8, hS1Dig8, hS2Dig8, hQDig8⟩ hrun8
      have hLT09 : MemAgreeOn loopAndTotal st0.mem st9.mem :=
        memAgreeOn_trans hLT08 (fun a ha => hOpen9.same a (batchCom_kept_of_lt ha))
      have hPers09 : MemAgreeOn Phase4LoopPersistentAddr st0.mem st9.mem :=
        fun a ha => hLT09 a (.inl ha)
      have hP3Pers09 : MemAgreeOn Phase3PersistentAddr st0.mem st9.mem :=
        fun a ha => hPers09 a (.inl ha)
      have hKept89Low : ∀ a, a < Hop3ProdRam.batCom → st9.mem a = st8.mem a := fun a ha =>
        hOpen9.same a (by
          unfold Hop3ProdRam.batCom at ha
          simp only [BatchCom.kept, BatchCom.resetFrame, BatchCom.copies, BatchCom.lastFrame,
            BatchCom.frame, BatchCom.dest, t, Hop3ProdRam.t, Hop3ProdRam.tBase,
            Hop3ProdRam.batCom, Hop3ProdRam.batMatStart]
          omega)
      have hKept89High : ∀ a, Hop3ProdRam.circMeta ≤ a → st9.mem a = st8.mem a := fun a ha =>
        hOpen9.same a (by
          unfold Hop3ProdRam.circMeta at ha
          simp only [BatchCom.kept, BatchCom.resetFrame, BatchCom.copies, BatchCom.lastFrame,
            BatchCom.frame, BatchCom.dest, t, Hop3ProdRam.t, Hop3ProdRam.tBase,
            Hop3ProdRam.batCom, Hop3ProdRam.batMatStart]
          omega)
      have hKept79Mid : ∀ a, (2685 ≤ a ∧ a ≤ 3006 ∧ a ≠ 2992) → st9.mem a = st7.mem a := fun a ha => by
        have h89 : st9.mem a = st8.mem a := hOpen9.same a (by
          simp only [BatchCom.kept, BatchCom.resetFrame, BatchCom.copies, BatchCom.lastFrame,
            BatchCom.frame, BatchCom.dest, t, Hop3ProdRam.t, Hop3ProdRam.tBase,
            Hop3ProdRam.batCom, Hop3ProdRam.batMatStart]
          omega)
        have h78 : st8.mem a = st7.mem a := hKeep8 a (by
          simp only [PointCheck.frame, PointCheck.powerFrame, StdRam.APP_BASE,
            t, Hop3ProdRam.t, Hop3ProdRam.tBase]
          omega)
        exact h89.trans h78
      have hKept79High : ∀ a, Hop3ProdRam.circMeta ≤ a → st9.mem a = st7.mem a := fun a ha =>
        (hKept89High a ha).trans (hKeep8 a (by
          unfold Hop3ProdRam.circMeta at ha
          simp only [PointCheck.frame, PointCheck.powerFrame, StdRam.APP_BASE,
            t, Hop3ProdRam.t, Hop3ProdRam.tBase]
          omega))
      -- Assemble `ReadyAt8556`:
      refine .inr ⟨next, a, zeta, d, q, steps, f9, st9, by omega, by omega, hpc9, ?_, hrun9⟩
      refine
        { tables := firstTables_congr_persistent hP3Pers09 hinv.tables
          staticTables := hinv.staticTables.congr (fun a ha => hPers09 a (staticTableAddr_of_phase4Loop ha))
          persistentSame := hPers09
          stack := (hKept89Low _ (by decide)).trans hSP8
          shardIdx := (hKept79Mid _ (by decide)).trans hSh7
          activeCount := by rw [hStepsLen]; exact (hKept79Mid _ (by decide)).trans hT1_7
          activeLenEq := hStepsLen
          activePos := hStepsLen ▸ hNActPos
          activeLe := hStepsLen ▸ hNActLe
          shardBase := (hKept79Mid _ (by decide)).trans hT2_7
          totalLogup := (hLT09 _ (.inr rfl)).trans hinv.totalLogup
          digests := hOpen9.digests
          s2Commit := ObserveVk.digest_preserved (fun j hj => hKept89Low _ (by
            unfold Hop3ProdRam.s2Commit Hop3ProdRam.batCom; omega)) hS2Dig8
          qCommit := ObserveVk.digest_preserved (fun j hj => hKept89Low _ (by
            unfold Hop3ProdRam.qCommit Hop3ProdRam.batCom; omega)) hQDig8
          cursorsZero := ⟨hOpen9.matrices, hOpen9.points, hOpen9.claims, hOpen9.position⟩
          batMatStartZero := hOpen9.first
          order := BatchCom.ordered sys zeta z0 (pre.headers[sh]'hsh).stage1Commit d q
          paired := fun j k hjk => by
            have h1 := (hMaps2.paired j k hjk).1
            have h2 := (hMaps2.paired j k hjk).2
            have hlt : j < nAct := (List.getElem?_eq_some_iff.mp hjk).1
            have hk : k < (pre.headers[sh]'hsh).active.size := by
              have hmem : k ∈ Stark.activeIndices (pre.headers[sh]'hsh).active :=
                (List.getElem?_eq_some_iff.mp hjk).2 ▸ List.getElem_mem hlt
              exact List.mem_range.mp (List.mem_filter.mp hmem).1
            have hj32 : j < 32 := hlt.trans_le hNActLe
            have hk32 : k < 32 := hk.trans_le hActSizeLe
            refine ⟨?_, ?_⟩
            · rw [hKept79High _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.shardActCi; omega),
                hKeep37 _ (.inr (.inr (.inr (.inr (by unfold Hop3ProdRam.shardActCi Hop3ProdRam.shardInterm; omega))))),
                hHigh23 _ (by unfold Hop3ProdRam.tBase Hop3ProdRam.shardActCi; omega)]
              exact h1
            · rw [hKept79High _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.ciActPos; omega),
                hKeep37 _ (.inr (.inr (.inr (.inr (by unfold Hop3ProdRam.shardActCi Hop3ProdRam.ciActPos Hop3ProdRam.shardInterm; omega))))),
                hHigh23 _ (by unfold Hop3ProdRam.tBase Hop3ProdRam.ciActPos; omega)]
              exact h2
          inactive := fun k hk hoff => by
            have hk32 : k < 32 := hk.trans_le hActSizeLe
            rw [hKept79High _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.ciActPos; omega),
              hKeep37 _ (.inr (.inr (.inr (.inr (by unfold Hop3ProdRam.shardActCi Hop3ProdRam.ciActPos Hop3ProdRam.shardInterm; omega))))),
              hHigh23 _ (by unfold Hop3ProdRam.tBase Hop3ProdRam.ciActPos; omega)]
            exact hMaps2.inactive k hk hoff
          intermediates := hInter4.stored.keep (fun a ha =>
            (hKept79High a (Nat.le_trans (by decide) ha)).trans (hInterKeep47 a ha))
          alphaCell := (hKept79Mid _ (by decide)).trans hAlpha7
          zetaCell := (hKept79Mid _ (by decide)).trans hDrawn7.point
          afterZeta := NextRestart.keep_draw hDrawn7.state (fun a hlo hhi =>
            (hKept89Low a (by unfold Hop3ProdRam.batCom; omega)).trans
              (hKeep8 a (by
                simp only [PointCheck.frame, PointCheck.powerFrame, t, Hop3ProdRam.t,
                  Hop3ProdRam.tBase]; omega)))
          counterLe := hDrawn7.counter
          mainChallengesEq := mainChallengesAgrees_of_draws hInstA hInstZ
          pointsValid := hValid8
          pointsAccepted := PointCheck.accepted hLogSize hValid8
          claimResults := claimResults_congr_phase4Loop hnShardsLe hPers09 hinv.claimResults
          pinsStored := pinsStored_congr_phase4Loop hCircLe hnShardsLe
            (fun s hs => (hinv.tables.phase2.shards_ok s hs).1.1) hinv.pinsValid hPers09 hinv.pinsStored
          beta := (hPers09 _ (.inr (.inl (by decide)))).trans hinv.beta
          gamma := (hPers09 _ (.inr (.inl (by decide)))).trans hinv.gamma
          z0Cell := (hPers09 _ (.inr (.inl (by decide)))).trans hinv.z0Cell
          forkState := by
            rw [hPers09 _ (.inr (.inl (by decide)))]; exact hinv.fork.state
          forkRound := (hPers09 _ (.inr (.inl (by decide)))).trans hinv.fork.round
          lookupLimbs := lookupLimbs_congr_phase4Loop hPers09 hinv.lookupLimbs
          handles := by
            unfold handle
            rw [hKept89Low _ (by decide),
              hKeep8 _ (by unfold PointCheck.frame PointCheck.powerFrame; decide)]
            exact hCost7 }
    · exact .inl ⟨d, vs, .inr ⟨q, hFailZ⟩⟩
  · exact .inl ⟨d, vs, .inl hFailA⟩

end ShardPrefix

/-! ## 6. Axiom Audit Fences -/

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ShardPrefix.exec_alpha_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShardPrefix.exec_alpha_draw

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.ShardPrefix.exec_shard_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShardPrefix.exec_shard_prefix

end Cryptix.CertiWHIR.Exec.Hop3Rom
