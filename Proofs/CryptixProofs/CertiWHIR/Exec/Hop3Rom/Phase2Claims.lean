import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase2Shards
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Blake2bHashVal

/-!
# `Hop 3` Phase 2 Full `BatchPreamble` Decode & `v7ClaimDigest64` Auth (`Phase2Claims`)

Certifies the complete Phase 2 (`1013` instrs, `whir-prover/src/hop3_v7_aggr_air.rs:3132-3383`,
exact `469e747` bytecode) of `PROG_VERIFY_BATCH_V7`:

1. `emitP2MsgLoop` (`177` instrs): reads `n_msgs ≤ 64` and `messages[0..n_msgs]` into
   `MSG_ARGOFF`/`MSG_ARGLEN`/`MSG_MULT`/`MSG_VALS` (ruling out mod-`p` wraparound via OOB trap).
2. `emitP2ClaimAuth` (`229` instrs): hashes `CLAIM_VALS[0..total_claim_vals]` under
   `DOM_V7_VK = 16` via `sub_b2_hash_val_slice` and asserts `== PUB_CLAIM_DIG` via
   `emit_assert_b2_eq_limbs`, proving
   **`v7ClaimDigest64 (pre.headers.foldl (fun acc h => acc ++ h.claims) #[]) = claimDig`**!
3. `exec_emitPhase2Claims` (`1013` instrs): composes the shard loop (`1 ≤ S ≤ 8`,
   `Admissible.fixedActiveOk sys pre = true`, `stage1_commit`, all 4 P0/P1 log-degree &
   preprocessed-height bounds, flattened `claims`), `emitP2MsgLoop`, and `emitP2ClaimAuth`,
   while preserving `Hop3Phase1MemInv` and `v7VkDig`!

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound
open Cryptix.CertiWHIR.Exec.Hop4AirSound

/-! ### Phase 2 Decoded Preamble RAM Invariant -/

def flattenShardClaims (headers : Array (ShardHeader Goldilocks Digest64)) : Array (Array Goldilocks) :=
  headers.foldl (fun acc h => acc ++ h.claims) #[]

theorem flattenShardClaims_push (hs : Array (ShardHeader Goldilocks Digest64))
    (h : ShardHeader Goldilocks Digest64) :
    flattenShardClaims (hs.push h) = flattenShardClaims hs ++ h.claims := by
  unfold flattenShardClaims
  rw [Array.foldl_push]

theorem flattenShardClaims_flatMap_push (hs : Array (ShardHeader Goldilocks Digest64))
    (h : ShardHeader Goldilocks Digest64) :
    ((flattenShardClaims (hs.push h)).toList.flatMap Array.toList) =
      ((flattenShardClaims hs).toList.flatMap Array.toList) ++ (h.claims.toList.flatMap Array.toList) := by
  rw [flattenShardClaims_push, Array.toList_append, List.flatMap_append]

structure Hop3Phase2MemInv (mem : Nat → GoldilocksExt5)
    (sys : System Goldilocks Digest64) (pre : BatchPreamble Goldilocks Digest64) : Prop where
  shards_pos : 1 ≤ pre.headers.size
  shards_le : pre.headers.size ≤ 8
  fixedActive_ok : Admissible.fixedActiveOk sys pre = true
  mem_nShards : mem Hop3ProdRam.nShards = GoldilocksExt5.embed (Goldilocks.ofNat pre.headers.size)
  mem_nMsgs : mem Hop3ProdRam.nMsgs = GoldilocksExt5.embed (Goldilocks.ofNat pre.messages.size)
  msgs_le : pre.messages.size ≤ Hop3ProdRam.maxMsgs
  totalClaimVals_le : ((flattenShardClaims pre.headers).toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals
  mem_totalClaimVals : mem Hop3ProdRam.totalClaimVals =
    GoldilocksExt5.embed (Goldilocks.ofNat ((flattenShardClaims pre.headers).toList.flatMap Array.toList).length)
  shards_ok : ∀ s (hs : s < pre.headers.size),
    let h := pre.headers[s]'hs
    P2ActOk sys h.active ∧
    P2LogDegsOk sys h.active h.logDegrees ∧
    DigestLimbsAt mem (Hop3ProdRam.hdrS1Com + 16 * s) h.stage1Commit ∧
    mem (Hop3ProdRam.hdrNAct + s) = GoldilocksExt5.embed (Goldilocks.ofNat (activeIndices h.active).length) ∧
    (∀ ci, ci < sys.circuits.size →
      mem (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + ci) =
        GoldilocksExt5.embed (Goldilocks.ofNat (if h.active.getD ci false then 1 else 0))) ∧
    (∀ pos (hp : pos < h.logDegrees.size),
      mem (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + pos) =
        GoldilocksExt5.embed (Goldilocks.ofNat (h.logDegrees[pos]'hp)))
  claimVals_ok : ∀ j (hj : j < ((flattenShardClaims pre.headers).toList.flatMap Array.toList).length),
    (mem (Hop3ProdRam.claimVals + j)).c0 = ((flattenShardClaims pre.headers).toList.flatMap Array.toList)[j]'hj

/-- Each shard's saved claim-table cursor and number of claims. Each row
points to a slice inside the shard's contiguous interval of argument values.
During decoding, the two limits are the current write cursors. -/
def Hop3ClaimRowsAt (mem : Nat → GoldilocksExt5)
    (hs : Array (ShardHeader Goldilocks Digest64)) (rows vals : Nat) : Prop :=
  ∀ j (hj : j < hs.size),
    let xs := (hs[j]'hj).claims
    ∃ c v, c + xs.size ≤ rows ∧ v + (xs.toList.flatMap Array.toList).length ≤ vals ∧
      mem (Hop3ProdRam.claimsOff + j) = GoldilocksExt5.embed (Goldilocks.ofNat c) ∧
      mem (Hop3ProdRam.claimsCnt + j) = GoldilocksExt5.embed (Goldilocks.ofNat xs.size) ∧
      Hop3ClaimSlicesAt mem c v xs

/-- Shard metadata and claim slices consumed by the Phase 3 header loop. -/
structure Hop3Phase2ClaimsAt (mem : Nat → GoldilocksExt5)
    (hs : Array (ShardHeader Goldilocks Digest64)) : Prop where
  shards_le : hs.size ≤ 8
  claims_le : (flattenShardClaims hs).size ≤ Hop3ProdRam.maxClaims
  values_le : ((flattenShardClaims hs).toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals
  cells : Hop3ClaimRowsAt mem hs Hop3ProdRam.maxClaims Hop3ProdRam.maxClaimVals

private def writtenClaims (n c v a : Nat) : Prop :=
  (Hop3ProdRam.claimsOff ≤ a ∧ a < Hop3ProdRam.claimsOff+n) ∨
  (Hop3ProdRam.claimsCnt ≤ a ∧ a < Hop3ProdRam.claimsCnt+n) ∨
  (Hop3ProdRam.claimArgoff ≤ a ∧ a < Hop3ProdRam.claimArgoff+c) ∨
  (Hop3ProdRam.claimArglen ≤ a ∧ a < Hop3ProdRam.claimArglen+c) ∨
  (Hop3ProdRam.claimVals ≤ a ∧ a < Hop3ProdRam.claimVals+v)

private theorem moveClaims {m m' : Nat → GoldilocksExt5} {c v c' v' : Nat}
    {hs : Array (ShardHeader Goldilocks Digest64)}
    (h : Hop3ClaimRowsAt m hs c v) (rows : c ≤ c') (vals : v ≤ v')
    (keep : MemAgreeOn (writtenClaims hs.size c v) m m') :
    Hop3ClaimRowsAt m' hs c' v' := by
  intro j hj
  obtain ⟨base,start,hc,hv,off,len,slices⟩ := h j hj
  refine ⟨base,start,hc.trans rows,hv.trans vals,?_,?_,slices.congr ?_⟩
  · exact (keep _ (.inl ⟨by omega,by omega⟩)).trans off
  · exact (keep _ (.inr (.inl ⟨by omega,by omega⟩))).trans len
  · intro a ha
    apply keep
    rcases ha with ha | ha | ha
    · exact .inr (.inr (.inl (by omega)))
    · exact .inr (.inr (.inr (.inl (by omega))))
    · exact .inr (.inr (.inr (.inr (by omega))))

theorem Hop3Phase2ClaimsAt.congr {m m' : Nat → GoldilocksExt5}
    {hs : Array (ShardHeader Goldilocks Digest64)} (h : Hop3Phase2ClaimsAt m hs)
    (keep : MemAgreeOn (fun a => Hop3ProdRam.claimsOff ≤ a ∧ a < Hop3ProdRam.msgArgoff) m m') :
    Hop3Phase2ClaimsAt m' hs := by
  refine ⟨h.shards_le,h.claims_le,h.values_le,moveClaims h.cells le_rfl le_rfl ?_⟩
  intro a ha
  apply keep
  have size := h.shards_le
  unfold writtenClaims Hop3ProdRam.maxClaims Hop3ProdRam.maxClaimVals Hop3ProdRam.claimsOff
    Hop3ProdRam.claimsCnt Hop3ProdRam.claimArgoff Hop3ProdRam.claimArglen Hop3ProdRam.claimVals at ha
  unfold Hop3ProdRam.claimsOff Hop3ProdRam.msgArgoff
  omega

private theorem pushClaims {m m' : Nat → GoldilocksExt5} {c v s nc : Nat}
    {hs : Array (ShardHeader Goldilocks Digest64)} {h : ShardHeader Goldilocks Digest64}
    (prev : Hop3ClaimRowsAt m hs c v) (size : hs.size = s) (room : s < 8)
    (circ : nc ≤ Hop3ProdRam.maxCirc) (active : h.active.size = nc)
    (rows : c + h.claims.size ≤ Hop3ProdRam.maxClaims)
    (vals : v + (h.claims.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals)
    (off : m' (Hop3ProdRam.claimsOff+s) = GoldilocksExt5.embed (Goldilocks.ofNat c))
    (len : m' (Hop3ProdRam.claimsCnt+s) = GoldilocksExt5.embed (Goldilocks.ofNat h.claims.size))
    (slices : Hop3ClaimSlicesAt m' c v h.claims)
    (keep : ∀ a, StdRam.APP_BASE ≤ a → ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) →
      a ≠ Hop3ProdRam.hdrNAct + s →
      ¬ (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc ≤ a ∧
          a < Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + nc) →
      ¬ (Hop3ProdRam.hdrS1Com + 16 * s ≤ a ∧ a < Hop3ProdRam.hdrS1Com + 16 * s + 16) →
      ¬ (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc ≤ a ∧
          a < Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + (activeIndices h.active).length) →
      a ≠ Hop3ProdRam.claimsOff+s → a ≠ Hop3ProdRam.claimsCnt+s →
      ¬ (Hop3ProdRam.claimArgoff+c ≤ a ∧ a < Hop3ProdRam.claimArgoff+c+h.claims.size) →
      ¬ (Hop3ProdRam.claimArglen+c ≤ a ∧ a < Hop3ProdRam.claimArglen+c+h.claims.size) →
      ¬ (Hop3ProdRam.claimVals+v ≤ a ∧
          a < Hop3ProdRam.claimVals+v+(h.claims.toList.flatMap Array.toList).length) → m' a = m a) :
    Hop3ClaimRowsAt m' (hs.push h) (c+h.claims.size)
      (v+(h.claims.toList.flatMap Array.toList).length) := by
  have old : Hop3ClaimRowsAt m' hs (c+h.claims.size)
      (v+(h.claims.toList.flatMap Array.toList).length) := by
    apply moveClaims prev (by omega) (by omega)
    intro a ha
    have act : (activeIndices h.active).length ≤ h.active.size := by
      unfold activeIndices
      exact (List.length_filter_le _ _).trans (by simp)
    unfold writtenClaims Hop3ProdRam.claimsOff Hop3ProdRam.claimsCnt Hop3ProdRam.claimArgoff
      Hop3ProdRam.claimArglen Hop3ProdRam.claimVals at ha
    unfold Hop3ProdRam.maxClaims at rows
    unfold Hop3ProdRam.maxClaimVals at vals
    unfold Hop3ProdRam.maxCirc at circ
    dsimp only [StdRam.APP_BASE,Hop3ProdRam.tBase,Hop3ProdRam.hdrNAct,Hop3ProdRam.hdrActive,
      Hop3ProdRam.hdrS1Com,Hop3ProdRam.hdrLogDeg,Hop3ProdRam.maxCirc,Hop3ProdRam.claimsOff,
      Hop3ProdRam.claimsCnt,Hop3ProdRam.claimArgoff,Hop3ProdRam.claimArglen,Hop3ProdRam.claimVals] at keep
    apply keep <;> omega
  intro j hj
  by_cases before : j < hs.size
  · simp only [Array.getElem_push_lt before]
    exact old j before
  · have atEnd : j = hs.size := by rw [Array.size_push] at hj; omega
    subst j
    simp only [Array.getElem_push_eq]
    subst s
    exact ⟨c,v,le_rfl,le_rfl,off,len,slices⟩

/-- Number of argument cells written for the first `i` messages. -/
def msgArgOffset (msgs : Array (BatchMessage Goldilocks)) (i : Nat) : Nat :=
  ((msgs.toList.take i).flatMap (fun msg => msg.args.toList)).length

/-- Number of argument cells across all messages, excluding multiplicities. -/
def msgArgCount (msgs : Array (BatchMessage Goldilocks)) : Nat :=
  (msgs.toList.flatMap (fun msg => msg.args.toList)).length

/-- The message tables consumed by `p3_om_loop` and `p3_omv_loop`.
Every offset names the start of the corresponding slice of a dense buffer.
A zero-length message still has an offset and a multiplicity. -/
structure Hop3Phase2MessagesAt (mem : Nat → GoldilocksExt5)
    (msgs : Array (BatchMessage Goldilocks)) : Prop where
  count_le : msgs.size ≤ Hop3ProdRam.maxMsgs
  total_le : msgArgCount msgs ≤ Hop3ProdRam.maxMsgVals
  cells : ∀ i (hi : i < msgs.size),
    let msg := msgs[i]'hi
    let off := msgArgOffset msgs i
    off + msg.args.size ≤ msgArgCount msgs ∧
    mem (Hop3ProdRam.msgArgoff + i) = GoldilocksExt5.embed (Goldilocks.ofNat off) ∧
    mem (Hop3ProdRam.msgArglen + i) = GoldilocksExt5.embed (Goldilocks.ofNat msg.args.size) ∧
    mem (Hop3ProdRam.msgMult + i) = GoldilocksExt5.embed msg.multiplicity ∧
    ∀ j (hj : j < msg.args.size),
      mem (Hop3ProdRam.msgVals + off + j) = GoldilocksExt5.embed (msg.args[j]'hj)

/-- The message data survive any step that agrees on these four tables. -/
theorem Hop3Phase2MessagesAt.congr {mem mem' : Nat → GoldilocksExt5}
    {msgs : Array (BatchMessage Goldilocks)} (h : Hop3Phase2MessagesAt mem msgs)
    (keep : MemAgreeOn (fun a => Hop3ProdRam.msgArgoff ≤ a ∧
      a < Hop3ProdRam.msgVals + Hop3ProdRam.maxMsgVals) mem mem') :
    Hop3Phase2MessagesAt mem' msgs := by
  refine ⟨h.count_le, h.total_le, ?_⟩
  intro i hi
  obtain ⟨bound, off, len, mult, vals⟩ := h.cells i hi
  have count := h.count_le
  have total := h.total_le
  unfold Hop3ProdRam.maxMsgs at count
  unfold Hop3ProdRam.maxMsgVals at total
  unfold Hop3ProdRam.msgArgoff Hop3ProdRam.msgVals Hop3ProdRam.maxMsgVals at keep
  refine ⟨bound, ?_, ?_, ?_, ?_⟩
  · rw [keep _ (by unfold Hop3ProdRam.msgArgoff; omega), off]
  · rw [keep _ (by unfold Hop3ProdRam.msgArglen; omega), len]
  · rw [keep _ (by unfold Hop3ProdRam.msgMult; omega), mult]
  · intro j hj
    rw [keep _ (by unfold Hop3ProdRam.msgVals; omega), vals j hj]

private theorem msgArgOffset_push {msgs : Array (BatchMessage Goldilocks)} {i : Nat}
    (msg : BatchMessage Goldilocks) (hi : i ≤ msgs.size) :
    msgArgOffset (msgs.push msg) i = msgArgOffset msgs i := by
  unfold msgArgOffset
  rw [Array.toList_push, List.take_append_of_le_length (by simpa using hi)]

private theorem msgArgCount_push (msgs : Array (BatchMessage Goldilocks)) (msg : BatchMessage Goldilocks) :
    msgArgCount (msgs.push msg) = msgArgCount msgs + msg.args.size := by
  simp [msgArgCount, Array.toList_push, List.flatMap_append]

private theorem msgArgOffset_end (msgs : Array (BatchMessage Goldilocks)) :
    msgArgOffset msgs msgs.size = msgArgCount msgs := by
  unfold msgArgOffset msgArgCount
  rw [List.take_of_length_le (by simp)]

private theorem msgTables_push {mem mem' : Nat → GoldilocksExt5}
    {msgs : Array (BatchMessage Goldilocks)} {msg : BatchMessage Goldilocks} {m cur : Nat}
    (prev : Hop3Phase2MessagesAt mem msgs) (size : msgs.size = m) (cursor : msgArgCount msgs = cur)
    (count : m < Hop3ProdRam.maxMsgs) (bound : cur + msg.args.size ≤ Hop3ProdRam.maxMsgVals)
    (keep : ∀ a, Hop3ProdRam.msgArgoff ≤ a → a < Hop3ProdRam.msgVals + cur →
      a ≠ Hop3ProdRam.msgArgoff + m → a ≠ Hop3ProdRam.msgArglen + m →
      a ≠ Hop3ProdRam.msgMult + m → mem' a = mem a)
    (off : mem' (Hop3ProdRam.msgArgoff + m) = GoldilocksExt5.embed (Goldilocks.ofNat cur))
    (len : mem' (Hop3ProdRam.msgArglen + m) = GoldilocksExt5.embed (Goldilocks.ofNat msg.args.size))
    (mult : mem' (Hop3ProdRam.msgMult + m) = GoldilocksExt5.embed msg.multiplicity)
    (vals : ∀ j (hj : j < msg.args.size),
      mem' (Hop3ProdRam.msgVals + cur + j) = GoldilocksExt5.embed (msg.args[j]'hj)) :
    Hop3Phase2MessagesAt mem' (msgs.push msg) := by
  refine ⟨by rw [Array.size_push, size]; exact count,
    by rw [msgArgCount_push, cursor]; exact bound, ?_⟩
  intro i hi
  rw [Array.size_push] at hi
  by_cases old : i < msgs.size
  · simp only [Array.getElem_push_lt old, msgArgOffset_push msg old.le, msgArgCount_push]
    obtain ⟨limit, ho, hl, hm, hv⟩ := prev.cells i old
    unfold Hop3ProdRam.maxMsgs at count
    unfold Hop3ProdRam.msgArgoff Hop3ProdRam.msgArglen Hop3ProdRam.msgMult Hop3ProdRam.msgVals at keep
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · unfold Hop3ProdRam.msgArgoff at ho ⊢
      rw [keep _ (by omega) (by omega) (by omega) (by omega) (by omega), ho]
    · unfold Hop3ProdRam.msgArglen at hl ⊢
      rw [keep _ (by omega) (by omega) (by omega) (by omega) (by omega), hl]
    · unfold Hop3ProdRam.msgMult at hm ⊢
      rw [keep _ (by omega) (by omega) (by omega) (by omega) (by omega), hm]
    · intro j hj
      unfold Hop3ProdRam.msgVals at hv ⊢
      rw [keep _ (by omega) (by omega) (by omega) (by omega) (by omega), hv j hj]
  · have eq : i = msgs.size := by omega
    subst i
    simp only [Array.getElem_push_eq, msgArgOffset_push msg le_rfl, msgArgOffset_end,
      msgArgCount_push, cursor]
    subst m
    exact ⟨le_rfl, off, len, mult, vals⟩

/-! ### Exact `469e747` Phase 2 Emitters (`emitP2MsgLoop`, `emitP2ClaimAuth`, `emitPhase2Claims`) -/

/-- Exact `p2_msg_loop` (`177` instrs, `hop3_v7_aggr_air.rs:3322-3372`). -/
def emitP2MsgLoop (pc : Nat) (pcs : Hop3Phase2SubPcs) : List VmInstr :=
  let msgLoopPc := pc + 32
  let mvLoopPc  := pc + 104
  let mvDonePc  := pc + 149
  let msgDonePc := pc + 177
  -- Header (`32`):
  ([insReadWitScalar] ++ emitStoreR0Abs Hop3ProdRam.nMsgs ++
   emitAssertLeImm pcs.assertU32LtPc Hop3ProdRam.nMsgs Hop3ProdRam.maxMsgs ++
   [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ emitStoreR0Abs (Hop3ProdRam.t 1)) ++
  -- `p2_msg_loop` guard (`8`):
  (emitLoadAbs Hop3ProdRam.nMsgs ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 0) ++ [insBeq 2 msgDonePc]) ++
  -- Message header (`64`):
  (emitStoreR0IdxFrom Hop3ProdRam.msgArgoff (Hop3ProdRam.t 0) (Hop3ProdRam.t 1) ++
   [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
   emitStoreR0IdxFrom Hop3ProdRam.msgArglen (Hop3ProdRam.t 0) (Hop3ProdRam.t 2) ++
   emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 2) ++ [insAddR 2] ++
   emitStoreR0Abs StdRam.S0 ++ emitAssertLeImm pcs.assertU32LtPc StdRam.S0 Hop3ProdRam.maxMsgVals ++
   [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 3)) ++
  -- `p2_mv_loop` (`45`):
  (emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insBeq 2 mvDonePc] ++
   [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 4) ++
   emitStoreR0IdxFrom Hop3ProdRam.msgVals (Hop3ProdRam.t 1) (Hop3ProdRam.t 4) ++
   emitLoadAbs (Hop3ProdRam.t 1) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
   emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++
   [insJmp mvLoopPc]) ++
  -- `p2_mv_done` (`28`):
  ([insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 4) ++
   emitStoreR0IdxFrom Hop3ProdRam.msgMult (Hop3ProdRam.t 0) (Hop3ProdRam.t 4) ++
   emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++
   [insJmp msgLoopPc])

private theorem emitStoreR0IdxFrom_len_p2c (base idx val : Nat) :
    (emitStoreR0IdxFrom base idx val).length = 12 := by
  simp only [emitStoreR0IdxFrom, List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]

private theorem emitAssertB2EqLimbs_len_p2c (hAddr expBase failPc : Nat) :
    (emitAssertB2EqLimbs hAddr expBase failPc).length = 200 := by
  simp only [emitAssertB2EqLimbs, emitAssertB2LaneEq, emitAssertScratchLimbEq, emitPackR0123,
    List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreAbs_len]

theorem emitP2MsgLoop_length (pc : Nat) (pcs : Hop3Phase2SubPcs) :
    (emitP2MsgLoop pc pcs).length = 177 := by
  simp only [emitP2MsgLoop, List.length_append, List.length_cons, List.length_nil,
    emitLoadAbs_len, emitStoreR0Abs_len, emitStoreR0IdxFrom_len_p2c, emitAssertLeImm_length]

/-- Exact Phase 2 claim digest hash & assert (`229` instrs, `hop3_v7_aggr_air.rs:3374-3383`). -/
def emitP2ClaimAuth (pcs : Hop3Phase2SubPcs) : List VmInstr :=
  ([insMoviNat 16] ++ emitStoreR0Abs Ram.ARG0 ++
   [insMoviNat Hop3ProdRam.claimVals] ++ emitStoreR0Abs Ram.ARG1 ++
   emitLoadAbs Hop3ProdRam.totalClaimVals ++ emitStoreR0Abs Ram.ARG2 ++
   [insJal pcs.hashValSlicePc] ++
   emitLoadAbs Ram.RET0 ++ emitStoreR0Abs (Hop3ProdRam.t 0)) ++
  emitAssertB2EqLimbs (Hop3ProdRam.t 0) Hop3ProdRam.pubClaimDig pcs.failPc

theorem emitP2ClaimAuth_length (pcs : Hop3Phase2SubPcs) :
    (emitP2ClaimAuth pcs).length = 229 := by
  simp only [emitP2ClaimAuth, List.length_append, List.length_cons, List.length_nil,
    emitLoadAbs_len, emitStoreR0Abs_len, emitAssertB2EqLimbs_len_p2c]

/-- Exact full Phase 2 (`1013` instrs, `hop3_v7_aggr_air.rs:3132-3383`). -/
def emitPhase2Claims (pc : Nat) (pcs : Hop3Phase2SubPcs) : List VmInstr :=
  let shLoopPc := pc + 41
  let shDonePc := pc + 599
  -- Header (`41`):
  ([insReadWitScalar] ++ emitStoreR0Abs Hop3ProdRam.nShards ++
   emitBeqImm 0 pcs.failPc ++ emitAssertLeImm pcs.assertU32LtPc Hop3ProdRam.nShards 8 ++
   [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
   emitStoreR0Abs (Hop3ProdRam.t 2)) ++
  -- `p2_sh_loop` guard (`8`) & shard init (`20`):
  (emitLoadAbs Hop3ProdRam.nShards ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 0) ++ [insBeq 2 shDonePc]) ++
  (emitLoadAbs (Hop3ProdRam.t 0) ++ [insScaleR0 Hop3ProdRam.maxCirc 0] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++
   [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 4) ++ emitStoreR0Abs (Hop3ProdRam.t 5)) ++
  -- `p2_act_loop` (`96`, at `pc + 69`):
  emitP2ActLoop (pc + 69) pcs ++
  -- Read `stage1_commit` (`10`, at `pc + 165`):
  (emitLoadAbs (Hop3ProdRam.t 0) ++ [insScaleR0 16 Hop3ProdRam.hdrS1Com] ++
   emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.readDig16Pc]) ++
  -- `p2_ld_loop` (`214`, at `pc + 175`):
  emitP2LdLoop (pc + 175) pcs ++
  -- `p2_cl_loop` (`200`, at `pc + 389`):
  emitP2ClLoop (pc + 389) pcs ++
  -- Shard loop increment (`10`, at `pc + 589`):
  (emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ [insJmp shLoopPc]) ++
  -- `p2_sh_done` (`8`, at `pc + 599`):
  (emitLoadAbs (Hop3ProdRam.t 2) ++ emitStoreR0Abs Hop3ProdRam.totalClaimVals) ++
  -- `p2_msg_loop` (`177`, at `pc + 607`):
  emitP2MsgLoop (pc + 607) pcs ++
  -- Claim digest auth (`229`, at `pc + 784`):
  emitP2ClaimAuth pcs

theorem emitPhase2Claims_length (pc : Nat) (pcs : Hop3Phase2SubPcs) :
    (emitPhase2Claims pc pcs).length = 1013 := by
  simp only [emitPhase2Claims, List.length_append, List.length_cons, List.length_nil,
    emitLoadAbs_len, emitStoreR0Abs_len, emitBeqImm_len, emitAssertLeImm_length,
    emitP2ActLoop_length, emitP2LdLoop_length, emitP2ClLoop_length,
    emitP2MsgLoop_length, emitP2ClaimAuth_length]

/-! ### Certified `ExecLeadsP` Proofs (`exec_emitP2MsgLoop`, `exec_emitP2ClaimAuth`, `exec_emitPhase2Claims`) -/

section Phase2ClaimProofs

variable {prog : Array VmInstr} {pubIo : PubIoMap} {memSize : Nat} {tape : VmTape}

private theorem lt_ord_p2c {n : Nat} (h : n < 65536) : n < Goldilocks.order := by
  rw [gl_order_val]; omega

private theorem codeAt_peel_p2c {pc nx ny : Nat} {xs ys : List VmInstr}
    (hc : CodeAt prog pc (xs ++ ys)) (htot : (xs ++ ys).length = nx + ny)
    (hy : ys.length = ny) :
    CodeAt prog pc xs ∧ CodeAt prog (pc + nx) ys ∧ xs.length = nx := by
  have hx : xs.length = nx := by rw [List.length_append, hy] at htot; omega
  exact ⟨codeAt_append_left hc, hx ▸ codeAt_append_right hc, hx⟩

private theorem add_mod_le_cases_p2c {a b lim : Nat}
    (ha : a ≤ lim) (hb : b < Goldilocks.order) (_hlim : lim < 1024)
    (hsum : ((Goldilocks.ofNat a).add (Goldilocks.ofNat b)).toNat ≤ lim) :
    a + b ≤ lim ∨ Goldilocks.order - lim ≤ b := by
  have hord := gl_order_val
  by_cases hlt : a + b < Goldilocks.order
  · left; rw [gl_add_ofNat_eq, gl_toNat_ofNat_of_lt hlt] at hsum; exact hsum
  · right; omega

private theorem mv_wrap_impossible {pc mLen mvCur0 : Nat}
    (hpcOrd : pc + 45 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hmv0 : mvCur0 ≤ Hop3ProdRam.maxMsgVals)
    (hBig : Goldilocks.order - Hop3ProdRam.maxMsgVals ≤ mLen)
    (hmOrd : mLen < Goldilocks.order)
    (hcMv : CodeAt prog pc
      (emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insBeq 2 (pc + 45)] ++
       [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 4) ++
       emitStoreR0IdxFrom Hop3ProdRam.msgVals (Hop3ProdRam.t 1) (Hop3ProdRam.t 4) ++
       emitLoadAbs (Hop3ProdRam.t 1) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
       emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++ [insJmp pc])) :
    ∀ (f j : Nat) (st : VmState),
      st.pc = pc → j ≤ memSize →
      st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat mLen) →
      st.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat j) →
      st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (mvCur0 + j)) →
      runMicroVmFuel prog pubIo memSize tape f st = some true → False := by
  have ⟨p11, hcJmp, l11⟩ := codeAt_peel_p2c hcMv (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitSetReg]) (nx := 44) (ny := 1) rfl
  have ⟨p10, hcSt3, l10⟩ := codeAt_peel_p2c p11 l11 (nx := 39) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p9, hcAdd3, l9⟩ := codeAt_peel_p2c p10 l10 (nx := 38) (ny := 1) rfl
  have ⟨p8, hcLd3b, l8⟩ := codeAt_peel_p2c p9 l9 (nx := 35) (ny := 3) (emitLoadAbs_len _)
  have ⟨p7, hcSt1, l7⟩ := codeAt_peel_p2c p8 l8 (nx := 30) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p6, hcAdd1, l6⟩ := codeAt_peel_p2c p7 l7 (nx := 29) (ny := 1) rfl
  have ⟨p5, hcLd1, l5⟩ := codeAt_peel_p2c p6 l6 (nx := 26) (ny := 3) (emitLoadAbs_len _)
  have ⟨p4, hcStIdx, l4⟩ := codeAt_peel_p2c p5 l5 (nx := 14) (ny := 12) (by simp [emitStoreR0IdxFrom, emitLoadAbs, emitSetReg])
  have ⟨p3, hcSt4, l3⟩ := codeAt_peel_p2c p4 l4 (nx := 9) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p2, hcRd, l2⟩ := codeAt_peel_p2c p3 l3 (nx := 8) (ny := 1) rfl
  have ⟨p1, hcBeq, l1⟩ := codeAt_peel_p2c p2 l2 (nx := 7) (ny := 1) rfl
  have ⟨p0, hcLd3a, l0⟩ := codeAt_peel_p2c p1 l1 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcLd2, hcMv2, _⟩ := codeAt_peel_p2c p0 l0 (nx := 3) (ny := 1) rfl
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro j st hpc hjLe hT2 hT3 hT1 hrun
    have hord := gl_order_val
    obtain ⟨f0, st0, hf0, _, hpc0, hq0, hrun0⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcLd2 f st hpc trivial hrun
    obtain ⟨f1, st1, hf1, _, hpc1, hq1, hrun1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcMv2) f0 st0 hpc0 trivial hrun0
    obtain ⟨f2, st2, hf2, _, hpc2, hq2, hrun2⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcLd3a f1 st1 hpc1 trivial hrun1
    obtain ⟨f3, st3, hf3, _, hrun3, hbr⟩ :=
      exec_beq_split (rs := 2) (target := pc + 45) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcBeq) hpc2 hrun2
    rcases hbr with ⟨hEq, _⟩ | ⟨_, hst3⟩
    · rw [hq2, hq1, hq0] at hEq
      simp only [VmState.getReg, VmState.setReg, hT2, hT3, GoldilocksExt5.embed] at hEq
      have hjEq := gl_ofNat_inj_of_lt (by unfold Hop3ProdRam.maxMsgVals at *; omega) hmOrd hEq
      unfold Hop3ProdRam.maxMsgVals at *; omega
    · have hm3 : st3.mem = st.mem := by simp only [hst3, hq2, hq1, hq0, VmState.setReg]
      obtain ⟨f4, st4, hf4, _, hpc4, ⟨v, hq4⟩, hrun4⟩ := exec_readWitScalar_ex (codeAt_head hcRd) f3 st3 (by rw [hst3]) trivial hrun3
      obtain ⟨f5, st5, hf5, _, hpc5, hq5, hrun5⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcSt4 f4 st4 hpc4 trivial hrun4
      have hm5 : st5.mem = memWrite st.mem (Hop3ProdRam.t 4) (GoldilocksExt5.embed v) := by rw [hq5, hq4, hm3]
      have hT1_5 : (st5.mem (Hop3ProdRam.t 1)).c0.toNat = mvCur0 + j := by
        rw [hm5, memWrite_ne (by decide), hT1]; exact gl_toNat_ofNat_of_lt (by unfold Hop3ProdRam.maxMsgVals at *; omega)
      obtain ⟨f6, st6, hf6, _, hpc6, ⟨hAddrLt, hm6, _⟩, hrun6⟩ :=
        exec_emitStoreR0IdxFrom (lt_ord_p2c (by decide)) (lt_ord_p2c (by decide)) hcStIdx f5 st5 hpc5
          (by show (st5.mem (Hop3ProdRam.t 1)).c0.toNat + Hop3ProdRam.msgVals < Goldilocks.order
              rw [hT1_5]; unfold Hop3ProdRam.msgVals Hop3ProdRam.maxMsgVals at *; omega) hrun5
      rw [hT1_5] at hAddrLt
      have hj1Le : j + 1 ≤ memSize := by unfold Hop3ProdRam.msgVals at hAddrLt; omega
      have hneT : ∀ a, a = Hop3ProdRam.t 1 ∨ a = Hop3ProdRam.t 2 ∨ a = Hop3ProdRam.t 3 →
          a ≠ mvCur0 + j + Hop3ProdRam.msgVals := fun a ha => by
        rcases ha with rfl | rfl | rfl <;> (unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.msgVals; omega)
      obtain ⟨f7, st7, hf7, _, hpc7, hq7, hrun7⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcLd1 f6 st6 hpc6 trivial hrun6
      obtain ⟨f8, st8, hf8, _, hpc8, hq8, hrun8⟩ := exec_addi 1 (codeAt_head hcAdd1) f7 st7 hpc7 trivial hrun7
      obtain ⟨f9, st9, hf9, _, hpc9, hq9, hrun9⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcSt1 f8 st8 hpc8 trivial hrun8
      obtain ⟨f10, st10, hf10, _, hpc10, hq10, hrun10⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcLd3b f9 st9 hpc9 trivial hrun9
      obtain ⟨f11, st11, hf11, _, hpc11, hq11, hrun11⟩ := exec_addi 1 (codeAt_head hcAdd3) f10 st10 hpc10 trivial hrun10
      obtain ⟨f12, st12, hf12, _, hpc12, hq12, hrun12⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcSt3 f11 st11 hpc11 trivial hrun11
      obtain ⟨f13, st13, hf13, _, hpc13, hq13, hrun13⟩ :=
        exec_jmp (pc := pc + 44) (target := pc) (by clear * - hpcOrd; omega) (codeAt_head hcJmp) f12 st12 hpc12 trivial hrun12
      have hm13 : st13.mem = memWrite (memWrite st6.mem (Hop3ProdRam.t 1) (GoldilocksExt5.embed (Goldilocks.ofNat (mvCur0 + (j + 1)))))
          (Hop3ProdRam.t 3) (GoldilocksExt5.embed (Goldilocks.ofNat (j + 1))) := by
        have hT1_6 : st6.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (mvCur0 + j)) := by
          rw [hm6, hT1_5, memWrite_ne (hneT _ (Or.inl rfl)), hm5, memWrite_ne (by decide), hT1]
        have hT3_6 : st6.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat j) := by
          rw [hm6, hT1_5, memWrite_ne (hneT _ (Or.inr (Or.inr rfl))), hm5, memWrite_ne (by decide), hT3]
        rw [hq13, hq12, hq11, hq10, hq9, hq8, hq7]
        simp [hT1_6, hT3_6, memWrite_ne (show Hop3ProdRam.t 3 ≠ Hop3ProdRam.t 1 by decide), GoldilocksExt5.embed, gl_add_ofNat_eq, Nat.add_assoc]
      exact ih f13 (by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13; omega) (j + 1) st13 hpc13 hj1Le
        (by rw [hm13, memWrite_ne (by decide), memWrite_ne (by decide), hm6, hT1_5, memWrite_ne (hneT _ (Or.inr (Or.inl rfl))), hm5, memWrite_ne (by decide), hT2])
        (by rw [hm13, memWrite_same]) (by rw [hm13, memWrite_ne (by decide), memWrite_same]) hrun13

private theorem exec_p2_mv_loop {pc mLen mvCur0 : Nat}
    (hpcOrd : pc + 45 < Goldilocks.order)
    (hBound : mvCur0 + mLen ≤ Hop3ProdRam.maxMsgVals)
    (hcMv : CodeAt prog pc
      (emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insBeq 2 (pc + 45)] ++
       [insReadWitScalar] ++ emitStoreR0Abs (Hop3ProdRam.t 4) ++
       emitStoreR0IdxFrom Hop3ProdRam.msgVals (Hop3ProdRam.t 1) (Hop3ProdRam.t 4) ++
       emitLoadAbs (Hop3ProdRam.t 1) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
       emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++ [insJmp pc])) :
    ExecLeadsS prog pubIo memSize tape pc (pc + 45)
      (fun st =>
        st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat mLen) ∧
        st.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat mvCur0))
      (fun st0 st1 =>
        ∃ vals : Array Goldilocks,
          vals.size = mLen ∧
          (∀ j (hj : j < vals.size),
            st1.mem (Hop3ProdRam.msgVals + mvCur0 + j) = GoldilocksExt5.embed (vals[j]'hj)) ∧
          st1.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (mvCur0 + mLen)) ∧
          MemAgreeOn (fun a =>
            a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4 ∧
            ¬ (Hop3ProdRam.msgVals + mvCur0 ≤ a ∧ a < Hop3ProdRam.msgVals + mvCur0 + mLen)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hT2, hT3, hT1⟩ hrun0
  have ⟨p11, hcJmp, l11⟩ := codeAt_peel_p2c hcMv (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitSetReg]) (nx := 44) (ny := 1) rfl
  have ⟨p10, hcSt3, l10⟩ := codeAt_peel_p2c p11 l11 (nx := 39) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p9, hcAdd3, l9⟩ := codeAt_peel_p2c p10 l10 (nx := 38) (ny := 1) rfl
  have ⟨p8, hcLd3b, l8⟩ := codeAt_peel_p2c p9 l9 (nx := 35) (ny := 3) (emitLoadAbs_len _)
  have ⟨p7, hcSt1, l7⟩ := codeAt_peel_p2c p8 l8 (nx := 30) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p6, hcAdd1, l6⟩ := codeAt_peel_p2c p7 l7 (nx := 29) (ny := 1) rfl
  have ⟨p5, hcLd1, l5⟩ := codeAt_peel_p2c p6 l6 (nx := 26) (ny := 3) (emitLoadAbs_len _)
  have ⟨p4, hcStIdx, l4⟩ := codeAt_peel_p2c p5 l5 (nx := 14) (ny := 12) (by simp [emitStoreR0IdxFrom, emitLoadAbs, emitSetReg])
  have ⟨p3, hcSt4, l3⟩ := codeAt_peel_p2c p4 l4 (nx := 9) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p2, hcRd, l2⟩ := codeAt_peel_p2c p3 l3 (nx := 8) (ny := 1) rfl
  have ⟨p1, hcBeq, l1⟩ := codeAt_peel_p2c p2 l2 (nx := 7) (ny := 1) rfl
  have ⟨p0, hcLd3a, l0⟩ := codeAt_peel_p2c p1 l1 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcLd2, hcMv2, _⟩ := codeAt_peel_p2c p0 l0 (nx := 3) (ny := 1) rfl
  let Fr : Nat → Prop := fun a =>
    a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4 ∧
    ¬ (Hop3ProdRam.msgVals + mvCur0 ≤ a ∧ a < Hop3ProdRam.msgVals + mvCur0 + mLen)
  let Inv : VmState → Prop := fun st =>
    ∃ (j : Nat) (vals : Array Goldilocks),
      j ≤ mLen ∧ vals.size = j ∧
      (∀ k (hk : k < vals.size),
        st.mem (Hop3ProdRam.msgVals + mvCur0 + k) = GoldilocksExt5.embed (vals[k]'hk)) ∧
      st.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat j) ∧
      st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (mvCur0 + j)) ∧
      MemAgreeOn Fr st0.mem st.mem
  let Done : VmState → Prop := fun st =>
    ∃ vals : Array Goldilocks,
      vals.size = mLen ∧
      (∀ k (hk : k < vals.size),
        st.mem (Hop3ProdRam.msgVals + mvCur0 + k) = GoldilocksExt5.embed (vals[k]'hk)) ∧
      st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (mvCur0 + mLen)) ∧
      MemAgreeOn Fr st0.mem st.mem
  have hStep : ∀ (f : Nat) (st : VmState), st.pc = pc → Inv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = pc + 45 ∧ Done st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = pc ∧ Inv st' ∧
        (∀ sEnd, Done sEnd → Done sEnd) ∧ runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨j, vals, hjLe, hvalSz, hValues, hT3L, hT1L, hFrL⟩ hrunL
    have hT2L : st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat mLen) := by
      rw [hFrL _ ⟨by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.msgVals; omega⟩, hT2]
    obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcLd2 f st hpcL trivial hrunL
    obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hruna1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcMv2) f0 sta0 hpc0 trivial hruna0
    obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcLd3a f1 sta1 hpc1 trivial hruna1
    obtain ⟨f3, sta3, hf3, hs3, hruna3, hbr⟩ :=
      exec_beq_split (rs := 2) (target := pc + 45) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcBeq) hpc2 hruna2
    rcases hbr with ⟨hEq, hsta3⟩ | ⟨hNe, hsta3⟩
    · rw [hq2, hq1, hq0] at hEq
      simp only [VmState.getReg, VmState.setReg, hT2L, hT3L, GoldilocksExt5.embed] at hEq
      have hjEq : j = mLen := gl_ofNat_inj_of_lt (lt_ord_p2c (by unfold Hop3ProdRam.maxMsgVals at *; omega))
        (lt_ord_p2c (by unfold Hop3ProdRam.maxMsgVals at *; omega)) hEq
      subst hjEq
      have hm3 : sta3.mem = st.mem := by simp only [hsta3, hq2, hq1, hq0, VmState.setReg]
      exact Or.inl ⟨f3, sta3, by clear * - hf0 hf1 hf2 hf3; omega, by clear * - hs0 hs1 hs2 hs3; omega,
        by rw [hsta3], ⟨vals, hvalSz, by rw [hm3]; exact hValues, by rw [hm3, hT1L], fun a ha => by rw [hm3, hFrL a ha]⟩, hruna3⟩
    · rw [hq2, hq1, hq0] at hNe
      simp only [VmState.getReg, VmState.setReg, hT2L, hT3L, GoldilocksExt5.embed] at hNe
      have hjLt : j < mLen := by
        by_contra hge
        have hEq : j = mLen := by omega
        exact hNe (by rw [hEq])
      have hm3 : sta3.mem = st.mem := by simp only [hsta3, hq2, hq1, hq0, VmState.setReg]
      obtain ⟨f4, sta4, hf4, hs4, hpc4, ⟨v, hq4⟩, hruna4⟩ := exec_readWitScalar_ex (codeAt_head hcRd) f3 sta3 (by rw [hsta3]) trivial hruna3
      obtain ⟨f5, sta5, hf5, hs5, hpc5, hq5, hruna5⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcSt4 f4 sta4 hpc4 trivial hruna4
      have hm5 : sta5.mem = memWrite st.mem (Hop3ProdRam.t 4) (GoldilocksExt5.embed v) := by rw [hq5, hq4, hm3]
      have hT1_5 : (sta5.mem (Hop3ProdRam.t 1)).c0.toNat = mvCur0 + j := by
        rw [hm5, memWrite_ne (by decide), hT1L]; exact gl_toNat_ofNat_of_lt (lt_ord_p2c (by unfold Hop3ProdRam.maxMsgVals at *; omega))
      obtain ⟨f6, sta6, hf6, hs6, hpc6, ⟨_, hm6, _⟩, hruna6⟩ :=
        exec_emitStoreR0IdxFrom (lt_ord_p2c (by decide)) (lt_ord_p2c (by decide)) hcStIdx f5 sta5 hpc5
          (by show (sta5.mem (Hop3ProdRam.t 1)).c0.toNat + Hop3ProdRam.msgVals < Goldilocks.order
              rw [hT1_5]; exact lt_ord_p2c (by unfold Hop3ProdRam.msgVals Hop3ProdRam.maxMsgVals at *; omega)) hruna5
      have hm6' : sta6.mem = memWrite sta5.mem (Hop3ProdRam.msgVals + mvCur0 + j) (GoldilocksExt5.embed v) := by
        rw [hm6, hT1_5, show mvCur0 + j + Hop3ProdRam.msgVals = Hop3ProdRam.msgVals + mvCur0 + j by omega, hm5, memWrite_same]; rfl
      obtain ⟨f7, sta7, hf7, hs7, hpc7, hq7, hruna7⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcLd1 f6 sta6 hpc6 trivial hruna6
      obtain ⟨f8, sta8, hf8, hs8, hpc8, hq8, hruna8⟩ := exec_addi 1 (codeAt_head hcAdd1) f7 sta7 hpc7 trivial hruna7
      obtain ⟨f9, sta9, hf9, hs9, hpc9, hq9, hruna9⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcSt1 f8 sta8 hpc8 trivial hruna8
      obtain ⟨f10, sta10, hf10, hs10, hpc10, hq10, hruna10⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcLd3b f9 sta9 hpc9 trivial hruna9
      obtain ⟨f11, sta11, hf11, hs11, hpc11, hq11, hruna11⟩ := exec_addi 1 (codeAt_head hcAdd3) f10 sta10 hpc10 trivial hruna10
      obtain ⟨f12, sta12, hf12, hs12, hpc12, hq12, hruna12⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcSt3 f11 sta11 hpc11 trivial hruna11
      obtain ⟨f13, sta13, hf13, hs13, hpc13, hq13, hruna13⟩ :=
        exec_jmp (pc := pc + 44) (target := pc) (by clear * - hpcOrd; omega) (codeAt_head hcJmp) f12 sta12 hpc12 trivial hruna12
      have hm13 : sta13.mem = memWrite (memWrite sta6.mem (Hop3ProdRam.t 1) (GoldilocksExt5.embed (Goldilocks.ofNat (mvCur0 + (j + 1)))))
          (Hop3ProdRam.t 3) (GoldilocksExt5.embed (Goldilocks.ofNat (j + 1))) := by
        have hT1_6 : sta6.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (mvCur0 + j)) := by
          rw [hm6', memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.msgVals; omega), hm5, memWrite_ne (by decide), hT1L]
        have hT3_6 : sta6.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat j) := by
          rw [hm6', memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.msgVals; omega), hm5, memWrite_ne (by decide), hT3L]
        rw [hq13, hq12, hq11, hq10, hq9, hq8, hq7]
        simp [hT1_6, hT3_6, memWrite_ne (show Hop3ProdRam.t 3 ≠ Hop3ProdRam.t 1 by decide), GoldilocksExt5.embed, gl_add_ofNat_eq, Nat.add_assoc]
      have hVals : ∀ k (hk : k < (vals.push v).size),
          sta13.mem (Hop3ProdRam.msgVals + mvCur0 + k) =
            GoldilocksExt5.embed ((vals.push v)[k]'hk) := by
        intro k hk
        rw [hm13, memWrite_ne (by unfold Hop3ProdRam.msgVals Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          memWrite_ne (by unfold Hop3ProdRam.msgVals Hop3ProdRam.t Hop3ProdRam.tBase; omega), hm6']
        by_cases prev : k < vals.size
        · rw [Array.getElem_push_lt prev, memWrite_ne (by omega), hm5,
            memWrite_ne (by unfold Hop3ProdRam.msgVals Hop3ProdRam.t Hop3ProdRam.tBase; omega), hValues k prev]
        · have eq : k = vals.size := by rw [Array.size_push] at hk; omega
          subst k
          rw [Array.getElem_push_eq, hvalSz, memWrite_same]
      exact Or.inr ⟨f13, sta13,
        by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13; omega,
        by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13; omega,
        hpc13, ⟨j + 1, vals.push v, by omega, by simp [hvalSz], hVals,
          by rw [hm13, memWrite_same], by rw [hm13, memWrite_ne (by decide), memWrite_same],
          fun a ⟨h1, h3, h4, hmv⟩ => by
            rw [hm13, memWrite_ne h3, memWrite_ne h1, hm6', memWrite_ne (fun h => hmv (by omega)), hm5, memWrite_ne h4, hFrL a ⟨h1, h3, h4, hmv⟩]⟩,
        fun _ h => h, hruna13⟩
  have hInv0 : Inv st0 := ⟨0, #[], Nat.zero_le _, rfl, fun _ hk => by simp at hk, hT3, by simpa using hT1, fun _ _ => rfl⟩
  exact execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (pcLoop := pc) (pcExit := pc + 45) Inv (fun _ s => Done s) hStep fuel st0 hpc hInv0 hrun0

/-- One message's stores, separated from control flow. The inner loop
writes exactly the fresh slice and preserves the previous argument cells.
The three indexed header writes are disjoint from one another and the slice. -/
private theorem msgTables_store
    {mem m4 m6 m7 m12 m13 m15 m16 m18 m19 out : Nat → GoldilocksExt5}
    {msgs : Array (BatchMessage Goldilocks)} {m cur : Nat}
    {args : Array Goldilocks} {mult mlv : Goldilocks}
    (prev : Hop3Phase2MessagesAt mem msgs) (size : msgs.size = m) (cursor : msgArgCount msgs = cur)
    (count : m < Hop3ProdRam.maxMsgs) (bound : cur + mlv.toNat ≤ Hop3ProdRam.maxMsgVals)
    (length : args.size = mlv.toNat)
    (off : m4 = memWrite mem (m + Hop3ProdRam.msgArgoff) (GoldilocksExt5.embed (Goldilocks.ofNat cur)))
    (w6 : m6 = memWrite m4 (Hop3ProdRam.t 2) (GoldilocksExt5.embed mlv))
    (len : m7 = memWrite m6 (m + Hop3ProdRam.msgArglen) (GoldilocksExt5.embed mlv))
    (w12 : m12 = memWrite m7 StdRam.S0 (GoldilocksExt5.embed (mlv.add (Goldilocks.ofNat cur))))
    (assertFrame : MemAgreeOn (fun a => a ≠ Ram.ARG0 ∧ a ≠ Ram.ARG1) m12 m13)
    (w15 : m15 = memWrite m13 (Hop3ProdRam.t 3) (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
    (vals : ∀ j (hj : j < args.size),
      m16 (Hop3ProdRam.msgVals + cur + j) = GoldilocksExt5.embed (args[j]'hj))
    (valFrame : MemAgreeOn (fun a =>
      a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4 ∧
      ¬ (Hop3ProdRam.msgVals + cur ≤ a ∧ a < Hop3ProdRam.msgVals + cur + mlv.toNat)) m15 m16)
    (w18 : m18 = memWrite m16 (Hop3ProdRam.t 4) (GoldilocksExt5.embed mult))
    (multiplicity : m19 = memWrite m18 (m + Hop3ProdRam.msgMult) (GoldilocksExt5.embed mult))
    (w23 : out = memWrite m19 (Hop3ProdRam.t 0) (GoldilocksExt5.embed (Goldilocks.ofNat (m+1)))) :
    Hop3Phase2MessagesAt out (msgs.push ⟨args, mult⟩) := by
  rw [Nat.add_comm m] at off len multiplicity
  refine msgTables_push prev size cursor count (by dsimp only; rw [length]; exact bound) ?_ ?_ ?_ ?_ ?_
  all_goals
    unfold Hop3ProdRam.maxMsgs at count
    dsimp only [Hop3ProdRam.msgArgoff, Hop3ProdRam.msgArglen, Hop3ProdRam.msgMult,
      Hop3ProdRam.msgVals, Hop3ProdRam.t, Hop3ProdRam.tBase, StdRam.S0, Ram.ARG0, Ram.ARG1]
      at off w6 len w12 assertFrame w15 vals valFrame w18 multiplicity w23 ⊢
  · intro a ha upper no nl nm
    rw [w23, memWrite_ne (by omega), multiplicity, memWrite_ne (by omega), w18,
        memWrite_ne (by omega), valFrame _ (by omega), w15, memWrite_ne (by omega),
        assertFrame _ (by omega), w12, memWrite_ne (by omega), len, memWrite_ne (by omega),
        w6, memWrite_ne (by omega), off, memWrite_ne (by omega)]
  · rw [w23, memWrite_ne (by omega), multiplicity, memWrite_ne (by omega), w18,
        memWrite_ne (by omega), valFrame _ (by omega), w15, memWrite_ne (by omega),
        assertFrame _ (by omega), w12, memWrite_ne (by omega), len, memWrite_ne (by omega),
        w6, memWrite_ne (by omega), off, memWrite_same]
  · rw [w23, memWrite_ne (by omega), multiplicity, memWrite_ne (by omega), w18,
        memWrite_ne (by omega), valFrame _ (by omega), w15, memWrite_ne (by omega),
        assertFrame _ (by omega), w12, memWrite_ne (by omega), len,
        memWrite_same, length, gl_ofNat_toNat]
  · rw [w23, memWrite_ne (by omega), multiplicity, memWrite_same]
  · intro j hj
    rw [w23, memWrite_ne (by omega), multiplicity, memWrite_ne (by omega),
        w18, memWrite_ne (by omega), vals j hj]

/-- The 177-instruction message loop retains all decoded cells, up to
64 messages and 256 argument values, together with the original frame. -/
theorem exec_emitP2MsgLoop_with_messages {pc : Nat} {pcs : Hop3Phase2SubPcs}
    (hpcOrd : pc + 177 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitP2MsgLoop pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 177) (fun _ => True)
      (fun st0 st1 =>
        ∃ msgs : Array (BatchMessage Goldilocks),
          Hop3Phase2MessagesAt st1.mem msgs ∧
          msgs.size ≤ Hop3ProdRam.maxMsgs ∧
          st1.mem Hop3ProdRam.nMsgs = GoldilocksExt5.embed (Goldilocks.ofNat msgs.size) ∧
          st1.mem Ram.SP = st0.mem Ram.SP ∧
          st1.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.msgArgoff ∧
            a ≠ Hop3ProdRam.nMsgs ∧
            a ≠ Hop3ProdRam.t 0 ∧ a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2 ∧
            a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4) st0.mem st1.mem) := by
  intro fuel st0 hpc _ hrun0
  have hlen := emitP2MsgLoop_length pc pcs
  unfold emitP2MsgLoop at hcode hlen; dsimp only at hcode hlen
  have ⟨p3, hcDone, l3⟩ := codeAt_peel_p2c hcode hlen (nx := 149) (ny := 28) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitSetReg])
  have ⟨p2, hcMv, l2⟩ := codeAt_peel_p2c p3 l3 (nx := 104) (ny := 45) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitSetReg])
  have ⟨p1, hcMHdr, l1⟩ := codeAt_peel_p2c p2 l2 (nx := 40) (ny := 64) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitAssertLeImm, emitAssertLtImm, emitSetReg])
  have ⟨hcInit, hcGuard, _⟩ := codeAt_peel_p2c p1 l1 (nx := 32) (ny := 8) (by simp [emitLoadAbs, emitSetReg])
  clear hcode hlen p3 l3 p2 l2 p1 l1
  -- Header (`pc .. pc + 32`):
  have ⟨i4, hcInSt1, li4⟩ := codeAt_peel_p2c hcInit (by simp [emitStoreR0Abs, emitStoreAbs, emitAssertLeImm, emitAssertLtImm, emitSetReg]) (nx := 27) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨i3, hcInSt0, li3⟩ := codeAt_peel_p2c i4 li4 (nx := 22) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨i2, hcInM0, li2⟩ := codeAt_peel_p2c i3 li3 (nx := 21) (ny := 1) rfl
  have ⟨i1, hcInLe, li1⟩ := codeAt_peel_p2c i2 li2 (nx := 6) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨hcInRd, hcInStN, _⟩ := codeAt_peel_p2c i1 li1 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, ⟨nmv, hqa0⟩, hruna0⟩ := exec_readWitScalar_ex (codeAt_head hcInRd) fuel st0 hpc trivial hrun0
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, hqa1, hruna1⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcInStN fa0 sta0 hpca0 trivial hruna0
  have hma1 : sta1.mem = memWrite st0.mem Hop3ProdRam.nMsgs (GoldilocksExt5.embed nmv) := by rw [hqa1, hqa0]
  obtain ⟨fa2, sta2, hfa2, hsa2, hpca2, ⟨hNmLe', hFra2⟩, hruna2⟩ :=
    exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p2c (by decide)) (by decide) hSubs.cAssertU32Lt hcInLe fa1 sta1 hpca1 trivial hruna1
  set nMsgs := nmv.toNat
  have hNmLe : nMsgs ≤ Hop3ProdRam.maxMsgs := by rw [hma1, memWrite_same] at hNmLe'; exact hNmLe'
  obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, hqa3, hruna3⟩ := exec_moviNat 0 (codeAt_head hcInM0) fa2 sta2 hpca2 trivial hruna2
  obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, hqa4, hruna4⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcInSt0 fa3 sta3 hpca3 trivial hruna3
  obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, hqa5, hruna5⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcInSt1 fa4 sta4 hpca4 trivial hruna4
  have hma5 : sta5.mem = memWrite (memWrite sta2.mem (Hop3ProdRam.t 0) (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
      (Hop3ProdRam.t 1) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by rw [hqa5, hqa4, hqa3]
  -- Peel loop sub-blocks:
  have ⟨g2, hcGBeq, lg2⟩ := codeAt_peel_p2c hcGuard (by simp [emitLoadAbs, emitSetReg]) (nx := 7) (ny := 1) rfl
  have ⟨g1, hcGLd0, lg1⟩ := codeAt_peel_p2c g2 lg2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcGLdN, hcGMv2, _⟩ := codeAt_peel_p2c g1 lg1 (nx := 3) (ny := 1) rfl
  have ⟨h9, hcHSt3, lh9⟩ := codeAt_peel_p2c hcMHdr (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitAssertLeImm, emitAssertLtImm, emitSetReg]) (nx := 59) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨h8, hcHM0, lh8⟩ := codeAt_peel_p2c h9 lh9 (nx := 58) (ny := 1) rfl
  have ⟨h7, hcHLe, lh7⟩ := codeAt_peel_p2c h8 lh8 (nx := 43) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨h6, hcHStS0, lh6⟩ := codeAt_peel_p2c h7 lh7 (nx := 38) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨h5, hcHAdd, lh5⟩ := codeAt_peel_p2c h6 lh6 (nx := 37) (ny := 1) rfl
  have ⟨h4, hcHLd2, lh4⟩ := codeAt_peel_p2c h5 lh5 (nx := 34) (ny := 3) (emitLoadAbs_len _)
  have ⟨h3, hcHMv2, lh3⟩ := codeAt_peel_p2c h4 lh4 (nx := 33) (ny := 1) rfl
  have ⟨h2, hcHLd1, lh2⟩ := codeAt_peel_p2c h3 lh3 (nx := 30) (ny := 3) (emitLoadAbs_len _)
  have ⟨h1, hcHStLen, lh1⟩ := codeAt_peel_p2c h2 lh2 (nx := 18) (ny := 12) (by simp [emitStoreR0IdxFrom, emitLoadAbs, emitSetReg])
  have ⟨h0, hcHSt2, lh0⟩ := codeAt_peel_p2c h1 lh1 (nx := 13) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcHStOff, hcHRd, _⟩ := codeAt_peel_p2c h0 lh0 (nx := 12) (ny := 1) rfl
  have ⟨d5, hcDJmp, ld5⟩ := codeAt_peel_p2c hcDone (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitStoreR0IdxFrom, emitSetReg]) (nx := 27) (ny := 1) rfl
  have ⟨d4, hcDSt0, ld4⟩ := codeAt_peel_p2c d5 ld5 (nx := 22) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨d3, hcDAdd0, ld3⟩ := codeAt_peel_p2c d4 ld4 (nx := 21) (ny := 1) rfl
  have ⟨d2, hcDLd0, ld2⟩ := codeAt_peel_p2c d3 ld3 (nx := 18) (ny := 3) (emitLoadAbs_len _)
  have ⟨d1, hcDStMult, ld1⟩ := codeAt_peel_p2c d2 ld2 (nx := 6) (ny := 12) (by simp [emitStoreR0IdxFrom, emitLoadAbs, emitSetReg])
  have ⟨hcDRdM, hcDSt4, _⟩ := codeAt_peel_p2c d1 ld1 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  let MsgFrame : Nat → Prop := fun a =>
    StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.msgArgoff ∧
    a ≠ Hop3ProdRam.nMsgs ∧
    a ≠ Hop3ProdRam.t 0 ∧ a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2 ∧
    a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4
  let Inv : VmState → Prop := fun st =>
    ∃ (m mvCur : Nat) (msgs : Array (BatchMessage Goldilocks)),
      m ≤ nMsgs ∧ msgs.size = m ∧ mvCur ≤ Hop3ProdRam.maxMsgVals ∧
      msgArgCount msgs = mvCur ∧ Hop3Phase2MessagesAt st.mem msgs ∧
      st.mem Hop3ProdRam.nMsgs = GoldilocksExt5.embed (Goldilocks.ofNat nMsgs) ∧
      st.mem Ram.SP = st0.mem Ram.SP ∧
      st.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
      st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat m) ∧
      st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat mvCur) ∧
      MemAgreeOn MsgFrame st0.mem st.mem
  let Done : VmState → Prop := fun st =>
    ∃ msgs : Array (BatchMessage Goldilocks),
      msgs.size = nMsgs ∧ Hop3Phase2MessagesAt st.mem msgs ∧
      st.mem Hop3ProdRam.nMsgs = GoldilocksExt5.embed (Goldilocks.ofNat nMsgs) ∧
      st.mem Ram.SP = st0.mem Ram.SP ∧
      st.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
      MemAgreeOn MsgFrame st0.mem st.mem
  have hStep : ∀ (f : Nat) (st : VmState), st.pc = pc + 32 → Inv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = pc + 177 ∧ Done st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = pc + 32 ∧ Inv st' ∧
        (∀ sEnd, Done sEnd → Done sEnd) ∧ runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨m, mvCur, msgs, hmLe, hmsgSz, hmvLe, hCursor, hTables, hNmL, hSPL, hB2L, hT0L, hT1L, hFrL⟩ hrunL
    obtain ⟨f0, stg0, hf0, hs0, hpc0, hq0, hrun0⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcGLdN f st hpcL trivial hrunL
    obtain ⟨f1, stg1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcGMv2) f0 stg0 hpc0 trivial hrun0
    obtain ⟨f2, stg2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcGLd0 f1 stg1 hpc1 trivial hrun1
    obtain ⟨f3, stg3, hf3, hs3, hrun3, hbr⟩ :=
      exec_beq_split (rs := 2) (target := pc + 177) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcGBeq) hpc2 hrun2
    rcases hbr with ⟨hEq, hstg3⟩ | ⟨hNe, hstg3⟩
    · rw [hq2, hq1, hq0] at hEq
      simp only [VmState.getReg, VmState.setReg, hNmL, hT0L, GoldilocksExt5.embed] at hEq
      have hmEq : m = nMsgs := gl_ofNat_inj_of_lt (lt_ord_p2c (by unfold Hop3ProdRam.maxMsgs at *; omega))
        (lt_ord_p2c (by unfold Hop3ProdRam.maxMsgs at *; omega)) hEq
      subst hmEq
      have hm3 : stg3.mem = st.mem := by simp only [hstg3, hq2, hq1, hq0, VmState.setReg]
      exact Or.inl ⟨f3, stg3, by clear * - hf0 hf1 hf2 hf3; omega, by clear * - hs0 hs1 hs2 hs3; omega,
        by rw [hstg3], ⟨msgs, hmsgSz, by rw [hm3]; exact hTables, by rw [hm3, hNmL], by rw [hm3, hSPL], by rw [hm3, hB2L], fun a ha => by rw [hm3, hFrL a ha]⟩, hrun3⟩
    · rw [hq2, hq1, hq0] at hNe
      simp only [VmState.getReg, VmState.setReg, hNmL, hT0L, GoldilocksExt5.embed] at hNe
      have hmLt : m < nMsgs := by
        by_contra hge
        have hEq : m = nMsgs := by omega
        exact hNe (by rw [hEq])
      have hm3 : stg3.mem = st.mem := by simp only [hstg3, hq2, hq1, hq0, VmState.setReg]
      have hT0_3 : (stg3.mem (Hop3ProdRam.t 0)).c0.toNat = m := by
        rw [hm3, hT0L]; exact gl_toNat_ofNat_of_lt (lt_ord_p2c (by unfold Hop3ProdRam.maxMsgs at *; omega))
      obtain ⟨f4, st4, hf4, hs4, hpc4, ⟨_, hm4, _⟩, hrun4⟩ :=
        exec_emitStoreR0IdxFrom (lt_ord_p2c (by decide)) (lt_ord_p2c (by decide)) hcHStOff f3 stg3 (by rw [hstg3])
          (by show (stg3.mem (Hop3ProdRam.t 0)).c0.toNat + Hop3ProdRam.msgArgoff < Goldilocks.order
              rw [hT0_3]; exact lt_ord_p2c (by unfold Hop3ProdRam.msgArgoff Hop3ProdRam.maxMsgs at *; omega)) hrun3
      obtain ⟨f5, st5, hf5, hs5, hpc5, ⟨mlv, hq5⟩, hrun5⟩ := exec_readWitScalar_ex (codeAt_head hcHRd) f4 st4 hpc4 trivial hrun4
      obtain ⟨f6, st6, hf6, hs6, hpc6, hq6, hrun6⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcHSt2 f5 st5 hpc5 trivial hrun5
      have hm6 : st6.mem = memWrite st4.mem (Hop3ProdRam.t 2) (GoldilocksExt5.embed mlv) := by rw [hq6, hq5]
      have hT0_6 : (st6.mem (Hop3ProdRam.t 0)).c0.toNat = m := by
        rw [hm6, memWrite_ne (by decide), hm4, hT0_3, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.msgArgoff; omega), hm3, hT0L]
        exact gl_toNat_ofNat_of_lt (lt_ord_p2c (by unfold Hop3ProdRam.maxMsgs at *; omega))
      obtain ⟨f7, st7, hf7, hs7, hpc7, ⟨_, hm7, _⟩, hrun7⟩ :=
        exec_emitStoreR0IdxFrom (lt_ord_p2c (by decide)) (lt_ord_p2c (by decide)) hcHStLen f6 st6 hpc6
          (by show (st6.mem (Hop3ProdRam.t 0)).c0.toNat + Hop3ProdRam.msgArglen < Goldilocks.order
              rw [hT0_6]; exact lt_ord_p2c (by unfold Hop3ProdRam.msgArglen Hop3ProdRam.maxMsgs at *; omega)) hrun6
      have hKeep7 : ∀ a, a < Hop3ProdRam.msgArgoff → a ≠ Hop3ProdRam.t 2 → st7.mem a = st.mem a := fun a ha h2 => by
        rw [hm7, hT0_6, memWrite_ne (by unfold Hop3ProdRam.msgArgoff Hop3ProdRam.msgArglen at *; omega),
            hm6, memWrite_ne h2, hm4, hT0_3, memWrite_ne (by omega), hm3]
      obtain ⟨f8, st8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcHLd1 f7 st7 hpc7 trivial hrun7
      obtain ⟨f9, st9, hf9, hs9, hpc9, hq9, hrun9⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcHMv2) f8 st8 hpc8 trivial hrun8
      obtain ⟨f10, st10, hf10, hs10, hpc10, hq10, hrun10⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcHLd2 f9 st9 hpc9 trivial hrun9
      obtain ⟨f11, st11, hf11, hs11, hpc11, hq11, hrun11⟩ := exec_addR 2 (by decide) (codeAt_head hcHAdd) f10 st10 hpc10 trivial hrun10
      obtain ⟨f12, st12, hf12, hs12, hpc12, hq12, hrun12⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcHStS0 f11 st11 hpc11 trivial hrun11
      have hT2_7 : st7.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed mlv := by
        rw [hm7, hT0_6, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.msgArglen; omega), hm6, memWrite_same]
      have hm12 : st12.mem = memWrite st7.mem StdRam.S0 (GoldilocksExt5.embed (mlv.add (Goldilocks.ofNat mvCur))) := by
        rw [hq12, hq11, hq10, hq9, hq8]
        simp only [VmState.setReg, VmState.getReg, hKeep7 (Hop3ProdRam.t 1) (by decide) (by decide), hT1L, hT2_7, GoldilocksExt5.embed]
      obtain ⟨f13, st13, hf13, hs13, hpc13, ⟨hSumLe, hFr13⟩, hrun13⟩ :=
        exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p2c (by decide)) (by decide) hSubs.cAssertU32Lt hcHLe f12 st12 hpc12 trivial hrun12
      obtain ⟨f14, st14, hf14, hs14, hpc14, hq14, hrun14⟩ := exec_moviNat 0 (codeAt_head hcHM0) f13 st13 hpc13 trivial hrun13
      obtain ⟨f15, st15, hf15, hs15, hpc15, hq15, hrun15⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcHSt3 f14 st14 hpc14 trivial hrun14
      have hm15 : st15.mem = memWrite st13.mem (Hop3ProdRam.t 3) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by rw [hq15, hq14]
      have hKeep15 : ∀ a, StdRam.APP_BASE ≤ a → a < Hop3ProdRam.msgArgoff → a ≠ Hop3ProdRam.t 2 → a ≠ Hop3ProdRam.t 3 →
          st15.mem a = st.mem a := fun a h1 h2 hT2ne hT3ne => by
        rw [hm15, memWrite_ne hT3ne, hFr13 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
            hm12, memWrite_ne (by unfold StdRam.S0 StdRam.APP_BASE at *; omega), hKeep7 a h2 hT2ne]
      have hT2_15 : st15.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat mlv.toNat) := by
        rw [hm15, memWrite_ne (by decide), hFr13 _ ⟨by decide, by decide⟩, hm12, memWrite_ne (by decide), hT2_7, gl_ofNat_toNat]
      have hSumLe' : ((Goldilocks.ofNat mvCur).add (Goldilocks.ofNat mlv.toNat)).toNat ≤ Hop3ProdRam.maxMsgVals := by
        rw [hm12, memWrite_same] at hSumLe; simpa only [GoldilocksExt5.embed, gl_ofNat_toNat, gl_add_comm_p2] using hSumLe
      have hMvOk : mvCur + mlv.toNat ≤ Hop3ProdRam.maxMsgVals := by
        rcases add_mod_le_cases_p2c hmvLe (gl_toNat_lt_order mlv) (by decide) hSumLe' with hOk | hBig
        · exact hOk
        · exfalso
          exact mv_wrap_impossible (pc := pc + 104) (by clear * - hpcOrd; omega) hmemOrd hmvLe hBig (gl_toNat_lt_order mlv) hcMv
            f15 0 st15 hpc15 (Nat.zero_le _) hT2_15 (by rw [hm15, memWrite_same])
            (by rw [Nat.add_zero, hKeep15 _ (by decide) (by decide) (by decide) (by decide), hT1L]) hrun15
      obtain ⟨f16, st16, hf16, hs16, hpc16, ⟨args, hArgSz, hArgMem, hT1_16, hFr16⟩, hrun16⟩ :=
        exec_p2_mv_loop (pc := pc + 104) (mLen := mlv.toNat) (mvCur0 := mvCur) (by clear * - hpcOrd; omega) hMvOk hcMv f15 st15 hpc15
          ⟨hT2_15, by rw [hm15, memWrite_same], by rw [hKeep15 _ (by decide) (by decide) (by decide) (by decide), hT1L]⟩ hrun15
      obtain ⟨f17, st17, hf17, hs17, hpc17, ⟨mult, hq17⟩, hrun17⟩ := exec_readWitScalar_ex (codeAt_head hcDRdM) f16 st16 hpc16 trivial hrun16
      obtain ⟨f18, st18, hf18, hs18, hpc18, hq18, hrun18⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcDSt4 f17 st17 hpc17 trivial hrun17
      have hm18 : st18.mem = memWrite st16.mem (Hop3ProdRam.t 4) (GoldilocksExt5.embed mult) := by rw [hq18, hq17]
      have hT0_18 : (st18.mem (Hop3ProdRam.t 0)).c0.toNat = m := by
        rw [hm18, memWrite_ne (by decide), hFr16 _ ⟨by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.msgVals; omega⟩,
            hKeep15 _ (by decide) (by decide) (by decide) (by decide), hT0L]
        exact gl_toNat_ofNat_of_lt (lt_ord_p2c (by unfold Hop3ProdRam.maxMsgs at *; omega))
      obtain ⟨f19, st19, hf19, hs19, hpc19, ⟨_, hm19, _⟩, hrun19⟩ :=
        exec_emitStoreR0IdxFrom (lt_ord_p2c (by decide)) (lt_ord_p2c (by decide)) hcDStMult f18 st18 hpc18
          (by show (st18.mem (Hop3ProdRam.t 0)).c0.toNat + Hop3ProdRam.msgMult < Goldilocks.order
              rw [hT0_18]; exact lt_ord_p2c (by unfold Hop3ProdRam.msgMult Hop3ProdRam.maxMsgs at *; omega)) hrun18
      obtain ⟨f20, st20, hf20, hs20, hpc20, hq20, hrun20⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcDLd0 f19 st19 hpc19 trivial hrun19
      obtain ⟨f21, st21, hf21, hs21, hpc21, hq21, hrun21⟩ := exec_addi 1 (codeAt_head hcDAdd0) f20 st20 hpc20 trivial hrun20
      obtain ⟨f22, st22, hf22, hs22, hpc22, hq22, hrun22⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcDSt0 f21 st21 hpc21 trivial hrun21
      obtain ⟨f23, st23, hf23, hs23, hpc23, hq23, hrun23⟩ :=
        exec_jmp (pc := pc + 176) (target := pc + 32) (by clear * - hpcOrd; omega) (codeAt_head hcDJmp) f22 st22 hpc22 trivial hrun22
      have hT0_19 : st19.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat m) := by
        rw [hm19, hT0_18, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.msgMult; omega),
            hm18, memWrite_ne (by decide), hFr16 _ ⟨by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.msgVals; omega⟩,
            hKeep15 _ (by decide) (by decide) (by decide) (by decide), hT0L]
      have hm23 : st23.mem = memWrite st19.mem (Hop3ProdRam.t 0) (GoldilocksExt5.embed (Goldilocks.ofNat (m + 1))) := by
        rw [hq23, hq22, hq21, hq20, hT0_19]; simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
      have hNew : Hop3Phase2MessagesAt st23.mem (msgs.push ⟨args, mult⟩) :=
        msgTables_store (m4 := st4.mem) (m6 := st6.mem) (m7 := st7.mem) (m12 := st12.mem)
          (m13 := st13.mem) (m15 := st15.mem) (m16 := st16.mem) (m18 := st18.mem) (m19 := st19.mem)
          (mlv := mlv) hTables hmsgSz hCursor (hmLt.trans_le hNmLe) hMvOk hArgSz
          (by rw [hm4, hT0_3, hm3, hT1L]; rfl) hm6
          (by rw [hm7, hT0_6, hm6, memWrite_same]; rfl)
          hm12 hFr13 hm15 hArgMem hFr16 hm18
          (by rw [hm19, hT0_18, hm18, memWrite_same]; rfl) hm23
      exact Or.inr ⟨f23, st23,
        by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 hf21 hf22 hf23; omega,
        by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13 hs14 hs15 hs16 hs17 hs18 hs19 hs20 hs21 hs22 hs23; omega,
        hpc23, ⟨m + 1, mvCur + mlv.toNat, msgs.push ⟨args, mult⟩, by omega, by simp [hmsgSz], hMvOk,
          by rw [msgArgCount_push, hCursor]; dsimp only; rw [hArgSz], hNew,
          by rw [hm23, memWrite_ne (by decide), hm19, hT0_18, memWrite_ne (by unfold Hop3ProdRam.nMsgs Hop3ProdRam.msgMult; omega),
                 hm18, memWrite_ne (by decide), hFr16 _ ⟨by decide, by decide, by decide, by unfold Hop3ProdRam.nMsgs Hop3ProdRam.msgVals; omega⟩,
                 hKeep15 _ (by decide) (by decide) (by decide) (by decide), hNmL],
          by rw [hm23, memWrite_ne (by decide), hm19, hT0_18, memWrite_ne (by unfold Ram.SP Hop3ProdRam.msgMult; omega),
                 hm18, memWrite_ne (by decide), hFr16 _ ⟨by decide, by decide, by decide, by unfold Ram.SP Hop3ProdRam.msgVals; omega⟩,
                 hm15, memWrite_ne (by decide), hFr13 _ ⟨by decide, by decide⟩, hm12, memWrite_ne (by decide),
                 hKeep7 _ (by decide) (by decide), hSPL],
          by rw [hm23, memWrite_ne (by decide), hm19, hT0_18, memWrite_ne (by unfold Ram.B2_NEXT_H Hop3ProdRam.msgMult; omega),
                 hm18, memWrite_ne (by decide), hFr16 _ ⟨by decide, by decide, by decide, by unfold Ram.B2_NEXT_H Hop3ProdRam.msgVals; omega⟩,
                 hm15, memWrite_ne (by decide), hFr13 _ ⟨by decide, by decide⟩, hm12, memWrite_ne (by decide),
                 hKeep7 _ (by decide) (by decide), hB2L],
          by rw [hm23, memWrite_same],
          by rw [hm23, memWrite_ne (by decide), hm19, hT0_18, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.msgMult; omega),
                 hm18, memWrite_ne (by decide), hT1_16],
          fun a ⟨hApp, hLtM, hNm, h0, h1, h2, h3, h4⟩ => by
            rw [hm23, memWrite_ne h0, hm19, hT0_18, memWrite_ne (by unfold Hop3ProdRam.msgArgoff Hop3ProdRam.msgMult at *; omega),
                hm18, memWrite_ne h4,
                hFr16 a ⟨h1, h3, h4, by unfold Hop3ProdRam.msgArgoff Hop3ProdRam.msgVals at *; omega⟩,
                hKeep15 a hApp hLtM h2 h3, hFrL a ⟨hApp, hLtM, hNm, h0, h1, h2, h3, h4⟩]⟩,
        fun _ h => h, hrun23⟩
  have hInv0 : Inv sta5 :=
    ⟨0, 0, #[], Nat.zero_le _, rfl, Nat.zero_le _, rfl,
      ⟨by decide, by decide, fun _ hi => by simp at hi⟩,
      by rw [hma5, memWrite_ne (by decide), memWrite_ne (by decide), hFra2 _ ⟨by decide, by decide⟩, hma1, memWrite_same, gl_ofNat_toNat],
      by rw [hma5, memWrite_ne (by decide), memWrite_ne (by decide), hFra2 _ ⟨by decide, by decide⟩, hma1, memWrite_ne (by decide)],
      by rw [hma5, memWrite_ne (by decide), memWrite_ne (by decide), hFra2 _ ⟨by decide, by decide⟩, hma1, memWrite_ne (by decide)],
      by rw [hma5, memWrite_ne (by decide), memWrite_same],
      by rw [hma5, memWrite_same],
      fun a ⟨hApp, _, hNm, h0, h1, _, _, _⟩ => by
        rw [hma5, memWrite_ne h1, memWrite_ne h0,
            hFra2 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
            hma1, memWrite_ne hNm]⟩
  obtain ⟨fL, stL, hfL, hsL, hpcL, ⟨msgs, hmsgSz, hTables, hNmL, hSPL, hB2L, hFrL⟩, hrunL⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc + 32) (pcExit := pc + 177) Inv (fun _ s => Done s) hStep fa5 sta5 hpca5 hInv0 hruna5
  exact ⟨fL, stL, by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfL; omega,
    by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsL; omega,
    hpcL, ⟨msgs, hTables, by rw [hmsgSz]; exact hNmLe, by rw [hmsgSz]; exact hNmL, hSPL, hB2L, hFrL⟩, hrunL⟩

/-- **Certified `p2_msg_loop` (`177` instrs):** reads `messages` (`≤ 64`, total vals `≤ 256`),
preserving `Ram.SP`, `Ram.B2_NEXT_H`, and all app RAM below `Hop3ProdRam.msgArgoff` outside `{nMsgs, t[0..4]}`! -/
theorem exec_emitP2MsgLoop {pc : Nat} {pcs : Hop3Phase2SubPcs}
    (hpcOrd : pc + 177 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitP2MsgLoop pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 177) (fun _ => True)
      (fun st0 st1 =>
        ∃ msgs : Array (BatchMessage Goldilocks),
          msgs.size ≤ Hop3ProdRam.maxMsgs ∧
          st1.mem Hop3ProdRam.nMsgs = GoldilocksExt5.embed (Goldilocks.ofNat msgs.size) ∧
          st1.mem Ram.SP = st0.mem Ram.SP ∧
          st1.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.msgArgoff ∧
            a ≠ Hop3ProdRam.nMsgs ∧
            a ≠ Hop3ProdRam.t 0 ∧ a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2 ∧
            a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4) st0.mem st1.mem) :=
  execLeadsP_conseq (exec_emitP2MsgLoop_with_messages hpcOrd hmemOrd hSubs hcode)
    (fun _ h => h) (fun _ _ _ post => by
      obtain ⟨msgs, _, rest⟩ := post
      exact ⟨msgs, rest⟩)

/-- A claim vector has at most 512 field values. Its final block consumes
26 handles just like the preceding blocks, for at most 32 blocks overall.
The digest assertion and argument stores preserve the resulting counter. -/
theorem exec_emitP2ClaimAuth_with_bound {pc : Nat} {pcs : Hop3Phase2SubPcs}
    {claims : Array (Array Goldilocks)} {claimDig : Digest64}
    (hpcOrd : pc + 229 < Goldilocks.order)
    (hLenLe : (claims.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitP2ClaimAuth pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 229)
      (fun st =>
        st.mem Hop3ProdRam.totalClaimVals = GoldilocksExt5.embed (Goldilocks.ofNat (claims.toList.flatMap Array.toList).length) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26 * ((claims.toList.flatMap Array.toList).length / 16 + 2)) + 8 < Goldilocks.order ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig ∧
        (∀ j (hj : j < (claims.toList.flatMap Array.toList).length),
          (st.mem (Hop3ProdRam.claimVals + j)).c0 = (claims.toList.flatMap Array.toList)[j]'hj))
      (fun st0 st1 =>
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 832 ∧
        v7ClaimDigest64 claims = claimDig ∧
        st1.mem Ram.SP = st0.mem Ram.SP ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 0) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hTot, hhOrd, hDig, hCv⟩ hrun0
  have hlen := emitP2ClaimAuth_length pcs
  unfold emitP2ClaimAuth at hcode hlen
  have ⟨hcPre, hcEq, lPre⟩ := codeAt_peel_p2c hcode hlen (nx := 29) (ny := 200)
    (by simp [emitAssertB2EqLimbs, emitAssertB2LaneEq, emitAssertScratchLimbEq, emitPackR0123])
  have ⟨p7, hcStT0, l7⟩ := codeAt_peel_p2c hcPre lPre (nx := 24) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p6, hcLdRet, l6⟩ := codeAt_peel_p2c p7 l7 (nx := 21) (ny := 3) (emitLoadAbs_len _)
  have ⟨p5, hcJal, l5⟩ := codeAt_peel_p2c p6 l6 (nx := 20) (ny := 1) rfl
  have ⟨p4, hcStA2, l4⟩ := codeAt_peel_p2c p5 l5 (nx := 15) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p3, hcLdTot, l3⟩ := codeAt_peel_p2c p4 l4 (nx := 12) (ny := 3) (emitLoadAbs_len _)
  have ⟨p2, hcStA1, l2⟩ := codeAt_peel_p2c p3 l3 (nx := 7) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨p1, hcMCv, l1⟩ := codeAt_peel_p2c p2 l2 (nx := 6) (ny := 1) rfl
  have ⟨hcM16, hcStA0, _⟩ := codeAt_peel_p2c p1 l1 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hrun0⟩ := exec_moviNat 16 (codeAt_head hcM16) fuel st0 hpc trivial hrun0
  obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hrun1⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcStA0 f0 sta0 hpc0 trivial hrun0
  obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hrun2⟩ := exec_moviNat Hop3ProdRam.claimVals (codeAt_head hcMCv) f1 sta1 hpc1 trivial hrun1
  obtain ⟨f3, sta3, hf3, hs3, hpc3, hq3, hrun3⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcStA1 f2 sta2 hpc2 trivial hrun2
  obtain ⟨f4, sta4, hf4, hs4, hpc4, hq4, hrun4⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcLdTot f3 sta3 hpc3 trivial hrun3
  obtain ⟨f5, sta5, hf5, hs5, hpc5, hq5, hrun5⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcStA2 f4 sta4 hpc4 trivial hrun4
  obtain ⟨f6, sta6, hf6, hs6, hpc6, hq6, hrun6⟩ :=
    exec_jal (pc := pc + 20) (target := pcs.hashValSlicePc) (by clear * - hSubs; have := hSubs.hashValOrd; omega) (codeAt_head hcJal) f5 sta5 hpc5 trivial hrun5
  have hma6 : sta6.r3 = Goldilocks.ofNat (pc + 21) ∧
      sta6.mem = memWrite (memWrite (memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat 16)))
        Ram.ARG1 (GoldilocksExt5.embed (Goldilocks.ofNat Hop3ProdRam.claimVals)))
        Ram.ARG2 (GoldilocksExt5.embed (Goldilocks.ofNat (claims.toList.flatMap Array.toList).length)) := by
    rw [hq6, hq5, hq4, hq3, hq2, hq1, hq0]
    simp [memWrite_ne (show Hop3ProdRam.totalClaimVals ≠ Ram.ARG1 by decide),
      memWrite_ne (show Hop3ProdRam.totalClaimVals ≠ Ram.ARG0 by decide), hTot, GoldilocksExt5.embed]
  have hApp6 : ∀ a, StdRam.APP_BASE ≤ a → sta6.mem a = st0.mem a := fun a ha => by
    rw [hma6.2, memWrite_ne (by unfold Ram.ARG2 StdRam.APP_BASE at *; omega),
        memWrite_ne (by unfold Ram.ARG1 StdRam.APP_BASE at *; omega),
        memWrite_ne (by unfold Ram.ARG0 StdRam.APP_BASE at *; omega)]
  have hNotHvs : ∀ a, StdRam.APP_BASE ≤ a → ¬ HvsFootprint a := fun a ha h => by
    unfold HvsFootprint at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (dsimp only [StdRam.APP_BASE, Ram.B2_NEXT_H, Ram.RET0,
        StdRam.S0, StdRam.S1, StdRam.S2, StdRam.S3, StdRam.S4, StdRam.S5, StdRam.S6, StdRam.S7,
        StdRam.S8, StdRam.S9, StdRam.S15] at *; omega)
  have hSpNotHvs : ¬ HvsFootprint Ram.SP := by
    unfold HvsFootprint; decide
  obtain ⟨f7, sta7, hf7, hs7, hpc7, ⟨hNext, hClaimDig, _, hFr7⟩, hrun7⟩ :=
    exec_subB2HashValSlice_v7ClaimDigest64_with_bound (pc := pcs.hashValSlicePc) (retPc := pc + 21) (base := Hop3ProdRam.claimVals)
      (claims := claims) (by clear * - hpcOrd; omega) hSubs.hashValOrd
      (by unfold Hop3ProdRam.maxClaimVals at hLenLe; omega)
      (lt_ord_p2c (by unfold Hop3ProdRam.claimVals Hop3ProdRam.maxClaimVals at *; omega))
      (fun i _ => hNotHvs _ (by unfold Hop3ProdRam.claimVals StdRam.APP_BASE; omega))
      hSubs.cHashValSlice f6 sta6 hpc6
      ⟨hma6.1, by rw [hma6.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
       by rw [hma6.2, memWrite_ne (by decide), memWrite_same],
       by rw [hma6.2, memWrite_same],
       by rw [hma6.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)]; exact hhOrd,
       fun j hj => by rw [hApp6 _ (by unfold Hop3ProdRam.claimVals StdRam.APP_BASE; omega)]; exact hCv j hj⟩ hrun6
  obtain ⟨f8, sta8, hf8, hs8, hpc8, hq8, hrun8⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcLdRet f7 sta7 hpc7 trivial hrun7
  obtain ⟨f9, sta9, hf9, hs9, hpc9, hq9, hrun9⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcStT0 f8 sta8 hpc8 trivial hrun8
  have hm9 : sta9.mem = memWrite sta7.mem (Hop3ProdRam.t 0) (GoldilocksExt5.embed (sta7.mem Ram.RET0).c0) := by rw [hq9, hq8]
  have hDig9 : DigestLimbsAt sta9.mem Hop3ProdRam.pubClaimDig claimDig := fun w hw => by
    rw [hm9, memWrite_ne (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega),
        memWrite_ne (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega),
        hFr7 _ (hNotHvs _ (by unfold Hop3ProdRam.pubClaimDig StdRam.APP_BASE; omega)),
        hFr7 _ (hNotHvs _ (by unfold Hop3ProdRam.pubClaimDig StdRam.APP_BASE; omega)),
        hApp6 _ (by unfold Hop3ProdRam.pubClaimDig StdRam.APP_BASE; omega),
        hApp6 _ (by unfold Hop3ProdRam.pubClaimDig StdRam.APP_BASE; omega)]
    exact hDig w hw
  obtain ⟨f10, sta10, hf10, hs10, hpc10, ⟨hEqDig, hFr10⟩, hrun10⟩ :=
    exec_emitAssertB2EqLimbs (pc := pc + 29) (hAddr := Hop3ProdRam.t 0) (expBase := Hop3ProdRam.pubClaimDig)
      (failPc := pcs.failPc) (expected := claimDig)
      (lt_ord_p2c (by decide)) (by decide) (by decide) (lt_ord_p2c (by decide)) hSubs.failTrap hcEq
      f9 sta9 hpc9 hDig9 hrun9
  rw [hm9, memWrite_same] at hEqDig
  dsimp only [GoldilocksExt5.embed] at hEqDig
  have hCost : 26 * (b2NumFull (8 * (claims.toList.flatMap Array.toList).length) + 1) ≤ 832 := by
    clear * - hLenLe
    unfold Hop3ProdRam.maxClaimVals at hLenLe
    unfold b2NumFull
    split <;> omega
  exact ⟨f10, sta10,
    by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10; omega,
    by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10; omega,
    by clear * - hpc10; omega,
    ⟨by rw [hFr10 _ (by decide), hm9, memWrite_ne (by decide), hNext,
            hma6.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)]
        exact Nat.add_le_add_left hCost _,
     hClaimDig.symm.trans hEqDig,
     by rw [hFr10 _ (by decide), hm9, memWrite_ne (by decide), hFr7 _ hSpNotHvs,
            hma6.2, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)],
     fun a ⟨hApp, hneT0⟩ => by
       rw [hFr10 a (by unfold Ram.SCRATCH0 StdRam.APP_BASE at *; omega), hm9, memWrite_ne hneT0,
           hFr7 a (hNotHvs a hApp), hApp6 a hApp]⟩, hrun10⟩

/-- **Certified Phase 2 `v7ClaimDigest64` Authentication (`emitP2ClaimAuth`, `229` instrs):**
Hashes `CLAIM_VALS[0..total_claim_vals]` via `sub_b2_hash_val_slice` and asserts `== PUB_CLAIM_DIG`,
proving **`v7ClaimDigest64 claims = claimDig`** unconditionally! -/
theorem exec_emitP2ClaimAuth {pc : Nat} {pcs : Hop3Phase2SubPcs}
    {claims : Array (Array Goldilocks)} {claimDig : Digest64}
    (hpcOrd : pc + 229 < Goldilocks.order)
    (hLenLe : (claims.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitP2ClaimAuth pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 229)
      (fun st =>
        st.mem Hop3ProdRam.totalClaimVals = GoldilocksExt5.embed (Goldilocks.ofNat (claims.toList.flatMap Array.toList).length) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 26 * ((claims.toList.flatMap Array.toList).length / 16 + 2)) + 8 < Goldilocks.order ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig ∧
        (∀ j (hj : j < (claims.toList.flatMap Array.toList).length),
          (st.mem (Hop3ProdRam.claimVals + j)).c0 = (claims.toList.flatMap Array.toList)[j]'hj))
      (fun st0 st1 =>
        v7ClaimDigest64 claims = claimDig ∧
        st1.mem Ram.SP = st0.mem Ram.SP ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 0) st0.mem st1.mem) :=
  execLeadsP_conseq
    (exec_emitP2ClaimAuth_with_bound (claims := claims) (claimDig := claimDig)
      hpcOrd hLenLe hSubs hcode)
    (fun _ h => h) (fun _ _ _ post => post.2)

/-- Tight congruence for `Hop3Phase1MemInv` ignoring Phase 2's `{nShards, nMsgs, totalClaimVals, t[0..9], hdrActive..}`. -/
theorem hop3Phase1MemInv_congr_p2 {mem1 mem2 : Nat → GoldilocksExt5}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    (hAgree : MemAgreeOn (fun a =>
      Hop3ProdRam.prepCommit ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
      a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaimVals ∧
      ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) mem1 mem2)
    (hP1 : Hop3Phase1MemInv mem1 sys vkMeta) :
    Hop3Phase1MemInv mem2 sys vkMeta := by
  have hSub : ∀ a, Hop3ProdRam.prepCommit ≤ a → a < Hop3ProdRam.hdrActive →
      a ≠ Hop3ProdRam.nShards → a ≠ Hop3ProdRam.nMsgs → a ≠ Hop3ProdRam.totalClaimVals →
      ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) → mem2 a = mem1 a :=
    fun a h1 h2 h3 h4 h5 h6 => hAgree a ⟨h1, h2, h3, h4, h5, h6⟩
  have hHi : ∀ a, Hop3ProdRam.circMeta ≤ a → a < Hop3ProdRam.hdrActive → mem2 a = mem1 a := fun a h1 h2 =>
    hSub a (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.circMeta at *; omega) h2
      (by unfold Hop3ProdRam.circMeta Hop3ProdRam.nShards at *; omega)
      (by unfold Hop3ProdRam.circMeta Hop3ProdRam.nMsgs at *; omega)
      (by unfold Hop3ProdRam.circMeta Hop3ProdRam.totalClaimVals at *; omega)
      (fun ⟨_, h⟩ => by unfold Hop3ProdRam.circMeta Hop3ProdRam.tBase at *; omega)
  obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hFrest⟩ := hP1.fri_ok
  refine ⟨⟨
    by rw [hSub _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hF1,
    by rw [hSub _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hF2,
    by rw [hSub _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hF3,
    by rw [hSub _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hF4,
    by rw [hSub _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hF5,
    by rw [hSub _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hF6,
    by rw [hSub _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hF7,
    by rw [hSub _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hF8,
    hFrest⟩,
    hP1.maxLogDeg_eq, hP1.ncirc_pos, hP1.ncirc_le, hP1.prepIdx_size, hP1.lkpPref_size, hP1.userMax_size,
    by rw [hSub _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hP1.mem_nCirc,
    fun ci hci => ?_, ?_⟩
  · have hC := hP1.circuits_ok ci hci
    have hciLt : ci < Hop3ProdRam.maxCirc := by have := hP1.ncirc_le; omega
    have hCm : ∀ off, off < 16 → mem2 (Hop3ProdRam.circMeta + 16 * ci + off) = mem1 (Hop3ProdRam.circMeta + 16 * ci + off) :=
      fun off hoff => hHi _ (by omega) (by unfold Hop3ProdRam.circMeta Hop3ProdRam.hdrActive Hop3ProdRam.maxCirc at *; omega)
    have hNo : circNodeOff mem2 ci = circNodeOff mem1 ci := by unfold circNodeOff; rw [hCm _ (by decide)]
    have hZo : circZeroOff mem2 ci = circZeroOff mem1 ci := by unfold circZeroOff; rw [hCm _ (by decide)]
    have hLo : circLkpOff mem2 ci = circLkpOff mem1 ci := by unfold circLkpOff; rw [hCm _ (by decide)]
    refine ⟨by rw [hNo]; exact hC.nodeOff_bound, by rw [hZo]; exact hC.zeroOff_bound, by rw [hLo]; exact hC.lkpOff_bound,
      hC.mainW_pos, hC.mainW_le, hC.prepW_le, hC.maxDeg_lt, hC.gsize_pos, hC.gsize_le, hC.lkpPref_le,
      hC.userMax_lt, hC.s2w_eq, hC.s2w_le, hC.cc_eq, hC.qd_le_blowup, hC.qd_mul5_le, ?_,
      by rw [hCm _ (by decide)]; exact hC.cm_mainW,
      by rw [hCm _ (by decide)]; exact hC.cm_prepW,
      by rw [hCm _ (by decide)]; exact hC.cm_prepH,
      by rw [hCm _ (by decide)]; exact hC.cm_maxDeg,
      by rw [hCm _ (by decide)]; exact hC.cm_gsize,
      by rw [hNo, hCm _ (by decide)]; exact hC.cm_nodeOff,
      by rw [hCm _ (by decide)]; exact hC.cm_nodeLen,
      by rw [hCm _ (by decide)]; exact hC.cm_lkpPref,
      by rw [hZo, hCm _ (by decide)]; exact hC.cm_zeroOff,
      by rw [hCm _ (by decide)]; exact hC.cm_zeroLen,
      by rw [hLo, hCm _ (by decide)]; exact hC.cm_lkpOff,
      by rw [hCm _ (by decide)]; exact hC.cm_lkpLen,
      by rw [hCm _ (by decide)]; exact hC.cm_userMax,
      by rw [hCm _ (by decide)]; exact hC.cm_qd, ?_, ?_, ?_⟩
    · rcases hC.prep_spec with ⟨h1, h2, h3, h4, h5⟩ | ⟨pLH, ridx, h1, h2, h3, h4, h5, h6, h7, h8⟩
      · exact Or.inl ⟨h1, h2, h3, by rw [hCm _ (by decide)]; exact h4, by rw [hCm _ (by decide)]; exact h5⟩
      · exact Or.inr ⟨pLH, ridx, h1, h2, h3, h4, h5, h6, by rw [hCm _ (by decide)]; exact h7, by rw [hCm _ (by decide)]; exact h8⟩
    · intro i hi
      obtain ⟨deg, hN⟩ := hC.nodes_ok i hi
      refine ⟨deg, ?_⟩
      rw [hNo, hHi _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.nodeMeta; omega)
          (by have := hC.nodeOff_bound; unfold Hop3ProdRam.nodeMeta Hop3ProdRam.hdrActive Hop3ProdRam.maxNodes at *; omega)]
      unfold NodeCellOk at hN ⊢
      refine ⟨hN.1, hN.2.1, ?_⟩
      cases hnd : (sys.circuits[ci]'hci).graph.nodes[i]'hi with
      | const v =>
        rw [hnd] at hN; obtain ⟨hc0, ci0, hci0, h1, h3⟩ := hN.2.2
        exact ⟨hc0, ci0, hci0, h1, by
          rw [hHi _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.constPool; omega)
              (by unfold Hop3ProdRam.constPool Hop3ProdRam.hdrActive Hop3ProdRam.maxConsts at *; omega)]
          exact h3⟩
      | _ => rw [hnd] at hN; exact hN.2.2
    · intro i hi
      obtain ⟨h1, h2⟩ := hC.zeros_ok i hi
      exact ⟨h1, by rw [hZo, hHi _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.zeros; omega)
        (by have := hC.zeroOff_bound; unfold Hop3ProdRam.zeros Hop3ProdRam.hdrActive Hop3ProdRam.maxZeros at *; omega)]; exact h2⟩
    · intro j hj
      obtain ⟨argOff, ha1, ha2, ha3, ha4, ha5, ha6⟩ := hC.lookups_ok j hj
      refine ⟨argOff, ha1, ha2, ?_, ?_, ?_, fun k hk => ?_⟩
      · rw [hLo, hHi _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.lkpMeta; omega)
          (by have := hC.lkpOff_bound; unfold Hop3ProdRam.lkpMeta Hop3ProdRam.hdrActive Hop3ProdRam.maxLookups at *; omega)]; exact ha3
      · rw [hLo, hHi _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.lkpMeta; omega)
          (by have := hC.lkpOff_bound; unfold Hop3ProdRam.lkpMeta Hop3ProdRam.hdrActive Hop3ProdRam.maxLookups at *; omega)]; exact ha4
      · rw [hLo, hHi _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.lkpMeta; omega)
          (by have := hC.lkpOff_bound; unfold Hop3ProdRam.lkpMeta Hop3ProdRam.hdrActive Hop3ProdRam.maxLookups at *; omega)]; exact ha5
      · obtain ⟨hk1, hk2⟩ := ha6 k hk
        exact ⟨hk1, by rw [hHi _ (by unfold Hop3ProdRam.circMeta Hop3ProdRam.lkpArgs; omega)
          (by unfold Hop3ProdRam.lkpArgs Hop3ProdRam.hdrActive Hop3ProdRam.maxLkpArgs at *; omega)]; exact hk2⟩
  · have hPC := hP1.prepCommit_ok
    cases hpcOpt : sys.preprocessedCommit with
    | none =>
      rw [hpcOpt] at hPC
      exact ⟨by rw [hSub _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hPC.1, hPC.2⟩
    | some pc =>
      rw [hpcOpt] at hPC
      refine ⟨by rw [hSub _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hPC.1,
        fun w hw => ?_, hPC.2.2⟩
      rw [hSub _ (by omega) (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.hdrActive; omega)
          (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.nShards; omega)
          (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.nMsgs; omega)
          (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.totalClaimVals; omega)
          (fun ⟨h1, _⟩ => by unfold Hop3ProdRam.prepCommit Hop3ProdRam.tBase at *; omega),
          hSub _ (by omega) (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.hdrActive; omega)
          (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.nShards; omega)
          (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.nMsgs; omega)
          (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.totalClaimVals; omega)
          (fun ⟨h1, _⟩ => by unfold Hop3ProdRam.prepCommit Hop3ProdRam.tBase at *; omega)]
      exact hPC.2.1 w hw

/-- Helper: execute one complete shard iteration of `p2_sh_loop` (`pc + 49 → pc + 41`):
shard init, `p2_act_loop`, `stage1_commit` read, `p2_ld_loop`, `p2_cl_loop`, and `t[0]++ / jmp`.
Factored out of `exec_emitPhase2Claims` to keep proof contexts lean and fast. -/
private theorem exec_p2_one_shard {pc s sp ccur0 vcur0 : Nat} {pcs : Hop3Phase2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    (hpcOrd : pc + 599 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hsLt : s < 8)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hccLe : ccur0 ≤ Hop3ProdRam.maxClaims) (hvcLe : vcur0 ≤ Hop3ProdRam.maxClaimVals)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcShInit : CodeAt prog (pc + 49)
      (emitLoadAbs (Hop3ProdRam.t 0) ++ [insScaleR0 Hop3ProdRam.maxCirc 0] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++
       [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 4) ++ emitStoreR0Abs (Hop3ProdRam.t 5)))
    (hcAct : CodeAt prog (pc + 69) (emitP2ActLoop (pc + 69) pcs))
    (hcS1 : CodeAt prog (pc + 165)
      (emitLoadAbs (Hop3ProdRam.t 0) ++ [insScaleR0 16 Hop3ProdRam.hdrS1Com] ++
       emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.readDig16Pc]))
    (hcLd : CodeAt prog (pc + 175) (emitP2LdLoop (pc + 175) pcs))
    (hcCl : CodeAt prog (pc + 389) (emitP2ClLoop (pc + 389) pcs))
    (hcShInc : CodeAt prog (pc + 589)
      (emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ [insJmp (pc + 41)])) :
    ExecLeadsP prog pubIo memSize tape (pc + 49) (pc + 41)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat s) ∧
        st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat ccur0) ∧
        st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat vcur0) ∧
        Hop3Phase1MemInv st.mem sys vkMeta)
      (fun st0 st1 =>
        ∃ newHdr : ShardHeader Goldilocks Digest64,
          P2ActOk sys newHdr.active ∧
          P2LogDegsOk sys newHdr.active newHdr.logDegrees ∧
          ccur0 + newHdr.claims.size ≤ Hop3ProdRam.maxClaims ∧
          vcur0 + (newHdr.claims.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals ∧
          st1.mem (Hop3ProdRam.claimsOff + s) = GoldilocksExt5.embed (Goldilocks.ofNat ccur0) ∧
          st1.mem (Hop3ProdRam.claimsCnt + s) = GoldilocksExt5.embed (Goldilocks.ofNat newHdr.claims.size) ∧
          Hop3ClaimSlicesAt st1.mem ccur0 vcur0 newHdr.claims ∧
          DigestLimbsAt st1.mem (Hop3ProdRam.hdrS1Com + 16 * s) newHdr.stage1Commit ∧
          st1.mem (Hop3ProdRam.hdrNAct + s) = GoldilocksExt5.embed (Goldilocks.ofNat (activeIndices newHdr.active).length) ∧
          (∀ ci, ci < sys.circuits.size →
            st1.mem (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + ci) =
              GoldilocksExt5.embed (Goldilocks.ofNat (if newHdr.active.getD ci false then 1 else 0))) ∧
          (∀ pos (hp : pos < newHdr.logDegrees.size),
            st1.mem (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + pos) =
              GoldilocksExt5.embed (Goldilocks.ofNat (newHdr.logDegrees[pos]'hp))) ∧
          (∀ j (hj : j < (newHdr.claims.toList.flatMap Array.toList).length),
            st1.mem (Hop3ProdRam.claimVals + vcur0 + j) =
              GoldilocksExt5.embed ((newHdr.claims.toList.flatMap Array.toList)[j]'hj)) ∧
          st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          st1.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
          st1.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat (s + 1)) ∧
          st1.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (ccur0 + newHdr.claims.size)) ∧
          st1.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + (newHdr.claims.toList.flatMap Array.toList).length)) ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) ∧
            a ≠ Hop3ProdRam.hdrNAct + s ∧
            ¬ (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc ≤ a ∧ a < Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + sys.circuits.size) ∧
            ¬ (Hop3ProdRam.hdrS1Com + 16 * s ≤ a ∧ a < Hop3ProdRam.hdrS1Com + 16 * s + 16) ∧
            ¬ (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc ≤ a ∧ a < Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + (activeIndices newHdr.active).length) ∧
            a ≠ Hop3ProdRam.claimsOff + s ∧ a ≠ Hop3ProdRam.claimsCnt + s ∧
            ¬ (Hop3ProdRam.claimArgoff + ccur0 ≤ a ∧ a < Hop3ProdRam.claimArgoff + ccur0 + newHdr.claims.size) ∧
            ¬ (Hop3ProdRam.claimArglen + ccur0 ≤ a ∧ a < Hop3ProdRam.claimArglen + ccur0 + newHdr.claims.size) ∧
            ¬ (Hop3ProdRam.claimVals + vcur0 ≤ a ∧ a < Hop3ProdRam.claimVals + vcur0 + (newHdr.claims.toList.flatMap Array.toList).length))
            st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP0, hT00, hT10, hT20, hP10⟩ hrun0
  have ⟨si4, hcSISt5, lsi4⟩ := codeAt_peel_p2c hcShInit (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg]) (nx := 15) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨si3, hcSISt4, lsi3⟩ := codeAt_peel_p2c si4 lsi4 (nx := 10) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨si2, hcSIM0, lsi2⟩ := codeAt_peel_p2c si3 lsi3 (nx := 9) (ny := 1) rfl
  have ⟨si1, hcSISt3, lsi1⟩ := codeAt_peel_p2c si2 lsi2 (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcSILd0, hcSISc, _⟩ := codeAt_peel_p2c si1 lsi1 (nx := 3) (ny := 1) rfl
  have ⟨s1b, hcS1Jal, ls1b⟩ := codeAt_peel_p2c hcS1 (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg]) (nx := 9) (ny := 1) rfl
  have ⟨s1a, hcS1StA0, ls1a⟩ := codeAt_peel_p2c s1b ls1b (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcS1Ld0, hcS1Sc, _⟩ := codeAt_peel_p2c s1a ls1a (nx := 3) (ny := 1) rfl
  have ⟨in2, hcInJmp, lin2⟩ := codeAt_peel_p2c hcShInc (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg]) (nx := 9) (ny := 1) rfl
  have ⟨in1, hcInSt0, lin1⟩ := codeAt_peel_p2c in2 lin2 (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcInLd0, hcInAdd, _⟩ := codeAt_peel_p2c in1 lin1 (nx := 3) (ny := 1) rfl
  clear hcShInit hcS1 hcShInc si4 lsi4 si3 lsi3 si2 lsi2 si1 lsi1 s1b ls1b s1a ls1a in2 lin2 in1 lin1
  have hncLe : sys.circuits.size ≤ Hop3ProdRam.maxCirc := hP10.ncirc_le
  -- 1. Shard init (`pc + 49 .. pc + 69`):
  obtain ⟨fi0, sti0, hfi0, hsi0, hpci0, hqi0, hruni0⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcSILd0 fuel st0 hpc trivial hrun0
  obtain ⟨fi1, sti1, hfi1, hsi1, hpci1, hqi1, hruni1⟩ := exec_scaleR0 Hop3ProdRam.maxCirc 0 (codeAt_head hcSISc) fi0 sti0 hpci0 trivial hruni0
  obtain ⟨fi2, sti2, hfi2, hsi2, hpci2, hqi2, hruni2⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcSISt3 fi1 sti1 hpci1 trivial hruni1
  obtain ⟨fi3, sti3, hfi3, hsi3, hpci3, hqi3, hruni3⟩ := exec_moviNat 0 (codeAt_head hcSIM0) fi2 sti2 hpci2 trivial hruni2
  obtain ⟨fi4, sti4, hfi4, hsi4, hpci4, hqi4, hruni4⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcSISt4 fi3 sti3 hpci3 trivial hruni3
  obtain ⟨fi5, sti5, hfi5, hsi5, hpci5, hqi5, hruni5⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcSISt5 fi4 sti4 hpci4 trivial hruni4
  have hmi5 : sti5.mem = memWrite (memWrite (memWrite st0.mem
      (Hop3ProdRam.t 3) (GoldilocksExt5.embed (Goldilocks.ofNat (s * Hop3ProdRam.maxCirc))))
      (Hop3ProdRam.t 4) (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
      (Hop3ProdRam.t 5) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
    rw [hqi5, hqi4, hqi3, hqi2, hqi1, hqi0]
    simp [hT00, GoldilocksExt5.embed, gl_mul_ofNat_eq, gl_add_ofNat_eq, Nat.mul_comm]
  have hP1_i5 : Hop3Phase1MemInv sti5.mem sys vkMeta :=
    hop3Phase1MemInv_congr_p2 (fun a ⟨_, _, _, _, _, h6⟩ => by
      rw [hmi5, memWrite_ne (fun h => h6 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
          memWrite_ne (fun h => h6 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
          memWrite_ne (fun h => h6 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))]) hP10
  -- 2. `p2_act_loop` (`pc + 69 .. pc + 165`):
  obtain ⟨fa, stA, hfa, hsa, hpcA, ⟨act, hActOk, hNActA, hActMemA, hFrA⟩, hrunA⟩ :=
    exec_emitP2ActLoop (pc := pc + 69) (s := s) (pcs := pcs) (sys := sys) (vkMeta := vkMeta)
      (by clear * - hpcOrd; omega) hsLt hSubs hcAct fi5 sti5 hpci5
      ⟨by rw [hmi5, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hT00],
       by rw [hmi5, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
       by rw [hmi5, memWrite_ne (by decide), memWrite_same],
       by rw [hmi5, memWrite_same], hP1_i5⟩ hruni5
  -- 3. Read `stage1_commit` (`pc + 165 .. pc + 175`):
  have hT0A : stA.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat s) := by
    rw [hFrA _ ⟨by decide, by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrNAct; omega,
        by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega⟩,
        hmi5, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hT00]
  have hSPA : stA.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) := by
    rw [hFrA _ ⟨by decide, by decide, by decide, by decide, by unfold Ram.SP Hop3ProdRam.hdrNAct; omega,
        by unfold Ram.SP Hop3ProdRam.hdrActive; omega⟩,
        hmi5, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide), hSP0]
  obtain ⟨fs0, sts0, hfs0, hss0, hpcs0, hqs0, hruns0⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcS1Ld0 fa stA hpcA trivial hrunA
  obtain ⟨fs1, sts1, hfs1, hss1, hpcs1, hqs1, hruns1⟩ := exec_scaleR0 16 Hop3ProdRam.hdrS1Com (codeAt_head hcS1Sc) fs0 sts0 hpcs0 trivial hruns0
  obtain ⟨fs2, sts2, hfs2, hss2, hpcs2, hqs2, hruns2⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcS1StA0 fs1 sts1 hpcs1 trivial hruns1
  obtain ⟨fs3, sts3, hfs3, hss3, hpcs3, hqs3, hruns3⟩ :=
    exec_jal (pc := pc + 174) (target := pcs.readDig16Pc) (by clear * - hSubs; have := hSubs.readDigOrd; omega) (codeAt_head hcS1Jal) fs2 sts2 hpcs2 trivial hruns2
  have hms3 : sts3.r3 = Goldilocks.ofNat (pc + 175) ∧
      sts3.mem = memWrite stA.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat (Hop3ProdRam.hdrS1Com + 16 * s))) := by
    rw [hqs3, hqs2, hqs1, hqs0, hT0A]
    refine ⟨rfl, ?_⟩
    dsimp only [GoldilocksExt5.embed]
    rw [gl_mul_ofNat_eq, gl_add_ofNat_eq, Nat.add_comm (16 * s)]
  obtain ⟨fs4, stB, hfs4, hss4, hpcB, ⟨s1Com, hS1Dig, hSPB, hFrB⟩, hrunB⟩ :=
    exec_subH3ReadDigest16 (pc := pcs.readDig16Pc) (failPc := pcs.failPc) (retPc := pc + 175)
      (dst := Hop3ProdRam.hdrS1Com + 16 * s) hSubs.failTrap (by clear * - hpcOrd; omega) hSubs.readDigOrd
      (lt_ord_p2c (by unfold Hop3ProdRam.hdrS1Com; omega))
      ⟨by unfold Hop3ProdRam.hdrS1Com Ram.SP; omega, by unfold Hop3ProdRam.hdrS1Com Ram.STD_S6; omega,
       by unfold Hop3ProdRam.hdrS1Com Ram.STD_S7; omega,
       fun a ⟨_, h2⟩ => by unfold Hop3ProdRam.hdrS1Com Ram.CALL_STACK_BASE at *; omega⟩
      hSubs.cReadDig16 fs3 sts3 hpcs3
      ⟨hms3.1, by rw [hms3.2, memWrite_same]; rfl, sp, by rw [hms3.2, memWrite_ne (by decide), hSPA], hspLo, hspHi⟩ hruns3
  have hKeepB : ∀ a, StdRam.APP_BASE ≤ a → a ≠ Hop3ProdRam.t 3 → a ≠ Hop3ProdRam.t 4 → a ≠ Hop3ProdRam.t 5 →
      a ≠ Hop3ProdRam.t 6 → a ≠ Hop3ProdRam.t 7 → a ≠ Hop3ProdRam.hdrNAct + s →
      ¬ (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc ≤ a ∧ a < Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + sys.circuits.size) →
      ¬ (Hop3ProdRam.hdrS1Com + 16 * s ≤ a ∧ a < Hop3ProdRam.hdrS1Com + 16 * s + 16) →
      stB.mem a = st0.mem a := fun a hApp h3 h4 h5 h6 h7 hna hact hs1 => by
    rw [hFrB a ⟨by unfold Ram.SP StdRam.APP_BASE at *; omega, by unfold Ram.CALL_STACK_BASE StdRam.APP_BASE at *; omega,
          by unfold Ram.STD_S6 StdRam.APP_BASE at *; omega, by unfold Ram.STD_S7 StdRam.APP_BASE at *; omega, hs1⟩,
        hms3.2, memWrite_ne (by unfold Ram.ARG0 StdRam.APP_BASE at *; omega),
        hFrA a ⟨h4, h5, h6, h7, hna, hact⟩,
        hmi5, memWrite_ne h5, memWrite_ne h4, memWrite_ne h3]
  have hP1_B : Hop3Phase1MemInv stB.mem sys vkMeta :=
    hop3Phase1MemInv_congr_p2 (fun a ⟨h1, h2, _, _, _, h6⟩ =>
      hKeepB a (by unfold Hop3ProdRam.prepCommit StdRam.APP_BASE at *; omega)
        (fun h => h6 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
        (fun h => h6 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
        (fun h => h6 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
        (fun h => h6 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
        (fun h => h6 (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
        (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrNAct at *; omega)
        (by omega) (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrS1Com at *; omega)) hP10
  -- 4. `p2_ld_loop` (`pc + 175 .. pc + 389`):
  obtain ⟨fl, stC, hfl, hsl, hpcC, ⟨lds, hLdsOk, hSPC, hB2C, hLdMemC, hFrC⟩, hrunC⟩ :=
    exec_emitP2LdLoop (pc := pc + 175) (s := s) (sp := sp) (pcs := pcs) (sys := sys) (vkMeta := vkMeta) (active := act)
      (by clear * - hpcOrd; omega) hsLt hspLo hspHi hActOk.1 hSubs hcLd fs4 stB hpcB
      ⟨by rw [hSPB, hms3.2, memWrite_ne (by decide), hSPA],
       by rw [hFrB _ ⟨by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Ram.CALL_STACK_BASE; omega, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrS1Com; omega⟩,
              hms3.2, memWrite_ne (by decide),
              hFrA _ ⟨by decide, by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrNAct; omega,
                      by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega⟩,
              hmi5, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
       hP1_B,
       fun ci hci => by
         rw [hFrB _ ⟨by unfold Hop3ProdRam.hdrActive Ram.SP; omega,
              by unfold Hop3ProdRam.hdrActive Ram.CALL_STACK_BASE; omega,
              by unfold Hop3ProdRam.hdrActive Ram.STD_S6; omega,
              by unfold Hop3ProdRam.hdrActive Ram.STD_S7; omega,
              by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrS1Com Hop3ProdRam.maxCirc at *; omega⟩,
             hms3.2, memWrite_ne (by unfold Hop3ProdRam.hdrActive Ram.ARG0; omega), hActMemA ci hci]
         simp [Array.getD, hActOk.1, hci]⟩ hrunB
  -- 5. `p2_cl_loop` (`pc + 389 .. pc + 589`):
  obtain ⟨fc, stD, hfc, hsc, hpcD, ⟨cls, hClsLe, hCvLe, hT1D, hT2D, hSPD, hB2D, hOffD, hCntD, hCvMemD, hSlicesD, hFrD⟩, hrunD⟩ :=
    exec_emitP2ClLoop_with_slices (pc := pc + 389) (s := s) (ccur0 := ccur0) (vcur0 := vcur0) (pcs := pcs)
      (by clear * - hpcOrd; omega) hmemOrd hsLt hccLe hvcLe hSubs hcCl fl stC hpcC
      ⟨by rw [hFrC _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega⟩,
              hKeepB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrNAct; omega)
                (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega)
                (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrS1Com; omega), hT00],
       by rw [hFrC _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega⟩,
              hKeepB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrNAct; omega)
                (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega)
                (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrS1Com; omega), hT10],
       by rw [hFrC _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega⟩,
              hKeepB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrNAct; omega)
                (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega)
                (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrS1Com; omega), hT20]⟩ hrunC
  -- 6. Increment `t[0]` & jump back to `pc + 41`:
  have hT0D : stD.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat s) := by
    rw [hFrD _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsOff; omega,
        by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimsCnt; omega,
        by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega,
        by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega,
        by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega⟩,
        hFrC _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega⟩,
        hKeepB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrNAct; omega)
          (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive; omega)
          (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrS1Com; omega), hT00]
  obtain ⟨fn0, stn0, hfn0, hsn0, hpcn0, hqn0, hrunn0⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcInLd0 fc stD hpcD trivial hrunD
  obtain ⟨fn1, stn1, hfn1, hsn1, hpcn1, hqn1, hrunn1⟩ := exec_addi 1 (codeAt_head hcInAdd) fn0 stn0 hpcn0 trivial hrunn0
  obtain ⟨fn2, stn2, hfn2, hsn2, hpcn2, hqn2, hrunn2⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcInSt0 fn1 stn1 hpcn1 trivial hrunn1
  obtain ⟨fn3, stn3, hfn3, hsn3, hpcn3, hqn3, hrunn3⟩ :=
    exec_jmp (pc := pc + 598) (target := pc + 41) (by clear * - hpcOrd; omega) (codeAt_head hcInJmp) fn2 stn2 hpcn2 trivial hrunn2
  have hmn3 : stn3.mem = memWrite stD.mem (Hop3ProdRam.t 0) (GoldilocksExt5.embed (Goldilocks.ofNat (s + 1))) := by
    rw [hqn3, hqn2, hqn1, hqn0, hT0D]; simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
  have hB2_B : stB.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H := by
    rw [hFrB _ ⟨by decide, by unfold Ram.B2_NEXT_H Ram.CALL_STACK_BASE; omega, by decide, by decide,
        by unfold Ram.B2_NEXT_H Hop3ProdRam.hdrS1Com; omega⟩,
        hms3.2, memWrite_ne (by decide),
        hFrA _ ⟨by decide, by decide, by decide, by decide,
          by unfold Ram.B2_NEXT_H Hop3ProdRam.hdrNAct; omega,
          by unfold Ram.B2_NEXT_H Hop3ProdRam.hdrActive; omega⟩,
        hmi5, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide)]
  have hKeepCto3 : ∀ a, StdRam.APP_BASE ≤ a → ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) →
      a < Hop3ProdRam.claimsOff →
      ¬ (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc ≤ a ∧ a < Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + (activeIndices act).length) →
      stn3.mem a = stB.mem a := fun a hApp hNotT hLtCl hld => by
    rw [hmn3, memWrite_ne (fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
        hFrD a ⟨hApp,
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          by unfold Hop3ProdRam.claimsOff at *; omega,
          by unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimsCnt at *; omega,
          by unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimArgoff at *; omega,
          by unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimArglen at *; omega,
          by unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimVals at *; omega⟩,
        hFrC a ⟨hApp,
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega), hld⟩]
  have hSlices3 : Hop3ClaimSlicesAt stn3.mem ccur0 vcur0 cls :=
    hSlicesD.congr (fun a ha => by
      rw [hmn3,memWrite_ne (by
        clear * - ha
        unfold claimSliceRange Hop3ProdRam.claimArgoff Hop3ProdRam.claimArglen
          Hop3ProdRam.claimVals at ha
        unfold Hop3ProdRam.t Hop3ProdRam.tBase
        omega)])
  refine ⟨fn3, stn3,
    by clear * - hfi0 hfi1 hfi2 hfi3 hfi4 hfi5 hfa hfs0 hfs1 hfs2 hfs3 hfs4 hfl hfc hfn0 hfn1 hfn2 hfn3; omega,
    by clear * - hsi0 hsi1 hsi2 hsi3 hsi4 hsi5 hsa hss0 hss1 hss2 hss3 hss4 hsl hsc hsn0 hsn1 hsn2 hsn3; omega,
    hpcn3, ⟨⟨act, s1Com, lds, cls⟩, hActOk, hLdsOk, hClsLe, hCvLe,
      by rw [hmn3,memWrite_ne (by clear * -; unfold Hop3ProdRam.claimsOff Hop3ProdRam.t Hop3ProdRam.tBase; omega),hOffD],
      by rw [hmn3,memWrite_ne (by clear * -; unfold Hop3ProdRam.claimsCnt Hop3ProdRam.t Hop3ProdRam.tBase; omega),hCntD],
      hSlices3, ?_, ?_, ?_, ?_, ?_,
      by rw [hmn3, memWrite_ne (by decide), hSPD, hSPC],
      by rw [hmn3, memWrite_ne (by decide), hB2D, hB2C, hB2_B],
      by rw [hmn3, memWrite_same],
      by rw [hmn3, memWrite_ne (by decide), hT1D],
      by rw [hmn3, memWrite_ne (by decide), hT2D], ?_⟩, hrunn3⟩
  · intro w hw
    rw [hKeepCto3 _ (by clear * -; unfold StdRam.APP_BASE Hop3ProdRam.hdrS1Com; omega)
          (fun ⟨_, h⟩ => by clear * - h; unfold Hop3ProdRam.tBase Hop3ProdRam.hdrS1Com at *; omega)
          (by clear * - hsLt hw; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.claimsOff; omega)
          (by clear * - hsLt hw; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.hdrLogDeg; omega),
        hKeepCto3 _ (by clear * -; unfold StdRam.APP_BASE Hop3ProdRam.hdrS1Com; omega)
          (fun ⟨_, h⟩ => by clear * - h; unfold Hop3ProdRam.tBase Hop3ProdRam.hdrS1Com at *; omega)
          (by clear * - hsLt hw; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.claimsOff; omega)
          (by clear * - hsLt hw; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.hdrLogDeg; omega)]
    exact hS1Dig w hw
  · rw [hKeepCto3 _ (by clear * -; unfold StdRam.APP_BASE Hop3ProdRam.hdrNAct; omega)
          (fun ⟨_, h⟩ => by clear * - h; unfold Hop3ProdRam.tBase Hop3ProdRam.hdrNAct at *; omega)
          (by clear * - hsLt; unfold Hop3ProdRam.hdrNAct Hop3ProdRam.claimsOff; omega)
          (by clear * - hsLt; unfold Hop3ProdRam.hdrNAct Hop3ProdRam.hdrLogDeg; omega),
        hFrB _ ⟨by clear * -; unfold Ram.SP Hop3ProdRam.hdrNAct; omega,
          by clear * -; unfold Ram.CALL_STACK_BASE Hop3ProdRam.hdrNAct; omega,
          by clear * -; unfold Ram.STD_S6 Hop3ProdRam.hdrNAct; omega,
          by clear * -; unfold Ram.STD_S7 Hop3ProdRam.hdrNAct; omega,
          by clear * - hsLt; unfold Hop3ProdRam.hdrNAct Hop3ProdRam.hdrS1Com; omega⟩,
        hms3.2, memWrite_ne (by clear * -; unfold Ram.ARG0 Hop3ProdRam.hdrNAct; omega)]
    exact hNActA
  · intro ci hci
    rw [hKeepCto3 _ (by clear * -; unfold StdRam.APP_BASE Hop3ProdRam.hdrActive; omega)
          (fun ⟨_, h⟩ => by clear * - h; unfold Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega)
          (by clear * - hsLt hci hncLe; unfold Hop3ProdRam.hdrActive Hop3ProdRam.claimsOff Hop3ProdRam.maxCirc at *; omega)
          (by clear * - hsLt hci hncLe; unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrLogDeg Hop3ProdRam.maxCirc at *; omega),
        hFrB _ ⟨by clear * -; unfold Ram.SP Hop3ProdRam.hdrActive; omega,
          by clear * -; unfold Ram.CALL_STACK_BASE Hop3ProdRam.hdrActive; omega,
          by clear * -; unfold Ram.STD_S6 Hop3ProdRam.hdrActive; omega,
          by clear * -; unfold Ram.STD_S7 Hop3ProdRam.hdrActive; omega,
          by clear * - hsLt hci hncLe; unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrS1Com Hop3ProdRam.maxCirc at *; omega⟩,
        hms3.2, memWrite_ne (by clear * -; unfold Ram.ARG0 Hop3ProdRam.hdrActive; omega)]
    exact hActMemA ci hci
  · intro pos hp
    have hposLt : pos < Hop3ProdRam.maxCirc := by
      have hp' : pos < lds.size := hp
      have h1 : (activeIndices act).length ≤ act.size := by
        unfold activeIndices; exact (List.length_filter_le _ _).trans (by simp)
      have h2 : lds.size = (activeIndices act).length := hLdsOk.1
      have h3 : act.size = sys.circuits.size := hActOk.1
      clear * - hp' h1 h2 h3 hncLe; omega
    rw [hmn3, memWrite_ne (by clear * -; unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega),
        hFrD _ ⟨by clear * -; unfold StdRam.APP_BASE Hop3ProdRam.hdrLogDeg; omega,
          by clear * -; unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega,
          by clear * -; unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega,
          by clear * -; unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega,
          by clear * -; unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega,
          by clear * -; unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega,
          by clear * -; unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega,
          by clear * -; unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg; omega,
          by clear * - hsLt hposLt; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.claimsOff Hop3ProdRam.maxCirc at *; omega,
          by clear * - hsLt hposLt; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.claimsCnt Hop3ProdRam.maxCirc at *; omega,
          by clear * - hsLt hposLt; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.claimArgoff Hop3ProdRam.maxCirc at *; omega,
          by clear * - hsLt hposLt; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.claimArglen Hop3ProdRam.maxCirc at *; omega,
          by clear * - hsLt hposLt; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.claimVals Hop3ProdRam.maxCirc at *; omega⟩]
    exact hLdMemC pos hp
  · intro j hj
    rw [hmn3, memWrite_ne (by clear * -; unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega)]
    exact hCvMemD j hj
  · intro a ⟨hApp, hNotT, hna, hact, hs1, hld, hco, hcc, hao, hal, hcv⟩
    rw [hmn3, memWrite_ne (fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
        hFrD a ⟨hApp,
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          hco, hcc, hao, hal, hcv⟩,
        hFrC a ⟨hApp,
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega), hld⟩,
        hKeepB a hApp
          (fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
          (fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
          (fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
          (fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
          (fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega))
          hna hact hs1]

/-- Phase 2 retains the claim and message tables for the same preamble.
Both tables survive the digest check and are available to Phase 3. -/
theorem exec_emitPhase2Claims_with_tables {pc sp : Nat} {pcs : Hop3Phase2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {claimDig : Digest64}
    (hpcOrd : pc + 1013 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitPhase2Claims pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1013)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 1000) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun st0 st1 =>
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 832 ∧
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2ClaimsAt st1.mem pre.headers ∧
          Hop3Phase2MessagesAt st1.mem pre.messages ∧
          Hop3Phase2MemInv st1.mem sys pre ∧
          Hop3Phase1MemInv st1.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaimVals ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hhOrd, hP1, hClaimDig⟩ hrun0
  have hlen := emitPhase2Claims_length pc pcs
  unfold emitPhase2Claims at hcode hlen; dsimp only at hcode hlen
  have ⟨p9, hcAuth, l9⟩ := codeAt_peel_p2c hcode hlen (nx := 784) (ny := 229) (emitP2ClaimAuth_length _)
  have ⟨p8, hcMsg, l8⟩ := codeAt_peel_p2c p9 l9 (nx := 607) (ny := 177) (emitP2MsgLoop_length _ _)
  have ⟨p7, hcShDone, l7⟩ := codeAt_peel_p2c p8 l8 (nx := 599) (ny := 8) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg])
  have ⟨p6, hcShInc, l6⟩ := codeAt_peel_p2c p7 l7 (nx := 589) (ny := 10) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg])
  have ⟨p5, hcCl, l5⟩ := codeAt_peel_p2c p6 l6 (nx := 389) (ny := 200) (emitP2ClLoop_length _ _)
  have ⟨p4, hcLd, l4⟩ := codeAt_peel_p2c p5 l5 (nx := 175) (ny := 214) (emitP2LdLoop_length _ _)
  have ⟨p3, hcS1, l3⟩ := codeAt_peel_p2c p4 l4 (nx := 165) (ny := 10) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg])
  have ⟨p2, hcAct, l2⟩ := codeAt_peel_p2c p3 l3 (nx := 69) (ny := 96) (emitP2ActLoop_length _ _)
  have ⟨p1, hcShInit, l1⟩ := codeAt_peel_p2c p2 l2 (nx := 49) (ny := 20) (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg])
  have ⟨hcHdr, hcShGuard, _⟩ := codeAt_peel_p2c p1 l1 (nx := 41) (ny := 8) (by simp [emitLoadAbs, emitSetReg])
  clear hcode hlen p9 l9 p8 l8 p7 l7 p6 l6 p5 l5 p4 l4 p3 l3 p2 l2 p1 l1
  have hncLe : sys.circuits.size ≤ Hop3ProdRam.maxCirc := hP1.ncirc_le
  -- 1. Execute header (`pc .. pc + 41`): read `1 ≤ n_shards ≤ 8`, init `t[0]=t[1]=t[2]=0`:
  have ⟨h6, hcHSt2, lh6⟩ := codeAt_peel_p2c hcHdr (by simp [emitStoreR0Abs, emitStoreAbs, emitBeqImm, emitAssertLeImm, emitAssertLtImm, emitSetReg]) (nx := 36) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨h5, hcHSt1, lh5⟩ := codeAt_peel_p2c h6 lh6 (nx := 31) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨h4, hcHSt0, lh4⟩ := codeAt_peel_p2c h5 lh5 (nx := 26) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨h3, hcHM0, lh3⟩ := codeAt_peel_p2c h4 lh4 (nx := 25) (ny := 1) rfl
  have ⟨h2, hcHLe8, lh2⟩ := codeAt_peel_p2c h3 lh3 (nx := 10) (ny := 15) (emitAssertLeImm_length _ _ _)
  have ⟨h1, hcHBeq0, lh1⟩ := codeAt_peel_p2c h2 lh2 (nx := 6) (ny := 4) (emitBeqImm_len _ _)
  have ⟨hcHRd, hcHStNs, _⟩ := codeAt_peel_p2c h1 lh1 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  obtain ⟨fa0, sta0, hfa0, hsa0, hpca0, ⟨nsv, hqa0⟩, hruna0⟩ := exec_readWitScalar_ex (codeAt_head hcHRd) fuel st0 hpc trivial hrun0
  obtain ⟨fa1, sta1, hfa1, hsa1, hpca1, hqa1, hruna1⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcHStNs fa0 sta0 hpca0 trivial hruna0
  have hma1 : sta1.r0 = nsv ∧ sta1.mem = memWrite st0.mem Hop3ProdRam.nShards (GoldilocksExt5.embed nsv) := by rw [hqa1, hqa0]; exact ⟨rfl, rfl⟩
  obtain ⟨fa2, sta2, hfa2, hsa2, hruna2, hbrNs⟩ :=
    exec_emitBeqImm_split (pc := pc + 6) (val := 0) (target := pcs.failPc) hSubs.failTrap.lt_order hcHBeq0 hpca1 hruna1
  rcases hbrNs with ⟨_, hsta2⟩ | ⟨hNsNe0, hsta2⟩
  · exact absurd hruna2 (hSubs.failTrap.never_accepts (by rw [hsta2]))
  have hma2 : sta2.mem = sta1.mem := by rw [hsta2]
  obtain ⟨fa3, sta3, hfa3, hsa3, hpca3, ⟨hNsLe8', hFra3⟩, hruna3⟩ :=
    exec_emitAssertLeImm hSubs.failTrap hSubs.assertOrd (by clear * - hpcOrd; omega) (lt_ord_p2c (by decide)) (by decide) hSubs.cAssertU32Lt hcHLe8 fa2 sta2 (by rw [hsta2]) trivial hruna2
  set S := nsv.toNat
  have hSLe8 : S ≤ 8 := by rw [hma2, hma1.2, memWrite_same] at hNsLe8'; exact hNsLe8'
  have hSPos : 1 ≤ S := by
    by_contra h0
    have hEq0 : S = 0 := by omega
    rw [hma1.1] at hNsNe0
    exact hNsNe0 (by rw [← gl_ofNat_toNat nsv, show nsv.toNat = 0 from hEq0])
  obtain ⟨fa4, sta4, hfa4, hsa4, hpca4, hqa4, hruna4⟩ := exec_moviNat 0 (codeAt_head hcHM0) fa3 sta3 hpca3 trivial hruna3
  obtain ⟨fa5, sta5, hfa5, hsa5, hpca5, hqa5, hruna5⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcHSt0 fa4 sta4 hpca4 trivial hruna4
  obtain ⟨fa6, sta6, hfa6, hsa6, hpca6, hqa6, hruna6⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcHSt1 fa5 sta5 hpca5 trivial hruna5
  obtain ⟨fa7, sta7, hfa7, hsa7, hpca7, hqa7, hruna7⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcHSt2 fa6 sta6 hpca6 trivial hruna6
  have hma7 : sta7.mem = memWrite (memWrite (memWrite sta3.mem
      (Hop3ProdRam.t 0) (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
      (Hop3ProdRam.t 1) (GoldilocksExt5.embed (Goldilocks.ofNat 0)))
      (Hop3ProdRam.t 2) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by rw [hqa7, hqa6, hqa5, hqa4]
  have ⟨g2, hcGBeq, lg2⟩ := codeAt_peel_p2c hcShGuard (by simp [emitLoadAbs, emitSetReg]) (nx := 7) (ny := 1) rfl
  have ⟨g1, hcGLd0, lg1⟩ := codeAt_peel_p2c g2 lg2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcGLdNs, hcGMv2, _⟩ := codeAt_peel_p2c g1 lg1 (nx := 3) (ny := 1) rfl
  have ⟨hcSdLd2, hcSdStTot, _⟩ := codeAt_peel_p2c hcShDone (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg]) (nx := 3) (ny := 5) (emitStoreR0Abs_len _)
  clear hcHdr hcShGuard hcShDone h6 lh6 h5 lh5 h4 lh4 h3 lh3 h2 lh2 h1 lh1 g2 lg2 g1 lg1
  -- 2. Outer shard loop (`pc + 41 .. pc + 599`):
  let ShFrame : Nat → Prop := fun a =>
    StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
    a ≠ Hop3ProdRam.nShards ∧ ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)
  let ShInv : VmState → Prop := fun st =>
    ∃ (s : Nat) (hs : Array (ShardHeader Goldilocks Digest64)) (hsz : hs.size = s),
      s ≤ S ∧
      (flattenShardClaims hs).size ≤ Hop3ProdRam.maxClaims ∧
      ((flattenShardClaims hs).toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      st.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
      st.mem Hop3ProdRam.nShards = GoldilocksExt5.embed (Goldilocks.ofNat S) ∧
      st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat s) ∧
      st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (flattenShardClaims hs).size) ∧
      st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat ((flattenShardClaims hs).toList.flatMap Array.toList).length) ∧
      (∀ k (hk : k < s),
        let h := hs[k]'(hsz ▸ hk)
        P2ActOk sys h.active ∧ P2LogDegsOk sys h.active h.logDegrees ∧
        DigestLimbsAt st.mem (Hop3ProdRam.hdrS1Com + 16 * k) h.stage1Commit ∧
        st.mem (Hop3ProdRam.hdrNAct + k) = GoldilocksExt5.embed (Goldilocks.ofNat (activeIndices h.active).length) ∧
        (∀ ci, ci < sys.circuits.size →
          st.mem (Hop3ProdRam.hdrActive + k * Hop3ProdRam.maxCirc + ci) =
            GoldilocksExt5.embed (Goldilocks.ofNat (if h.active.getD ci false then 1 else 0))) ∧
        (∀ pos (hp : pos < h.logDegrees.size),
          st.mem (Hop3ProdRam.hdrLogDeg + k * Hop3ProdRam.maxCirc + pos) =
            GoldilocksExt5.embed (Goldilocks.ofNat (h.logDegrees[pos]'hp)))) ∧
      (∀ j (hj : j < ((flattenShardClaims hs).toList.flatMap Array.toList).length),
        st.mem (Hop3ProdRam.claimVals + j) = GoldilocksExt5.embed (((flattenShardClaims hs).toList.flatMap Array.toList)[j]'hj)) ∧
      Hop3ClaimRowsAt st.mem hs (flattenShardClaims hs).size
        ((flattenShardClaims hs).toList.flatMap Array.toList).length ∧
      MemAgreeOn ShFrame st0.mem st.mem
  let ShDone : VmState → Prop := fun st =>
    ∃ (hs : Array (ShardHeader Goldilocks Digest64)) (hsz : hs.size = S),
      ((flattenShardClaims hs).toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      st.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
      st.mem Hop3ProdRam.nShards = GoldilocksExt5.embed (Goldilocks.ofNat S) ∧
      st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat ((flattenShardClaims hs).toList.flatMap Array.toList).length) ∧
      (∀ k (hk : k < S),
        let h := hs[k]'(hsz ▸ hk)
        P2ActOk sys h.active ∧ P2LogDegsOk sys h.active h.logDegrees ∧
        DigestLimbsAt st.mem (Hop3ProdRam.hdrS1Com + 16 * k) h.stage1Commit ∧
        st.mem (Hop3ProdRam.hdrNAct + k) = GoldilocksExt5.embed (Goldilocks.ofNat (activeIndices h.active).length) ∧
        (∀ ci, ci < sys.circuits.size →
          st.mem (Hop3ProdRam.hdrActive + k * Hop3ProdRam.maxCirc + ci) =
            GoldilocksExt5.embed (Goldilocks.ofNat (if h.active.getD ci false then 1 else 0))) ∧
        (∀ pos (hp : pos < h.logDegrees.size),
          st.mem (Hop3ProdRam.hdrLogDeg + k * Hop3ProdRam.maxCirc + pos) =
            GoldilocksExt5.embed (Goldilocks.ofNat (h.logDegrees[pos]'hp)))) ∧
      (∀ j (hj : j < ((flattenShardClaims hs).toList.flatMap Array.toList).length),
        st.mem (Hop3ProdRam.claimVals + j) = GoldilocksExt5.embed (((flattenShardClaims hs).toList.flatMap Array.toList)[j]'hj)) ∧
      Hop3Phase2ClaimsAt st.mem hs ∧
      MemAgreeOn ShFrame st0.mem st.mem
  have hShStep : ∀ (f : Nat) (st : VmState), st.pc = pc + 41 → ShInv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = pc + 599 ∧ ShDone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = pc + 41 ∧ ShInv st' ∧
        (∀ sEnd, ShDone sEnd → ShDone sEnd) ∧ runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨s, hs, hsSz, hsLe, hcLe, hvLe, hSPL, hB2L, hNsL, hT0L, hT1L, hT2L, hShsL, hCvL, hRowsL, hFrL⟩ hrunL
    obtain ⟨fg0, stg0, hfg0, hsg0, hpcg0, hqg0, hrung0⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcGLdNs f st hpcL trivial hrunL
    obtain ⟨fg1, stg1, hfg1, hsg1, hpcg1, hqg1, hrung1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcGMv2) fg0 stg0 hpcg0 trivial hrung0
    obtain ⟨fg2, stg2, hfg2, hsg2, hpcg2, hqg2, hrung2⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcGLd0 fg1 stg1 hpcg1 trivial hrung1
    obtain ⟨fg3, stg3, hfg3, hsg3, hrung3, hbrG⟩ :=
      exec_beq_split (rs := 2) (target := pc + 599) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcGBeq) hpcg2 hrung2
    rcases hbrG with ⟨hEqS, hstg3⟩ | ⟨hNeS, hstg3⟩
    · rw [hqg2, hqg1, hqg0] at hEqS
      simp only [VmState.getReg, VmState.setReg, hNsL, hT0L, GoldilocksExt5.embed] at hEqS
      have hsEq : s = S := gl_ofNat_inj_of_lt (lt_ord_p2c (by omega)) (lt_ord_p2c (by omega)) hEqS
      subst hsEq
      have hmg3 : stg3.mem = st.mem := by simp only [hstg3, hqg2, hqg1, hqg0, VmState.setReg]
      exact Or.inl ⟨fg3, stg3, by clear * - hfg0 hfg1 hfg2 hfg3; omega, by clear * - hsg0 hsg1 hsg2 hsg3; omega,
        by rw [hstg3], ⟨hs, hsSz, hvLe, by rw [hmg3, hSPL], by rw [hmg3, hB2L], by rw [hmg3, hNsL], by rw [hmg3, hT2L],
          fun k hk => by rw [hmg3]; exact hShsL k hk, fun j hj => by rw [hmg3]; exact hCvL j hj,
          by rw [hmg3]; exact ⟨by omega,hcLe,hvLe,moveClaims hRowsL hcLe hvLe memAgreeOn_refl⟩,
          fun a ha => by rw [hmg3, hFrL a ha]⟩, hrung3⟩
    · rw [hqg2, hqg1, hqg0] at hNeS
      simp only [VmState.getReg, VmState.setReg, hNsL, hT0L, GoldilocksExt5.embed] at hNeS
      have hsLt : s < S := by
        by_contra hge
        have hEq : s = S := by omega
        exact hNeS (by rw [hEq])
      have hmg3 : stg3.mem = st.mem := by simp only [hstg3, hqg2, hqg1, hqg0, VmState.setReg]
      have hP1_g3 : Hop3Phase1MemInv stg3.mem sys vkMeta :=
        hop3Phase1MemInv_congr_p2 (fun a ⟨h1, h2, h3, _, _, h6⟩ => by
          rw [hmg3, hFrL a ⟨by unfold Hop3ProdRam.prepCommit StdRam.APP_BASE at *; omega, h2, h3, h6⟩]) hP1
      obtain ⟨fn3, stn3, hfn3, hsn3, hpcn3,
          ⟨newHdr, hActOk, hLdsOk, hClsLe, hCvLe, hOff3, hCnt3, hSlices3, hS1Dig, hNAct3, hAct3, hLd3, hCv3, hSP3, hB23, hT03, hT13, hT23, hFrOne⟩,
          hrunn3⟩ :=
        exec_p2_one_shard (pc := pc) (s := s) (sp := sp)
          (ccur0 := (flattenShardClaims hs).size)
          (vcur0 := ((flattenShardClaims hs).toList.flatMap Array.toList).length)
          (pcs := pcs) (sys := sys) (vkMeta := vkMeta)
          (by clear * - hpcOrd; omega) hmemOrd (by omega) hspLo hspHi hcLe hvLe hSubs
          hcShInit hcAct hcS1 hcLd hcCl hcShInc fg3 stg3 (by rw [hstg3])
          ⟨by rw [hmg3, hSPL], by rw [hmg3, hT0L], by rw [hmg3, hT1L], by rw [hmg3, hT2L], hP1_g3⟩ hrung3
      have hFlatSz : (flattenShardClaims (hs.push newHdr)).size = (flattenShardClaims hs).size + newHdr.claims.size := by
        rw [flattenShardClaims_push, Array.size_append]
      have hFlatValsLen : ((flattenShardClaims (hs.push newHdr)).toList.flatMap Array.toList).length =
          ((flattenShardClaims hs).toList.flatMap Array.toList).length + (newHdr.claims.toList.flatMap Array.toList).length := by
        rw [flattenShardClaims_flatMap_push, List.length_append]
      have hPushSz : (hs.push newHdr).size = s + 1 := by simp [hsSz]
      have hFrOneSt : ∀ a, StdRam.APP_BASE ≤ a → ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) →
          a ≠ Hop3ProdRam.hdrNAct + s →
          ¬ (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc ≤ a ∧ a < Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + sys.circuits.size) →
          ¬ (Hop3ProdRam.hdrS1Com + 16 * s ≤ a ∧ a < Hop3ProdRam.hdrS1Com + 16 * s + 16) →
          ¬ (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc ≤ a ∧ a < Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + (activeIndices newHdr.active).length) →
          a ≠ Hop3ProdRam.claimsOff + s → a ≠ Hop3ProdRam.claimsCnt + s →
          ¬ (Hop3ProdRam.claimArgoff + (flattenShardClaims hs).size ≤ a ∧ a < Hop3ProdRam.claimArgoff + (flattenShardClaims hs).size + newHdr.claims.size) →
          ¬ (Hop3ProdRam.claimArglen + (flattenShardClaims hs).size ≤ a ∧ a < Hop3ProdRam.claimArglen + (flattenShardClaims hs).size + newHdr.claims.size) →
          ¬ (Hop3ProdRam.claimVals + ((flattenShardClaims hs).toList.flatMap Array.toList).length ≤ a ∧
             a < Hop3ProdRam.claimVals + ((flattenShardClaims hs).toList.flatMap Array.toList).length + (newHdr.claims.toList.flatMap Array.toList).length) →
          stn3.mem a = st.mem a := fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => by
        rw [hFrOne a ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hmg3]
      have hKeepLtCl : ∀ a, StdRam.APP_BASE ≤ a → ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) →
          a < Hop3ProdRam.claimsOff →
          a ≠ Hop3ProdRam.hdrNAct + s →
          ¬ (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc ≤ a ∧ a < Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + sys.circuits.size) →
          ¬ (Hop3ProdRam.hdrS1Com + 16 * s ≤ a ∧ a < Hop3ProdRam.hdrS1Com + 16 * s + 16) →
          ¬ (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc ≤ a ∧ a < Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + (activeIndices newHdr.active).length) →
          stn3.mem a = st.mem a := fun a h1 h2 hlt h3 h4 h5 h6 =>
        hFrOneSt a h1 h2 h3 h4 h5 h6
          (by clear * - hlt; unfold Hop3ProdRam.claimsOff at *; omega)
          (by clear * - hlt; unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimsCnt at *; omega)
          (by clear * - hlt; unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimArgoff at *; omega)
          (by clear * - hlt; unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimArglen at *; omega)
          (by clear * - hlt; unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimVals at *; omega)
      have hRows3 : Hop3ClaimRowsAt stn3.mem (hs.push newHdr) (flattenShardClaims (hs.push newHdr)).size
          ((flattenShardClaims (hs.push newHdr)).toList.flatMap Array.toList).length := by
        rw [hFlatSz,hFlatValsLen]
        exact pushClaims (h := newHdr) hRowsL hsSz (hsLt.trans_le hSLe8) hncLe hActOk.1
          hClsLe hCvLe hOff3 hCnt3 hSlices3 hFrOneSt
      refine Or.inr ⟨fn3, stn3,
        by clear * - hfg0 hfg1 hfg2 hfg3 hfn3; omega,
        by clear * - hsg0 hsg1 hsg2 hsg3 hsn3; omega,
        hpcn3, ⟨s + 1, hs.push newHdr, hPushSz, by omega, by rw [hFlatSz]; exact hClsLe,
          by rw [hFlatValsLen]; exact hCvLe, hSP3, by rw [hB23, hmg3, hB2L],
          by rw [hKeepLtCl _ (by decide) (by decide) (by decide)
                 (by clear * -; unfold Hop3ProdRam.nShards Hop3ProdRam.hdrNAct; omega)
                 (by clear * -; unfold Hop3ProdRam.nShards Hop3ProdRam.hdrActive; omega)
                 (by clear * -; unfold Hop3ProdRam.nShards Hop3ProdRam.hdrS1Com; omega)
                 (by clear * -; unfold Hop3ProdRam.nShards Hop3ProdRam.hdrLogDeg; omega), hNsL],
          hT03, by rw [hFlatSz, hT13], by rw [hFlatValsLen, hT23], ?_, ?_, hRows3, ?_⟩, fun _ h => h, hrunn3⟩
      · intro k hk
        by_cases hks : k < s
        · have hGet : (hs.push newHdr)[k]'(hPushSz ▸ hk) = hs[k]'(hsSz ▸ hks) :=
            Array.getElem_push_lt (hsSz ▸ hks)
          obtain ⟨hAO, hLO, hS1O, hNAO, hActO, hLdO⟩ := hShsL k hks
          simp only [hGet]
          refine ⟨hAO, hLO, ?_, ?_, ?_, ?_⟩
          · intro w hw
            rw [hKeepLtCl _ (by clear * -; unfold StdRam.APP_BASE Hop3ProdRam.hdrS1Com; omega)
                  (fun ⟨_, h⟩ => by clear * - h; unfold Hop3ProdRam.tBase Hop3ProdRam.hdrS1Com at *; omega)
                  (by clear * - hsLt hSLe8 hks hw; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.claimsOff; omega)
                  (by clear * - hsLt hSLe8 hks hw; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.hdrNAct; omega)
                  (by clear * - hsLt hSLe8 hks hw hncLe; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.hdrActive Hop3ProdRam.maxCirc at *; omega)
                  (by clear * - hks hw; omega)
                  (by clear * - hsLt hSLe8 hks hw; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.hdrLogDeg; omega),
                hKeepLtCl _ (by clear * -; unfold StdRam.APP_BASE Hop3ProdRam.hdrS1Com; omega)
                  (fun ⟨_, h⟩ => by clear * - h; unfold Hop3ProdRam.tBase Hop3ProdRam.hdrS1Com at *; omega)
                  (by clear * - hsLt hSLe8 hks hw; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.claimsOff; omega)
                  (by clear * - hsLt hSLe8 hks hw; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.hdrNAct; omega)
                  (by clear * - hsLt hSLe8 hks hw hncLe; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.hdrActive Hop3ProdRam.maxCirc at *; omega)
                  (by clear * - hks hw; omega)
                  (by clear * - hsLt hSLe8 hks hw; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.hdrLogDeg; omega)]
            exact hS1O w hw
          · rw [hKeepLtCl _ (by clear * -; unfold StdRam.APP_BASE Hop3ProdRam.hdrNAct; omega)
                  (fun ⟨_, h⟩ => by clear * - h; unfold Hop3ProdRam.tBase Hop3ProdRam.hdrNAct at *; omega)
                  (by clear * - hsLt hSLe8 hks; unfold Hop3ProdRam.hdrNAct Hop3ProdRam.claimsOff; omega)
                  (by clear * - hks; omega)
                  (by clear * - hsLt hSLe8 hks hncLe; unfold Hop3ProdRam.hdrNAct Hop3ProdRam.hdrActive Hop3ProdRam.maxCirc at *; omega)
                  (by clear * - hsLt hSLe8 hks; unfold Hop3ProdRam.hdrNAct Hop3ProdRam.hdrS1Com; omega)
                  (by clear * - hsLt hSLe8 hks; unfold Hop3ProdRam.hdrNAct Hop3ProdRam.hdrLogDeg; omega)]
            exact hNAO
          · intro ci hci
            rw [hKeepLtCl _ (by clear * -; unfold StdRam.APP_BASE Hop3ProdRam.hdrActive; omega)
                  (fun ⟨_, h⟩ => by clear * - h; unfold Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega)
                  (by clear * - hsLt hSLe8 hks hci hncLe; unfold Hop3ProdRam.hdrActive Hop3ProdRam.claimsOff Hop3ProdRam.maxCirc at *; omega)
                  (by clear * - hsLt hSLe8 hks hci hncLe; unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrNAct Hop3ProdRam.maxCirc at *; omega)
                  (by clear * - hks hci hncLe; unfold Hop3ProdRam.maxCirc at *; omega)
                  (by clear * - hsLt hSLe8 hks hci hncLe; unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrS1Com Hop3ProdRam.maxCirc at *; omega)
                  (by clear * - hsLt hSLe8 hks hci hncLe; unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrLogDeg Hop3ProdRam.maxCirc at *; omega)]
            exact hActO ci hci
          · intro pos hp
            have hposLt : pos < Hop3ProdRam.maxCirc := by
              have h1 : (activeIndices (hs[k]'(hsSz ▸ hks)).active).length ≤ (hs[k]'(hsSz ▸ hks)).active.size := by
                unfold activeIndices; exact (List.length_filter_le _ _).trans (by simp)
              have h2 := hLO.1; have h3 := hAO.1; omega
            rw [hKeepLtCl _ (by clear * -; unfold StdRam.APP_BASE Hop3ProdRam.hdrLogDeg; omega)
                  (fun ⟨_, h⟩ => by clear * - h; unfold Hop3ProdRam.tBase Hop3ProdRam.hdrLogDeg at *; omega)
                  (by clear * - hsLt hSLe8 hks hposLt; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.claimsOff Hop3ProdRam.maxCirc at *; omega)
                  (by clear * - hsLt hSLe8 hks hposLt; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.hdrNAct; omega)
                  (by clear * - hsLt hSLe8 hks hposLt hncLe; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.hdrActive Hop3ProdRam.maxCirc at *; omega)
                  (by clear * - hsLt hSLe8 hks hposLt; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.hdrS1Com; omega)
                  (by clear * - hks hposLt; unfold Hop3ProdRam.maxCirc at *; omega)]
            exact hLdO pos hp
        · have hkEq : k = s := by omega
          subst hkEq
          have hGet : (hs.push newHdr)[k]'(hPushSz ▸ hk) = newHdr := by
            have h1 := Array.getElem_push_eq (xs := hs) (x := newHdr)
            simpa only [hsSz] using h1
          simp only [hGet]
          exact ⟨hActOk, hLdsOk, hS1Dig, hNAct3, hAct3, hLd3⟩
      · intro j hj
        by_cases hjlt : j < ((flattenShardClaims hs).toList.flatMap Array.toList).length
        · have hElem : ((flattenShardClaims (hs.push newHdr)).toList.flatMap Array.toList)[j]'hj =
              ((flattenShardClaims hs).toList.flatMap Array.toList)[j]'hjlt := by
            simp only [flattenShardClaims_flatMap_push]; exact List.getElem_append_left hjlt
          rw [hElem, hFrOneSt _ (by clear * -; unfold StdRam.APP_BASE Hop3ProdRam.claimVals; omega)
                (fun ⟨_, h⟩ => by clear * - h; unfold Hop3ProdRam.tBase Hop3ProdRam.claimVals at *; omega)
                (by clear * - hsLt hSLe8; unfold Hop3ProdRam.hdrNAct Hop3ProdRam.claimVals; omega)
                (by clear * - hsLt hSLe8 hncLe; unfold Hop3ProdRam.hdrActive Hop3ProdRam.claimVals Hop3ProdRam.maxCirc at *; omega)
                (by clear * - hsLt hSLe8; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.claimVals; omega)
                (by clear * - hsLt hSLe8 hActOk hncLe; have h1 : (activeIndices newHdr.active).length ≤ newHdr.active.size := by unfold activeIndices; exact (List.length_filter_le _ _).trans (by simp)
                    have h2 := hActOk.1; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.claimVals Hop3ProdRam.maxCirc at *; omega)
                (by clear * - hsLt hSLe8; unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimVals; omega)
                (by clear * - hsLt hSLe8; unfold Hop3ProdRam.claimsCnt Hop3ProdRam.claimVals; omega)
                (by clear * - hClsLe; unfold Hop3ProdRam.claimArgoff Hop3ProdRam.claimVals Hop3ProdRam.maxClaims at *; omega)
                (by clear * - hClsLe; unfold Hop3ProdRam.claimArglen Hop3ProdRam.claimVals Hop3ProdRam.maxClaims at *; omega)
                (by clear * - hjlt; omega)]
          exact hCvL j hjlt
        · have hj2 : j - ((flattenShardClaims hs).toList.flatMap Array.toList).length < (newHdr.claims.toList.flatMap Array.toList).length := by
            rw [hFlatValsLen] at hj; omega
          have hElem : ((flattenShardClaims (hs.push newHdr)).toList.flatMap Array.toList)[j]'hj =
              (newHdr.claims.toList.flatMap Array.toList)[j - ((flattenShardClaims hs).toList.flatMap Array.toList).length]'hj2 := by
            simp only [flattenShardClaims_flatMap_push]; rw [List.getElem_append_right (by omega)]
          rw [hElem, show Hop3ProdRam.claimVals + j = Hop3ProdRam.claimVals + ((flattenShardClaims hs).toList.flatMap Array.toList).length +
            (j - ((flattenShardClaims hs).toList.flatMap Array.toList).length) by omega]
          exact hCv3 (j - ((flattenShardClaims hs).toList.flatMap Array.toList).length) hj2
      · intro a ⟨hApp, hLtH, hNeNs, hNotT⟩
        rw [hKeepLtCl a hApp hNotT (by clear * - hLtH; unfold Hop3ProdRam.hdrActive Hop3ProdRam.claimsOff at *; omega)
              (by clear * - hLtH; unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrNAct at *; omega)
              (by clear * - hLtH; omega)
              (by clear * - hLtH; unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrS1Com at *; omega)
              (by clear * - hLtH; unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrLogDeg at *; omega),
            hFrL a ⟨hApp, hLtH, hNeNs, hNotT⟩]
  have hShInv0 : ShInv sta7 :=
    ⟨0, #[], rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      by rw [hma7, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide),
             hFra3 _ ⟨by decide, by decide⟩, hma2, hma1.2, memWrite_ne (by decide), hSP],
      by rw [hma7, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide),
             hFra3 _ ⟨by decide, by decide⟩, hma2, hma1.2, memWrite_ne (by decide)],
      by rw [hma7, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_ne (by decide),
             hFra3 _ ⟨by decide, by decide⟩, hma2, hma1.2, memWrite_same, gl_ofNat_toNat],
      by rw [hma7, memWrite_ne (by decide), memWrite_ne (by decide), memWrite_same],
      by rw [hma7, memWrite_ne (by decide), memWrite_same]; rfl,
      by rw [hma7, memWrite_same]; rfl,
      fun _ hk => by omega, fun _ hj => by simp [flattenShardClaims] at hj,
      fun _ hj => by simp at hj,
      fun a ⟨hApp, _, hNeNs, hNotT⟩ => by
        rw [hma7, memWrite_ne (fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
            memWrite_ne (fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
            memWrite_ne (fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
            hFra3 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
            hma2, hma1.2, memWrite_ne hNeNs]⟩
  obtain ⟨fSh, stSh, hfSh, hsSh, hpcSh, ⟨hs, hsSz, hvLe, hSPSh, hB2Sh, hNsSh, hT2Sh, hShsSh, hCvSh, hClaimsSh, hFrSh⟩, hrunSh⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc + 41) (pcExit := pc + 599) ShInv (fun _ s => ShDone s) hShStep fa7 sta7 hpca7 hShInv0 hruna7
  -- 3. Store `total_claim_vals` (`pc + 599 .. pc + 607`):
  obtain ⟨fsd0, stsd0, hfsd0, hssd0, hpcsd0, hqsd0, hrunsd0⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcSdLd2 fSh stSh hpcSh trivial hrunSh
  obtain ⟨fsd1, stsd1, hfsd1, hssd1, hpcsd1, hqsd1, hrunsd1⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcSdStTot fsd0 stsd0 hpcsd0 trivial hrunsd0
  have hmsd1 : stsd1.mem = memWrite stSh.mem Hop3ProdRam.totalClaimVals
      (GoldilocksExt5.embed (Goldilocks.ofNat ((flattenShardClaims hs).toList.flatMap Array.toList).length)) := by
    rw [hqsd1, hqsd0, hT2Sh]; rfl
  -- 4. `p2_msg_loop` (`pc + 607 .. pc + 784`):
  obtain ⟨fM, stM, hfM, hsM, hpcM, ⟨msgs, hTablesM, hMsgsLe, hNmM, hSPM, hB2M, hFrM⟩, hrunM⟩ :=
    exec_emitP2MsgLoop_with_messages (pc := pc + 607) (pcs := pcs) (by clear * - hpcOrd; omega) hmemOrd hSubs hcMsg fsd1 stsd1 hpcsd1 trivial hrunsd1
  -- 5. `p2_claim_auth` (`pc + 784 .. pc + 1013`):
  have hB2M' : stM.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H := by
    rw [hB2M, hmsd1, memWrite_ne (by decide), hB2Sh]
  have hTotM : stM.mem Hop3ProdRam.totalClaimVals =
      GoldilocksExt5.embed (Goldilocks.ofNat ((flattenShardClaims hs).toList.flatMap Array.toList).length) := by
    rw [hFrM _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, hmsd1, memWrite_same]
  have hDigM : DigestLimbsAt stM.mem Hop3ProdRam.pubClaimDig claimDig := fun w hw => by
    rw [hFrM _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.pubClaimDig; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.msgArgoff; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.nMsgs; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩,
        hFrM _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.pubClaimDig; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.msgArgoff; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.nMsgs; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega⟩,
        hmsd1, memWrite_ne (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.totalClaimVals; omega),
        memWrite_ne (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.totalClaimVals; omega),
        hFrSh _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.pubClaimDig; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.hdrActive; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.nShards; omega,
          fun ⟨h1, _⟩ => by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.tBase at *; omega⟩,
        hFrSh _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.pubClaimDig; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.hdrActive; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.nShards; omega,
          fun ⟨h1, _⟩ => by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.tBase at *; omega⟩]
    exact hClaimDig w hw
  have hCvM : ∀ j (hj : j < ((flattenShardClaims hs).toList.flatMap Array.toList).length),
      (stM.mem (Hop3ProdRam.claimVals + j)).c0 = ((flattenShardClaims hs).toList.flatMap Array.toList)[j]'hj := fun j hj => by
    have hCvLtMsg : Hop3ProdRam.claimVals + Hop3ProdRam.maxClaimVals ≤ Hop3ProdRam.msgArgoff := by decide
    have hAppCv : StdRam.APP_BASE ≤ Hop3ProdRam.claimVals := by decide
    have hNmLtCv : Hop3ProdRam.nMsgs < Hop3ProdRam.claimVals := by decide
    have hTBaseLtCv : Hop3ProdRam.tBase + 10 ≤ Hop3ProdRam.claimVals := by decide
    have hTotLtCv : Hop3ProdRam.totalClaimVals < Hop3ProdRam.claimVals := by decide
    rw [hFrM _ ⟨by clear * - hAppCv; omega, by clear * - hj hvLe hCvLtMsg; omega,
          by clear * - hNmLtCv; omega,
          by clear * - hTBaseLtCv; unfold Hop3ProdRam.t; omega,
          by clear * - hTBaseLtCv; unfold Hop3ProdRam.t; omega,
          by clear * - hTBaseLtCv; unfold Hop3ProdRam.t; omega,
          by clear * - hTBaseLtCv; unfold Hop3ProdRam.t; omega,
          by clear * - hTBaseLtCv; unfold Hop3ProdRam.t; omega⟩,
        hmsd1, memWrite_ne (by clear * - hTotLtCv; omega), hCvSh j hj]
    rfl
  obtain ⟨fE, stE, hfE, hsE, hpcE, ⟨hNextE, hClaimEq, hSPE, hFrE⟩, hrunE⟩ :=
    exec_emitP2ClaimAuth_with_bound (pc := pc + 784) (pcs := pcs) (claims := flattenShardClaims hs) (claimDig := claimDig)
      (by clear * - hpcOrd; omega) hvLe hSubs hcAuth fM stM hpcM
      ⟨hTotM, by rw [hB2M']; unfold Hop3ProdRam.maxClaimVals at hvLe; clear * - hhOrd hvLe; omega, hDigM, hCvM⟩ hrunM
  let pre : BatchPreamble Goldilocks Digest64 := ⟨hs, msgs⟩
  have hFixedOk : Admissible.fixedActiveOk sys pre = true :=
    fixedActiveOk_of_shards sys pre (fun s hsLt => (hShsSh s (by simpa [pre, hsSz] using hsLt)).1)
  have hAgreeP2 : MemAgreeOn (fun a =>
      StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
      a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaimVals ∧
      ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) st0.mem stE.mem := by
    intro a ⟨hApp, hLtH, hNeNs, hNeNm, hNeTot, hNotT⟩
    rw [hFrE a ⟨hApp, fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)⟩,
        hFrM a ⟨hApp, by unfold Hop3ProdRam.hdrActive Hop3ProdRam.msgArgoff at *; omega, hNeNm,
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)⟩,
        hmsd1, memWrite_ne hNeTot, hFrSh a ⟨hApp, hLtH, hNeNs, hNotT⟩]
  have hP1E : Hop3Phase1MemInv stE.mem sys vkMeta :=
    hop3Phase1MemInv_congr_p2 (fun a ⟨h1, h2, h3, h4, h5, h6⟩ =>
      hAgreeP2 a ⟨by unfold Hop3ProdRam.prepCommit StdRam.APP_BASE at *; omega, h2, h3, h4, h5, h6⟩) hP1
  have hKeepHdrE : ∀ a, Hop3ProdRam.hdrActive ≤ a → a < Hop3ProdRam.msgArgoff → stE.mem a = stSh.mem a := fun a h1 h2 => by
    rw [hFrE a ⟨by unfold StdRam.APP_BASE Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega⟩,
        hFrM a ⟨by unfold StdRam.APP_BASE Hop3ProdRam.hdrActive at *; omega, h2,
          by unfold Hop3ProdRam.nMsgs Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega⟩,
        hmsd1, memWrite_ne (by unfold Hop3ProdRam.totalClaimVals Hop3ProdRam.hdrActive at *; omega)]
  have hClaimsE : Hop3Phase2ClaimsAt stE.mem pre.headers := by
    apply hClaimsSh.congr
    intro a ha
    have above : Hop3ProdRam.claimsOff ≤ a := ha.1
    unfold Hop3ProdRam.claimsOff at above
    rw [hFrE _ (by clear * - above; unfold StdRam.APP_BASE Hop3ProdRam.t Hop3ProdRam.tBase; omega),
        hFrM _ (by
          clear * - above ha
          unfold StdRam.APP_BASE Hop3ProdRam.nMsgs Hop3ProdRam.t Hop3ProdRam.tBase
          omega),
        hmsd1,memWrite_ne (by clear * - above; unfold Hop3ProdRam.totalClaimVals; omega)]
  have hTablesE : Hop3Phase2MessagesAt stE.mem pre.messages :=
    hTablesM.congr (fun a ha => hFrE _ (by
      clear * - ha
      unfold Hop3ProdRam.msgArgoff at ha
      unfold StdRam.APP_BASE Hop3ProdRam.t Hop3ProdRam.tBase
      omega))
  have hP2E : Hop3Phase2MemInv stE.mem sys pre := by
    refine ⟨by simpa [pre, hsSz] using hSPos, by simpa [pre, hsSz] using hSLe8, hFixedOk,
      by rw [hFrE _ ⟨by decide, by decide⟩, hFrM _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
             hmsd1, memWrite_ne (by decide), hNsSh, ← hsSz],
      by rw [hFrE _ ⟨by decide, by decide⟩, hNmM], hMsgsLe, hvLe,
      by rw [hFrE _ ⟨by decide, by decide⟩, hTotM], ?_, ?_⟩
    · intro s hsLt
      have hsS : s < S := by simpa [pre, hsSz] using hsLt
      obtain ⟨hAO, hLO, hS1O, hNAO, hActO, hLdO⟩ := hShsSh s hsS
      have hS1Lo : Hop3ProdRam.hdrActive ≤ Hop3ProdRam.hdrS1Com := by decide
      have hS1Hi : Hop3ProdRam.hdrS1Com + 128 < Hop3ProdRam.msgArgoff := by decide
      have hNALo : Hop3ProdRam.hdrActive ≤ Hop3ProdRam.hdrNAct := by decide
      have hNAHi : Hop3ProdRam.hdrNAct + 8 < Hop3ProdRam.msgArgoff := by decide
      have hActHi : Hop3ProdRam.hdrActive + 8 * Hop3ProdRam.maxCirc ≤ Hop3ProdRam.msgArgoff := by decide
      have hLdLo : Hop3ProdRam.hdrActive ≤ Hop3ProdRam.hdrLogDeg := by decide
      have hLdHi : Hop3ProdRam.hdrLogDeg + 8 * Hop3ProdRam.maxCirc ≤ Hop3ProdRam.msgArgoff := by decide
      refine ⟨hAO, hLO, fun w hw => ?_, ?_, fun ci hci => ?_, fun pos hp => ?_⟩
      · rw [hKeepHdrE _ (by clear * - hS1Lo; omega) (by clear * - hsS hSLe8 hw hS1Hi; omega),
            hKeepHdrE _ (by clear * - hS1Lo; omega) (by clear * - hsS hSLe8 hw hS1Hi; omega)]
        exact hS1O w hw
      · rw [hKeepHdrE _ (by clear * - hNALo; omega) (by clear * - hsS hSLe8 hNAHi; omega)]
        exact hNAO
      · rw [hKeepHdrE _ (by clear * -; omega) (by clear * - hsS hSLe8 hci hncLe hActHi; unfold Hop3ProdRam.maxCirc at *; omega)]
        exact hActO ci hci
      · have hposLt : pos < Hop3ProdRam.maxCirc := by
          have hp' : pos < (hs[s]'(hsSz ▸ hsS)).logDegrees.size := hp
          have h1 : (activeIndices (hs[s]'(hsSz ▸ hsS)).active).length ≤ (hs[s]'(hsSz ▸ hsS)).active.size := by
            unfold activeIndices; exact (List.length_filter_le _ _).trans (by simp)
          have h2 : (hs[s]'(hsSz ▸ hsS)).logDegrees.size = (activeIndices (hs[s]'(hsSz ▸ hsS)).active).length := hLO.1
          have h3 : (hs[s]'(hsSz ▸ hsS)).active.size = sys.circuits.size := hAO.1
          clear * - hp' h1 h2 h3 hncLe; omega
        rw [hKeepHdrE _ (by clear * - hLdLo; omega) (by clear * - hsS hSLe8 hposLt hLdHi; unfold Hop3ProdRam.maxCirc at *; omega)]
        exact hLdO pos hp
    · intro j hj
      rw [hFrE _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.claimVals; omega,
            by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega⟩]
      exact hCvM j hj
  exact ⟨fE, stE,
    by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6 hfa7 hfSh hfsd0 hfsd1 hfM hfE; omega,
    by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsa6 hsa7 hsSh hssd0 hssd1 hsM hsE; omega,
    by clear * - hpcE; omega,
    ⟨by rw [hB2M'] at hNextE; exact hNextE, pre, hClaimsE, hTablesE, hP2E, hP1E, hFixedOk, hClaimEq,
     by rw [hSPE, hSPM, hmsd1, memWrite_ne (by decide), hSPSh], hAgreeP2⟩, hrunE⟩

/-- Phase 2 retains the complete message tables for the very same preamble
as the shard and claim proofs, including through the final claim hash. -/
theorem exec_emitPhase2Claims_with_messages {pc sp : Nat} {pcs : Hop3Phase2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {claimDig : Digest64}
    (hpcOrd : pc + 1013 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitPhase2Claims pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1013)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 1000) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun st0 st1 =>
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 832 ∧
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2MessagesAt st1.mem pre.messages ∧
          Hop3Phase2MemInv st1.mem sys pre ∧
          Hop3Phase1MemInv st1.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaimVals ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) st0.mem st1.mem) :=
  execLeadsP_conseq
    (exec_emitPhase2Claims_with_tables (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig)
      hpcOrd hmemOrd hspLo hspHi hSubs hcode)
    (fun _ h => h) (fun _ _ _ post => by
      obtain ⟨next, pre, _, rest⟩ := post
      exact ⟨next, pre, rest⟩)

/-- Phase 2 preserves the entire preamble and claim authentication
postcondition and advances the next handle by at most 832. The original
1000-handle precondition leaves room for the following initializer. -/
theorem exec_emitPhase2Claims_with_bound {pc sp : Nat} {pcs : Hop3Phase2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {claimDig : Digest64}
    (hpcOrd : pc + 1013 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitPhase2Claims pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1013)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 1000) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun st0 st1 =>
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 832 ∧
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2MemInv st1.mem sys pre ∧
          Hop3Phase1MemInv st1.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaimVals ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) st0.mem st1.mem) :=
  execLeadsP_conseq
    (exec_emitPhase2Claims_with_messages (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig)
      hpcOrd hmemOrd hspLo hspHi hSubs hcode)
    (fun _ h => h) (fun _ _ _ post => by
      obtain ⟨next, pre, _, rest⟩ := post
      exact ⟨next, pre, rest⟩)

/-- **Certified Complete Phase 2 (`exec_emitPhase2Claims`, `1013` instrs, `4841..5854`):**
From `Hop3Phase1MemInv st0.mem sys vkMeta` and `DigestLimbsAt st0.mem pubClaimDig claimDig`,
ANY accepting execution constructs a concrete `pre : BatchPreamble Goldilocks Digest64` satisfying:
1. **`1 ≤ pre.headers.size ≤ 8`** and **`Admissible.fixedActiveOk sys pre = true`**,
2. All 4 P0/P1 degree/quotient/preprocessed-height bounds on every active circuit of every shard,
3. **`v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig`**,
4. **`Hop3Phase1MemInv st1.mem sys vkMeta`** and **`Hop3Phase2MemInv st1.mem sys pre`** (ready for Phase 3!),
   while preserving `v7VkDig` and `pubInnerVk`! -/
theorem exec_emitPhase2Claims {pc sp : Nat} {pcs : Hop3Phase2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {claimDig : Digest64}
    (hpcOrd : pc + 1013 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 1 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitPhase2Claims pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1013)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 1000) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun st0 st1 =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2MemInv st1.mem sys pre ∧
          Hop3Phase1MemInv st1.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaimVals ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) st0.mem st1.mem) :=
  execLeadsP_conseq
    (exec_emitPhase2Claims_with_bound (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig)
      hpcOrd hmemOrd hspLo hspHi hSubs hcode)
    (fun _ h => h) (fun _ _ _ post => post.2)

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2ClaimsAt.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hop3Phase2ClaimsAt.congr

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_emitPhase2Claims_with_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_emitPhase2Claims_with_tables

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MessagesAt.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hop3Phase2MessagesAt.congr

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_emitP2MsgLoop_with_messages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_emitP2MsgLoop_with_messages

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_emitP2MsgLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_emitP2MsgLoop

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_emitPhase2Claims_with_messages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_emitPhase2Claims_with_messages

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_emitP2ClaimAuth_with_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_emitP2ClaimAuth_with_bound

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_emitP2ClaimAuth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_emitP2ClaimAuth

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_emitPhase2Claims_with_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_emitPhase2Claims_with_bound

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_emitPhase2Claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_emitPhase2Claims

end Phase2ClaimProofs

end Cryptix.CertiWHIR.Exec.Hop3Rom
