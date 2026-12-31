import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase2Shards

/-!
# `Hop 3` Phase 2 Full `BatchPreamble` Decode & Framed `v7ClaimDigest64` Auth (`Phase2Claims`)

Certifies the complete Phase 2 (`1113` instrs, `4841..5954`, `whir-prover/src/hop3_v7_aggr_air.rs`)
of `PROG_VERIFY_BATCH_V7`:

1. `emitP2MsgLoop` (`177` instrs, `5448..5625`): reads `n_msgs ≤ 64` and `messages[0..n_msgs]` into
   `MSG_ARGOFF`/`MSG_ARGLEN`/`MSG_MULT`/`MSG_VALS` (ruling out mod-`p` wraparound via OOB trap).
2. `emitP2ClaimAuth` (`329` instrs, `5625..5954`): streams framed canonical bincode
   `Wire.encodeClaims (flattenShardClaims pre.headers)` (`u64le(total_claims) || concat_i (u64le(len_i) || vals_i)`)
   under `DOM_V7_CLAIM = 25` (`"ix/v7/claim/dig\0"`) via `sub_b2_init` / `sub_b2_push_val` /
   `sub_b2_finalize` and asserts `== PUB_CLAIM_DIG` via `emit_assert_b2_eq_limbs`, proving
   **`v7ClaimDigest64 (pre.headers.foldl (fun acc h => acc ++ h.claims) #[]) = claimDig`**!
3. `exec_emitPhase2Claims` (`1113` instrs, `4841..5954`): composes the shard loop (`1 ≤ S ≤ 8`,
   `Admissible.fixedActiveOk sys pre = true`, `stage1_commit`, all 4 P0/P1 log-degree &
   preprocessed-height bounds, framed `claims` in `CLAIM_ARGOFF`/`CLAIM_ARGLEN`/`CLAIM_VALS`),
   `p2_sh_done` (`total_claims` stored at cell `2684`), `emitP2MsgLoop`, and `emitP2ClaimAuth`,
   while preserving `Hop3Phase1MemInv` and `v7VkDig`!

The stored offsets and row lengths also determine all Phase 3 slices.
The handle allowance counts one word for the total, one per row,
one per value, and one finalization.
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
  totalClaims_le : (flattenShardClaims pre.headers).size ≤ Hop3ProdRam.maxClaims
  totalClaimVals_le : ((flattenShardClaims pre.headers).toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals
  mem_totalClaims : mem Hop3ProdRam.totalClaims =
    GoldilocksExt5.embed (Goldilocks.ofNat (flattenShardClaims pre.headers).size)
  claimArgoff_ok : ∀ i (_hi : i < (flattenShardClaims pre.headers).size),
    mem (Hop3ProdRam.claimArgoff + i) =
      GoldilocksExt5.embed (Goldilocks.ofNat (claimValOffset (flattenShardClaims pre.headers) i))
  claimArglen_ok : ∀ i (hi : i < (flattenShardClaims pre.headers).size),
    mem (Hop3ProdRam.claimArglen + i) =
      GoldilocksExt5.embed (Goldilocks.ofNat ((flattenShardClaims pre.headers)[i]'hi).size)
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

/-- Transport the preamble through memory updates that leave the three
scalar controls and the header and claim tables untouched. The scalar
at address 2684 is the total number of claims. -/
theorem Hop3Phase2MemInv.congr {m m' : Nat → GoldilocksExt5}
    {sys : System Goldilocks Digest64} {pre : BatchPreamble Goldilocks Digest64}
    (p : Hop3Phase2MemInv m sys pre)
    (keep : ∀ a, (a = Hop3ProdRam.nShards ∨ a = Hop3ProdRam.nMsgs ∨
      a = Hop3ProdRam.totalClaims ∨ Hop3ProdRam.hdrActive ≤ a) → m' a = m a) :
    Hop3Phase2MemInv m' sys pre := by
  have table (a : Nat) (ha : Hop3ProdRam.hdrActive ≤ a) : m' a = m a :=
    keep _ (.inr (.inr (.inr ha)))
  refine ⟨p.shards_pos,p.shards_le,p.fixedActive_ok,
    (keep _ (.inl rfl)).trans p.mem_nShards,(keep _ (.inr (.inl rfl))).trans p.mem_nMsgs,
    p.msgs_le,p.totalClaims_le,p.totalClaimVals_le,
    (keep _ (.inr (.inr (.inl rfl)))).trans p.mem_totalClaims,?_,?_,?_,?_⟩
  · intro i hi
    exact (table _ (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.claimArgoff; omega)).trans
      (p.claimArgoff_ok i hi)
  · intro i hi
    exact (table _ (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.claimArglen; omega)).trans
      (p.claimArglen_ok i hi)
  · intro s hs
    obtain ⟨act,logs,commit,count,flags,degrees⟩ := p.shards_ok s hs
    refine ⟨act,logs,?_,?_,?_,?_⟩
    · intro w hw
      rw [table _ (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrS1Com; omega),
        table _ (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrS1Com; omega)]
      exact commit w hw
    · exact (table _ (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrNAct; omega)).trans count
    · intro ci hci
      exact (table _ (by omega)).trans (flags ci hci)
    · intro pos hp
      exact (table _ (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.hdrLogDeg; omega)).trans
        (degrees pos hp)
  · intro j hj
    rw [table _ (by unfold Hop3ProdRam.hdrActive Hop3ProdRam.claimVals; omega)]
    exact p.claimVals_ok j hj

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

/-! ### Exact framed Phase 2 emitters (`emitP2MsgLoop`, `emitP2ClaimAuth`, `emitPhase2Claims`) -/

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

private theorem emitLoadIdx_len_p2c (base idx : Nat) :
    (emitLoadIdx base idx).length = 6 := by
  simp only [emitLoadIdx, List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]

/-- Exact Phase 2 framed `v7ClaimDigest64` hash & assert (`329` instrs, `5625..5954`,
`hop3_v7_aggr_air.rs:3375-3422`): streams canonical bincode
`u64le(total_claims) || concat_i (u64le(claim_arglen[i]) || concat_j u64le(claim_vals[off_i + j]))`
under `DOM_V7_CLAIM = 25` via `sub_b2_init` / `sub_b2_push_val` / `sub_b2_finalize` and asserts
equality with `PUB_CLAIM_DIG`. -/
def emitP2ClaimAuth (pc : Nat) (pcs : Hop3Phase2SubPcs) : List VmInstr :=
  let chLoopPc  := pc + 22
  let chvLoopPc := pc + 67
  let chvDonePc := pc + 110
  let chDonePc  := pc + 120
  -- Init `DOM_V7_CLAIM = 25` (`7`), push `total_claims` (`9`), `t[0] := 0` (`6`):
  ([insMoviNat 25] ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.b2.initPc]) ++
  emitB2PushValAddr Hop3ProdRam.totalClaims pcs.b2.pushValPc ++
  ([insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 0)) ++
  -- `p2_ch_loop` (`45` = `8 + 37`):
  (emitLoadAbs Hop3ProdRam.totalClaims ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 0) ++ [insBeq 2 chDonePc]) ++
  (emitLoadIdx Hop3ProdRam.claimArglen (Hop3ProdRam.t 0) ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
   emitB2PushValAddr (Hop3ProdRam.t 1) pcs.b2.pushValPc ++
   emitLoadIdx Hop3ProdRam.claimArgoff (Hop3ProdRam.t 0) ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
   [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 3)) ++
  -- `p2_chv_loop` (`43` = `8 + 35`):
  (emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insBeq 2 chvDonePc]) ++
  (emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddR 2] ++
   emitStoreR0Abs (Hop3ProdRam.t 4) ++
   emitLoadIdx Hop3ProdRam.claimVals (Hop3ProdRam.t 4) ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.b2.pushValPc] ++
   emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++ [insJmp chvLoopPc]) ++
  -- `p2_chv_done` (`10`):
  (emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ [insJmp chLoopPc]) ++
  -- `p2_ch_done` (`9 + 200 = 209`):
  ([insJal pcs.b2.finPc] ++ emitLoadAbs Ram.RET0 ++ emitStoreR0Abs (Hop3ProdRam.t 0)) ++
  emitAssertB2EqLimbs (Hop3ProdRam.t 0) Hop3ProdRam.pubClaimDig pcs.failPc

theorem emitP2ClaimAuth_length (pc : Nat) (pcs : Hop3Phase2SubPcs) :
    (emitP2ClaimAuth pc pcs).length = 329 := by
  simp only [emitP2ClaimAuth, List.length_append, List.length_cons, List.length_nil,
    emitLoadAbs_len, emitStoreR0Abs_len, emitLoadIdx_len_p2c,
    emitB2PushValAddr_length, emitAssertB2EqLimbs_len_p2c]

/-- Exact full Phase 2 (`1113` instrs, `4841..5954`, `hop3_v7_aggr_air.rs:3132-3422`). -/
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
  -- `p2_sh_done` (`8`, at `pc + 599`): store `total_claims` (`t[1]`) into cell `2684`!
  (emitLoadAbs (Hop3ProdRam.t 1) ++ emitStoreR0Abs Hop3ProdRam.totalClaims) ++
  -- `p2_msg_loop` (`177`, at `pc + 607`):
  emitP2MsgLoop (pc + 607) pcs ++
  -- Framed claim digest auth (`329`, at `pc + 784`):
  emitP2ClaimAuth (pc + 784) pcs

theorem emitPhase2Claims_length (pc : Nat) (pcs : Hop3Phase2SubPcs) :
    (emitPhase2Claims pc pcs).length = 1113 := by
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

private theorem encU64_len_p2c (n : Nat) : (Wire.encU64 n).length = 8 := rfl
private theorem encFelt_len_p2c (a : Goldilocks) : (Wire.encFelt a).length = 8 := rfl

private theorem encFelt_ofNat_p2c {n : Nat} (hn : n < Goldilocks.order) :
    Wire.encFelt (Goldilocks.ofNat n) = Wire.encU64 n := by
  unfold Wire.encFelt
  change Wire.encU64 (Goldilocks.ofNat n).toNat = _
  rw [gl_toNat_ofNat_of_lt hn]

private theorem not_b2StreamFootprint_of_app {a : Nat} (ha : StdRam.APP_BASE ≤ a) :
    ¬ B2StreamFootprint a :=
  fun h => absurd (b2PushFootprint_lt_appBase (sp := 0) (Or.inl (Or.inl (Or.inl h)))) (by omega)

private theorem not_b2PushWordFootprint_of_app {sp a : Nat} (ha : StdRam.APP_BASE ≤ a) :
    ¬ B2PushWordFootprint sp a :=
  fun h => absurd (b2PushFootprint_lt_appBase (Or.inl h)) (by omega)

private theorem flatMap_encFelt_length (xs : List Goldilocks) :
    (xs.flatMap Wire.encFelt).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.length_append, encFelt_len_p2c, ih]; omega

private def claimRowBytes (row : Array Goldilocks) : List UInt8 :=
  Wire.encU64 row.size ++ row.toList.flatMap Wire.encFelt

private theorem claimRowBytes_length (row : Array Goldilocks) :
    (claimRowBytes row).length = 8 + 8 * row.size := by
  unfold claimRowBytes
  rw [List.length_append, encU64_len_p2c, flatMap_encFelt_length, Array.length_toList]

private theorem claimValOffset_succ {claims : Array (Array Goldilocks)} {i : Nat}
    (hi : i < claims.size) :
    claimValOffset claims (i + 1) = claimValOffset claims i + (claims[i]'hi).size := by
  unfold claimValOffset
  have htk : claims.toList.take (i + 1) = claims.toList.take i ++ [claims[i]'hi] := by
    rw [List.take_succ_eq_append_getElem (by rw [Array.length_toList]; exact hi)]; rfl
  simp only [htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, Array.length_toList]

private theorem claimRowsPref_length (claims : Array (Array Goldilocks)) (i : Nat)
    (hi : i ≤ claims.size) :
    ((claims.toList.take i).flatMap claimRowBytes).length =
      8 * (i + claimValOffset claims i) := by
  induction i with
  | zero => simp [claimValOffset]
  | succ i ih =>
    have hilt : i < claims.size := by omega
    have htk : claims.toList.take (i + 1) = claims.toList.take i ++ [claims[i]'hilt] := by
      rw [List.take_succ_eq_append_getElem (by rw [Array.length_toList]; exact hilt)]; rfl
    rw [htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append, ih (by omega), claimRowBytes_length, claimValOffset_succ hilt]
    omega

/-- Helper: inner claim-row value loop `p2_chv_loop` (`43` instrs, `vPc .. vPc + 43`):
streams `row.toList.flatMap Wire.encFelt` into `B2StreamInv` under `DOM_V7_CLAIM = 25`. -/
private theorem exec_p2_chv_loop {vPc sp clOff : Nat} {b2 : Hop3B2SubPcs}
    {row : Array Goldilocks} {baseBytes : List UInt8}
    (hpcOrd : vPc + 43 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hBound : clOff + row.size ≤ Hop3ProdRam.maxClaimVals)
    (hLen : baseBytes.length + 8 * row.size < 2 ^ 32)
    (hB2 : Hop3B2SubsCode prog b2)
    (hcGuard : CodeAt prog vPc
      (emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insBeq 2 (vPc + 43)]))
    (hcBody : CodeAt prog (vPc + 8)
      (emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddR 2] ++
       emitStoreR0Abs (Hop3ProdRam.t 4) ++
       emitLoadIdx Hop3ProdRam.claimVals (Hop3ProdRam.t 4) ++ emitStoreR0Abs Ram.ARG0 ++ [insJal b2.pushValPc] ++
       emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++ [insJmp vPc])) :
    ExecLeadsS prog pubIo memSize tape vPc (vPc + 43)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat row.size) ∧
        st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat clOff) ∧
        st.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        (∀ j (hj : j < row.size), (st.mem (Hop3ProdRam.claimVals + clOff + j)).c0 = row[j]'hj) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208 * row.size) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem 25 baseBytes)
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 * row.size ∧
        B2StreamInv tape st1.mem 25 (baseBytes ++ row.toList.flatMap Wire.encFelt) ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4) st0.mem st1.mem) := by
  intro fuel st0 hpc0 ⟨hSP0, hT10, hT20, hT30, hRow0, hhOrd, hInv0⟩ hrun0
  have ⟨g2, hcGBeq, lg2⟩ := codeAt_peel_p2c hcGuard (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]) (nx := 7) (ny := 1) rfl
  have ⟨g1, hcGLd3, lg1⟩ := codeAt_peel_p2c g2 lg2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcGLd1, hcGMv2, _⟩ := codeAt_peel_p2c g1 lg1 (nx := 3) (ny := 1) rfl
  have ⟨b10, hcBJmp, lb10⟩ := codeAt_peel_p2c hcBody (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitLoadIdx_len_p2c]) (nx := 34) (ny := 1) rfl
  have ⟨b9, hcBSt3, lb9⟩ := codeAt_peel_p2c b10 lb10 (nx := 29) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨b8, hcBAdd3, lb8⟩ := codeAt_peel_p2c b9 lb9 (nx := 28) (ny := 1) rfl
  have ⟨b7, hcBLd3b, lb7⟩ := codeAt_peel_p2c b8 lb8 (nx := 25) (ny := 3) (emitLoadAbs_len _)
  have ⟨b6, hcBJal, lb6⟩ := codeAt_peel_p2c b7 lb7 (nx := 24) (ny := 1) rfl
  have ⟨b5, hcBStA0, lb5⟩ := codeAt_peel_p2c b6 lb6 (nx := 19) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨b4, hcBLdCv, lb4⟩ := codeAt_peel_p2c b5 lb5 (nx := 13) (ny := 6) (emitLoadIdx_len_p2c _ _)
  have ⟨b3, hcBSt4, lb3⟩ := codeAt_peel_p2c b4 lb4 (nx := 8) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨b2p, hcBAdd, lb2p⟩ := codeAt_peel_p2c b3 lb3 (nx := 7) (ny := 1) rfl
  have ⟨b1, hcBLd3a, lb1⟩ := codeAt_peel_p2c b2p lb2p (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcBLd2, hcBMv2, _⟩ := codeAt_peel_p2c b1 lb1 (nx := 3) (ny := 1) rfl
  clear hcGuard hcBody g2 lg2 g1 lg1 b10 lb10 b9 lb9 b8 lb8 b7 lb7 b6 lb6 b5 lb5 b4 lb4 b3 lb3 b2p lb2p b1 lb1
  let VFrame : Nat → Prop := fun a => StdRam.APP_BASE ≤ a ∧ a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4
  let VInv : VmState → Prop := fun st =>
    ∃ k : Nat, k ≤ row.size ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      st.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat k) ∧
      (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 * k ∧
      B2StreamInv tape st.mem 25 (baseBytes ++ (row.toList.take k).flatMap Wire.encFelt) ∧
      MemAgreeOn VFrame st0.mem st.mem
  let VDone : VmState → Prop := fun st =>
    st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
    (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 * row.size ∧
    B2StreamInv tape st.mem 25 (baseBytes ++ row.toList.flatMap Wire.encFelt) ∧
    MemAgreeOn VFrame st0.mem st.mem
  have hStep : ∀ (f : Nat) (st : VmState), st.pc = vPc → VInv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = vPc + 43 ∧ VDone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = vPc ∧ VInv st' ∧
        (∀ sEnd, VDone sEnd → VDone sEnd) ∧ runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨k, hkLe, hSPL, hT3L, hB2L, hInvL, hFrL⟩ hrunL
    have hT1L : st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat row.size) := by
      rw [hFrL _ ⟨by decide, by decide, by decide⟩, hT10]
    have hT2L : st.mem (Hop3ProdRam.t 2) = GoldilocksExt5.embed (Goldilocks.ofNat clOff) := by
      rw [hFrL _ ⟨by decide, by decide, by decide⟩, hT20]
    obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcGLd1 f st hpcL trivial hrunL
    obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hruna1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcGMv2) f0 sta0 hpc0 trivial hruna0
    obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcGLd3 f1 sta1 hpc1 trivial hruna1
    obtain ⟨f3, sta3, hf3, hs3, hruna3, hbr⟩ :=
      exec_beq_split (rs := 2) (target := vPc + 43) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcGBeq) hpc2 hruna2
    rcases hbr with ⟨hEq, hsta3⟩ | ⟨hNe, hsta3⟩
    · rw [hq2, hq1, hq0] at hEq
      simp only [VmState.getReg, VmState.setReg, hT1L, hT3L, GoldilocksExt5.embed] at hEq
      have hkEq : k = row.size := gl_ofNat_inj_of_lt
        (lt_ord_p2c (by unfold Hop3ProdRam.maxClaimVals at *; omega))
        (lt_ord_p2c (by unfold Hop3ProdRam.maxClaimVals at *; omega)) hEq
      subst hkEq
      have hm3 : sta3.mem = st.mem := by simp only [hsta3, hq2, hq1, hq0, VmState.setReg]
      have htkAll : row.toList.take row.size = row.toList := List.take_of_length_le (by rw [Array.length_toList])
      rw [htkAll] at hInvL
      exact Or.inl ⟨f3, sta3, by clear * - hf0 hf1 hf2 hf3; omega, by clear * - hs0 hs1 hs2 hs3; omega,
        by rw [hsta3], ⟨by rw [hm3, hSPL], by rw [hm3]; exact hB2L, by rw [hm3]; exact hInvL,
          fun a ha => by rw [hm3, hFrL a ha]⟩, hruna3⟩
    · rw [hq2, hq1, hq0] at hNe
      simp only [VmState.getReg, VmState.setReg, hT1L, hT3L, GoldilocksExt5.embed] at hNe
      have hkLt : k < row.size := by
        by_contra hge
        have hEq : k = row.size := by omega
        exact hNe (by rw [hEq])
      have hm3 : sta3.mem = st.mem := by simp only [hsta3, hq2, hq1, hq0, VmState.setReg]
      obtain ⟨f4, sta4, hf4, hs4, hpc4, hq4, hruna4⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcBLd2 f3 sta3 (by rw [hsta3]) trivial hruna3
      obtain ⟨f5, sta5, hf5, hs5, hpc5, hq5, hruna5⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcBMv2) f4 sta4 hpc4 trivial hruna4
      obtain ⟨f6, sta6, hf6, hs6, hpc6, hq6, hruna6⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcBLd3a f5 sta5 hpc5 trivial hruna5
      obtain ⟨f7, sta7, hf7, hs7, hpc7, hq7, hruna7⟩ := exec_addR 2 (by decide) (codeAt_head hcBAdd) f6 sta6 hpc6 trivial hruna6
      obtain ⟨f8, sta8, hf8, hs8, hpc8, hq8, hruna8⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcBSt4 f7 sta7 hpc7 trivial hruna7
      have hm8 : sta8.mem = memWrite st.mem (Hop3ProdRam.t 4) (GoldilocksExt5.embed (Goldilocks.ofNat (clOff + k))) := by
        rw [hq8, hq7, hq6, hq5, hq4, hm3]
        simp only [VmState.setReg, VmState.getReg, hT2L, hT3L, GoldilocksExt5.embed, gl_add_ofNat_eq, Nat.add_comm k clOff]
      have hT4_8 : (sta8.mem (Hop3ProdRam.t 4)).c0.toNat = clOff + k := by
        rw [hm8, memWrite_same]; exact gl_toNat_ofNat_of_lt (lt_ord_p2c (by unfold Hop3ProdRam.maxClaimVals at *; omega))
      obtain ⟨f9, sta9, hf9, hs9, hpc9, ⟨_, _, hr0_9, hm9, _, _⟩, hruna9⟩ :=
        exec_emitLoadIdx (lt_ord_p2c (by decide)) hcBLdCv f8 sta8 hpc8
          (by show (sta8.mem (Hop3ProdRam.t 4)).c0.toNat + Hop3ProdRam.claimVals < Goldilocks.order
              rw [hT4_8]; exact lt_ord_p2c (by unfold Hop3ProdRam.claimVals Hop3ProdRam.maxClaimVals at *; omega)) hruna8
      obtain ⟨f10, sta10, hf10, hs10, hpc10, hq10, hruna10⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcBStA0 f9 sta9 hpc9 trivial hruna9
      obtain ⟨f11, sta11, hf11, hs11, hpc11, hq11, hruna11⟩ :=
        exec_jal (pc := vPc + 32) (target := b2.pushValPc) (by clear * - hB2; have := hB2.pushValOrd; omega)
          (codeAt_head hcBJal) f10 sta10 hpc10 trivial hruna10
      have hCvVal : (sta8.mem ((sta8.mem (Hop3ProdRam.t 4)).c0.toNat + Hop3ProdRam.claimVals)).c0 = row[k]'hkLt := by
        rw [hT4_8, show clOff + k + Hop3ProdRam.claimVals = Hop3ProdRam.claimVals + clOff + k by omega,
            hm8, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega),
            hFrL _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.claimVals; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega⟩]
        exact hRow0 k hkLt
      have hSt11 : sta11.r3 = Goldilocks.ofNat (vPc + 33) ∧
          sta11.mem = memWrite sta8.mem Ram.ARG0 (GoldilocksExt5.embed (row[k]'hkLt)) := by
        rw [hq11, hq10, hm9, hr0_9, hCvVal]; exact ⟨rfl, rfl⟩
      have hInv11 : B2StreamInv tape sta11.mem 25 (baseBytes ++ (row.toList.take k).flatMap Wire.encFelt) :=
        b2StreamInv_congr_mem (fun a ha => by
          rw [hSt11.2, memWrite_ne (fun h => not_b2StreamFootprint_of_eq (Or.inl h) ha),
              hm8, memWrite_ne (fun h => not_b2StreamFootprint_of_app (by rw [h]; decide) ha)]) hInvL
      have hLenStep : (baseBytes ++ (row.toList.take k).flatMap Wire.encFelt).length + 8 < 2 ^ 32 := by
        simp only [List.length_append, flatMap_encFelt_length, List.length_take, Array.length_toList,
            Nat.min_eq_left hkLe]
        omega
      obtain ⟨f12, sta12, hf12, hs12, hpc12, ⟨hSP12, hB2_12, hInv12, hFr12⟩, hruna12⟩ :=
        exec_subB2PushVal (pc := b2.pushValPc) (pushU32WordPc := b2.pushU32WPc) (flushPc := b2.flushPc)
          (pushBytePc := b2.pushBytePc) (zeroPc := b2.zeroPc) (feed8Pc := b2.feed8Pc) (feed5Pc := b2.feed5Pc)
          (retPc := vPc + 33) (sp := sp) (domId := 25) (a := row[k]'hkLt)
          (bs := baseBytes ++ (row.toList.take k).flatMap Wire.encFelt)
          (by clear * - hpcOrd; omega) hB2.pushUWOrd hB2.pushBOrd hB2.flushOrd hB2.zeroOrd hB2.feed8Ord hB2.feed5Ord
          hspLo hspHi hLenStep hB2.cPushVal hB2.cPushUW hB2.cPushB hB2.cFlush hB2.cZero hB2.cFeed8 hB2.cFeed5
          f11 sta11 hpc11
          ⟨hSt11.1,
           by rw [hSt11.2, memWrite_ne (by decide), hm8, memWrite_ne (by decide), hSPL],
           by rw [hSt11.2, memWrite_same],
           by rw [hSt11.2, memWrite_ne (by decide), hm8, memWrite_ne (by decide)]
              clear * - hhOrd hB2L hkLt; omega,
           hInv11⟩ hruna11
      obtain ⟨f13, sta13, hf13, hs13, hpc13, hq13, hruna13⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcBLd3b f12 sta12 hpc12 trivial hruna12
      obtain ⟨f14, sta14, hf14, hs14, hpc14, hq14, hruna14⟩ := exec_addi 1 (codeAt_head hcBAdd3) f13 sta13 hpc13 trivial hruna13
      obtain ⟨f15, sta15, hf15, hs15, hpc15, hq15, hruna15⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcBSt3 f14 sta14 hpc14 trivial hruna14
      obtain ⟨f16, sta16, hf16, hs16, hpc16, hq16, hruna16⟩ :=
        exec_jmp (pc := vPc + 42) (target := vPc) (by clear * - hpcOrd; omega) (codeAt_head hcBJmp) f15 sta15 hpc15 trivial hruna15
      have hT3_12 : sta12.mem (Hop3ProdRam.t 3) = GoldilocksExt5.embed (Goldilocks.ofNat k) := by
        rw [hFr12 _ (not_b2PushWordFootprint_of_app (by decide)),
            hSt11.2, memWrite_ne (by decide), hm8, memWrite_ne (by decide), hT3L]
      have hm16 : sta16.mem = memWrite sta12.mem (Hop3ProdRam.t 3) (GoldilocksExt5.embed (Goldilocks.ofNat (k + 1))) := by
        rw [hq16, hq15, hq14, hq13, hT3_12]; simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
      have hTakeSucc : baseBytes ++ (row.toList.take (k + 1)).flatMap Wire.encFelt =
          (baseBytes ++ (row.toList.take k).flatMap Wire.encFelt) ++ Wire.encFelt (row[k]'hkLt) := by
        have htk : row.toList.take (k + 1) = row.toList.take k ++ [row[k]'hkLt] := by
          rw [List.take_succ_eq_append_getElem (by rw [Array.length_toList]; exact hkLt)]; rfl
        rw [htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      exact Or.inr ⟨f16, sta16,
        by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16; omega,
        by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13 hs14 hs15 hs16; omega,
        hpc16, ⟨k + 1, by omega,
          by rw [hm16, memWrite_ne (by decide), hSP12],
          by rw [hm16, memWrite_same],
          by rw [hm16, memWrite_ne (by decide)]
             rw [hSt11.2, memWrite_ne (by decide), hm8, memWrite_ne (by decide)] at hB2_12
             clear * - hB2L hB2_12; omega,
          by rw [hTakeSucc]
             exact b2StreamInv_congr_mem (fun a ha => by
               rw [hm16, memWrite_ne (fun h => not_b2StreamFootprint_of_app (by rw [h]; decide) ha)]) hInv12,
          fun a ⟨hApp, h3, h4⟩ => by
            rw [hm16, memWrite_ne h3, hFr12 a (not_b2PushWordFootprint_of_app hApp),
                hSt11.2, memWrite_ne (by unfold Ram.ARG0 StdRam.APP_BASE at *; omega),
                hm8, memWrite_ne h4, hFrL a ⟨hApp, h3, h4⟩]⟩,
        fun _ h => h, hruna16⟩
  have hInvInit : VInv st0 := ⟨0, Nat.zero_le _, hSP0, hT30, by omega, by simpa using hInv0, fun _ _ => rfl⟩
  exact execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (pcLoop := vPc) (pcExit := vPc + 43) VInv (fun _ s => VDone s) hStep fuel st0 hpc0 hInvInit hrun0

/-- Helper: outer claim-row loop `p2_ch_loop` (`98` instrs, `cPc .. cPc + 98`):
streams `claims.toList.flatMap claimRowBytes` into `B2StreamInv` under `DOM_V7_CLAIM = 25`,
reaching `B2StreamInv tape st1.mem 25 (Wire.encClaims claims)`. -/
private theorem exec_p2_ch_loop {cPc sp : Nat} {b2 : Hop3B2SubPcs}
    {claims : Array (Array Goldilocks)}
    (hpcOrd : cPc + 98 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hClaimsLe : claims.size ≤ Hop3ProdRam.maxClaims)
    (hValsLe : (claims.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals)
    (hB2 : Hop3B2SubsCode prog b2)
    (hcLoop : CodeAt prog cPc
      ((emitLoadAbs Hop3ProdRam.totalClaims ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 0) ++ [insBeq 2 (cPc + 98)]) ++
       (emitLoadIdx Hop3ProdRam.claimArglen (Hop3ProdRam.t 0) ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
        emitB2PushValAddr (Hop3ProdRam.t 1) b2.pushValPc ++
        emitLoadIdx Hop3ProdRam.claimArgoff (Hop3ProdRam.t 0) ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
        [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 3)) ++
       (emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insBeq 2 (cPc + 88)]) ++
       (emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddR 2] ++
        emitStoreR0Abs (Hop3ProdRam.t 4) ++
        emitLoadIdx Hop3ProdRam.claimVals (Hop3ProdRam.t 4) ++ emitStoreR0Abs Ram.ARG0 ++ [insJal b2.pushValPc] ++
        emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++ [insJmp (cPc + 45)]) ++
       (emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ [insJmp cPc]))) :
    ExecLeadsS prog pubIo memSize tape cPc (cPc + 98)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Hop3ProdRam.totalClaims = GoldilocksExt5.embed (Goldilocks.ofNat claims.size) ∧
        st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
        (∀ i (_hi : i < claims.size),
          st.mem (Hop3ProdRam.claimArgoff + i) =
            GoldilocksExt5.embed (Goldilocks.ofNat (claimValOffset claims i))) ∧
        (∀ i (hi : i < claims.size),
          st.mem (Hop3ProdRam.claimArglen + i) =
            GoldilocksExt5.embed (Goldilocks.ofNat (claims[i]'hi).size)) ∧
        (∀ j (hj : j < (claims.toList.flatMap Array.toList).length),
          (st.mem (Hop3ProdRam.claimVals + j)).c0 = (claims.toList.flatMap Array.toList)[j]'hj) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208 * (claims.size + (claims.toList.flatMap Array.toList).length)) + 8 < Goldilocks.order ∧
        B2StreamInv tape st.mem 25 (Wire.encU64 claims.size))
      (fun st0 st1 =>
        st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤
          (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 * (claims.size + (claims.toList.flatMap Array.toList).length) ∧
        B2StreamInv tape st1.mem 25 (Wire.encClaims claims) ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧
          a ≠ Hop3ProdRam.t 0 ∧ a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2 ∧
          a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4) st0.mem st1.mem) := by
  intro fuel st0 hpc0 ⟨hSP0, hTot0, hT00, hOff0, hLen0, hCv0, hhOrd, hInv0⟩ hrun0
  have hLoopLen :
      ((emitLoadAbs Hop3ProdRam.totalClaims ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 0) ++ [insBeq 2 (cPc + 98)]) ++
       (emitLoadIdx Hop3ProdRam.claimArglen (Hop3ProdRam.t 0) ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
        emitB2PushValAddr (Hop3ProdRam.t 1) b2.pushValPc ++
        emitLoadIdx Hop3ProdRam.claimArgoff (Hop3ProdRam.t 0) ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
        [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 3)) ++
       (emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insBeq 2 (cPc + 88)]) ++
       (emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddR 2] ++
        emitStoreR0Abs (Hop3ProdRam.t 4) ++
        emitLoadIdx Hop3ProdRam.claimVals (Hop3ProdRam.t 4) ++ emitStoreR0Abs Ram.ARG0 ++ [insJal b2.pushValPc] ++
        emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++ [insJmp (cPc + 45)]) ++
       (emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ [insJmp cPc])).length = 98 := by
    simp only [List.length_append, List.length_cons, List.length_nil,
      emitLoadAbs_len, emitStoreR0Abs_len, emitLoadIdx_len_p2c, emitB2PushValAddr_length]
  have ⟨p3, hcTail, l3⟩ := codeAt_peel_p2c hcLoop hLoopLen (nx := 88) (ny := 10)
    (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p2, hcChvBody, l2⟩ := codeAt_peel_p2c p3 l3 (nx := 53) (ny := 35)
    (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitLoadIdx_len_p2c])
  have ⟨p1, hcChvGuard, l1⟩ := codeAt_peel_p2c p2 l2 (nx := 45) (ny := 8)
    (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len])
  have ⟨hcGuard, hcHdr, _⟩ := codeAt_peel_p2c p1 l1 (nx := 8) (ny := 37)
    (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitLoadIdx_len_p2c, emitB2PushValAddr_length])
  clear hcLoop hLoopLen p3 l3 p2 l2 p1 l1
  have ⟨g2, hcGBeq, lg2⟩ := codeAt_peel_p2c hcGuard (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]) (nx := 7) (ny := 1) rfl
  have ⟨g1, hcGLd0, lg1⟩ := codeAt_peel_p2c g2 lg2 (nx := 4) (ny := 3) (emitLoadAbs_len _)
  have ⟨hcGLdTot, hcGMv2, _⟩ := codeAt_peel_p2c g1 lg1 (nx := 3) (ny := 1) rfl
  have ⟨h5, hcHSt3, lh5⟩ := codeAt_peel_p2c hcHdr (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitLoadIdx_len_p2c, emitB2PushValAddr_length]) (nx := 32) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨h4, hcHM0, lh4⟩ := codeAt_peel_p2c h5 lh5 (nx := 31) (ny := 1) rfl
  have ⟨h3, hcHSt2, lh3⟩ := codeAt_peel_p2c h4 lh4 (nx := 26) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨h2, hcHLdOff, lh2⟩ := codeAt_peel_p2c h3 lh3 (nx := 20) (ny := 6) (emitLoadIdx_len_p2c _ _)
  have ⟨h1, hcHPushLen, lh1⟩ := codeAt_peel_p2c h2 lh2 (nx := 11) (ny := 9) (emitB2PushValAddr_length _ _)
  have ⟨hcHLdLen, hcHSt1, _⟩ := codeAt_peel_p2c h1 lh1 (nx := 6) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨t2, hcTJmp, lt2⟩ := codeAt_peel_p2c hcTail (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 9) (ny := 1) rfl
  have ⟨t1, hcTSt0, lt1⟩ := codeAt_peel_p2c t2 lt2 (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcTLd0, hcTAdd0, _⟩ := codeAt_peel_p2c t1 lt1 (nx := 3) (ny := 1) rfl
  clear hcGuard hcHdr hcTail g2 lg2 g1 lg1 h5 lh5 h4 lh4 h3 lh3 h2 lh2 h1 lh1 t2 lt2 t1 lt1
  let CFrame : Nat → Prop := fun a => StdRam.APP_BASE ≤ a ∧
    a ≠ Hop3ProdRam.t 0 ∧ a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2 ∧
    a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4
  let CInv : VmState → Prop := fun st =>
    ∃ i : Nat, i ≤ claims.size ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      st.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat i) ∧
      (st.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 * (i + claimValOffset claims i) ∧
      B2StreamInv tape st.mem 25 (Wire.encU64 claims.size ++ (claims.toList.take i).flatMap claimRowBytes) ∧
      MemAgreeOn CFrame st0.mem st.mem
  let CDone : VmState → Prop := fun st =>
    st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
    (st.mem Ram.B2_NEXT_H).c0.toNat ≤
      (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 * (claims.size + (claims.toList.flatMap Array.toList).length) ∧
    B2StreamInv tape st.mem 25 (Wire.encClaims claims) ∧
    MemAgreeOn CFrame st0.mem st.mem
  have hStep : ∀ (f : Nat) (st : VmState), st.pc = cPc → CInv st →
      runMicroVmFuel prog pubIo memSize tape f st = some true →
      (∃ f' st', f' ≤ f ∧ st.step ≤ st'.step ∧ st'.pc = cPc + 98 ∧ CDone st' ∧
        runMicroVmFuel prog pubIo memSize tape f' st' = some true) ∨
      (∃ f' st', f' < f ∧ st.step < st'.step ∧ st'.pc = cPc ∧ CInv st' ∧
        (∀ sEnd, CDone sEnd → CDone sEnd) ∧ runMicroVmFuel prog pubIo memSize tape f' st' = some true) := by
    intro f st hpcL ⟨i, hiLe, hSPL, hT0L, hB2L, hInvL, hFrL⟩ hrunL
    have hTotL : st.mem Hop3ProdRam.totalClaims = GoldilocksExt5.embed (Goldilocks.ofNat claims.size) := by
      rw [hFrL _ ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, hTot0]
    obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcGLdTot f st hpcL trivial hrunL
    obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hruna1⟩ := exec_movFromR0 2 (by decide) (codeAt_head hcGMv2) f0 sta0 hpc0 trivial hruna0
    obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcGLd0 f1 sta1 hpc1 trivial hruna1
    obtain ⟨f3, sta3, hf3, hs3, hruna3, hbr⟩ :=
      exec_beq_split (rs := 2) (target := cPc + 98) (by decide) (by clear * - hpcOrd; omega) (codeAt_head hcGBeq) hpc2 hruna2
    rcases hbr with ⟨hEq, hsta3⟩ | ⟨hNe, hsta3⟩
    · rw [hq2, hq1, hq0] at hEq
      simp only [VmState.getReg, VmState.setReg, hTotL, hT0L, GoldilocksExt5.embed] at hEq
      have hiEq : i = claims.size := gl_ofNat_inj_of_lt
        (lt_ord_p2c (by unfold Hop3ProdRam.maxClaims at *; omega))
        (lt_ord_p2c (by unfold Hop3ProdRam.maxClaims at *; omega)) hEq
      subst hiEq
      have hm3 : sta3.mem = st.mem := by simp only [hsta3, hq2, hq1, hq0, VmState.setReg]
      have htkAll : claims.toList.take claims.size = claims.toList := List.take_of_length_le (by rw [Array.length_toList])
      have hOffAll : claimValOffset claims claims.size = (claims.toList.flatMap Array.toList).length := by
        unfold claimValOffset; rw [htkAll]
      rw [hOffAll] at hB2L
      rw [htkAll] at hInvL
      exact Or.inl ⟨f3, sta3, by clear * - hf0 hf1 hf2 hf3; omega, by clear * - hs0 hs1 hs2 hs3; omega,
        by rw [hsta3], ⟨by rw [hm3, hSPL], by rw [hm3]; exact hB2L,
          by rw [hm3]; exact hInvL, fun a ha => by rw [hm3, hFrL a ha]⟩, hruna3⟩
    · rw [hq2, hq1, hq0] at hNe
      simp only [VmState.getReg, VmState.setReg, hTotL, hT0L, GoldilocksExt5.embed] at hNe
      have hiLt : i < claims.size := by
        by_contra hge
        have hEq : i = claims.size := by omega
        exact hNe (by rw [hEq])
      have hm3 : sta3.mem = st.mem := by simp only [hsta3, hq2, hq1, hq0, VmState.setReg]
      have hRowBound : claimValOffset claims i + (claims[i]'hiLt).size ≤ (claims.toList.flatMap Array.toList).length :=
        claimValOffset_add_size_le hiLt
      have hT0_3 : (sta3.mem (Hop3ProdRam.t 0)).c0.toNat = i := by
        rw [hm3, hT0L]; exact gl_toNat_ofNat_of_lt (lt_ord_p2c (by unfold Hop3ProdRam.maxClaims at *; omega))
      obtain ⟨f4, sta4, hf4, hs4, hpc4, ⟨_, _, hr0_4, hm4, _, _⟩, hruna4⟩ :=
        exec_emitLoadIdx (lt_ord_p2c (by decide)) hcHLdLen f3 sta3 (by rw [hsta3])
          (by show (sta3.mem (Hop3ProdRam.t 0)).c0.toNat + Hop3ProdRam.claimArglen < Goldilocks.order
              rw [hT0_3]; exact lt_ord_p2c (by unfold Hop3ProdRam.claimArglen Hop3ProdRam.maxClaims at *; omega)) hruna3
      obtain ⟨f5, sta5, hf5, hs5, hpc5, hq5, hruna5⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcHSt1 f4 sta4 hpc4 trivial hruna4
      have hLenAt : (sta3.mem ((sta3.mem (Hop3ProdRam.t 0)).c0.toNat + Hop3ProdRam.claimArglen)).c0 =
          Goldilocks.ofNat (claims[i]'hiLt).size := by
        rw [hT0_3, Nat.add_comm i Hop3ProdRam.claimArglen, hm3,
            hFrL _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.claimArglen; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega⟩,
            hLen0 i hiLt]
        rfl
      have hm5 : sta5.mem = memWrite st.mem (Hop3ProdRam.t 1) (GoldilocksExt5.embed (Goldilocks.ofNat (claims[i]'hiLt).size)) := by
        rw [hq5, hm4, hm3, hr0_4, hLenAt]
      have hInv5 : B2StreamInv tape sta5.mem 25 (Wire.encU64 claims.size ++ (claims.toList.take i).flatMap claimRowBytes) :=
        b2StreamInv_congr_mem (fun a ha => by
          rw [hm5, memWrite_ne (fun h => not_b2StreamFootprint_of_app (by rw [h]; decide) ha)]) hInvL
      have hPrefLen : (Wire.encU64 claims.size ++ (claims.toList.take i).flatMap claimRowBytes).length =
          8 + 8 * (i + claimValOffset claims i) := by
        rw [List.length_append, encU64_len_p2c, claimRowsPref_length claims i hiLe]
      obtain ⟨f6, sta6, hf6, hs6, hpc6, ⟨hSP6, hB2_6, hInv6, hFr6⟩, hruna6⟩ :=
        exec_emitB2PushValAddr (pc := cPc + 19) (addr := Hop3ProdRam.t 1)
          (pushValPc := b2.pushValPc) (pushU32WordPc := b2.pushU32WPc) (flushPc := b2.flushPc)
          (pushBytePc := b2.pushBytePc) (zeroPc := b2.zeroPc) (feed8Pc := b2.feed8Pc) (feed5Pc := b2.feed5Pc)
          (sp := sp) (domId := 25)
          (bs := Wire.encU64 claims.size ++ (claims.toList.take i).flatMap claimRowBytes)
          (lt_ord_p2c (by decide)) (by clear * - hpcOrd; omega)
          hB2.pushValOrd hB2.pushUWOrd hB2.pushBOrd hB2.flushOrd hB2.zeroOrd hB2.feed8Ord hB2.feed5Ord
          hspLo hspHi
          (by rw [hPrefLen]; unfold Hop3ProdRam.maxClaims Hop3ProdRam.maxClaimVals at *; clear * - hClaimsLe hValsLe hiLt hRowBound; omega)
          hcHPushLen hB2.cPushVal hB2.cPushUW hB2.cPushB hB2.cFlush hB2.cZero hB2.cFeed8 hB2.cFeed5
          f5 sta5 hpc5
          ⟨by rw [hm5, memWrite_ne (by decide), hSPL],
           by rw [hm5, memWrite_ne (by decide)]
              clear * - hhOrd hB2L hiLt hRowBound; omega,
           hInv5⟩ hruna5
      have hPushLenEq : Wire.encFelt (sta5.mem (Hop3ProdRam.t 1)).c0 = Wire.encU64 (claims[i]'hiLt).size := by
        rw [hm5, memWrite_same]
        exact encFelt_ofNat_p2c (lt_ord_p2c (by unfold Hop3ProdRam.maxClaimVals at *; omega))
      rw [hPushLenEq] at hInv6
      have hT0_6 : (sta6.mem (Hop3ProdRam.t 0)).c0.toNat = i := by
        rw [hFr6 _ (not_b2PushWordFootprint_of_app (by decide)), hm5, memWrite_ne (by decide), hT0L]
        exact gl_toNat_ofNat_of_lt (lt_ord_p2c (by unfold Hop3ProdRam.maxClaims at *; omega))
      obtain ⟨f7, sta7, hf7, hs7, hpc7, ⟨_, _, hr0_7, hm7, _, _⟩, hruna7⟩ :=
        exec_emitLoadIdx (lt_ord_p2c (by decide)) hcHLdOff f6 sta6 hpc6
          (by show (sta6.mem (Hop3ProdRam.t 0)).c0.toNat + Hop3ProdRam.claimArgoff < Goldilocks.order
              rw [hT0_6]; exact lt_ord_p2c (by unfold Hop3ProdRam.claimArgoff Hop3ProdRam.maxClaims at *; omega)) hruna6
      obtain ⟨f8, sta8, hf8, hs8, hpc8, hq8, hruna8⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcHSt2 f7 sta7 hpc7 trivial hruna7
      obtain ⟨f9, sta9, hf9, hs9, hpc9, hq9, hruna9⟩ := exec_moviNat 0 (codeAt_head hcHM0) f8 sta8 hpc8 trivial hruna8
      obtain ⟨f10, sta10, hf10, hs10, hpc10, hq10, hruna10⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcHSt3 f9 sta9 hpc9 trivial hruna9
      have hOffAt : (sta6.mem ((sta6.mem (Hop3ProdRam.t 0)).c0.toNat + Hop3ProdRam.claimArgoff)).c0 =
          Goldilocks.ofNat (claimValOffset claims i) := by
        rw [hT0_6, Nat.add_comm i Hop3ProdRam.claimArgoff,
            hFr6 _ (not_b2PushWordFootprint_of_app (by unfold StdRam.APP_BASE Hop3ProdRam.claimArgoff; omega)),
            hm5, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega),
            hFrL _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.claimArgoff; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega⟩,
            hOff0 i hiLt]
        rfl
      have hm10 : sta10.mem = memWrite (memWrite sta6.mem (Hop3ProdRam.t 2)
            (GoldilocksExt5.embed (Goldilocks.ofNat (claimValOffset claims i))))
          (Hop3ProdRam.t 3) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by
        rw [hq10, hq9, hq8, hm7, hr0_7, hOffAt]
      have hInv10 : B2StreamInv tape sta10.mem 25
          ((Wire.encU64 claims.size ++ (claims.toList.take i).flatMap claimRowBytes) ++ Wire.encU64 (claims[i]'hiLt).size) :=
        b2StreamInv_congr_mem (fun a ha => by
          rw [hm10, memWrite_ne (fun h => not_b2StreamFootprint_of_app (by rw [h]; decide) ha),
              memWrite_ne (fun h => not_b2StreamFootprint_of_app (by rw [h]; decide) ha)]) hInv6
      have hB2_6' : (sta6.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 208 * (i + 1 + claimValOffset claims i) := by
        rw [hm5, memWrite_ne (by decide)] at hB2_6; clear * - hB2L hB2_6; omega
      have hcChvGuard' : CodeAt prog (cPc + 45)
          (emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insBeq 2 (cPc + 45 + 43)]) := by
        rw [show cPc + 45 + 43 = cPc + 88 by omega]; exact hcChvGuard
      have hcChvBody' : CodeAt prog (cPc + 45 + 8)
          (emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddR 2] ++
           emitStoreR0Abs (Hop3ProdRam.t 4) ++
           emitLoadIdx Hop3ProdRam.claimVals (Hop3ProdRam.t 4) ++ emitStoreR0Abs Ram.ARG0 ++ [insJal b2.pushValPc] ++
           emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++ [insJmp (cPc + 45)]) := by
        rw [show cPc + 45 + 8 = cPc + 53 by omega]; exact hcChvBody
      obtain ⟨f11, sta11, hf11, hs11, hpc11, ⟨hSP11, hB2_11, hInv11, hFr11⟩, hruna11⟩ :=
        exec_p2_chv_loop (vPc := cPc + 45) (sp := sp) (clOff := claimValOffset claims i) (b2 := b2)
          (row := claims[i]'hiLt)
          (baseBytes := (Wire.encU64 claims.size ++ (claims.toList.take i).flatMap claimRowBytes) ++ Wire.encU64 (claims[i]'hiLt).size)
          (by clear * - hpcOrd; omega) hspLo hspHi (by omega)
          (by rw [List.length_append, hPrefLen, encU64_len_p2c]
              unfold Hop3ProdRam.maxClaims Hop3ProdRam.maxClaimVals at *
              clear * - hClaimsLe hValsLe hiLt hRowBound; omega)
          hB2 hcChvGuard' hcChvBody' f10 sta10 hpc10
          ⟨by rw [hm10, memWrite_ne (by decide), memWrite_ne (by decide), hSP6],
           by rw [hm10, memWrite_ne (by decide), memWrite_ne (by decide),
                  hFr6 _ (not_b2PushWordFootprint_of_app (by decide)), hm5, memWrite_same],
           by rw [hm10, memWrite_ne (by decide), memWrite_same],
           by rw [hm10, memWrite_same],
           fun j hj => by
             rw [hm10, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega),
                 memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega),
                 hFr6 _ (not_b2PushWordFootprint_of_app (by unfold StdRam.APP_BASE Hop3ProdRam.claimVals; omega)),
                 hm5, memWrite_ne (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega),
                 hFrL _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.claimVals; omega,
                   by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega,
                   by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega,
                   by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega,
                   by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega,
                   by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega⟩,
                 Nat.add_assoc, hCv0 (claimValOffset claims i + j) (claimValOffset_add_lt hiLt hj)]
             exact claimVals_getElem_at_offset hiLt hj,
           by rw [hm10, memWrite_ne (by decide), memWrite_ne (by decide)]
              clear * - hhOrd hB2_6' hiLt hRowBound; omega,
           hInv10⟩ hruna10
      obtain ⟨f12, sta12, hf12, hs12, hpc12, hq12, hruna12⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcTLd0 f11 sta11 (by clear * - hpc11; omega) trivial hruna11
      obtain ⟨f13, sta13, hf13, hs13, hpc13, hq13, hruna13⟩ := exec_addi 1 (codeAt_head hcTAdd0) f12 sta12 hpc12 trivial hruna12
      obtain ⟨f14, sta14, hf14, hs14, hpc14, hq14, hruna14⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcTSt0 f13 sta13 hpc13 trivial hruna13
      obtain ⟨f15, sta15, hf15, hs15, hpc15, hq15, hruna15⟩ :=
        exec_jmp (pc := cPc + 97) (target := cPc) (by clear * - hpcOrd; omega) (codeAt_head hcTJmp) f14 sta14 hpc14 trivial hruna14
      have hT0_11 : sta11.mem (Hop3ProdRam.t 0) = GoldilocksExt5.embed (Goldilocks.ofNat i) := by
        rw [hFr11 _ ⟨by decide, by decide, by decide⟩, hm10, memWrite_ne (by decide), memWrite_ne (by decide),
            hFr6 _ (not_b2PushWordFootprint_of_app (by decide)), hm5, memWrite_ne (by decide), hT0L]
      have hm15 : sta15.mem = memWrite sta11.mem (Hop3ProdRam.t 0) (GoldilocksExt5.embed (Goldilocks.ofNat (i + 1))) := by
        rw [hq15, hq14, hq13, hq12, hT0_11]; simp [GoldilocksExt5.embed, gl_add_ofNat_eq]
      have hTakeSucc : Wire.encU64 claims.size ++ (claims.toList.take (i + 1)).flatMap claimRowBytes =
          ((Wire.encU64 claims.size ++ (claims.toList.take i).flatMap claimRowBytes) ++
            Wire.encU64 (claims[i]'hiLt).size) ++ (claims[i]'hiLt).toList.flatMap Wire.encFelt := by
        have htk : claims.toList.take (i + 1) = claims.toList.take i ++ [claims[i]'hiLt] := by
          rw [List.take_succ_eq_append_getElem (by rw [Array.length_toList]; exact hiLt)]; rfl
        rw [htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        unfold claimRowBytes
        simp only [List.append_assoc]
      exact Or.inr ⟨f15, sta15,
        by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15; omega,
        by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13 hs14 hs15; omega,
        hpc15, ⟨i + 1, by omega,
          by rw [hm15, memWrite_ne (by decide), hSP11],
          by rw [hm15, memWrite_same],
          by rw [hm15, memWrite_ne (by decide), claimValOffset_succ hiLt]
             rw [hm10, memWrite_ne (by decide), memWrite_ne (by decide)] at hB2_11
             clear * - hB2_6' hB2_11; omega,
          by rw [hTakeSucc]
             exact b2StreamInv_congr_mem (fun a ha => by
               rw [hm15, memWrite_ne (fun h => not_b2StreamFootprint_of_app (by rw [h]; decide) ha)]) hInv11,
          fun a ⟨hApp, h0, h1, h2, h3, h4⟩ => by
            rw [hm15, memWrite_ne h0, hFr11 a ⟨hApp, h3, h4⟩, hm10, memWrite_ne h3, memWrite_ne h2,
                hFr6 a (not_b2PushWordFootprint_of_app hApp), hm5, memWrite_ne h1,
                hFrL a ⟨hApp, h0, h1, h2, h3, h4⟩]⟩,
        fun _ h => h, hruna15⟩
  have hInvInit : CInv st0 := ⟨0, Nat.zero_le _, hSP0, hT00, by simp [claimValOffset], by simpa using hInv0, fun _ _ => rfl⟩
  exact execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
    (pcLoop := cPc) (pcExit := cPc + 98) CInv (fun _ s => CDone s) hStep fuel st0 hpc0 hInvInit hrun0

/-- Account for the count word, the framed rows and finalization. The
digest comparison is read-only on the next-handle counter. -/
theorem exec_emitP2ClaimAuth_with_bound {pc sp : Nat} {pcs : Hop3Phase2SubPcs}
    {claims : Array (Array Goldilocks)} {claimDig : Digest64}
    (hpcOrd : pc + 329 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hClaimsLe : claims.size ≤ Hop3ProdRam.maxClaims)
    (hLenLe : (claims.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitP2ClaimAuth pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 329)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Hop3ProdRam.totalClaims = GoldilocksExt5.embed (Goldilocks.ofNat claims.size) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208 * (1 + claims.size + (claims.toList.flatMap Array.toList).length) + 26) + 8 < Goldilocks.order ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig ∧
        (∀ i (_hi : i < claims.size),
          st.mem (Hop3ProdRam.claimArgoff + i) =
            GoldilocksExt5.embed (Goldilocks.ofNat (claimValOffset claims i))) ∧
        (∀ i (hi : i < claims.size),
          st.mem (Hop3ProdRam.claimArglen + i) =
            GoldilocksExt5.embed (Goldilocks.ofNat (claims[i]'hi).size)) ∧
        (∀ j (hj : j < (claims.toList.flatMap Array.toList).length),
          (st.mem (Hop3ProdRam.claimVals + j)).c0 = (claims.toList.flatMap Array.toList)[j]'hj))
      (fun st0 st1 =>
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat +
          208 * (1 + claims.size + (claims.toList.flatMap Array.toList).length) + 26 ∧
        v7ClaimDigest64 claims = claimDig ∧
        st1.mem Ram.SP = st0.mem Ram.SP ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧
          a ≠ Hop3ProdRam.t 0 ∧ a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2 ∧
          a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP0, hTot0, hhOrd, hDig0, hOff0, hLen0, hCv0⟩ hrun0
  have hlen := emitP2ClaimAuth_length pc pcs
  unfold emitP2ClaimAuth at hcode hlen; dsimp only at hcode hlen
  have ⟨p4, hcEq, l4⟩ := codeAt_peel_p2c hcode hlen (nx := 129) (ny := 200) (emitAssertB2EqLimbs_len_p2c _ _ _)
  have ⟨p3, hcFin, l3⟩ := codeAt_peel_p2c p4 l4 (nx := 120) (ny := 9)
    (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p2, hcChTail, l2⟩ := codeAt_peel_p2c p3 l3 (nx := 110) (ny := 10)
    (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len])
  have ⟨p1, hcChvBody, l1⟩ := codeAt_peel_p2c p2 l2 (nx := 75) (ny := 35)
    (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitLoadIdx_len_p2c])
  have ⟨p0, hcChvGuard, l0⟩ := codeAt_peel_p2c p1 l1 (nx := 67) (ny := 8)
    (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len])
  have ⟨q3, hcChHdr, lq3⟩ := codeAt_peel_p2c p0 l0 (nx := 30) (ny := 37)
    (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len, emitLoadIdx_len_p2c, emitB2PushValAddr_length])
  have ⟨q2, hcChGuard, lq2⟩ := codeAt_peel_p2c q3 lq3 (nx := 22) (ny := 8)
    (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len])
  have ⟨q1, hcInitT0, lq1⟩ := codeAt_peel_p2c q2 lq2 (nx := 16) (ny := 6)
    (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len])
  have ⟨hcInitB2, hcPushTot, _⟩ := codeAt_peel_p2c q1 lq1 (nx := 7) (ny := 9) (emitB2PushValAddr_length _ _)
  have codeAt_append_p2c : ∀ {p : Nat} {xs ys : List VmInstr},
      CodeAt prog p xs → CodeAt prog (p + xs.length) ys → CodeAt prog p (xs ++ ys) := by
    intro p xs ys hx hy i hi
    by_cases hilt : i < xs.length
    · rw [List.getElem_append_left hilt]; exact hx i hilt
    · have hi' : i - xs.length < ys.length := by rw [List.length_append] at hi; omega
      rw [List.getElem_append_right (by omega), show p + i = p + xs.length + (i - xs.length) by omega]
      exact hy (i - xs.length) hi'
  have hcChLoop : CodeAt prog (pc + 22)
      ((emitLoadAbs Hop3ProdRam.totalClaims ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 0) ++ [insBeq 2 (pc + 22 + 98)]) ++
       (emitLoadIdx Hop3ProdRam.claimArglen (Hop3ProdRam.t 0) ++ emitStoreR0Abs (Hop3ProdRam.t 1) ++
        emitB2PushValAddr (Hop3ProdRam.t 1) pcs.b2.pushValPc ++
        emitLoadIdx Hop3ProdRam.claimArgoff (Hop3ProdRam.t 0) ++ emitStoreR0Abs (Hop3ProdRam.t 2) ++
        [insMoviNat 0] ++ emitStoreR0Abs (Hop3ProdRam.t 3)) ++
       (emitLoadAbs (Hop3ProdRam.t 1) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insBeq 2 (pc + 22 + 88)]) ++
       (emitLoadAbs (Hop3ProdRam.t 2) ++ [insMovFromR0 2] ++ emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddR 2] ++
        emitStoreR0Abs (Hop3ProdRam.t 4) ++
        emitLoadIdx Hop3ProdRam.claimVals (Hop3ProdRam.t 4) ++ emitStoreR0Abs Ram.ARG0 ++ [insJal pcs.b2.pushValPc] ++
        emitLoadAbs (Hop3ProdRam.t 3) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 3) ++ [insJmp (pc + 22 + 45)]) ++
       (emitLoadAbs (Hop3ProdRam.t 0) ++ [insAddi 1] ++ emitStoreR0Abs (Hop3ProdRam.t 0) ++ [insJmp (pc + 22)])) := by
    rw [show pc + 22 + 98 = pc + 120 by omega, show pc + 22 + 88 = pc + 110 by omega,
        show pc + 22 + 45 = pc + 67 by omega]
    have hA := codeAt_append_p2c hcChGuard (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len]; exact hcChHdr)
    have hB := codeAt_append_p2c hA (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitLoadIdx_len_p2c, emitB2PushValAddr_length]; exact hcChvGuard)
    have hC := codeAt_append_p2c hB (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitLoadIdx_len_p2c, emitB2PushValAddr_length]; exact hcChvBody)
    exact codeAt_append_p2c hC (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len, emitLoadIdx_len_p2c, emitB2PushValAddr_length]; exact hcChTail)
  clear hcode hlen p4 l4 p3 l3 p2 l2 p1 l1 p0 l0 q3 lq3 q2 lq2 q1 lq1 hcChGuard hcChHdr hcChvGuard hcChvBody hcChTail
  -- 1. `sub_b2_init(DOM_V7_CLAIM = 25)` (`pc .. pc + 7`):
  have ⟨i1, hcInitJal, li1⟩ := codeAt_peel_p2c hcInitB2 (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len]) (nx := 6) (ny := 1) rfl
  have ⟨hcM25, hcStA0, _⟩ := codeAt_peel_p2c i1 li1 (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcM0T0, hcStT0Init, _⟩ := codeAt_peel_p2c hcInitT0 (by simp only [List.length_append, List.length_cons, List.length_nil, emitStoreR0Abs_len]) (nx := 1) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨fn1, hcStT0Fin, lfn1⟩ := codeAt_peel_p2c hcFin (by simp only [List.length_append, List.length_cons, List.length_nil, emitLoadAbs_len, emitStoreR0Abs_len]) (nx := 4) (ny := 5) (emitStoreR0Abs_len _)
  have ⟨hcJalFin, hcLdRet, _⟩ := codeAt_peel_p2c fn1 lfn1 (nx := 1) (ny := 3) (emitLoadAbs_len _)
  obtain ⟨f0, sta0, hf0, hs0, hpc0, hq0, hruna0⟩ := exec_moviNat 25 (codeAt_head hcM25) fuel st0 hpc trivial hrun0
  obtain ⟨f1, sta1, hf1, hs1, hpc1, hq1, hruna1⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcStA0 f0 sta0 hpc0 trivial hruna0
  obtain ⟨f2, sta2, hf2, hs2, hpc2, hq2, hruna2⟩ :=
    exec_jal (pc := pc + 6) (target := pcs.b2.initPc) (by clear * - hSubs; have := hSubs.cB2.initOrd; omega)
      (codeAt_head hcInitJal) f1 sta1 hpc1 trivial hruna1
  have hSt2 : sta2.r3 = Goldilocks.ofNat (pc + 7) ∧
      sta2.mem = memWrite st0.mem Ram.ARG0 (GoldilocksExt5.embed (Goldilocks.ofNat 25)) := by
    rw [hq2, hq1, hq0]; exact ⟨rfl, rfl⟩
  obtain ⟨f3, sta3, hf3, hs3, hpc3, ⟨hInv3, hSP3, hB2_3, hFr3⟩, hruna3⟩ :=
    exec_subB2Init_keepB2N (pc := pcs.b2.initPc) (zeroBlkPc := pcs.b2.zeroPc)
      (retPc := pc + 7) (sp := sp) (domId := 25)
      (by clear * - hpcOrd; omega) hSubs.cB2.initOrd hSubs.cB2.zeroOrd (by decide)
      hspLo (by omega) hSubs.cB2.cZero hSubs.cB2.cInit f2 sta2 hpc2
      ⟨hSt2.1, by rw [hSt2.2, memWrite_same], by rw [hSt2.2, memWrite_ne (by decide), hSP0]⟩ hruna2
  have hApp3 : ∀ a, StdRam.APP_BASE ≤ a → sta3.mem a = st0.mem a := fun a ha => by
    rw [hFr3 a ⟨by unfold Ram.SP StdRam.APP_BASE at *; omega, not_b2StreamFootprint_of_app ha,
          by unfold Ram.CALL_STACK_BASE StdRam.APP_BASE at *; omega⟩,
        hSt2.2, memWrite_ne (by unfold Ram.ARG0 StdRam.APP_BASE at *; omega)]
  have hSP3' : sta3.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) := by
    rw [hSP3, hSt2.2, memWrite_ne (by decide), hSP0]
  have hB2_3' : sta3.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H := by
    rw [hB2_3, hSt2.2, memWrite_ne (by decide)]
  -- 2. Push `total_claims` (`pc + 7 .. pc + 16`):
  obtain ⟨f4, sta4, hf4, hs4, hpc4, ⟨hSP4, hB2_4, hInv4, hFr4⟩, hruna4⟩ :=
    exec_emitB2PushValAddr (pc := pc + 7) (addr := Hop3ProdRam.totalClaims)
      (pushValPc := pcs.b2.pushValPc) (pushU32WordPc := pcs.b2.pushU32WPc) (flushPc := pcs.b2.flushPc)
      (pushBytePc := pcs.b2.pushBytePc) (zeroPc := pcs.b2.zeroPc) (feed8Pc := pcs.b2.feed8Pc) (feed5Pc := pcs.b2.feed5Pc)
      (sp := sp) (domId := 25) (bs := [])
      (lt_ord_p2c (by decide)) (by clear * - hpcOrd; omega)
      hSubs.cB2.pushValOrd hSubs.cB2.pushUWOrd hSubs.cB2.pushBOrd hSubs.cB2.flushOrd
      hSubs.cB2.zeroOrd hSubs.cB2.feed8Ord hSubs.cB2.feed5Ord
      hspLo hspHi (by decide)
      hcPushTot hSubs.cB2.cPushVal hSubs.cB2.cPushUW hSubs.cB2.cPushB hSubs.cB2.cFlush
      hSubs.cB2.cZero hSubs.cB2.cFeed8 hSubs.cB2.cFeed5
      f3 sta3 hpc3
      ⟨hSP3', by rw [hB2_3']; clear * - hhOrd; omega, hInv3⟩ hruna3
  have hTotPushEq : [] ++ Wire.encFelt (sta3.mem Hop3ProdRam.totalClaims).c0 = Wire.encU64 claims.size := by
    rw [List.nil_append, hApp3 _ (by decide), hTot0]
    exact encFelt_ofNat_p2c (lt_ord_p2c (by unfold Hop3ProdRam.maxClaims at *; omega))
  rw [hTotPushEq] at hInv4
  rw [hB2_3'] at hB2_4
  -- 3. `t[0] := 0` (`pc + 16 .. pc + 22`):
  obtain ⟨f5, sta5, hf5, hs5, hpc5, hq5, hruna5⟩ := exec_moviNat 0 (codeAt_head hcM0T0) f4 sta4 hpc4 trivial hruna4
  obtain ⟨f6, sta6, hf6, hs6, hpc6, hq6, hruna6⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcStT0Init f5 sta5 hpc5 trivial hruna5
  have hm6 : sta6.mem = memWrite sta4.mem (Hop3ProdRam.t 0) (GoldilocksExt5.embed (Goldilocks.ofNat 0)) := by rw [hq6, hq5]
  have hApp6 : ∀ a, StdRam.APP_BASE ≤ a → a ≠ Hop3ProdRam.t 0 → sta6.mem a = st0.mem a := fun a ha hne => by
    rw [hm6, memWrite_ne hne, hFr4 a (not_b2PushWordFootprint_of_app ha), hApp3 a ha]
  -- 4. `p2_ch_loop` (`pc + 22 .. pc + 120`):
  obtain ⟨f7, sta7, hf7, hs7, hpc7, ⟨hSP7, hB2_7, hInv7, hFr7⟩, hruna7⟩ :=
    exec_p2_ch_loop (cPc := pc + 22) (sp := sp) (b2 := pcs.b2) (claims := claims)
      (by clear * - hpcOrd; omega) hspLo hspHi hClaimsLe hLenLe hSubs.cB2 hcChLoop f6 sta6 hpc6
      ⟨by rw [hm6, memWrite_ne (by decide), hSP4],
       by rw [hApp6 _ (by decide) (by decide), hTot0],
       by rw [hm6, memWrite_same],
       fun i hi => by rw [hApp6 _ (by unfold StdRam.APP_BASE Hop3ProdRam.claimArgoff; omega)
         (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega)]; exact hOff0 i hi,
       fun i hi => by rw [hApp6 _ (by unfold StdRam.APP_BASE Hop3ProdRam.claimArglen; omega)
         (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega)]; exact hLen0 i hi,
       fun j hj => by rw [hApp6 _ (by unfold StdRam.APP_BASE Hop3ProdRam.claimVals; omega)
         (by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega)]; exact hCv0 j hj,
       by rw [hm6, memWrite_ne (by decide)]; clear * - hhOrd hB2_4; omega,
       b2StreamInv_congr_mem (fun a ha => by rw [hm6, memWrite_ne (fun h => not_b2StreamFootprint_of_app (by rw [h]; decide) ha)]) hInv4⟩ hruna6
  -- 5. `sub_b2_finalize` (`pc + 120 .. pc + 129`):
  obtain ⟨f8, sta8, hf8, hs8, hpc8, hq8, hruna8⟩ :=
    exec_jal (pc := pc + 120) (target := pcs.b2.finPc) (by clear * - hSubs; have := hSubs.cB2.finOrd; omega)
      (codeAt_head hcJalFin) f7 sta7 (by clear * - hpc7; omega) trivial hruna7
  have hSt8 : sta8.r3 = Goldilocks.ofNat (pc + 121) ∧ sta8.mem = sta7.mem := by rw [hq8]; exact ⟨rfl, rfl⟩
  obtain ⟨f9, sta9, hf9, hs9, hpc9, ⟨hFinDig, hSP9, hB2_9, hFr9⟩, hruna9⟩ :=
    exec_subB2Finalize (pc := pcs.b2.finPc) (flushPc := pcs.b2.flushPc)
      (feed5Pc := pcs.b2.feed5Pc) (feed8Pc := pcs.b2.feed8Pc) (zeroBlkPc := pcs.b2.zeroPc)
      (retPc := pc + 121) (sp := sp) (domId := 25) (bs := Wire.encClaims claims)
      (by clear * - hpcOrd; omega) hSubs.cB2.finOrd hSubs.cB2.flushOrd hSubs.cB2.feed5Ord hSubs.cB2.feed8Ord hSubs.cB2.zeroOrd
      hspLo (by omega) hSubs.cB2.cFeed5 hSubs.cB2.cFeed8 hSubs.cB2.cZero hSubs.cB2.cFlush hSubs.cB2.cFin
      f8 sta8 hpc8
      ⟨hSt8.1, by rw [hSt8.2, hSP7],
       by rw [hSt8.2]
          rw [hm6, memWrite_ne (by decide)] at hB2_7
          clear * - hhOrd hB2_4 hB2_7; omega,
       by rw [hSt8.2]; exact hInv7⟩ hruna8
  have hClaimDig : tape.b2Table (sta9.mem Ram.RET0).c0.toNat = v7ClaimDigest64 claims := by
    rw [hFinDig, v7ClaimDigest64_eq_hashWithInit]; rfl
  obtain ⟨f10, sta10, hf10, hs10, hpc10, hq10, hruna10⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcLdRet f9 sta9 hpc9 trivial hruna9
  obtain ⟨f11, sta11, hf11, hs11, hpc11, hq11, hruna11⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcStT0Fin f10 sta10 hpc10 trivial hruna10
  have hm11 : sta11.mem = memWrite sta9.mem (Hop3ProdRam.t 0) (GoldilocksExt5.embed (sta9.mem Ram.RET0).c0) := by rw [hq11, hq10]
  have hApp11 : ∀ a, StdRam.APP_BASE ≤ a → a ≠ Hop3ProdRam.t 0 → a ≠ Hop3ProdRam.t 1 →
      a ≠ Hop3ProdRam.t 2 → a ≠ Hop3ProdRam.t 3 → a ≠ Hop3ProdRam.t 4 → sta11.mem a = st0.mem a :=
    fun a hApp h0 h1 h2 h3 h4 => by
      rw [hm11, memWrite_ne h0,
          hFr9 a ⟨by unfold Ram.SP StdRam.APP_BASE at *; omega, not_b2StreamFootprint_of_app hApp,
            by unfold Ram.CALL_STACK_BASE StdRam.APP_BASE at *; omega⟩,
          hSt8.2, hFr7 a ⟨hApp, h0, h1, h2, h3, h4⟩, hApp6 a hApp h0]
  have hDig11 : DigestLimbsAt sta11.mem Hop3ProdRam.pubClaimDig claimDig := fun w hw => by
    rw [hApp11 _ (by unfold Hop3ProdRam.pubClaimDig StdRam.APP_BASE; omega)
          (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega)
          (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega)
          (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega)
          (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega)
          (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega),
        hApp11 _ (by unfold Hop3ProdRam.pubClaimDig StdRam.APP_BASE; omega)
          (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega)
          (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega)
          (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega)
          (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega)
          (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.t Hop3ProdRam.tBase; omega)]
    exact hDig0 w hw
  -- 6. Assert `== PUB_CLAIM_DIG` (`pc + 129 .. pc + 329`):
  obtain ⟨f12, sta12, hf12, hs12, hpc12, ⟨hEqDig, hFr12⟩, hruna12⟩ :=
    exec_emitAssertB2EqLimbs (pc := pc + 129) (hAddr := Hop3ProdRam.t 0) (expBase := Hop3ProdRam.pubClaimDig)
      (failPc := pcs.failPc) (expected := claimDig)
      (lt_ord_p2c (by decide)) (by decide) (by decide) (lt_ord_p2c (by decide)) hSubs.failTrap hcEq
      f11 sta11 hpc11 hDig11 hruna11
  rw [hm11, memWrite_same] at hEqDig
  dsimp only [GoldilocksExt5.embed] at hEqDig
  exact ⟨f12, sta12,
    by clear * - hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12; omega,
    by clear * - hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12; omega,
    by clear * - hpc12; omega,
    ⟨by
       rw [hFr12 _ (by decide), hm11, memWrite_ne (by decide), hB2_9, hSt8.2]
       rw [hm6, memWrite_ne (by decide)] at hB2_7
       clear * - hB2_4 hB2_7
       omega,
     hClaimDig.symm.trans hEqDig,
     by rw [hFr12 _ (by decide), hm11, memWrite_ne (by decide), hSP9, hSt8.2, hSP7, hSP0],
     fun a ⟨hApp, h0, h1, h2, h3, h4⟩ => by
       rw [hFr12 a (by unfold Ram.SCRATCH0 StdRam.APP_BASE at *; omega), hApp11 a hApp h0 h1 h2 h3 h4]⟩,
    hruna12⟩

/-- **Certified Phase 2 Framed `v7ClaimDigest64` Authentication (`emitP2ClaimAuth`, `329` instrs, `5625..5954`):**
Streams canonical framed `Wire.encodeClaims claims` under `DOM_V7_CLAIM = 25` via
`sub_b2_init` / `sub_b2_push_val` / `sub_b2_finalize` and asserts `== PUB_CLAIM_DIG`,
proving **`v7ClaimDigest64 claims = claimDig`** for every accepting continuation. -/
theorem exec_emitP2ClaimAuth {pc sp : Nat} {pcs : Hop3Phase2SubPcs}
    {claims : Array (Array Goldilocks)} {claimDig : Digest64}
    (hpcOrd : pc + 329 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hClaimsLe : claims.size ≤ Hop3ProdRam.maxClaims)
    (hLenLe : (claims.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitP2ClaimAuth pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 329)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        st.mem Hop3ProdRam.totalClaims = GoldilocksExt5.embed (Goldilocks.ofNat claims.size) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 208 * (1 + claims.size + (claims.toList.flatMap Array.toList).length) + 26) + 8 < Goldilocks.order ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig ∧
        (∀ i (_hi : i < claims.size),
          st.mem (Hop3ProdRam.claimArgoff + i) =
            GoldilocksExt5.embed (Goldilocks.ofNat (claimValOffset claims i))) ∧
        (∀ i (hi : i < claims.size),
          st.mem (Hop3ProdRam.claimArglen + i) =
            GoldilocksExt5.embed (Goldilocks.ofNat (claims[i]'hi).size)) ∧
        (∀ j (hj : j < (claims.toList.flatMap Array.toList).length),
          (st.mem (Hop3ProdRam.claimVals + j)).c0 = (claims.toList.flatMap Array.toList)[j]'hj))
      (fun st0 st1 =>
        v7ClaimDigest64 claims = claimDig ∧
        st1.mem Ram.SP = st0.mem Ram.SP ∧
        MemAgreeOn (fun a => StdRam.APP_BASE ≤ a ∧
          a ≠ Hop3ProdRam.t 0 ∧ a ≠ Hop3ProdRam.t 1 ∧ a ≠ Hop3ProdRam.t 2 ∧
          a ≠ Hop3ProdRam.t 3 ∧ a ≠ Hop3ProdRam.t 4) st0.mem st1.mem) :=
  execLeadsP_conseq
    (exec_emitP2ClaimAuth_with_bound (sp := sp) (claims := claims) (claimDig := claimDig)
      hpcOrd hspLo hspHi hClaimsLe hLenLe hSubs hcode)
    (fun _ h => h) (fun _ _ _ post => post.2)

/-- Tight congruence for `Hop3Phase1MemInv` ignoring Phase 2's `{nShards, nMsgs, totalClaims, t[0..9], hdrActive..}`. -/
theorem hop3Phase1MemInv_congr_p2 {mem1 mem2 : Nat → GoldilocksExt5}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta}
    (hAgree : MemAgreeOn (fun a =>
      Hop3ProdRam.prepCommit ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
      a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaims ∧
      ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) mem1 mem2)
    (hP1 : Hop3Phase1MemInv mem1 sys vkMeta) :
    Hop3Phase1MemInv mem2 sys vkMeta := by
  have hSub : ∀ a, Hop3ProdRam.prepCommit ≤ a → a < Hop3ProdRam.hdrActive →
      a ≠ Hop3ProdRam.nShards → a ≠ Hop3ProdRam.nMsgs → a ≠ Hop3ProdRam.totalClaims →
      ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10) → mem2 a = mem1 a :=
    fun a h1 h2 h3 h4 h5 h6 => hAgree a ⟨h1, h2, h3, h4, h5, h6⟩
  have hHi : ∀ a, Hop3ProdRam.circMeta ≤ a → a < Hop3ProdRam.hdrActive → mem2 a = mem1 a := fun a h1 h2 =>
    hSub a (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.circMeta at *; omega) h2
      (by unfold Hop3ProdRam.circMeta Hop3ProdRam.nShards at *; omega)
      (by unfold Hop3ProdRam.circMeta Hop3ProdRam.nMsgs at *; omega)
      (by unfold Hop3ProdRam.circMeta Hop3ProdRam.totalClaims Hop3ProdRam.totalClaimVals at *; omega)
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
          (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.totalClaims Hop3ProdRam.totalClaimVals; omega)
          (fun ⟨h1, _⟩ => by unfold Hop3ProdRam.prepCommit Hop3ProdRam.tBase at *; omega),
          hSub _ (by omega) (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.hdrActive; omega)
          (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.nShards; omega)
          (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.nMsgs; omega)
          (by unfold Hop3ProdRam.prepCommit Hop3ProdRam.totalClaims Hop3ProdRam.totalClaimVals; omega)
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
          DigestLimbsAt st1.mem (Hop3ProdRam.hdrS1Com + 16 * s) newHdr.stage1Commit ∧
          st1.mem (Hop3ProdRam.hdrNAct + s) = GoldilocksExt5.embed (Goldilocks.ofNat (activeIndices newHdr.active).length) ∧
          (∀ ci, ci < sys.circuits.size →
            st1.mem (Hop3ProdRam.hdrActive + s * Hop3ProdRam.maxCirc + ci) =
              GoldilocksExt5.embed (Goldilocks.ofNat (if newHdr.active.getD ci false then 1 else 0))) ∧
          (∀ pos (hp : pos < newHdr.logDegrees.size),
            st1.mem (Hop3ProdRam.hdrLogDeg + s * Hop3ProdRam.maxCirc + pos) =
              GoldilocksExt5.embed (Goldilocks.ofNat (newHdr.logDegrees[pos]'hp))) ∧
          (∀ i (_hi : i < newHdr.claims.size),
            st1.mem (Hop3ProdRam.claimArgoff + ccur0 + i) =
              GoldilocksExt5.embed (Goldilocks.ofNat (vcur0 + claimValOffset newHdr.claims i))) ∧
          (∀ i (hi : i < newHdr.claims.size),
            st1.mem (Hop3ProdRam.claimArglen + ccur0 + i) =
              GoldilocksExt5.embed (Goldilocks.ofNat (newHdr.claims[i]'hi).size)) ∧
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
  obtain ⟨fc, stD, hfc, hsc, hpcD, ⟨cls, hClsLe, hCvLe, hT1D, hT2D, hSPD, hB2D, hOffD, hCntD, hArgOffD, hArgLenD, hCvMemD, hFrD⟩, hrunD⟩ :=
    exec_emitP2ClLoop (pc := pc + 389) (s := s) (ccur0 := ccur0) (vcur0 := vcur0) (pcs := pcs)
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
  refine ⟨fn3, stn3,
    by clear * - hfi0 hfi1 hfi2 hfi3 hfi4 hfi5 hfa hfs0 hfs1 hfs2 hfs3 hfs4 hfl hfc hfn0 hfn1 hfn2 hfn3; omega,
    by clear * - hsi0 hsi1 hsi2 hsi3 hsi4 hsi5 hsa hss0 hss1 hss2 hss3 hss4 hsl hsc hsn0 hsn1 hsn2 hsn3; omega,
    hpcn3, ⟨⟨act, s1Com, lds, cls⟩, hActOk, hLdsOk, hClsLe, hCvLe,
      by rw [hmn3,memWrite_ne (by clear * -; unfold Hop3ProdRam.claimsOff Hop3ProdRam.t Hop3ProdRam.tBase; omega),hOffD],
      by rw [hmn3,memWrite_ne (by clear * -; unfold Hop3ProdRam.claimsCnt Hop3ProdRam.t Hop3ProdRam.tBase; omega),hCntD],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_,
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
  · intro i hi
    rw [hmn3, memWrite_ne (by clear * -; unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega)]
    exact hArgOffD i hi
  · intro i hi
    rw [hmn3, memWrite_ne (by clear * -; unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega)]
    exact hArgLenD i hi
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

/-- At most 128 rows and 512 values, plus the total-count word.
Each pushed field word receives the existing 208-handle allowance.
Finalization consumes another 26 handles. -/
theorem framed_claim_handle_bound {claims : Array (Array Goldilocks)}
    (rows : claims.size ≤ Hop3ProdRam.maxClaims)
    (values : (claims.toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals) :
    208 * (1 + claims.size + (claims.toList.flatMap Array.toList).length) + 26 ≤ 133354 := by
  unfold Hop3ProdRam.maxClaims at rows
  unfold Hop3ProdRam.maxClaimVals at values
  omega

private theorem auth_room {x y : Nat}
    (budget : 8 * (x + 133354) + 8 < Goldilocks.order) (cost : y + 26 ≤ 133354) :
    8 * (x + y + 26) + 8 < Goldilocks.order := by
  rw [Nat.add_assoc x y 26]
  exact Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.add_le_add_left cost x)) 8) budget

/-- Decode and authenticate the framed claim preimage. The bound uses
the actual number of rows and values in the returned preamble. -/
theorem exec_emitPhase2Claims_with_tables_sized {pc sp : Nat} {pcs : Hop3Phase2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {claimDig : Digest64}
    (hpcOrd : pc + 1113 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitPhase2Claims pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1113)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 133354) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun st0 st1 =>
        ∃ pre : BatchPreamble Goldilocks Digest64,
          (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat +
            208 * (1 + (flattenShardClaims pre.headers).size +
              ((flattenShardClaims pre.headers).toList.flatMap Array.toList).length) + 26 ∧
          Hop3Phase2ClaimsAt st1.mem pre.headers ∧
          Hop3Phase2MessagesAt st1.mem pre.messages ∧
          Hop3Phase2MemInv st1.mem sys pre ∧
          Hop3Phase1MemInv st1.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaims ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) st0.mem st1.mem) := by
  intro fuel st0 hpc ⟨hSP, hhOrd, hP1, hClaimDig⟩ hrun0
  have hlen := emitPhase2Claims_length pc pcs
  unfold emitPhase2Claims at hcode hlen; dsimp only at hcode hlen
  have ⟨p9, hcAuth, l9⟩ := codeAt_peel_p2c hcode hlen (nx := 784) (ny := 329) (emitP2ClaimAuth_length _ _)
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
  have ⟨hcSdLd1, hcSdStTot, _⟩ := codeAt_peel_p2c hcShDone (by simp [emitLoadAbs, emitStoreR0Abs, emitStoreAbs, emitSetReg]) (nx := 3) (ny := 5) (emitStoreR0Abs_len _)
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
      (∀ i (hi : i < (flattenShardClaims hs).size),
        st.mem (Hop3ProdRam.claimArgoff + i) =
          GoldilocksExt5.embed (Goldilocks.ofNat (claimValOffset (flattenShardClaims hs) i))) ∧
      (∀ i (hi : i < (flattenShardClaims hs).size),
        st.mem (Hop3ProdRam.claimArglen + i) =
          GoldilocksExt5.embed (Goldilocks.ofNat ((flattenShardClaims hs)[i]'hi).size)) ∧
      (∀ j (hj : j < ((flattenShardClaims hs).toList.flatMap Array.toList).length),
        st.mem (Hop3ProdRam.claimVals + j) = GoldilocksExt5.embed (((flattenShardClaims hs).toList.flatMap Array.toList)[j]'hj)) ∧
      Hop3ClaimRowsAt st.mem hs (flattenShardClaims hs).size
        ((flattenShardClaims hs).toList.flatMap Array.toList).length ∧
      MemAgreeOn ShFrame st0.mem st.mem
  let ShDone : VmState → Prop := fun st =>
    ∃ (hs : Array (ShardHeader Goldilocks Digest64)) (hsz : hs.size = S),
      (flattenShardClaims hs).size ≤ Hop3ProdRam.maxClaims ∧
      ((flattenShardClaims hs).toList.flatMap Array.toList).length ≤ Hop3ProdRam.maxClaimVals ∧
      st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
      st.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H ∧
      st.mem Hop3ProdRam.nShards = GoldilocksExt5.embed (Goldilocks.ofNat S) ∧
      st.mem (Hop3ProdRam.t 1) = GoldilocksExt5.embed (Goldilocks.ofNat (flattenShardClaims hs).size) ∧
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
      (∀ i (hi : i < (flattenShardClaims hs).size),
        st.mem (Hop3ProdRam.claimArgoff + i) =
          GoldilocksExt5.embed (Goldilocks.ofNat (claimValOffset (flattenShardClaims hs) i))) ∧
      (∀ i (hi : i < (flattenShardClaims hs).size),
        st.mem (Hop3ProdRam.claimArglen + i) =
          GoldilocksExt5.embed (Goldilocks.ofNat ((flattenShardClaims hs)[i]'hi).size)) ∧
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
    intro f st hpcL ⟨s, hs, hsSz, hsLe, hcLe, hvLe, hSPL, hB2L, hNsL, hT0L, hT1L, hT2L, hShsL, hArgOffL, hArgLenL, hCvL, hRowsL, hFrL⟩ hrunL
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
        by rw [hstg3], ⟨hs, hsSz, hcLe, hvLe, by rw [hmg3, hSPL], by rw [hmg3, hB2L], by rw [hmg3, hNsL], by rw [hmg3, hT1L],
          fun k hk => by rw [hmg3]; exact hShsL k hk,
          fun i hi => by rw [hmg3]; exact hArgOffL i hi,
          fun i hi => by rw [hmg3]; exact hArgLenL i hi,
          fun j hj => by rw [hmg3]; exact hCvL j hj,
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
          ⟨newHdr, hActOk, hLdsOk, hClsLe, hCvLe, hOff3, hCnt3, hS1Dig, hNAct3, hAct3, hLd3, hArgOff3, hArgLen3, hCv3, hSP3, hB23, hT03, hT13, hT23, hFrOne⟩,
          hrunn3⟩ :=
        exec_p2_one_shard (pc := pc) (s := s) (sp := sp)
          (ccur0 := (flattenShardClaims hs).size)
          (vcur0 := ((flattenShardClaims hs).toList.flatMap Array.toList).length)
          (pcs := pcs) (sys := sys) (vkMeta := vkMeta)
          (by clear * - hpcOrd; omega) hmemOrd (by omega) hspLo (by omega) hcLe hvLe hSubs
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
          hClsLe hCvLe hOff3 hCnt3 (Hop3ClaimSlicesAt.of_layout hArgOff3 hArgLen3 hCv3) hFrOneSt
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
          hT03, by rw [hFlatSz, hT13], by rw [hFlatValsLen, hT23], ?_, ?_, ?_, ?_, hRows3, ?_⟩, fun _ h => h, hrunn3⟩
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
      · intro i hi
        by_cases hilt : i < (flattenShardClaims hs).size
        · rw [flattenShardClaims_push, claimValOffset_append_lt hilt,
              hFrOneSt _ (by clear * -; unfold StdRam.APP_BASE Hop3ProdRam.claimArgoff; omega)
                (fun ⟨_, h⟩ => by clear * - h; unfold Hop3ProdRam.tBase Hop3ProdRam.claimArgoff at *; omega)
                (by clear * - hsLt hSLe8; unfold Hop3ProdRam.hdrNAct Hop3ProdRam.claimArgoff; omega)
                (by clear * - hsLt hSLe8 hncLe; unfold Hop3ProdRam.hdrActive Hop3ProdRam.claimArgoff Hop3ProdRam.maxCirc at *; omega)
                (by clear * - hsLt hSLe8; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.claimArgoff; omega)
                (by clear * - hsLt hSLe8 hActOk hncLe; have h1 : (activeIndices newHdr.active).length ≤ newHdr.active.size := by unfold activeIndices; exact (List.length_filter_le _ _).trans (by simp)
                    have h2 := hActOk.1; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.claimArgoff Hop3ProdRam.maxCirc at *; omega)
                (by clear * - hsLt hSLe8; unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimArgoff; omega)
                (by clear * - hsLt hSLe8; unfold Hop3ProdRam.claimsCnt Hop3ProdRam.claimArgoff; omega)
                (by clear * - hilt; omega)
                (by clear * - hClsLe hilt; unfold Hop3ProdRam.claimArgoff Hop3ProdRam.claimArglen Hop3ProdRam.maxClaims at *; omega)
                (by clear * - hClsLe hilt; unfold Hop3ProdRam.claimArgoff Hop3ProdRam.claimVals Hop3ProdRam.maxClaims at *; omega)]
          exact hArgOffL i hilt
        · have hi2 : i - (flattenShardClaims hs).size < newHdr.claims.size := by rw [hFlatSz] at hi; omega
          rw [flattenShardClaims_push, claimValOffset_append_ge (by omega),
              show Hop3ProdRam.claimArgoff + i = Hop3ProdRam.claimArgoff + (flattenShardClaims hs).size + (i - (flattenShardClaims hs).size) by omega]
          exact hArgOff3 (i - (flattenShardClaims hs).size) hi2
      · intro i hi
        by_cases hilt : i < (flattenShardClaims hs).size
        · have hElem : (flattenShardClaims (hs.push newHdr))[i]'hi = (flattenShardClaims hs)[i]'hilt := by
            simp only [flattenShardClaims_push]; exact Array.getElem_append_left hilt
          rw [hElem, hFrOneSt _ (by clear * -; unfold StdRam.APP_BASE Hop3ProdRam.claimArglen; omega)
                (fun ⟨_, h⟩ => by clear * - h; unfold Hop3ProdRam.tBase Hop3ProdRam.claimArglen at *; omega)
                (by clear * - hsLt hSLe8; unfold Hop3ProdRam.hdrNAct Hop3ProdRam.claimArglen; omega)
                (by clear * - hsLt hSLe8 hncLe; unfold Hop3ProdRam.hdrActive Hop3ProdRam.claimArglen Hop3ProdRam.maxCirc at *; omega)
                (by clear * - hsLt hSLe8; unfold Hop3ProdRam.hdrS1Com Hop3ProdRam.claimArglen; omega)
                (by clear * - hsLt hSLe8 hActOk hncLe; have h1 : (activeIndices newHdr.active).length ≤ newHdr.active.size := by unfold activeIndices; exact (List.length_filter_le _ _).trans (by simp)
                    have h2 := hActOk.1; unfold Hop3ProdRam.hdrLogDeg Hop3ProdRam.claimArglen Hop3ProdRam.maxCirc at *; omega)
                (by clear * - hsLt hSLe8; unfold Hop3ProdRam.claimsOff Hop3ProdRam.claimArglen; omega)
                (by clear * - hsLt hSLe8; unfold Hop3ProdRam.claimsCnt Hop3ProdRam.claimArglen; omega)
                (by clear * - hClsLe hilt; unfold Hop3ProdRam.claimArgoff Hop3ProdRam.claimArglen Hop3ProdRam.maxClaims at *; omega)
                (by clear * - hilt; omega)
                (by clear * - hClsLe hilt; unfold Hop3ProdRam.claimArglen Hop3ProdRam.claimVals Hop3ProdRam.maxClaims at *; omega)]
          exact hArgLenL i hilt
        · have hi2 : i - (flattenShardClaims hs).size < newHdr.claims.size := by rw [hFlatSz] at hi; omega
          have hElem : (flattenShardClaims (hs.push newHdr))[i]'hi = newHdr.claims[i - (flattenShardClaims hs).size]'hi2 := by
            simp only [flattenShardClaims_push]; rw [Array.getElem_append_right (by omega)]
          rw [hElem, show Hop3ProdRam.claimArglen + i = Hop3ProdRam.claimArglen + (flattenShardClaims hs).size + (i - (flattenShardClaims hs).size) by omega]
          exact hArgLen3 (i - (flattenShardClaims hs).size) hi2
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
      fun _ hk => by omega,
      fun _ hi => by simp [flattenShardClaims] at hi,
      fun _ hi => by simp [flattenShardClaims] at hi,
      fun _ hj => by simp [flattenShardClaims] at hj,
      fun _ hj => by simp at hj,
      fun a ⟨hApp, _, hNeNs, hNotT⟩ => by
        rw [hma7, memWrite_ne (fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
            memWrite_ne (fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
            memWrite_ne (fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)),
            hFra3 a ⟨by unfold Ram.ARG0 StdRam.APP_BASE at *; omega, by unfold Ram.ARG1 StdRam.APP_BASE at *; omega⟩,
            hma2, hma1.2, memWrite_ne hNeNs]⟩
  obtain ⟨fSh, stSh, hfSh, hsSh, hpcSh, ⟨hs, hsSz, hcLe, hvLe, hSPSh, hB2Sh, hNsSh, hT1Sh, hShsSh, hArgOffSh, hArgLenSh, hCvSh, hClaimsSh, hFrSh⟩, hrunSh⟩ :=
    execLeadsS_while (prog := prog) (pubIo := pubIo) (memSize := memSize) (tape := tape)
      (pcLoop := pc + 41) (pcExit := pc + 599) ShInv (fun _ s => ShDone s) hShStep fa7 sta7 hpca7 hShInv0 hruna7
  -- 3. Store `total_claims` (`t[1]` -> cell `2684`) (`pc + 599 .. pc + 607`):
  obtain ⟨fsd0, stsd0, hfsd0, hssd0, hpcsd0, hqsd0, hrunsd0⟩ := exec_emitLoadAbs (lt_ord_p2c (by decide)) hcSdLd1 fSh stSh hpcSh trivial hrunSh
  obtain ⟨fsd1, stsd1, hfsd1, hssd1, hpcsd1, hqsd1, hrunsd1⟩ := exec_emitStoreR0Abs (lt_ord_p2c (by decide)) hcSdStTot fsd0 stsd0 hpcsd0 trivial hrunsd0
  have hmsd1 : stsd1.mem = memWrite stSh.mem Hop3ProdRam.totalClaims
      (GoldilocksExt5.embed (Goldilocks.ofNat (flattenShardClaims hs).size)) := by
    rw [hqsd1, hqsd0, hT1Sh]; rfl
  -- 4. `p2_msg_loop` (`pc + 607 .. pc + 784`):
  obtain ⟨fM, stM, hfM, hsM, hpcM, ⟨msgs, hTablesM, hMsgsLe, hNmM, hSPM, hB2M, hFrM⟩, hrunM⟩ :=
    exec_emitP2MsgLoop_with_messages (pc := pc + 607) (pcs := pcs) (by clear * - hpcOrd; omega) hmemOrd hSubs hcMsg fsd1 stsd1 hpcsd1 trivial hrunsd1
  -- 5. Framed `p2_claim_auth` (`pc + 784 .. pc + 1113`):
  have hB2M' : stM.mem Ram.B2_NEXT_H = st0.mem Ram.B2_NEXT_H := by
    rw [hB2M, hmsd1, memWrite_ne (by decide), hB2Sh]
  have hSPM' : stM.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) := by
    rw [hSPM, hmsd1, memWrite_ne (by decide), hSPSh]
  have hTotM : stM.mem Hop3ProdRam.totalClaims =
      GoldilocksExt5.embed (Goldilocks.ofNat (flattenShardClaims hs).size) := by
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
        hmsd1, memWrite_ne (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.totalClaims Hop3ProdRam.totalClaimVals; omega),
        memWrite_ne (by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.totalClaims Hop3ProdRam.totalClaimVals; omega),
        hFrSh _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.pubClaimDig; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.hdrActive; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.nShards; omega,
          fun ⟨h1, _⟩ => by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.tBase at *; omega⟩,
        hFrSh _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.pubClaimDig; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.hdrActive; omega,
          by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.nShards; omega,
          fun ⟨h1, _⟩ => by unfold Hop3ProdRam.pubClaimDig Hop3ProdRam.tBase at *; omega⟩]
    exact hClaimDig w hw
  have hArgOffM : ∀ i (hi : i < (flattenShardClaims hs).size),
      stM.mem (Hop3ProdRam.claimArgoff + i) =
        GoldilocksExt5.embed (Goldilocks.ofNat (claimValOffset (flattenShardClaims hs) i)) := fun i hi => by
    have hOffLtMsg : Hop3ProdRam.claimArgoff + Hop3ProdRam.maxClaims ≤ Hop3ProdRam.msgArgoff := by decide
    have hAppOff : StdRam.APP_BASE ≤ Hop3ProdRam.claimArgoff := by decide
    have hNmLtOff : Hop3ProdRam.nMsgs < Hop3ProdRam.claimArgoff := by decide
    have hTBaseLtOff : Hop3ProdRam.tBase + 10 ≤ Hop3ProdRam.claimArgoff := by decide
    have hTotLtOff : Hop3ProdRam.totalClaims < Hop3ProdRam.claimArgoff := by decide
    rw [hFrM _ ⟨by clear * - hAppOff; omega, by clear * - hi hcLe hOffLtMsg; omega,
          by clear * - hNmLtOff; omega,
          by clear * - hTBaseLtOff; unfold Hop3ProdRam.t; omega,
          by clear * - hTBaseLtOff; unfold Hop3ProdRam.t; omega,
          by clear * - hTBaseLtOff; unfold Hop3ProdRam.t; omega,
          by clear * - hTBaseLtOff; unfold Hop3ProdRam.t; omega,
          by clear * - hTBaseLtOff; unfold Hop3ProdRam.t; omega⟩,
        hmsd1, memWrite_ne (by clear * - hTotLtOff; omega), hArgOffSh i hi]
  have hArgLenM : ∀ i (hi : i < (flattenShardClaims hs).size),
      stM.mem (Hop3ProdRam.claimArglen + i) =
        GoldilocksExt5.embed (Goldilocks.ofNat ((flattenShardClaims hs)[i]'hi).size) := fun i hi => by
    have hLenLtMsg : Hop3ProdRam.claimArglen + Hop3ProdRam.maxClaims ≤ Hop3ProdRam.msgArgoff := by decide
    have hAppLen : StdRam.APP_BASE ≤ Hop3ProdRam.claimArglen := by decide
    have hNmLtLen : Hop3ProdRam.nMsgs < Hop3ProdRam.claimArglen := by decide
    have hTBaseLtLen : Hop3ProdRam.tBase + 10 ≤ Hop3ProdRam.claimArglen := by decide
    have hTotLtLen : Hop3ProdRam.totalClaims < Hop3ProdRam.claimArglen := by decide
    rw [hFrM _ ⟨by clear * - hAppLen; omega, by clear * - hi hcLe hLenLtMsg; omega,
          by clear * - hNmLtLen; omega,
          by clear * - hTBaseLtLen; unfold Hop3ProdRam.t; omega,
          by clear * - hTBaseLtLen; unfold Hop3ProdRam.t; omega,
          by clear * - hTBaseLtLen; unfold Hop3ProdRam.t; omega,
          by clear * - hTBaseLtLen; unfold Hop3ProdRam.t; omega,
          by clear * - hTBaseLtLen; unfold Hop3ProdRam.t; omega⟩,
        hmsd1, memWrite_ne (by clear * - hTotLtLen; omega), hArgLenSh i hi]
  have hCvM : ∀ j (hj : j < ((flattenShardClaims hs).toList.flatMap Array.toList).length),
      (stM.mem (Hop3ProdRam.claimVals + j)).c0 = ((flattenShardClaims hs).toList.flatMap Array.toList)[j]'hj := fun j hj => by
    have hCvLtMsg : Hop3ProdRam.claimVals + Hop3ProdRam.maxClaimVals ≤ Hop3ProdRam.msgArgoff := by decide
    have hAppCv : StdRam.APP_BASE ≤ Hop3ProdRam.claimVals := by decide
    have hNmLtCv : Hop3ProdRam.nMsgs < Hop3ProdRam.claimVals := by decide
    have hTBaseLtCv : Hop3ProdRam.tBase + 10 ≤ Hop3ProdRam.claimVals := by decide
    have hTotLtCv : Hop3ProdRam.totalClaims < Hop3ProdRam.claimVals := by decide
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
    exec_emitP2ClaimAuth_with_bound (pc := pc + 784) (sp := sp) (pcs := pcs) (claims := flattenShardClaims hs) (claimDig := claimDig)
      (by clear * - hpcOrd; omega) hspLo hspHi hcLe hvLe hSubs hcAuth fM stM hpcM
      ⟨hSPM', hTotM,
       by rw [hB2M']; exact auth_room hhOrd (framed_claim_handle_bound hcLe hvLe),
       hDigM, hArgOffM, hArgLenM, hCvM⟩ hrunM
  let pre : BatchPreamble Goldilocks Digest64 := ⟨hs, msgs⟩
  have hFixedOk : Admissible.fixedActiveOk sys pre = true :=
    fixedActiveOk_of_shards sys pre (fun s hsLt => (hShsSh s (by simpa [pre, hsSz] using hsLt)).1)
  have hAgreeP2 : MemAgreeOn (fun a =>
      StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
      a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaims ∧
      ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) st0.mem stE.mem := by
    intro a ⟨hApp, hLtH, hNeNs, hNeNm, hNeTot, hNotT⟩
    rw [hFrE a ⟨hApp,
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega),
          fun h => hNotT (by rw [h]; unfold Hop3ProdRam.t Hop3ProdRam.tBase; omega)⟩,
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
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega⟩,
        hFrM a ⟨by unfold StdRam.APP_BASE Hop3ProdRam.hdrActive at *; omega, h2,
          by unfold Hop3ProdRam.nMsgs Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega,
          by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.hdrActive at *; omega⟩,
        hmsd1, memWrite_ne (by unfold Hop3ProdRam.totalClaims Hop3ProdRam.totalClaimVals Hop3ProdRam.hdrActive at *; omega)]
  have hClaimsE : Hop3Phase2ClaimsAt stE.mem pre.headers := by
    apply hClaimsSh.congr
    intro a ha
    exact hKeepHdrE a ((by decide : Hop3ProdRam.hdrActive ≤ Hop3ProdRam.claimsOff).trans ha.1) ha.2
  have hTablesE : Hop3Phase2MessagesAt stE.mem pre.messages :=
    hTablesM.congr (fun a ha => hFrE _ (by
      clear * - ha
      unfold Hop3ProdRam.msgArgoff at ha
      unfold StdRam.APP_BASE Hop3ProdRam.t Hop3ProdRam.tBase
      omega))
  have hP2E : Hop3Phase2MemInv stE.mem sys pre := by
    refine ⟨by simpa [pre, hsSz] using hSPos, by simpa [pre, hsSz] using hSLe8, hFixedOk,
      by rw [hFrE _ ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
             hFrM _ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
             hmsd1, memWrite_ne (by decide), hNsSh, ← hsSz],
      by rw [hFrE _ ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, hNmM], hMsgsLe, hcLe, hvLe,
      by rw [hFrE _ ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, hTotM],
      fun i hi => by
        rw [hFrE _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.claimArgoff; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArgoff; omega⟩]
        exact hArgOffM i hi,
      fun i hi => by
        rw [hFrE _ ⟨by unfold StdRam.APP_BASE Hop3ProdRam.claimArglen; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega,
              by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimArglen; omega⟩]
        exact hArgLenM i hi,
      ?_, ?_⟩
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
            by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega,
            by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega,
            by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega,
            by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega,
            by unfold Hop3ProdRam.t Hop3ProdRam.tBase Hop3ProdRam.claimVals; omega⟩]
      exact hCvM j hj
  exact ⟨fE, stE,
    by clear * - hfa0 hfa1 hfa2 hfa3 hfa4 hfa5 hfa6 hfa7 hfSh hfsd0 hfsd1 hfM hfE; omega,
    by clear * - hsa0 hsa1 hsa2 hsa3 hsa4 hsa5 hsa6 hsa7 hsSh hssd0 hssd1 hsM hsE; omega,
    by clear * - hpcE; omega,
    ⟨pre, by rw [hB2M'] at hNextE; exact hNextE, hClaimsE, hTablesE, hP2E, hP1E, hFixedOk, hClaimEq,
     by rw [hSPE, hSPM, hmsd1, memWrite_ne (by decide), hSPSh], hAgreeP2⟩, hrunE⟩

/-- The uniform allowance for all admitted preambles follows from the
data-dependent bound and the live cursor limits. -/
theorem exec_emitPhase2Claims_with_tables {pc sp : Nat} {pcs : Hop3Phase2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {claimDig : Digest64}
    (hpcOrd : pc + 1113 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitPhase2Claims pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1113)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 133354) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun st0 st1 =>
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 133354 ∧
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
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaims ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) st0.mem st1.mem) :=
  execLeadsP_conseq
    (exec_emitPhase2Claims_with_tables_sized (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig)
      hpcOrd hmemOrd hspLo hspHi hSubs hcode)
    (fun _ h => h) (fun _ _ _ post => by
      obtain ⟨pre, cost, claims, rest⟩ := post
      have cap := framed_claim_handle_bound claims.claims_le claims.values_le
      rw [Nat.add_assoc _ _ 26] at cost
      exact ⟨cost.trans (Nat.add_le_add_left cap _),pre,claims,rest⟩)

/-- Phase 2 retains the complete message tables for the very same preamble
as the shard and claim proofs, including through the final claim hash. -/
theorem exec_emitPhase2Claims_with_messages {pc sp : Nat} {pcs : Hop3Phase2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {claimDig : Digest64}
    (hpcOrd : pc + 1113 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitPhase2Claims pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1113)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 133354) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun st0 st1 =>
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 133354 ∧
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2MessagesAt st1.mem pre.messages ∧
          Hop3Phase2MemInv st1.mem sys pre ∧
          Hop3Phase1MemInv st1.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaims ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) st0.mem st1.mem) :=
  execLeadsP_conseq
    (exec_emitPhase2Claims_with_tables (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig)
      hpcOrd hmemOrd hspLo hspHi hSubs hcode)
    (fun _ h => h) (fun _ _ _ post => by
      obtain ⟨next, pre, _, rest⟩ := post
      exact ⟨next, pre, rest⟩)

/-- Phase 2 preserves the preamble and authenticated claim digest
while spending at most 133354 handles. -/
theorem exec_emitPhase2Claims_with_bound {pc sp : Nat} {pcs : Hop3Phase2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {claimDig : Digest64}
    (hpcOrd : pc + 1113 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitPhase2Claims pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1113)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 133354) + 8 < Goldilocks.order ∧
        Hop3Phase1MemInv st.mem sys vkMeta ∧
        DigestLimbsAt st.mem Hop3ProdRam.pubClaimDig claimDig)
      (fun st0 st1 =>
        (st1.mem Ram.B2_NEXT_H).c0.toNat ≤ (st0.mem Ram.B2_NEXT_H).c0.toNat + 133354 ∧
        ∃ pre : BatchPreamble Goldilocks Digest64,
          Hop3Phase2MemInv st1.mem sys pre ∧
          Hop3Phase1MemInv st1.mem sys vkMeta ∧
          Admissible.fixedActiveOk sys pre = true ∧
          v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig ∧
          st1.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
          MemAgreeOn (fun a =>
            StdRam.APP_BASE ≤ a ∧ a < Hop3ProdRam.hdrActive ∧
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaims ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) st0.mem st1.mem) :=
  execLeadsP_conseq
    (exec_emitPhase2Claims_with_messages (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig)
      hpcOrd hmemOrd hspLo hspHi hSubs hcode)
    (fun _ h => h) (fun _ _ _ post => by
      obtain ⟨next, pre, _, rest⟩ := post
      exact ⟨next, pre, rest⟩)

/-- **Certified Complete Phase 2 (`exec_emitPhase2Claims`, `1113` instrs, `4841..5954`):**
From `Hop3Phase1MemInv st0.mem sys vkMeta` and `DigestLimbsAt st0.mem pubClaimDig claimDig`,
ANY accepting execution constructs a concrete `pre : BatchPreamble Goldilocks Digest64` satisfying:
1. **`1 ≤ pre.headers.size ≤ 8`** and **`Admissible.fixedActiveOk sys pre = true`**,
2. All 4 P0/P1 degree/quotient/preprocessed-height bounds on every active circuit of every shard,
3. **`v7ClaimDigest64 (flattenShardClaims pre.headers) = claimDig`** (framed `DOM_V7_CLAIM = 25`),
4. **`Hop3Phase1MemInv st1.mem sys vkMeta`** and **`Hop3Phase2MemInv st1.mem sys pre`** (ready for Phase 3!),
   while preserving `v7VkDig` and `pubInnerVk`! -/
theorem exec_emitPhase2Claims {pc sp : Nat} {pcs : Hop3Phase2SubPcs}
    {sys : System Goldilocks Digest64} {vkMeta : V7VkDigestMeta} {claimDig : Digest64}
    (hpcOrd : pc + 1113 < Goldilocks.order)
    (hmemOrd : memSize + 40000 < Goldilocks.order)
    (hspLo : Ram.CALL_STACK_BASE ≤ sp) (hspHi : sp + 5 < Ram.CALL_STACK_BASE + 32)
    (hSubs : Hop3Phase2SubsCode prog pcs)
    (hcode : CodeAt prog pc (emitPhase2Claims pc pcs)) :
    ExecLeadsP prog pubIo memSize tape pc (pc + 1113)
      (fun st =>
        st.mem Ram.SP = GoldilocksExt5.embed (Goldilocks.ofNat sp) ∧
        8 * ((st.mem Ram.B2_NEXT_H).c0.toNat + 140000) + 8 < Goldilocks.order ∧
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
            a ≠ Hop3ProdRam.nShards ∧ a ≠ Hop3ProdRam.nMsgs ∧ a ≠ Hop3ProdRam.totalClaims ∧
            ¬ (Hop3ProdRam.tBase ≤ a ∧ a < Hop3ProdRam.tBase + 10)) st0.mem st1.mem) :=
  execLeadsP_conseq
    (exec_emitPhase2Claims_with_bound (sys := sys) (vkMeta := vkMeta) (claimDig := claimDig)
      hpcOrd hmemOrd hspLo hspHi hSubs hcode)
    (fun _ h => ⟨h.1, Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 8
      (Nat.add_le_add_left (by decide : 133354 ≤ 140000) _)) 8) h.2.1,h.2.2⟩)
    (fun _ _ _ post => post.2)

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Hop3Phase2MemInv.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hop3Phase2MemInv.congr

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.framed_claim_handle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms framed_claim_handle_bound

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.exec_emitPhase2Claims_with_tables_sized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exec_emitPhase2Claims_with_tables_sized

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
