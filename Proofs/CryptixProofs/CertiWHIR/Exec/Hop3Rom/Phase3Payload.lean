import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Claims
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Header

/-! # Exact pending bytes before the first batch challenge

Match the bytes emitted by the shape, header and claim loops to the
installed batch verifier's observation list. The shard count uses a
machine word directly, so its equality with a field encoding requires
that the count lie below the field order.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Cryptix.CertiWHIR.Exec.Hop3Rom

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Blake2b Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air
open Cryptix.CertiWHIR.Exec.Ext5AirSound Cryptix.CertiWHIR.Exec.Hop4AirSound
open Cryptix.CertiWHIR.Exec.WhirVerSchedule (pushDigest64_empty_eq_toBytes)
open private prefix_length from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Observe
open private ObserveVk.pending_length from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Vk
open private Shape.pending Shape.count_size Shape.payload_size
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Shape
open private Messages.cast_nat Messages.valid Messages.enc_length_all
  from CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase3Messages

variable {m : Nat → GoldilocksExt5} {sys : System Goldilocks Digest64}
  {vkMeta : V7VkDigestMeta} {pre : BatchPreamble Goldilocks Digest64}

namespace Messages

private abbrev ObservationV7 := Observation Goldilocks GoldilocksExt5 Digest64

private def bytesFor : ObservationV7 → List UInt8
  | .base x => Wire.encFelt x
  | .digest d => d.toBytes.data.toList
  | .ext e => (e.pushBytes ByteArray.empty).data.toList

private theorem pending_one (c : V7BatchChState) (ok : c.ok = true) (o : ObservationV7) :
    (v7BatchChallenger.observe c o).inner.pending.data.toList =
      c.inner.pending.data.toList ++ bytesFor o := by
  cases o with
  | base x =>
    simp only [v7BatchChallenger,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      V7Challenger.observeBase,V7Challenger.observeBytes,ByteArray.data_append,Array.toList_append]
    exact congrArg (c.inner.pending.data.toList ++ ·)
      (pushWord64_eq_append_encU64 ByteArray.empty x.val)
  | digest d =>
    simp only [v7BatchChallenger,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      V7Challenger.observeDigest64,V7Challenger.observeBytes,ByteArray.data_append,Array.toList_append,
      pushDigest64_empty_eq_toBytes,bytesFor]
  | ext e =>
    simp only [v7BatchChallenger,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      V7Challenger.observeExt5,V7Challenger.observeBytes,ByteArray.data_append,Array.toList_append,
      bytesFor]

private theorem pending_all (c : V7BatchChState) (ok : c.ok = true) (os : List ObservationV7) :
    (v7BatchChallenger.observeAll c os).inner.pending.data.toList =
      c.inner.pending.data.toList ++ os.flatMap bytesFor := by
  induction os generalizing c with
  | nil => simp [Challenger.observeAll]
  | cons o os ih =>
    have next : (v7BatchChallenger.observe c o).ok = true := Messages.valid c ok [o]
    change (v7BatchChallenger.observeAll (v7BatchChallenger.observe c o) os).inner.pending.data.toList = _
    rw [ih _ next,pending_one c ok,List.flatMap_cons,List.append_assoc]

private theorem fixed (sys : System Goldilocks Digest64) :
    (fixedMessage sys).flatMap bytesFor = Header.prepBytes sys := by
  unfold fixedMessage Header.prepBytes
  cases sys.preprocessedCommit <;> simp [bytesFor]

private theorem flags (h : ShardHeader Goldilocks Digest64) :
    (activeMessage h.active).flatMap bytesFor = Header.activeBytes h := by
  have bit (b : Bool) : (if b then (1 : Goldilocks) else 0) =
      Goldilocks.ofNat (if b then 1 else 0) := by cases b <;> rfl
  simp only [activeMessage,Header.activeBytes,Header.activeWords,Array.toList_map,
    List.flatMap_map,bytesFor,bit]

private theorem degrees (h : ShardHeader Goldilocks Digest64) :
    (observeNat h.logDegrees.size :: h.logDegrees.toList.map observeNat).flatMap bytesFor =
      Header.logBytes h := by
  simp only [List.flatMap_cons,observeNat,Header.logBytes,Header.logWords,Array.toList_map,
    List.flatMap_map,bytesFor,Messages.cast_nat]

private theorem claims (xs : Array (Array Goldilocks)) :
    (claimsMessage xs).flatMap bytesFor =
      Wire.encFelt (Goldilocks.ofNat xs.size) ++ ClaimRows.payload xs := by
  simp only [claimsMessage,observeNat,List.flatMap_cons,List.flatMap_assoc,List.flatMap_map,
    bytesFor,Messages.cast_nat,ClaimRows.payload]
  rfl

private def shard (h : ShardHeader Goldilocks Digest64) : List ObservationV7 :=
  activeMessage h.active ++ [.digest h.stage1Commit] ++
    observeNat h.logDegrees.size :: h.logDegrees.toList.map observeNat ++ claimsMessage h.claims

private theorem shard_bytes (h : ShardHeader Goldilocks Digest64) :
    (shard h).flatMap bytesFor = Header.beforeClaims h ++ ClaimRows.payload h.claims := by
  rw [shard,List.flatMap_append,List.flatMap_append,List.flatMap_append,flags,degrees,claims]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,bytesFor,
    Header.beforeClaims,List.append_assoc]

/-- The observations preceding the message loop yield exactly the bytes
produced by the executed shape, header and claim loops, in shard order. -/
theorem beforeMessages_eq (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (d : Digest64)
    (small : pre.headers.size < Goldilocks.order) :
    (beforeMessages sys pre d).inner.pending.data.toList =
      (Shape.afterShape sys d).inner.pending.data.toList ++ Header.startBytes sys pre ++
      pre.headers.toList.flatMap (fun h => Header.beforeClaims h ++ ClaimRows.payload h.claims) := by
  have ok : (Shape.afterShape sys d).ok = true := Messages.valid _ (by rfl) _
  have count : bytesFor (observeNat pre.headers.size) = Wire.encU64 pre.headers.size := by
    rw [observeNat,bytesFor,Messages.cast_nat]
    change Wire.encU64 (Goldilocks.ofNat pre.headers.size).toNat = _
    rw [gl_toNat_ofNat_of_lt small]
  rw [beforeMessages,headers,List.append_assoc,Challenger.observeAll,List.foldl_append]
  change (v7BatchChallenger.observeAll (Shape.afterShape sys d)
    (fixedMessage sys ++ observeNat pre.headers.size :: pre.headers.toList.flatMap shard)
    ).inner.pending.data.toList = _
  rw [pending_all _ ok,List.flatMap_append,fixed,List.flatMap_cons,count,List.flatMap_assoc]
  simp only [Header.startBytes,shard_bytes,List.append_assoc]

end Messages

namespace Messages

private theorem rows_flatten (hs : Array (ShardHeader Goldilocks Digest64)) :
    hs.toList.flatMap (fun h => ClaimRows.payload h.claims) =
      ClaimRows.payload (flattenShardClaims hs) := by
  have fold (ls : List (ShardHeader Goldilocks Digest64)) (acc : Array (Array Goldilocks)) :
      ClaimRows.payload (ls.foldl (fun a h => a ++ h.claims) acc) =
        ClaimRows.payload acc ++ ls.flatMap (fun h => ClaimRows.payload h.claims) := by
    induction ls generalizing acc with
    | nil => simp
    | cons h ls ih =>
      rw [List.foldl_cons,ih,List.flatMap_cons]
      simp only [ClaimRows.payload,Array.toList_append,List.flatMap_append,List.append_assoc]
  rw [flattenShardClaims,← Array.foldl_toList,fold]
  rfl

private theorem split_length (hs : List (ShardHeader Goldilocks Digest64)) :
    (hs.flatMap (fun h => Header.beforeClaims h ++ ClaimRows.payload h.claims)).length =
      (hs.flatMap Header.beforeClaims).length +
        (hs.flatMap (fun h => ClaimRows.payload h.claims)).length := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.flatMap_cons,List.length_append,ih]
    omega

private theorem aligned_start (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) :
    (Header.startBytes sys pre).length % 8 = 0 := by
  rw [Header.startBytes,List.length_append,Header.prepBytes]
  cases sys.preprocessedCommit with
  | none =>
    change (0 + 8) % 8 = 0
    decide
  | some d =>
    change (d.toBytes.data.toList.length + 8) % 8 = 0
    rw [Digest64.toBytes_length]

private theorem enc_len (x : Goldilocks) : (Wire.encFelt x).length = 8 := rfl

private theorem aligned_header (h : ShardHeader Goldilocks Digest64) :
    (Header.beforeClaims h).length % 8 = 0 := by
  simp only [Header.beforeClaims,Header.activeBytes,Header.logBytes,List.length_append,
    Messages.enc_length_all,Digest64.toBytes_length,enc_len]
  omega

private theorem header_bounds (hs : List (ShardHeader Goldilocks Digest64))
    (bounded : ∀ h ∈ hs, (Header.beforeClaims h).length ≤ 592) :
    (hs.flatMap Header.beforeClaims).length ≤ 592 * hs.length ∧
    (hs.flatMap Header.beforeClaims).length % 8 = 0 := by
  induction hs with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons h hs ih =>
    obtain ⟨cap,align⟩ := ih (fun x hx => bounded _ (List.mem_cons_of_mem _ hx))
    have first := bounded h List.mem_cons_self
    have word := aligned_header h
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

/-- Exact pending length, counting every claim once across the entire batch. -/
theorem beforeMessages_length (p1 : Hop3Phase1MemInv m sys vkMeta)
    (p2 : Hop3Phase2MemInv m sys pre) (d : Digest64) :
    (beforeMessages sys pre d).inner.pending.data.toList.length =
      96 + 56 * sys.circuits.size + (Header.startBytes sys pre).length +
        ((pre.headers.toList.flatMap Header.beforeClaims).length +
          8 * ClaimRows.words (flattenShardClaims pre.headers)) := by
  rw [beforeMessages_eq _ _ d (p2.shards_le.trans_lt (by decide)),List.length_append,
    List.length_append,Shape.pending,List.length_append,Shape.count_size p1,
    Shape.payload_size,Array.length_toList,split_length,rows_flatten,ClaimRows.payload_length]

private theorem before_bounds (p1 : Hop3Phase1MemInv m sys vkMeta)
    (p2 : Hop3Phase2MemInv m sys pre) (rows : Hop3Phase2ClaimsAt m pre.headers) (d : Digest64) :
    let n := (beforeMessages sys pre d).inner.pending.data.toList.length
    96 ≤ n ∧ n ≤ 11816 ∧ n % 8 = 0 := by
  have size := Header.startBytes_bound sys pre
  have start := aligned_start sys pre
  obtain ⟨shards,align⟩ := header_bounds pre.headers.toList (by
    intro h hh
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp (show h ∈ pre.headers from by simpa using hh)
    exact Header.beforeClaims_bound p1 p2 hi)
  have nc := p1.ncirc_le
  have ns : pre.headers.toList.length ≤ 8 := by rw [Array.length_toList]; exact p2.shards_le
  have nr := rows.claims_le
  have nv := rows.values_le
  unfold Hop3ProdRam.maxClaims at nr
  unfold Hop3ProdRam.maxClaimVals at nv
  unfold Hop3ProdRam.maxCirc at nc
  dsimp only
  rw [beforeMessages_length p1 p2,ClaimRows.words]
  omega

/-- The pre-sample message loop starts with a bounded pending byte array. -/
theorem beforeMessages_length_le (p1 : Hop3Phase1MemInv m sys vkMeta)
    (p2 : Hop3Phase2MemInv m sys pre) (rows : Hop3Phase2ClaimsAt m pre.headers) (d : Digest64) :
    (beforeMessages sys pre d).inner.pending.data.toList.length ≤ 11816 :=
  (before_bounds p1 p2 rows d).2.1

private theorem batch_bounds (p1 : Hop3Phase1MemInv m sys vkMeta)
    (p2 : Hop3Phase2MemInv m sys pre) (rows : Hop3Phase2ClaimsAt m pre.headers)
    (msgs : Hop3Phase2MessagesAt m pre.messages) (d : Digest64) :
    let n := (v7BatchChallenger.observeAll (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d)
        (batchFirstMessage sys pre)).inner.pending.data.toList.length
    96 ≤ n ∧ n ≤ 14896 ∧ n % 8 = 0 := by
  obtain ⟨lower,upper,align⟩ := before_bounds p1 p2 rows d
  have cap := words_le msgs
  dsimp only
  rw [pending_eq,List.length_append,payload_length]
  omega

/-- The full message payload fits in the absorb stream before sampling. -/
theorem batch_length_le (p1 : Hop3Phase1MemInv m sys vkMeta)
    (p2 : Hop3Phase2MemInv m sys pre) (rows : Hop3Phase2ClaimsAt m pre.headers)
    (msgs : Hop3Phase2MessagesAt m pre.messages) (d : Digest64) :
    (v7BatchChallenger.observeAll (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d)
      (batchFirstMessage sys pre)).inner.pending.data.toList.length ≤ 14896 :=
  (batch_bounds p1 p2 rows msgs d).2.1

end Messages

namespace Messages

/-- The header and message counts discharge the length premise of the
actual final loop independently of the execution of earlier observations. -/
theorem batch_room (p1 : Hop3Phase1MemInv m sys vkMeta)
    (p2 : Hop3Phase2MemInv m sys pre) (rows : Hop3Phase2ClaimsAt m pre.headers)
    (msgs : Hop3Phase2MessagesAt m pre.messages) (d : Digest64) :
    72 + (beforeMessages sys pre d).inner.pending.data.toList.length +
      8 * words pre.messages < 2^32 := by
  have cap := batch_length_le p1 p2 rows msgs d
  rw [pending_eq,List.length_append,payload_length] at cap
  omega

/-- After the complete first message the stream contains at least one
non-final block and ends at a word boundary. The stream includes the
72-byte round and state prefix in addition to the verifier's pending bytes. -/
theorem buffer {tape : VmTape} {d : Digest64} {out : Nat → GoldilocksExt5}
    (p1 : Hop3Phase1MemInv m sys vkMeta)
    (p2 : Hop3Phase2MemInv m sys pre) (rows : Hop3Phase2ClaimsAt m pre.headers)
    (msgs : Hop3Phase2MessagesAt m pre.messages)
    (state : Hop3Phase3Absorbing tape out sys.fri
      (v7BatchChallenger.observeAll (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d)
        (batchFirstMessage sys pre)).inner.pending.data.toList) :
    let n := 72 + (v7BatchChallenger.observeAll (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d)
        (batchFirstMessage sys pre)).inner.pending.data.toList.length
    168 ≤ n ∧ n ≤ 14968 ∧ n % 8 = 0 ∧
    out Ram.BLK_TOTAL_BYTES = GoldilocksExt5.embed (Goldilocks.ofNat n) ∧
    out Ram.BLK_IS_FIRST = GoldilocksExt5.embed (Goldilocks.ofNat 0) ∧
    out Ram.BLK_WORD_IDX = GoldilocksExt5.embed (Goldilocks.ofNat ((n-128*b2NumFull n)/8)) ∧
    out Ram.BLK_BYTE_IN_WORD = GoldilocksExt5.embed (Goldilocks.ofNat 0) := by
  obtain ⟨lower,upper,align⟩ := batch_bounds p1 p2 rows msgs d
  intro n
  have bound : 168 ≤ n ∧ n ≤ 14968 ∧ n % 8 = 0 := by unfold n; omega
  have full : b2NumFull n ≠ 0 := by
    unfold b2NumFull
    split <;> omega
  have offset : (n - 128 * b2NumFull n) % 8 = 0 := by omega
  obtain ⟨_,_,total,first,_,index,rest,_⟩ := state.stream
  rw [List.length_append,prefix_length] at total first index rest
  rw [ite_eq_right full] at first
  rw [offset] at rest
  exact ⟨bound.1,bound.2.1,bound.2.2,total,first,index,rest⟩

end Messages

namespace Messages

private def initialFields (fri : FriParams) (c : V7BatchChState) : Prop :=
  c.ok = true ∧
  c.inner.state = (V7Challenger.init (v7BatchSeedBytes 0 fri)
    .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch).state ∧
  c.inner.round = 0 ∧ c.inner.squeezeCtr = 0 ∧
  c.inner.absorbDomain = .v7TranscriptAbsorbBatch ∧
  c.inner.squeezeDomain = .v7TranscriptSqueezeBatch ∧
  c.inner.outWords = #[] ∧ c.inner.outPos = 8

private theorem preserve_fields {fri : FriParams} {c : V7BatchChState}
    (init : initialFields fri c) (os : List ObservationV7) :
    initialFields fri (v7BatchChallenger.observeAll c os) := by
  induction os generalizing c with
  | nil => exact init
  | cons o os ih =>
    apply ih (c := v7BatchChallenger.observe c o)
    obtain ⟨ok,state,round,ctr,absorb,squeeze,_,_⟩ := init
    cases o <;>
      simp only [v7BatchChallenger,ok,Bool.not_true,Bool.false_eq_true,↓reduceIte] <;>
      exact ⟨rfl,state,round,ctr,absorb,squeeze,rfl,rfl⟩

/-- Before the first squeeze the installed batch challenger still uses its
initial state and domains. Its initial protocol words and key digest ensure
a nonempty pending buffer for every preamble. -/
theorem before_sample (sys : System Goldilocks Digest64)
    (pre : BatchPreamble Goldilocks Digest64) (d : Digest64) :
    let c := v7BatchChallenger.observeAll (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d)
      (batchFirstMessage sys pre)
    c.ok = true ∧
    c.inner.state = (V7Challenger.init (v7BatchSeedBytes 0 sys.fri)
      .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch).state ∧
    c.inner.round = 0 ∧ c.inner.squeezeCtr = 0 ∧
    c.inner.absorbDomain = .v7TranscriptAbsorbBatch ∧
    c.inner.squeezeDomain = .v7TranscriptSqueezeBatch ∧
    c.inner.outWords = #[] ∧ c.inner.outPos = 8 ∧ c.inner.pending.size ≠ 0 := by
  have init : initialFields sys.fri (v7BatchInit (v7BatchSeedBytes 0 sys.fri) d) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨ok,state,round,ctr,absorb,squeeze,words,pos⟩ :=
    preserve_fields init (batchFirstMessage sys pre)
  refine ⟨ok,state,round,ctr,absorb,squeeze,words,pos,?_⟩
  have n := congrArg List.length (pending_all _ init.1 (batchFirstMessage sys pre))
  rw [List.length_append,ObserveVk.pending_length,Array.length_toList] at n
  exact ne_of_gt (Nat.lt_of_lt_of_eq (Nat.add_pos_left (by decide : 0 < 88) _) n.symm)

end Messages

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.beforeMessages_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Messages.beforeMessages_eq

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.beforeMessages_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Messages.beforeMessages_length

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.beforeMessages_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Messages.beforeMessages_length_le

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.batch_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Messages.batch_length_le

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.batch_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Messages.batch_room

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Messages.buffer

/-- info: 'Cryptix.CertiWHIR.Exec.Hop3Rom.Messages.before_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Messages.before_sample

end Cryptix.CertiWHIR.Exec.Hop3Rom
