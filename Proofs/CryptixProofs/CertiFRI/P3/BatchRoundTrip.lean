import Cryptix.CertiFRI.P3.Compact
import CryptixProofs.CertiFRI.P3.WireZkRoundTrip

/-!
# Round trips of the batch proof codecs

The decoders of batch proofs (`decodeBatch`) and of batch proofs under stage-1 pinning
(`decodeBatchPinned`) read back what their encoders (`Cryptix/CertiFRI/P3/WireBatch.lean`) write, for every
proof that fits the wire (`Batch.wireOk`, `PinnedBatch.wireOk`). The transparent batch decoder is
the generic batch decoder of `Cryptix/CertiFRI/P3/WireZk.lean` at the transparent Merkle multi-proofs
(`batch_eq_batchWith`), so the round trips are those of `P3/WireZkRoundTrip.lean`
(`batchWith_inverts`), once the executable wire checks are read as its wire conditions
(`Batch.wireOk_spec`, `shardProofWireOkWith_spec`).

* `decodeBatch_encodeBatch`: `decodeBatch (encodeBatch b) = some b` when `b.wireOk = true`;
* `decodeBatchPinned_encodeBatchPinned`: `decodeBatchPinned (encodeBatchPinned pb) = some pb` when
  `pb.wireOk = true`;
* `decodeBatch_compactToBatchBytes`: the batch the one-shard verifier of compact bytes checks is
  the batch of one shard the bytes describe (`compactBatchOf`).
-/

namespace Cryptix.CertiFRI.P3.Wire

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Decoder

variable {α : Type}

/-! ## The executable wire checks as wire conditions -/

theorem vecOk_spec {ok : α → Bool} {okP : α → Prop} (hok : ∀ x, ok x = true → okP x)
    {xs : Array α} (h : vecOk ok xs = true) : VecOk okP xs := by
  simp only [vecOk, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at h
  exact ⟨h.1, fun x hx => hok x (h.2 x hx)⟩

theorem anyOk_spec (x : α) (_ : anyOk x = true) : AnyOk x := trivial

theorem byteOk_spec (n : Nat) (h : byteOk n = true) : n < 256 := by
  simpa [byteOk] using h

theorem openedRoundWireOk_spec {r : Array (Array (Array GoldilocksExt3))}
    (h : openedRoundWireOk r = true) : RoundOk r :=
  vecOk_spec (fun _ => vecOk_spec fun _ => vecOk_spec anyOk_spec) h

theorem prunedPathsWireOk_spec {p : PrunedPaths Digest} (h : prunedPathsWireOk p = true) :
    PrunedPathsWireOk p :=
  vecOk_spec anyOk_spec h

/-- `shardProofWireOkWith` gives the wire conditions of the generic shard codec. -/
theorem shardProofWireOkWith_spec {P : Type} {ok : P → Bool} {okP : P → Prop}
    (hok : ∀ x, ok x = true → okP x) {p : Proof Goldilocks GoldilocksExt3 Digest P P}
    (h : shardProofWireOkWith ok p = true) : ShardProofWireOk okP p := by
  simp only [shardProofWireOkWith, friProofWireOkWith, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hacc⟩, hld⟩, ⟨⟨⟨⟨hcc, hcp⟩, hio⟩, hco⟩, hfp⟩⟩, hq⟩, hp⟩, h1⟩, h2⟩ := h
  refine ⟨vecOk_spec anyOk_spec ha, vecOk_spec anyOk_spec hacc, vecOk_spec byteOk_spec hld,
    ⟨vecOk_spec anyOk_spec hcc, vecOk_spec anyOk_spec hcp, vecOk_spec (fun o ho => ?_) hio,
      vecOk_spec (fun s hs => ?_) hco, vecOk_spec anyOk_spec hfp⟩,
    openedRoundWireOk_spec hq, openedRoundWireOk_spec hp, openedRoundWireOk_spec h1,
    openedRoundWireOk_spec h2⟩
  · simp only [batchOpeningWireOkWith, Bool.and_eq_true] at ho
    exact ⟨vecOk_spec (fun _ => vecOk_spec fun _ => vecOk_spec anyOk_spec) ho.1, hok _ ho.2⟩
  · simp only [commitPhaseStepWireOkWith, Bool.and_eq_true] at hs
    exact ⟨byteOk_spec _ hs.1.1, vecOk_spec (fun _ => vecOk_spec anyOk_spec) hs.1.2,
      hok _ hs.2⟩

theorem shardHeaderWireOk_spec {h : ShardHeader Goldilocks Digest}
    (hw : shardHeaderWireOk h = true) : ShardHeaderWireOk h := by
  simp only [shardHeaderWireOk, Bool.and_eq_true] at hw
  exact ⟨vecOk_spec anyOk_spec hw.1.1, vecOk_spec byteOk_spec hw.1.2,
    vecOk_spec (fun _ => vecOk_spec anyOk_spec) hw.2⟩

theorem batchMessageWireOk_spec {m : BatchMessage Goldilocks} (h : batchMessageWireOk m = true) :
    MessageWireOk m :=
  (vecOk_spec (okP := AnyOk) anyOk_spec h).1

/-- `Batch.wireOk` gives the wire conditions of the generic batch codec. -/
theorem Batch.wireOk_spec {b : Batch} (h : b.wireOk = true) : BatchWireOk PrunedPathsWireOk b := by
  simp only [Batch.wireOk, Bool.and_eq_true] at h
  exact ⟨vecOk_spec (fun _ => shardHeaderWireOk_spec) h.1.1,
    vecOk_spec (fun _ => batchMessageWireOk_spec) h.1.2,
    vecOk_spec (fun _ => shardProofWireOkWith_spec fun _ => prunedPathsWireOk_spec) h.2⟩

/-! ## Round trips -/

/-- The batch decoder is the generic batch decoder at the transparent Merkle multi-proofs. -/
theorem batch_eq_batchWith : batch = batchWith prunedPaths := rfl

theorem batch_inverts : Inverts batch encBatch (fun b => b.wireOk = true) := by
  intro b h rest
  rw [batch_eq_batchWith]
  exact batchWith_inverts prunedPaths_inverts b (Batch.wireOk_spec h) rest

theorem pinnedBatch_inverts : Inverts pinnedBatch encPinnedBatch (fun pb => pb.wireOk = true) := by
  intro pb h rest
  simp only [PinnedBatch.wireOk, Bool.and_eq_true] at h
  simp only [pinnedBatch, encPinnedBatch, List.append_assoc, bind_enc batch_inverts h.1,
    bind_enc (vec_inverts' (vec_inverts' (vec_inverts' ext3_inverts)))
      (vecOk_spec (fun _ => vecOk_spec fun _ => vecOk_spec anyOk_spec) h.2)]
  rfl

/-- **The batch decoder reads back the batch encoder.** -/
theorem decodeBatch_encodeBatch {b : Batch} (h : b.wireOk = true) :
    decodeBatch (encodeBatch b) = some b :=
  run_mk (batch_inverts b h [])

/-- **The decoder of batches under stage-1 pinning reads back their encoder.** -/
theorem decodeBatchPinned_encodeBatchPinned {pb : PinnedBatch} (h : pb.wireOk = true) :
    decodeBatchPinned (encodeBatchPinned pb) = some pb :=
  run_mk (pinnedBatch_inverts pb h [])

theorem decodeBatch_empty : decodeBatch ByteArray.empty = none := rfl

/-- **The batch the one-shard verifier of compact bytes checks** is the batch of one shard the
bytes describe, whether or not they decode. -/
theorem decodeBatch_compactToBatchBytes (key : Key) (claimsBytes compactBytes : ByteArray) :
    (decodeBatch ((compactToBatchBytes key claimsBytes compactBytes).getD ByteArray.empty)).getD
        ⟨⟨#[], #[]⟩, #[]⟩ =
      compactBatchOf key claimsBytes compactBytes := by
  unfold compactToBatchBytes compactBatchOf
  rcases decodeClaims claimsBytes with _ | claims
  · simp [decodeBatch_empty]
  · rcases decodeCompactV6 key.compactShape compactBytes with _ | p
    · simp [decodeBatch_empty]
    · by_cases hw : (oneShardBatch claims p).wireOk = true
      · simp only [hw, ↓reduceIte, Option.getD_some, decodeBatch_encodeBatch hw]
      · simp [hw, decodeBatch_empty]

end Cryptix.CertiFRI.P3.Wire
