import CertiFriP3.Compact
import CertiFriProofs.P3.WireZkRoundTrip

/-!
# Round trip of the batch encoder

`decodeBatch` reads back what `encodeBatch` (`CertiFriP3/Compact.lean`) writes, for every batch
whose lengths fit a `u64` and whose heights and log-arities fit a byte (`batchWireOk`):

* `decodeBatch_encodeBatch`: `decodeBatch (encodeBatch b) = some b`, from the round trip of the
  generic batch codec at the transparent Merkle multi-proofs (`P3/WireZkRoundTrip.lean`);
* `decodeBatch_compactToBatchBytes`: the batch the one-shard verifier of compact bytes checks is
  the batch of one shard the bytes describe (`compactBatchOf`).
-/

namespace CertiFri.P3.Wire

open CertiFri CertiFri.Stark Decoder

theorem lenOk_spec {n : Nat} (h : lenOk n = true) : n < 18446744073709551616 := by
  simpa [lenOk] using h

/-- The batch decoder is the generic batch decoder at the transparent Merkle multi-proofs. -/
theorem batch_eq_batchWith : batch = batchWith prunedPaths := rfl

theorem roundOk_of_roundWireOk {r : Array (Array (Array GoldilocksExt3))}
    (h : roundWireOk r = true) : RoundOk r := by
  simp only [roundWireOk, Bool.and_eq_true, Array.all_eq_true', lenOk, decide_eq_true_eq] at h
  exact ⟨h.1, fun m hm => ⟨(h.2 m hm).1, fun row hrow =>
    ⟨(h.2 m hm).2 row hrow, fun _ _ => trivial⟩⟩⟩

/-- `shardProofWireOkWith` gives the wire conditions of the generic shard codec. -/
theorem shardProofWireOkWith_spec {P : Type} {ok : P → Bool} {okP : P → Prop}
    (hok : ∀ x, ok x = true → okP x) {p : Proof Goldilocks GoldilocksExt3 Digest P P}
    (h : shardProofWireOkWith ok p = true) : ShardProofWireOk okP p := by
  simp only [shardProofWireOkWith, Bool.and_eq_true, Array.all_eq_true', lenOk,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hacc⟩, hld⟩, hldv⟩, hcc⟩, hcp⟩, hio⟩, hiov⟩, hco⟩, hcov⟩, hfp⟩, hq⟩, hp⟩,
    h1⟩, h2⟩ := h
  refine ⟨⟨ha, fun _ _ => trivial⟩, ⟨hacc, fun _ _ => trivial⟩, ⟨hld, hldv⟩,
    ⟨⟨hcc, fun _ _ => trivial⟩, ⟨hcp, fun _ _ => trivial⟩, ⟨hio, fun o ho => ?_⟩,
      ⟨hco, fun s hs => ?_⟩, ⟨hfp, fun _ _ => trivial⟩⟩,
    roundOk_of_roundWireOk hq, roundOk_of_roundWireOk hp, roundOk_of_roundWireOk h1,
    roundOk_of_roundWireOk h2⟩
  · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hiov o ho
    exact ⟨⟨h₁, fun q hq => ⟨(h₂ q hq).1, fun row hrow =>
      ⟨(h₂ q hq).2 row hrow, fun _ _ => trivial⟩⟩⟩, hok _ h₃⟩
  · obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hcov s hs
    exact ⟨h₁, ⟨h₂, fun v hv => ⟨h₃ v hv, fun _ _ => trivial⟩⟩, hok _ h₄⟩

/-- `shardProofWireOk` gives the wire conditions of the transparent shard codec. -/
theorem shardProofWireOk_spec {p : ShardProof} (h : shardProofWireOk p = true) :
    ShardProofWireOk PrunedPathsWireOk p :=
  shardProofWireOkWith_spec (fun _ h => ⟨lenOk_spec h, fun _ _ => trivial⟩) h

/-- `batchWireOk` gives the wire conditions of the generic batch codec. -/
theorem batchWireOk_spec {b : Batch} (h : batchWireOk b = true) :
    BatchWireOk PrunedPathsWireOk b := by
  simp only [batchWireOk, Bool.and_eq_true, Array.all_eq_true', lenOk,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hh, hhs⟩, hm⟩, hms⟩, hp⟩, hps⟩ := h
  refine ⟨⟨hh, fun x hx => ?_⟩, ⟨hm, fun m hm' => hms m hm'⟩,
    ⟨hp, fun p hp' => shardProofWireOk_spec (hps p hp')⟩⟩
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := hhs x hx
  exact ⟨⟨h₁, fun _ _ => trivial⟩, ⟨h₂, h₃⟩, ⟨h₄, fun c hc => ⟨h₅ c hc, fun _ _ => trivial⟩⟩⟩

/-- **The batch decoder reads back the batch encoder.** -/
theorem decodeBatch_encodeBatch (b : Batch) (h : batchWireOk b = true) :
    decodeBatch (encodeBatch b) = some b := by
  unfold decodeBatch
  rw [batch_eq_batchWith]
  exact run_mk (batchWith_inverts prunedPaths_inverts b (batchWireOk_spec h) [])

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
    · by_cases hw : batchWireOk (oneShardBatch claims p) = true
      · simp only [hw, ↓reduceIte, Option.getD_some, decodeBatch_encodeBatch _ hw]
      · simp [hw, decodeBatch_empty]

end CertiFri.P3.Wire
