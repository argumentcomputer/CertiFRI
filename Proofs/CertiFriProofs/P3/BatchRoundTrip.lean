import CertiFriP3.Compact
import CertiFriProofs.P3.WireRoundTrip

/-!
# Round trip of the batch encoder

`decodeBatch` reads back what `encodeBatch` (`CertiFriP3/Compact.lean`) writes, for every batch
whose lengths fit a `u64` and whose heights and log-arities fit a byte (`batchWireOk`):

* `decodeBatch_encodeBatch`: `decodeBatch (encodeBatch b) = some b`;
* `decodeBatch_compactToBatchBytes`: the batch the one-shard verifier of compact bytes checks is the
  batch of one shard the bytes describe (`compactBatchOf`).
-/

namespace CertiFri.P3.Wire

open CertiFri CertiFri.Stark Decoder

theorem lenOk_spec {n : Nat} (h : lenOk n = true) : n < 18446744073709551616 := by
  simpa [lenOk] using h

theorem bool_inverts : Inverts bool encBool (fun _ => True) := by
  intro b _ rest
  cases b <;> rfl

theorem cap1_inverts : Inverts cap1 encCap1 (fun _ => True) := by
  intro d _ rest
  simp only [cap1, encCap1, List.append_assoc,
    bind_enc u64_inverts (by decide : (1 : Nat) < 18446744073709551616)]
  exact digest_inverts d trivial rest

theorem prunedPaths_inverts :
    Inverts prunedPaths encPrunedPaths (fun p => p.siblingHashes.size < 18446744073709551616) := by
  intro p h rest
  simp only [prunedPaths, encPrunedPaths,
    bind_enc (vec_inverts digest_inverts) ⟨h, fun _ _ => trivial⟩]
  rfl

theorem openedRound_inverts :
    Inverts openedRound encOpenedRound (fun r => roundWireOk r = true) := by
  intro r h rest
  simp only [roundWireOk, Bool.and_eq_true, Array.all_eq_true'] at h
  exact vec_inverts (vec_inverts (vec_inverts ext3_inverts)) r
    ⟨lenOk_spec h.1, fun m hm => ⟨lenOk_spec (h.2 m hm).1, fun row hrow =>
      ⟨lenOk_spec ((h.2 m hm).2 row hrow), fun _ _ => trivial⟩⟩⟩ rest

theorem option_none {α : Type} (p : Decoder α) (rest : List UInt8) :
    option p (encU8 0 ++ rest) = some (none, rest) := by
  unfold option
  rw [bind_apply, u8_inverts 0 (by decide) rest]
  rfl

theorem option_some {α : Type} {p : Decoder α} {a : α} {bs rest : List UInt8}
    (hp : p bs = some (a, rest)) : option p (encU8 1 ++ bs) = some (some a, rest) := by
  unfold option
  rw [bind_apply, u8_inverts 1 (by decide) bs]
  simp only [Nat.one_ne_zero, ↓reduceIte]
  rw [bind_apply, hp]
  rfl

theorem preprocessedRound_inverts :
    Inverts preprocessedRound encPreprocessedRound (fun r => roundWireOk r = true) := by
  intro r h rest
  unfold preprocessedRound
  by_cases h0 : r.size = 0
  · have hr : r = #[] := Array.eq_empty_of_size_eq_zero h0
    subst hr
    have he : encPreprocessedRound #[] = encU8 0 := rfl
    rw [he, bind_apply, option_none]
    rfl
  · have he : encPreprocessedRound r = encU8 1 ++ encOpenedRound r := by
      simp only [encPreprocessedRound, h0, ↓reduceIte]
    rw [he, List.append_assoc, bind_apply, option_some (openedRound_inverts r h rest)]
    simp only [h0, ↓reduceIte]
    rfl

theorem batchOpening_inverts : Inverts batchOpening encBatchOpening (fun o =>
    o.openedValues.size < 18446744073709551616 ∧
      (∀ q ∈ o.openedValues, q.size < 18446744073709551616 ∧
        ∀ row ∈ q, row.size < 18446744073709551616) ∧
      o.openingProof.siblingHashes.size < 18446744073709551616) := by
  intro o h rest
  simp only [batchOpening, encBatchOpening, List.append_assoc,
    bind_enc (vec_inverts (vec_inverts (vec_inverts felt_inverts)))
      ⟨h.1, fun q hq => ⟨(h.2.1 q hq).1, fun row hrow =>
        ⟨(h.2.1 q hq).2 row hrow, fun _ _ => trivial⟩⟩⟩,
    bind_enc prunedPaths_inverts h.2.2]
  rfl

theorem commitPhaseStep_inverts : Inverts commitPhaseStep encCommitPhaseStep (fun s =>
    s.logArity < 256 ∧ s.siblingValues.size < 18446744073709551616 ∧
      (∀ v ∈ s.siblingValues, v.size < 18446744073709551616) ∧
      s.openingProof.siblingHashes.size < 18446744073709551616) := by
  intro s h rest
  simp only [commitPhaseStep, encCommitPhaseStep, List.append_assoc, bind_enc u8_inverts h.1,
    bind_enc (vec_inverts (vec_inverts ext3_inverts))
      ⟨h.2.1, fun v hv => ⟨h.2.2.1 v hv, fun _ _ => trivial⟩⟩,
    bind_enc prunedPaths_inverts h.2.2.2]
  rfl

/-- The conditions of `shardProofWireOk`, as propositions. -/
theorem shardProofWireOk_spec {p : ShardProof} (h : shardProofWireOk p = true) :
    p.active.size < 18446744073709551616 ∧
      p.intermediateAccumulators.size < 18446744073709551616 ∧
      p.logDegrees.size < 18446744073709551616 ∧ (∀ d ∈ p.logDegrees, d < 256) ∧
      p.openingProof.commitPhaseCommits.size < 18446744073709551616 ∧
      p.openingProof.commitPowWitnesses.size < 18446744073709551616 ∧
      p.openingProof.inputOpenings.size < 18446744073709551616 ∧
      (∀ o ∈ p.openingProof.inputOpenings,
        o.openedValues.size < 18446744073709551616 ∧
        (∀ q ∈ o.openedValues, q.size < 18446744073709551616 ∧
          ∀ row ∈ q, row.size < 18446744073709551616) ∧
        o.openingProof.siblingHashes.size < 18446744073709551616) ∧
      p.openingProof.commitPhaseOpenings.size < 18446744073709551616 ∧
      (∀ s ∈ p.openingProof.commitPhaseOpenings,
        s.logArity < 256 ∧ s.siblingValues.size < 18446744073709551616 ∧
        (∀ v ∈ s.siblingValues, v.size < 18446744073709551616) ∧
        s.openingProof.siblingHashes.size < 18446744073709551616) ∧
      p.openingProof.finalPoly.size < 18446744073709551616 ∧
      roundWireOk p.quotientOpened = true ∧ roundWireOk p.preprocessedOpened = true ∧
      roundWireOk p.stage1Opened = true ∧ roundWireOk p.stage2Opened = true := by
  simp only [shardProofWireOk, Bool.and_eq_true, Array.all_eq_true', lenOk,
    decide_eq_true_eq, and_assoc] at h
  exact h

theorem shardProof_inverts : Inverts shardProof encShardProof
    (fun p => shardProofWireOk p = true) := by
  intro p h rest
  obtain ⟨ha, hacc, hld, hldv, hcc, hcp, hio, hiov, hco, hcov, hfp, hq, hp, h1, h2⟩ :=
    shardProofWireOk_spec h
  simp only [shardProof, encShardProof, encFriProof, List.append_assoc,
    bind_enc (vec_inverts bool_inverts) ⟨ha, fun _ _ => trivial⟩,
    bind_enc cap1_inverts trivial,
    bind_enc (vec_inverts ext3_inverts) ⟨hacc, fun _ _ => trivial⟩,
    bind_enc (vec_inverts u8_inverts) ⟨hld, hldv⟩]
  rw [bind_apply]
  have hf : friProof (encVec encCap1 p.openingProof.commitPhaseCommits ++
      (encVec encFelt p.openingProof.commitPowWitnesses ++
        (encVec encBatchOpening p.openingProof.inputOpenings ++
          (encVec encCommitPhaseStep p.openingProof.commitPhaseOpenings ++
            (encVec encExt3 p.openingProof.finalPoly ++
              (encFelt p.openingProof.queryPowWitness ++
                (encOpenedRound p.quotientOpened ++
                  (encPreprocessedRound p.preprocessedOpened ++
                    (encOpenedRound p.stage1Opened ++ (encOpenedRound p.stage2Opened ++
                      rest)))))))))) =
      some (p.openingProof, encOpenedRound p.quotientOpened ++
        (encPreprocessedRound p.preprocessedOpened ++
          (encOpenedRound p.stage1Opened ++ (encOpenedRound p.stage2Opened ++ rest)))) := by
    simp only [friProof,
      bind_enc (vec_inverts cap1_inverts) ⟨hcc, fun _ _ => trivial⟩,
      bind_enc (vec_inverts felt_inverts) ⟨hcp, fun _ _ => trivial⟩,
      bind_enc (vec_inverts batchOpening_inverts) ⟨hio, hiov⟩,
      bind_enc (vec_inverts commitPhaseStep_inverts) ⟨hco, hcov⟩,
      bind_enc (vec_inverts ext3_inverts) ⟨hfp, fun _ _ => trivial⟩,
      bind_enc felt_inverts trivial]
    rfl
  rw [hf]
  simp only [bind_enc openedRound_inverts hq, bind_enc preprocessedRound_inverts hp,
    bind_enc openedRound_inverts h1, bind_enc openedRound_inverts h2]
  rfl

theorem shardHeader_inverts : Inverts shardHeader encShardHeader (fun h =>
    h.active.size < 18446744073709551616 ∧ h.logDegrees.size < 18446744073709551616 ∧
      (∀ d ∈ h.logDegrees, d < 256) ∧ h.claims.size < 18446744073709551616 ∧
      ∀ c ∈ h.claims, c.size < 18446744073709551616) := by
  intro h hok rest
  simp only [shardHeader, encShardHeader, List.append_assoc,
    bind_enc (vec_inverts bool_inverts) ⟨hok.1, fun _ _ => trivial⟩,
    bind_enc cap1_inverts trivial,
    bind_enc (vec_inverts u8_inverts) ⟨hok.2.1, hok.2.2.1⟩,
    bind_enc (vec_inverts (vec_inverts felt_inverts))
      ⟨hok.2.2.2.1, fun c hc => ⟨hok.2.2.2.2 c hc, fun _ _ => trivial⟩⟩]
  rfl

theorem batch_inverts : Inverts batch encBatch (fun b => batchWireOk b = true) := by
  intro b h rest
  simp only [batchWireOk, Bool.and_eq_true, Array.all_eq_true', lenOk,
    decide_eq_true_eq, and_assoc] at h
  obtain ⟨hh, hhs, hm, hms, hp, hps⟩ := h
  simp only [batch, encBatch, encMessages, List.append_assoc,
    bind_enc (vec_inverts shardHeader_inverts) ⟨hh, hhs⟩,
    bind_enc (vec_inverts batchMessage_inverts) ⟨hm, fun m hm' => hms m hm'⟩,
    bind_enc (vec_inverts shardProof_inverts) ⟨hp, fun p hp' => hps p hp'⟩]
  rfl

/-- **The batch decoder reads back the batch encoder.** -/
theorem decodeBatch_encodeBatch (b : Batch) (h : batchWireOk b = true) :
    decodeBatch (encodeBatch b) = some b :=
  run_mk (batch_inverts b h [])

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
