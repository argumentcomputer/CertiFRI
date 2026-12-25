import CryptixProofs.CertiFRI.P3.ByteFaithfulBatch
import CryptixProofs.CertiFRI.P3.ByteQueriesZk
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessBatchZk

/-!
# Accepting runs of the hiding byte-level batch check are answered by their log

The counterpart of `P3/ByteFaithfulBatch.lean` for the hiding verifier
(`Stark.verifyBatchTensorMultiArityZk`, a profile with `P.multiArity = true`). The transcript of
the hiding verifier is that of the ordinary one, with the challenger of the `v6-zk` batch domain
(`zkChallengerOf sep G = challengerOf sep G`); only the opening claims, the shape check and the
check at `ζ` change, and the Merkle checks are those of the salted scheme, which hash no more than
the pruned scheme (`P3/ByteQueriesZk.lean`).

## Main results

* `fqc_verifyBatchTensorMultiArityZk`: every run of the hiding verifier from a log back to itself
  gives the verdict of the verifier with the log-strict challenger `strictLog sep l`, against
  every oracle agreeing with the log; at most `2 · extSampleQueries + S · byteShardQueries q`
  queries for `S` shards.
* `exists_faithfulBatchZk`: **a computation of `Profile.batchCheckZkOf` with at most
  `byteBatchQueries q S` queries** (the bound of the ordinary verifier) whose accepting runs from a
  log `l` back to `l` make the check accept with the log-strict challenger of `l`
  (`StrictAcceptsBatchZk`).
* `Profile.verifyBytesZkOf_batchCheck`: acceptance by `Profile.verifyBytesZkOf P G` is acceptance
  by `Profile.batchCheckZkOf` of the decoded batch, within the size bounds.
-/

namespace Cryptix.CertiFRI.P3.ByteFaithful

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Encoding ByteOracle ByteQueries Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire
  Cryptix.CertiFRI.Exec.Stark

/-! ## The hiding verifier, query by query -/

section Verifier

variable (sep : DomainSep)

theorem zkChallengerOf_eq (G : DomainSep.KeyedInput → Digest) :
    zkChallengerOf sep G = challengerOf sep G := rfl

theorem size_openingClaimsZk (sys : System Goldilocks Digest) (proof : ZkShardProof)
    (zeta : GoldilocksExt3) : (openingClaimsZk sys proof zeta).size ≤ 4 := by
  unfold openingClaimsZk
  split <;> simp

theorem length_claimShape_openingClaimsZk (sys : System Goldilocks Digest) (proof : ZkShardProof)
    (zeta : GoldilocksExt3) : (claimShape (openingClaimsZk sys proof zeta)).length ≤ 4 := by
  unfold claimShape
  rw [List.length_map, Array.length_toList]
  exact size_openingClaimsZk sys proof zeta

theorem fqc_verifyFromTensorMultiArityZ (s : ChallengerState) (params : FriParams)
    (shape : ClaimShape) (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest HidingPaths HidingPaths)
    (hk : tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32)
    (hlen : shape.length ≤ 4) :
    FQC (fun G => verifyFromTensorMultiArity (zkInputMmcsOf sep G) (zkFriMmcsOf sep G)
        (challengerOf sep G) s params shape commitments points values proof)
      (friByteQueries params.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyFromTensorMultiArity (zkInputMmcsOf sep G)
        (zkFriMmcsOf sep G) (strictLog sep l) (toStrict s) params shape commitments
        points values proof = v) := by
  by_cases hs : shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params shape
      commitments points values proof = true
  · obtain ⟨hn, hr⟩ := logMaxHeight_le_of_shapeOkMultiArity hs
    refine FQC.bindQ (fqc_transcriptTailTensorMulti sep
      ((values.toList.map Observation.ext).foldl ChallengerState.observe3 s) params shape
      (scheduleOfShape params shape) proof)
      (W := fun ch G => shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params
        shape commitments points values proof &&
        verifyWithTensorMulti (zkInputMmcsOf sep G) (zkFriMmcsOf sep G)
          params shape (scheduleOfShape params shape) commitments points values proof ch)
      (fun ch => (FQC.ofBQC (qc_verifyWithTensorMultiZ sep params shape
        (scheduleOfShape params shape) commitments points values proof ch)).map fun b =>
          shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params shape
            commitments points values proof && b)
      (fun _ => rfl) ?_ fun l ch v hch h G hG => ?_
    · exact bound_le_friByteQueries hk (hr.trans hn) hlen hn
    · obtain ⟨b, hb, rfl⟩ := h
      unfold verifyFromTensorMultiArity verifyFromTensorWithSchedule transcriptFromTensorMulti
      have e := FailClosed.ChalAgree.verifyWithTensorMulti (zkInputMmcsOf sep G)
        (zkFriMmcsOf sep G) hch params shape (scheduleOfShape params shape)
        commitments points values proof
      rw [strictLog_observeAll_toStrict]
      exact congrArg (_ && ·) (e.symm.trans (hb G hG))
  · have hs' : shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params shape
        commitments points values proof = false := by
      simpa using hs
    refine (((FQC.const false).congr fun G => ?_).imp fun l v hv G _ => ?_).mono (Nat.zero_le _)
    · show false = (shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params shape
        commitments points values proof && _)
      rw [hs', Bool.false_and]
    · subst hv
      unfold verifyFromTensorMultiArity verifyFromTensorWithSchedule
      exact (congrArg (· && _) hs').trans (Bool.false_and _)

theorem fqc_mainChallengesZ (s : ChallengerState) (proof : ZkShardProof) :
    FQC (fun G => mainChallenges (challengerOf sep G) s proof) (2 * extSampleQueries)
      (fun l v => mainChallenges (strictLog sep l) (toStrict s) proof =
        { alpha := v.alpha, zeta := v.zeta, state := toStrict v.state }) :=
  FQC.bindQ
    (fqc_sampleExt sep ((secondMessage (F := Goldilocks) proof).foldl ChallengerState.observe3 s))
    (m := extSampleQueries)
    (W := fun alpha G =>
      let zeta := (challengerOf sep G).sampleExt (alpha.2.observe3 (.digest proof.quotientCommit))
      ({ alpha := alpha.1, zeta := zeta.1, state := zeta.2 } :
        Challenges ChallengerState GoldilocksExt3))
    (fun alpha => (fqc_sampleExt sep (alpha.2.observe3 (.digest proof.quotientCommit))).map
      fun zeta => ({ alpha := alpha.1, zeta := zeta.1, state := zeta.2 } :
        Challenges ChallengerState GoldilocksExt3))
    (fun _ => rfl) (by omega) fun l alpha v ha h => by
      obtain ⟨zeta, hz, rfl⟩ := h
      simp only [mainChallenges, strictLog_observeAll_toStrict, ha, strictLog_observe_toStrict, hz]

theorem fqc_checkAfterChallengesTensorMultiArityZ (sys : System Goldilocks Digest)
    (proof : ZkShardProof) (s : ChallengerState) (beta gamma acc : GoldilocksExt3) :
    FQC (fun G => checkAfterChallengesTensorMultiArityZk (zkInputMmcsOf sep G) (zkFriMmcsOf sep G)
        (challengerOf sep G) sys proof s beta gamma acc)
      (byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → checkAfterChallengesTensorMultiArityZk
        (zkInputMmcsOf sep G) (zkFriMmcsOf sep G) (strictLog sep l) sys
        proof (toStrict s) beta gamma acc = v) := by
  refine FQC.bindQ (fqc_mainChallengesZ sep s proof)
    (m := friByteQueries sys.fri.numQueries)
    (W := fun ch G =>
      (zetaOkZk sys proof ch.zeta &&
          tensorCapOk sys.fri (claimShape (openingClaimsZk sys proof ch.zeta)))
        && verifyClaimsFromTensorMultiArity (zkInputMmcsOf sep G)
          (zkFriMmcsOf sep G) (challengerOf sep G) ch.state sys.fri
          (openingClaimsZk sys proof ch.zeta) proof.openingProof
        && constraintsOkZk sys proof beta gamma acc ch.alpha ch.zeta)
    (PW := fun ch l v => ∀ G, Agrees l G →
      ((zetaOkZk sys proof ch.zeta &&
          tensorCapOk sys.fri (claimShape (openingClaimsZk sys proof ch.zeta)))
        && verifyClaimsFromTensorMultiArity (zkInputMmcsOf sep G)
          (zkFriMmcsOf sep G) (strictLog sep l) (toStrict ch.state) sys.fri
          (openingClaimsZk sys proof ch.zeta) proof.openingProof
        && constraintsOkZk sys proof beta gamma acc ch.alpha ch.zeta) = v)
    (fun ch => ?_) (fun G => by unfold checkAfterChallengesTensorMultiArityZk; rfl) le_rfl ?_
  · by_cases hz : (zetaOkZk sys proof ch.zeta &&
        tensorCapOk sys.fri (claimShape (openingClaimsZk sys proof ch.zeta))) = true
    · have hk := tensor_le_of_tensorCapOk (Bool.and_eq_true_iff.mp hz).2
      have hv := (fqc_verifyFromTensorMultiArityZ sep ch.state sys.fri
        (claimShape (openingClaimsZk sys proof ch.zeta))
        ((openingClaimsZk sys proof ch.zeta).map (·.commitment))
        (claimPoints (openingClaimsZk sys proof ch.zeta))
        (claimValues (openingClaimsZk sys proof ch.zeta)) proof.openingProof hk
        (length_claimShape_openingClaimsZk sys proof ch.zeta)).map fun v =>
          (zetaOkZk sys proof ch.zeta &&
            tensorCapOk sys.fri (claimShape (openingClaimsZk sys proof ch.zeta)))
          && (widthsUniform (openingClaimsZk sys proof ch.zeta) && v)
          && constraintsOkZk sys proof beta gamma acc ch.alpha ch.zeta
      refine FQC.imp (FQC.congr hv fun _ => rfl) fun l v h G hG => ?_
      obtain ⟨b, hb, rfl⟩ := h
      simp only [verifyClaimsFromTensorMultiArity, hb G hG]
    · have hz' : (zetaOkZk sys proof ch.zeta &&
          tensorCapOk sys.fri (claimShape (openingClaimsZk sys proof ch.zeta))) = false := by
        simpa using hz
      refine (((FQC.const false).congr fun G => ?_).imp fun l v hv G _ => ?_).mono (Nat.zero_le _)
      · rw [hz', Bool.false_and, Bool.false_and]
      · subst hv
        rw [hz', Bool.false_and, Bool.false_and]
  · intro l ch v hch h G hG
    unfold checkAfterChallengesTensorMultiArityZk
    erw [hch]
    exact h G hG

theorem fqc_shardOkTensorMultiArityZ (hp : HidingParams) (sys : System Goldilocks Digest)
    (s : ChallengerState) (beta gamma : GoldilocksExt3) (shard : ℕ)
    (header : ShardHeader Goldilocks Digest) (proof : ZkShardProof) :
    FQC (fun G => shardOkTensorMultiArityZk hp (zkInputMmcsOf sep G) (zkFriMmcsOf sep G)
        (challengerOf sep G) sys s beta gamma shard header proof)
      (byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → shardOkTensorMultiArityZk hp (zkInputMmcsOf sep G)
        (zkFriMmcsOf sep G) (strictLog sep l) sys (toStrict s) beta gamma shard
        header proof = v) :=
  ((fqc_checkAfterChallengesTensorMultiArityZ sep sys proof
    (s.observe3 (observeNat shard)) beta gamma
    (claimsAccumulator beta gamma header.claims).2).map fun v =>
      shapeOkZk hp sys proof && header.active == proof.active
        && header.stage1Commit == proof.stage1Commit && header.logDegrees == proof.logDegrees
        && ((claimsAccumulator beta gamma header.claims).1 && v)).congr (fun _ => rfl)
    |>.imp fun l v h G hG => by
      obtain ⟨b, hb, rfl⟩ := h
      simp only [shardOkTensorMultiArityZk, strictLog_observe_toStrict, hb G hG]
      rfl

/-- **The hiding multi-arity batch verifier, query by query.** -/
theorem fqc_verifyBatchTensorMultiArityZk (hp : HidingParams) (init : ChallengerState)
    (sys : System Goldilocks Digest) (batch : ZkBatch) :
    FQC (fun G => verifyBatchTensorMultiArityZk hp (zkInputMmcsOf sep G) (zkFriMmcsOf sep G)
        (challengerOf sep G) init sys batch)
      (2 * extSampleQueries +
        batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyBatchTensorMultiArityZk hp (zkInputMmcsOf sep G)
        (zkFriMmcsOf sep G) (strictLog sep l) (toStrict init) sys batch = v) := by
  refine FQC.bindQ (fqc_lookupChallenges sep
      ((batchFirstMessage sys batch.preamble).foldl ChallengerState.observe3 init))
    (m := batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
    (W := fun lc G =>
      (batch.preamble.headers.size != 0 && batch.preamble.headers.size == batch.proofs.size) &&
        ((messagesAccumulator lc.1 lc.2.1
            (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
          && (batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx.all (fun x =>
            shardOkTensorMultiArityZk hp (zkInputMmcsOf sep G) (zkFriMmcsOf sep G)
              (challengerOf sep G) sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
          && batch.proofs.foldl (fun total proof => total + residual proof)
            (messagesAccumulator lc.1 lc.2.1
              (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0))
    (PW := fun lc l v => ∀ G, Agrees l G →
      ((batch.preamble.headers.size != 0 && batch.preamble.headers.size == batch.proofs.size) &&
        ((messagesAccumulator lc.1 lc.2.1
            (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
          && (batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx.all (fun x =>
            shardOkTensorMultiArityZk hp (zkInputMmcsOf sep G) (zkFriMmcsOf sep G)
              (strictLog sep l) sys (toStrict lc.2.2) lc.1 lc.2.1 x.2 x.1.1 x.1.2)
          && batch.proofs.foldl (fun total proof => total + residual proof)
            (messagesAccumulator lc.1 lc.2.1
              (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0))
        = v)
    (fun lc => ?_) (fun G => by unfold verifyBatchTensorMultiArityZk; rfl) le_rfl ?_
  · have hl := FQC.listAll (m := byteShardQueries sys.fri.numQueries)
      (fun G (x : (ShardHeader Goldilocks Digest × ZkShardProof) × ℕ) =>
        shardOkTensorMultiArityZk hp (zkInputMmcsOf sep G) (zkFriMmcsOf sep G)
          (challengerOf sep G) sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
      (fun l G x =>
        shardOkTensorMultiArityZk hp (zkInputMmcsOf sep G) (zkFriMmcsOf sep G)
          (strictLog sep l) sys (toStrict lc.2.2) lc.1 lc.2.1 x.2 x.1.1 x.1.2)
      ((batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx)
      (fun x _ => fqc_shardOkTensorMultiArityZ sep hp sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
    refine FQC.imp (((hl.map fun v =>
        (batch.preamble.headers.size != 0 && batch.preamble.headers.size == batch.proofs.size) &&
          ((messagesAccumulator lc.1 lc.2.1
              (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 && v
            && batch.proofs.foldl (fun total proof => total + residual proof)
              (messagesAccumulator lc.1 lc.2.1
                (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
              == 0)).congr fun _ => rfl).mono ?_) fun l v h G hG => ?_
    · rw [List.length_zipIdx, List.length_zip, Array.length_toList, Array.length_toList]
      exact Nat.mul_le_mul_right _ (min_le_left _ _)
    · obtain ⟨b, hb, rfl⟩ := h
      rw [hb G hG]
  · intro l lc v hlc h G hG
    rw [← h G hG]
    simp only [verifyBatchTensorMultiArityZk, strictLog_observeAll_toStrict, hlc]
    rfl

end Verifier

/-! ## The hiding batch check -/

section Check

theorem v6ZkBatchInit_exhausted (key : ZkKey) : (v6ZkBatchInit key).exhausted = false := by
  show ([observeNat 3, observeNat 2, .digest key.key.vkDigest].foldl ChallengerState.observe3
    (ChallengerState.new (v6ZkSeed key))).exhausted = false
  rw [foldl_observe3_exhausted]
  rfl

/-- Acceptance of the hiding batch check of a multi-arity profile with the log-strict challenger,
against every oracle agreeing with the log for the Merkle hashes. -/
def StrictAcceptsBatchZk (P : Stark.Profile) (key : ZkKey) (sys : Stark.System Goldilocks Digest)
    (l : Log ByteAns) (b : ZkBatch) : Prop :=
  ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
    (P.preambleChecksZk sys b &&
      Stark.verifyBatchTensorMultiArityZk key.hidingParams (zkInputMmcsOf .v6ZkBatch G)
        (zkFriMmcsOf .v6ZkBatch G) (strictLog .v6ZkBatch l) (some (v6ZkBatchInit key)) sys b) =
      true

theorem fqc_batchCheckZkOf {P : Profile} (hma : P.multiArity = true) (key : ZkKey)
    (sys : System Goldilocks Digest) (b : ZkBatch) :
    FQC (fun G => P.batchCheckZkOf G key sys b)
      (byteBatchQueries sys.fri.numQueries P.bounds.shards)
      (fun l v => v = true → StrictAcceptsBatchZk P key sys l b) := by
  by_cases h : P.preambleChecksZk sys b = true
  · have hS : b.preamble.headers.size ≤ P.bounds.shards :=
      (Admissible.batchCoveredOk_spec (Bool.and_eq_true_iff.mp h).1).1
    have hinit := toStrict_of_not_exhausted (v6ZkBatchInit_exhausted key)
    refine ((((fqc_verifyBatchTensorMultiArityZk .v6ZkBatch key.hidingParams (v6ZkBatchInit key)
      sys b).map fun v => P.preambleChecksZk sys b && v).congr fun G => ?_).imp ?_).mono ?_
    · simp only [Profile.batchCheckZkOf, Profile.verifyBatchZkOf, hma, ↓reduceIte]
      rfl
    · rintro l v ⟨w, hw, rfl⟩ hv G hG
      rw [hinit] at hw
      rw [hw G hG]
      exact hv
    · unfold byteBatchQueries
      gcongr
  · refine (((FQC.const false).congr fun G => ?_).imp fun l v hv hv' => ?_).mono (Nat.zero_le _)
    · simp [Profile.batchCheckZkOf, h]
    · subst hv
      cases hv'

/-- **The faithful computation of the hiding batch check** of a multi-arity profile: a
computation of `Profile.batchCheckZkOf` with at most `byteBatchQueries q S` queries, every
accepting run of which from a log `l` back to `l` makes the check accept with the log-strict
challenger `strictLog .v6ZkBatch l` against every oracle agreeing with `l`. -/
theorem exists_faithfulBatchZk {P : Profile} (hma : P.multiArity = true) (key : ZkKey)
    (sys : System Goldilocks Digest) :
    ∃ verifyM : ZkBatch → OracleComp ByteAns Bool,
      ByteLink.ComputesByteVerifier (fun G b => P.batchCheckZkOf G key sys b)
        (byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      ∀ b l, Outcome (verifyM b) l true l → StrictAcceptsBatchZk P key sys l b := by
  choose c hc hrun hpost using fun b => fqc_batchCheckZkOf hma key sys b
  exact ⟨c, ⟨fun b G => hrun b G, hc⟩, fun b l h => hpost b l true h rfl⟩

/-- An accepted hiding batch check passes the size bounds of the profile. -/
theorem batchCoveredZk_of_batchCheckZkOf {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {key : ZkKey} {sys : System Goldilocks Digest} {b : ZkBatch}
    (h : P.batchCheckZkOf G key sys b = true) : BatchCoveredZk P.bounds.toBounds b := by
  unfold Profile.batchCheckZkOf Profile.preambleChecksZk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hs, hc, hm, hl⟩ := Admissible.batchCoveredOk_spec h.1.1
  exact ⟨hs, hc, hm, hl⟩

end Check

end Cryptix.CertiFRI.P3.ByteFaithful
