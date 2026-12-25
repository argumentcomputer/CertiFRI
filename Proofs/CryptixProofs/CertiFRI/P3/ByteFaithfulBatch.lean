import CryptixProofs.CertiFRI.P3.ByteFaithful
import CryptixProofs.CertiFRI.P3.ByteLinkSoundness
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# Accepting runs of the byte-level batch check are answered by their log

The counterpart of `P3/ByteFaithful.lean` for the verifier without stage-1 pinning
(`Stark.verifyBatchTensor`, `Stark.verifyBatchTensorMultiArity`).

* `Profile.batchCheckOf P key sys G b`: the check `Profile.verifyBytesOf` makes on a decoded batch
  `b` for the key `key` with system `sys`: the profile's preamble checks, then the STARK verifier
  of the profile against the byte-level oracle `G`.
* `fqc_verifyBatchTensor`, `fqc_verifyBatchTensorMultiArity`: every run of the verifier from a log
  back to itself gives the verdict of the verifier with the log-strict challenger
  `strictLog sep l`, against every oracle agreeing with the log.
* `exists_faithfulBatch`: a computation of `Profile.batchCheckOf` with at most
  `byteBatchQueries q S` queries (`q` the number of queries of FRI, `S` the profile's bound on the
  number of shards) whose accepting runs from a log `l` back to `l` make the check accept with the
  log-strict challenger of `l` (`StrictAcceptsBatch`).
* `NoneAbsorbing.verifyBatchTensor_of_lookup_none`, `NoneAbsorbing.checkAfterChallengesTensor_of_none`:
  for a challenger that keeps `none`, a `none` after the lookup challenges, or after the
  out-of-domain point of a shard, makes the verifier reject.
* `Profile.verifyBytesOf_batchCheck`: acceptance by `Profile.verifyBytesOf P G` is acceptance by
  `Profile.batchCheckOf` of the decoded batch, with the size bounds and the statement.
-/

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.Exec.Stark Encoding

/-- The byte-level check a profile without stage-1 pinning makes on a decoded batch for the key
`key` with system `sys`, against the oracle `G`: the preamble checks, then the STARK verifier of
the profile. -/
def Profile.batchCheckOf (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (G : DomainSep.KeyedInput → Digest) (b : Batch) : Bool :=
  P.preambleOk sys b
    && (if P.multiArity then verifyBatchMultiArityOf .v6Batch G (v6BatchInit key) sys b
      else verifyBatchOf .v6Batch G (v6BatchInit key) sys b)

/-- `batchCheckOf` with the shape check `shapeOkWith qlog`. -/
def Profile.batchCheckOfWith (qlog : Stark.Circuit Goldilocks → ℕ) (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (G : DomainSep.KeyedInput → Digest) (b : Batch) : Bool :=
  P.preambleOk sys b
    && (if P.multiArity then verifyBatchMultiArityOfWith (qlog := qlog) .v6Batch G (v6BatchInit key) sys b
      else verifyBatchOfWith (qlog := qlog) .v6Batch G (v6BatchInit key) sys b)

/-- `verifyBytesOf_batchCheck`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem Profile.verifyBytesOf_batchCheckWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesOfWith (qlog := qlog) G vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.zk = false ∧ ∃ key sys expected msgs b,
      decodeKey vkBytes = some key ∧ key.toSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs
        ∧ decodeBatch proofBytes = some b
        ∧ BatchCoveredPruned P.bounds.toBounds b
        ∧ P.batchCheckOfWith (qlog := qlog) key sys G b = true
        ∧ batchClaims b = expected ∧ b.preamble.messages = msgs
        ∧ P.statementAdmitted sys expected msgs = true := by
  unfold Profile.verifyBytesOfWith at h
  cases hzk : P.zk
  · simp only [hzk, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩
    cases hk : decodeKey vkBytes with
    | none => simp only [hk] at h; exact absurd h Bool.false_ne_true
    | some key =>
      simp only [hk] at h
      cases hs : key.toSystem with
      | none => simp only [hs] at h; exact absurd h Bool.false_ne_true
      | some sys =>
        simp only [hs] at h
        by_cases hf : sys.fri = P.fri
        · simp only [hf, ne_eq, not_true_eq_false, ↓reduceIte] at h
          cases hc : decodeClaims claimsBytes with
          | none => simp only [hc] at h; exact absurd h Bool.false_ne_true
          | some expected =>
            cases hms : decodeMessages messagesBytes with
            | none => simp only [hc, hms] at h; exact absurd h Bool.false_ne_true
            | some msgs =>
            cases hb : decodeBatch proofBytes with
            | none => simp only [hc, hms, hb] at h; exact absurd h Bool.false_ne_true
            | some b =>
              simp only [hc, hms, hb, carriesStatement, Bool.and_eq_true,
                decide_eq_true_eq] at h
              obtain ⟨⟨⟨hpre, hv⟩, hcl, hml⟩, hadm⟩ := h
              refine ⟨key, sys, expected, msgs, b, rfl, hs, hf, rfl, rfl, rfl,
                Admissible.batchCoveredOk_sound (Profile.preambleOk_spec hpre).1, ?_, hcl, hml,
                hadm⟩
              simp only [Profile.batchCheckOfWith, hpre, hv, Bool.and_self]
        · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte] at h
          exact absurd h Bool.false_ne_true
  · simp only [hzk, ↓reduceIte] at h
    exact absurd h Bool.false_ne_true

/-- **What acceptance by `verifyBytesOf P G` means**, through the batch check: the inputs decode,
the key describes a system with the profile's FRI parameters, the batch is within the size bounds,
the batch check accepts it against `G`, and it carries the expected claims and messages. -/
theorem Profile.verifyBytesOf_batchCheck {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.zk = false ∧ ∃ key sys expected msgs b,
      decodeKey vkBytes = some key ∧ key.toSystem = some sys ∧ sys.fri = P.fri
        ∧ decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs
        ∧ decodeBatch proofBytes = some b
        ∧ BatchCoveredPruned P.bounds.toBounds b
        ∧ P.batchCheckOf key sys G b = true
        ∧ batchClaims b = expected ∧ b.preamble.messages = msgs
        ∧ P.statementAdmitted sys expected msgs = true :=
  Profile.verifyBytesOf_batchCheckWith (qlog := Stark.quotientLog) (h := h)

/-- `batchCovered_of_batchCheckOf`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem Profile.batchCovered_of_batchCheckOfWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {G : DomainSep.KeyedInput → Digest} {b : Batch}
    (h : P.batchCheckOfWith (qlog := qlog) key sys G b = true) : BatchCoveredPruned P.bounds.toBounds b := by
  simp only [Profile.batchCheckOfWith, Bool.and_eq_true] at h
  exact Admissible.batchCoveredOk_sound (Profile.preambleOk_spec h.1).1

/-- Acceptance by the batch check gives the size bounds. -/
theorem Profile.batchCovered_of_batchCheckOf {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {G : DomainSep.KeyedInput → Digest} {b : Batch}
    (h : P.batchCheckOf key sys G b = true) : BatchCoveredPruned P.bounds.toBounds b :=
  Profile.batchCovered_of_batchCheckOfWith (qlog := Stark.quotientLog) (h := h)

end Cryptix.CertiFRI.Stark

namespace Cryptix.CertiFRI.P3.ByteFaithful

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Encoding ByteOracle ByteQueries Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire

/-! ## The verifier, query by query -/

section Verifier

variable (sep : DomainSep)

theorem fqc_checkAfterChallengesTensor (sys : System Goldilocks Digest) (proof : PProof)
    (s : ChallengerState) (beta gamma acc : GoldilocksExt3) :
    FQC (fun G => checkAfterChallengesTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys proof s beta gamma acc)
      (byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → checkAfterChallengesTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys proof (toStrict s) beta gamma acc =
          v) := by
  refine FQC.bindQ (fqc_mainChallenges sep s proof)
    (m := friByteQueries sys.fri.numQueries)
    (W := fun ch G =>
      (zetaOk proof ch.zeta && tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta)))
        && verifyClaimsFromTensor (prunedMmcs (baseHasherOf sep G))
          (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) ch.state sys.fri
          (openingClaims sys proof ch.zeta) proof.openingProof
        && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta)
    (PW := fun ch l v => ∀ G, Agrees l G →
      ((zetaOk proof ch.zeta && tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta)))
        && verifyClaimsFromTensor (prunedMmcs (baseHasherOf sep G))
          (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict ch.state) sys.fri
          (openingClaims sys proof ch.zeta) proof.openingProof
        && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta) = v)
    (fun ch => ?_) (fun G => by unfold checkAfterChallengesTensor; rfl) le_rfl ?_
  · by_cases hz : (zetaOk proof ch.zeta &&
        tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta))) = true
    · have hk := tensor_le_of_tensorCapOk (Bool.and_eq_true_iff.mp hz).2
      have hv := (fqc_verifyFromTensor sep ch.state sys.fri
        (claimShape (openingClaims sys proof ch.zeta))
        ((openingClaims sys proof ch.zeta).map (·.commitment))
        (claimPoints (openingClaims sys proof ch.zeta))
        (claimValues (openingClaims sys proof ch.zeta)) proof.openingProof hk
        (length_claimShape_openingClaims sys proof ch.zeta)).map fun v =>
          (zetaOk proof ch.zeta &&
            tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta)))
          && (widthsUniform (openingClaims sys proof ch.zeta) && v)
          && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta
      refine FQC.imp (FQC.congr hv fun _ => rfl) fun l v h G hG => ?_
      obtain ⟨b, hb, rfl⟩ := h
      simp only [verifyClaimsFromTensor, hb G hG]
    · have hz' : (zetaOk proof ch.zeta &&
          tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta))) = false := by
        simpa using hz
      refine (((FQC.const false).congr fun G => ?_).imp fun l v hv G _ => ?_).mono (Nat.zero_le _)
      · rw [hz', Bool.false_and, Bool.false_and]
      · subst hv
        rw [hz', Bool.false_and, Bool.false_and]
  · intro l ch v hch h G hG
    unfold checkAfterChallengesTensor
    erw [hch]
    exact h G hG

theorem fqc_checkAfterChallengesTensorMultiArity (sys : System Goldilocks Digest) (proof : PProof)
    (s : ChallengerState) (beta gamma acc : GoldilocksExt3) :
    FQC (fun G => checkAfterChallengesTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys proof s beta gamma acc)
      (byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → checkAfterChallengesTensorMultiArity
        (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys
        proof (toStrict s) beta gamma acc = v) := by
  refine FQC.bindQ (fqc_mainChallenges sep s proof)
    (m := friByteQueries sys.fri.numQueries)
    (W := fun ch G =>
      (zetaOk proof ch.zeta && tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta)))
        && verifyClaimsFromTensorMultiArity (prunedMmcs (baseHasherOf sep G))
          (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) ch.state sys.fri
          (openingClaims sys proof ch.zeta) proof.openingProof
        && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta)
    (PW := fun ch l v => ∀ G, Agrees l G →
      ((zetaOk proof ch.zeta && tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta)))
        && verifyClaimsFromTensorMultiArity (prunedMmcs (baseHasherOf sep G))
          (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict ch.state) sys.fri
          (openingClaims sys proof ch.zeta) proof.openingProof
        && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta) = v)
    (fun ch => ?_) (fun G => by unfold checkAfterChallengesTensorMultiArity; rfl) le_rfl ?_
  · by_cases hz : (zetaOk proof ch.zeta &&
        tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta))) = true
    · have hk := tensor_le_of_tensorCapOk (Bool.and_eq_true_iff.mp hz).2
      have hv := (fqc_verifyFromTensorMultiArity sep ch.state sys.fri
        (claimShape (openingClaims sys proof ch.zeta))
        ((openingClaims sys proof ch.zeta).map (·.commitment))
        (claimPoints (openingClaims sys proof ch.zeta))
        (claimValues (openingClaims sys proof ch.zeta)) proof.openingProof hk
        (length_claimShape_openingClaims sys proof ch.zeta)).map fun v =>
          (zetaOk proof ch.zeta &&
            tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta)))
          && (widthsUniform (openingClaims sys proof ch.zeta) && v)
          && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta
      refine FQC.imp (FQC.congr hv fun _ => rfl) fun l v h G hG => ?_
      obtain ⟨b, hb, rfl⟩ := h
      simp only [verifyClaimsFromTensorMultiArity, hb G hG]
    · have hz' : (zetaOk proof ch.zeta &&
          tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta))) = false := by
        simpa using hz
      refine (((FQC.const false).congr fun G => ?_).imp fun l v hv G _ => ?_).mono (Nat.zero_le _)
      · rw [hz', Bool.false_and, Bool.false_and]
      · subst hv
        rw [hz', Bool.false_and, Bool.false_and]
  · intro l ch v hch h G hG
    unfold checkAfterChallengesTensorMultiArity
    erw [hch]
    exact h G hG

/-- `fqc_shardOkTensor`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fqc_shardOkTensorWith {qlog : Stark.Circuit Goldilocks → ℕ} (sys : System Goldilocks Digest) (s : ChallengerState)
    (beta gamma : GoldilocksExt3) (shard : ℕ) (header : ShardHeader Goldilocks Digest)
    (proof : PProof) :
    FQC (fun G => shardOkTensorWith qlog (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys s beta gamma shard header proof)
      (byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → shardOkTensorWith qlog (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys (toStrict s) beta gamma shard
        header proof = v) :=
  ((fqc_checkAfterChallengesTensor sep sys proof
    (s.observe3 (observeNat shard)) beta gamma
    (claimsAccumulator beta gamma header.claims).2).map fun v =>
      shapeOkWith qlog sys proof && header.active == proof.active
        && header.stage1Commit == proof.stage1Commit && header.logDegrees == proof.logDegrees
        && ((claimsAccumulator beta gamma header.claims).1 && v)).congr (fun _ => rfl)
    |>.imp fun l v h G hG => by
      obtain ⟨b, hb, rfl⟩ := h
      simp only [shardOkTensorWith, strictLog_observe_toStrict, hb G hG]
      rfl

theorem fqc_shardOkTensor (sys : System Goldilocks Digest) (s : ChallengerState)
    (beta gamma : GoldilocksExt3) (shard : ℕ) (header : ShardHeader Goldilocks Digest)
    (proof : PProof) :
    FQC (fun G => shardOkTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys s beta gamma shard header proof)
      (byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → shardOkTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys (toStrict s) beta gamma shard
        header proof = v) :=
  fqc_shardOkTensorWith (qlog := Stark.quotientLog) (sys := sys) (s := s) (beta := beta) (gamma := gamma) (shard := shard) (header := header) (proof := proof) (sep := sep)

/-- `fqc_shardOkTensorMultiArity`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fqc_shardOkTensorMultiArityWith {qlog : Stark.Circuit Goldilocks → ℕ} (sys : System Goldilocks Digest) (s : ChallengerState)
    (beta gamma : GoldilocksExt3) (shard : ℕ) (header : ShardHeader Goldilocks Digest)
    (proof : PProof) :
    FQC (fun G => shardOkTensorMultiArityWith qlog (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys s beta gamma shard header proof)
      (byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → shardOkTensorMultiArityWith qlog (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys (toStrict s) beta gamma shard
        header proof = v) :=
  ((fqc_checkAfterChallengesTensorMultiArity sep sys proof
    (s.observe3 (observeNat shard)) beta gamma
    (claimsAccumulator beta gamma header.claims).2).map fun v =>
      shapeOkWith qlog sys proof && header.active == proof.active
        && header.stage1Commit == proof.stage1Commit && header.logDegrees == proof.logDegrees
        && ((claimsAccumulator beta gamma header.claims).1 && v)).congr (fun _ => rfl)
    |>.imp fun l v h G hG => by
      obtain ⟨b, hb, rfl⟩ := h
      simp only [shardOkTensorMultiArityWith, strictLog_observe_toStrict, hb G hG]
      rfl

theorem fqc_shardOkTensorMultiArity (sys : System Goldilocks Digest) (s : ChallengerState)
    (beta gamma : GoldilocksExt3) (shard : ℕ) (header : ShardHeader Goldilocks Digest)
    (proof : PProof) :
    FQC (fun G => shardOkTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys s beta gamma shard header proof)
      (byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → shardOkTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys (toStrict s) beta gamma shard
        header proof = v) :=
  fqc_shardOkTensorMultiArityWith (qlog := Stark.quotientLog) (sys := sys) (s := s) (beta := beta) (gamma := gamma) (shard := shard) (header := header) (proof := proof) (sep := sep)

/-- `fqc_verifyBatchTensor`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fqc_verifyBatchTensorWith {qlog : Stark.Circuit Goldilocks → ℕ} (init : ChallengerState) (sys : System Goldilocks Digest)
    (batch : PBatch) :
    FQC (fun G => verifyBatchTensorWith qlog (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys batch)
      (2 * extSampleQueries +
        batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyBatchTensorWith qlog (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict init) sys batch = v) := by
  refine FQC.bindQ (fqc_lookupChallenges sep
      ((batchFirstMessage sys batch.preamble).foldl ChallengerState.observe3 init))
    (m := batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
    (W := fun lc G =>
      (batch.preamble.headers.size != 0 && batch.preamble.headers.size == batch.proofs.size) &&
        ((messagesAccumulator lc.1 lc.2.1
            (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
          && (batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx.all (fun x =>
            shardOkTensorWith qlog (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
              (challengerOf sep G) sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
          && batch.proofs.foldl (fun total proof => total + residual proof)
            (messagesAccumulator lc.1 lc.2.1
              (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0))
    (PW := fun lc l v => ∀ G, Agrees l G →
      ((batch.preamble.headers.size != 0 && batch.preamble.headers.size == batch.proofs.size) &&
        ((messagesAccumulator lc.1 lc.2.1
            (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
          && (batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx.all (fun x =>
            shardOkTensorWith qlog (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
              (strictLog sep l) sys (toStrict lc.2.2) lc.1 lc.2.1 x.2 x.1.1 x.1.2)
          && batch.proofs.foldl (fun total proof => total + residual proof)
            (messagesAccumulator lc.1 lc.2.1
              (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0))
        = v)
    (fun lc => ?_) (fun G => by unfold verifyBatchTensorWith; rfl) le_rfl ?_
  · have hl := FQC.listAll (m := byteShardQueries sys.fri.numQueries)
      (fun G (x : (ShardHeader Goldilocks Digest × PProof) × ℕ) =>
        shardOkTensorWith qlog (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
          (challengerOf sep G) sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
      (fun l G x =>
        shardOkTensorWith qlog (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
          (strictLog sep l) sys (toStrict lc.2.2) lc.1 lc.2.1 x.2 x.1.1 x.1.2)
      ((batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx)
      (fun x _ => (fqc_shardOkTensorWith (qlog := qlog)) sep sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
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
    simp only [verifyBatchTensorWith, strictLog_observeAll_toStrict, hlc]
    rfl

/-- **The tensor-batched batch verifier, query by query**: every run from a log back to itself
gives the verdict of the verifier with the log-strict challenger, from the state `toStrict init`,
against every oracle agreeing with the log. -/
theorem fqc_verifyBatchTensor (init : ChallengerState) (sys : System Goldilocks Digest)
    (batch : PBatch) :
    FQC (fun G => verifyBatchTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys batch)
      (2 * extSampleQueries +
        batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyBatchTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict init) sys batch = v) :=
  fqc_verifyBatchTensorWith (qlog := Stark.quotientLog) (init := init) (sys := sys) (batch := batch) (sep := sep)

/-- `fqc_verifyBatchTensorMultiArity`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fqc_verifyBatchTensorMultiArityWith {qlog : Stark.Circuit Goldilocks → ℕ} (init : ChallengerState) (sys : System Goldilocks Digest)
    (batch : PBatch) :
    FQC (fun G => verifyBatchTensorMultiArityWith qlog (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys batch)
      (2 * extSampleQueries +
        batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyBatchTensorMultiArityWith qlog (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict init) sys batch = v) := by
  refine FQC.bindQ (fqc_lookupChallenges sep
      ((batchFirstMessage sys batch.preamble).foldl ChallengerState.observe3 init))
    (m := batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
    (W := fun lc G =>
      (batch.preamble.headers.size != 0 && batch.preamble.headers.size == batch.proofs.size) &&
        ((messagesAccumulator lc.1 lc.2.1
            (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
          && (batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx.all (fun x =>
            shardOkTensorMultiArityWith qlog (prunedMmcs (baseHasherOf sep G))
              (prunedMmcs (ext3HasherOf sep G))
              (challengerOf sep G) sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
          && batch.proofs.foldl (fun total proof => total + residual proof)
            (messagesAccumulator lc.1 lc.2.1
              (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0))
    (PW := fun lc l v => ∀ G, Agrees l G →
      ((batch.preamble.headers.size != 0 && batch.preamble.headers.size == batch.proofs.size) &&
        ((messagesAccumulator lc.1 lc.2.1
            (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
          && (batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx.all (fun x =>
            shardOkTensorMultiArityWith qlog (prunedMmcs (baseHasherOf sep G))
              (prunedMmcs (ext3HasherOf sep G))
              (strictLog sep l) sys (toStrict lc.2.2) lc.1 lc.2.1 x.2 x.1.1 x.1.2)
          && batch.proofs.foldl (fun total proof => total + residual proof)
            (messagesAccumulator lc.1 lc.2.1
              (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0))
        = v)
    (fun lc => ?_) (fun G => by unfold verifyBatchTensorMultiArityWith; rfl) le_rfl ?_
  · have hl := FQC.listAll (m := byteShardQueries sys.fri.numQueries)
      (fun G (x : (ShardHeader Goldilocks Digest × PProof) × ℕ) =>
        shardOkTensorMultiArityWith qlog (prunedMmcs (baseHasherOf sep G))
          (prunedMmcs (ext3HasherOf sep G))
          (challengerOf sep G) sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
      (fun l G x =>
        shardOkTensorMultiArityWith qlog (prunedMmcs (baseHasherOf sep G))
          (prunedMmcs (ext3HasherOf sep G))
          (strictLog sep l) sys (toStrict lc.2.2) lc.1 lc.2.1 x.2 x.1.1 x.1.2)
      ((batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx)
      (fun x _ => (fqc_shardOkTensorMultiArityWith (qlog := qlog)) sep sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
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
    simp only [verifyBatchTensorMultiArityWith, strictLog_observeAll_toStrict, hlc]
    rfl

/-- **The multi-arity batch verifier, query by query.** -/
theorem fqc_verifyBatchTensorMultiArity (init : ChallengerState) (sys : System Goldilocks Digest)
    (batch : PBatch) :
    FQC (fun G => verifyBatchTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys batch)
      (2 * extSampleQueries +
        batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyBatchTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict init) sys batch = v) :=
  fqc_verifyBatchTensorMultiArityWith (qlog := Stark.quotientLog) (init := init) (sys := sys) (batch := batch) (sep := sep)

end Verifier

/-! ## The batch check -/

section Check

/-- Acceptance of the batch check with the log-strict challenger, against every oracle agreeing
with the log for the Merkle hashes. -/
def StrictAcceptsBatch (P : Stark.Profile) (key : Wire.Key) (sys : Stark.System Goldilocks Digest)
    (l : Log ByteAns) (b : Wire.Batch) : Prop :=
  ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
    (P.preambleOk sys b &&
      (if P.multiArity then
        Stark.verifyBatchTensorMultiArity (prunedMmcs (baseHasherOf .v6Batch G))
          (prunedMmcs (ext3HasherOf .v6Batch G)) (strictLog .v6Batch l) (some (v6BatchInit key))
          sys b
      else
        Stark.verifyBatchTensor (prunedMmcs (baseHasherOf .v6Batch G))
          (prunedMmcs (ext3HasherOf .v6Batch G)) (strictLog .v6Batch l) (some (v6BatchInit key))
          sys b)) = true

/-- `StrictAcceptsBatch` with the shape check `shapeOkWith qlog`. -/
def StrictAcceptsBatchWith (qlog : Stark.Circuit Goldilocks → ℕ) (P : Stark.Profile) (key : Wire.Key) (sys : Stark.System Goldilocks Digest)
    (l : Log ByteAns) (b : Wire.Batch) : Prop :=
  ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
    (P.preambleOk sys b &&
      (if P.multiArity then
        Stark.verifyBatchTensorMultiArityWith qlog (prunedMmcs (baseHasherOf .v6Batch G))
          (prunedMmcs (ext3HasherOf .v6Batch G)) (strictLog .v6Batch l) (some (v6BatchInit key))
          sys b
      else
        Stark.verifyBatchTensorWith qlog (prunedMmcs (baseHasherOf .v6Batch G))
          (prunedMmcs (ext3HasherOf .v6Batch G)) (strictLog .v6Batch l) (some (v6BatchInit key))
          sys b)) = true

/-- `fqc_batchCheckOf`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem fqc_batchCheckOfWith {qlog : Stark.Circuit Goldilocks → ℕ} (P : Profile) (key : Key) (sys : System Goldilocks Digest) (b : Batch) :
    FQC (fun G => P.batchCheckOfWith (qlog := qlog) key sys G b)
      (byteBatchQueries sys.fri.numQueries P.bounds.shards)
      (fun l v => v = true → StrictAcceptsBatchWith (qlog := qlog) P key sys l b) := by
  by_cases h : P.preambleOk sys b = true
  · have hS : b.preamble.headers.size ≤ P.bounds.shards :=
      (Admissible.batchCoveredOk_sound (Profile.preambleOk_spec h).1).shards
    have hinit := toStrict_of_not_exhausted (v6BatchInit_exhausted key)
    cases hma : P.multiArity
    · refine (((((fqc_verifyBatchTensorWith (qlog := qlog)) .v6Batch (v6BatchInit key) sys b).map
        fun v => P.preambleOk sys b && v).congr fun G => ?_).imp ?_).mono ?_
      · simp only [Profile.batchCheckOfWith, hma, Bool.false_eq_true, ↓reduceIte, verifyBatchOfWith]
      · rintro l v ⟨w, hw, rfl⟩ hv G hG
        rw [hinit] at hw
        simp only [hma, Bool.false_eq_true, ↓reduceIte, hw G hG]
        exact hv
      · unfold byteBatchQueries
        gcongr
    · refine (((((fqc_verifyBatchTensorMultiArityWith (qlog := qlog)) .v6Batch (v6BatchInit key) sys b).map
        fun v => P.preambleOk sys b && v).congr fun G => ?_).imp ?_).mono ?_
      · simp only [Profile.batchCheckOfWith, hma, ↓reduceIte, verifyBatchMultiArityOfWith]
      · rintro l v ⟨w, hw, rfl⟩ hv G hG
        rw [hinit] at hw
        simp only [hma, ↓reduceIte, hw G hG]
        exact hv
      · unfold byteBatchQueries
        gcongr
  · refine (((FQC.const false).congr fun G => ?_).imp fun l v hv hv' => ?_).mono (Nat.zero_le _)
    · simp [Profile.batchCheckOfWith, h]
    · subst hv
      cases hv'

theorem fqc_batchCheckOf (P : Profile) (key : Key) (sys : System Goldilocks Digest) (b : Batch) :
    FQC (fun G => P.batchCheckOf key sys G b)
      (byteBatchQueries sys.fri.numQueries P.bounds.shards)
      (fun l v => v = true → StrictAcceptsBatch P key sys l b) :=
  fqc_batchCheckOfWith (qlog := Stark.quotientLog) (P := P) (key := key) (sys := sys) (b := b)

/-- `exists_faithfulBatch`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem exists_faithfulBatchWith {qlog : Stark.Circuit Goldilocks → ℕ} (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    ∃ verifyM : Batch → OracleComp ByteAns Bool,
      ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOfWith (qlog := qlog) key sys G b)
        (byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      ∀ b l, Outcome (verifyM b) l true l → StrictAcceptsBatchWith (qlog := qlog) P key sys l b := by
  choose c hc hrun hpost using fun b => (fqc_batchCheckOfWith (qlog := qlog)) P key sys b
  exact ⟨c, ⟨fun b G => hrun b G, hc⟩, fun b l h => hpost b l true h rfl⟩

/-- **The faithful computation of the batch check.** A computation of `Profile.batchCheckOf` with
at most `byteBatchQueries q S` queries, every accepting run of which from a log `l` back to `l`
makes the check accept with the log-strict challenger `strictLog .v6Batch l` against every oracle
agreeing with `l`. -/
theorem exists_faithfulBatch (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    ∃ verifyM : Batch → OracleComp ByteAns Bool,
      ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b)
        (byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      ∀ b l, Outcome (verifyM b) l true l → StrictAcceptsBatch P key sys l b :=
  exists_faithfulBatchWith (qlog := Stark.quotientLog) (P := P) (key := key) (sys := sys)

end Check

/-! ## Fail-closed -/

section FailClosed

variable {σ : Type}

namespace NoneAbsorbing

variable {C : Challenger (Option σ) Goldilocks GoldilocksExt3 Digest} (hC : NoneAbsorbing C)
include hC

/-- A `none` after the out-of-domain point of a shard makes the shard reject. -/
theorem checkAfterChallengesTensor_of_none (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (sys : System Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (s : Option σ) (beta gamma acc : GoldilocksExt3)
    (hfail : (mainChallenges C s proof).state = none) :
    checkAfterChallengesTensor iM fM C sys proof s beta gamma acc = false := by
  unfold checkAfterChallengesTensor
  dsimp only
  rw [hfail]
  simp [verifyClaimsFromTensor, hC.verifyFromTensor_none]

theorem checkAfterChallengesTensorMultiArity_of_none (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (sys : System Goldilocks Digest)
    (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (s : Option σ) (beta gamma acc : GoldilocksExt3)
    (hfail : (mainChallenges C s proof).state = none) :
    checkAfterChallengesTensorMultiArity iM fM C sys proof s beta gamma acc = false := by
  unfold checkAfterChallengesTensorMultiArity
  dsimp only
  rw [hfail]
  simp [verifyClaimsFromTensorMultiArity, hC.verifyFromTensorMultiArity_none]

/-- `verifyBatchTensor_of_lookup_none`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBatchTensor_of_lookup_noneWith {qlog : Stark.Circuit Goldilocks → ℕ} (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (init : Option σ) (sys : System Goldilocks Digest)
    (b : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hfail : (lookupChallenges C (C.observeAll init (batchFirstMessage sys b.preamble))).2.2 =
      none) :
    verifyBatchTensorWith qlog iM fM C init sys b = false := by
  have hshard : ∀ (beta gamma : GoldilocksExt3) (shard : ℕ)
      (header : ShardHeader Goldilocks Digest)
      (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof),
      shardOkTensorWith qlog iM fM C sys none beta gamma shard header proof = false := by
    intro beta gamma shard header proof
    unfold shardOkTensorWith
    dsimp only
    rw [hC.observe_none, hC.checkAfterChallengesTensor_of_none iM fM sys proof _ _ _ _
      (hC.mainChallenges_none proof)]
    simp
  unfold verifyBatchTensorWith
  dsimp only
  rw [hfail]
  simp only [hshard]
  cases hh : b.preamble.headers.size with
  | zero => simp
  | succ n =>
    cases hp : b.proofs.size with
    | zero => simp
    | succ k =>
      have hl : (b.preamble.headers.toList.zip b.proofs.toList).zipIdx ≠ [] := by
        rw [Ne, ← List.length_eq_zero_iff, List.length_zipIdx, List.length_zip,
          Array.length_toList, Array.length_toList, hh, hp]
        omega
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hl
      rw [hx]
      simp

/-- **A `none` after the lookup challenges makes the batch verifier reject.** -/
theorem verifyBatchTensor_of_lookup_none (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (init : Option σ) (sys : System Goldilocks Digest)
    (b : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hfail : (lookupChallenges C (C.observeAll init (batchFirstMessage sys b.preamble))).2.2 =
      none) :
    verifyBatchTensor iM fM C init sys b = false :=
  verifyBatchTensor_of_lookup_noneWith (qlog := Stark.quotientLog) hC (iM := iM) (fM := fM) (init := init) (sys := sys) (b := b) (hfail := hfail)

/-- `verifyBatchTensorMultiArity_of_lookup_none`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem verifyBatchTensorMultiArity_of_lookup_noneWith {qlog : Stark.Circuit Goldilocks → ℕ} (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (init : Option σ) (sys : System Goldilocks Digest)
    (b : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hfail : (lookupChallenges C (C.observeAll init (batchFirstMessage sys b.preamble))).2.2 =
      none) :
    verifyBatchTensorMultiArityWith qlog iM fM C init sys b = false := by
  have hshard : ∀ (beta gamma : GoldilocksExt3) (shard : ℕ)
      (header : ShardHeader Goldilocks Digest)
      (proof : Proof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof),
      shardOkTensorMultiArityWith qlog iM fM C sys none beta gamma shard header proof = false := by
    intro beta gamma shard header proof
    unfold shardOkTensorMultiArityWith
    dsimp only
    rw [hC.observe_none, hC.checkAfterChallengesTensorMultiArity_of_none iM fM sys proof _ _ _ _
      (hC.mainChallenges_none proof)]
    simp
  unfold verifyBatchTensorMultiArityWith
  dsimp only
  rw [hfail]
  simp only [hshard]
  cases hh : b.preamble.headers.size with
  | zero => simp
  | succ n =>
    cases hp : b.proofs.size with
    | zero => simp
    | succ k =>
      have hl : (b.preamble.headers.toList.zip b.proofs.toList).zipIdx ≠ [] := by
        rw [Ne, ← List.length_eq_zero_iff, List.length_zipIdx, List.length_zip,
          Array.length_toList, Array.length_toList, hh, hp]
        omega
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hl
      rw [hx]
      simp

/-- **A `none` after the lookup challenges makes the multi-arity batch verifier reject.** -/
theorem verifyBatchTensorMultiArity_of_lookup_none (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest) (init : Option σ) (sys : System Goldilocks Digest)
    (b : BatchProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof)
    (hfail : (lookupChallenges C (C.observeAll init (batchFirstMessage sys b.preamble))).2.2 =
      none) :
    verifyBatchTensorMultiArity iM fM C init sys b = false :=
  verifyBatchTensorMultiArity_of_lookup_noneWith (qlog := Stark.quotientLog) hC (iM := iM) (fM := fM) (init := init) (sys := sys) (b := b) (hfail := hfail)

end NoneAbsorbing

end FailClosed

end Cryptix.CertiFRI.P3.ByteFaithful
