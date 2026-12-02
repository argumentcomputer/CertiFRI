import CertiFriProofs.P3.ByteFaithfulBatch
import CertiFriProofs.P3.UnpinnedWalkSingle

/-!
# Accepting runs of the byte-level single check are answered by their log

The counterpart of `P3/ByteFaithfulBatch.lean` for the transparent single-proof verifier
(`Stark.verifyTensorMultiArity`, a profile with `P.multiArity = true`) that
`Profile.verifyCompactSingleBytesOf` runs on a decoded compact proof: the lookup challenges after
the first message `firstMessage`, then the check of the proof
(`fqc_checkAfterChallengesTensorMultiArity`, shared with the batch), with no shard index.

## Main definitions

* `StrictAcceptsSingle`: acceptance of the single check with the log-strict challenger.

## Main results

* `fqc_verifyTensorMultiArity`: every run of the single-proof verifier from a log back to itself
  gives the verdict of the verifier with the log-strict challenger `strictLog sep l`, against every
  oracle agreeing with the log; at most `2 · extSampleQueries + byteShardQueries q` queries.
* `exists_faithfulSingle`: **a computation of `Profile.singleCheckOf` with at most
  `byteBatchQueries q 1` queries** whose accepting runs from a log `l` back to `l` make the check
  accept with the log-strict challenger of `l`.
* `singleCovered_of_singleCheckOf`, `preambleCoveredOk_of_singleCheckOf`: an accepted single check
  is within the size bounds.
-/

namespace CertiFri.P3.ByteFaithful

open CertiFri.Oracle CertiFri.Oracle.OracleComp
open Encoding ByteOracle ByteQueries CertiFri.Fri CertiFri.Stark CertiFri.P3.Wire
  CertiFri.Exec.Stark

/-! ## The single-proof verifier, query by query -/

section VerifierSingle

variable (sep : DomainSep)

/-- The first message does not read the opening proofs, so it is the same whether the proof is
typed by the commitment schemes of an oracle or by `PrunedPaths`. -/
theorem firstMessage_prunedMmcs (G : DomainSep.KeyedInput → Digest)
    (sys : System Goldilocks Digest) (proof : PProof) (claims : Array (Array Goldilocks)) :
    Stark.firstMessage (InputProof := (prunedMmcs (baseHasherOf sep G)).MultiProof)
        (CommitProof := (prunedMmcs (ext3HasherOf sep G)).MultiProof) sys proof claims =
      Stark.firstMessage sys proof claims :=
  rfl

/-- **The variable-arity single-proof verifier, query by query.** -/
theorem fqc_verifyTensorMultiArity (init : ChallengerState) (sys : System Goldilocks Digest)
    (claims : Array (Array Goldilocks)) (proof : PProof) :
    FQC (fun G => verifyTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys claims proof)
      (2 * extSampleQueries + byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict init) sys claims proof =
          v) := by
  refine FQC.bindQ (fqc_lookupChallenges sep
      ((firstMessage sys proof claims).foldl ChallengerState.observe3 init))
    (m := byteShardQueries sys.fri.numQueries)
    (W := fun lc G =>
      (shapeOk sys proof && residual proof == 0) &&
        ((claimsAccumulator lc.1 lc.2.1 claims).1 &&
          checkAfterChallengesTensorMultiArity (prunedMmcs (baseHasherOf sep G))
            (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys proof lc.2.2 lc.1 lc.2.1
            (claimsAccumulator lc.1 lc.2.1 claims).2))
    (PW := fun lc l v => ∀ G, Agrees l G →
      ((shapeOk sys proof && residual proof == 0) &&
        ((claimsAccumulator lc.1 lc.2.1 claims).1 &&
          checkAfterChallengesTensorMultiArity (prunedMmcs (baseHasherOf sep G))
            (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys proof (toStrict lc.2.2) lc.1
            lc.2.1 (claimsAccumulator lc.1 lc.2.1 claims).2)) = v)
    (fun lc => ?_) (fun G => by unfold Stark.verifyTensorMultiArity; rfl) le_rfl ?_
  · refine FQC.imp (((fqc_checkAfterChallengesTensorMultiArity sep sys proof lc.2.2 lc.1 lc.2.1
      (claimsAccumulator lc.1 lc.2.1 claims).2).map fun v =>
        (shapeOk sys proof && residual proof == 0) &&
          ((claimsAccumulator lc.1 lc.2.1 claims).1 && v)).congr fun _ => rfl) ?_
    intro l v h G hG
    obtain ⟨b, hb, rfl⟩ := h
    rw [hb G hG]
  · intro l lc v hlc h G hG
    rw [← h G hG]
    simp only [Stark.verifyTensorMultiArity, firstMessage_prunedMmcs, strictLog_observeAll_toStrict,
      hlc]
    rfl

end VerifierSingle

/-! ## The single check -/

section CheckSingle

/-- Acceptance of the single check of a variable-arity profile with the log-strict challenger,
against every oracle agreeing with the log for the Merkle hashes. -/
def StrictAcceptsSingle (P : Stark.Profile) (key : Wire.Key) (sys : Stark.System Goldilocks Digest)
    (l : Log ByteAns) (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) : Prop :=
  ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
    (P.preambleChecks sys (oneShardBatch a.claims a.proof) &&
      Stark.verifyTensorMultiArity (prunedMmcs (baseHasherOf .v6Single G))
        (prunedMmcs (ext3HasherOf .v6Single G)) (strictLog .v6Single l)
        (some (v6SingleInit key)) sys a.claims a.proof) = true

theorem fqc_singleCheckOf {P : Profile} (hma : P.multiArity = true) (key : Key)
    (sys : System Goldilocks Digest) (a : SAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    FQC (fun G => P.singleCheckOf G key sys a.claims a.proof)
      (byteBatchQueries sys.fri.numQueries 1)
      (fun l v => v = true → StrictAcceptsSingle P key sys l a) := by
  by_cases h : P.preambleChecks sys (oneShardBatch a.claims a.proof) = true
  · have hinit := toStrict_of_not_exhausted (UnpinnedWalkSingle.v6SingleInit_exhausted key)
    refine ((((fqc_verifyTensorMultiArity .v6Single (v6SingleInit key) sys a.claims
      a.proof).map fun v => P.preambleChecks sys (oneShardBatch a.claims a.proof) && v).congr
        fun G => ?_).imp ?_).mono ?_
    · simp only [Profile.singleCheckOf, Profile.verifySingleOf, hma, ↓reduceIte]
    · rintro l v ⟨w, hw, rfl⟩ hv G hG
      rw [hinit] at hw
      rw [hw G hG]
      exact hv
    · unfold byteBatchQueries
      omega
  · refine (((FQC.const false).congr fun G => ?_).imp fun l v hv hv' => ?_).mono (Nat.zero_le _)
    · simp [Profile.singleCheckOf, h]
    · subst hv
      cases hv'

/-- **The faithful computation of the single check** of a variable-arity profile: a computation
of `Profile.singleCheckOf` with at most `byteBatchQueries q 1` queries, every accepting run of
which from a log `l` back to `l` makes the check accept with the log-strict challenger
`strictLog .v6Single l` against every oracle agreeing with `l`. -/
theorem exists_faithfulSingle {P : Profile} (hma : P.multiArity = true) (key : Key)
    (sys : System Goldilocks Digest) :
    ∃ verifyM : SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool,
      ByteLink.ComputesByteVerifier (fun G a => P.singleCheckOf G key sys a.claims a.proof)
        (byteBatchQueries sys.fri.numQueries 1) verifyM ∧
      ∀ a l, Outcome (verifyM a) l true l → StrictAcceptsSingle P key sys l a := by
  choose c hc hrun hpost using fun a => fqc_singleCheckOf hma key sys a
  exact ⟨c, ⟨fun a G => hrun a G, hc⟩, fun a l h => hpost a l true h rfl⟩

/-- The preamble of an accepted single check is within the size bounds of the profile. -/
theorem preambleCoveredOk_of_preambleChecks {P : Profile} {sys : System Goldilocks Digest}
    {claims : Array (Array Goldilocks)} {p : ShardProof}
    (h : P.preambleChecks sys (oneShardBatch claims p) = true) :
    Admissible.preambleCoveredOk P.bounds
      ⟨#[⟨p.active, p.stage1Commit, p.logDegrees, claims⟩], #[]⟩ = true :=
  (Profile.preambleChecks_spec h).1

/-- An accepted single check is within the size bounds of the profile. -/
theorem singleCovered_of_preambleChecks {P : Profile} {sys : System Goldilocks Digest}
    {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (h : P.preambleChecks sys (oneShardBatch a.claims a.proof) = true) :
    CoveredPruned P.bounds.toBounds a := by
  obtain ⟨-, hc, -, -⟩ := Admissible.preambleCoveredOk_spec
    (preambleCoveredOk_of_preambleChecks h)
  have hh : (⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩ :
      ShardHeader Goldilocks Digest) ∈
      (⟨#[⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩], #[]⟩ :
        BatchPreamble Goldilocks Digest).headers :=
    Array.mem_toList_iff.mp (List.mem_singleton.mpr rfl)
  exact ⟨(hc _ hh).1, (hc _ hh).2⟩

/-- An accepted single check is within the size bounds of the profile. -/
theorem singleCovered_of_singleCheckOf {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {key : Key} {sys : System Goldilocks Digest}
    {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (h : P.singleCheckOf G key sys a.claims a.proof = true) :
    CoveredPruned P.bounds.toBounds a :=
  singleCovered_of_preambleChecks (Bool.and_eq_true_iff.mp h).1

end CheckSingle

end CertiFri.P3.ByteFaithful
