import CryptixProofs.CertiFRI.P3.ByteFaithfulZk
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessSingleZk
import Cryptix.CertiFRI.P3.VerifyBytesZkSingle

/-!
# Accepting runs of the hiding byte-level single check are answered by their log

The counterpart of `P3/ByteFaithfulZk.lean` for the hiding single-proof verifier
(`Stark.verifyTensorMultiArityZk`, a profile with `P.multiArity = true`): the lookup challenges
after the first message `firstMessage`, then the check of the one shard
(`fqc_checkAfterChallengesTensorMultiArityZ`, shared with the batch), with no shard index.

## Main definitions

* `ZkSingleAttempt`: a hiding single proof with its claims, the object the byte-level single check
  decides on (`SAttemptPrunedZk` over the byte-level types).
* `StrictAcceptsSingleZk`: acceptance of the single check with the log-strict challenger.

## Main results

* `fqc_verifyTensorMultiArityZk`: every run of the hiding single-proof verifier from a log back
  to itself gives the verdict of the verifier with the log-strict challenger `strictLog sep l`,
  against every oracle agreeing with the log; at most
  `2 · extSampleQueries + byteShardQueries q` queries.
* `exists_faithfulSingleZk`: **a computation of `Profile.singleCheckZkOf` with at most
  `byteBatchQueries q 1` queries** whose accepting runs from a log `l` back to `l` make the check
  accept with the log-strict challenger of `l`.
* `singleCoveredZk_of_singleCheckZkOf`: an accepted single check is within the size bounds.
-/

namespace Cryptix.CertiFRI.P3.ByteFaithful

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Encoding ByteOracle ByteQueries Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire
  Cryptix.CertiFRI.Exec.Stark

/-- A hiding single proof with its claims, over the byte-level types. -/
abbrev ZkSingleAttempt : Type := SAttemptPrunedZk Goldilocks GoldilocksExt3 Digest Salt

/-! ## The hiding single-proof verifier, query by query -/

section VerifierSingle

variable (sep : DomainSep)

/-- The first message of a hiding proof does not read the opening proofs, so it is the same
whether the proof is typed by the hiding commitment schemes of an oracle or by `HidingPaths`. -/
theorem firstMessage_zkMmcsOf (G : DomainSep.KeyedInput → Digest)
    (sys : System Goldilocks Digest) (proof : ZkShardProof) (claims : Array (Array Goldilocks)) :
    firstMessage (InputProof := (zkInputMmcsOf sep G).MultiProof)
        (CommitProof := (zkFriMmcsOf sep G).MultiProof) sys proof claims =
      firstMessage sys proof claims :=
  rfl

/-- **The hiding multi-arity single-proof verifier, query by query.** -/
theorem fqc_verifyTensorMultiArityZk (hp : HidingParams) (init : ChallengerState)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks)) (proof : ZkShardProof) :
    FQC (fun G => verifyTensorMultiArityZk hp (zkInputMmcsOf sep G) (zkFriMmcsOf sep G)
        (challengerOf sep G) init sys claims proof)
      (2 * extSampleQueries + byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyTensorMultiArityZk hp (zkInputMmcsOf sep G)
        (zkFriMmcsOf sep G) (strictLog sep l) (toStrict init) sys claims proof = v) := by
  refine FQC.bindQ (fqc_lookupChallenges sep
      ((firstMessage sys proof claims).foldl ChallengerState.observe3 init))
    (m := byteShardQueries sys.fri.numQueries)
    (W := fun lc G =>
      (shapeOkZk hp sys proof && residual proof == 0) &&
        ((claimsAccumulator lc.1 lc.2.1 claims).1 &&
          checkAfterChallengesTensorMultiArityZk (zkInputMmcsOf sep G) (zkFriMmcsOf sep G)
            (challengerOf sep G) sys proof lc.2.2 lc.1 lc.2.1
            (claimsAccumulator lc.1 lc.2.1 claims).2))
    (PW := fun lc l v => ∀ G, Agrees l G →
      ((shapeOkZk hp sys proof && residual proof == 0) &&
        ((claimsAccumulator lc.1 lc.2.1 claims).1 &&
          checkAfterChallengesTensorMultiArityZk (zkInputMmcsOf sep G) (zkFriMmcsOf sep G)
            (strictLog sep l) sys proof (toStrict lc.2.2) lc.1 lc.2.1
            (claimsAccumulator lc.1 lc.2.1 claims).2)) = v)
    (fun lc => ?_) (fun G => by unfold verifyTensorMultiArityZk; rfl) le_rfl ?_
  · refine FQC.imp (((fqc_checkAfterChallengesTensorMultiArityZ sep sys proof lc.2.2 lc.1 lc.2.1
      (claimsAccumulator lc.1 lc.2.1 claims).2).map fun v =>
        (shapeOkZk hp sys proof && residual proof == 0) &&
          ((claimsAccumulator lc.1 lc.2.1 claims).1 && v)).congr fun _ => rfl) ?_
    intro l v h G hG
    obtain ⟨b, hb, rfl⟩ := h
    rw [hb G hG]
  · intro l lc v hlc h G hG
    rw [← h G hG]
    unfold verifyTensorMultiArityZk
    rw [firstMessage_zkMmcsOf, strictLog_observeAll_toStrict, hlc]
    rfl

end VerifierSingle

/-! ## The hiding single check -/

section CheckSingle

theorem v6ZkSingleInit_exhausted (key : ZkKey) : (v6ZkSingleInit key).exhausted = false := by
  rw [v6ZkSingleInit_eq]
  exact v6ZkBatchInit_exhausted key

/-- Acceptance of the hiding single check of a multi-arity profile with the log-strict
challenger, against every oracle agreeing with the log for the Merkle hashes. -/
def StrictAcceptsSingleZk (P : Stark.Profile) (key : ZkKey) (sys : Stark.System Goldilocks Digest)
    (l : Log ByteAns) (a : ZkSingleAttempt) : Prop :=
  ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
    (P.singleChecksZk sys a.claims a.proof &&
      Stark.verifyTensorMultiArityZk key.hidingParams (zkInputMmcsOf .v6ZkSingle G)
        (zkFriMmcsOf .v6ZkSingle G) (strictLog .v6ZkSingle l) (some (v6ZkSingleInit key)) sys
        a.claims a.proof) = true

theorem fqc_singleCheckZkOf {P : Profile} (hma : P.multiArity = true) (key : ZkKey)
    (sys : System Goldilocks Digest) (a : ZkSingleAttempt) :
    FQC (fun G => P.singleCheckZkOf G key sys a.claims a.proof)
      (byteBatchQueries sys.fri.numQueries 1)
      (fun l v => v = true → StrictAcceptsSingleZk P key sys l a) := by
  by_cases h : P.singleChecksZk sys a.claims a.proof = true
  · have hinit := toStrict_of_not_exhausted (v6ZkSingleInit_exhausted key)
    refine ((((fqc_verifyTensorMultiArityZk .v6ZkSingle key.hidingParams (v6ZkSingleInit key)
      sys a.claims a.proof).map fun v => P.singleChecksZk sys a.claims a.proof && v).congr
        fun G => ?_).imp ?_).mono ?_
    · simp only [Profile.singleCheckZkOf, Profile.verifySingleZkOf, hma, ↓reduceIte]
      rfl
    · rintro l v ⟨w, hw, rfl⟩ hv G hG
      rw [hinit] at hw
      rw [hw G hG]
      exact hv
    · unfold byteBatchQueries
      omega
  · refine (((FQC.const false).congr fun G => ?_).imp fun l v hv hv' => ?_).mono (Nat.zero_le _)
    · simp [Profile.singleCheckZkOf, h]
    · subst hv
      cases hv'

/-- **The faithful computation of the hiding single check** of a multi-arity profile: a
computation of `Profile.singleCheckZkOf` with at most `byteBatchQueries q 1` queries, every
accepting run of which from a log `l` back to `l` makes the check accept with the log-strict
challenger `strictLog .v6ZkSingle l` against every oracle agreeing with `l`. -/
theorem exists_faithfulSingleZk {P : Profile} (hma : P.multiArity = true) (key : ZkKey)
    (sys : System Goldilocks Digest) :
    ∃ verifyM : ZkSingleAttempt → OracleComp ByteAns Bool,
      ByteLink.ComputesByteVerifier (fun G a => P.singleCheckZkOf G key sys a.claims a.proof)
        (byteBatchQueries sys.fri.numQueries 1) verifyM ∧
      ∀ a l, Outcome (verifyM a) l true l → StrictAcceptsSingleZk P key sys l a := by
  choose c hc hrun hpost using fun a => fqc_singleCheckZkOf hma key sys a
  exact ⟨c, ⟨fun a G => hrun a G, hc⟩, fun a l h => hpost a l true h rfl⟩

/-- An accepted hiding single check is within the size bounds of the profile. -/
theorem singleCoveredZk_of_singleCheckZkOf {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {key : ZkKey} {sys : System Goldilocks Digest} {a : ZkSingleAttempt}
    (h : P.singleCheckZkOf G key sys a.claims a.proof = true) :
    SingleCoveredZk P.bounds.toBounds a := by
  obtain ⟨hs, hc, -, -⟩ := Admissible.preambleCoveredOk_spec (Profile.singleCheckZkOf_spec h).1
  have hh : (⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩ :
      ShardHeader Goldilocks Digest) ∈ (zkSinglePreamble a.proof a.claims).headers :=
    Array.mem_toList_iff.mp (List.mem_singleton.mpr rfl)
  exact ⟨hs, (hc _ hh).1, (hc _ hh).2⟩

end CheckSingle

end Cryptix.CertiFRI.P3.ByteFaithful
