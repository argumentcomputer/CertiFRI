import CryptixProofs.CertiFRI.P3.CommitOutputs

/-!
# The commitments an accepting variable-arity pinned verifier opens are hash outputs

The variable-arity opening proof (`Fri.verifyClaimsFromTensorMultiArity`) runs the same input
checks as the binary one (`Fri.inputChecks`, inside `Fri.verifyWithTensorMulti`), so with at least
one query every commitment of its claims is an output of the input-matrix hasher
(`isHashOutput_of_verifyClaimsFromTensorMultiArity`). Up the pinned batch verifier this holds for
either arity (`commitOutputs_of_verifyBatchPinned_any`): the stage-1, stage-2 and quotient
commitments of every shard and the fixed commitment of the system.
-/

namespace Cryptix.CertiFRI.P3.CommitOutputs

open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark

section Fri

variable {F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [DecidableEq D] {H : MerkleHasher F D}

theorem inputChecks_of_verifyWithTensorMulti {fM : Mmcs EF D} {params : FriParams}
    {shape : ClaimShape} {arities : List ℕ} {commitments : Array D} {points values : Array EF}
    {proof : FriProof F EF D (prunedMmcs H).MultiProof fM.MultiProof}
    {ch : TensorChallenges EF}
    (h : verifyWithTensorMulti (prunedMmcs H) fM params shape arities commitments points values
      proof ch = true) :
    inputChecks (prunedMmcs H) params shape commitments proof.inputOpenings ch.indices = true := by
  simp only [verifyWithTensorMulti, Bool.and_eq_true] at h
  exact h.1.1.2

/-- **The commitments of the claims of an accepted variable-arity opening proof are outputs.** -/
theorem isHashOutput_of_verifyClaimsFromTensorMultiArity [Inhabited D] {σ : Type}
    {fM : Mmcs EF D} {chal : Challenger σ F EF D} {s : σ} {params : FriParams}
    {claims : Array (CommitmentOpening EF D)}
    {proof : FriProof F EF D (prunedMmcs H).MultiProof fM.MultiProof}
    (h : verifyClaimsFromTensorMultiArity (prunedMmcs H) fM chal s params claims proof = true)
    (hq : 0 < params.numQueries) {i : ℕ} (hi : i < claims.size) :
    IsHashOutput H claims[i].commitment := by
  simp only [verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule, Bool.and_eq_true] at h
  exact isHashOutput_of_inputChecks (inputChecks_of_verifyWithTensorMulti h.2.2) hq
    (b := i) (r := claims[i].commitment) (by simp [claimShape, hi]) (by simp [hi])

end Fri

section Pinned

variable {σ F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D] [DecidableEq D]

/-- With either arity, an accepted check after the challenges opens every commitment of its
claims with an accepted opening proof: its claims' commitments are outputs. -/
theorem isHashOutput_of_checkAfterChallengesPinned {multiArity : Bool} {H₁ : MerkleHasher F D}
    {fM : Mmcs EF D} {chal : Challenger σ F EF D} {sys : System F D}
    {proof : Proof F EF D (prunedMmcs H₁).MultiProof fM.MultiProof} {s : σ}
    {beta gamma acc z0 : EF} {pins : Array (Array EF)}
    (h : checkAfterChallengesPinned multiArity (prunedMmcs H₁) fM chal sys proof s beta gamma acc
      z0 pins = true)
    (hq : 0 < sys.fri.numQueries) {i : ℕ}
    (hi : i < (openingClaimsPinned sys proof (mainChallenges chal s proof).zeta z0 pins).size) :
    IsHashOutput H₁
      (openingClaimsPinned sys proof (mainChallenges chal s proof).zeta z0 pins)[i].commitment := by
  cases multiArity with
  | false =>
    exact isHashOutput_of_verifyClaimsFromTensor
      (verifyClaims_of_checkAfterChallengesPinned h) hq hi
  | true =>
    simp only [checkAfterChallengesPinned, ↓reduceIte, Bool.and_eq_true] at h
    exact isHashOutput_of_verifyClaimsFromTensorMultiArity h.1.2 hq hi

/-- `commitOutputs_of_verifyBatchPinned_any`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem commitOutputs_of_verifyBatchPinned_anyWith {qlog : Cryptix.CertiFRI.Stark.Circuit F → ℕ}
    {multiArity : Bool} {H₁ : MerkleHasher F D}
    {H₂ : MerkleHasher EF D} {C : Challenger σ F EF D} {init : σ} {sys : System F D}
    {pb : PinnedBatchProof F EF D (prunedMmcs H₁).MultiProof (prunedMmcs H₂).MultiProof}
    (hq : 0 < sys.fri.numQueries)
    (h : verifyBatchPinnedWith qlog multiArity (prunedMmcs H₁) (prunedMmcs H₂) C init sys pb = true)
    {k : ℕ} (hk : k < pb.batch.proofs.size) :
    IsHashOutput H₁ pb.batch.proofs[k].stage1Commit ∧
      IsHashOutput H₁ pb.batch.proofs[k].stage2Commit ∧
      IsHashOutput H₁ pb.batch.proofs[k].quotientCommit ∧
      ∀ c, sys.preprocessedCommit = some c → IsHashOutput H₁ c := by
  obtain ⟨_, _, _, _, _, _, hs⟩ := shardOkPinned_of_verifyBatchPinnedWith (qlog := qlog) h hk
  obtain ⟨_, _, hc⟩ := checkAfterChallengesPinned_of_shardOkPinnedWith (qlog := qlog) hs
  exact forall_commitment_openingClaimsPinned sys _ _ _ _ fun _ hi =>
    isHashOutput_of_checkAfterChallengesPinned hc hq hi

/-- **An accepting run of the pinned batch verifier, of either arity, hashes to every commitment
it opens**: with at least one query, the stage-1, stage-2 and quotient commitments of every shard
and the fixed commitment of the system are outputs of the input-matrix hasher. -/
theorem commitOutputs_of_verifyBatchPinned_any {multiArity : Bool} {H₁ : MerkleHasher F D}
    {H₂ : MerkleHasher EF D} {C : Challenger σ F EF D} {init : σ} {sys : System F D}
    {pb : PinnedBatchProof F EF D (prunedMmcs H₁).MultiProof (prunedMmcs H₂).MultiProof}
    (hq : 0 < sys.fri.numQueries)
    (h : verifyBatchPinned multiArity (prunedMmcs H₁) (prunedMmcs H₂) C init sys pb = true)
    {k : ℕ} (hk : k < pb.batch.proofs.size) :
    IsHashOutput H₁ pb.batch.proofs[k].stage1Commit ∧
      IsHashOutput H₁ pb.batch.proofs[k].stage2Commit ∧
      IsHashOutput H₁ pb.batch.proofs[k].quotientCommit ∧
      ∀ c, sys.preprocessedCommit = some c → IsHashOutput H₁ c :=
  commitOutputs_of_verifyBatchPinned_anyWith (qlog := Stark.quotientLog) (hq := hq) (h := h)
    (hk := hk) ..

end Pinned

end Cryptix.CertiFRI.P3.CommitOutputs
