import CertiFriProofs.P3.CommitOutputsUnpinned
import CertiFri.MultiArity

/-!
# The commitments an accepting variable-arity batch verifier opens are hash outputs

The counterpart of `commitOutputs_of_verifyBatchTensor` (`P3/CommitOutputsUnpinned.lean`) for the
batch verifier that folds with variable arity, `Stark.verifyBatchTensorMultiArity`: the input
checks of the variable-arity FRI verifier open every committed batch at every query, so with at
least one query the stage-1, stage-2 and quotient commitments of every shard and the fixed
commitment of the system are outputs of the input-matrix hasher.
-/

namespace CertiFri.P3.CommitOutputs

open CertiFri.Fri CertiFri.Stark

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

variable {σ F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D] [DecidableEq D]

/-- An accepted variable-arity batch has an accepted shard at every proof. -/
theorem shardOkTensorMultiArity_of_verifyBatchTensorMultiArity {iM : Mmcs F D}
    {fM : Mmcs EF D} {chal : Challenger σ F EF D} {init : σ} {sys : System F D}
    {b : BatchProof F EF D iM.MultiProof fM.MultiProof}
    (h : verifyBatchTensorMultiArity iM fM chal init sys b = true)
    {k : ℕ} (hk : k < b.proofs.size) :
    ∃ s beta gamma header,
      shardOkTensorMultiArity iM fM chal sys s beta gamma k header b.proofs[k] = true := by
  simp only [verifyBatchTensorMultiArity, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨-, hsz⟩, ⟨-, hall⟩, -⟩ := h
  have hlen : k < ((b.preamble.headers.toList.zip b.proofs.toList).zipIdx).length := by
    simp [hsz, hk]
  have hx := hall _ (List.getElem_mem hlen)
  simp only [List.getElem_zipIdx, List.getElem_zip, Array.getElem_toList, Nat.zero_add] at hx
  exact ⟨_, _, _, _, hx⟩

/-- **An accepting run of the variable-arity batch verifier hashes to every commitment it opens**,
for the proof at index `k`: with at least one query, its stage-1, stage-2 and quotient
commitments and the fixed commitment of the system are outputs of the input-matrix hasher. -/
theorem commitOutputs_of_verifyBatchTensorMultiArity_of_getElem? {H₁ : MerkleHasher F D}
    {H₂ : MerkleHasher EF D} {C : Challenger σ F EF D} {init : σ} {sys : System F D}
    {b : BatchProof F EF D (prunedMmcs H₁).MultiProof (prunedMmcs H₂).MultiProof}
    (hq : 0 < sys.fri.numQueries)
    (h : verifyBatchTensorMultiArity (prunedMmcs H₁) (prunedMmcs H₂) C init sys b = true)
    {k : ℕ} {proof : Proof F EF D (prunedMmcs H₁).MultiProof (prunedMmcs H₂).MultiProof}
    (hp : b.proofs[k]? = some proof) :
    IsHashOutput H₁ proof.stage1Commit ∧ IsHashOutput H₁ proof.stage2Commit ∧
      IsHashOutput H₁ proof.quotientCommit ∧
      ∀ c, sys.preprocessedCommit = some c → IsHashOutput H₁ c := by
  have hk : k < b.proofs.size := (Array.getElem?_eq_some_iff.mp hp).1
  have hpk : b.proofs[k] = proof := Option.some.inj ((Array.getElem?_eq_getElem hk).symm.trans hp)
  subst hpk
  obtain ⟨_, _, _, _, hs⟩ := shardOkTensorMultiArity_of_verifyBatchTensorMultiArity h hk
  simp only [shardOkTensorMultiArity, checkAfterChallengesTensorMultiArity, Bool.and_eq_true] at hs
  have hv := hs.2.2.1.2
  exact forall_commitment_openingClaims sys _ _ fun _ hi =>
    isHashOutput_of_verifyClaimsFromTensorMultiArity hv hq hi

end CertiFri.P3.CommitOutputs
