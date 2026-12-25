import CryptixProofs.CertiFRI.P3.CommitOutputs

/-!
# The commitments an accepting batch verifier opens are hash outputs

The counterpart of `commitOutputs_of_verifyBatchPinned` (`P3/CommitOutputs.lean`) for the binary
batch verifier without stage-1 pinning, `Stark.verifyBatchTensor`: every shard opens the stage-1,
stage-2 and quotient commitments of its proof and the fixed commitment of the system in the input
checks of FRI, so with at least one query each of them is an output of the input-matrix hasher.
-/

namespace Cryptix.CertiFRI.P3.CommitOutputs

open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark

variable {σ F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]

/-- A property of every commitment of the opening claims holds of the stage-1, stage-2 and
quotient commitments and of the fixed commitment. -/
theorem forall_commitment_openingClaims {IP CP : Type} {P : D → Prop}
    (sys : System F D) (proof : Proof F EF D IP CP) (zeta : EF)
    (h : ∀ i (hi : i < (openingClaims sys proof zeta).size),
      P (openingClaims sys proof zeta)[i].commitment) :
    P proof.stage1Commit ∧ P proof.stage2Commit ∧ P proof.quotientCommit ∧
      ∀ c, sys.preprocessedCommit = some c → P c := by
  unfold openingClaims at h
  cases hc : sys.preprocessedCommit with
  | none =>
    simp only [hc] at h
    refine ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp),
      by simpa using h 2 (by simp), fun _ hc' => by cases hc'⟩
  | some c =>
    simp only [hc] at h
    refine ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp),
      by simpa using h 2 (by simp), fun c' hc' => ?_⟩
    cases hc'
    simpa using h 3 (by simp)

variable [Inhabited D] [DecidableEq D]

/-- An accepted batch has an accepted shard at every proof. -/
theorem shardOkTensor_of_verifyBatchTensor {iM : Mmcs F D} {fM : Mmcs EF D}
    {chal : Challenger σ F EF D} {init : σ} {sys : System F D}
    {b : BatchProof F EF D iM.MultiProof fM.MultiProof}
    (h : verifyBatchTensor iM fM chal init sys b = true)
    {k : ℕ} (hk : k < b.proofs.size) :
    ∃ s beta gamma header,
      shardOkTensor iM fM chal sys s beta gamma k header b.proofs[k] = true := by
  simp only [verifyBatchTensor, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨-, hsz⟩, ⟨-, hall⟩, -⟩ := h
  have hlen : k < ((b.preamble.headers.toList.zip b.proofs.toList).zipIdx).length := by
    simp [hsz, hk]
  have hx := hall _ (List.getElem_mem hlen)
  simp only [List.getElem_zipIdx, List.getElem_zip, Array.getElem_toList, Nat.zero_add] at hx
  exact ⟨_, _, _, _, hx⟩

/-- **An accepting run of the binary batch verifier hashes to every commitment it opens**: with
at least one query, the stage-1, stage-2 and quotient commitments of every shard and the fixed
commitment of the system are outputs of the input-matrix hasher. -/
theorem commitOutputs_of_verifyBatchTensor {H₁ : MerkleHasher F D} {H₂ : MerkleHasher EF D}
    {C : Challenger σ F EF D} {init : σ} {sys : System F D}
    {b : BatchProof F EF D (prunedMmcs H₁).MultiProof (prunedMmcs H₂).MultiProof}
    (hq : 0 < sys.fri.numQueries)
    (h : verifyBatchTensor (prunedMmcs H₁) (prunedMmcs H₂) C init sys b = true)
    {k : ℕ} (hk : k < b.proofs.size) :
    IsHashOutput H₁ b.proofs[k].stage1Commit ∧
      IsHashOutput H₁ b.proofs[k].stage2Commit ∧
      IsHashOutput H₁ b.proofs[k].quotientCommit ∧
      ∀ c, sys.preprocessedCommit = some c → IsHashOutput H₁ c := by
  obtain ⟨_, _, _, _, hs⟩ := shardOkTensor_of_verifyBatchTensor h hk
  simp only [shardOkTensor, checkAfterChallengesTensor, Bool.and_eq_true] at hs
  have hv := hs.2.2.1.2
  exact forall_commitment_openingClaims sys _ _ fun _ hi =>
    isHashOutput_of_verifyClaimsFromTensor hv hq hi

/-- `commitOutputs_of_verifyBatchTensor` for the proof at a given index. -/
theorem commitOutputs_of_verifyBatchTensor_of_getElem? {H₁ : MerkleHasher F D}
    {H₂ : MerkleHasher EF D} {C : Challenger σ F EF D} {init : σ} {sys : System F D}
    {b : BatchProof F EF D (prunedMmcs H₁).MultiProof (prunedMmcs H₂).MultiProof}
    (hq : 0 < sys.fri.numQueries)
    (h : verifyBatchTensor (prunedMmcs H₁) (prunedMmcs H₂) C init sys b = true)
    {k : ℕ} {proof : Proof F EF D (prunedMmcs H₁).MultiProof (prunedMmcs H₂).MultiProof}
    (hp : b.proofs[k]? = some proof) :
    IsHashOutput H₁ proof.stage1Commit ∧ IsHashOutput H₁ proof.stage2Commit ∧
      IsHashOutput H₁ proof.quotientCommit ∧
      ∀ c, sys.preprocessedCommit = some c → IsHashOutput H₁ c := by
  have hk : k < b.proofs.size := (Array.getElem?_eq_some_iff.mp hp).1
  have hpk : b.proofs[k] = proof := Option.some.inj ((Array.getElem?_eq_getElem hk).symm.trans hp)
  subst hpk
  exact commitOutputs_of_verifyBatchTensor hq h hk

end Cryptix.CertiFRI.P3.CommitOutputs
