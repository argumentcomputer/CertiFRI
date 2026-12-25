import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardAllMulti

/-!
# The out-of-domain point of shard `0` (variable arity)

The variable-arity counterpart of `zetaOfBatchTensor_eq_mainChallenges`
(`Exec/Stark/ExtractOneShardAll.lean`): the out-of-domain point `zetaOfBatchTensorMulti` of
shard `0` is the `ζ` the ideal challenger samples after the lookup challenges of the batch and the
index `0` of the shard. The rounds up to `ζ` do not depend on the folding arity.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial
open Cryptix.CertiFRI.Exec.Transcript (answer)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [Inhabited D] {fslots slots width : ℕ}

/-- **The out-of-domain point of shard `0`, variable arity**, is the `ζ` of `mainChallenges`
under the ideal challenger, from the state after the lookup challenges of the batch and the index
`0` of the shard. -/
theorem zetaOfBatchTensorMulti_eq_mainChallenges (s₀ : D) (M : StarkModel F EF K)
    (sys : System F D) (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (a : BAttemptPruned F EF D)
    {proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)} (hp : a.proofs[0]? = some proof) :
    zetaOfBatchTensorMulti s₀ M sys f a =
      (mainChallenges (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel)
        ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observe
          (lookupChallenges (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel)
            ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
              (batchFirstMessage sys a.preamble))).2.2 (observeNat 0)) proof).zeta := by
  set next := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width) M sys
    (proof.withPaths #[] #[]) (batchFirstMessage sys a.preamble) [observeNat 0] with hnext
  set ms := fun j => next j (fsTranscriptA (spongeToFS s₀ f) next j) with hms
  have hz : zetaOfBatchTensorMulti s₀ M sys f a =
      Function.surjInv M.surj (answer (spongeToFS s₀ f) ms 3).field := by
    unfold zetaOfBatchTensorMulti; rw [hp]
  have a0 : UAtTensor ms ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll
      UStateTensor.init (batchFirstMessage sys a.preamble)) 0 (batchFirstMessage sys a.preamble)
      false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨-, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (batchFirstMessage sys a.preamble) (ms := ms) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  have hs' := hs.observe (spongeToFS s₀ f) M.toFieldModel (observeNat 0)
  have hlast := tLastField_fsTranscriptA (spongeToFS s₀ f) next
  have h2 : ms 2 = [Observation.ext (lookupChallenges (uChallengerTensor (spongeToFS s₀ f)
      M.toFieldModel) ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll
        UStateTensor.init (batchFirstMessage sys a.preamble))).2.1] ++ [observeNat 0] ++
      secondMessage proof := by
    show Observation.ext (rep M (tLastField (fsTranscriptA (spongeToFS s₀ f) next 2))) ::
      ([observeNat 0] ++ secondMessage (proof.withPaths #[] #[])) = _
    rw [hlast 1, hγ]; rfl
  have h3 : ms (2 + 1) = [.digest proof.quotientCommit] := rfl
  obtain ⟨-, hζ, -⟩ := mainChallenges_ufree M (spongeToFS s₀ f) proof hs' h2 h3
  rw [hz, hζ]

end Cryptix.CertiFRI.Exec.Stark
