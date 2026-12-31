import CryptixProofs.CertiAkita.V7PhysicalState

/-!
# Complete pinned batch substitution at the production challenger

The proof follows every challenge draw, including shared stage-1 and
lookup draws, individual shards and the variable-arity FRI verifier.
The commitment backends are arbitrary and unchanged. Failing branches
are included, so the result is equality of the two Boolean executions.
-/

namespace Cryptix.CertiAkita.V7.Physical

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Cryptix.CertiWHIR.Hop3Air

attribute [local irreducible] v7BatchChallenger challenger concrete

variable {s : State} {IP CP : Type}

theorem fields (h : Valid s) (n : ℕ) :
    sampleExtMany (challenger concrete) n s = sampleExtMany v7BatchChallenger n s ∧
    Valid (sampleExtMany v7BatchChallenger n s).2 := by
  induction n generalizing s with
  | zero => exact ⟨rfl,h⟩
  | succ i ih =>
    obtain ⟨eq,next⟩ := ih h.extension
    simp only [sampleExtMany,extension_sample_eq h,eq]
    exact ⟨trivial,next⟩

theorem tensor (h : Valid s) (W M : ℕ) :
    TensorSchedule.sample (challenger concrete) s W M =
      TensorSchedule.sample v7BatchChallenger s W M ∧
    Valid (TensorSchedule.sample v7BatchChallenger s W M).2 := by
  obtain ⟨col,t⟩ := fields h (tensorNumChallenges W)
  obtain ⟨opn,u⟩ := fields t (tensorNumChallenges M)
  simp only [TensorSchedule.sample,col,opn]
  exact ⟨trivial,u⟩

theorem commits (h : Valid s) (pow : ℕ) (roots : Array Digest64) (ws : Array Goldilocks)
    (n : ℕ) :
    commitPhase (challenger concrete) pow roots ws n s =
      commitPhase v7BatchChallenger pow roots ws n s ∧
    Valid (commitPhase v7BatchChallenger pow roots ws n s).2.2 := by
  induction n with
  | zero => exact ⟨rfl,h⟩
  | succ i ih =>
    have t := ih.2.observe (.digest (roots.getD i default))
    have u := t.witness pow (ws.getD i 0)
    simp only [commitPhase,ih.1,observe_eq,witness_eq t,extension_sample_eq u]
    exact ⟨trivial,u.extension⟩

theorem tail (h : Valid s) (p : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (π : FriProof Goldilocks GoldilocksExt5 Digest64 IP CP) :
    transcriptTailTensorMulti (challenger concrete) s p shape arities π =
      transcriptTailTensorMulti v7BatchChallenger s p shape arities π := by
  obtain ⟨sched,t⟩ := tensor h (maxWidth shape) (maxOpeningsPerHeight p.logBlowup shape)
  obtain ⟨folds,u⟩ := commits t p.commitPowBits π.commitPhaseCommits
    π.commitPowWitnesses arities.length
  have v := u.observeAll (finalMessageMulti arities π.finalPoly)
  have w := v.witness p.queryPowBits π.queryPowWitness
  simp only [transcriptTailTensorMulti,sched,folds,observations_eq,witness_eq v,indices_eq w]

variable (input : Mmcs Goldilocks Digest64) (fri : Mmcs GoldilocksExt5 Digest64)

theorem opening (h : Valid s) (p : FriParams) (claims : V7Duplex.Claims)
    (π : FriProof Goldilocks GoldilocksExt5 Digest64 input.MultiProof fri.MultiProof) :
    verifyClaimsFromTensorMultiArity input fri (challenger concrete) s p claims π =
      verifyClaimsFromTensorMultiArity input fri v7BatchChallenger s p claims π := by
  unfold verifyClaimsFromTensorMultiArity verifyFromTensorMultiArity verifyFromTensorWithSchedule
    transcriptFromTensorMulti
  rw [observations_eq,tail (h.observeAll _)]

theorem main (h : Valid s) (π : Proof Goldilocks GoldilocksExt5 Digest64 IP CP) :
    mainChallenges (challenger concrete) s π = mainChallenges v7BatchChallenger s π ∧
    Valid (mainChallenges v7BatchChallenger s π).state := by
  have t := h.observeAll (secondMessage π)
  have u := t.extension.observe (.digest π.quotientCommit)
  simp only [mainChallenges,observations_eq,extension_sample_eq t,observe_eq,extension_sample_eq u]
  exact ⟨trivial,u.extension⟩

theorem shard (h : Valid s) (sys : Sys) (β γ z₀ : GoldilocksExt5)
    (i : ℕ) (hdr : V7Duplex.Header) (pins : V7Duplex.Pins)
    (π : Proof Goldilocks GoldilocksExt5 Digest64 input.MultiProof fri.MultiProof) :
    shardOkPinned true input fri (challenger concrete) sys s β γ z₀ i hdr pins π =
      shardOkPinned true input fri v7BatchChallenger sys s β γ z₀ i hdr pins π := by
  obtain ⟨values,t⟩ := main (h.observe (observeNat i)) π
  simp only [shardOkPinned,observe_eq,checkAfterChallengesPinned,ite_true,values,opening input fri t]

theorem lookup (h : Valid s) :
    lookupChallenges (challenger concrete) s = lookupChallenges v7BatchChallenger s ∧
    Valid (lookupChallenges v7BatchChallenger s).2.2 := by
  have t := h.extension.observe (.ext (v7BatchChallenger.sampleExt s).1)
  simp only [lookupChallenges,extension_sample_eq h,observe_eq,extension_sample_eq t]
  exact ⟨trivial,t.extension.observe _⟩

attribute [local irreducible] shardOkPinned lookupChallenges messagesAccumulator
  pinsOk batchFirstMessage pinnedMessage Stark.shapeOk

theorem batch (h : Valid s) (sys : Sys)
    (a : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 input.MultiProof fri.MultiProof) :
    verifyBatchPinned true input fri (challenger concrete) s sys a =
      verifyBatchPinned true input fri v7BatchChallenger s sys a := by
  have z := h.observeAll (batchFirstMessage sys a.batch.preamble)
  obtain ⟨chals,t⟩ := lookup (z.extension.observeAll (pinnedMessage a.pinned))
  simp only [verifyBatchPinned,observations_eq,extension_sample_eq z,chals,shard input fri t]

theorem verify_eq (sys : Sys) (vk : Digest64)
    (a : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 input.MultiProof fri.MultiProof) :
    verifyBatchPinned true input fri (challenger concrete) (start concrete sys vk) sys a =
      verifyBatchPinned true input fri v7BatchChallenger (V7Duplex.start sys vk) sys a := by
  rw [batch input fri (valid_start ..), start_eq]

end Cryptix.CertiAkita.V7.Physical
