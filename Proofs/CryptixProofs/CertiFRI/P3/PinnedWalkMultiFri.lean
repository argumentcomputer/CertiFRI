import CryptixProofs.CertiFRI.P3.PinnedWalkMultiGrammar
import CryptixProofs.CertiFRI.P3.PinnedWalkFri

/-!
# The variable-arity opening proof under the two challengers

From related states (`RS`, `P3/PinnedWalkStep.lean`) after the round that ends with the
out-of-domain point, the variable-arity tensor-batched opening proof
(`Fri.verifyClaimsFromTensorMultiArity`) accepted with the log-strict challenger is accepted with
the ideal challenger, when the rounds of the chain are those of the opening proof and the grammar
schedules them as the verifier samples. The transcript is that of the binary opening proof
(`P3/PinnedWalkFri.lean`) with `R = (scheduleOfShape params shape).length` folding rounds and the
final message `finalMessageMulti` (`ByteQueries.transcriptTailTensorMulti_eq`), so the folding
rounds are `commitPhase_joint` and the rest of the argument is that of
`verifyClaimsFromTensor_joint`.
-/

namespace Cryptix.CertiFRI.P3.PinnedWalkMulti

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling
open PinnedWalk

section Fri

variable {sep : DomainSep} {l : Log ByteAns} {G : Grammar} {ms : ℕ → RawMsg}
  {fslots slots : ℕ} (s₀ : Digest) (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)

theorem verifyWithTensorMulti_facts {iM : Mmcs Goldilocks Digest} {fM : Mmcs GoldilocksExt3 Digest}
    {params : FriParams} {shape : ClaimShape} {arities : List ℕ} {cm : Array Digest}
    {pts vals : Array GoldilocksExt3}
    {proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof}
    {ch : TensorChallenges GoldilocksExt3}
    (h : verifyWithTensorMulti iM fM params shape arities cm pts vals proof ch = true) :
    ch.powOk = true ∧
      ∀ t < params.numQueries, ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape := by
  unfold verifyWithTensorMulti at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hpow, -⟩, hall⟩, -⟩, -⟩, -⟩ := h
  refine ⟨hpow, fun t ht => ?_⟩
  have := List.all_eq_true.mp hall t (List.mem_range.mpr ht)
  exact of_decide_eq_true this

theorem finalPoly_size_of_shapeOkMultiArity {arities : List ℕ} {params : FriParams}
    {shape : ClaimShape} {cm : Array Digest} {pts vals : Array GoldilocksExt3} {IP CP : Type}
    {proof : FriProof Goldilocks GoldilocksExt3 Digest IP CP}
    (h : shapeOkMultiArity (F := Goldilocks) arities params shape cm pts vals proof = true) :
    proof.finalPoly.size = params.finalPolyLen := by
  simp only [shapeOkMultiArity, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

theorem finalPoly_ne_of_shapeOkMultiArity {arities : List ℕ} {params : FriParams}
    {shape : ClaimShape} {cm : Array Digest} {pts vals : Array GoldilocksExt3} {IP CP : Type}
    {proof : FriProof Goldilocks GoldilocksExt3 Digest IP CP}
    (h : shapeOkMultiArity (F := Goldilocks) arities params shape cm pts vals proof = true) :
    proof.finalPoly.size ≠ 0 := by
  rw [finalPoly_size_of_shapeOkMultiArity h, FriParams.finalPolyLen]
  exact (Nat.two_pow_pos _).ne'

/-- **The variable-arity opening proof**: accepted with the log-strict challenger from round `j`,
it is accepted with the ideal challenger. -/
theorem verifyClaimsFromTensorMultiArity_joint (hc : CouplingFacts sep l G s₀ f)
    (hfslots : 0 < fslots) (hslots : 0 < slots) (iM : Mmcs Goldilocks Digest)
    (fM : Mmcs GoldilocksExt3 Digest)
    (params : FriParams) (claims : Array (CommitmentOpening GoldilocksExt3 Digest))
    (proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof) {j : ℕ}
    {s : ChallengerState} {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (h : RS sep l G ms j (G.sched (histOf ms (j + 1))) s t)
    (hne : G.sched (histOf ms (j + 1)) ≠ [])
    (hV : ms (j + 1) = (claimValues claims).toList.map .ext)
    (hVne : (claimValues claims).toList ≠ [])
    (hVs : G.sched (histOf ms (j + 1 + 1)) = List.replicate
      (tensorNumChallenges (maxWidth (claimShape claims)) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims))) true)
    (hVok : RoundOK G ms (j + 1))
    (hK : tensorNumChallenges (maxWidth (claimShape claims)) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)) ≤ fslots)
    (hKpos : 0 < tensorNumChallenges (maxWidth (claimShape claims)) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (hC : ∀ r < roundsM params (claimShape claims),
      ms (j + 1 + r + 1) = .digest (proof.commitPhaseCommits.getD r default) ::
          (if params.commitPowBits = 0 then [] else [.base (proof.commitPowWitnesses.getD r 0)]) ∧
        G.sched (histOf ms (j + 1 + r + 1 + 1)) =
          (if params.commitPowBits = 0 then [] else [false]) ++ [true] ∧
        RoundOK G ms (j + 1 + r + 1))
    (hF : ms (j + 1 + roundsM params (claimShape claims) + 1) =
      finalMessageMulti (scheduleOfShape params (claimShape claims)) proof.finalPoly ++
        (if params.queryPowBits = 0 then [] else [.base proof.queryPowWitness]))
    (hFs : G.sched (histOf ms (j + 1 + roundsM params (claimShape claims) + 1 + 1)) =
      (if params.queryPowBits = 0 then [] else [false]) ++ List.replicate params.numQueries false)
    (hFok : RoundOK G ms (j + 1 + roundsM params (claimShape claims) + 1))
    (hQ : params.numQueries + 1 ≤ slots)
    (hn : logMaxHeight params.logBlowup (claimShape claims) < 64)
    (hacc : verifyClaimsFromTensorMultiArity iM fM (strictLog sep l) (some s) params claims proof =
      true) :
    verifyClaimsFromTensorMultiArity iM fM (idealChal s₀ f) t params claims proof = true := by
  have hNA := noneAbsorbing_strictLog sep l
  unfold verifyClaimsFromTensorMultiArity verifyFromTensorMultiArity verifyFromTensorWithSchedule
    at hacc ⊢
  unfold roundsM at hC hF hFs hFok
  set shape := claimShape claims with hshape
  set arities := scheduleOfShape params shape with harities
  set W := maxWidth shape
  set M := maxOpeningsPerHeight params.logBlowup shape
  set R := arities.length with hRdef
  simp only [Bool.and_eq_true] at hacc ⊢
  obtain ⟨hwu, hsh, hvw⟩ := hacc
  refine ⟨hwu, hsh, ?_⟩
  have hfinal : proof.finalPoly.size ≠ 0 := finalPoly_ne_of_shapeOkMultiArity hsh
  -- the claimed values
  obtain ⟨o, os, hvs⟩ := List.exists_cons_of_ne_nil
    ((fun h0 => hVne (List.map_eq_nil_iff.mp h0)) : (claimValues claims).toList.map
      (Observation.ext (F := Goldilocks) (D := Digest)) ≠ [])
  have hA5 := RA.observeAll s₀ f os (h.close s₀ f rfl hne o)
  rw [List.singleton_append, ← hvs, ← hV] at hA5
  have hS5 := hA5.start hVok
  have hobsS : (strictLog sep l).observeAll (some s) ((claimValues claims).toList.map .ext) =
      some (os.foldl ChallengerState.observe3 (s.observe3 o)) := by
    rw [hvs, strictLog_observeAll_some]
    rfl
  have hobsI : (idealChal s₀ f).observeAll t ((claimValues claims).toList.map .ext) =
      (idealChal s₀ f).observeAll ((idealChal s₀ f).observe t o) os := by
    rw [hvs]
    rfl
  unfold transcriptFromTensorMulti at hvw ⊢
  rw [ByteQueries.transcriptTailTensorMulti_eq] at hvw ⊢
  rw [hobsS] at hvw
  rw [hobsI]
  set s5 := os.foldl ChallengerState.observe3 (s.observe3 o)
  set t5 := (idealChal s₀ f).observeAll ((idealChal s₀ f).observe t o) os
  -- the tensor schedule
  obtain ⟨hpowT, hidx⟩ := verifyWithTensorMulti_facts hvw
  cases hA : (TensorSchedule.sample (strictLog sep l) (some s5) W M).2 with
  | none =>
    exfalso
    have := hNA.tailAfterSchedule_of_none params shape proof R
      (finalMessageMulti arities proof.finalPoly)
      (TensorSchedule.sample (strictLog sep l) (some s5) W M) (Nat.zero_le _) (by rw [hA]; rfl)
    rw [this] at hpowT
    exact Bool.false_ne_true hpowT
  | some sA =>
  have hA' := hA
  rw [FailClosed.tensorScheduleSample_eq] at hA'
  cases hW1 : (sampleExtMany (strictLog sep l) (tensorNumChallenges W) (some s5)).2 with
  | none =>
    rw [hW1, hNA.sampleExtMany_none] at hA'
    cases hA'
  | some sW =>
  rw [hW1] at hA'
  have hpre1 : [] ++ List.replicate (tensorNumChallenges W) true <+:
      G.sched (histOf ms (j + 1 + 1)) := by
    rw [hVs, List.replicate_add, List.nil_append]
    exact List.prefix_append _ _
  obtain ⟨hv1, hS6⟩ := hS5.sampleExtMany s₀ f hc _ hpre1 (by simp; omega) hW1
  rw [List.nil_append] at hS6
  have hpre2 : List.replicate (tensorNumChallenges W) true ++
      List.replicate (tensorNumChallenges M) true <+: G.sched (histOf ms (j + 1 + 1)) := by
    rw [hVs, List.replicate_add]
  obtain ⟨hv2, hS7⟩ := hS6.sampleExtMany s₀ f hc _ hpre2
    (by rw [List.count_replicate_self]; omega) hA'
  rw [← List.replicate_add, ← hVs] at hS7
  have hsch : (TensorSchedule.sample (strictLog sep l) (some s5) W M).1 =
      (TensorSchedule.sample (idealChal s₀ f) t5 W M).1 := by
    rw [FailClosed.tensorScheduleSample_eq, FailClosed.tensorScheduleSample_eq, hv1, hW1, hv2]
  have hschI : (TensorSchedule.sample (idealChal s₀ f) t5 W M).2 =
      (sampleExtMany (idealChal s₀ f) (tensorNumChallenges M)
        (sampleExtMany (idealChal s₀ f) (tensorNumChallenges W) t5).2).2 := by
    rw [FailClosed.tensorScheduleSample_eq]
  rw [← hschI] at hS7
  -- the folding rounds
  cases hR : (commitPhase (strictLog sep l) params.commitPowBits proof.commitPhaseCommits
      proof.commitPowWitnesses R (some sA)).2.2 with
  | none =>
    exfalso
    have := hNA.tailAfterSchedule_of_none params shape proof R
      (finalMessageMulti arities proof.finalPoly)
      (TensorSchedule.sample (strictLog sep l) (some s5) W M) (le_refl R) (by rw [hA]; exact hR)
    rw [this] at hpowT
    exact Bool.false_ne_true hpowT
  | some sR =>
  obtain ⟨hβ, hpw, hSR, hneR⟩ := commitPhase_joint s₀ f hc hfslots hslots params.commitPowBits
    proof.commitPhaseCommits proof.commitPowWitnesses hS7 (by rw [hVs]; simp; omega) R hC hR
  -- the final message
  have hfm : finalMessageMulti (F := Goldilocks) (D := Digest) arities proof.finalPoly ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp only [finalMessageMulti, List.length_append, List.length_map, Array.length_toList,
      List.length_nil] at hlen
    omega
  obtain ⟨fo, fos, hfos⟩ := List.exists_cons_of_ne_nil hfm
  have hAF := RA.observeAll s₀ f fos (hSR.close s₀ f rfl hneR fo)
  rw [List.singleton_append, ← hfos] at hAF
  have hobsF : (strictLog sep l).observeAll (some sR) (finalMessageMulti arities proof.finalPoly) =
      some (fos.foldl ChallengerState.observe3 (sR.observe3 fo)) := by
    rw [hfos, strictLog_observeAll_some]
    rfl
  set tR := (commitPhase (idealChal s₀ f) params.commitPowBits proof.commitPhaseCommits
      proof.commitPowWitnesses R (TensorSchedule.sample (idealChal s₀ f) t5 W M).2).2.2
  have hobsFI : (idealChal s₀ f).observeAll tR (finalMessageMulti arities proof.finalPoly) =
      (idealChal s₀ f).observeAll ((idealChal s₀ f).observe tR fo) fos := by
    rw [hfos]
    rfl
  -- the query proof of work
  simp only [ByteQueries.tailAfterSchedule] at hpowT hidx
  rw [hA, hR, hobsF] at hpowT hidx
  have hpw2 := (Bool.and_eq_true_iff.mp hpowT).2
  obtain ⟨sQ, hQs⟩ := Option.isSome_iff_exists.mp
    (strictLog_checkWitness_isSome sep l hpw2)
  obtain ⟨hvq, hSQ⟩ := hAF.checkWitness s₀ f hc hslots params.queryPowBits proof.queryPowWitness
    (by rw [hF]) hFok (fun hb => by rw [hFs]; simp [hb]) hQs
  -- the query indices
  have hix : (strictLog sep l).sampleIndices (logMaxHeight params.logBlowup shape)
      params.numQueries ((strictLog sep l).checkWitness
        (some (fos.foldl ChallengerState.observe3 (sR.observe3 fo))) params.queryPowBits
        proof.queryPowWitness).2 =
      (idealChal s₀ f).sampleIndices (logMaxHeight params.logBlowup shape) params.numQueries
        ((idealChal s₀ f).checkWitness
          ((idealChal s₀ f).observeAll ((idealChal s₀ f).observe tR fo) fos)
          params.queryPowBits proof.queryPowWitness).2 := by
    rw [hQs]
    refine hSQ.sampleIndices s₀ f hc _ params.numQueries (by rw [hFs]) ?_ ?_
    · split <;> simp <;> omega
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hk' : k < params.numQueries := by rw [length_sampleIndices] at hk; exact hk
      have := hidx k hk'
      rw [hQs, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hk,
        Option.getD_some] at this
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hn.le)
  have key : ByteQueries.tailAfterSchedule (strictLog sep l) params shape proof R
        (finalMessageMulti arities proof.finalPoly)
        (TensorSchedule.sample (strictLog sep l) (some s5) W M) =
      ByteQueries.tailAfterSchedule (idealChal s₀ f) params shape proof R
        (finalMessageMulti arities proof.finalPoly)
        (TensorSchedule.sample (idealChal s₀ f) t5 W M) := by
    simp only [ByteQueries.tailAfterSchedule]
    rw [hA, hR, hobsF, hobsFI, hix, hsch, hβ, hpw, hvq]
  rw [key] at hvw
  exact hvw

end Fri

end Cryptix.CertiFRI.P3.PinnedWalkMulti
