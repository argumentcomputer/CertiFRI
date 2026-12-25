import CryptixProofs.CertiFRI.P3.PinnedWalkStep

/-!
# The opening proof under the two challengers

From related states (`RS`, `P3/PinnedWalkStep.lean`) after the round that ends with the
out-of-domain point, the tensor-batched opening proof (`Fri.verifyClaimsFromTensor`) accepted with
the log-strict challenger is accepted with the ideal challenger, when the rounds of the chain are
those of the opening proof and the grammar schedules them as the verifier samples:

* round `j + 1`: the claimed values; `kCol + kOpen` extension elements (the tensor schedule);
* round `j + 1 + r + 1`, `r < R`: the commitment of folding round `r` and its proof-of-work
  witness if the folding rounds have proof-of-work bits; a word for the check, then the folding
  challenge;
* round `j + 1 + R + 1`: the final polynomial with the arities, and the query witness if the
  query phase has proof-of-work bits; a word for the check, then one word per query.

`commitPhase_joint`: the folding rounds give the same challenges and verdicts while the log-strict
state is `some`. `verifyClaimsFromTensor_joint`: the opening proof. The acceptance by the
log-strict challenger gives that every state along the run is `some`: a `none` makes the
proof-of-work verdict false (`NoneAbsorbing.tailAfterSchedule_of_none`), and a failed query index
is `poison`, which no index check accepts.
-/

namespace Cryptix.CertiFRI.P3.PinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling

section Fri

variable {sep : DomainSep} {l : Log ByteAns} {G : Grammar} {ms : ℕ → RawMsg}
  {fslots slots : ℕ} (s₀ : Digest) (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)

/-- **The folding rounds.** From round `j` with its schedule exhausted, `R` folding rounds give
the same folding challenges and proof-of-work verdicts on both sides while the log-strict state
stays `some`, and end related in round `j + R` with its schedule exhausted. -/
theorem commitPhase_joint (hc : CouplingFacts sep l G s₀ f) (hfslots : 0 < fslots)
    (hslots : 0 < slots) (cpb : ℕ) (commits : Array Digest) (wits : Array Goldilocks) {j : ℕ}
    {sA : ChallengerState} {tA : UStateTensor Goldilocks GoldilocksExt3 Digest}
    (h0 : RS sep l G ms j (G.sched (histOf ms (j + 1))) sA tA)
    (hne0 : G.sched (histOf ms (j + 1)) ≠ []) :
    ∀ (R : ℕ) {sR : ChallengerState},
      (∀ r < R, ms (j + r + 1) = .digest (commits.getD r default) ::
          (if cpb = 0 then [] else [.base (wits.getD r 0)]) ∧
        G.sched (histOf ms (j + r + 1 + 1)) = (if cpb = 0 then [] else [false]) ++ [true] ∧
        RoundOK G ms (j + r + 1)) →
      (commitPhase (strictLog sep l) cpb commits wits R (some sA)).2.2 = some sR →
      (commitPhase (strictLog sep l) cpb commits wits R (some sA)).1 =
          (commitPhase (idealChal s₀ f) cpb commits wits R tA).1 ∧
        (commitPhase (strictLog sep l) cpb commits wits R (some sA)).2.1 =
          (commitPhase (idealChal s₀ f) cpb commits wits R tA).2.1 ∧
        RS sep l G ms (j + R) (G.sched (histOf ms (j + R + 1))) sR
          (commitPhase (idealChal s₀ f) cpb commits wits R tA).2.2 ∧
        G.sched (histOf ms (j + R + 1)) ≠ []
  | 0, sR, _, hs => by
    cases hs
    exact ⟨rfl, rfl, h0, hne0⟩
  | R + 1, sR, hR, hs => by
    have hNA := noneAbsorbing_strictLog sep l
    simp only [Fri.commitPhase] at hs ⊢
    cases hp : (commitPhase (strictLog sep l) cpb commits wits R (some sA)).2.2 with
    | none =>
      rw [hp, hNA.observe_none, hNA.checkWitness_none, hNA.sampleExt_none] at hs
      cases hs
    | some sP =>
      obtain ⟨hβ, hpw, hRS, hne⟩ := commitPhase_joint hc hfslots hslots cpb commits wits h0 hne0 R
        (fun r hr => hR r (Nat.lt_succ_of_lt hr)) hp
      obtain ⟨hmsR, hschR, hokR⟩ := hR R (Nat.lt_succ_self R)
      rw [hp] at hs
      have hA := hRS.close s₀ f rfl hne (.digest (commits.getD R default))
      have hobs : (strictLog sep l).observe (some sP) (.digest (commits.getD R default)) =
          some (sP.observe3 (.digest (commits.getD R default))) := rfl
      rw [hobs] at hs ⊢
      cases hw : ((strictLog sep l).checkWitness
          (some (sP.observe3 (.digest (commits.getD R default)))) cpb (wits.getD R 0)).2 with
      | none => rw [hw, hNA.sampleExt_none] at hs; cases hs
      | some sW =>
        obtain ⟨hvw, hW⟩ := hA.checkWitness s₀ f hc hslots cpb (wits.getD R 0)
          (by rw [hmsR]; rfl) hokR
          (fun hb => by rw [hschR]; simp [hb]) hw
        rw [hw] at hs
        obtain ⟨hvb, hB⟩ := hW.sampleExt s₀ f hc (by rw [hschR])
          (by split <;> simp [hfslots]) hs
        refine ⟨by rw [hβ, hvb], by rw [hpw, hvw], ?_, ?_⟩
        · show RS sep l G ms (j + R + 1) (G.sched (histOf ms (j + R + 1 + 1))) sR _
          rw [hschR]
          exact hB
        · show G.sched (histOf ms (j + R + 1 + 1)) ≠ []
          rw [hschR]; simp

theorem length_sampleIndices {σ F EF D : Type} (chal : Challenger σ F EF D) (bits : ℕ) :
    ∀ (c : ℕ) (s : σ), (chal.sampleIndices bits c s).length = c
  | 0, _ => rfl
  | c + 1, s => by
    rw [Challenger.sampleIndices, List.length_cons, length_sampleIndices chal bits c]

theorem verifyWithTensor_facts {iM : Mmcs Goldilocks Digest} {fM : Mmcs GoldilocksExt3 Digest}
    {params : FriParams} {shape : ClaimShape} {cm : Array Digest}
    {pts vals : Array GoldilocksExt3}
    {proof : FriProof Goldilocks GoldilocksExt3 Digest iM.MultiProof fM.MultiProof}
    {ch : TensorChallenges GoldilocksExt3}
    (h : verifyWithTensor iM fM params shape cm pts vals proof ch = true) :
    ch.powOk = true ∧
      ∀ t < params.numQueries, ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape := by
  unfold verifyWithTensor at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hpow, -⟩, hall⟩, -⟩, -⟩, -⟩ := h
  refine ⟨hpow, fun t ht => ?_⟩
  have := List.all_eq_true.mp hall t (List.mem_range.mpr ht)
  exact of_decide_eq_true this

/-- **The opening proof**: accepted with the log-strict challenger from round `j`, it is accepted
with the ideal challenger. -/
theorem verifyClaimsFromTensor_joint (hc : CouplingFacts sep l G s₀ f) (hfslots : 0 < fslots)
    (hslots : 0 < slots) (iM : Mmcs Goldilocks Digest) (fM : Mmcs GoldilocksExt3 Digest)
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
    (hC : ∀ r < numRounds params (claimShape claims),
      ms (j + 1 + r + 1) = .digest (proof.commitPhaseCommits.getD r default) ::
          (if params.commitPowBits = 0 then [] else [.base (proof.commitPowWitnesses.getD r 0)]) ∧
        G.sched (histOf ms (j + 1 + r + 1 + 1)) =
          (if params.commitPowBits = 0 then [] else [false]) ++ [true] ∧
        RoundOK G ms (j + 1 + r + 1))
    (hF : ms (j + 1 + numRounds params (claimShape claims) + 1) =
      finalMessage (numRounds params (claimShape claims)) proof.finalPoly ++
        (if params.queryPowBits = 0 then [] else [.base proof.queryPowWitness]))
    (hFs : G.sched (histOf ms (j + 1 + numRounds params (claimShape claims) + 1 + 1)) =
      (if params.queryPowBits = 0 then [] else [false]) ++ List.replicate params.numQueries false)
    (hFok : RoundOK G ms (j + 1 + numRounds params (claimShape claims) + 1))
    (hQ : params.numQueries + 1 ≤ slots)
    (hn : logMaxHeight params.logBlowup (claimShape claims) < 64)
    (hacc : verifyClaimsFromTensor iM fM (strictLog sep l) (some s) params claims proof = true) :
    verifyClaimsFromTensor iM fM (idealChal s₀ f) t params claims proof = true := by
  have hNA := noneAbsorbing_strictLog sep l
  unfold verifyClaimsFromTensor verifyFromTensor at hacc ⊢
  set shape := claimShape claims with hshape
  set W := maxWidth shape
  set M := maxOpeningsPerHeight params.logBlowup shape
  set R := numRounds params shape
  simp only [Bool.and_eq_true] at hacc ⊢
  obtain ⟨hwu, hsh, hvw⟩ := hacc
  refine ⟨hwu, hsh, ?_⟩
  have hfinal : proof.finalPoly.size ≠ 0 := by
    have hsh' := hsh
    simp only [Fri.shapeOk, Bool.and_eq_true, beq_iff_eq] at hsh'
    rw [hsh'.1.1.2]
    exact (Nat.two_pow_pos _).ne'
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
  unfold transcriptFromTensor at hvw ⊢
  rw [ByteQueries.transcriptTailTensor_eq] at hvw ⊢
  rw [hobsS] at hvw
  rw [hobsI]
  set s5 := os.foldl ChallengerState.observe3 (s.observe3 o)
  set t5 := (idealChal s₀ f).observeAll ((idealChal s₀ f).observe t o) os
  -- the tensor schedule
  obtain ⟨hpowT, hidx⟩ := verifyWithTensor_facts hvw
  cases hA : (TensorSchedule.sample (strictLog sep l) (some s5) W M).2 with
  | none =>
    exfalso
    have := hNA.tailAfterSchedule_of_none params shape proof R
      (finalMessage R proof.finalPoly) (TensorSchedule.sample (strictLog sep l) (some s5) W M)
      (Nat.zero_le _) (by rw [hA]; rfl)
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
      (finalMessage R proof.finalPoly) (TensorSchedule.sample (strictLog sep l) (some s5) W M)
      (le_refl R) (by rw [hA]; exact hR)
    rw [this] at hpowT
    exact Bool.false_ne_true hpowT
  | some sR =>
  obtain ⟨hβ, hpw, hSR, hneR⟩ := commitPhase_joint s₀ f hc hfslots hslots params.commitPowBits
    proof.commitPhaseCommits proof.commitPowWitnesses hS7 (by rw [hVs]; simp; omega) R hC hR
  -- the final message
  have hfm : finalMessage (F := Goldilocks) (D := Digest) R proof.finalPoly ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp only [finalMessage, List.length_append, List.length_map, Array.length_toList,
      List.length_replicate, List.length_nil] at hlen
    omega
  obtain ⟨fo, fos, hfos⟩ := List.exists_cons_of_ne_nil hfm
  have hAF := RA.observeAll s₀ f fos (hSR.close s₀ f rfl hneR fo)
  rw [List.singleton_append, ← hfos] at hAF
  have hobsF : (strictLog sep l).observeAll (some sR) (finalMessage R proof.finalPoly) =
      some (fos.foldl ChallengerState.observe3 (sR.observe3 fo)) := by
    rw [hfos, strictLog_observeAll_some]
    rfl
  set tR := (commitPhase (idealChal s₀ f) params.commitPowBits proof.commitPhaseCommits
      proof.commitPowWitnesses R (TensorSchedule.sample (idealChal s₀ f) t5 W M).2).2.2
  have hobsFI : (idealChal s₀ f).observeAll tR (finalMessage R proof.finalPoly) =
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
        (finalMessage R proof.finalPoly) (TensorSchedule.sample (strictLog sep l) (some s5) W M) =
      ByteQueries.tailAfterSchedule (idealChal s₀ f) params shape proof R
        (finalMessage R proof.finalPoly) (TensorSchedule.sample (idealChal s₀ f) t5 W M) := by
    simp only [ByteQueries.tailAfterSchedule]
    rw [hA, hR, hobsF, hobsFI, hix, hsch, hβ, hpw, hvq]
  rw [key] at hvw
  exact hvw

end Fri

end Cryptix.CertiFRI.P3.PinnedWalk
