import CryptixProofs.CertiFRI.P3.PinnedWalkFri

/-!
# The challenges of the STARK under the two challengers

The rounds of the pinned batch verifier before the opening proof, from related states
(`P3/PinnedWalkStep.lean`):

* `prefix_joint`: `z₀` (round `0`, the first message), `β` (round `1`, the claimed values at
  `z₀`) and `γ` (round `2`, `β`) are the same on both sides when the log-strict state after
  absorbing `γ` is `some`, and the states are then related in round `3`, having absorbed `γ`.
* `mainChallenges_joint`: `α` (round `r`, the second message of a shard) and `ζ` (round `r + 1`,
  the commitment to the quotients).
* `RA.congr`: the relation in round `i` reads the chain below `i` only, so the shards, whose
  chains share the rounds `0` to `2`, all start from the state after `γ`.
-/

namespace Cryptix.CertiFRI.P3.PinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling

section Stark

variable {sep : DomainSep} {l : Log ByteAns} {G : Grammar} {ms : ℕ → RawMsg}
  {fslots slots : ℕ} (s₀ : Digest) (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)

theorem RA.congr {ms' : ℕ → RawMsg} {i : ℕ} {cur : RawMsg} {s : ChallengerState}
    {t : UStateTensor Goldilocks GoldilocksExt3 Digest} (h : RA sep l G ms i cur s t)
    (he : ∀ j < i, ms j = ms' j) : RA sep l G ms' i cur s t := by
  obtain ⟨hp, hb, ht⟩ := h
  rw [histOf_congr he] at hp hb
  exact ⟨hp, hb, ⟨ht.round, fun j hj => (ht.hist j hj).trans (he j hj), ht.cur, ht.squeezed,
    ht.nfields, ht.nbits⟩⟩

theorem RA.init (G : Grammar) (ms : ℕ → RawMsg) :
    RA sep l G ms 0 [] (absorbing G.initBytes) UStateTensor.init := by
  refine ⟨fun j hj => absurd hj (by rw [length_histOf]; exact Nat.not_lt_zero _),
    ⟨G.initBytes, rfl, ?_⟩, UAtTensor.init⟩
  show absorbing G.initBytes = absorbing (G.initBytes ++ ByteArray.empty)
  rw [ByteArray.append_empty]

/-- A message absorbed after a round whose schedule is exhausted. -/
theorem RS.closeAll {i : ℕ} {p : List Bool} {s : ChallengerState}
    {t : UStateTensor Goldilocks GoldilocksExt3 Digest} (h : RS sep l G ms i p s t)
    (hfull : p = G.sched (histOf ms (i + 1))) (hp : p ≠ []) {m : RawMsg} (hm : m ≠ []) :
    RA sep l G ms (i + 1) m (m.foldl ChallengerState.observe3 s)
      ((idealChal s₀ f).observeAll t m) := by
  obtain ⟨o, os, rfl⟩ := List.exists_cons_of_ne_nil hm
  have h' := RA.observeAll s₀ f os (h.close s₀ f hfull hp o)
  rw [List.singleton_append] at h'
  exact h'

theorem strict_sampleExt_some_of_none {s : Option ChallengerState} {s' : ChallengerState}
    (h : ((strictLog sep l).sampleExt s).2 = some s') : ∃ x, s = some x := by
  cases s with
  | none => cases h
  | some x => exact ⟨x, rfl⟩

/-- **`α` and `ζ`.** -/
theorem mainChallenges_joint (hc : CouplingFacts sep l G s₀ f) (hfslots : 0 < fslots) {r : ℕ}
    {cur : RawMsg} {s : ChallengerState} {t : UStateTensor Goldilocks GoldilocksExt3 Digest}
    {IP CP : Type} (proof : Proof Goldilocks GoldilocksExt3 Digest IP CP)
    (hA : RA sep l G ms r cur s t) (h3 : ms r = cur ++ secondMessage proof)
    (h4 : ms (r + 1) = [.digest proof.quotientCommit]) (hok3 : RoundOK G ms r)
    (hok4 : RoundOK G ms (r + 1)) (hs3 : G.sched (histOf ms (r + 1)) = [true])
    (hs4 : G.sched (histOf ms (r + 1 + 1)) = [true]) {sζ : ChallengerState}
    (hst : (mainChallenges (strictLog sep l) (some s) proof).state = some sζ) :
    (mainChallenges (strictLog sep l) (some s) proof).alpha =
        (mainChallenges (idealChal s₀ f) t proof).alpha ∧
      (mainChallenges (strictLog sep l) (some s) proof).zeta =
        (mainChallenges (idealChal s₀ f) t proof).zeta ∧
      RS sep l G ms (r + 1) [true] sζ (mainChallenges (idealChal s₀ f) t proof).state := by
  have hNA := noneAbsorbing_strictLog sep l
  have hA3 := hA.observeAll s₀ f (secondMessage proof)
  rw [← h3] at hA3
  have hS3 := hA3.start hok3
  simp only [mainChallenges] at hst ⊢
  rw [strictLog_observeAll_some] at hst ⊢
  cases hα : ((strictLog sep l).sampleExt
      (some ((secondMessage proof).foldl ChallengerState.observe3 s))).2 with
  | none =>
    rw [hα, hNA.observe_none, hNA.sampleExt_none] at hst
    cases hst
  | some sα =>
    obtain ⟨hvα, hSα⟩ := hS3.sampleExt s₀ f hc (by rw [hs3]; rfl) hfslots hα
    rw [hα] at hst
    have hA4 := hSα.close s₀ f hs3.symm (by simp) (.digest proof.quotientCommit)
    rw [← h4] at hA4
    have hS4 := hA4.start hok4
    obtain ⟨hvζ, hSζ⟩ := hS4.sampleExt s₀ f hc (by rw [hs4]; rfl) hfslots hst
    exact ⟨hvα, hvζ, hSζ⟩

/-- **`z₀`, `β` and `γ`.** -/
theorem prefix_joint (hc : CouplingFacts sep l G s₀ f) (hfslots : 0 < fslots)
    (h0 : RoundOK G ms 0) (h1 : RoundOK G ms 1) (h2 : RoundOK G ms 2)
    (hs0 : G.sched (histOf ms 1) = [true]) (hs1 : G.sched (histOf ms 2) = [true])
    (hs2 : G.sched (histOf ms 3) = [true]) (hm1 : ms 1 ≠ [])
    {z0 β γ : GoldilocksExt3} {sz sγ : ChallengerState}
    (hz : (strictLog sep l).sampleExt
      ((strictLog sep l).observeAll (some (absorbing G.initBytes)) (ms 0)) = (z0, some sz))
    (hlc : lookupChallenges (strictLog sep l) ((strictLog sep l).observeAll (some sz) (ms 1)) =
      (β, γ, some sγ))
    (hm2 : ms 2 = [.ext β]) :
    ((idealChal s₀ f).sampleExt ((idealChal s₀ f).observeAll UStateTensor.init (ms 0))).1 = z0 ∧
      (lookupChallenges (idealChal s₀ f) ((idealChal s₀ f).observeAll
        ((idealChal s₀ f).sampleExt ((idealChal s₀ f).observeAll UStateTensor.init (ms 0))).2
        (ms 1))).1 = β ∧
      (lookupChallenges (idealChal s₀ f) ((idealChal s₀ f).observeAll
        ((idealChal s₀ f).sampleExt ((idealChal s₀ f).observeAll UStateTensor.init (ms 0))).2
        (ms 1))).2.1 = γ ∧
      RA sep l G ms 3 [.ext γ] sγ (lookupChallenges (idealChal s₀ f) ((idealChal s₀ f).observeAll
        ((idealChal s₀ f).sampleExt ((idealChal s₀ f).observeAll UStateTensor.init (ms 0))).2
        (ms 1))).2.2 := by
  have hNA := noneAbsorbing_strictLog sep l
  -- round 0
  have hA0 := (RA.init (sep := sep) (l := l) G ms).observeAll s₀ f (ms 0)
  rw [List.nil_append] at hA0
  have hS0 := hA0.start h0
  rw [strictLog_observeAll_some] at hz
  have hz2 : ((strictLog sep l).sampleExt
      (some ((ms 0).foldl ChallengerState.observe3 (absorbing G.initBytes)))).2 = some sz := by
    rw [hz]
  obtain ⟨hvz, hSz⟩ := hS0.sampleExt s₀ f hc (by rw [hs0]; rfl) hfslots hz2
  rw [hz] at hvz
  -- round 1
  have hA1 := hSz.closeAll s₀ f hs0.symm (by simp) hm1
  have hS1 := hA1.start h1
  rw [strictLog_observeAll_some] at hlc
  simp only [lookupChallenges] at hlc ⊢
  cases hb : ((strictLog sep l).sampleExt
      (some ((ms 1).foldl ChallengerState.observe3 sz))).2 with
  | none =>
    rw [hb, hNA.observe_none, hNA.sampleExt_none] at hlc
    obtain ⟨-, -, h⟩ := hlc
  | some sβ =>
    obtain ⟨hvb, hSb⟩ := hS1.sampleExt s₀ f hc (by rw [hs1]; rfl) hfslots hb
    rw [hb] at hlc
    simp only [Prod.mk.injEq] at hlc
    obtain ⟨hβ, hlc⟩ := hlc
    -- round 2
    have hA2 := hSb.close s₀ f hs1.symm (by simp)
      (.ext ((strictLog sep l).sampleExt (some ((ms 1).foldl ChallengerState.observe3 sz))).1)
    rw [hβ, ← hm2] at hA2
    have hS2 := hA2.start h2
    have hobs : (strictLog sep l).observe (some sβ) (.ext β) = some (sβ.observe3 (.ext β)) := rfl
    rw [hβ, hobs] at hlc
    cases hg : ((strictLog sep l).sampleExt (some (sβ.observe3 (.ext β)))).2 with
    | none =>
      rw [hg, hNA.observe_none] at hlc
      obtain ⟨-, h⟩ := hlc
      cases h
    | some sg =>
      have hvbI := hvb
      rw [hβ] at hvbI
      have hS2' : RS sep l G ms 2 [] (sβ.observe3 (.ext β))
          ((idealChal s₀ f).observe ((idealChal s₀ f).sampleExt ((idealChal s₀ f).observeAll
            ((idealChal s₀ f).sampleExt ((idealChal s₀ f).observeAll UStateTensor.init
              (ms 0))).2 (ms 1))).2
            (.ext ((idealChal s₀ f).sampleExt ((idealChal s₀ f).observeAll
              ((idealChal s₀ f).sampleExt ((idealChal s₀ f).observeAll UStateTensor.init
                (ms 0))).2 (ms 1))).1)) := by
        rw [← hvbI]
        exact hS2
      obtain ⟨hvg, hSg⟩ := hS2'.sampleExt s₀ f hc (by rw [hs2]; rfl) hfslots hg
      rw [hg] at hlc
      obtain ⟨hγ, hsγ⟩ := hlc
      have hobs2 : (strictLog sep l).observe (some sg) (.ext γ) = some (sg.observe3 (.ext γ)) :=
        rfl
      rw [hγ, hobs2, Option.some.injEq] at hsγ
      rw [hγ] at hvg
      refine ⟨hvz.symm, hvbI.symm, hvg.symm, ?_⟩
      have hA3 := hSg.close s₀ f hs2.symm (by simp) (.ext γ)
      rw [hsγ] at hA3
      rw [← hvg]
      exact hA3

end Stark

end Cryptix.CertiFRI.P3.PinnedWalk
