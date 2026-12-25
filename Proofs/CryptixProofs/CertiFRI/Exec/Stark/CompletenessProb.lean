import CryptixProofs.CertiFRI.Exec.Stark.CompletenessBatch
import CryptixProofs.CertiFRI.Theory.Stark.CompletenessEvents

/-!
# The failure events of completeness and their probability

`verifyBatchPinned_complete` (`Exec/Stark/CompletenessBatch.lean`) holds unless one of two failure
events happens at the challenges of the honest run: a lookup denominator vanishes at `β`, `γ`
(`BatchDenominatorsOk`), or the pinning point `z₀` or the out-of-domain point `ζ_h` of some shard
is bad (`ShardPointsGood`). Both depend on the challenges only through `z₀`, `β`, `γ` and the
`ζ_h`, and the bad sets are fixed by the statement: the witness, the key and the shapes.

* `ChallengesGood`: the two events, for a tuple of challenges (`CompletenessChallenges`,
  `Theory/Stark/CompletenessEvents.lean`).
* `challengesGood_of_not_bad`: a tuple outside the explicit bad set `ChallengesBad` of
  `CompletenessEvents` (points that are zero, on a trace domain or on a committed coset; a
  vanishing denominator) is good.
* `fractionLE_not_challengesGood`: **the fraction of tuples that are not good is at most**
  `(pointBadCount lb ks₀ + |items| + Σ_h pointBadCount lb ks_h) / |K|`, where `ks_h` lists the log
  heights of the shard's trace domains and committed matrices, `ks₀` all of them, and `items`
  all the messages of the batch.

With challenges drawn uniformly and independently (the ideal challenger), this is the probability
that the honest proof is rejected, the proof-of-work search being assumed to succeed. That the
challenges of a Fiat–Shamir run with a random oracle are so distributed is not proved here.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- The log heights a shard's points must avoid: those of the trace domains of its active
circuits and those of its committed matrices. -/
def shardKs (w : ShardWitness F) (d : ℕ) : List ℕ :=
  (List.range (activeIndices w.active).length).map (w.logDegrees.getD · 0) ++
    (starkShapePinned sys d w.active w.logDegrees).flatten.map (·.logDegree)

/-- The log heights the pinning point must avoid: those of every shard. -/
def batchKs (bw : BatchWitness F) (d : ℕ) : List ℕ :=
  (List.range bw.shards.size).flatMap fun h => shardKs sys (bw.shardAt h) d

/-- **The challenges are good**: no lookup denominator of the batch vanishes at `β`, `γ`, and the
pinning point and the out-of-domain point of every shard are good. -/
def ChallengesGood (bw : BatchWitness F) (c : CompletenessChallenges K bw.shards.size) : Prop :=
  BatchDenominatorsOk M sys T bw c.beta c.gamma ∧
    ∀ h : Fin bw.shards.size, ShardPointsGood M sys (bw.shardAt h) (c.zeta h) c.z0

/-- The generators of the trace domains, replaced by one beyond the two-adicity. -/
noncomputable def genOr (k : ℕ) : K :=
  if k ≤ TwoAdicOps.twoAdicity (F := F) then M.gen k else 1

omit [DecidableEq K] in
theorem genOr_ne_zero (k : ℕ) : genOr M k ≠ 0 := by
  unfold genOr
  split
  · next h => exact (M.generator k h).ne_zero (Nat.two_pow_pos k).ne'
  · exact one_ne_zero

/-- A point of a committed coset, unshifted, is a root of unity of the coset's order. -/
theorem pow_of_mem_coset {h : ℕ} (hh : h ≤ TwoAdicOps.twoAdicity (F := F)) {x : K}
    (hx : x ∈ M.coset h) : (x * M.shift⁻¹) ^ 2 ^ h = 1 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  rw [mul_comm M.shift, mul_assoc, mul_inv_cancel₀ (show M.shift ≠ 0 from M.shift_ne), mul_one,
    ← pow_mul, mul_comm, pow_mul]
  exact (show M.gen h ^ 2 ^ h = 1 from (M.generator h hh).pow_eq_one).symm ▸ one_pow i

/-- **A point outside the bad set is a good point of a shard.** -/
theorem shardPointsGood_of_not_bad (w : ShardWitness F) {ζ z0 : K}
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d w.active w.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    (hζ : ¬ PointBad M.shift (genOr M) sys.fri.logBlowup (shardKs sys w M.extData.d) ζ)
    (h0 : ¬ PointBad M.shift (genOr M) sys.fri.logBlowup (shardKs sys w M.extData.d) z0) :
    ShardPointsGood M sys w ζ z0 := by
  have hle : ∀ m ∈ (starkShapePinned sys M.extData.d w.active w.logDegrees).flatten,
      m.logDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) :=
    fun m hm => (le_logMaxHeight hm).trans htwo
  have hmemK : ∀ m ∈ (starkShapePinned sys M.extData.d w.active w.logDegrees).flatten,
      m.logDegree ∈ shardKs sys w M.extData.d :=
    fun m hm => List.mem_append_right _ (List.mem_map_of_mem hm)
  have hgen : ∀ m ∈ (starkShapePinned sys M.extData.d w.active w.logDegrees).flatten,
      genOr M m.logDegree = M.gen m.logDegree := fun m hm => by
    unfold genOr
    simp only [show m.logDegree ≤ TwoAdicOps.twoAdicity (F := F) by have := hle m hm; omega,
      ↓reduceIte]
  unfold PointBad at hζ h0
  push Not at hζ h0
  refine ⟨hζ.1, h0.1, fun pos hpos => ⟨?_, ?_⟩, fun m hm => ⟨?_, ?_, ?_⟩⟩
  · exact (hζ.2 _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hpos)))).1
  · exact (h0.2 _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hpos)))).1
  · exact fun hx => (hζ.2 _ (hmemK m hm)).2.1 (pow_of_mem_coset M (hle m hm) hx)
  · intro hx
    have h := (hζ.2 _ (hmemK m hm)).2.2
    rw [hgen m hm] at h
    exact h (pow_of_mem_coset M (hle m hm) hx)
  · exact fun hx => (h0.2 _ (hmemK m hm)).2.1 (pow_of_mem_coset M (hle m hm) hx)

omit [DecidableEq K] in
/-- A point that is bad for a sublist of log heights is bad for the list. -/
theorem pointBad_mono {shift : K} {gen : ℕ → K} {lb : ℕ} {ks ks' : List ℕ} (hk : ks ⊆ ks')
    {x : K} (h : PointBad shift gen lb ks x) : PointBad shift gen lb ks' x := by
  rcases h with h | ⟨k, hk', h⟩
  · exact .inl h
  · exact .inr ⟨k, hk hk', h⟩

/-- **A tuple outside the bad set is good.** -/
theorem challengesGood_of_not_bad (bw : BatchWitness F)
    (htwo : ∀ h < bw.shards.size, logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d (bw.shardAt h).active (bw.shardAt h).logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (c : CompletenessChallenges K bw.shards.size)
    (hc : ¬ ChallengesBad (PointBad M.shift (genOr M) sys.fri.logBlowup
        (batchKs sys bw M.extData.d))
      ((honestBatchItems M sys T bw).map Prod.snd)
      (fun h => PointBad M.shift (genOr M) sys.fri.logBlowup
        (shardKs sys (bw.shardAt h) M.extData.d)) c) :
    ChallengesGood M sys T bw c := by
  unfold ChallengesBad at hc
  push Not at hc
  obtain ⟨h0, hl, hz⟩ := hc
  refine ⟨fun it hit hzero => hl ?_, fun h => ?_⟩
  · rw [lookupBad_iff_fpPoly]
    exact ⟨it.2, List.mem_map_of_mem hit, hzero⟩
  · refine shardPointsGood_of_not_bad M sys (bw.shardAt h) (htwo h h.isLt) (hz h) fun hb => h0 ?_
    refine pointBad_mono (fun k hk => ?_) hb
    exact List.mem_flatMap.mpr ⟨h, List.mem_range.mpr h.isLt, hk⟩

/-- **The probability of the failure events.** Over uniformly random challenge tuples, the
fraction that are not good is at most
`(pointBadCount lb ks₀ + |items| + Σ_h pointBadCount lb ks_h) / |K|`. -/
theorem fractionLE_not_challengesGood [Fintype K] (bw : BatchWitness F)
    (htwo : ∀ h < bw.shards.size, logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d (bw.shardAt h).active (bw.shardAt h).logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F)) :
    FractionLE (fun c : CompletenessChallenges K bw.shards.size => ¬ ChallengesGood M sys T bw c)
      ((pointBadCount sys.fri.logBlowup (batchKs sys bw M.extData.d)
          + ((honestBatchItems M sys T bw).map Prod.snd).length
          + ∑ h : Fin bw.shards.size,
              pointBadCount sys.fri.logBlowup (shardKs sys (bw.shardAt h) M.extData.d) : ℕ) /
        Fintype.card K) :=
  (fractionLE_challengesBad_pointBad M.shift_ne (genOr_ne_zero M)).mono_left fun c hc => by
    by_contra hb
    exact hc (challengesGood_of_not_bad M sys T bw htwo c hb)

end Cryptix.CertiFRI.Exec.Stark
