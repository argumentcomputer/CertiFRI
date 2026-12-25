import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedSound
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedSq

/-!
# Random-oracle soundness of the pinned byte-level verifier, round error per squeeze query

`verifyBytesPinned_soundness_v6_569_final` (`P3/VerifyBytesPinnedSound.lean`) charges the round
error `2 ^ -128` to every field-level query of the simulated adversary: `(S + 11) · (Q + N)` of
them, `S` the profile's bound on the number of shards. Only the squeeze queries of the sponge can
flip the state function of the verifier, and the transcript simulator makes at most five
coordinate queries of squeeze queries per byte-level query, whatever `S`
(`P3/TranscriptSimSq.lean`). Per byte-level query:

* the absorb steps of a transcript hash (one per digest of its message, up to `S + 1`): none;
* the next state of the squeeze query of a new round: one;
* the four words of a digest: each a spare word (a coordinate of an absorb query) and at most one
  coordinate of the squeeze query of the round: four;
* Merkle hashes and junk digests: none.

So the round error is charged `5 · (Q + N)` times for the adversary and the byte-level check,
plus `S · shardQueriesPinnedSponge` times for the field-level verifier; the count
`(S + 11) · (Q + N)` remains in the collision terms only, which are over `2 ^ 256`.

## Main results

* `pinnedTranscriptSimulationSq`: the transcript simulator of the pinned byte-level check with
  at most `S + 11` coordinate queries and at most `5` coordinate queries of squeeze queries per
  byte-level query.
* `verifyBytesPinned_soundness_v6_569_sq`: the event of `verifyBytesPinned_soundness_v6_569_final`
  has probability at most
  `(5 (Q + N) + S · shardQ) / 2 ^ 128 + 3 (M + S · shardQ) ^ 2 / 2 ^ 257
  + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`, `M = (S + 11)(Q + N)`,
  with no condition on `Q`.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkPinned ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3

/-- `pinnedTranscriptSimulationSq`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pinnedTranscriptSimulationSqWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = false) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    PinnedTranscriptSimulationSqWith qlog P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (P.bounds.shards + 11)
      5 := by
  obtain ⟨h₁, h₂, h₃⟩ := PinnedWalk.pinnedGrammar_props P key sys
  have h := PinnedSim.pinnedTranscriptSimulationSq_ofWith (qlog := qlog) hma
    (PinnedSim.coupling_of (s₀ := s₀) h₁ h₂ h₃)
    (PinnedWalk.pinnedWalk_walkWith (qlog := qlog) hadm hpinOk hmainOk hfslots hslots s₀)
  rwa [PinnedWalk.pinnedGrammar_maxDigests] at h

/-- **The transcript simulator of the pinned byte-level check, with its squeeze queries**: at
most `S + 11` coordinate queries, at most `5` of them coordinates of squeeze queries, per
byte-level query. -/
theorem pinnedTranscriptSimulationSq {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = false) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    PinnedTranscriptSimulationSq P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (P.bounds.shards + 11)
      5 :=
  pinnedTranscriptSimulationSqWith (qlog := Stark.quotientLog) (hma := hma) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) ..

/-- `verifyBytesPinned_soundness_v6_569_sq`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_soundness_v6_569_sqWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toPinnedSystem = some sys) (hma : P.multiArity = false)
    (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries) (hqpow : P.fri.queryPowBits = 20)
    (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let slots := max P.fri.numQueries sys.fri.numQueries + 1
    ∃ verifyM, ComputesByteVerifier
    (fun G pb => P.pinnedBatchCheckOfWith qlog key sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOfWith qlog G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32 slots 64))
                (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32 slots 64 x),
                BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l' f
                  (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => pinnedBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
              ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) +
                P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) ^ 2 /
                2 ^ 257 +
              ((((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  intro N c slots
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    pinnedTranscriptSimulationSqWith (qlog := qlog) (key := key) (fslots := 32) (slots := slots) hma hadm hpinOk
      hmainOk le_rfl (Nat.succ_le_succ (le_max_right _ _)) s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      obtain ⟨-, -, key', sys', -, -, -, hk', hs', hf', -⟩ :=
        Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
      rw [hk] at hk'
      cases hk'
      rw [hs] at hs'
      cases hs'
      exact hf hf'
    · rw [prob_false]
      exact add_nonneg (by positivity) (hybridLoss_nonneg c N Q)
  have hbl' : sys.fri.logBlowup = 2 := hf ▸ hbl
  have hqn' : 128 ≤ sys.fri.numQueries := hf ▸ hqn
  have hqpow' : sys.fri.queryPowBits = 20 := hf ▸ hqpow
  have hcpow' : sys.fri.commitPowBits ≤ 64 := hf ▸ hcpow
  have hmain := prob_byteExperiment_pinned_le_sqWith (qlog := qlog) hma hbl' hqn' hqpow' hadm hpinOk hmainOk
    le_rfl (Nat.succ_le_succ (le_max_right _ _)) hcpow' (by rw [hqpow']; norm_num)
    (by norm_num) hv hfaith S hsq adv hadv fun a => pinnedBatchOf (output a).2.2
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨-, -, key', sys', -, -, pb, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
      Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
    rw [hk] at hk'
    cases hk'
    rw [hs] at hs'
    cases hs'
    have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv adv _ hout G hG, hbo]
    exact hchk
  · refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    have hx : (0 : ℝ) ≤ ((5 * (Q + N) +
        P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for binary profiles at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)`, with the round error charged per squeeze
query.**

The event of `verifyBytesPinned_soundness_v6_569_final`: for a key that decodes to a pinned
system `sys` passing the checks of an admissible key, and a binary profile with those FRI
parameters and at most 64 bits of commit-phase proof of work, an adversary in the byte-level
experiment with at most `Q` queries outputs claims, messages and a proof that
`Profile.verifyBytesPinnedOf P G` accepts, for an oracle `G` that agrees with the final log, while
the decoded batch is bad for every ideal log and oracle. With `N = pinnedBatchQueries q S`
(`2304 + S · (50721 + 6985 q)`), `M = (S + 11) · (Q + N)` and
`M' = M + S · shardQueriesPinnedSponge`, its probability is at most
`(5 (Q + N) + S · shardQueriesPinnedSponge) / 2 ^ 128 + 3 M' ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`, for every `Q`.

The key condition: the key bytes `vkBytes` are fixed before the experiment and given to the
adversary as they are. For a key that commits to fixed traces the event says nothing about which
traces: a root fixed in advance is the answer of no oracle query except with negligible
probability, so the rows the verifier reads under it are tied to no fixed trace. The keyed
theorems (`verifyBytesPinned_soundness_v6_569_keyed`) generate the key from its fixed traces
inside the experiment instead. -/
theorem verifyBytesPinned_soundness_v6_569_sq {P : Profile} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toPinnedSystem = some sys) (hma : P.multiArity = false)
    (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries) (hqpow : P.fri.queryPowBits = 20)
    (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let slots := max P.fri.numQueries sys.fri.numQueries + 1
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32 slots 64))
                (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32 slots 64 x),
                BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l' f
                  (pinnedBatchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => pinnedBatchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
              ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) +
                P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) ^ 2 /
                2 ^ 257 +
              ((((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) :=
  verifyBytesPinned_soundness_v6_569_sqWith (qlog := Stark.quotientLog) (hk := hk) (hs := hs)
    (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (s₀ := s₀) ..

end Cryptix.CertiFRI.P3.VerifyBytesPinnedSound
