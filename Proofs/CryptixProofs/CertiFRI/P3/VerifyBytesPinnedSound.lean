import CryptixProofs.CertiFRI.P3.PinnedWalk

/-!
# Random-oracle soundness of the pinned byte-level verifier

`pinnedTranscriptSimulation`: the transcript simulator of the pinned byte-level check exists, for
binary profiles and keys passing the admissibility checks, with at most `S + 11` coordinate
queries per byte-level query (`S` the profile's bound on the number of shards): the simulator of
`P3/TranscriptSim.lean` with the grammar of the pinned transcript (`PinnedWalk.pinnedGrammar`),
from the coupling of its rounds to the field-level oracle (`SimCoupling.couplingFacts_of_reach`)
and the walk of the pinned verifier (`PinnedWalk.pinnedWalk_walk`).

`verifyBytesPinned_soundness_v6_569_final`: the byte-level statement of
`ByteLinkPinned.verifyBytesPinned_soundness_v6_569_of_simulation` with that simulator, so with
no hypothesis but the checks of the key, the choice of the profile, and the bound on the number
of queries.
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3

/-- `pinnedTranscriptSimulation`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pinnedTranscriptSimulationWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = false) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    PinnedTranscriptSimulationWith qlog P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards + 11) := by
  obtain ⟨h₁, h₂, h₃⟩ := PinnedWalk.pinnedGrammar_props P key sys
  have h := PinnedSim.pinnedTranscriptSimulation_ofWith (qlog := qlog) hma
    (PinnedSim.coupling_of (s₀ := s₀) h₁ h₂ h₃)
    (PinnedWalk.pinnedWalk_walkWith (qlog := qlog) hadm hpinOk hmainOk hfslots hslots s₀)
  rwa [PinnedWalk.pinnedGrammar_maxDigests] at h

/-- **The transcript simulator of the pinned byte-level check**, for binary profiles and keys
passing the admissibility checks. -/
theorem pinnedTranscriptSimulation {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = false) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    PinnedTranscriptSimulation P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (P.bounds.shards + 11) :=
  pinnedTranscriptSimulationWith (qlog := Stark.quotientLog) (hma := hma) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) ..

/-- `verifyBytesPinned_soundness_v6_569_final`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem verifyBytesPinned_soundness_v6_569_finalWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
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
        6 * (c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) ≤
          2 ^ 128 →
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
            ((c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
              ℕ) : ℝ) / 2 ^ 128 +
              ((((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) :=
  verifyBytesPinned_soundness_v6_569_of_simulationWith (qlog := qlog) hk hs hma hbl hqn hqpow hadm hpinOk hmainOk
    le_rfl (Nat.succ_le_succ (le_max_left _ _)) hcpow (by omega) (by norm_num)
    (pinnedTranscriptSimulationWith (qlog := qlog) hma hadm hpinOk hmainOk le_rfl
      (Nat.succ_le_succ (le_max_right _ _)) s₀)

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for binary profiles at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)`.**

For a key that decodes to a pinned system `sys` passing the checks of an admissible key
(`System.admissible`, `Admissible.pinningOk` at `L = 5` for the profile's bounds,
`Admissible.mainWidthOk`), and a binary profile with those FRI parameters and at most 64 bits of
commit-phase proof of work: with `N = pinnedBatchQueries q S` (`2304 + S · (50721 + 6985 q)`,
`q` the number of queries of FRI, `S` the profile's bound on the number of shards) and
`M = (S + 11) · (Q + N)`, an adversary in the byte-level experiment with at most `Q` queries
outputs claims, messages and a proof that `Profile.verifyBytesPinnedOf P G` accepts, for an
oracle `G` that agrees with the final log, while the decoded batch is bad for every ideal log and oracle,
with probability at most
`(M + S · shardQueriesPinnedSponge) / 2 ^ 128 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, whenever `6 · (M + S · shardQueriesPinnedSponge) ≤ 2 ^ 128`.

The key condition: the key bytes `vkBytes` are fixed before the experiment and given to the
adversary as they are. For a key that commits to fixed traces the event says nothing about which
traces: a root fixed in advance is the answer of no oracle query except with negligible
probability, so the rows the verifier reads under it are tied to no fixed trace. The keyed
theorems (`verifyBytesPinned_soundness_v6_569_keyed`) generate the key from its fixed traces
inside the experiment instead. -/
theorem verifyBytesPinned_soundness_v6_569_final {P : Profile} {vkBytes : ByteArray}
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
        6 * (c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) ≤
          2 ^ 128 →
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
            ((c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
              ℕ) : ℝ) / 2 ^ 128 +
              ((((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) :=
  verifyBytesPinned_soundness_v6_569_finalWith (qlog := Stark.quotientLog) (hk := hk) (hs := hs)
    (hma := hma) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hcpow := hcpow) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (s₀ := s₀) ..

end Cryptix.CertiFRI.P3.VerifyBytesPinnedSound
