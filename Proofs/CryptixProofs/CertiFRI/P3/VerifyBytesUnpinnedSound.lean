import CryptixProofs.CertiFRI.P3.UnpinnedWalk
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedSq
import CryptixProofs.CertiFRI.P3.GoldilocksExt3TensorSq

/-!
# Random-oracle soundness of the byte-level verifier without stage-1 pinning

`Profile.verifyBytes` (`Cryptix/CertiFRI/P3/VerifyBytes.lean`) with keyed BLAKE3 answered by a random
oracle `G` (`Profile.verifyBytesOf`), for binary profiles at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)`.

## Main results

* `batchTranscriptSimulationSq`: the transcript simulator of the binary batch check
  (`P3/UnpinnedWalk.lean`) makes at most `S + 11` coordinate queries, at most `5` of them
  coordinates of squeeze queries, per byte-level query.
* `prob_byteExperiment_batch_le_sq`: the byte-level experiment against the batch check, bounded
  by the ideal multi-shard Johnson theorem charging squeeze queries
  (`soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked_sq`) plus the loss of the hybrid.
* `verifyBytes_soundness_v6_569_sq`: **constraint soundness of `Profile.verifyBytes` for any
  number of shards.** For a key decoding to a system passing `System.admissible` and
  `Admissible.numericOk Goldilocks.order 3 5`, the probability that the byte-level experiment ends
  with claims, messages and a proof that `verifyBytesOf P G` accepts, for an oracle `G` agreeing
  with the final log, while the decoded batch violates the constraints in the Johnson regime
  (`BatchViolatesTensorPrunedSpongeJ` at `θ = 569 / 1024`: some shard has no Johnson-ball tuple
  satisfying every constraint) for every ideal log and oracle, is at most
  `(5 (Q + N) + S · shardQ) / 2 ^ 128 + 3 (M + S · shardQ) ^ 2 / 2 ^ 257
  + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`,
  `N = byteBatchQueries q S = 1536 + S (50721 + 6985 q)`, `M = (S + 11)(Q + N)`.

Lookup balance is not part of this statement: without stage-1 pinning the lookup challenges are
drawn before any column is fixed at a point, and the Johnson ball of a batch of `S` shards with
`C` circuits has up to `L ^ (S · C)` stage-1 tuples, which the lookup rounds would have to pay
for. For one shard the joint argument of `Exec/Stark/SoundnessTensorJohnsonLogup.lean` gives
balance for any number of circuits (`P3/VerifyBytesUnpinnedOneShard.lean`).
-/

namespace Cryptix.CertiFRI.P3.UnpinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim ByteFaithful ChainCoupling

/-- **The transcript simulator of the batch check, with a count of squeeze queries**:
`BatchTranscriptSimulation` with a simulator whose step makes at most `csq` coordinate queries of
squeeze queries besides at most `c` coordinate queries in all. -/
def BatchTranscriptSimulationSq (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (s₀ : Digest) (fslots slots width N c csq : ℕ) : Prop :=
  ∃ (verifyM : Batch → OracleComp ByteAns Bool) (Accepts : Log ByteAns → Batch → Prop)
    (z₀ : Digest),
    ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
    (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
    ∃ S : IdealSimulator fslots slots width s₀ z₀
      (fun f b => if P.multiArity then batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f b
        else batchTensorPrunedSpongeAccepts s₀ starkModel sys f b) Accepts c,
      ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq

/-- **The transcript simulator of the binary batch check, with its squeeze queries**: at most
`S + 11` coordinate queries, at most `5` of them coordinates of squeeze queries, per byte-level
query. -/
theorem batchTranscriptSimulationSq {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    (hma : P.multiArity = false) (hNp : Admissible.boundsMax sys P.bounds < Goldilocks.order)
    {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    BatchTranscriptSimulationSq P key sys s₀ fslots slots 64
      (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) (P.bounds.shards + 11)
      5 := by
  obtain ⟨h₁, h₂, h₃⟩ := unpinnedGrammarWith_props binaryTail P key sys
  have hcoup := PinnedSim.coupling_of (fslots := fslots) (slots := slots) (s₀ := s₀) h₁ h₂ h₃
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulBatch P key sys
  refine ⟨verifyM, StrictAcceptsBatch P key sys,
    prefixDigest (unpinnedGrammar P key sys).initBytes, hv, hfaith,
    simulator DigestWords.digestWords .v6Batch (unpinnedGrammar P key sys) s₀
      (prefixDigest (unpinnedGrammar P key sys).initBytes) _ _ ?_,
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x⟩
  intro l st l' L b hr hco hb hb' hacc f hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨e₁, e₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [e₁, e₂, hma, Bool.and_eq_true] at hs
  simp only [Bool.false_eq_true, ↓reduceIte] at hs
  simp only [hma, Bool.false_eq_true, ↓reduceIte]
  unfold batchTensorPrunedSpongeAccepts batchTensorPrunedAccepts
  exact unpinned_walk hNp hfslots hslots s₀ (hcoup l st l' L f hr hco hb hb' hf) b hs.1 _ _ hs.2

/-- **The byte-level batch experiment, charging the round error to squeeze queries.** -/
theorem prob_byteExperiment_batch_le_sq {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = false)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    {s₀ z₀ : Digest} {fslots slots width N c csq : ℕ}
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {verifyM : Batch → OracleComp ByteAns Bool} {Accepts : Log ByteAns → Batch → Prop}
    (hv : ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    (S : IdealSimulator fslots slots width s₀ z₀
      (fun f b => if P.multiArity then batchTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f b
        else batchTensorPrunedSpongeAccepts s₀ starkModel sys f b) Accepts c)
    (hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → Batch) :
    prob (fun out _ => out.2 = true ∧
        ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
          BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ((csq * (Q + N) + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((c * (Q + N) + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLoss c N Q := by
  have hlink := prob_byteExperiment_le_hybridLoss S hv hfaith adv hadv attempt
      (fun a => ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
        BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (569 / 1024) l f a)
      (fun a => BatchCoveredPruned P.bounds.toBounds a ∧
        ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
        BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (569 / 1024) l f a)
      (fun _ _ hacc hbad => ⟨Profile.batchCovered_of_batchCheckOf hacc, hbad⟩)
      (fun a => batchExperimentTensorStarkPrunedSponge s₀ starkModel sys P.bounds.toBounds
        (.pure a) attempt)
      (fun a l out l'' h => by
        obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
        obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
        exact outcome_bind_pure_fst h₂)
  have hideal := soundness_verifyBatchTensorPrunedSpongeJ_v6_569_checked_sq P.bounds s₀ sys hbl
    hqn hqpow hadm hnum hfslots hslots hcommit hquery hwidth
    (S.queryBound_adversary hv.queryBound hadv attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadv attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  refine hlink.trans (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal) le_rfl)
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  simp only [hma, Bool.false_eq_true, ↓reduceIte] at hacc
  exact ⟨f, hfl, hacc, hcov, hbad l f⟩

/-- **Random-oracle constraint soundness of `Profile.verifyBytes` for binary profiles at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)`, for any number of shards, with the round
error charged per squeeze query.**

For a key that decodes to a system `sys` (`Key.toSystem`) passing `System.admissible` and the
numeric check `Admissible.numericOk Goldilocks.order 3 5 P.bounds`, and a binary profile with those
FRI parameters and at most 64 bits of commit-phase proof of work: an adversary in the byte-level
experiment with at most `Q` queries outputs claims, messages and a proof that
`Profile.verifyBytesOf P G` accepts, for an oracle `G` that agrees with the final log, while the
decoded batch violates the constraints for every ideal log and oracle, with probability at most
`(5 (Q + N) + S · shardQ) / 2 ^ 128 + 3 (M + S · shardQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`,
`N = byteBatchQueries q S`, `M = (S + 11)(Q + N)`, for every `Q`. -/
theorem verifyBytes_soundness_v6_569_sq {P : Profile} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hma : P.multiArity = false)
    (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries) (hqpow : P.fri.queryPowBits = 20)
    (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true) (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let c := P.bounds.shards + 11
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let fslots := max 32 (fslotsBound sys 3)
    let slots := max P.fri.numQueries sys.fri.numQueries + 1
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf key sys G b) N verifyM ∧
      ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G vkBytes (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ∀ (l' : Log (IAns fslots slots 64)) (f : ∀ x, IAns fslots slots 64 x),
                BatchViolatesTensorPrunedSpongeJ s₀ starkModel sys (569 / 1024) l' f
                  (batchOf (output out.1).2.2))
            (byteExperiment verifyM adv fun a => batchOf (output a).2.2) [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  intro N c SQ fslots slots
  have hNp := (Admissible.numericOk_sound hnum).2.2.2.2.2
  have : NeZero fslots := ⟨by omega⟩
  obtain ⟨verifyM, Accepts, z₀, hv, hfaith, S, hsq⟩ :=
    batchTranscriptSimulationSq (key := key) (fslots := fslots) (slots := slots) hma hNp
      (le_max_left _ _) (Nat.succ_le_succ (le_max_right _ _)) s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun out l _ hE => ?_).trans ?_
    · obtain ⟨⟨G, -, hacc⟩, -⟩ := hE
      obtain ⟨-, key', sys', -, -, -, hk', hs', hf', -⟩ := Profile.verifyBytesOf_batchCheck hacc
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
  have hmain := prob_byteExperiment_batch_le_sq hma hbl' hqn' hqpow' hadm hnum
    (le_max_right _ _) (Nat.succ_le_succ (le_max_right _ _)) hcpow' (by rw [hqpow']; norm_num)
    (by norm_num) hv hfaith S hsq adv hadv fun a => batchOf (output a).2.2
  refine (prob_mono_of_outcome fun out l hout hE => ?_).trans (hmain.trans ?_)
  · obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
    obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
      Profile.verifyBytesOf_batchCheck hacc
    rw [hk] at hk'
    cases hk'
    rw [hs] at hs'
    cases hs'
    have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
    refine ⟨?_, hbad⟩
    rw [byteExperiment_accepts hv adv _ hout G hG, hbo]
    exact hchk
  · refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    have hx : (0 : ℝ) ≤ ((5 * (Q + N) + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

end Cryptix.CertiFRI.P3.UnpinnedWalk
