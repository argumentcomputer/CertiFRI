import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedKeyedField
import CryptixProofs.CertiFRI.P3.PinnedKeyCoverage
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# One-shard byte-level soundness for keys without fixed traces

`verifyBytes_oneShard_soundness_v6_569_keyed` and its field and plain forms
(`P3/VerifyBytesUnpinnedKeyed.lean`, `P3/VerifyBytesUnpinnedKeyedField.lean`) cover the keys
`keyWith k₀ d`, whose commitment is a single root. This file covers the other keys without
stage-1 pinning, those with no fixed trace, as `P3/VerifyBytesPinnedNoFixed.lean` does for the
pinned verifier: a key without fixed traces commits to nothing, so a theorem for the key fixed in
advance, with its bytes handed to the adversary, says all there is to say. Every key that passes
`Key.check` and describes a system without pinning is of one of the two kinds
(`Key.unpinned_cases`).

## Main results

* `verifyBytes_oneShard_soundness_v6_569_sq`: one-shard soundness for a fixed key: the event that
  `Profile.verifyBytesOf` accepts while, for every ideal log and oracle, no tuple of the Johnson
  ball of the shard satisfies both the constraints and balance in the field.
* `verifyBytes_oneShard_soundness_v6_569_noFixed_field`, `_noFixed`, `_noFixed_plain_field`,
  `_noFixed_plain`: for a key whose system has no preprocessed index, the statements of the keyed
  theorems at the empty fixed traces (`emptyTrace sys`): with balance in the field (no check of
  integer balance), with integer balance (`oneShardBalanceKeyOk`, `P.statementChecks`), and their
  plain forms under `Admissible.constraintsPlainOk`.
* `Key.unpinned_cases`: every key that passes its checks and describes a system without pinning
  has no preprocessed index, or is `keyWith k d` for its root `d`, with every `keyWith k d'`
  describing `sys.withFixedCommit d'`.
-/

namespace Cryptix.CertiFRI.P3.UnpinnedWalk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open TranscriptSim ByteFaithful ChainCoupling

/-- **The byte-level batch experiment of one shard, charging the round error to squeeze queries.** -/
theorem prob_byteExperiment_batchJ1_le_sq {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = false)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hshards1 : P.bounds.shards = 1) (htwo : sys.maxLogDegree + 2 ≤ 31)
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
          BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ((csq * (Q + N) + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((c * (Q + N) + P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLoss c N Q := by
  have hlink := prob_byteExperiment_le_hybridLoss S hv hfaith adv hadv attempt
      (fun a => ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
        BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (569 / 1024) l f a)
      (fun a => BatchCoveredPruned P.bounds.toBounds a ∧
        ∀ (l : Log (IAns fslots slots width)) (f : ∀ x, IAns fslots slots width x),
        BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (569 / 1024) l f a)
      (fun _ _ hacc hbad => ⟨Profile.batchCovered_of_batchCheckOf hacc, hbad⟩)
      (fun a => batchExperimentTensorStarkPrunedSponge s₀ starkModel sys P.bounds.toBounds
        (.pure a) attempt)
      (fun a l out l'' h => by
        obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
        obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
        exact outcome_bind_pure_fst h₂)
  have hideal := soundness_verifyBatchTensorPrunedSpongeJ1_v6_569_checked_sq s₀ sys P.bounds hbl
    hqn hqpow hadm hnum hshards1 htwo hfslots hslots hcommit hquery hwidth
    (S.queryBound_adversary hv.queryBound hadv attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadv attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  refine hlink.trans (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal) le_rfl)
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  simp only [hma, Bool.false_eq_true, ↓reduceIte] at hacc
  exact ⟨f, hfl, hacc, hcov, hbad l f⟩

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard, constraints and lookup balance
in the field, for a fixed key, at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)`, with the round
error charged per squeeze query.**

For a key that decodes to a system `sys` (`Key.toSystem`) passing `System.admissible` and the
numeric check `Admissible.numericOk Goldilocks.order 3 5 P.bounds` (its traces are at
most `2 ^ 29` rows, `Key.toSystem_maxLogDegree`), and a binary profile of one shard with those
FRI parameters and at most 64 bits of commit-phase proof of work: an adversary in the byte-level
experiment with at most `Q` queries outputs claims, messages and a proof that
`Profile.verifyBytesOf P G` accepts, for an oracle `G` that agrees with the final log, while the
decoded batch has, for every ideal log and oracle, no tuple of the Johnson ball of its shard
satisfying both the constraints and balance in the field
(`BatchViolatesOrUnbalancedTensorPrunedSpongeJ1`), with probability at most
`(5 (Q + N) + S · shardQ) / 2 ^ 128 + 3 (M + S · shardQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + M (M + 1) / 2 ^ 257`,
`N = byteBatchQueries q S`, `M = (S + 11)(Q + N)`, for every `Q`. -/
theorem verifyBytes_oneShard_soundness_v6_569_sq {P : Profile} {vkBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} (hk : decodeKey vkBytes = some key)
    (hs : key.toSystem = some sys) (hma : P.multiArity = false)
    (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries) (hqpow : P.fri.queryPowBits = 20)
    (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hshards1 : P.bounds.shards = 1) (s₀ : Digest) :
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
                BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys (569 / 1024) l' f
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
  have htwo : sys.maxLogDegree + 2 ≤ 31 := by
    rw [Key.toSystem_maxLogDegree hs, hbl']; decide
  have hmain := prob_byteExperiment_batchJ1_le_sq hma hbl' hqn' hqpow' hadm hnum hshards1 htwo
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

namespace Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
  VerifyBytesPinnedNoFixed UnpinnedWalk ByteLinkPinnedFixed VerifyBytesUnpinnedKeyed Polynomial

/-! ## Keys without fixed traces -/

/-- The system of a key has the preprocessed indices of the key and one circuit per circuit
record. -/
theorem toSystem_indices {k : Key} {sys : System Goldilocks Digest}
    (hks : k.toSystem = some sys) :
    sys.preprocessedIndices = k.preprocessedIndices ∧ sys.circuits.size = k.circuits.size := by
  unfold Key.toSystem Key.buildSystem at hks
  split_ifs at hks
  obtain ⟨commit, -, rfl⟩ := Option.map_eq_some_iff.mp hks
  exact ⟨rfl, Array.size_map ..⟩

/-- **The empty fixed traces pass the shape check** for the system of a key that fits the wire
format and has no preprocessed index. -/
theorem fixedTraceOk_emptyTrace_of_toSystem {k : Key} {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) :
    fixedTraceOk sys (emptyTrace sys) = true := by
  obtain ⟨hi, hc⟩ := toSystem_indices hks
  refine fixedTraceOk_emptyTrace hnf ?_
  rw [hi, hc, (Key.wireOk_spec hw).indices_size]

/-! ## What an accepted batch of one shard is -/

theorem array_eq_singleton {α : Type} {arr : Array α} (hsz : arr.size = 1) (h0 : 0 < arr.size) :
    arr = #[arr[0]] := by
  apply Array.ext
  · simp [hsz]
  · intro i h₁ h₂
    have : i = 0 := by simp at h₂; omega
    subst this
    rfl

/-- `single_of_batchCheckOf`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem single_of_batchCheckOfWith {qlog : Stark.Circuit Goldilocks → ℕ} {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {b : Batch} (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hchk : P.batchCheckOfWith (qlog := qlog) key sys G b = true) :
    ∃ hdr proof, b.preamble.headers = #[hdr] ∧ b.proofs[0]? = some proof ∧
      PreOk sys P.bounds.toBounds b.preamble := by
  have hcov := (Profile.batchCovered_of_batchCheckOfWith (qlog := qlog)) hchk
  simp only [Profile.batchCheckOfWith, hma, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    verifyBatchOfWith] at hchk
  have hv := hchk.2
  simp only [verifyBatchTensorWith, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hv
  obtain ⟨⟨hne, hszb⟩, ⟨-, hall⟩, -⟩ := hv
  have hsz : b.preamble.headers.size = b.proofs.size := beq_iff_eq.mp hszb
  have hs1 : b.preamble.headers.size = 1 := by
    have := hcov.shards
    simp only [BatchBounds.toBounds, hshards1] at this
    omega
  have h0 : 0 < b.preamble.headers.size := by omega
  have hp0 : 0 < b.proofs.size := by omega
  refine ⟨b.preamble.headers[0], b.proofs[0], array_eq_singleton hs1 h0,
    Array.getElem?_eq_getElem hp0, hcov.shards, fun hdr hh => ?_, hcov.messages,
    hcov.message_len⟩
  obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hh
  have hlt : i < b.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hi).1
  have hs := hall ((hdr, b.proofs[i]), i) (by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hi, Array.getElem?_eq_getElem hlt⟩)
  simp only [shardOkTensorWith, Bool.and_eq_true, beq_iff_eq] at hs
  exact (headerOk_of_shardOkSWith (qlog := qlog)) sys _ hs.1.1.1.1 hs.1.1.1.2 hs.1.2 (hcov.claims hdr hh).1
    (hcov.claims hdr hh).2

/-- **A batch accepted by the binary batch check of a one-shard profile** has one header and one
proof, and its preamble is within the size bounds. -/
theorem single_of_batchCheckOf {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {b : Batch} (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hchk : P.batchCheckOf key sys G b = true) :
    ∃ hdr proof, b.preamble.headers = #[hdr] ∧ b.proofs[0]? = some proof ∧
      PreOk sys P.bounds.toBounds b.preamble :=
  single_of_batchCheckOfWith (qlog := Stark.quotientLog) (hshards1 := hshards1) (hma := hma) (hchk := hchk)

/-- **Outside the one-shard violation event, the field statement holds**, for a system without
preprocessed indices: a tuple of the Johnson ball of the shard satisfying the constraints and
balance in the field gives `OneShardStatementHoldsField` for the empty fixed traces, whose fixed
conjunct is vacuous. -/
theorem oneShardStatementHoldsField_of_not_violates {B : BatchBounds}
    {sys : System Goldilocks Digest}
    (hnf : sys.preprocessedIndices.all Option.isNone = true) {b : Batch}
    {hdr : ShardHeader Goldilocks Digest}
    {proof : Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)}
    (hpre : PreOk sys B.toBounds b.preamble) (hhdr : b.preamble.headers = #[hdr])
    (hp : b.proofs[0]? = some proof)
    {s₀ : Digest} {θ : ℝ} {fslots slots width : ℕ}
    {l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)}
    {f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x}
    (h : ¬ BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ starkModel sys θ l f b) :
    OneShardStatementHoldsField starkModel sys (emptyTrace sys) B b.preamble := by
  have hh0 : b.preamble.headers[0]? = some hdr := by rw [hhdr]; rfl
  refine Classical.byContradiction fun hnot => h ⟨hdr, proof, hh0, hp, fun hS => hnot ?_⟩
  obtain ⟨V, hVball, hVok, hVbal⟩ := hS
  exact ⟨_, fieldWitness_oneShardTuple hpre hhdr (fun i j => hVball.1 i j)
    (fun i hfix => by
      rw [preprocessedIndices_getD_eq_none hnf] at hfix
      exact absurd hfix (by simp)) hVok hVbal⟩

/-! ## Soundness -/

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with lookup balance in the field**, for binary profiles of one shard at
`(logBlowup 2, ≥ 128 queries, query proof of work 20)` with at most 64 bits of commit-phase proof
of work. The key `k` fits the wire format, passes the checks of a key, and describes a system
`sys` without preprocessed indices passing `System.admissible` and the numeric check; neither
the integer balance check of the key nor the statement checks of the profile are assumed. The
event is that `verifyBytesOf` accepts `k` with the adversary's output while the decoded
preamble does not satisfy `OneShardStatementHoldsField` for the empty fixed traces; its
probability is at most
`(5 (Q + N) + shardQ) / 2 ^ 128 + 3 (c (Q + N) + shardQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`,
`N = byteBatchQueries q 1`, `c = 12`, the bound of the keyed theorem with `fixedRootQueries = 0`. -/
theorem verifyBytes_oneShard_soundness_v6_569_noFixed_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsField starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  intro N SQ c
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  obtain ⟨verifyM, hv, hbound⟩ := verifyBytes_oneShard_soundness_v6_569_sq (P := P) hdec hks hma
    hbl hqn hqpow hcpow hadm hnum hshards1 s₀
  refine ⟨verifyM, hv, fun A adv Q hadv output => ?_⟩
  refine (prob_mono_of_outcome fun out l _ hE => ?_).trans
    ((hbound A (adv (encodeKey k)) Q (hadv _) output).trans (le_of_eq (add_assoc _ _ _).symm))
  obtain ⟨⟨G, hG, hacc⟩, hbad⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun l' f => Classical.byContradiction fun hn => hbad ?_⟩
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  rw [hbo] at hn ⊢
  obtain ⟨hdr, proof, hhdr, hp, hpre⟩ := single_of_batchCheckOf hshards1 hma hchk
  exact oneShardStatementHoldsField_of_not_violates hnf hpre hhdr hp hn

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with integer lookup balance**: the event of `verifyBytes_oneShard_soundness_v6_569_noFixed_field`
with `OneShardStatementHolds` for the empty fixed traces, under the integer balance check of one
shard and the statement checks of the profile. Same bound. -/
theorem verifyBytes_oneShard_soundness_v6_569_noFixed {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHolds starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_v6_569_noFixed_field hw hck hks
    hnf hshards1 hma hbl hqn hqpow hcpow hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have := fp3Model_charP
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hF => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, key', sys', expected, msgs, b, hk', hs', -, -, -, hb, -, -, hcl, hml, hadmit⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  rw [hbo] at hF ⊢
  have hst := Profile.statementAdmitted_spec hadmit hstmt
  rw [← hcl, ← hml, VerifyBytesPinnedKeyed.batchClaims_eq] at hst
  exact OneShardStatementHoldsField.toInt hF hkey hst

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row and lookup balance in the field**, for a key whose
constraints pass `Admissible.constraintsPlainOk`: the event is that an accepted batch fails
`OneShardStatementHoldsFieldPlain` for the empty fixed traces. Same bound. -/
theorem verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlain starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_v6_569_noFixed_field hw hck hks
    hnf hshards1 hma hbl hqn hqpow hcpow hadm hnum s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  rw [hbo] at hS ⊢
  simp only [Profile.batchCheckOf, hma, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    verifyBatchOf] at hchk
  exact OneShardStatementHoldsField.plain hS hplainC hT (heights_of_verifyBatchTensor hchk.2)

/-- **Random-oracle soundness of `Profile.verifyBytes` for one shard and keys without fixed traces,
with every constraint enforced on every row and integer lookup balance**, for a key whose
constraints pass `Admissible.constraintsPlainOk`: the event is that an accepted batch fails
`OneShardStatementHoldsPlain` for the empty fixed traces. Same bound. -/
theorem verifyBytes_oneShard_soundness_v6_569_noFixed_plain {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true) (hshards1 : P.bounds.shards = 1)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 5 P.bounds sys = true)
    (hkey : oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    (s₀ : Digest) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ OneShardStatementHoldsPlain starkModel sys (emptyTrace sys) P.bounds
                (batchOf (output out.1).2.2).preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => batchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytes_oneShard_soundness_v6_569_noFixed hw hck hks
    hnf hshards1 hma hbl hqn hqpow hcpow hadm hnum hkey hstmt s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := fixedTraceOk_emptyTrace_of_toSystem hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, key', sys', -, -, b, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesOf_batchCheck hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : batchOf (output out.1).2.2 = b := by simp [batchOf, hb]
  rw [hbo] at hS ⊢
  simp only [Profile.batchCheckOf, hma, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    verifyBatchOf] at hchk
  exact OneShardStatementHolds.plain hS hplainC hT (heights_of_verifyBatchTensor hchk.2)

/-! ## Coverage of the keys -/

open PinnedKeyCoverage in
/-- **Every key without stage-1 pinning is covered by the keyed or the no-fixed theorems.** A key
that passes its checks and describes a system `sys` without pinning either has no preprocessed
index in `sys` (the hypothesis `hnf` of the `_noFixed` theorems), or commits to its fixed traces
by a single root `d`, is `keyWith k d`, and every key `keyWith k d'` describes
`sys.withFixedCommit d'` (so the hypotheses `(keyWith k default).check` and
`(keyWith k default).toSystem = some (sys.withFixedCommit default)` of the keyed theorems hold at
`k₀ = k`). -/
theorem Key.unpinned_cases {k : Key} {sys : System Goldilocks Digest} (hck : k.check = true)
    (hks : k.toSystem = some sys) :
    sys.preprocessedIndices.all Option.isNone = true ∨
      ∃ d, k.preprocessedCommit = some #[d] ∧ keyWith k d = k ∧
        (keyWith k default).check = true ∧
        ∀ d', (keyWith k d').toSystem = some (sys.withFixedCommit d') := by
  obtain ⟨hi, -⟩ := toSystem_indices hks
  cases hc : k.preprocessedCommit with
  | none => exact Or.inl (hi ▸ Key.trailerOk_none (Key.trailerOk_of_check hck) hc)
  | some cap =>
    right
    unfold Key.toSystem Key.buildSystem at hks
    split_ifs at hks with h₁ h₂
    rw [hc] at hks
    simp only at hks
    split at hks
    · rename_i d hd
      have hcap : cap = #[d] := by
        cases cap; simp_all
      subst hcap
      have hkd : keyWith k d = k := by
        cases k; simp_all [keyWith]
      refine ⟨d, rfl, hkd, ?_, fun d' => ?_⟩
      · rw [VerifyBytesPinnedKeyed.keyWith_check k default d, hkd]
        exact hck
      · unfold Key.toSystem Key.buildSystem
        simp only [keyWith, h₁, h₂] at hks ⊢
        cases hks
        rfl
    · simp at hks

end Cryptix.CertiFRI.P3.VerifyBytesUnpinnedNoFixed
