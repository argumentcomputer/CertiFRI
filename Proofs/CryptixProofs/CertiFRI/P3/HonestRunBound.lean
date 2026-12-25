import CryptixProofs.CertiFRI.P3.HonestRunC
import CryptixProofs.CertiFRI.P3.PinnedWalkGrammar

/-!
# The probability that the honest run's challenges are bad

For a fixed Merkle oracle `GM`, `honestRunC` (pinned) and `honestRunUC` (unpinned) compute over
the transcript oracle whether the honest run's challenges are good. This file bounds the
probability that they are not.

* `badQFraction`: for every log and query, at most `(|l| + 1)` of the `2 ^ 256` answers are a
  collision of the transcript (`badQ`): each transcript input of the log, and the query itself,
  has one 32-byte prefix.
* `queryBound_honestRunC`, `queryBound_honestRunUC`: the runs make at most
  `runQueries S = 6144 · (3 + 2 S)` queries for `S` shards (`3` base samples of at most `256`
  words of at most `8` hashed bytes each per extension sample, `3 + 2 S` extension samples).
* `collisionBound Q = ∑_{i < Q} (i + 1) / 2 ^ 256`: the probability of a collision of the
  transcript in `Q` queries (`prob_hasBad_badQ_le`).
* `HonestRunIdealBound c ε`: the probability that `c` returns `false` with no collision of the
  transcript is at most `ε`. Between collisions every transcript query is fresh and its answer
  is uniform, so the challenges are distributed as rejection sampling over uniform words; the
  intended `ε` is the fraction of bad challenge tuples among uniform tuples plus
  `3 (3 + 2 S) · rejectProb 256` for the rejection samples that exhaust their fuel
  (`idealPinned`, `idealUnpinned`).
* `prob_false_le`: the run returns `false` with probability at most
  `ε + collisionBound (runQueries S)` given `HonestRunIdealBound`.
* `honestChallengesUniform_mix`, `honestChallengesUniformU_mix`: the statement of
  `HonestChallengesUniform` for the oracle `mix GM GT`, for every `GM`, over the lazily sampled
  `GT`.
* `verifyBytesPinned_complete_prob`, `verifyBytes_complete_prob`: the completeness theorems with
  the failure probability over the transcript oracle.
* `observeNat_shard_injective`: under the runnable check `bw.shards.size ≤ Goldilocks.order`,
  the positions absorbed at the start of distinct shards are distinct observations, so the
  forked transcripts of distinct shards differ.
-/

namespace Cryptix.CertiFRI.P3.HonestRunBound

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.OracleComp Encoding HonestRunOracle OracleSplit HonestRunC GoldilocksExt3

/-! ## Collisions of the transcript -/

/-- The length of the bytes of a digest. -/
theorem bl_digest_length (y : Digest) : (bl y.toBytes).length = 32 := by
  unfold bl
  rw [Array.length_toList]
  exact Encoding.digest_toBytes_size y

open Classical in
/-- The digest whose bytes begin the transcript input of the keyed input `k`, if `k` is a
transcript input with at least 32 bytes. -/
noncomputable def candOf (k : DomainSep.KeyedInput) : Option Digest :=
  if h : ∃ (b : ByteArray) (y : Digest), k = tq b ∧ bl y.toBytes <+: bl b then
    some (Classical.choose (Classical.choose_spec h))
  else none

/-- Two digests whose bytes both begin the same byte list are equal. -/
theorem digest_eq_of_prefix {y y' : Digest} {b : List UInt8} (hy : bl y.toBytes <+: b)
    (hy' : bl y'.toBytes <+: b) : y' = y := by
  have hle : (bl y'.toBytes).length ≤ (bl y.toBytes).length :=
    Nat.le_of_eq (by rw [bl_digest_length, bl_digest_length])
  have hpre : bl y'.toBytes <+: bl y.toBytes := List.prefix_of_prefix_length_le hy' hy hle
  have heq : bl y'.toBytes = bl y.toBytes :=
    hpre.eq_of_length (by rw [bl_digest_length, bl_digest_length])
  exact DomainSep.digest_toBytes_injective (Encoding.bytes_eq_of_toList heq)

/-- The candidate of a transcript input is the digest its bytes begin with. -/
theorem candOf_eq {k : DomainSep.KeyedInput} {b : ByteArray} {y : Digest} (hk : k = tq b)
    (hy : bl y.toBytes <+: bl b) : candOf k = some y := by
  have h : ∃ (b : ByteArray) (y : Digest), k = tq b ∧ bl y.toBytes <+: bl b := ⟨b, y, hk, hy⟩
  unfold candOf
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  have hb : Classical.choose h = b := tq_injective (hspec.1.symm.trans hk)
  have h2 : bl (Classical.choose (Classical.choose_spec h)).toBytes <+: bl b := by
    rw [← hb]
    exact hspec.2
  exact congrArg some (digest_eq_of_prefix hy h2)

/-- **At most `|l| + 1` answers to a query are a collision of the transcript.** -/
theorem badQFraction : BadQFraction := by
  intro l x
  classical
  refine ⟨((x :: l.keys).filterMap candOf).toFinset, ?_, ?_⟩
  · have hcardN : ((x :: l.keys).filterMap candOf).toFinset.card ≤ l.length + 1 := by
      have h1 : ((x :: l.keys).filterMap candOf).toFinset.card ≤
          ((x :: l.keys).filterMap candOf).length := List.toFinset_card_le _
      have h2 : ((x :: l.keys).filterMap candOf).length ≤ (x :: l.keys).length :=
        List.length_filterMap_le _ _
      have h3 : (x :: l.keys).length = l.length + 1 := by
        simp only [List.length_cons, List.keys, List.length_map]
      omega
    have hcard : (((x :: l.keys).filterMap candOf).toFinset.card : ℝ) ≤ (l.length : ℝ) + 1 := by
      exact_mod_cast hcardN
    have hpos : (2 : ℝ) ^ 256 ≠ 0 := by positivity
    rw [card_digest, Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel₀ _ hpos]
    exact hcard
  · rintro y ⟨b, hx, hp⟩
    have hmem : tq b ∈ x :: l.keys := by
      rcases hx with hx | hx
      · exact List.mem_cons.mpr (Or.inl hx.symm)
      · exact List.mem_cons.mpr (Or.inr (List.dlookup_isSome.mp (Option.ne_none_iff_isSome.mp hx)))
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨tq b, hmem, candOf_eq rfl hp⟩)

/-- The probability of a collision among `Q` queries. -/
noncomputable def collisionBound (Q : ℕ) : ℝ :=
  ∑ i ∈ Finset.range Q, ((i : ℝ) + 1) / 2 ^ 256

/-- **A computation with at most `Q` queries meets a collision of the transcript with probability
at most `collisionBound Q`.** -/
theorem prob_hasBad_badQ_le {α : Type} {c : OracleComp ByteAns α} {Q : ℕ} (hc : c.QueryBound Q) :
    prob (fun _ l' => HasBad badQ l') c [] ≤ collisionBound Q := by
  have hε : ∀ n : ℕ, (0 : ℝ) ≤ ((n : ℝ) + 1) / 2 ^ 256 := fun n => by positivity
  exact prob_hasBad_le (ε := fun n : ℕ => ((n : ℝ) + 1) / 2 ^ 256) hε
    (fun l x _ => badQFraction l x) hc

/-! ## Query bounds -/

theorem rejectionFuel_eq : ChallengerState.rejectionFuel = 256 := rfl

theorem queryBound_sampleByteC (s : ChallengerState) : (sampleByteC s).QueryBound 1 := by
  unfold sampleByteC
  split
  · exact queryBound_pure _ _
  · exact (queryBound_queryBind_succ _ _ 0).mpr fun _ => queryBound_pure _ _

theorem queryBound_sampleBytesC :
    ∀ (n : ℕ) (shift acc : UInt64) (s : ChallengerState), (sampleBytesC n shift acc s).QueryBound n
  | 0, _, _, _ => queryBound_pure _ _
  | n + 1, shift, acc, s => by
    rw [sampleBytesC]
    exact (QueryBound.bind (m := n) (queryBound_sampleByteC s)
      fun b => queryBound_sampleBytesC n _ _ _).mono (by omega)

theorem queryBound_sampleWordC (s : ChallengerState) : (sampleWordC s).QueryBound 8 :=
  queryBound_sampleBytesC 8 0 0 s

theorem queryBound_sampleBaseWithC :
    ∀ (n : ℕ) (s : ChallengerState), (sampleBaseWithC n s).QueryBound (8 * n)
  | 0, _ => queryBound_pure _ _
  | n + 1, s => by
    rw [sampleBaseWithC]
    split
    · exact queryBound_pure _ _
    · refine (QueryBound.bind (m := 8 * n) (queryBound_sampleWordC s) fun r => ?_).mono (by omega)
      split
      · exact queryBound_pure _ _
      · exact queryBound_sampleBaseWithC n _

/-- The queries of one extension sample. -/
def extQueries : ℕ := 6144

theorem queryBound_sampleExt3OptC (s : ChallengerState) :
    (sampleExt3OptC s).QueryBound extQueries := by
  unfold sampleExt3OptC
  have hq : 8 * ChallengerState.rejectionFuel + (8 * ChallengerState.rejectionFuel +
      (8 * ChallengerState.rejectionFuel + 0)) ≤ extQueries := by
    rw [rejectionFuel_eq]; decide
  refine (QueryBound.bind (m := 8 * ChallengerState.rejectionFuel +
    (8 * ChallengerState.rejectionFuel + 0)) (queryBound_sampleBaseWithC _ s)
    fun r => ?_).mono hq
  rcases r with _ | ⟨c0, s1⟩
  · exact queryBound_pure _ _
  · refine QueryBound.bind (m := 8 * ChallengerState.rejectionFuel + 0)
      (queryBound_sampleBaseWithC _ s1) fun r => ?_
    rcases r with _ | ⟨c1, s2⟩
    · exact queryBound_pure _ _
    · refine QueryBound.bind (m := 0) (queryBound_sampleBaseWithC _ s2) fun r => ?_
      rcases r with _ | ⟨c2, s3⟩
      · exact queryBound_pure _ _
      · exact queryBound_pure _ _

theorem queryBound_sampleExt3C (s : ChallengerState) : (sampleExt3C s).QueryBound extQueries := by
  unfold sampleExt3C
  refine (QueryBound.bind (m := 0) (queryBound_sampleExt3OptC s) fun r => ?_).mono (by omega)
  rcases r with _ | res
  · exact queryBound_pure _ _
  · exact queryBound_pure _ _

theorem queryBound_zetaC (msg2 : List Obs) (quot : GoldilocksExt3 → Digest) (s : ChallengerState) :
    (zetaC msg2 quot s).QueryBound (2 * extQueries) := by
  unfold zetaC
  refine (QueryBound.bind (m := extQueries + 0) (queryBound_sampleExt3C _) fun a => ?_).mono
    (by omega)
  exact QueryBound.bind (m := 0) (queryBound_sampleExt3C _) fun _ => queryBound_pure _ _

theorem queryBound_listC {β : Type} {f : ℕ → OracleComp ByteAns β} {m : ℕ}
    (hf : ∀ h, (f h).QueryBound m) : ∀ hs : List ℕ, (listC f hs).QueryBound (hs.length * m)
  | [] => queryBound_pure _ _
  | h :: hs => by
    rw [listC]
    have hle : m + (hs.length * m + 0) ≤ (h :: hs).length * m :=
      Nat.le_of_eq (by rw [List.length_cons, Nat.add_one_mul, Nat.add_zero, Nat.add_comm])
    exact (QueryBound.bind (m := hs.length * m + 0) (hf h) fun b =>
      QueryBound.bind (m := 0) (queryBound_listC hf hs) fun _ => queryBound_pure _ _).mono hle

/-- The queries of the honest run with `S` shards. -/
def runQueries (S : ℕ) : ℕ := extQueries * (3 + 2 * S)

section Run

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (key : Key)
  (bw : BatchWitness Goldilocks)

theorem queryBound_lookupRestC (GM : DomainSep.KeyedInput → Digest) (s : ChallengerState) :
    (lookupRestC sys T bw GM s).QueryBound
      (extQueries + (extQueries + (bw.shards.size * (2 * extQueries) + 0))) := by
  unfold lookupRestC
  refine QueryBound.bind (queryBound_sampleExt3C s) fun b => ?_
  refine QueryBound.bind (queryBound_sampleExt3C _) fun g => ?_
  have hl : (listC (shardZetaC sys T bw GM (ChallengerState.observe3 g.2 (.ext g.1)) b.1 g.1)
      (List.range bw.shards.size)).QueryBound (bw.shards.size * (2 * extQueries)) := by
    have h := queryBound_listC (m := 2 * extQueries)
      (f := shardZetaC sys T bw GM (ChallengerState.observe3 g.2 (.ext g.1)) b.1 g.1)
      (fun h => queryBound_zetaC _ _ _) (List.range bw.shards.size)
    rw [List.length_range] at h
    exact h
  exact QueryBound.bind hl fun _ => queryBound_pure _ _

theorem queryBound_honestRunC (GM : DomainSep.KeyedInput → Digest) :
    (honestRunC sys T key bw GM).QueryBound (runQueries bw.shards.size) := by
  unfold honestRunC
  have hle : extQueries + ((extQueries + (extQueries + (bw.shards.size * (2 * extQueries) + 0)))
      + 0) ≤ runQueries bw.shards.size := by
    unfold runQueries extQueries
    omega
  exact (QueryBound.bind (queryBound_sampleExt3C _) fun z =>
    QueryBound.bind (queryBound_lookupRestC sys T bw GM _) fun _ => queryBound_pure _ _).mono hle

theorem queryBound_honestRunUC (GM : DomainSep.KeyedInput → Digest) :
    (honestRunUC sys T key bw GM).QueryBound (runQueries bw.shards.size) := by
  unfold honestRunUC
  have hle : (extQueries + (extQueries + (bw.shards.size * (2 * extQueries) + 0))) + 0 ≤
      runQueries bw.shards.size := by
    unfold runQueries extQueries
    omega
  exact (QueryBound.bind (queryBound_lookupRestC sys T bw GM _)
    fun _ => queryBound_pure _ _).mono hle

end Run

/-! ## The bound -/

/-- **The ideal part of the bound**: the probability that the run returns `false` while no
transcript query collides. -/
def HonestRunIdealBound (c : OracleComp ByteAns Bool) (ε : ℝ) : Prop :=
  prob (fun b l' => b = false ∧ ¬ HasBad badQ l') c [] ≤ ε

/-- **The run returns `false` with probability at most the ideal bound plus the collision
bound.** -/
theorem prob_false_le {c : OracleComp ByteAns Bool} {Q : ℕ} {ε : ℝ} (hc : c.QueryBound Q)
    (hideal : HonestRunIdealBound c ε) :
    prob (fun b _ => b = false) c [] ≤ ε + collisionBound Q := by
  have hsplit : prob (fun b _ => b = false) c [] ≤
      prob (fun b l' => b = false ∧ ¬ HasBad badQ l') c [] +
        prob (fun _ l' => HasBad badQ l') c [] :=
    prob_le_prob_and_not_add (fun b _ => b = false) (fun _ l' => HasBad badQ l') c []
  exact hsplit.trans (add_le_add hideal (prob_hasBad_badQ_le hc))

section Closed

variable (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)

/-- The rejection term: `3 (3 + 2 S)` base samples, each exhausting its fuel with probability
`rejectProb 256`. -/
noncomputable def rejectionTerm (S : ℕ) : ℝ :=
  3 * (3 + 2 * (S : ℝ)) * ChallengerUniform.rejectProb ChallengerState.rejectionFuel

/-- **The intended ideal bound of the pinned run**: the fraction of bad tuples among uniform
tuples (`fractionLE_not_challengesGood`) and the rejection term. -/
noncomputable def idealPinned : ℝ :=
  ((pointBadCount sys.fri.logBlowup (batchKs sys bw starkModel.extData.d)
      + ((honestBatchItems starkModel sys T bw).map Prod.snd).length
      + ∑ h : Fin bw.shards.size,
          pointBadCount sys.fri.logBlowup (shardKs sys (bw.shardAt h) starkModel.extData.d)
        : ℕ) / Fintype.card Fp3Model : ℝ) + rejectionTerm bw.shards.size

/-- **The intended ideal bound of the unpinned run.** -/
noncomputable def idealUnpinned : ℝ :=
  ((((honestBatchItems starkModel sys T bw).map Prod.snd).length
      + ∑ h : Fin bw.shards.size,
          pointBadCount sys.fri.logBlowup (shardKsU sys (bw.shardAt h) starkModel.extData.d)
        : ℕ) / Fintype.card Fp3Model : ℝ) + rejectionTerm bw.shards.size

end Closed

/-! ## The residual of the probabilistic statement, discharged for `mix GM GT` -/

/-- **`HonestChallengesUniform` for the oracle `mix GM GT`**, for every Merkle oracle `GM`, over
the lazily sampled transcript oracle `GT`, given the ideal bound of the run. -/
theorem honestChallengesUniform_mix (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks) (GM : DomainSep.KeyedInput → Digest) {ε : ℝ}
    (hideal : HonestRunIdealBound (honestRunC sys T key bw GM) ε) :
    ∃ c : OracleComp ByteAns Bool, c.QueryBound (runQueries bw.shards.size) ∧
      (∀ GT, c.run GT = true ↔
        ChallengesGood starkModel sys T bw (honestChallengeTuple P (mix GM GT) key sys T bw grind)) ∧
      prob (fun b _ => b = false) c [] ≤ ε + collisionBound (runQueries bw.shards.size) :=
  ⟨honestRunC sys T key bw GM, queryBound_honestRunC sys T key bw GM,
    fun GT => run_honestRunC sys T key bw GM GT P grind,
    prob_false_le (queryBound_honestRunC sys T key bw GM) hideal⟩

/-- **The unpinned counterpart of `honestChallengesUniform_mix`.** -/
theorem honestChallengesUniformU_mix (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks) (GM : DomainSep.KeyedInput → Digest) {ε : ℝ}
    (hideal : HonestRunIdealBound (honestRunUC sys T key bw GM) ε) :
    ∃ c : OracleComp ByteAns Bool, c.QueryBound (runQueries bw.shards.size) ∧
      (∀ GT, c.run GT = true ↔
        ChallengesGoodU starkModel sys T bw
          (honestChallengeTupleU P (mix GM GT) key sys T bw grind)) ∧
      prob (fun b _ => b = false) c [] ≤ ε + collisionBound (runQueries bw.shards.size) :=
  ⟨honestRunUC sys T key bw GM, queryBound_honestRunUC sys T key bw GM,
    fun GT => run_honestRunUC sys T key bw GM GT P grind,
    prob_false_le (queryBound_honestRunUC sys T key bw GM) hideal⟩

/-! ## Distinct shards absorb distinct positions -/

/-- The runnable check on the number of shards. -/
def shardCountOk (bw : BatchWitness Goldilocks) : Bool :=
  decide (bw.shards.size ≤ Goldilocks.order)

/-- **Distinct shards absorb distinct positions**, when there are at most `p` shards. -/
theorem observeNat_shard_injective {S : ℕ} (hS : S ≤ Goldilocks.order) {h h' : ℕ} (hh : h < S)
    (hh' : h' < S) (e : (observeNat h : Obs) = observeNat h') : h = h' := by
  have hN : S - 1 < Goldilocks.order := by omega
  have e' : (Observation.base (fieldOfNat h : Goldilocks) : Obs) =
      Observation.base (fieldOfNat h' : Goldilocks) := e
  have hv : (fieldOfNat h : Goldilocks) = fieldOfNat h' := Observation.base.inj e'
  exact PinnedWalk.fieldOfNat_inj_goldilocks hN (by omega) (by omega) hv

end Cryptix.CertiFRI.P3.HonestRunBound

namespace Cryptix.CertiFRI.P3.HonestRunBound

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Oracle.OracleComp Encoding HonestRunOracle OracleSplit HonestRunC GoldilocksExt3

/-! ## Completeness with the failure probability over the transcript oracle -/

/-- **Probabilistic completeness of the pinned byte-level verifier.** Under the hypotheses of
`verifyBytesPinnedOf_complete_except`, for every Merkle oracle `GM`: the computation
`honestRunC` over the lazily sampled transcript oracle returns `false` with probability at most
`ε + collisionBound (runQueries S)`, and for every transcript oracle `GT` on which it returns
`true`, the verifier under `mix GM GT` accepts the encoded honest proof, given the runnable checks
on that proof and the witness search. -/
theorem verifyBytesPinned_complete_prob (P : Profile)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toPinnedSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false) (hpin : P.stage1Pinning = true)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * starkModel.extData.d)
    (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOk sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hfit : ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced (honestBatchItems starkModel sys T bw))
    (hmw : MessagesWireOk bw.messages)
    (GM : DomainSep.KeyedInput → Digest) {ε : ℝ}
    (hideal : HonestRunIdealBound (honestRunC sys T key bw GM) ε) :
    prob (fun b _ => b = false) (honestRunC sys T key bw GM) [] ≤
        ε + collisionBound (runQueries bw.shards.size) ∧
      ∀ GT : DomainSep.KeyedInput → Digest, (honestRunC sys T key bw GM).run GT = true →
        sys.preprocessedCommit = (if fixedCircuits sys = [] then none
          else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T))) →
        P.pinnedPreambleChecks sys (honestBytesBatch P (mix GM GT) key sys T bw grind).batch = true →
        P.statementAdmitted sys
          (batchClaims (honestBytesBatch P (mix GM GT) key sys T bw grind).batch)
          bw.messages = true →
        (honestBytesBatch P (mix GM GT) key sys T bw grind).wireOk = true →
        ClaimsWireOk (batchClaims (honestBytesBatch P (mix GM GT) key sys T bw grind).batch) →
        (∀ s bits,
          ((challengerOf .v6Batch (mix GM GT)).checkWitness s bits (grind s bits)).1 = true) →
        P.verifyBytesPinnedOf (mix GM GT) vkBytes
          (encodeClaims (batchClaims (honestBytesBatch P (mix GM GT) key sys T bw grind).batch))
          (encodeMessages bw.messages)
          (encodeBatchPinned (honestBytesBatch P (mix GM GT) key sys T bw grind)) = true := by
  have hex := verifyBytesPinnedOf_complete_except P hk hs hfri hzk hpin T bw grind hfixed hrank hT
    htwo hplain hwidth hS hw hpcs hfit hzeros hbal hmw
  refine ⟨prob_false_le (queryBound_honestRunC sys T key bw GM) hideal,
    fun GT hrun hcommit hpre hadm hwire hcw hgrind => ?_⟩
  have hcommit' : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch (mix GM GT)) (fixedMatsF starkModel sys T))) := by
    rw [baseHasherOf_mix]
    exact hcommit
  have hgood : ChallengesGood starkModel sys T bw
      (honestChallengeTuple P (mix GM GT) key sys T bw grind) :=
    (run_honestRunC sys T key bw GM GT P grind).mp hrun
  exact hex.1 (mix GM GT) hcommit' hpre hadm hwire hcw hgrind hgood

/-- **Probabilistic completeness of the byte-level verifier without pinning**, the counterpart of
`verifyBytesPinned_complete_prob`. -/
theorem verifyBytes_complete_prob (P : Profile)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false)
    (T : FixedTrace Goldilocks) (bw : BatchWitness Goldilocks)
    (grind : ChallengerState → ℕ → Goldilocks)
    (hfixed : sys.FixedOk) (hrank : rankOk sys = true) (hT : fixedTraceOk sys T = true)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain ∧ c.ZerosPlain)
    (hwidth : ∀ c ∈ sys.circuits.toList,
      c.stage2Width = lookupGroups c.graph.lookups.size c.lookupGroupSize * starkModel.extData.d)
    (hS : bw.shards.size ≠ 0)
    (hw : ∀ h < bw.shards.size, shardWitnessOk sys (bw.shardAt h) = true)
    (hpcs : ∀ h < bw.shards.size,
      pcsShapeOkU sys (ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3))
        (bw.shardAt h) = true)
    (hfit : ∀ h < bw.shards.size, ∀ p ∈ (activeIndices (bw.shardAt h).active).zipIdx,
      (sys.circuits.getD p.1 default).quotientFitsOk ((bw.shardAt h).logDegrees.getD p.2 0) = true)
    (hzeros : ∀ h < bw.shards.size, ZerosHold starkModel sys T (bw.shardAt h))
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced (honestBatchItems starkModel sys T bw))
    (hmw : MessagesWireOk bw.messages)
    (GM : DomainSep.KeyedInput → Digest) {ε : ℝ}
    (hideal : HonestRunIdealBound (honestRunUC sys T key bw GM) ε) :
    prob (fun b _ => b = false) (honestRunUC sys T key bw GM) [] ≤
        ε + collisionBound (runQueries bw.shards.size) ∧
      ∀ GT : DomainSep.KeyedInput → Digest, (honestRunUC sys T key bw GM).run GT = true →
        sys.preprocessedCommit = (if fixedCircuits sys = [] then none
          else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T))) →
        P.preambleOk sys (honestBytesBatchU P (mix GM GT) key sys T bw grind) = true →
        P.statementAdmitted sys (batchClaims (honestBytesBatchU P (mix GM GT) key sys T bw grind))
          bw.messages = true →
        (honestBytesBatchU P (mix GM GT) key sys T bw grind).wireOk = true →
        ClaimsWireOk (batchClaims (honestBytesBatchU P (mix GM GT) key sys T bw grind)) →
        (∀ s bits,
          ((challengerOf .v6Batch (mix GM GT)).checkWitness s bits (grind s bits)).1 = true) →
        P.verifyBytesOf (mix GM GT) vkBytes
          (encodeClaims (batchClaims (honestBytesBatchU P (mix GM GT) key sys T bw grind)))
          (encodeMessages bw.messages)
          (encodeBatch (honestBytesBatchU P (mix GM GT) key sys T bw grind)) = true := by
  have hex := verifyBytesOf_complete_except P hk hs hfri hzk T bw grind hfixed hrank hT
    htwo hplain hwidth hS hw hpcs hfit hzeros hbal hmw
  refine ⟨prob_false_le (queryBound_honestRunUC sys T key bw GM) hideal,
    fun GT hrun hcommit hpre hadm hwire hcw hgrind => ?_⟩
  have hcommit' : sys.preprocessedCommit = (if fixedCircuits sys = [] then none
      else some (Merkle.root (baseHasherOf .v6Batch (mix GM GT)) (fixedMatsF starkModel sys T))) := by
    rw [baseHasherOf_mix]
    exact hcommit
  have hgood : ChallengesGoodU starkModel sys T bw
      (honestChallengeTupleU P (mix GM GT) key sys T bw grind) :=
    (run_honestRunUC sys T key bw GM GT P grind).mp hrun
  exact hex.1 (mix GM GT) hcommit' hpre hadm hwire hcw hgrind hgood

end Cryptix.CertiFRI.P3.HonestRunBound
