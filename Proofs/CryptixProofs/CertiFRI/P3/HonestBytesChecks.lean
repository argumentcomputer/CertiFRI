import CryptixProofs.CertiFRI.P3.CompleteEnd
import CryptixProofs.CertiFRI.P3.HonestBytesWireBatch
import CryptixProofs.CertiFRI.P3.PowSearch

/-!
# The checks on the honest bytes, without the transcript oracle

`verifyBytesPinned_complete_end` and `verifyBytes_complete_end` (`P3/CompleteEnd.lean`) take, on
every transcript oracle `GT`, the profile's checks on the honest proof under `mix GM GT`: on its
preamble, on its statement, and that it and its claims fit the wire format. None of them depends
on the transcript:

* the preamble of the honest proof is the witness's activation bitmaps, log trace heights, claims
  and messages, with the commitments to the main traces; the profile's checks on a preamble do not
  read the commitments, so they hold of the honest preamble exactly when they hold of
  `witnessPreamble bw`, which has none (`preambleView_honestPreamble`);
* the claims of the honest proof are those of the witness (`batchClaims_honestBytesBatch`), so the
  statement checks and the wire bound of the claims are checks on `witnessClaims bw`;
* the grinding witnesses at difficulty zero are the values of the witness search at difficulty
  zero, so they are canonical when the search returns `0` there (`powWitnessesCanonical_honest`);
  `PowSearch.grindList` does when its candidates start with `0` and its default is `0`
  (`grindList_zero`);
* the lengths of the honest proof are bounded by the runnable check `honestWireOk` on the system
  and the witness (`P3/HonestBytesWireBatch.lean`).

`verifyBytesPinned_complete_end_checked` and `verifyBytes_complete_end_checked` are the end
theorems with these checks in place of the hypotheses on the honest bytes; the claims bytes the
verifier is given are then `encodeClaims (witnessClaims bw)`, which no oracle enters either.
-/

namespace Cryptix.CertiFRI.P3.HonestChecks

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Complete Cryptix.CertiFRI.P3.HonestWire
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Encoding HonestRunOracle OracleSplit HonestRunC
  Cryptix.CertiFRI.P3.HonestRunBound GoldilocksExt3

/-! ## The preamble without its commitments -/

section View

variable {F D : Type} [Inhabited D]

/-- A shard header with its commitment replaced by the default digest. -/
def stripCommit (h : ShardHeader F D) : ShardHeader F D := { h with stage1Commit := default }

/-- A preamble with the commitments of its headers replaced by the default digest. -/
def preambleView (pre : BatchPreamble F D) : BatchPreamble F D :=
  ⟨pre.headers.map stripCommit, pre.messages⟩

/-- The header of a shard witness, with the default digest as its commitment. -/
def witnessHeader (w : ShardWitness F) : ShardHeader F D :=
  ⟨w.active, default, w.logDegrees, w.claims⟩

/-- **The preamble of a batch witness**: the headers of its shards with no commitment, and its
messages. -/
def witnessPreamble (bw : BatchWitness F) : BatchPreamble F D :=
  ⟨bw.shards.map witnessHeader, bw.messages⟩

/-- **The claims of a batch witness**, in shard order. -/
def witnessClaims (bw : BatchWitness F) : Array (Array F) :=
  bw.shards.foldl (fun acc w => acc ++ w.claims) #[]

theorem preambleView_witnessPreamble (bw : BatchWitness F) :
    preambleView (witnessPreamble (D := D) bw) = witnessPreamble bw := by
  simp only [preambleView, witnessPreamble, Array.map_map]
  rfl

end View

section Honest

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [Inhabited D]

omit [FieldOps F] [TwoAdicOps F] in
theorem shardAt_eq_getElem (bw : BatchWitness F) {h : ℕ} (hh : h < bw.shards.size) :
    bw.shardAt h = bw.shards[h] := by
  rw [BatchWitness.shardAt, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hh,
    Option.getD_some]

/-- **The honest preamble without its commitments is the preamble of the witness**, for every
commitment function and every choice of polynomials. -/
theorem preambleView_honestPreamble (M : StarkModel F EF K) (sys : System F D)
    (commitIn : List (Merkle.Matrix F) → D) (bw : BatchWitness F) (P : ℕ → ShardPolys K) :
    preambleView (honestPreamble M sys commitIn bw P) = witnessPreamble bw := by
  simp only [preambleView, witnessPreamble, honestPreamble, BatchPreamble.mk.injEq, and_true]
  refine Array.ext (by simp) fun i h1 h2 => ?_
  simp only [Array.getElem_map, Array.getElem_ofFn]
  rw [shardAt_eq_getElem bw (by simpa using h2)]
  rfl

end Honest

/-! ## The checks on a preamble do not read the commitments -/

section Invariance

variable {F D : Type} [Inhabited D]

theorem preambleCoveredOk_view (B : BatchBounds) (pre : BatchPreamble F D) :
    Admissible.preambleCoveredOk B (preambleView pre) = Admissible.preambleCoveredOk B pre := by
  simp only [Admissible.preambleCoveredOk, preambleView, Array.size_map, Array.all_map']
  rfl

theorem fixedActiveOk_view (sys : System F D) (pre : BatchPreamble F D) :
    Admissible.fixedActiveOk sys (preambleView pre) = Admissible.fixedActiveOk sys pre := by
  simp only [Admissible.fixedActiveOk, preambleView, Array.all_map]
  rfl

theorem rowBudgetOk_view (sys : System F D) (B : BatchBounds) (pre : BatchPreamble F D) :
    Admissible.rowBudgetOk sys B (preambleView pre) = Admissible.rowBudgetOk sys B pre := by
  simp only [Admissible.rowBudgetOk, Admissible.logDegreesOk, Admissible.preambleRows,
    preambleView, Array.all_map, Array.toList_map, List.map_map]
  rfl

theorem batchClaims_eq_view (b : Batch) :
    batchClaims b = (preambleView b.preamble).headers.foldl (fun acc h => acc ++ h.claims) #[] := by
  simp only [batchClaims, preambleView, Array.foldl_map]
  rfl

end Invariance

/-! ## The honest bytes -/

section Bytes

variable (P : Profile) (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
  (bw : BatchWitness Goldilocks) (grind : ChallengerState → ℕ → Goldilocks)

theorem preambleView_honestBytesBatch (G : DomainSep.KeyedInput → Digest) :
    preambleView (honestBytesBatch P G key sys T bw grind).batch.preamble = witnessPreamble bw :=
  preambleView_honestPreamble starkModel sys (Merkle.root (baseHasherOf .v6Batch G)) bw
    (fun h => honestShardPolys starkModel sys T (bw.shardAt h))

theorem preambleView_honestBytesBatchU (G : DomainSep.KeyedInput → Digest) :
    preambleView (honestBytesBatchU P G key sys T bw grind).preamble = witnessPreamble bw :=
  preambleView_honestPreamble starkModel sys (Merkle.root (baseHasherOf .v6Batch G)) bw
    (fun h => honestShardPolys starkModel sys T (bw.shardAt h))

theorem batchClaims_witnessPreamble :
    (witnessPreamble (D := Digest) bw).headers.foldl (fun acc h => acc ++ h.claims) #[] =
      witnessClaims bw := by
  simp only [witnessPreamble, witnessClaims, Array.foldl_map]
  rfl

/-- **The claims of the honest proof under pinning are those of the witness**, under every
oracle. -/
theorem batchClaims_honestBytesBatch (G : DomainSep.KeyedInput → Digest) :
    batchClaims (honestBytesBatch P G key sys T bw grind).batch = witnessClaims bw := by
  rw [batchClaims_eq_view, preambleView_honestBytesBatch, batchClaims_witnessPreamble]

/-- **The claims of the honest proof without pinning are those of the witness**, under every
oracle. -/
theorem batchClaims_honestBytesBatchU (G : DomainSep.KeyedInput → Digest) :
    batchClaims (honestBytesBatchU P G key sys T bw grind) = witnessClaims bw := by
  rw [batchClaims_eq_view, preambleView_honestBytesBatchU, batchClaims_witnessPreamble]

end Bytes

/-! ## The statement and the claims on the wire -/

/-- The claims fit the wire format, as a runnable check. -/
def claimsWireOkB (cs : Array (Array Goldilocks)) : Bool :=
  decide (cs.size < wireCap) && cs.all fun c => decide (c.size < wireCap)

theorem claimsWireOk_of_claimsWireOkB {cs : Array (Array Goldilocks)}
    (h : claimsWireOkB cs = true) : ClaimsWireOk cs := by
  simp only [claimsWireOkB, Bool.and_eq_true, decide_eq_true_eq,
    Array.all_eq_true_iff_forall_mem] at h
  exact h

section Statement

variable (P : Profile) (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
  (bw : BatchWitness Goldilocks) (grind : ChallengerState → ℕ → Goldilocks)
  (G : DomainSep.KeyedInput → Digest)

theorem statementAdmitted_honest
    (h : P.statementAdmitted sys (witnessClaims bw) bw.messages = true) :
    P.statementAdmitted sys (batchClaims (honestBytesBatch P G key sys T bw grind).batch)
      bw.messages = true := by
  rw [batchClaims_honestBytesBatch]
  exact h

theorem statementAdmitted_honestU
    (h : P.statementAdmitted sys (witnessClaims bw) bw.messages = true) :
    P.statementAdmitted sys (batchClaims (honestBytesBatchU P G key sys T bw grind))
      bw.messages = true := by
  rw [batchClaims_honestBytesBatchU]
  exact h

theorem claimsWireOk_honest (h : claimsWireOkB (witnessClaims bw) = true) :
    ClaimsWireOk (batchClaims (honestBytesBatch P G key sys T bw grind).batch) := by
  rw [batchClaims_honestBytesBatch]
  exact claimsWireOk_of_claimsWireOkB h

theorem claimsWireOk_honestU (h : claimsWireOkB (witnessClaims bw) = true) :
    ClaimsWireOk (batchClaims (honestBytesBatchU P G key sys T bw grind)) := by
  rw [batchClaims_honestBytesBatchU]
  exact claimsWireOk_of_claimsWireOkB h

end Statement

/-! ## The grinding witnesses -/

section Pow

variable {σ : Type}

theorem mem_witnesses_run (params : FriParams) (chal : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (grind : σ → ℕ → Goldilocks) (commitOf : Array GoldilocksExt3 → ℕ → Digest) (s : σ) :
    ∀ (n : ℕ), ∀ x ∈ (HonestTensor.run params chal grind commitOf s n).witnesses,
      ∃ t, x = grind t params.commitPowBits
  | 0, x, hx => by simp [HonestTensor.run] at hx
  | n + 1, x, hx => by
    simp only [HonestTensor.run, HonestTensor.step, Array.mem_push] at hx
    rcases hx with hx | rfl
    · exact mem_witnesses_run params chal grind commitOf s n x hx
    · exact ⟨_, rfl⟩

/-- **The grinding witnesses of the honest opening proof at difficulty zero are `0`** when the
witness search returns `0` at difficulty zero. -/
theorem tensorPcsProve_pow (multiArity : Bool) {inputMmcs : Mmcs Goldilocks Digest}
    {friMmcs : Mmcs GoldilocksExt3 Digest} (inH : HonestMmcs inputMmcs) (friH : HonestMmcs friMmcs)
    (chal : Challenger σ Goldilocks GoldilocksExt3 Digest) (grind : σ → ℕ → Goldilocks)
    (hg : ∀ s, grind s 0 = 0) (s : σ) (params : FriParams) (w : Committed Goldilocks Fp3Model)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    (params.commitPowBits = 0 → ∀ x ∈ (tensorPcsProve starkModel multiArity inH friH chal grind
        s params w claims).commitPowWitnesses, x = 0) ∧
      (params.queryPowBits = 0 → (tensorPcsProve starkModel multiArity inH friH chal grind
        s params w claims).queryPowWitness = 0) := by
  unfold tensorPcsProve
  split_ifs with hlog hm
  · refine ⟨fun h0 x hx => ?_, fun h0 => ?_⟩
    · obtain ⟨t, rfl⟩ := mem_witnesses_run _ _ _ _ _ _ x hx
      rw [h0, hg]
    · simp only [honestProofTensorMulti, honestProofTensorWithSchedule,
        HonestTensor.queryWitnessM, h0, hg]
  · refine ⟨fun h0 x hx => ?_, fun h0 => ?_⟩
    · obtain ⟨t, rfl⟩ := mem_witnesses_run _ _ _ _ _ _ x hx
      rw [h0, hg]
    · simp only [honestProofTensor, HonestTensor.queryWitnessT, h0, hg]
  · exact ⟨fun _ x hx => by simp at hx, fun _ => rfl⟩

theorem powWitnessesCanonical_of {P : Profile} {b : Batch}
    (h : ∀ p ∈ b.proofs,
      (P.fri.commitPowBits = 0 → ∀ x ∈ p.openingProof.commitPowWitnesses, x = 0) ∧
      (P.fri.queryPowBits = 0 → p.openingProof.queryPowWitness = 0)) :
    P.powWitnessesCanonical b = true := by
  simp only [Profile.powWitnessesCanonical, Array.all_eq_true_iff_forall_mem]
  intro p hp
  obtain ⟨h1, h2⟩ := h p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    Array.all_eq_true_iff_forall_mem]
  refine ⟨?_, ?_⟩
  · by_cases hc : P.fri.commitPowBits = 0
    · exact Or.inr fun x hx => h1 hc x hx
    · exact Or.inl hc
  · by_cases hq : P.fri.queryPowBits = 0
    · exact Or.inr (h2 hq)
    · exact Or.inl hq

variable (P : Profile) (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
  (bw : BatchWitness Goldilocks) (grind : ChallengerState → ℕ → Goldilocks)
  (G : DomainSep.KeyedInput → Digest)

/-- **The grinding witnesses of the honest proof under pinning are canonical** when the witness
search returns `0` at difficulty zero, under every oracle. -/
theorem powWitnessesCanonical_honest (hfri : sys.fri = P.fri) (hg : ∀ s, grind s 0 = 0) :
    P.powWitnessesCanonical (honestBytesBatch P G key sys T bw grind).batch = true := by
  refine powWitnessesCanonical_of fun p hp => ?_
  simp only [honestBytesBatch, honestPinnedBatch] at hp
  obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hp
  rw [← hfri]
  exact tensorPcsProve_pow _ _ _ _ grind hg _ _ _ _

/-- **The grinding witnesses of the honest proof without pinning are canonical** when the witness
search returns `0` at difficulty zero, under every oracle. -/
theorem powWitnessesCanonical_honestU (hfri : sys.fri = P.fri) (hg : ∀ s, grind s 0 = 0) :
    P.powWitnessesCanonical (honestBytesBatchU P G key sys T bw grind) = true := by
  refine powWitnessesCanonical_of fun p hp => ?_
  simp only [honestBytesBatchU, honestBatch] at hp
  obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hp
  rw [← hfri]
  exact tensorPcsProve_pow _ _ _ _ grind hg _ _ _ _

end Pow

/-- **The search over a list of candidates returns `0` at difficulty zero** when its first
candidate and its default are `0`: on a valid state every witness passes at difficulty zero, on
an exhausted one none does. -/
theorem grindList_zero {σ F EF D : Type} [Zero F] (chal : Challenger σ F EF D) (cs : List F)
    (s : σ) : PowSearch.grindList chal (0 :: cs) 0 s 0 = 0 := by
  unfold PowSearch.grindList
  cases hok : chal.ok s
  · have hnone : cs.find? (fun _ => false) = none := List.find?_eq_none.mpr fun _ _ => by simp
    simp [Challenger.checkWitness, hok, hnone]
  · simp [Challenger.checkWitness, hok]

/-! ## The checks on the preamble -/

/-- **The profile's checks on the preamble that do not depend on the proof**, on the preamble of
the witness: the size bounds and, if the profile asks for it, every shard activates every circuit
with a fixed trace. -/
def witnessPreambleChecks (P : Profile) (sys : System Goldilocks Digest)
    (bw : BatchWitness Goldilocks) : Bool :=
  Admissible.preambleCoveredOk P.bounds (witnessPreamble (D := Digest) bw) &&
    (!P.rejectInactivePreprocessed || Admissible.fixedActiveOk sys (witnessPreamble (D := Digest) bw))

/-- `witnessPreambleChecks` and the row budgets of the profile, on the preamble of the witness. -/
def witnessPinnedPreambleChecks (P : Profile) (sys : System Goldilocks Digest)
    (bw : BatchWitness Goldilocks) : Bool :=
  witnessPreambleChecks P sys bw && Admissible.rowBudgetOk sys P.bounds (witnessPreamble (D := Digest) bw)

section Preamble

variable (P : Profile) (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
  (bw : BatchWitness Goldilocks) (grind : ChallengerState → ℕ → Goldilocks)
  (G : DomainSep.KeyedInput → Digest)

theorem preambleChecks_of {b : Batch} (hv : preambleView b.preamble = witnessPreamble bw)
    (h : witnessPreambleChecks P sys bw = true) (hpow : P.powWitnessesCanonical b = true) :
    P.preambleChecks sys b = true := by
  simp only [witnessPreambleChecks, Bool.and_eq_true] at h
  simp only [Profile.preambleChecks, Admissible.batchCoveredOk, hpow, Bool.and_true,
    Bool.and_eq_true]
  rw [← preambleCoveredOk_view, ← fixedActiveOk_view, hv]
  exact h

/-- **The profile's checks on the preamble of the honest proof under pinning**, from checks on the
witness and on the witness search alone. -/
theorem pinnedPreambleChecks_honest (hfri : sys.fri = P.fri)
    (h : witnessPinnedPreambleChecks P sys bw = true) (hg : ∀ s, grind s 0 = 0) :
    P.pinnedPreambleChecks sys (honestBytesBatch P G key sys T bw grind).batch = true := by
  simp only [witnessPinnedPreambleChecks, Bool.and_eq_true] at h
  simp only [Profile.pinnedPreambleChecks, Bool.and_eq_true]
  refine ⟨preambleChecks_of P sys bw (preambleView_honestBytesBatch P key sys T bw grind G) h.1
    (powWitnessesCanonical_honest P key sys T bw grind G hfri hg), ?_⟩
  rw [← rowBudgetOk_view, preambleView_honestBytesBatch]
  exact h.2

/-- **The profile's checks on the preamble of the honest proof without pinning**, from checks on
the witness, on the witness search and on the profile alone. -/
theorem preambleOk_honest (hfri : sys.fri = P.fri) (h : witnessPreambleChecks P sys bw = true)
    (hpin : P.stage1Pinning = false) (hg : ∀ s, grind s 0 = 0) :
    P.preambleOk sys (honestBytesBatchU P G key sys T bw grind) = true := by
  simp only [Profile.preambleOk, Bool.and_eq_true, hpin, Bool.not_false, and_true]
  exact preambleChecks_of P sys bw (preambleView_honestBytesBatchU P key sys T bw grind G) h
    (powWitnessesCanonical_honestU P key sys T bw grind G hfri hg)

end Preamble

/-! ## The end theorems with the checks -/

/-- **Completeness of the pinned byte-level verifier, end to end, with runnable checks**:
`verifyBytesPinned_complete_end` with the hypotheses on the honest bytes replaced by checks on the
profile, the system, the witness and the witness search, none of which reads an oracle. -/
theorem verifyBytesPinned_complete_end_checked (P : Profile)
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
    (hcount : shardCountOk bw = true)
    (hpre : witnessPinnedPreambleChecks P sys bw = true) (hg : ∀ s, grind s 0 = 0)
    (hadm : P.statementAdmitted sys (witnessClaims bw) bw.messages = true)
    (hwire : honestWireOk sys bw = true) (hcw : claimsWireOkB (witnessClaims bw) = true)
    (GM : DomainSep.KeyedInput → Digest) :
    prob (fun b _ => b = false) (honestRunC sys T key bw GM) [] ≤
        idealPinned sys T bw + collisionBound (runQueries bw.shards.size) ∧
      ∀ GT : DomainSep.KeyedInput → Digest, (honestRunC sys T key bw GM).run GT = true →
        sys.preprocessedCommit = (if fixedCircuits sys = [] then none
          else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T))) →
        HonestPowOk P (mix GM GT) key sys T bw grind →
        P.verifyBytesPinnedOf (mix GM GT) vkBytes (encodeClaims (witnessClaims bw))
          (encodeMessages bw.messages)
          (encodeBatchPinned (honestBytesBatch P (mix GM GT) key sys T bw grind)) = true := by
  obtain ⟨hprob, hend⟩ := verifyBytesPinned_complete_end P hk hs hfri hzk hpin T bw grind hfixed
    hrank hT htwo hplain hwidth hS hw hpcs hfit hzeros hbal hmw hcount GM
  refine ⟨hprob, fun GT hrun hcommit hpow => ?_⟩
  have h := hend GT hrun hcommit
    (pinnedPreambleChecks_honest P key sys T bw grind _ hfri hpre hg)
    (statementAdmitted_honest P key sys T bw grind _ hadm)
    (wireOk_honestBytesBatch P _ key T bw grind hwire)
    (claimsWireOk_honest P key sys T bw grind _ hcw) hpow
  rwa [batchClaims_honestBytesBatch] at h

/-- **Completeness of the byte-level verifier without pinning, end to end, with runnable
checks**: `verifyBytes_complete_end` with the hypotheses on the honest bytes replaced by checks on
the profile, the system, the witness and the witness search, none of which reads an oracle. -/
theorem verifyBytes_complete_end_checked (P : Profile)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hs : key.toSystem = some sys)
    (hfri : sys.fri = P.fri) (hzk : P.zk = false) (hpin : P.stage1Pinning = false)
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
    (hcount : shardCountOk bw = true)
    (hpre : witnessPreambleChecks P sys bw = true) (hg : ∀ s, grind s 0 = 0)
    (hadm : P.statementAdmitted sys (witnessClaims bw) bw.messages = true)
    (hwire : honestWireOk sys bw = true) (hcw : claimsWireOkB (witnessClaims bw) = true)
    (GM : DomainSep.KeyedInput → Digest) :
    prob (fun b _ => b = false) (honestRunUC sys T key bw GM) [] ≤
        idealUnpinned sys T bw + collisionBound (runQueries bw.shards.size) ∧
      ∀ GT : DomainSep.KeyedInput → Digest, (honestRunUC sys T key bw GM).run GT = true →
        sys.preprocessedCommit = (if fixedCircuits sys = [] then none
          else some (Merkle.root (baseHasherOf .v6Batch GM) (fixedMatsF starkModel sys T))) →
        HonestPowOkU P (mix GM GT) key sys T bw grind →
        P.verifyBytesOf (mix GM GT) vkBytes (encodeClaims (witnessClaims bw))
          (encodeMessages bw.messages)
          (encodeBatch (honestBytesBatchU P (mix GM GT) key sys T bw grind)) = true := by
  obtain ⟨hprob, hend⟩ := verifyBytes_complete_end P hk hs hfri hzk T bw grind hfixed
    hrank hT htwo hplain hwidth hS hw hpcs hfit hzeros hbal hmw hcount GM
  refine ⟨hprob, fun GT hrun hcommit hpow => ?_⟩
  have h := hend GT hrun hcommit
    (preambleOk_honest P key sys T bw grind _ hfri hpre hpin hg)
    (statementAdmitted_honestU P key sys T bw grind _ hadm)
    (wireOk_honestBytesBatchU P _ key T bw grind hwire)
    (claimsWireOk_honestU P key sys T bw grind _ hcw) hpow
  rwa [batchClaims_honestBytesBatchU] at h

end Cryptix.CertiFRI.P3.HonestChecks
