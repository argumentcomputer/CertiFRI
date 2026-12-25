import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedFixed

/-!
# Straight-line extraction for the pinned batch verifier with a generated key

`soundness_pinnedFixed_sq` (`Exec/Stark/SoundnessPinnedFixed.lean`) bounds the probability that
the pinned batch verifier accepts a batch whose statement does not hold
(`BatchStatementHolds`): it says that *some* tuple of polynomials per pair (shard, active
circuit) witnesses the statement. This file names one: a function of the final log of the
experiment and of the attempt, and bounds the probability that the verifier accepts while that
function's output is not a witness, by the same bound.

## The extractor

`extractPinnedFixed s₀ M sys T θ multiArity l a` reads:

* the log `l` (`Log (STAnsSponge …)`, the field-level oracle of the model): the final log of the
  experiment `batchExperimentPinnedFixed`, which holds the adversary's queries, the queries of key
  generation (the tree of the fixed traces) and those of the verification;
* the attempt `a = (d, proof)`: the digest `d` of the key and the pinned batch proof, which the
  verifier reads.

It does not rewind, and it reads no answer that is not in `l`. It proceeds in three steps.

1. **Challenges** (`extractChalsFixed`): the challenges `z₀`, `β`, `γ` of the run of the verifier
   on `a` against an oracle that agrees with `l` and accepts `a`, if there is one. In the
   experiment every such oracle has the answers of `l` at the queries the verifier made, so these
   are the challenges the verifier sampled; the theorems below do not use that, they only use
   that the oracle chosen agrees with `l` and accepts.
2. **Words**: the committed rows of `l` (`spongeCommittedRow l`), read under the commitments of
   the key (`d`), of the main traces (the headers) and of the lookup traces and the quotients (the
   proofs), as the codewords of the columns of every active circuit (`circWord`).
3. **Selection** (`pinnedSelect`): for every pair, a member of the Johnson ball of its circuit
   (`InBall`: at most `L` tuples of polynomials of degree at most `2 ^ k` agreeing jointly with
   the words on a fraction `θ` of the coset) whose `pre` and `main` coordinates take at `z₀` the
   values pinned in the proof (`PinOk`) and whose columns satisfy every constraint of the circuit
   on every row at `β`, `γ` and the accumulators of the proof (`¬ CircCFail`). Both filters are
   checks of a candidate against public data: a polynomial evaluation at `z₀`, and the
   constraints on the `2 ^ k` rows of the trace.

The candidates of a pair that pass the pin share their `pre` and `main` coordinates outside the
pinning failure (`PinFailBatch`, part of the bad event): these are the polynomials of the fixed
and main traces committed by the log, and the extracted ones are the only pinned members of the
stage-1 balls (`StageOneUnique`). Only their `stage2` coordinates (the lookup accumulators) may
differ between candidates; the constraint filter picks one.

## Results

* `PinnedCand`, `pinnedSelect`, `pinnedSelect_spec`: the candidates of a pair and the selection.
* `PinnedBatchFacts`, `pinnedBatchFacts_of_good`: what an accepted pinned batch gives in a good
  log, for every pair at once: every shard passes its checks, with no constraint failure of the
  pinned Johnson balls (`¬ ConstraintFailJW`), and the pinned lookup rounds `z₀`, `β`, `γ` did not
  fail (`PinnedDoomed`).
* `exists_pinnedCand`, `balanced_of_pinnedCand`, `eq_projTuple1_of_pinnedCand`: from these
  facts, every pair has a candidate; *every* choice of one candidate per pair has balanced lookup
  messages over the batch; and its stage-1 projections are the only pinned members of their
  balls.
* `StatementWitness`, `batchStatementHolds_iff`: the statement of `BatchStatementHolds` for a
  given family of tuples.
* `extractChalsFixed`, `extractPinnedFixed`, `extractPinnedFixed_congr`: the extractor, and that
  it depends on the log only through its committed rows and the oracles that agree with it.
* `knowledge_pinnedFixed_unique_sq`, `knowledge_pinnedFixed_sq`: **the probability that the
  verifier accepts while the extracted family is not a witness of the statement** (or, in the
  first, its stage-1 tuples are not the only pinned members of their balls) **is at most the bound
  of `soundness_pinnedFixed_sq`**.
* `batchStatementHolds_of_statementWitness`: a witness gives the statement, so the event of
  `soundness_pinnedFixed_sq` is contained in that of `knowledge_pinnedFixed_sq`.

## What is not provided

* The extractor is a mathematical function: the committed rows, the challenges and the selected
  tuple are classical choices. An algorithm would rerun the verifier against `l` for the
  challenges, reconstruct the committed words from the Merkle entries of `l` (in a log without
  collisions every committed row is the unique row some opening shows), list-decode each word
  tuple in the Johnson regime (a Guruswami–Sudan decoder returns the at most `L` candidates), and
  apply the two filters, all in time polynomial in the size of the log and the trace heights.
  Neither that algorithm nor its agreement with the definition is proved here.
* The quotient coordinates are not extracted: they are not part of the statement.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial
open Cryptix.CertiFRI.Exec.Transcript (answer)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D]

/-! ## Candidates and the selection -/

section Select

variable (M : StarkModel F EF K) (sys : System F D) (com : Compiled.Committed K D) (θ : ℝ)
  {IP CP : Type} (proofs : Array (Proof F EF D IP CP)) (pinned : Array (Array (Array EF)))
  (z0 β γ : EF)

/-- **A candidate for the pair `q = (h, hdr, (ci, pos))`**: a member of the Johnson ball of
circuit `ci` in shard `h` under the committed rows `com`, whose `pre` and `main` coordinates take
at `z0` the values pinned for the shard, and whose columns satisfy every constraint of the circuit
on every row at `β`, `γ`, the lookup sum of the shard's claims and the accumulators of its proof.
-/
def PinnedCand (q : ℕ × ShardHeader F D × (ℕ × ℕ))
    (v : Fin (w12 (sys.circuits.getD q.2.2.1 default)) → K[X]) : Prop :=
  InBall M sys com q.2.1.active q.2.1.logDegrees q.2.1.stage1Commit (stage2Of proofs q.1)
      (quotOf proofs q.1) θ q.2.2 v ∧
    ¬ CircCFail M sys q.2.1.logDegrees (M.ext.toModel β) (M.ext.toModel γ)
      (lookupSum (M.ext.toModel β) (M.ext.toModel γ) (claimItems M q.2.1.claims))
      (accsOf M proofs q.1) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default)
        (qwOf M (sys.circuits.getD q.2.2.1 default)) v) ∧
    PinOk sys (M.ext.toModel z0) (pinVals M (pinned.getD q.1 #[])) q.2.2 (tupleAt v)

open Classical in
/-- **The selection**: for the active circuit `p` of the shard at position `h` of the preamble,
a candidate if there is one, and `0` otherwise. -/
noncomputable def pinnedSelect (pre : BatchPreamble F D) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X] :=
  fun h p => match pre.headers[h]? with
    | none => 0
    | some hdr =>
      if hc : ∃ v, PinnedCand M sys com θ proofs pinned z0 β γ (h, hdr, p) v then
        Classical.choose hc
      else 0

variable {M sys com θ proofs pinned z0 β γ}

/-- The selection is a candidate at every pair that has one. -/
theorem pinnedSelect_spec {pre : BatchPreamble F D} {q : ℕ × ShardHeader F D × (ℕ × ℕ)}
    (hq : q ∈ shardPairs pre) (hex : ∃ v, PinnedCand M sys com θ proofs pinned z0 β γ q v) :
    PinnedCand M sys com θ proofs pinned z0 β γ q
      (pinnedSelect M sys com θ proofs pinned z0 β γ pre q.1 q.2.2) := by
  obtain ⟨h, hdr, p⟩ := q
  have hh : pre.headers[h]? = some hdr := (mem_shardPairs_iff.mp hq).1
  have e : pinnedSelect M sys com θ proofs pinned z0 β γ pre h p = Classical.choose hex := by
    simp only [pinnedSelect, hh]
    exact dite_eq_left_of_eq_true (eq_true hex)
  rw [e]
  exact Classical.choose_spec hex

end Select

/-! ## The checks of a pinned batch, for every pair at once -/

section Glue

variable (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (com : Compiled.Committed K D)
  {IP CP : Type} (pre : BatchPreamble F D) (proofs : Array (Proof F EF D IP CP))
  (pinned : Array (Array (Array EF))) (z0 β γ : EF)

/-- **The checks of every shard**: the proof of every header passes the shape check and agrees
with it, the check of its public claims passes, its trace domains exist in the field, and no
active circuit fails its constraints for every tuple of its Johnson ball that takes the pinned
values at `z0` (`ConstraintFailJW` with `PinOk`). -/
def PinnedShardChecks : Prop :=
  ∀ (i : ℕ) (hdr : ShardHeader F D) (proof : Proof F EF D IP CP),
    pre.headers[i]? = some hdr → proofs[i]? = some proof →
    Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
      hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees ∧
      (claimsAccumulator β γ hdr.claims).1 = true ∧
      logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)
        ≤ TwoAdicOps.twoAdicity (F := F) ∧
      ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M (pinned.getD i #[])))
        θ com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
        proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
        (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
        (proof.intermediateAccumulators.map M.ext.toModel)

/-- **The facts of an accepted pinned batch in a good log**: as many proofs as headers, the
checks of every shard, the pinned lookup rounds `z0`, `β`, `γ` survived, and the verifier's checks
on the batch messages and on the sum of the residuals. -/
structure PinnedBatchFacts : Prop where
  size : pre.headers.size = proofs.size
  shards : PinnedShardChecks M sys θ com pre proofs pinned z0 β γ
  doomed : PinnedDoomed M sys com θ pre (batchPinVals M pinned)
    [M.ext.toModel z0, M.ext.toModel β, M.ext.toModel γ]
  msgs : (messagesAccumulator β γ
    (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true
  zero : (proofs.foldl (fun total proof => total + Stark.residual proof)
    (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0) = true

/-- `PinnedShardChecks`, with the shape check `shapeOkWith qlog`. -/
def PinnedShardChecksWith (qlog : Circuit F → ℕ) (M : StarkModel F EF K) (sys : System F D)
    (θ : ℝ) (com : Compiled.Committed K D) {IP CP : Type} (pre : BatchPreamble F D)
    (proofs : Array (Proof F EF D IP CP)) (pinned : Array (Array (Array EF))) (z0 β γ : EF) :
    Prop :=
  ∀ (i : ℕ) (hdr : ShardHeader F D) (proof : Proof F EF D IP CP),
    pre.headers[i]? = some hdr → proofs[i]? = some proof →
    Stark.shapeOkWith qlog sys proof = true ∧ hdr.active = proof.active ∧
      hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees ∧
      (claimsAccumulator β γ hdr.claims).1 = true ∧
      logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)
        ≤ TwoAdicOps.twoAdicity (F := F) ∧
      ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M (pinned.getD i #[])))
        θ com proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit
        proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
        (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
        (proof.intermediateAccumulators.map M.ext.toModel)

/-- `PinnedBatchFacts`, with the shard checks of the shape check `shapeOkWith qlog`. -/
structure PinnedBatchFactsWith (qlog : Circuit F → ℕ) (M : StarkModel F EF K) (sys : System F D)
    (θ : ℝ) (com : Compiled.Committed K D) {IP CP : Type} (pre : BatchPreamble F D)
    (proofs : Array (Proof F EF D IP CP)) (pinned : Array (Array (Array EF))) (z0 β γ : EF) :
    Prop where
  size : pre.headers.size = proofs.size
  shards : PinnedShardChecksWith qlog M sys θ com pre proofs pinned z0 β γ
  doomed : PinnedDoomed M sys com θ pre (batchPinVals M pinned)
    [M.ext.toModel z0, M.ext.toModel β, M.ext.toModel γ]
  msgs : (messagesAccumulator β γ
    (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true
  zero : (proofs.foldl (fun total proof => total + Stark.residual proof)
    (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0) = true

omit [Inhabited D] in
/-- `PinnedBatchFacts` as `PinnedBatchFactsWith quotientLog`. -/
theorem PinnedBatchFacts.toWith {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    {com : Compiled.Committed K D} {IP CP : Type} {pre : BatchPreamble F D}
    {proofs : Array (Proof F EF D IP CP)} {pinned : Array (Array (Array EF))} {z0 β γ : EF}
    (h : PinnedBatchFacts M sys θ com pre proofs pinned z0 β γ) :
    PinnedBatchFactsWith quotientLog M sys θ com pre proofs pinned z0 β γ :=
  ⟨h.size, h.shards, h.doomed, h.msgs, h.zero⟩

omit [Inhabited D] in
/-- `PinnedBatchFactsWith quotientLog` as `PinnedBatchFacts`. -/
theorem PinnedBatchFacts.ofWith {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    {com : Compiled.Committed K D} {IP CP : Type} {pre : BatchPreamble F D}
    {proofs : Array (Proof F EF D IP CP)} {pinned : Array (Array (Array EF))} {z0 β γ : EF}
    (h : PinnedBatchFactsWith quotientLog M sys θ com pre proofs pinned z0 β γ) :
    PinnedBatchFacts M sys θ com pre proofs pinned z0 β γ :=
  ⟨h.size, h.shards, h.doomed, h.msgs, h.zero⟩

variable {M sys θ com pre proofs pinned z0 β γ}

omit [DecidableEq K] [Inhabited D] in
private theorem acc0_eq {β γ : EF} {hdr : ShardHeader F D}
    (hcl : (claimsAccumulator β γ hdr.claims).1 = true) :
    M.ext.toModel (claimsAccumulator β γ hdr.claims).2 =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ) (claimItems M hdr.claims) := by
  have hcm := (messagesAccumulator_model M β γ (hdr.claims.toList.map fun claim => (claim, 1))
    hcl).2
  rw [List.map_map] at hcm
  refine hcm.trans (congrArg _ (List.map_congr_left fun c _ => ?_))
  simp [M.base.map_one]

/-- `exists_pinnedCand`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem exists_pinnedCandWith {qlog : Circuit F → ℕ}
    (hsz : pre.headers.size = proofs.size)
    (hshard : PinnedShardChecksWith qlog M sys θ com pre proofs pinned z0 β γ) :
    ∀ q ∈ shardPairs pre, ∃ v, PinnedCand M sys com θ proofs pinned z0 β γ q v := by
  intro q hq
  obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
  have hi : q.1 < proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1
  have hproof : proofs[q.1]? = some proofs[q.1] := Array.getElem?_eq_getElem hi
  obtain ⟨-, hactive, hstage1, hlogs, hcl, -, hfail⟩ := hshard _ _ _ hh hproof
  have hs2 : stage2Of proofs q.1 = proofs[q.1].stage2Commit := by simp [stage2Of, hproof]
  have hqu : quotOf proofs q.1 = proofs[q.1].quotientCommit := by simp [quotOf, hproof]
  have hac : accsOf M proofs q.1 = proofs[q.1].intermediateAccumulators.map M.ext.toModel := by
    simp [accsOf, hproof]
  unfold PinnedCand
  rw [hs2, hqu, hac, hactive, hstage1, hlogs, ← acc0_eq hcl]
  rw [hactive] at hp
  by_contra hno
  refine hfail ⟨q.2.2, hp, fun v hv hpin => ?_⟩
  by_contra hv'
  exact hno ⟨v, hv, hv', hpin⟩

/-- **Every pair has a candidate.** -/
theorem exists_pinnedCand (hsz : pre.headers.size = proofs.size)
    (hshard : PinnedShardChecks M sys θ com pre proofs pinned z0 β γ) :
    ∀ q ∈ shardPairs pre, ∃ v, PinnedCand M sys com θ proofs pinned z0 β γ q v :=
  exists_pinnedCandWith (qlog := Stark.quotientLog) (hsz := hsz) (hshard := hshard)

/-- The stage-1 projections of one candidate per pair take the pinned values. -/
theorem selPinned_of_pinnedCand
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (hw : ∀ q ∈ shardPairs pre, PinnedCand M sys com θ proofs pinned z0 β γ q (w q.1 q.2.2)) :
    SelPinned sys pre (M.ext.toModel z0) (batchPinVals M pinned)
      (fun h p => projTuple1 _ (w h p)) := by
  intro q hq i
  have h := (hw q hq).2.2 i.val i.isLt
  have hlt : i.val < w12 (sys.circuits.getD q.2.2.1 default) :=
    lt_of_lt_of_le i.isLt (w1_le_w12 _)
  simp only [tupleAt, hlt, dite_true] at h
  exact h

/-- `balanced_of_pinnedCand`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem balanced_of_pinnedCandWith {qlog : Circuit F → ℕ}
    (h2 : (2 : K) ≠ 0)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hfacts : PinnedBatchFactsWith qlog M sys θ com pre proofs pinned z0 β γ)
    (w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X])
    (hw : ∀ q ∈ shardPairs pre, PinnedCand M sys com θ proofs pinned z0 β γ q (w q.1 q.2.2)) :
    Balanced (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p)) := by
  have hsz := hfacts.size
  have hshard := hfacts.shards
  set β' := M.ext.toModel β
  set γ' := M.ext.toModel γ
  have hproofOf : ∀ i hdr, pre.headers[i]? = some hdr → ∃ proof, proofs[i]? = some proof :=
    fun i hdr hh => ⟨proofs[i]'(hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1),
      Array.getElem?_eq_getElem _⟩
  have hpin := selPinned_of_pinnedCand hw
  have hm := (messagesAccumulator_model M β γ _ hfacts.msgs).2.trans (congrArg _ List.map_map)
  have hz := ((M.ext.beq_iff _ _).mp hfacts.zero).trans M.ext.map_zero
  rw [← Array.foldl_toList, toModel_foldl_residual, hm] at hz
  have hres : (pre.headers.toList.zipIdx.map fun e =>
      (accsOf M proofs e.2).back?.getD (lookupSum β' γ' (claimItems M e.1.claims))) =
      proofs.toList.map fun proof => M.ext.toModel (Stark.residual proof) := by
    refine List.ext_getElem (by simp [hsz]) fun i h1 h2 => ?_
    have hi : i < pre.headers.size := by simpa using h1
    have hip : i < proofs.size := by simpa using h2
    obtain ⟨hshape, -⟩ := hshard i pre.headers[i] proofs[i] (Array.getElem?_eq_getElem hi)
      (Array.getElem?_eq_getElem hip)
    obtain ⟨-, hpos, hsize⟩ := sizes_of_shapeOkWith (qlog := qlog) hshape
    simp only [List.getElem_map, List.getElem_zipIdx, Array.getElem_toList, Nat.zero_add]
    rw [toModel_residual (M := M) (by omega) (lookupSum β' γ' (claimItems M pre.headers[i].claims))]
    simp [accsOf, Array.getElem?_eq_getElem hip]
  refine balanced_of_pinned_johnson h2 w (stage2Of proofs) (quotOf proofs) (accsOf M proofs)
    (fun q hq => (hw q hq).1) (fun q hq => (hw q hq).2.1) (fun q hq => ?_) (fun q hq => ?_)
    (fun e he => ?_) hpin hfacts.doomed (by rw [hres]; exact hz)
  · obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨hshape, hactive, -⟩ := hshard _ _ _ hh hproof
    rw [hactive] at hp
    exact hplain _ (getD_mem_circuitsJ (sizes_of_shapeOkWith (qlog := qlog) hshape).1.le hp)
  · obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨-, hactive, -, hlogs, -, htwo, -⟩ := hshard _ _ _ hh hproof
    rw [hactive] at hp
    rw [hlogs]
    exact le_trans (Nat.le_add_right _ _)
      ((height_le_logMaxHeight_of_mem (d := M.extData.d) hp).trans htwo)
  · have hh : pre.headers[e.2]? = some e.1 := by
      rw [← Array.getElem?_toList]; exact List.mem_zipIdx_iff_getElem?.mp he
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨hshape, hactive, -⟩ := hshard _ _ _ hh hproof
    rw [hactive, ← (sizes_of_shapeOkWith (qlog := qlog) hshape).2.2]
    simp [accsOf, hproof]

/-- **Every choice of one candidate per pair has balanced lookup messages over the batch.** -/
theorem balanced_of_pinnedCand (h2 : (2 : K) ≠ 0)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hfacts : PinnedBatchFacts M sys θ com pre proofs pinned z0 β γ)
    (w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X])
    (hw : ∀ q ∈ shardPairs pre, PinnedCand M sys com θ proofs pinned z0 β γ q (w q.1 q.2.2)) :
    Balanced (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p)) :=
  balanced_of_pinnedCandWith (qlog := Stark.quotientLog) (h2 := h2) (hplain := hplain)
    (hfacts := hfacts.toWith) (w := w) (hw := hw)

variable (M sys θ com) in
/-- **The stage-1 tuples of a family are the only pinned members of their balls**: for every
pair, every member of its stage-1 ball that takes the pinned values `y` at `z` is the stage-1
projection of the tuple of the family at that pair. -/
def StageOneUnique (pre : BatchPreamble F D) (z : K) (y : ℕ → ℕ × ℕ → ℕ → K)
    (w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]) : Prop :=
  ∀ q ∈ shardPairs pre, ∀ v : Fin (w1 (sys.circuits.getD q.2.2.1 default)) → K[X],
    InBall1 M sys com q.2.1.active q.2.1.logDegrees q.2.1.stage1Commit θ q.2.2 v →
    (∀ i, (v i).eval z = y q.1 q.2.2 i) → v = projTuple1 _ (w q.1 q.2.2)

/-- **The pinned stage-1 tuple of a pair is unique**: when `z0` pins every stage-1 ball of the
batch, the stage-1 projections of one candidate per pair are the only pinned members of their
balls. -/
theorem stageOneUnique_of_pinnedCand
    (hz : ¬ PinFailBatch M sys com θ pre (M.ext.toModel z0))
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (hw : ∀ q ∈ shardPairs pre, PinnedCand M sys com θ proofs pinned z0 β γ q (w q.1 q.2.2)) :
    StageOneUnique M sys θ com pre (M.ext.toModel z0) (batchPinVals M pinned) w := by
  intro q hq v hv hy
  have hpin := selPinned_of_pinnedCand hw
  by_contra hne
  exact hz ⟨q, hq, v, _, hv, inBall1_projTuple1 (hw q hq).1, hne,
    fun i => by rw [hy i, hpin q hq i]⟩

end Glue

/-! ## The facts of an accepted batch in a good log -/

section Good

variable [DecidableEq D] [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ}

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- `pinnedBatchFacts_of_good`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pinnedBatchFacts_of_goodWith {qlog : Circuit F → ℕ}
    (multiArity : Bool)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedPinnedLWith qlog M sys (batchVariant sys B N) θ B (pinPcs multiArity M sys θ)) s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : PAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompPinnedSponge s₀ M sys B multiArity
      (batchFirstMessage sys a.batch.preamble) (pinnedMessage a.pinned) a.pinned
        (a.batch.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchPinnedPrunedSpongeAcceptsWith qlog s₀ M sys multiArity f a = true)
    (hcov : BatchCoveredPinned sys B a) :
    PinnedBatchFactsWith qlog M sys θ (M.baseRows (spongeCommittedRow l)) a.batch.preamble
      a.batch.proofs a.pinned (pinnedChalsOf s₀ M sys f a).1 (pinnedChalsOf s₀ M sys f a).2.1
      (pinnedChalsOf s₀ M sys f a).2.2 := by
  set fFS := spongeToFS s₀ f
  set chal := uChallengerTensor fFS M.toFieldModel
  set pre := a.batch.preamble
  set m0 : RawMsg F EF D := batchFirstMessage sys pre
  set pm : RawMsg F EF D := pinnedMessage a.pinned
  have hacc' := hacc
  simp only [batchPinnedPrunedSpongeAcceptsWith, verifyBatchPinnedWith,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨⟨⟨hne, hszb⟩, hpinsOk⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc'
  have hsz : pre.headers.size = a.batch.proofs.size := beq_iff_eq.mp hszb
  have hproofOf : ∀ i hdr, pre.headers[i]? = some hdr → ∃ proof, a.batch.proofs[i]? = some proof :=
    fun i hdr hh => ⟨a.batch.proofs[i]'(hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1),
      Array.getElem?_eq_getElem _⟩
  -- The checks of each shard.
  have hshardOk : ∀ (i : ℕ) (hdr : ShardHeader F D)
      (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)), pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      shardOkPinnedWith qlog multiArity (prunedMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
        (prunedMmcs (friHasher M.toFieldModel (hasherOf fFS))) chal sys
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.2
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).1
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.1
        (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 i hdr
        (a.pinned.getD i #[]) proof = true := fun i hdr proof hh hp => by
    refine hall ((hdr, proof), i) ?_
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, hp⟩
  have hparts : ∀ (i : ℕ) (hdr : ShardHeader F D)
      (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)), pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      Stark.shapeOkWith qlog sys proof = true ∧ hdr.active = proof.active ∧
        hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees := by
    intro i hdr proof hh hp
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinnedWith, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
  have hpre : PreOk sys B pre := by
    refine ⟨hcov.covered.shards, fun h hh => ?_, hcov.covered.messages, hcov.covered.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    obtain ⟨proof, hproof⟩ := hproofOf k h hk
    obtain ⟨hshape', hactive', -, hlogs'⟩ := hparts k h proof hk hproof
    exact headerOk_of_shardOkSWith (qlog := qlog) sys B hshape' hactive' hlogs' (hcov.covered.claims h hh).1
      (hcov.covered.claims h hh).2
  have hdec := batchVariant_dec0 (EF := EF) M.base hN hcast hpre
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys pre
  have hm0 := digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.covered.shards
  -- The claimed values.
  have hpinsAll : pinsOk sys pre a.pinned = true := hpinsOk
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hne
  obtain ⟨proof0, hproof0⟩ := hproofOf 0 _ (Array.getElem?_eq_getElem h0)
  have hpm : pm ≠ [] := by
    obtain ⟨hshape0, hactive0, -⟩ := hparts 0 _ _ (Array.getElem?_eq_getElem h0) hproof0
    have hne0 : activeIndices proof0.active ≠ [] := by
      have h := hshape0
      simp only [Stark.shapeOkWith, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro hnil
      have := h.1.1.1.1.1.1.1.1.1.2
      rw [hnil] at this
      exact absurd this (by decide)
    have hact0 : proof0.active.size = sys.circuits.size := by
      have h := hshape0
      simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.1.1.1.1.2
    exact pinnedMessage_ne_nil hpinsAll (Array.getElem_mem h0) (hactive0 ▸ hact0)
      (hactive0 ▸ hne0) hmainW
  have hpmd : digestsIn pm = [] := digestsIn_pinnedMessage a.pinned
  have hpinsShard : ∀ i hdr, pre.headers[i]? = some hdr →
      shardPinsOk sys hdr.active (a.pinned.getD i #[]) = true := by
    intro i hdr hh
    have hp := hpinsAll
    simp only [pinsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
    obtain ⟨hpsz, hpall⟩ := hp
    have hi : i < pre.headers.size := (Array.getElem?_eq_some_iff.mp hh).1
    have hpi : a.pinned[i]? = some (a.pinned.getD i #[]) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    refine hpall (hdr, a.pinned.getD i #[]) (List.mem_iff_getElem?.mpr ⟨i, ?_⟩)
    rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
    exact ⟨hh, hpi⟩
  -- One shard.
  have hone : ∀ (i : ℕ) (hdr : ShardHeader F D)
      (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)), pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel (pinnedChalsOf s₀ M sys f a).1)
          (pinVals M (a.pinned.getD i #[]))) θ (M.baseRows (spongeCommittedRow l))
          proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2)
          (M.ext.toModel (claimsAccumulator (pinnedChalsOf s₀ M sys f a).2.1
            (pinnedChalsOf s₀ M sys f a).2.2 hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel) ∧
        logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)
          ≤ TwoAdicOps.twoAdicity (F := F) ∧
        PinnedTranscript
          (sdoomedPinnedLWith qlog M sys (batchVariant sys B N) θ B (pinPcs multiArity M sys θ))
          m0 pm l
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1)
          (M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2) := by
    intro i hdr proof hh hp
    have hi : i < B.shards :=
      lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hh).1 hcov.covered.shards
    have hk : (a.batch.proofs.toList.take B.shards)[i]? = some proof := by
      rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hp
    obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
      outcome_shardsCompPinnedSponge s₀ M sys B multiArity _ _ _ _ 0 hout i hk
    rw [Nat.zero_add] at hcomp
    set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) multiArity M sys
      (proof.withPaths #[] #[]) m0 pm [observeNat i] (a.pinned.getD i #[])
    set ms := fun j => next j (fsTranscriptA fFS next j)
    obtain ⟨hz, hβ, hγ, hs⟩ := pinnedChallenges_ufree M fFS m0 pm (ms := ms) rfl rfl hpm
      (by
        show [Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2)))] = _
        rw [tLastField_fsTranscriptA_S fFS next 1]; rfl)
    have hs' := hs.observe fFS M.toFieldModel (observeNat i)
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinnedWith, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hshape, hactive⟩, hstage1⟩, hlogs⟩, hcl, hcheck⟩ := h
    have hshardIdx : (batchVariant (EF := EF) sys B N).shard
        (.ext (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.1 :: ([observeNat i] ++ secondMessage proof)) = i :=
      batchVariant_shard M.base sys B hcast _ (hi.le.trans hN.shards) _
    have hpinsP : shardPinsOk sys proof.active (a.pinned.getD i #[]) = true := by
      rw [← hactive]; exact hpinsShard i hdr hh
    refine shard_goodPinnedSpongeWith (qlog := qlog) s₀ M sys θ B multiArity hcap (batchVariant sys B N) hfixed
      hheightOk hθρ hθ1 (fun _ _ h => h) (sdoomedPinnedL_nilWith (qlog := qlog)) hgood hf proof m0 pm [observeNat i]
      (a.pinned.getD i #[]) hm0 hpmd (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec hpre
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).1
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).2.1 _
      (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 (hdr := hdr)
      (by rw [hshardIdx]; exact hh)
      (by rw [hshardIdx, pinsOf_pinnedMessage hpinsAll]) hpinsP hactive hstage1 hlogs
      (by
        rw [hdigs, ← hstage1]
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hh), rfl⟩))
      (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
      hshape _ hz hβ hγ hs' rfl hcheck
  -- The pinned lookup state, from the chain of the first shard.
  obtain ⟨hdr0, hh0⟩ : ∃ hdr0, pre.headers[0]? = some hdr0 := ⟨_, Array.getElem?_eq_getElem h0⟩
  obtain ⟨-, -, msgs, chals, hPm, hml, hcl3, hraw0, hraw1, hcom0, hzf, hβf, hγf⟩ :=
    hone 0 hdr0 proof0 hh0 hproof0
  have htwoPairs : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) := by
    intro q hq
    obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨-, hactive, -, hlogs⟩ := hparts _ _ _ hh hproof
    obtain ⟨-, htwo, -⟩ := hone _ _ _ hh hproof
    rw [hactive] at hp
    rw [hlogs]
    exact (height_le_logMaxHeight_of_mem (d := M.extData.d) hp).trans htwo
  have hpd := hPm.1 pre (by rw [hraw0]; exact hdec) hpre hcov.rows htwoPairs
  rw [hraw1, pinsOf_pinnedMessage hpinsAll] at hpd
  have htake : (chals.take 3).map (·.field) =
      [tFieldAt chals 0, tFieldAt chals 1, tFieldAt chals 2] := by
    match chals, hcl3 with
    | c0 :: c1 :: c2 :: rest, _ => rfl
  rw [htake, hzf, hβf, hγf] at hpd
  have hd : PinnedDoomed M sys (M.baseRows (spongeCommittedRow l)) θ pre (batchPinVals M a.pinned)
      [M.ext.toModel (pinnedChalsOf s₀ M sys f a).1, M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.1,
        M.ext.toModel (pinnedChalsOf s₀ M sys f a).2.2] := by
    refine (pinnedDoomed_congr (fun hdr hh => ?_) (fun root hroot => ?_) _ _).mp hpd
    · refine baseRows_congr M ?_
      rw [hcom0]
      refine ite_eq_left ?_
      rw [hdigs]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hh, rfl⟩)
    · refine baseRows_congr M ?_
      rw [hcom0]
      refine ite_eq_left ?_
      rw [hdigs, hroot]
      exact List.mem_append_left _ List.mem_cons_self
  exact ⟨hsz, fun i hdr proof hh hp => by
      obtain ⟨hshape, hactive, hstage1, hlogs⟩ := hparts i hdr proof hh hp
      have h := hshardOk i hdr proof hh hp
      simp only [shardOkPinnedWith, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hres, htwo, -⟩ := hone i hdr proof hh hp
      exact ⟨hshape, hactive, hstage1, hlogs, h.2.1, htwo, hres⟩, hd, hmsgs, hzero⟩

/-- **The facts of an accepted pinned batch in a good log, deterministic (either arity).** For a
system whose circuits have a main column each: in a good log for the state function of the
pinned verifier, an accepted pinned batch within the bounds, whose experiment ran in the log, has
the facts `PinnedBatchFacts` under the committed rows of the log, at the challenges `z₀`, `β`,
`γ` of the run against `f`. -/
theorem pinnedBatchFacts_of_good (multiArity : Bool)
    (hcap : multiArity = true → 0 < sys.fri.maxLogArity)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedPinnedL M sys (batchVariant sys B N) θ B (pinPcs multiArity M sys θ)) s₀
      (pinnedSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : PAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompPinnedSponge s₀ M sys B multiArity
      (batchFirstMessage sys a.batch.preamble) (pinnedMessage a.pinned) a.pinned
        (a.batch.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchPinnedPrunedSpongeAccepts s₀ M sys multiArity f a = true)
    (hcov : BatchCoveredPinned sys B a) :
    PinnedBatchFacts M sys θ (M.baseRows (spongeCommittedRow l)) a.batch.preamble
      a.batch.proofs a.pinned (pinnedChalsOf s₀ M sys f a).1 (pinnedChalsOf s₀ M sys f a).2.1
      (pinnedChalsOf s₀ M sys f a).2.2 :=
  PinnedBatchFacts.ofWith <| pinnedBatchFacts_of_goodWith (qlog := Stark.quotientLog) (multiArity := multiArity) (hcap := hcap)
    (hfixed := hfixed) (hheightOk := hheightOk) (hN := hN) (hcast := hcast) (hmainW := hmainW)
    (hθρ := hθρ) (hθ1 := hθ1) (hgood := hgood) (hf := hf) (a := a) (hout := hout) (hacc := hacc)
    (hcov := hcov) ..

end Good

/-! ## The statement for a given family of tuples -/

section Witness

variable [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- **The family `w` witnesses the statement of a batch for a key generated from the fixed traces
`T`**: the conditions of `BatchStatementHolds` for the tuples `w h p`. -/
def StatementWitness (B : BatchBounds) (pre : BatchPreamble F D)
    (w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]) : Prop :=
  (∀ q ∈ shardPairs pre, ∀ i,
      (w q.1 q.2.2 i).natDegree ≤ 2 ^ q.2.1.logDegrees.getD q.2.2.2 0) ∧
    (∀ q ∈ shardPairs pre, (sys.preprocessedIndices.getD q.2.2.1 none).isSome →
      ∀ i : Fin (w12 (sys.circuits.getD q.2.2.1 default)),
        (i : ℕ) < (sys.circuits.getD q.2.2.1 default).preprocessedWidth →
          w q.1 q.2.2 i = fixedInterp M T q.2.2.1 i) ∧
    (∃ (β γ : K) (acc0 : ℕ × ShardHeader F D × (ℕ × ℕ) → K)
        (accs : ℕ × ShardHeader F D × (ℕ × ℕ) → Array K),
      ∀ q ∈ shardPairs pre, ¬ CircCFail M sys q.2.1.logDegrees β γ (acc0 q) (accs q) q.2.2
        (colsOfTuple (sys.circuits.getD q.2.2.1 default)
          (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))) ∧
    ∃ S R : List (ℤ × List K),
      S.map (fun it => ((it.1 : K), it.2)) =
        sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)) ∧
      (S.map fun it => it.1.natAbs).sum ≤ balanceWeight B sys ∧
      R.map Prod.snd = (receiversOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (w h p))).map Prod.snd ∧
      (∀ m, ((netBy id R m : ℤ) : K) = (((receiversOf (batchItemsJT M sys (keyRecv sys) pre
        fun h p => projTuple1 _ (w h p))).filter fun t => t.2 = m).map Prod.fst).sum) ∧
      ((S ++ R).map Prod.snd).Perm
        ((batchItemsJ M sys pre fun h p => projTuple1 _ (w h p)).map Prod.snd) ∧
      IntBalancedBy id (S ++ R) ∧ sentMsgs (S ++ R) = receivedMsgs (S ++ R)

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The statement of a batch holds exactly when some family witnesses it. -/
theorem batchStatementHolds_iff (B : BatchBounds) (pre : BatchPreamble F D) :
    BatchStatementHolds M sys T B pre ↔ ∃ w, StatementWitness M sys T B pre w :=
  Iff.rfl

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- A family that witnesses the statement of a batch makes it hold. -/
theorem batchStatementHolds_of_statementWitness {B : BatchBounds} {pre : BatchPreamble F D}
    {w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X]}
    (h : StatementWitness M sys T B pre w) : BatchStatementHolds M sys T B pre :=
  ⟨w, h⟩

end Witness

/-! ## The extractor -/

section Extractor

variable [DecidableEq D] [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ}
  (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (multiArity : Bool)

open Classical in
/-- **The challenges the extractor reads off the log**: the challenges `z₀`, `β`, `γ` of the run
of the pinned verifier on the attempt `a = (d, proof)` against an oracle that agrees with `l` and
accepts `a`, if there is one. -/
noncomputable def extractChalsFixed (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × PAttemptPruned F EF D) : Option (EF × EF × EF) :=
  if h : ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
      (∀ x y, l.dlookup x = some y → f x = y) ∧
        pinnedFixedAccepts s₀ M sys T multiArity f a = true then
    some (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) (Classical.choose h) a.2)
  else none

/-- **The extractor for the pinned batch verifier with a key generated from the fixed traces
`T`**: from the log `l` and the attempt `a = (d, proof)`, one tuple of polynomials per pair
(shard, active circuit), selected in the Johnson ball of the pair under the committed rows of `l`
by the values pinned in the proof at `z₀` and by the constraints at `β`, `γ`
(`pinnedSelect`), for the challenges read off the log (`extractChalsFixed`). -/
noncomputable def extractPinnedFixed (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × PAttemptPruned F EF D) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X] :=
  match extractChalsFixed s₀ M sys T multiArity l a with
  | none => fun _ _ _ => 0
  | some c => pinnedSelect M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) θ
      a.2.batch.proofs a.2.pinned c.1 c.2.1 c.2.2 a.2.batch.preamble

variable {s₀ M sys T θ multiArity}

theorem extractPinnedFixed_of_chals {l : Log (STAnsSponge F EF D K fslots slots width)}
    {a : D × PAttemptPruned F EF D} {c : EF × EF × EF}
    (h : extractChalsFixed s₀ M sys T multiArity l a = some c) :
    extractPinnedFixed s₀ M sys T θ multiArity l a =
      pinnedSelect M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) θ
        a.2.batch.proofs a.2.pinned c.1 c.2.1 c.2.2 a.2.batch.preamble := by
  unfold extractPinnedFixed
  rw [h]

/-- **The extractor depends on the log only through its committed rows and the oracles that
agree with it.** -/
theorem extractPinnedFixed_congr {l l' : Log (STAnsSponge F EF D K fslots slots width)}
    (hrows : spongeCommittedRow l = spongeCommittedRow l')
    (hagree : ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
      (∀ x y, l.dlookup x = some y → f x = y) ↔ (∀ x y, l'.dlookup x = some y → f x = y))
    (a : D × PAttemptPruned F EF D) :
    extractPinnedFixed s₀ M sys T θ multiArity l a =
      extractPinnedFixed s₀ M sys T θ multiArity l' a := by
  have hc : extractChalsFixed s₀ M sys T multiArity l a =
      extractChalsFixed s₀ M sys T multiArity l' a := by
    classical
    have hp : (fun f : ∀ x, STAnsSponge F EF D K fslots slots width x =>
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          pinnedFixedAccepts s₀ M sys T multiArity f a = true) =
        (fun f => (∀ x y, l'.dlookup x = some y → f x = y) ∧
          pinnedFixedAccepts s₀ M sys T multiArity f a = true) :=
      funext fun f => propext (and_congr_left' (hagree f))
    unfold extractChalsFixed
    exact congrArg (fun P : (∀ x, STAnsSponge F EF D K fslots slots width x) → Prop =>
      if h : ∃ f, P f then
        some (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) (Classical.choose h) a.2)
      else none) hp
  unfold extractPinnedFixed
  rw [hc, hrows]

/-- The challenges read off the log, when some oracle that agrees with it accepts: those of an
oracle that agrees with the log and accepts. -/
theorem extractChalsFixed_spec {l : Log (STAnsSponge F EF D K fslots slots width)}
    {a : D × PAttemptPruned F EF D}
    (h : ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
      (∀ x y, l.dlookup x = some y → f x = y) ∧
        pinnedFixedAccepts s₀ M sys T multiArity f a = true) :
    ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
      (∀ x y, l.dlookup x = some y → f x = y) ∧
        pinnedFixedAccepts s₀ M sys T multiArity f a = true ∧
        extractChalsFixed s₀ M sys T multiArity l a =
          some (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2) := by
  refine ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, ?_⟩
  unfold extractChalsFixed
  rw [dite_eq_left_of_eq_true (eq_true h)]

end Extractor

/-! ## Knowledge soundness -/

section Main

variable [DecidableEq D] [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ}
  (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (B : BatchBounds)

/-- **The extracted family is valid**: it witnesses the statement of the batch, and, for the
challenges `c` read off the log, its stage-1 tuples are the only members of their stage-1 balls
that take the pinned values at `z₀`. -/
def ExtractedValid (multiArity : Bool) (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × PAttemptPruned F EF D) : Prop :=
  StatementWitness M sys T B a.2.batch.preamble (extractPinnedFixed s₀ M sys T θ multiArity l a) ∧
    ∃ c, extractChalsFixed s₀ M sys T multiArity l a = some c ∧
      StageOneUnique M (sys.withFixedCommit a.1) θ (M.baseRows (spongeCommittedRow l))
        a.2.batch.preamble (M.ext.toModel c.1) (batchPinVals M a.2.pinned)
        (extractPinnedFixed s₀ M sys T θ multiArity l a)

/-- **Knowledge soundness of the pinned batch verifier for a key generated from fixed traces,
with uniqueness of the extracted stage-1 tuples, charging the squeeze queries.** Under the
hypotheses of `soundness_pinnedFixed_sq`, for an adversary with at most `Q` queries, at most `Qs`
of them squeeze queries, the probability that the verifier accepts an attempt `(d, a)`, `a` within
the bounds for `sys.withFixedCommit d` with claims and messages that pass `statementOk`, while the
family extracted from the final log and the attempt (`extractPinnedFixed`) is not valid
(`ExtractedValid`), is at most the bound of `soundness_pinnedFixed_sq`,
`(Qs + B.shards * shardQ) * εmax + 3 * (Q + B.shards * shardQ + fixedRootQueries) ^ 2 / (2 |D|)`.
-/
theorem knowledge_pinnedFixed_unique_sq [Fintype K] [Fintype D] [Nonempty D] {char : ℕ}
    [CharP K char] (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B.toBounds N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ d, PinnedPcsRbr multiArity M (sys.withFixedCommit d) θ εpcs)
    (hε : ∀ d i, roundErrP M (sys.withFixedCommit d) B.toBounds L εpcs i ≤ εmax)
    (h0 : 0 ≤ εmax) (hkey : balanceKeyOk char B sys = true) (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ M sys T multiArity f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
            (attempt out.1).2.batch.preamble.messages = true ∧
          ¬ ExtractedValid s₀ M sys T θ B multiArity l (attempt out.1))
      (batchExperimentPinnedFixed s₀ M sys T B.toBounds multiArity adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  set Pd : ∀ d, PinPcsState M (sys.withFixedCommit d) fslots slots width :=
    fun d => pinPcs multiArity M (sys.withFixedCommit d) θ with hPd
  have hkeyed := keyedFamily_sdoomedPinnedL (EF := EF) M sys θ B.toBounds N Pd
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := doomedAll (sdoomedPinnedFam M sys θ B.toBounds N Pd))
      (r := pinnedSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) h0
      (hstep_doomedAll hkeyed h0 fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedPinnedL (Pd := Pd d) hεpcs hθ0 hθ1 hgap hL hfslots
          (pinPcsStep hεpcs hfslots hslots hwidth hcommit hquery (hpcs d)) hlen m hd).mono_right
          (hε d msgs.length))
      (queryBound_batchExperimentPinnedFixed s₀ M sys T B.toBounds multiArity hadv attempt)
      (queryBoundOn_batchExperimentPinnedFixed s₀ M sys T B.toBounds multiArity hadvS attempt))
  intro out l hout hE hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨hex, hcov, hstmt, hnot⟩ := hE
  obtain ⟨f, hf, hacc, hch⟩ := extractChalsFixed_spec hex
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [pinnedFixedAccepts, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  -- The tree of the fixed traces is known to the log, with root `d`.
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hgood' : GoodLogSponge
      (sdoomedPinnedL M sys' (batchVariant sys' B.toBounds N) θ B.toBounds
        (pinPcs multiArity M sys' θ)) s₀
      (pinnedSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood _
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  -- The facts of the accepted batch, at the challenges the extractor reads.
  have hfacts := pinnedBatchFacts_of_good s₀ M sys' θ B.toBounds multiArity
    (hpcs _).hcap hfixed hheightOk
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hmainW hθρ hθ1
    hgood' hf pa hcomp hacc hcov
  set c := pinnedChalsOf s₀ M sys' f pa with hc
  have hcand := exists_pinnedCand hfacts.size hfacts.shards
  have hext := extractPinnedFixed_of_chals (θ := θ) hch
  set w := extractPinnedFixed s₀ M sys T θ multiArity l (attempt a) with hw
  have hwc : ∀ q ∈ shardPairs pa.batch.preamble,
      PinnedCand M sys' (M.baseRows (spongeCommittedRow l)) θ pa.batch.proofs pa.pinned
        c.1 c.2.1 c.2.2 q (w q.1 q.2.2) := by
    intro q hq
    rw [hext]
    exact pinnedSelect_spec hq (hcand q hq)
  have hbal := balanced_of_pinnedCand (sys := sys') h2 hplain hfacts w hwc
  refine hnot ⟨?_, c, hch, stageOneUnique_of_pinnedCand hfacts.doomed.1 hwc⟩
  have hpre' : PreOk sys' B.toBounds pa.batch.preamble := preOk_of_accepts hacc hcov
  have hpre : PreOk sys B.toBounds pa.batch.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  obtain ⟨S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩ :=
    intBalanced_batchItemsJ_of_checks (sys := sys) hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
      (fun q hq => (hwc q hq).2.1) hbal hkey hstmt
  refine ⟨fun q hq i => ?_, fun q hq hfix i hi => ?_,
    ⟨_, _, _, _, fun q hq => (hwc q hq).2.1⟩, S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩
  · exact natDegree_le_iff_degree_le.mpr
      (Order.le_of_lt_succ (by exact_mod_cast (hwc q hq).1.1 i))
  · obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
    exact inBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_accepts hacc hhdr) hθ hp hfix (hwc q hq).1 i hi

/-- **Knowledge soundness of the pinned batch verifier for a key generated from fixed traces,
charging the squeeze queries.** Under the hypotheses of `soundness_pinnedFixed_sq`, the
probability that the verifier accepts an attempt `(d, a)`, `a` within the bounds with claims and
messages that pass `statementOk`, while the family extracted from the final log and the attempt
(`extractPinnedFixed`) does not witness the statement (`StatementWitness`), is at most the bound of
`soundness_pinnedFixed_sq`. -/
theorem knowledge_pinnedFixed_sq [Fintype K] [Fintype D] [Nonempty D] {char : ℕ}
    [CharP K char] (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B.toBounds N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ d, PinnedPcsRbr multiArity M (sys.withFixedCommit d) θ εpcs)
    (hε : ∀ d i, roundErrP M (sys.withFixedCommit d) B.toBounds L εpcs i ≤ εmax)
    (h0 : 0 ≤ εmax) (hkey : balanceKeyOk char B sys = true) (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ M sys T multiArity f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
            (attempt out.1).2.batch.preamble.messages = true ∧
          ¬ StatementWitness M sys T B (attempt out.1).2.batch.preamble
            (extractPinnedFixed s₀ M sys T θ multiArity l (attempt out.1)))
      (batchExperimentPinnedFixed s₀ M sys T B.toBounds multiArity adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  (prob_mono (fun _ _ ⟨hacc, hcov, hstmt, hnot⟩ => ⟨hacc, hcov, hstmt, fun h => hnot h.1⟩) _ _).trans
    (knowledge_pinnedFixed_unique_sq s₀ M sys T θ B multiArity hplain h2 hmainW hfixed hheightOk
      hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0 hkey hT hadv
      hadvS attempt)

end Main

end Cryptix.CertiFRI.Exec.Stark
