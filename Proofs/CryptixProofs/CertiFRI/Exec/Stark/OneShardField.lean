import CryptixProofs.CertiFRI.Exec.Stark.OneShardFixed
import CryptixProofs.CertiFRI.Exec.Stark.StatementFieldTrim
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorSq

/-!
# The one-shard tensor verifier with lookup balance in the field

`soundness_tensorFixed_sq` (`Exec/Stark/OneShardFixed.lean`) concludes with
`OneShardStatementHolds`, whose lookup balance is over the integers; it needs the key check
`oneShardBalanceKeyOk` (the channel check `balanceKeyOk` at the bounds of one shard) and the
statement check `statementOk`. Keys whose circuits are grouped fail the channel check. This file
states the one-shard results with lookup balance in the field, as
`Exec/Stark/SoundnessPinnedFixedField.lean` does for the pinned verifier.

## The statements of one shard

Each is the batch statement of `Exec/Stark/StatementField.lean` or `Exec/Stark/StatementPlain.lean`
at the bounds of one shard (`oneShardBounds`: one shard, row budgets bounded by the key):

* `OneShardStatementHoldsField`: `BatchStatementHoldsField`;
* `OneShardStatementHoldsFieldPlain`: `BatchStatementHoldsFieldPlain`;
* `OneShardStatementHoldsPlain`: `BatchStatementHoldsPlain`.

The weight check of one shard is `oneShardBalanceKeyOk' p B sys`, `balanceKeyOk'` at the bounds of
one shard; with it and unit batch messages, `FieldWitness.tableBalanceFp` and
`FieldWitness.intBalancedTrim` give integer balance by fingerprint polynomial, i.e. of the
messages up to trailing zeros (`OneShardStatementHoldsField.tableBalanceFp`,
`OneShardStatementHoldsField.intBalancedTrim`).

## Main results

* `fieldWitness_oneShardTuple`: a shard-wide witness gives the field statement of one shard,
  with no check on the key.
* `soundness_tensorFixedField_sq`: the bound of `soundness_tensorFixed_sq` on the event that an
  accepted attempt within the bounds fails `OneShardStatementHoldsField`, without
  `oneShardBalanceKeyOk` and without `statementOk`.
* `soundness_verifyBatchTensorPrunedSpongeJ1_sq`: `soundness_verifyBatchTensorPrunedSpongeJ1` for a
  fixed system, charging the squeeze queries.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

/-! ## The statements of one shard -/

section Defs

variable {F D : Type} [FieldOps F]

/-- The weight check of balance for one shard, in characteristic `p`: `balanceKeyOk'` at the
bounds of one shard. -/
def oneShardBalanceKeyOk' (p : ℕ) (B : BatchBounds) (sys : System F D) : Bool :=
  balanceKeyOk' p (oneShardBounds sys B) sys

variable {EF K : Type} [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)

/-- **The statement of a batch of one shard with lookup balance in the field**: the field
statement `BatchStatementHoldsField` at the bounds of one shard. -/
def OneShardStatementHoldsField (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  BatchStatementHoldsField M sys T (oneShardBounds sys B) pre

/-- **The plain statement of a batch of one shard with lookup balance in the field**: every zero
vanishes on every row of the fixed and main columns, and the lookup messages are balanced in the
field; `BatchStatementHoldsFieldPlain` at the bounds of one shard. -/
def OneShardStatementHoldsFieldPlain (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  BatchStatementHoldsFieldPlain M sys T (oneShardBounds sys B) pre

/-- **The plain statement of a batch of one shard with integer balance**:
`BatchStatementHoldsPlain` at the bounds of one shard. -/
def OneShardStatementHoldsPlain (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  BatchStatementHoldsPlain M sys T (oneShardBounds sys B) pre

end Defs

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## Consequences of the field statement -/

section Consequences

variable {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The field statement of one shard with the channel checks is the integer statement.** -/
theorem OneShardStatementHoldsField.toInt {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D} (h : OneShardStatementHoldsField M sys T B pre)
    (hkey : oneShardBalanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    OneShardStatementHolds M sys T B pre :=
  BatchStatementHoldsField.toInt h hkey hstmt

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **Counting by fingerprint polynomial, one shard.** With the weight check of one shard and unit
batch messages, the witness of the field statement has senders with an integer lift of total
weight at most `balanceWeight (oneShardBounds sys B) sys`, and for every fingerprint polynomial
their net count cancels against the multiplicities of the receivers with that fingerprint. -/
theorem OneShardStatementHoldsField.tableBalanceFp {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D} (h : OneShardStatementHoldsField M sys T B pre)
    (hW : oneShardBalanceKeyOk' char B sys = true) (hu : messagesUnitOk pre.messages = true) :
    ∃ w, FieldWitness M sys T (oneShardBounds sys B) pre w ∧
      ∃ S : List (ℤ × List K),
        S.map (fun it => ((it.1 : K), it.2)) =
          sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)) ∧
        (S.map fun it => it.1.natAbs).sum ≤ balanceWeight (oneShardBounds sys B) sys ∧
        TableBalanceBy hornerPoly S
          (receiversOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p))) :=
  let ⟨w, hw⟩ := h
  ⟨w, hw, hw.tableBalanceFp hW hu⟩

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **Integer balance up to trailing zeros, one shard.** With the weight check of one shard and
unit batch messages, the trimmed messages sent and received by the witness of the field statement
are equal multisets over the integers (`FieldWitness.intBalancedTrim`). -/
theorem OneShardStatementHoldsField.intBalancedTrim {char : ℕ} [CharP K char] {B : BatchBounds}
    {pre : BatchPreamble F D} (h : OneShardStatementHoldsField M sys T B pre)
    (hW : oneShardBalanceKeyOk' char B sys = true) (hu : messagesUnitOk pre.messages = true) :
    ∃ w, FieldWitness M sys T (oneShardBounds sys B) pre w ∧
      ∃ S R : List (ℤ × List K),
        S.map (fun it => ((it.1 : K), it.2)) =
          sendersOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p)) ∧
        (S.map fun it => it.1.natAbs).sum ≤ balanceWeight (oneShardBounds sys B) sys ∧
        TableBalanceBy trimZeros S
          (receiversOf (batchItemsJT M sys (keyRecv sys) pre fun h p => projTuple1 _ (w h p))) ∧
        R.map Prod.snd = (receiversOf (batchItemsJT M sys (keyRecv sys) pre
          fun h p => projTuple1 _ (w h p))).map (fun t => trimZeros t.2) ∧
        (∀ m, ((netBy id R m : ℤ) : K) = (((receiversOf (batchItemsJT M sys (keyRecv sys) pre
          fun h p => projTuple1 _ (w h p))).filter fun t => trimZeros t.2 = m).map
            Prod.fst).sum) ∧
        IntBalancedBy id ((S.map fun it => (it.1, trimZeros it.2)) ++ R) ∧
        sentMsgs ((S.map fun it => (it.1, trimZeros it.2)) ++ R) =
          receivedMsgs ((S.map fun it => (it.1, trimZeros it.2)) ++ R) :=
  let ⟨w, hw⟩ := h
  ⟨w, hw, hw.intBalancedTrim hW hu⟩

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **For plain zeros, the field statement of one shard implies the plain field statement**, when
every active circuit has the height of its fixed trace. -/
theorem OneShardStatementHoldsField.plain {B : BatchBounds} {pre : BatchPreamble F D}
    (h : OneShardStatementHoldsField M sys T B pre)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight) :
    OneShardStatementHoldsFieldPlain M sys T B pre :=
  BatchStatementHoldsField.plain h hplainC hT hheights

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **For plain zeros, the statement of one shard implies the plain statement**, when every
active circuit has the height of its fixed trace. -/
theorem OneShardStatementHolds.plain {B : BatchBounds} {pre : BatchPreamble F D}
    (h : OneShardStatementHolds M sys T B pre)
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight) :
    OneShardStatementHoldsPlain M sys T B pre :=
  BatchStatementHolds.plain h hplainC hT hheights

end Consequences

/-! ## The field statement from a shard-wide witness -/

section Witness

variable {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **A shard-wide witness gives the field statement of one shard**, with no check on the key or
on the claims and messages. The preamble has the single header `hdr` and is within the bounds `B`;
`V` is one tuple per active circuit of `hdr`, of degree at most the trace height of its circuit,
whose fixed coordinates are the interpolants of `T`, on whose columns no constraint fails, and
whose `pre + main` projection has lookup messages balanced in the field. -/
theorem fieldWitness_oneShardTuple {B : BatchBounds} {pre : BatchPreamble F D}
    {hdr : ShardHeader F D} (hpre : PreOk sys B.toBounds pre)
    (hhdr : pre.headers = #[hdr]) {V : ShardTuple sys hdr.active w12 K}
    (hdeg : ∀ i j, (V i j).degree < (2 ^ hdr.logDegrees.getD i.val 0 + 1 : ℕ))
    (hfixedV : ∀ i : Fin (activeIndices hdr.active).length,
      (sys.preprocessedIndices.getD (activeIndices hdr.active)[i] none).isSome →
      ∀ j : Fin (w12 (sys.circuits.getD (activeIndices hdr.active)[i] default)),
        (j : ℕ) < (sys.circuits.getD (activeIndices hdr.active)[i] default).preprocessedWidth →
          V i j = fixedInterp M T (activeIndices hdr.active)[i] j)
    {β γ acc0 : K} {accs : Array K}
    (hok : ∀ i : Fin (activeIndices hdr.active).length,
      ¬ CircCFail M sys hdr.logDegrees β γ acc0 accs ((activeIndices hdr.active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices hdr.active)[i] default)
          (qwOf M (sys.circuits.getD (activeIndices hdr.active)[i] default)) (V i)))
    (hbal : Balanced (allTupleItems M sys pre hdr (projShard01 sys V))) :
    FieldWitness M sys T (oneShardBounds sys B) pre (oneShardTuple sys hdr V) := by
  set w := oneShardTuple sys hdr V with hw
  have hfail : ∀ q ∈ shardPairs pre, ¬ CircCFail M sys q.2.1.logDegrees β γ
      ((fun _ => acc0 : ℕ × ShardHeader F D × (ℕ × ℕ) → K) q)
      ((fun _ => accs : ℕ × ShardHeader F D × (ℕ × ℕ) → Array K) q) q.2.2
      (colsOfTuple (sys.circuits.getD q.2.2.1 default)
        (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2)) := by
    intro q hq
    obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr hq
    simp only [hw]
    rw [oneShardTuple_pair]
    exact hok i
  refine ⟨fun q hq j => ?_, fun q hq hfix j hj => ?_, ⟨_, _, _, _, hfail⟩,
    senderBound_of_not_circCFail (preOk_oneShardBounds hpre hhdr)
      (rowBudgetOk_oneShardBounds hpre hhdr) hfail,
    by rw [hw, batchItemsJ_oneShardTuple hhdr]; exact hbal⟩
  · obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr hq
    simp only [hw]
    rw [oneShardTuple_pair]
    exact natDegree_le_iff_degree_le.mpr (Order.le_of_lt_succ (by exact_mod_cast hdeg i j))
  · obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr hq
    simp only [hw]
    rw [oneShardTuple_pair]
    exact hfixedV i hfix j hj

end Witness

/-! ## Soundness for a generated key -/

section Fixed

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (B : BatchBounds)

/-- **Soundness of the one-shard tensor batch verifier for a key generated from fixed traces,
with lookup balance in the field, charging the squeeze queries.** The hypotheses of
`soundness_tensorFixed_sq` without the key check of integer balance; the event is that the
verifier accepts an attempt `(d, a)`, `a` within the bounds `B`, whose statement with balance in
the field does not hold (`OneShardStatementHoldsField`). Same bound. -/
theorem soundness_tensorFixedField_sq [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B.toBounds N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M (sys.withFixedCommit d)))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M (sys.withFixedCommit d) hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B.toBounds L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          tensorFixedAccepts s₀ M sys T f (attempt out.1) = true ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ OneShardStatementHoldsField M sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorFixed s₀ M sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hkeyed := keyedFamily_sdoomedTensorJ1L (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys θ B.toBounds N
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorJ1Fam_le_sq M sys θ B.toBounds N s₀
      (starkSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorFixed s₀ M sys T B.toBounds hadv attempt)
      (queryBoundOn_batchExperimentTensorFixed s₀ M sys T B.toBounds hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [tensorFixedAccepts, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  -- The tree of the fixed traces is known to the log, with root `d`.
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  -- The witness of the deterministic theorem.
  have hgood' : GoodLogSponge (sdoomedTensorJ1Fam M sys θ B.toBounds N d) s₀
      (starkSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  obtain ⟨hdr, proof, hhdr1, hpre', hshape, hactive, hlogs, β, γ, acc0, accs, V, hVball, hVok,
      hVbal⟩ :=
    exists_witness_of_accepts s₀ M sys θ B.toBounds hplain h2 hfixed hheightOk
      ((Nat.le_add_right _ _).trans htwo) hshards1 hN hcast hlb hθρ hgood' hf pa hcomp hacc hcov
  have hmem : hdr ∈ pa.preamble.headers := by
    rw [hhdr1]
    simp
  have hok' : HeaderOk sys' B.toBounds hdr := hpre'.header hdr hmem
  have hpre : PreOk sys B.toBounds pa.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (starkShape sys' M.extData.d hdr.active hdr.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk (M := M) (sys := sys') hheightOk hok').trans htwo
  exact hnot ⟨_, fieldWitness_oneShardTuple hpre hhdr1
    (fun i j => hVball.1 i j)
    (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_shapeOk hshape hactive hlogs) htwoH hθ hVball i hfix j hj)
    hVok hVbal⟩

end Fixed

/-! ## Soundness for a fixed system -/

section FixedSystem

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- **`soundness_verifyBatchTensorPrunedSpongeJ1`, charging the squeeze queries.** For an
adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability that
the one-shard tensor batch verifier accepts a batch within the bounds for which no tuple of the
Johnson ball satisfies both the constraints and balance in the field is at most
`(Qs + B.shards * shardQ) * εmax + 3 * (Q + B.shards * shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ1_sq [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := sdoomedTensorJ1L M sys (batchVariant sys B N) θ B)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) h0
      (fun msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorJ1L hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit
          hquery hwidth hpcs hlen m hd).mono_right (hε msgs.length))
      (queryBound_batchExperimentTensorStarkPrunedSponge s₀ M sys B hadv attempt)
      (queryBoundOn_batchExperimentTensorStarkPrunedSponge s₀ M sys B IsSqueezeQ hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyBatchTensorPrunedSpongeJ1_good s₀ M sys θ B hplain h2 hfixed hheightOk
    ((Nat.le_add_right _ _).trans htwo) hshards1 hN hcast hlb hθρ hgood hf (attempt a) hcomp hacc
    hcov hviol

end FixedSystem

end Cryptix.CertiFRI.Exec.Stark
