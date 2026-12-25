import CryptixProofs.CertiFRI.Exec.Stark.OneShardFieldMulti
import CryptixProofs.CertiFRI.Exec.Stark.OneShardStatementBase
import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardBase

/-!
# The one-shard tensor verifiers with lookup balance in the field and base-field tuples

`soundness_tensorFixedField_sq` (`Exec/Stark/OneShardField.lean`) and
`soundness_tensorFixedMultiField_sq` (`Exec/Stark/OneShardFieldMulti.lean`) bound the event that
an accepted attempt fails `OneShardStatementHoldsField`. Their witness is a member `V` of the
shard ball under the base-field rows of the log; every coordinate of such a member has base-field
coefficients (`inShardBall_coeff_mem_base`) when the top height exists in the field and
`1 < θ · 2 ^ lb`, which the hypotheses of those theorems give. So the same bound holds on the
event that an accepted attempt fails `OneShardStatementHoldsFieldBase`.

## Main results

* `oneShardStatementHoldsFieldBase_of_witness`: a shard-wide witness with base-field coefficients
  gives the field statement of one shard with base-field tuples.
* `oneShardStatementHoldsFieldBase_of_shardSound`: a member of the shard ball under base-field
  rows satisfying the constraints and balance in the field, with fixed coordinates the
  interpolants of `T`, gives the field statement of one shard with base-field tuples.
* `soundness_tensorFixedFieldBase_sq`: the hypotheses and the bound of
  `soundness_tensorFixedField_sq`, on the event that an accepted attempt within the bounds fails
  `OneShardStatementHoldsFieldBase`.
* `soundness_tensorFixedMultiFieldBase_sq`: the same for the variable-arity verifier, with the
  hypotheses and the bound of `soundness_tensorFixedMultiField_sq`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## The base-field statement from a shard-wide witness -/

section Witness

variable {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **A shard-wide witness with base-field coefficients gives the field statement of one shard
with base-field tuples**: the hypotheses of `fieldWitness_oneShardTuple`, and every coordinate of
`V` has base-field coefficients. -/
theorem oneShardStatementHoldsFieldBase_of_witness {B : BatchBounds} {pre : BatchPreamble F D}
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
    (hbal : Balanced (allTupleItems M sys pre hdr (projShard01 sys V)))
    (hbaseV : ∀ i j n, (V i j).coeff n ∈ Set.range M.base.toModel) :
    OneShardStatementHoldsFieldBase M sys T B pre := by
  refine ⟨_, fieldWitness_oneShardTuple hpre hhdr hdeg hfixedV hok hbal, fun q hq j n => ?_⟩
  obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr hq
  rw [oneShardTuple_pair]
  exact hbaseV i j n

omit [DecidableEq F] [DecidableEq EF] in
/-- **A member of the shard ball under base-field rows gives the field statement of one shard
with base-field tuples.** The preamble has the single header `hdr`, within the bounds `B`; the
system checks `sys.HeightOk` and `sys.maxLogDegree + lb ≤ twoAdicity`, and `1 < θ · 2 ^ lb`.
`SingleShardSoundJ` gives a member of the Johnson ball of the shard satisfying the constraints
and balance in the field; if its fixed coordinates are the interpolants of `T`, the statement
holds with that member, whose coefficients are base-field (`inShardBall_coeff_mem_base`). -/
theorem oneShardStatementHoldsFieldBase_of_shardSound {θ : ℝ} {B : BatchBounds}
    {pre : BatchPreamble F D} {hdr : ShardHeader F D} (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup) (hpre : PreOk sys B.toBounds pre)
    (hhdr : pre.headers = #[hdr]) {com : Compiled.Committed K D} {stage2 quot : D}
    {β γ acc0 : K} {accs : Array K}
    (hS : SingleShardSoundJ M sys θ (M.baseRows com) pre hdr stage2 quot β γ acc0 accs)
    (hfixed : ∀ V : ShardTuple sys hdr.active w12 K,
      InShardBall M sys (M.baseRows com) hdr.active hdr.logDegrees hdr.stage1Commit stage2 quot θ
        w12 V →
      ∀ i : Fin (activeIndices hdr.active).length,
        (sys.preprocessedIndices.getD (activeIndices hdr.active)[i] none).isSome →
        ∀ j : Fin (w12 (sys.circuits.getD (activeIndices hdr.active)[i] default)),
          (j : ℕ) < (sys.circuits.getD (activeIndices hdr.active)[i] default).preprocessedWidth →
            V i j = fixedInterp M T (activeIndices hdr.active)[i] j) :
    OneShardStatementHoldsFieldBase M sys T B pre := by
  obtain ⟨V, hVball, hVok, hVbal⟩ := hS
  have hok : HeaderOk sys B.toBounds hdr := hpre.header hdr (by rw [hhdr]; simp)
  have htwoH : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d hdr.active hdr.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk (M := M) hheightOk hok).trans htwo
  exact oneShardStatementHoldsFieldBase_of_witness hpre hhdr (fun i j => hVball.1 i j)
    (hfixed V hVball) hVok hVbal (inShardBall_coeff_mem_base M hVball htwoH hθ)

end Witness

/-! ## Soundness for a generated key -/

section Fixed

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (B : BatchBounds)

/-- `soundness_tensorFixedFieldBase_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_tensorFixedFieldBase_sqWith {qlog : Stark.Circuit F → ℕ} [Fintype K] [Fintype D] [Nonempty D]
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
          tensorFixedAcceptsWith (qlog := qlog) s₀ M sys T f (attempt out.1) = true ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ OneShardStatementHoldsFieldBase M sys T B (attempt out.1).2.preamble)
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
  have hkeyed := keyedFamily_sdoomedTensorJ1LWith (qlog := qlog) (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys θ B.toBounds N
  refine (prob_mono_of_outcome ?_).trans
    ((prob_not_goodLogTensorJ1Fam_le_sqWith (qlog := qlog)) M sys θ B.toBounds N s₀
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
  simp only [tensorFixedAcceptsWith, Bool.and_eq_true, beq_iff_eq] at hacc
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
  have hgood' : GoodLogSponge (sdoomedTensorJ1FamWith (qlog := qlog) M sys θ B.toBounds N d) s₀
      (starkSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  obtain ⟨hdr, proof, hhdr1, hpre', hshape, hactive, hlogs, β, γ, acc0, accs, V, hVball, hVok,
      hVbal⟩ :=
    (exists_witness_of_acceptsWith (qlog := qlog)) s₀ M sys θ B.toBounds hplain h2 hfixed hheightOk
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
  exact hnot (oneShardStatementHoldsFieldBase_of_witness hpre hhdr1
    (fun i j => hVball.1 i j)
    (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      ((heights_of_shapeOkWith (qlog := qlog)) hshape hactive hlogs) htwoH hθ hVball i hfix j hj)
    hVok hVbal (inShardBall_coeff_mem_base (sys := sys') M hVball htwoH hθ))

/-- **Soundness of the one-shard tensor batch verifier for a key generated from fixed traces,
with lookup balance in the field and base-field tuples, charging the squeeze queries.** The
hypotheses and the bound of `soundness_tensorFixedField_sq`; the event is that the verifier
accepts an attempt `(d, a)`, `a` within the bounds `B`, whose statement with balance in the field
and base-field tuples does not hold (`OneShardStatementHoldsFieldBase`): every coordinate (fixed,
main and stage-2) of every tuple of the statement has base-field coefficients. -/
theorem soundness_tensorFixedFieldBase_sq [Fintype K] [Fintype D] [Nonempty D]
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
          ¬ OneShardStatementHoldsFieldBase M sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorFixed s₀ M sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_tensorFixedFieldBase_sqWith (qlog := Stark.quotientLog) (hplain := hplain) (h2 := h2) (hfixed := hfixed) (hheightOk := hheightOk) (htwo := htwo) (hshards1 := hshards1) (hN := hN) (hcast := hcast) (hlb := hlb) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hεpcs := hεpcs) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hpcs := hpcs) (hε := hε) (h0 := h0) (hT := hT) (hadv := hadv) (hadvS := hadvS) (attempt := attempt) (s₀ := s₀) (M := M) (sys := sys) (T := T) (θ := θ) (B := B)

end Fixed

section FixedMulti

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (hcap : 0 < sys.fri.maxLogArity) (B : BatchBounds)

/-- `soundness_tensorFixedMultiFieldBase_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_tensorFixedMultiFieldBase_sqWith {qlog : Stark.Circuit F → ℕ} [Fintype K] [Fintype D] [Nonempty D]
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
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri
            (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B.toBounds L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          tensorFixedMultiAcceptsWith (qlog := qlog) s₀ M sys T f (attempt out.1) = true ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ OneShardStatementHoldsFieldBase M sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ M sys T hcap B.toBounds adv attempt) [] ≤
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
  have hkeyed := keyedFamily_sdoomedTensorMultiJ1LWith (qlog := qlog) (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys hcap θ B.toBounds N
  refine (prob_mono_of_outcome ?_).trans
    ((prob_not_goodLogTensorMultiJ1Fam_le_sqWith (qlog := qlog)) M sys hcap θ B.toBounds N s₀
      (starkSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorMultiFixed s₀ M sys T hcap B.toBounds hadv attempt)
      (queryBoundOn_batchExperimentTensorMultiFixed s₀ M sys T hcap B.toBounds hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [tensorFixedMultiAcceptsWith, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hgood' : GoodLogSponge (sdoomedTensorMultiJ1FamWith (qlog := qlog) M sys hcap θ B.toBounds N d) s₀
      (starkSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  obtain ⟨hdr, proof, hhdr1, hpre', hshape, hactive, hlogs, β, γ, acc0, accs, V, hVball, hVok,
      hVbal⟩ :=
    (exists_witness_of_acceptsMultiWith (qlog := qlog)) s₀ M sys hcap θ B.toBounds hplain h2 hfixed hheightOk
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
  exact hnot (oneShardStatementHoldsFieldBase_of_witness hpre hhdr1
    (fun i j => hVball.1 i j)
    (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      ((heights_of_shapeOkWith (qlog := qlog)) hshape hactive hlogs) htwoH hθ hVball i hfix j hj)
    hVok hVbal (inShardBall_coeff_mem_base (sys := sys') M hVball htwoH hθ))

/-- **Soundness of the one-shard variable-arity tensor batch verifier for a key generated from
fixed traces, with lookup balance in the field and base-field tuples, charging the squeeze
queries.** The hypotheses and the bound of `soundness_tensorFixedMultiField_sq`; the event is that
the verifier accepts an attempt `(d, a)`, `a` within the bounds `B`, whose statement with balance
in the field and base-field tuples does not hold (`OneShardStatementHoldsFieldBase`). -/
theorem soundness_tensorFixedMultiFieldBase_sq [Fintype K] [Fintype D] [Nonempty D]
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
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri
            (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B.toBounds L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          tensorFixedMultiAccepts s₀ M sys T f (attempt out.1) = true ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ OneShardStatementHoldsFieldBase M sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorMultiFixed s₀ M sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_tensorFixedMultiFieldBase_sqWith (qlog := Stark.quotientLog) (hplain := hplain) (h2 := h2) (hfixed := hfixed) (hheightOk := hheightOk) (htwo := htwo) (hshards1 := hshards1) (hN := hN) (hcast := hcast) (hlb := hlb) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hεpcs := hεpcs) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hpcs := hpcs) (hε := hε) (h0 := h0) (hT := hT) (hadv := hadv) (hadvS := hadvS) (attempt := attempt) (s₀ := s₀) (M := M) (sys := sys) (T := T) (θ := θ) (hcap := hcap) (B := B)

end FixedMulti

end Cryptix.CertiFRI.Exec.Stark
