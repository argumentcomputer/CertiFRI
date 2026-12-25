import CryptixProofs.CertiFRI.Exec.Stark.BaseFieldZk
import CryptixProofs.CertiFRI.Exec.Stark.FixedFamilyZkSingle

/-!
# The hiding verifier for a key generated from fixed traces, with base-field traces

`soundness_fixedZk_sq` and `soundness_fixedZkSingle_sq` (`Exec/Stark/FixedFamilyZk.lean`,
`Exec/Stark/FixedFamilyZkSingle.lean`) conclude with `OneShardStatementHoldsFieldFixedZk`, which
keeps the degrees, fixed columns, zeros and balance of the tuple of the hiding ball but not its
membership in the ball. The ball is read through base-field rows, so every coordinate of the
tuple has base-field coefficients (`inShardBallZk_coeff_mem_base`): the theorems of this file are
those two with that conjunct added, `OneShardStatementHoldsFieldFixedBaseZk`, at the same bounds
and hypotheses.

## Main definitions

* `OneShardStatementHoldsFieldFixedBaseZk`: `OneShardStatementHoldsFieldFixedZk` with a tuple of
  base-field coefficients (`TupleBaseZk`).
* `OneShardStatementHoldsFieldLiftFixedBaseZk`, `OneShardStatementHoldsIntFixedBaseZk`: the
  statements of a generated key with the sender bound, and with integer balance, with base-field
  tuples.

## Main results

* `OneShardStatementHoldsFieldFixedBaseZk.lift`: for a preamble within the bounds, the statement
  with the sender bound; `OneShardStatementHoldsFieldLiftFixedBaseZk.toInt`: with the channel
  checks, integer balance.
* `soundness_fixedZkBase_sq`, `soundness_fixedZkSingleBase_sq`: the bounds of
  `soundness_fixedZk_sq` and `soundness_fixedZkSingle_sq` on the event that an accepted attempt
  within the bounds fails `OneShardStatementHoldsFieldFixedBaseZk`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

/-! ## The statements -/

section Statement

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] (M : StarkModel F EF K) (sys : System F D)
  (T : FixedTrace F)

/-- **The statement of a one-shard hiding batch for a key generated from the fixed traces `T`,
with lookup balance in the field and base-field tuples**: `OneShardStatementHoldsFieldFixedZk`
with every coordinate of the tuple of base-field coefficients. -/
def OneShardStatementHoldsFieldFixedBaseZk (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ (V : ShardTuple sys hdr.active w12 K) (β γ acc0 : K) (accs : Array K),
      (∀ i j, (V i j).degree < (2 ^ (hdr.logDegrees.getD i.val 0 + 1) + 1 : ℕ)) ∧
      (∀ i : Fin (activeIndices hdr.active).length,
        (sys.preprocessedIndices.getD (activeIndices hdr.active)[i] none).isSome →
        ∀ j : Fin (w12 (sys.circuits.getD (activeIndices hdr.active)[i] default)),
          (j : ℕ) < (sys.circuits.getD (activeIndices hdr.active)[i] default).preprocessedWidth →
            V i j = fixedInterp M T (activeIndices hdr.active)[i] j) ∧
      (∀ (i : Fin (activeIndices hdr.active).length) (r : ℕ),
        r < 2 ^ hdr.logDegrees.getD i.val 0 →
        ∀ z ∈ (sys.circuits.getD (activeIndices hdr.active)[i] default).graph.zeros,
          (sweep M.base.toModel
            (sys.circuits.getD (activeIndices hdr.active)[i] default).graph.nodes
            (pointRow (sys.circuits.getD (activeIndices hdr.active)[i] default)
              (2 ^ hdr.logDegrees.getD i.val 0) (M.gen (hdr.logDegrees.getD i.val 0))
              (colsOfTuple (sys.circuits.getD (activeIndices hdr.active)[i] default) 0 (V i))
              (shardPublics M β γ acc0 accs i.val)
              (M.gen (hdr.logDegrees.getD i.val 0) ^ r))).getD z 0 = 0) ∧
      Cryptix.CertiFRI.Stark.Model.Balanced (allTupleItems M sys pre hdr (projShard01 sys V)) ∧
      TupleBaseZk M sys V

/-- **The statement of a one-shard hiding batch for a key generated from `T`, with lookup balance
in the field, the sender bound and base-field tuples.** -/
def OneShardStatementHoldsFieldLiftFixedBaseZk (B : BatchBounds) (pre : BatchPreamble F D) :
    Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ V : ShardTuple sys hdr.active w12 K,
      FixedZk M sys T hdr V ∧ FieldWitnessZk M sys B pre hdr V ∧ TupleBaseZk M sys V

/-- **The statement of a one-shard hiding batch for a key generated from `T`, with integer lookup
balance and base-field tuples.** -/
def OneShardStatementHoldsIntFixedBaseZk (B : BatchBounds) (pre : BatchPreamble F D) : Prop :=
  ∃ hdr : ShardHeader F D, pre.headers = #[hdr] ∧
    ∃ V : ShardTuple sys hdr.active w12 K,
      FixedZk M sys T hdr V ∧ IntWitnessZk M sys B pre hdr V ∧ TupleBaseZk M sys V

end Statement

/-- Without the base-field tuples, the statement of the hiding verifier for a generated key. -/
theorem OneShardStatementHoldsFieldFixedBaseZk.toFixed {F EF D K : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    [DecidableEq D] [DecidableEq F] [DecidableEq EF] {M : StarkModel F EF K} {sys : System F D}
    {T : FixedTrace F} {pre : BatchPreamble F D}
    (h : OneShardStatementHoldsFieldFixedBaseZk M sys T pre) :
    OneShardStatementHoldsFieldFixedZk M sys T pre := by
  obtain ⟨hdr, hhdr, V, β, γ, acc0, accs, hdeg, hfix, hzero, hbal, -⟩ := h
  exact ⟨hdr, hhdr, V, β, γ, acc0, accs, hdeg, hfix, hzero, hbal⟩

/-- **For a preamble within the bounds, the statement of a generated key with base-field tuples
gives the statement with the sender bound**, with no check on the key. -/
theorem OneShardStatementHoldsFieldFixedBaseZk.lift {F EF D K : Type} [FieldOps F] [FieldOps EF]
    [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
    [DecidableEq F] [DecidableEq EF] {M : StarkModel F EF K} {sys : System F D}
    {T : FixedTrace F} {B : BatchBounds} {pre : BatchPreamble F D}
    (h : OneShardStatementHoldsFieldFixedBaseZk M sys T pre) (hpre : PreOk sys B.toBounds pre) :
    OneShardStatementHoldsFieldLiftFixedBaseZk M sys T B pre := by
  obtain ⟨hdr, hhdr, V, β, γ, acc0, accs, hdeg, hfix, hzero, hbal, hbase⟩ := h
  exact ⟨hdr, hhdr, V, hfix, ⟨hdeg, ⟨β, γ, acc0, accs, hzero⟩,
    senderBound_of_zerosZk hpre hhdr hzero, hbal⟩, hbase⟩

/-- **With the channel checks, the statement of a generated key with the sender bound and
base-field tuples gives integer balance**, for the same tuple. -/
theorem OneShardStatementHoldsFieldLiftFixedBaseZk.toInt {F EF D K : Type} [FieldOps F]
    [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
    {char : ℕ} [CharP K char] {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F}
    {B : BatchBounds} {pre : BatchPreamble F D}
    (h : OneShardStatementHoldsFieldLiftFixedBaseZk M sys T B pre)
    (hkey : oneShardBalanceKeyOk char B sys = true)
    (hstmt : statementOk sys (preambleClaims pre) pre.messages = true) :
    OneShardStatementHoldsIntFixedBaseZk M sys T B pre :=
  let ⟨hdr, hhdr, V, hfix, hw, hb⟩ := h
  ⟨hdr, hhdr, V, hfix, hw.toInt hhdr hkey hstmt, hb⟩

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## Soundness -/

section Sound

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (T : FixedTrace F) (σ : ℕ → ℕ → Vector K sw) (θ : ℝ) (B : Bounds)

/-- **Soundness of the one-shard hiding batch verifier for a key generated from fixed traces, with
base-field tuples.** The hypotheses and the bound of `soundness_fixedZk_sq`; the event is that
an accepted attempt within the bounds fails `OneShardStatementHoldsFieldFixedBaseZk`. -/
theorem soundness_fixedZkBase_sq [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedZk M (sys.withFixedCommit d) prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk M (sys.withFixedCommit d) prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M (sys.withFixedCommit d) prm hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk M sys B L (zetaBoundZkMasked sys) εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOkZk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          tensorFixedAcceptsZk s₀ M sys prm ι T σ f (attempt out.1) = true ∧
          BatchCoveredZk B (attempt out.1).2 ∧
          ¬ OneShardStatementHoldsFieldFixedBaseZk M sys T (attempt out.1).2.preamble)
      (batchExperimentFixedZk s₀ M sys prm ι hcap T σ B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
          fixedRootQueriesZk M sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hkeyed := keyedFamily_sdoomedZkFam (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys prm hcap sw θ B N
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogZkFam_le_sq M sys prm hcap sw θ B N s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hfixed hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentFixedZk s₀ M sys prm ι hcap T σ B hadv attempt)
      (queryBoundOn_batchExperimentFixedZk s₀ M sys prm ι hcap T σ B hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [tensorFixedAcceptsZk, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  -- The salted tree of the fixed traces is known to the log, with root `d`.
  have hknown₁ : TreeKnown l₁ r (fixedTreeZk M sys T σ) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedTreeZk M sys T σ) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := hrf.symm.trans hrootEq
  have hknown : TreeKnown l d (fixedTreeZk M sys' T σ) := hrd ▸ hknown₁.mono hcomp.prefix
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  -- The deterministic theorem of the member `d`.
  have hgood' : GoodLogSponge (sdoomedZkFam M sys prm hcap sw θ B N d) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  have hE := JEventsZk.goodOn_hidingZk (M := M) (sys := sys') (prm := prm) hfixed hθ0 hθ1 hgap hL
    hθρ
  have hR := residualOn_hidingZk (M := M) (sys := sys') (prm := prm) hplain h2
    (by show sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F); omega) θ
  have hN' : BoundsLE sys' B N :=
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
  have hnv := verifyBatchTensorMultiArityPrunedSpongeJ1Zk_good s₀ M sys' prm ι hcap θ B
    hheightOk hshards1 hN' hcast hE hR hgood' hf (unpruneZk s₀ M sys' prm ι hcap f) pa hcomp hacc
    hcov
  -- The batch has one header and one proof.
  obtain ⟨hsz, hall⟩ :=
    shardOkTensorMultiArityZk_of_batchAcceptsZk M sys' prm ι (f := spongeToFS s₀ f) hacc
  have hne : pa.preamble.headers.size ≠ 0 := by
    have h := hacc
    simp only [batchTensorMultiArityPrunedSpongeAcceptsZk, batchTensorMultiArityPrunedAcceptsZk,
      Stark.verifyBatchTensorMultiArityZk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact h.1.1
  have hsz1 : pa.preamble.headers.size = 1 := by
    have := hcov.shards
    omega
  have hsz' : pa.preamble.headers.size = pa.proofs.size := hsz
  obtain ⟨hdr, hhdr⟩ : ∃ hdr, pa.preamble.headers[0]? = some hdr :=
    ⟨_, Array.getElem?_eq_getElem (by omega)⟩
  obtain ⟨proof, hproof⟩ : ∃ proof, pa.proofs[0]? = some proof :=
    ⟨_, Array.getElem?_eq_getElem (show 0 < pa.proofs.size by omega)⟩
  have hhdr1 : pa.preamble.headers = #[hdr] := array_eq_singleton_of_size_one_zk hsz1 hhdr
  obtain ⟨hshape, hactive, -, hlogs, -⟩ := hall 0 hdr proof hhdr hproof
  have hss : SingleShardSoundJZk M sys' prm θ (tupleOkZk M sys' prm θ)
      (M.baseRows (unsaltCom sw (spongeCommittedRow l))) pa.preamble hdr proof
      (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).1
      (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).2 := by
    by_contra hns
    exact hnv ⟨hdr, proof, hhdr, hproof, trivial, hns⟩
  obtain ⟨V, hball, hok, hbal⟩ := hss
  -- The fixed coordinates of the tuple are the interpolants of `T`.
  have hmem : hdr ∈ pa.preamble.headers := Array.mem_of_getElem? hhdr
  have hok' : HeaderOk sys' B hdr :=
    headerOk_of_shapeOkZk sys' prm B hshape hactive hlogs (hcov.claims hdr hmem).1
      (hcov.claims hdr hmem).2
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (hidingShape sys' M.extData.d prm hdr.active hdr.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_hidingShape_le_of_headerOk (sys := sys') hheightOk hok' M.extData.d prm).trans
      htwo
  have hheights := heights_of_shapeOkZk hshape hactive hlogs
  refine hnot ⟨hdr, hhdr1, V,
    (viewOfProofZk M hdr proof (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).1
      (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).2).β,
    (viewOfProofZk M hdr proof (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).1
      (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).2).γ,
    M.ext.toModel (viewOfProofZk M hdr proof (batchLookupZk M sys' (spongeToFS s₀ f)
      pa.preamble).1 (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).2).acc0,
    (viewOfProofZk M hdr proof (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).1
      (batchLookupZk M sys' (spongeToFS s₀ f) pa.preamble).2).accs.map M.ext.toModel,
    hball.1, fun i hfix j hj => inShardBallZk_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      hheights htwoH hθ hball i hfix j hj,
    fun i r hr z hz => zeros_of_tupleOkZk hok i hr hz, hbal,
    fun i j n => inShardBallZk_coeff_mem_base hball htwoH hθ i j n⟩

/-- **Soundness of the hiding single-proof verifier for a key generated from fixed traces, with
base-field tuples.** The hypotheses and the bound of `soundness_fixedZkSingle_sq`; the event is
that an accepted attempt within the bounds fails `OneShardStatementHoldsFieldFixedBaseZk`. -/
theorem soundness_fixedZkSingleBase_sq [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedZk M (sys.withFixedCommit d) prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk M (sys.withFixedCommit d) prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M (sys.withFixedCommit d) prm hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk M sys B L (zetaBoundZkMasked sys) εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOkZk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          singleFixedAcceptsZk s₀ M sys prm ι T σ f (attempt out.1) = true ∧
          SingleCoveredZk B (attempt out.1).2 ∧
          ¬ OneShardStatementHoldsFieldFixedBaseZk M sys T (attempt out.1).2.preamble)
      (experimentFixedZkSingle s₀ M sys prm ι hcap T σ B adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
          fixedRootQueriesZk M sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hkeyed := keyedFamily_sdoomedZkFamS (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys prm hcap sw θ B
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogZkFamS_le_sq M sys prm hcap sw θ B s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hfixed hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_experimentFixedZkSingle s₀ M sys prm ι hcap T σ B hadv attempt)
      (queryBoundOn_experimentFixedZkSingle s₀ M sys prm ι hcap T σ B hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set sa := (attempt a).2 with hsa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [singleFixedAcceptsZk, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  -- The salted tree of the fixed traces is known to the log, with root `d`.
  have hknown₁ : TreeKnown l₁ r (fixedTreeZk M sys T σ) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedTreeZk M sys T σ) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := hrf.symm.trans hrootEq
  have hknown : TreeKnown l d (fixedTreeZk M sys' T σ) := hrd ▸ hknown₁.mono hcomp.prefix
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  -- The deterministic theorem of the member `d`.
  have hgood' : GoodLogSponge (sdoomedZkFamS M sys prm hcap sw θ B d) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  have hE := JEventsZk.goodOn_hidingZk (M := M) (sys := sys') (prm := prm) hfixed hθ0 hθ1 hgap hL
    hθρ
  have hR := residualOn_hidingZk (M := M) (sys := sys') (prm := prm) hplain h2
    (by show sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F); omega) θ
  have hN' : BoundsLE sys' B N :=
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
  have hnv := verifyTensorMultiArityPrunedSpongeJ1Zk_good s₀ M sys' prm ι hcap θ B hheightOk hN'
    hcast hE hR hgood' hf (unpruneZk s₀ M sys' prm ι hcap f) sa hcomp hacc hcov
  have hss : SingleShardSoundJZk M sys' prm θ (tupleOkZk M sys' prm θ)
      (M.baseRows (unsaltCom sw (spongeCommittedRow l))) sa.preamble (singleHeaderZk sa) sa.proof
      (singleLookupZk M sys' (spongeToFS s₀ f) sa).1
      (singleLookupZk M sys' (spongeToFS s₀ f) sa).2 := by
    by_contra hns
    exact hnv ⟨trivial, hns⟩
  obtain ⟨V, hball, hok, hbal⟩ := hss
  -- The fixed coordinates of the tuple are the interpolants of `T`.
  obtain ⟨hshape, -, -, -⟩ :=
    single_checks_of_acceptsZk M sys' prm ι (f := spongeToFS s₀ f) hacc
  have hok' : HeaderOk sys' B (singleHeaderZk sa) :=
    headerOk_of_shapeOkZk sys' prm B hshape (hdr := singleHeaderZk sa) rfl rfl hcov.claims
      hcov.claim_len
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (hidingShape sys' M.extData.d prm (singleHeaderZk sa).active
        (singleHeaderZk sa).logDegrees) ≤ TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_hidingShape_le_of_headerOk (sys := sys') hheightOk hok' M.extData.d prm).trans
      htwo
  have hheights := heights_of_shapeOkZk hshape (hdr := singleHeaderZk sa) rfl rfl
  refine hnot ⟨singleHeaderZk sa, rfl, V,
    (viewOfProofZk M (singleHeaderZk sa) sa.proof (singleLookupZk M sys' (spongeToFS s₀ f) sa).1
      (singleLookupZk M sys' (spongeToFS s₀ f) sa).2).β,
    (viewOfProofZk M (singleHeaderZk sa) sa.proof (singleLookupZk M sys' (spongeToFS s₀ f) sa).1
      (singleLookupZk M sys' (spongeToFS s₀ f) sa).2).γ,
    M.ext.toModel (viewOfProofZk M (singleHeaderZk sa) sa.proof
      (singleLookupZk M sys' (spongeToFS s₀ f) sa).1
      (singleLookupZk M sys' (spongeToFS s₀ f) sa).2).acc0,
    (viewOfProofZk M (singleHeaderZk sa) sa.proof (singleLookupZk M sys' (spongeToFS s₀ f) sa).1
      (singleLookupZk M sys' (spongeToFS s₀ f) sa).2).accs.map M.ext.toModel,
    hball.1, fun i hfix j hj => inShardBallZk_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      hheights htwoH hθ hball i hfix j hj,
    fun i r hr z hz => zeros_of_tupleOkZk hok i hr hz, hbal,
    fun i j n => inShardBallZk_coeff_mem_base hball htwoH hθ i j n⟩

end Sound

end Cryptix.CertiFRI.Exec.Stark
