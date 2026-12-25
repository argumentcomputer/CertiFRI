import CryptixProofs.CertiFRI.Exec.Stark.SingleMulti
import CryptixProofs.CertiFRI.Exec.Stark.OneShardFieldBase

/-!
# The variable-arity single-proof verifier with lookup balance in the field and base-field tuples

`soundness_singleTensorFixedMultiField_sq` (`Exec/Stark/SingleMulti.lean`) bounds the event that
an accepted single proof for a key generated from fixed traces fails
`OneShardStatementHoldsField`. Its witness is a member of the Johnson ball of the proof under the
base-field rows of the log; every coordinate of such a member has base-field coefficients
(`inShardBall_coeff_mem_base`) when the top height exists in the field and `1 < θ · 2 ^ lb`, which
the hypotheses give. So the same bound holds on the event that an accepted single proof fails
`OneShardStatementHoldsFieldBase`. The single-proof counterpart of
`soundness_tensorFixedMultiFieldBase_sq` (`Exec/Stark/OneShardFieldBase.lean`).

## Main results

* `soundness_singleTensorFixedMultiFieldBase_sq`: the hypotheses and the bound of
  `soundness_singleTensorFixedMultiField_sq`, on the event that an accepted attempt within the
  bounds fails `OneShardStatementHoldsFieldBase`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (hcap : 0 < sys.fri.maxLogArity) (B : BatchBounds)

/-- `soundness_singleTensorFixedMultiFieldBase_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_singleTensorFixedMultiFieldBase_sqWith {qlog : Stark.Circuit F → ℕ} [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B.toBounds N)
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
    (attempt : A → D × SAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          singleTensorFixedMultiAcceptsWith (qlog := qlog) s₀ M sys T f (attempt out.1) = true ∧
          CoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ OneShardStatementHoldsFieldBase M sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ M sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) +
          fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hkeyed := keyedFamily_sdoomedTensorMultiJ1FamSWith (qlog := qlog) (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys hcap θ B.toBounds
  refine (prob_mono_of_outcome ?_).trans
    ((prob_not_goodLogTensorMultiJ1FamS_le_sqWith (qlog := qlog)) M sys hcap θ B.toBounds s₀
      (starkSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_experimentTensorMultiFixedSingle s₀ M sys T hcap B.toBounds hadv attempt)
      (queryBoundOn_experimentTensorMultiFixedSingle s₀ M sys T hcap B.toBounds hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set sa := (attempt a).2 with hsa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [singleTensorFixedMultiAcceptsWith, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hgood' : GoodLogSponge (sdoomedTensorMultiJ1FamSWith (qlog := qlog) M sys hcap θ B.toBounds d) s₀
      (starkSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  obtain ⟨hpre', hshape, β, γ, acc0, accs, V, hVball, hVok, hVbal⟩ :=
    (exists_witness_of_acceptsMultiSingleWith (qlog := qlog)) s₀ M sys hcap θ B.toBounds hplain h2 hfixed hheightOk
      ((Nat.le_add_right _ _).trans htwo) hshards hN hcast hlb hθρ hgood' hf sa hcomp hacc hcov
  have hhdr1 : sa.preamble.headers =
      #[⟨sa.proof.active, sa.proof.stage1Commit, sa.proof.logDegrees, sa.claims⟩] := rfl
  have hok' : HeaderOk sys' B.toBounds
      ⟨sa.proof.active, sa.proof.stage1Commit, sa.proof.logDegrees, sa.claims⟩ :=
    hpre'.header _ (by rw [hhdr1]; simp)
  have hpre : PreOk sys B.toBounds sa.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (starkShape sys' M.extData.d sa.proof.active sa.proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk (M := M) (sys := sys') hheightOk hok').trans htwo
  exact hnot (oneShardStatementHoldsFieldBase_of_witness hpre hhdr1
    (fun i j => hVball.1 i j)
    (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      ((heights_of_shapeOkWith (qlog := qlog)) hshape rfl rfl) htwoH hθ hVball i hfix j hj)
    hVok hVbal (inShardBall_coeff_mem_base (sys := sys') M hVball htwoH hθ))

/-- **Soundness of the variable-arity single-proof verifier for a key generated from fixed
traces, with lookup balance in the field and base-field tuples, charging the squeeze queries.**
The hypotheses and the bound of `soundness_singleTensorFixedMultiField_sq`; the event is that the
verifier accepts an attempt `(d, a)`, `a` within the bounds `B`, whose preamble does not satisfy
`OneShardStatementHoldsFieldBase`: every coordinate (fixed, main and stage-2) of every tuple of
the statement has base-field coefficients. -/
theorem soundness_singleTensorFixedMultiFieldBase_sq [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B.toBounds N)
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
    (attempt : A → D × SAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          singleTensorFixedMultiAccepts s₀ M sys T f (attempt out.1) = true ∧
          CoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ OneShardStatementHoldsFieldBase M sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ M sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) +
          fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_singleTensorFixedMultiFieldBase_sqWith (qlog := Stark.quotientLog) (hplain := hplain) (h2 := h2) (hfixed := hfixed) (hheightOk := hheightOk) (htwo := htwo) (hshards := hshards) (hN := hN) (hcast := hcast) (hlb := hlb) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hεpcs := hεpcs) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hpcs := hpcs) (hε := hε) (h0 := h0) (hT := hT) (hadv := hadv) (hadvS := hadvS) (attempt := attempt) (s₀ := s₀) (M := M) (sys := sys) (T := T) (θ := θ) (hcap := hcap) (B := B)

end Cryptix.CertiFRI.Exec.Stark
