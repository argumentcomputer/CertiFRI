import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedFixed
import CryptixProofs.CertiFRI.Exec.Stark.StatementField

/-!
# Soundness of the pinned batch verifier for a generated key, with balance in the field

`soundness_pinnedFixed_sq` (`Exec/Stark/SoundnessPinnedFixed.lean`) concludes with
`BatchStatementHolds`, whose lookup balance is over the integers; it needs the key check
`balanceKeyOk` and the statement check `statementOk` on the claims and messages. This file proves
the same bound for the statement with lookup balance in the field, `BatchStatementHoldsField`
(`Exec/Stark/StatementField.lean`), without either check.

## Proof

As for `soundness_pinnedFixed_sq`: in a good log the deterministic theorem
`verifyBatchPinnedPrunedSpongeJ_good` gives a witness in the Johnson balls whose lookup messages
are balanced in the field, and whose fixed coordinates are the interpolants of `T`
(`inBall_fixed_eq_fixedInterp`). The sender bound of `FieldWitness` follows from the constraints
of the witness, the size bounds of the preamble and the row budgets
(`senderBound_of_not_circCFail`).

## Main result

* `soundness_pinnedFixedField_sq`: **the probability bound**
  `(Qs + S · shardQ) · εmax + 3 · (Q + S · shardQ + fixedRootQueries) ^ 2 / (2 |D|)` for an
  adversary with at most `Q` queries, at most `Qs` of them squeeze queries, on the event that an
  accepted attempt within the bounds fails `BatchStatementHoldsField`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (B : BatchBounds)

/-- `soundness_pinnedFixedField_sq`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem soundness_pinnedFixedField_sqWith {qlog : Circuit F → ℕ}
    [Fintype K] [Fintype D] [Nonempty D]
    (multiArity : Bool)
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
    (h0 : 0 ≤ εmax) (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          pinnedFixedAcceptsWith qlog s₀ M sys T multiArity f (attempt out.1) = true ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          ¬ BatchStatementHoldsField M sys T B (attempt out.1).2.batch.preamble)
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
  have hkeyed := keyedFamily_sdoomedPinnedLWith (qlog := qlog) (EF := EF) M sys θ B.toBounds N Pd
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := doomedAll (sdoomedPinnedFamWith qlog M sys θ B.toBounds N Pd))
      (r := pinnedSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) h0
      (hstep_doomedAll hkeyed h0 fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedPinnedLWith (qlog := qlog) (Pd := Pd d) hεpcs hθ0 hθ1 hgap hL hfslots
          (pinPcsStep hεpcs hfslots hslots hwidth hcommit hquery (hpcs d)) hlen m hd).mono_right
          (hε d msgs.length))
      (queryBound_batchExperimentPinnedFixed s₀ M sys T B.toBounds multiArity hadv attempt)
      (queryBoundOn_batchExperimentPinnedFixed s₀ M sys T B.toBounds multiArity hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [pinnedFixedAcceptsWith, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hgood' : GoodLogSponge
      (sdoomedPinnedLWith qlog M sys' (batchVariant sys' B.toBounds N) θ B.toBounds
        (pinPcs multiArity M sys' θ)) s₀
      (pinnedSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood _
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hj := verifyBatchPinnedPrunedSpongeJ_goodWith (qlog := qlog) s₀ M sys' θ B.toBounds multiArity
    (hpcs _).hcap hplain h2 hfixed hheightOk
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hmainW hθρ hθ1
    hgood' hf pa hcomp hacc hcov
  refine hj fun ⟨w, hpairs, _, hbal⟩ => hnot ?_
  have hpre' : PreOk sys' B.toBounds pa.batch.preamble := preOk_of_acceptsWith (qlog := qlog) hacc hcov
  have hpre : PreOk sys B.toBounds pa.batch.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  refine ⟨w, fun q hq i => ?_, fun q hq hfix i hi => ?_,
    ⟨_, _, _, _, fun q hq => (hpairs q hq).2⟩,
    senderBound_of_not_circCFail (sys := sys) hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
      (fun q hq => (hpairs q hq).2), hbal⟩
  · exact natDegree_le_iff_degree_le.mpr
      (Order.le_of_lt_succ (by exact_mod_cast (hpairs q hq).1.1 i))
  · obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
    exact inBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_acceptsWith (qlog := qlog) hacc hhdr) hθ hp hfix (hpairs q hq).1 i hi

/-- **Soundness of the pinned batch verifier for a key generated from fixed traces, with lookup
balance in the field, charging the squeeze queries.** Let the key be generated from the fixed
traces `T`, which pass the shape check `fixedTraceOk`, with the hypotheses of
`soundness_verifyBatchPinnedPrunedSpongeJ_sq` for every system `sys.withFixedCommit d`. For an
adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability that
the verifier accepts an attempt `(d, a)` (`pinnedFixedAccepts`), `a` within the bounds `B` for
`sys.withFixedCommit d`, whose statement with balance in the field does not hold
(`BatchStatementHoldsField`), is at most
`(Qs + B.shards * shardQ) * εmax + 3 * (Q + B.shards * shardQ + fixedRootQueries) ^ 2 / (2 |D|)`,
`shardQ = shardQueriesPinnedSponge`. No check on the key or on the claims and messages bounds
the characteristic against the multiplicities. -/
theorem soundness_pinnedFixedField_sq [Fintype K] [Fintype D] [Nonempty D]
    (multiArity : Bool)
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
    (h0 : 0 ≤ εmax) (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          pinnedFixedAccepts s₀ M sys T multiArity f (attempt out.1) = true ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          ¬ BatchStatementHoldsField M sys T B (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ M sys T B.toBounds multiArity adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_pinnedFixedField_sqWith (qlog := Stark.quotientLog) (multiArity := multiArity)
    (hplain := hplain) (h2 := h2) (hmainW := hmainW) (hfixed := hfixed) (hheightOk := hheightOk)
    (hN := hN) (hcast := hcast) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hεpcs := hεpcs)
    (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery)
    (hwidth := hwidth) (hpcs := hpcs) (hε := hε) (h0 := h0) (hT := hT) (hadv := hadv)
    (hadvS := hadvS) (attempt := attempt) ..

end Cryptix.CertiFRI.Exec.Stark
