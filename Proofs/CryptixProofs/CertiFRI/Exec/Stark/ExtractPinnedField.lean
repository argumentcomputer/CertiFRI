import CryptixProofs.CertiFRI.Exec.Stark.ExtractPinnedAll
import CryptixProofs.CertiFRI.Exec.Stark.StatementField

/-!
# Straight-line extraction with lookup balance in the field

`knowledge_pinnedFixed_all_sq` and `knowledge_pinnedFixed_unique_sq` conclude with
`StatementWitness`, whose lookup balance is over the integers; they need the key check
`balanceKeyOk` and the statement check `statementOk`. Keys whose circuits use one lookup tag at
several arities fail them. This file states knowledge soundness for the witness predicate with
lookup balance in the field, `FieldWitness` (`Exec/Stark/StatementField.lean`), without either
check, at the same bound and with the same extractor `extractPinnedFixed`.

## Proof

As for `knowledge_pinnedFixed_all_sq`: in a good log, for every oracle that agrees with the log
and accepts, every family of candidates has balanced lookup messages in the field
(`balanced_of_pinnedCand`), satisfies the constraints, takes the fixed interpolants on fixed
columns, and its senders have the integer lift of `senderBound_of_not_circCFail` for unit batch
messages: a `FieldWitness`.

## Results

* `AllCandValidField`, `GoodValidField`, `ExtractedValidField`.
* `knowledge_pinnedFixedField_all_sq`: the probability that the verifier accepts an attempt within
  the bounds while the log is not `GoodValidField` is at most the bound of
  `soundness_pinnedFixedField_sq`.
* `extractedValidField_of_goodValidField`, `knowledge_pinnedFixedField_unique_sq`,
  `knowledge_pinnedFixedField_sq`: the extracted family is a `FieldWitness` with unique stage-1
  tuples, at the same bound.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

section Defs

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (B : BatchBounds) (multiArity : Bool)

/-- `AllCandValidField`, with the shape check `shapeOkWith qlog`. -/
def AllCandValidFieldWith (qlog : Circuit F → ℕ) (s₀ : D) (M : StarkModel F EF K)
    (sys : System F D) (T : FixedTrace F) (θ : ℝ) (B : BatchBounds) (multiArity : Bool)
    (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × PAttemptPruned F EF D) : Prop :=
  ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
    (∀ x y, l.dlookup x = some y → f x = y) →
    pinnedFixedAcceptsWith qlog s₀ M sys T multiArity f a = true →
    a.2.batch.preamble.headers.size = a.2.batch.proofs.size ∧
    (∀ (i : ℕ) (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.2.batch.preamble.headers[i]? = some hdr → a.2.batch.proofs[i]? = some proof →
        hdr.stage1Commit = proof.stage1Commit) ∧
    (∀ q ∈ shardPairs a.2.batch.preamble, ∃ v,
      PinnedCand M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) θ
        a.2.batch.proofs a.2.pinned (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).1
        (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).2.1
        (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).2.2 q v) ∧
    ∀ w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
      (∀ q ∈ shardPairs a.2.batch.preamble,
        PinnedCand M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) θ
          a.2.batch.proofs a.2.pinned (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).1
          (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).2.1
          (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).2.2 q (w q.1 q.2.2)) →
      FieldWitness M sys T B a.2.batch.preamble w ∧
        StageOneUnique M (sys.withFixedCommit a.1) θ (M.baseRows (spongeCommittedRow l))
          a.2.batch.preamble
          (M.ext.toModel (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).1)
          (batchPinVals M a.2.pinned) w

/-- **Every candidate family under the log `l` is a field witness**: `AllCandValid` with
`FieldWitness` in place of `StatementWitness`. -/
def AllCandValidField (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × PAttemptPruned F EF D) : Prop :=
  ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
    (∀ x y, l.dlookup x = some y → f x = y) →
    pinnedFixedAccepts s₀ M sys T multiArity f a = true →
    a.2.batch.preamble.headers.size = a.2.batch.proofs.size ∧
    (∀ (i : ℕ) (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.2.batch.preamble.headers[i]? = some hdr → a.2.batch.proofs[i]? = some proof →
        hdr.stage1Commit = proof.stage1Commit) ∧
    (∀ q ∈ shardPairs a.2.batch.preamble, ∃ v,
      PinnedCand M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) θ
        a.2.batch.proofs a.2.pinned (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).1
        (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).2.1
        (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).2.2 q v) ∧
    ∀ w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
      (∀ q ∈ shardPairs a.2.batch.preamble,
        PinnedCand M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) θ
          a.2.batch.proofs a.2.pinned (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).1
          (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).2.1
          (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).2.2 q (w q.1 q.2.2)) →
      FieldWitness M sys T B a.2.batch.preamble w ∧
        StageOneUnique M (sys.withFixedCommit a.1) θ (M.baseRows (spongeCommittedRow l))
          a.2.batch.preamble
          (M.ext.toModel (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).1)
          (batchPinVals M a.2.pinned) w

/-- `GoodValidField`, with the shape check `shapeOkWith qlog`. -/
def GoodValidFieldWith (qlog : Circuit F → ℕ) (s₀ : D) (M : StarkModel F EF K)
    (sys : System F D) (T : FixedTrace F) (θ : ℝ) (B : BatchBounds) (multiArity : Bool)
    (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × PAttemptPruned F EF D) : Prop :=
  ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF))
    (pinnedSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F)))) l ∧
    AllCandValidFieldWith qlog s₀ M sys T θ B multiArity l a

/-- **A good log with every candidate family a field witness**: no joint hit, and
`AllCandValidField`. -/
def GoodValidField (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × PAttemptPruned F EF D) : Prop :=
  ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF))
    (pinnedSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F)))) l ∧
    AllCandValidField s₀ M sys T θ B multiArity l a

/-- **The extracted family is a valid field witness**: `ExtractedValid` with `FieldWitness` in
place of `StatementWitness`. -/
def ExtractedValidField (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × PAttemptPruned F EF D) : Prop :=
  FieldWitness M sys T B a.2.batch.preamble (extractPinnedFixed s₀ M sys T θ multiArity l a) ∧
    ∃ c, extractChalsFixed s₀ M sys T multiArity l a = some c ∧
      StageOneUnique M (sys.withFixedCommit a.1) θ (M.baseRows (spongeCommittedRow l))
        a.2.batch.preamble (M.ext.toModel c.1) (batchPinVals M a.2.pinned)
        (extractPinnedFixed s₀ M sys T θ multiArity l a)

end Defs

section Main

variable {s₀ : D} {M : StarkModel F EF K} {sys : System F D} {T : FixedTrace F} {θ : ℝ}
  {B : BatchBounds} {multiArity : Bool}

/-- **In a `GoodValidField` log the extracted family is valid**, whenever some oracle that agrees
with the log accepts. -/
theorem extractedValidField_of_goodValidField
    {l : Log (STAnsSponge F EF D K fslots slots width)} {a : D × PAttemptPruned F EF D}
    (hex : ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
      (∀ x y, l.dlookup x = some y → f x = y) ∧ pinnedFixedAccepts s₀ M sys T multiArity f a = true)
    (hgood : GoodValidField s₀ M sys T θ B multiArity l a) :
    ExtractedValidField s₀ M sys T θ B multiArity l a := by
  obtain ⟨f, hf, hacc, hch⟩ := extractChalsFixed_spec hex
  obtain ⟨-, -, hcand, hvalid⟩ := hgood.2 f hf hacc
  have hext := extractPinnedFixed_of_chals (θ := θ) hch
  obtain ⟨hW, hU⟩ := hvalid (extractPinnedFixed s₀ M sys T θ multiArity l a) fun q hq => by
    rw [hext]
    exact pinnedSelect_spec hq (hcand q hq)
  exact ⟨hW, _, hch, hU⟩

variable (s₀ M sys T θ B)

/-- `knowledge_pinnedFixedField_all_sq`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem knowledge_pinnedFixedField_all_sqWith {qlog : Circuit F → ℕ}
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
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAcceptsWith qlog s₀ M sys T multiArity f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          ¬ GoodValidFieldWith qlog s₀ M sys T θ B multiArity l (attempt out.1))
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
  intro out l hout hE hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨-, hcov, hnot⟩ := hE
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  have hgood' : GoodLogSponge
      (sdoomedPinnedLWith qlog M sys' (batchVariant sys' B.toBounds N) θ B.toBounds
        (pinPcs multiArity M sys' θ)) s₀
      (pinnedSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood _
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  refine hnot ⟨hgood.2, fun f hf hacc => ?_⟩
  simp only [pinnedFixedAcceptsWith, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hfacts := pinnedBatchFacts_of_goodWith (qlog := qlog) s₀ M sys' θ B.toBounds multiArity
    (hpcs _).hcap hfixed hheightOk
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hmainW hθρ hθ1
    hgood' hf pa hcomp hacc hcov
  refine ⟨hfacts.size, fun i hdr proof hh hp => (hfacts.shards i hdr proof hh hp).2.2.1,
    exists_pinnedCandWith (qlog := qlog) hfacts.size hfacts.shards, fun w hwc => ⟨?_,
      stageOneUnique_of_pinnedCand hfacts.doomed.1 hwc⟩⟩
  have hbal := balanced_of_pinnedCandWith (qlog := qlog) (sys := sys') h2 hplain hfacts w hwc
  have hpre' : PreOk sys' B.toBounds pa.batch.preamble := preOk_of_acceptsWith (qlog := qlog) hacc hcov
  have hpre : PreOk sys B.toBounds pa.batch.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  refine ⟨fun q hq i => ?_, fun q hq hfix i hi => ?_,
    ⟨_, _, _, _, fun q hq => (hwc q hq).2.1⟩,
    senderBound_of_not_circCFail (sys := sys) hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
      (fun q hq => (hwc q hq).2.1), hbal⟩
  · exact natDegree_le_iff_degree_le.mpr
      (Order.le_of_lt_succ (by exact_mod_cast (hwc q hq).1.1 i))
  · obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
    exact inBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_acceptsWith (qlog := qlog) hacc hhdr) hθ hp hfix (hwc q hq).1 i hi

/-- **Every candidate family is a field witness, with probability at least that of soundness.**
Under the hypotheses of `soundness_pinnedFixedField_sq`, the probability that the verifier
accepts an attempt `(d, a)`, `a` within the bounds, while the final log is not `GoodValidField`,
is at most the bound of `soundness_pinnedFixedField_sq`. No check on the key or on the claims and
messages bounds the characteristic against the multiplicities. -/
theorem knowledge_pinnedFixedField_all_sq [Fintype K] [Fintype D] [Nonempty D]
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
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ M sys T multiArity f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          ¬ GoodValidField s₀ M sys T θ B multiArity l (attempt out.1))
      (batchExperimentPinnedFixed s₀ M sys T B.toBounds multiArity adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  knowledge_pinnedFixedField_all_sqWith (qlog := Stark.quotientLog) (multiArity := multiArity)
    (hplain := hplain) (h2 := h2) (hmainW := hmainW) (hfixed := hfixed) (hheightOk := hheightOk)
    (hN := hN) (hcast := hcast) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hεpcs := hεpcs)
    (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery)
    (hwidth := hwidth) (hpcs := hpcs) (hε := hε) (h0 := h0) (hT := hT) (hadv := hadv)
    (hadvS := hadvS) (attempt := attempt) ..

/-- **Knowledge soundness with lookup balance in the field, with uniqueness of the extracted
stage-1 tuples.** Under the hypotheses of `soundness_pinnedFixedField_sq`, the probability that
the verifier accepts an attempt within the bounds while the family extracted from the final log
(`extractPinnedFixed`) is not valid (`ExtractedValidField`) is at most the bound of
`soundness_pinnedFixedField_sq`. -/
theorem knowledge_pinnedFixedField_unique_sq [Fintype K] [Fintype D] [Nonempty D]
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
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ M sys T multiArity f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          ¬ ExtractedValidField s₀ M sys T θ B multiArity l (attempt out.1))
      (batchExperimentPinnedFixed s₀ M sys T B.toBounds multiArity adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  (prob_mono (fun _ _ ⟨hex, hcov, hnot⟩ =>
      ⟨hex, hcov, fun hg => hnot (extractedValidField_of_goodValidField hex hg)⟩) _ _).trans
    (knowledge_pinnedFixedField_all_sq s₀ M sys T θ B multiArity hplain h2 hmainW hfixed
      hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0 hT
      hadv hadvS attempt)

/-- **Knowledge soundness with lookup balance in the field**: the bound of
`soundness_pinnedFixedField_sq` for the event that the verifier accepts while the extracted family
is not a `FieldWitness`. -/
theorem knowledge_pinnedFixedField_sq [Fintype K] [Fintype D] [Nonempty D]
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
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ M sys T multiArity f (attempt out.1) = true) ∧
          BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
            (attempt out.1).2 ∧
          ¬ FieldWitness M sys T B (attempt out.1).2.batch.preamble
            (extractPinnedFixed s₀ M sys T θ multiArity l (attempt out.1)))
      (batchExperimentPinnedFixed s₀ M sys T B.toBounds multiArity adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  (prob_mono (fun _ _ ⟨hacc, hcov, hnot⟩ => ⟨hacc, hcov, fun h => hnot h.1⟩) _ _).trans
    (knowledge_pinnedFixedField_unique_sq s₀ M sys T θ B multiArity hplain h2 hmainW hfixed
      hheightOk hN hcast hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0 hT
      hadv hadvS attempt)

end Main

end Cryptix.CertiFRI.Exec.Stark
