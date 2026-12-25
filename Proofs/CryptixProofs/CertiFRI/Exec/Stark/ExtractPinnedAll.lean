import CryptixProofs.CertiFRI.Exec.Stark.ExtractPinned

/-!
# Every candidate family is a witness

`knowledge_pinnedFixed_unique_sq` (`Exec/Stark/ExtractPinned.lean`) bounds the probability that
the verifier accepts while one family, the extractor's choice of candidates, is not a valid
witness. Its proof shows more: in a good log, for *every* oracle that agrees with the log and
accepts, every pair has a candidate under the committed rows of the log and the challenges of
that oracle, and *every* family of candidates witnesses the statement, with stage-1 tuples that
are the only pinned members of their balls. This file states that form, `AllCandValid`, together
with the absence of a joint hit in the log (`GoodValid`).

The point of the stronger form is that any extractor that lands in the candidate sets is covered,
whatever log it reads and however it chooses: in particular an extractor that reads another log
whose committed rows under the roots of the attempt, and whose challenges, are those of the
field-level log (`P3/VerifyBytesPinnedExtractKeyed.lean`).

## Results

* `AllCandValid`, `GoodValid`.
* `knowledge_pinnedFixed_all_sq`: the probability that the verifier accepts an attempt within
  the bounds with claims and messages that pass `statementOk` while the log is not `GoodValid` is
  at most the bound of `soundness_pinnedFixed_sq`.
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

/-- **Every candidate family under the log `l` is valid.** For every oracle `f` that agrees with
`l` and accepts the attempt `a = (d, proof)`, at the challenges `c` of `f`: the proof has one
shard proof per header with the header's stage-1 commitment; every pair has a candidate under the
committed rows of `l` (`PinnedCand`); and every family of candidates witnesses the statement, with
stage-1 tuples that are the only members of their stage-1 balls taking the pinned values at
`z₀`. -/
def AllCandValid (l : Log (STAnsSponge F EF D K fslots slots width))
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
      StatementWitness M sys T B a.2.batch.preamble w ∧
        StageOneUnique M (sys.withFixedCommit a.1) θ (M.baseRows (spongeCommittedRow l))
          a.2.batch.preamble
          (M.ext.toModel (pinnedChalsOf s₀ M (sys.withFixedCommit a.1) f a.2).1)
          (batchPinVals M a.2.pinned) w

/-- **A good log for extraction**: no joint hit (no Merkle answer is a digest already in play,
no sponge state repeats), and every candidate family is valid (`AllCandValid`). -/
def GoodValid (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × PAttemptPruned F EF D) : Prop :=
  ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF))
    (pinnedSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F)))) l ∧
    AllCandValid s₀ M sys T θ B multiArity l a

end Defs

section Main

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (B : BatchBounds)

/-- **Every candidate family is a witness, with probability at least that of soundness.** Under
the hypotheses of `soundness_pinnedFixed_sq`, the probability that the verifier accepts an attempt
`(d, a)`, `a` within the bounds with claims and messages that pass `statementOk`, while the final
log is not `GoodValid`, is at most the bound of `soundness_pinnedFixed_sq`. -/
theorem knowledge_pinnedFixed_all_sq [Fintype K] [Fintype D] [Nonempty D] {char : ℕ}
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
          ¬ GoodValid s₀ M sys T θ B multiArity l (attempt out.1))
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
  obtain ⟨-, hcov, hstmt, hnot⟩ := hE
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  have hgood' : GoodLogSponge
      (sdoomedPinnedL M sys' (batchVariant sys' B.toBounds N) θ B.toBounds
        (pinPcs multiArity M sys' θ)) s₀
      (pinnedSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood _
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  refine hnot ⟨hgood.2, fun f hf hacc => ?_⟩
  simp only [pinnedFixedAccepts, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hfacts := pinnedBatchFacts_of_good s₀ M sys' θ B.toBounds multiArity
    (hpcs _).hcap hfixed hheightOk
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hmainW hθρ hθ1
    hgood' hf pa hcomp hacc hcov
  refine ⟨hfacts.size, fun i hdr proof hh hp => (hfacts.shards i hdr proof hh hp).2.2.1,
    exists_pinnedCand hfacts.size hfacts.shards, fun w hwc => ⟨?_,
      stageOneUnique_of_pinnedCand hfacts.doomed.1 hwc⟩⟩
  have hbal := balanced_of_pinnedCand (sys := sys') h2 hplain hfacts w hwc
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

end Main

end Cryptix.CertiFRI.Exec.Stark
