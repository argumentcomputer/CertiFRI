import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardAll
import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardMulti

/-!
# Every member that opens to the proof is a witness (one shard, variable arity)

The variable-arity counterpart of `Exec/Stark/ExtractOneShardAll.lean`: in a good log, for every
oracle that agrees with the log and accepts (`tensorFixedMultiAccepts`), some member of the shard
ball with quotients opens to the values of the proof at the out-of-domain point of that oracle
(`zetaOfBatchTensorMulti`), and every such member gives a field witness of the preamble whose
stage-1 projection is the only member of the stage-1 ball with its values at that point.

## Results

* `OneShardAllValidMulti`, `GoodValidUMulti`.
* `knowledge_tensorFixedMulti_all_sq`: the probability that the verifier accepts an attempt within
  the bounds while the final log is not `GoodValidUMulti` is at most the bound of
  `knowledge_tensorFixedMulti_field_unique_sq`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial
open Cryptix.CertiFRI.Exec.Transcript (answer)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## Every member that opens to the proof -/

section Defs

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (B : Bounds)

/-- **Every member of the shard ball that opens to the proof is valid** under the log `l`. For
every oracle `f` that agrees with `l` and accepts the attempt `a = (d, batch)`: the batch has one
header `hdr` and one proof, the preamble is within the bounds, the header carries the stage-1
commitment of the proof; some member of the shard ball with quotients, under the committed rows of
`l`, opens to the values of the proof at the out-of-domain point `ζ` of `f`; and every such member
gives a field witness of the preamble (`oneShardTuple` of its `pre`, `main` and `stage2`
coordinates) whose stage-1 projection is the only member of the stage-1 ball with its values at
`ζ`. -/
def OneShardAllValidMulti (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × BAttemptPruned F EF D) : Prop :=
  ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
    (∀ x y, l.dlookup x = some y → f x = y) →
    tensorFixedMultiAccepts s₀ M sys T f a = true →
    ∃ (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.2.preamble.headers[0]? = some hdr ∧ a.2.proofs[0]? = some proof ∧
      a.2.preamble.headers = #[hdr] ∧ PreOk (sys.withFixedCommit a.1) B a.2.preamble ∧
      hdr.stage1Commit = proof.stage1Commit ∧
      (∃ W : ShardTuple (sys.withFixedCommit a.1) hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) hdr.active
          hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W ∧
        OpensTo M (sys.withFixedCommit a.1) hdr.active hdr.logDegrees proof
          (zetaOfBatchTensorMulti s₀ M (sys.withFixedCommit a.1) f a.2) W) ∧
      ∀ W : ShardTuple (sys.withFixedCommit a.1) hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) hdr.active
          hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W →
        OpensTo M (sys.withFixedCommit a.1) hdr.active hdr.logDegrees proof
          (zetaOfBatchTensorMulti s₀ M (sys.withFixedCommit a.1) f a.2) W →
        OneShardFieldWitness M sys T a.2.preamble
            (oneShardTuple (sys.withFixedCommit a.1) hdr
              (projShard12 M (sys.withFixedCommit a.1) W)) ∧
          ∀ U : ShardTuple (sys.withFixedCommit a.1) hdr.active w01 K,
            InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l))
              hdr.active hdr.logDegrees hdr.stage1Commit default default θ w01 U →
            (∀ i j, (U i j).eval
                (M.ext.toModel (zetaOfBatchTensorMulti s₀ M (sys.withFixedCommit a.1) f a.2)) =
              (projShard01 (sys.withFixedCommit a.1) (projShard12 M (sys.withFixedCommit a.1) W)
                i j).eval
                (M.ext.toModel (zetaOfBatchTensorMulti s₀ M (sys.withFixedCommit a.1) f a.2))) →
            U = projShard01 (sys.withFixedCommit a.1) (projShard12 M (sys.withFixedCommit a.1) W)

/-- **A good log for extraction from one shard**: no joint hit (no Merkle answer is a digest
already in play, no sponge state repeats), and every member that opens to the proof is valid
(`OneShardAllValidMulti`). -/
def GoodValidUMulti (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × BAttemptPruned F EF D) : Prop :=
  ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))) l ∧
    OneShardAllValidMulti s₀ M sys T θ B l a

end Defs

/-! ## Knowledge soundness in the strong form -/

section Main

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ)

/-- **Every member that opens to the proof is a witness, with probability at least that of
knowledge soundness.** Under the hypotheses of `knowledge_tensorFixed_field_unique_sq`, the
probability that the verifier accepts an attempt `(d, a)`, `a` within the bounds, while the final
log is not `GoodValidUMulti`, is at most
`(Qs + B.shards * shardQ) * εmax + 3 * (Q + B.shards * shardQ + fixedRootQueries) ^ 2 / (2 |D|)`. -/
theorem knowledge_tensorFixedMulti_all_sq [Fintype K] [Fintype D] [Nonempty D]
    (B : Bounds) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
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
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri
            (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ M sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B (attempt out.1).2 ∧
          ¬ GoodValidUMulti s₀ M sys T θ B l (attempt out.1))
      (batchExperimentTensorMultiFixed s₀ M sys T hcap B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hkeyed := keyedFamily_sdoomedTensorMultiJ1O (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys hcap θ B N
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiJ1OFam_le_sq M sys hcap θ B N s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorMultiFixed s₀ M sys T hcap B hadv attempt)
      (queryBoundOn_batchExperimentTensorMultiFixed s₀ M sys T hcap B hadvS attempt))
  rintro out l hout ⟨-, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hgood' : GoodLogSponge (sdoomedTensorMultiJ1OFam M sys hcap θ B N d) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  refine hnot ⟨hgood.2, fun f hf hacc0 => ?_⟩
  have hacc := hacc0
  simp only [tensorFixedMultiAccepts, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  -- The tree of the fixed traces is known to the log, with root `d`.
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  -- The shard of the batch.
  obtain ⟨hdr, proof, hh, hp, hhdr1, hpre', hshape, hactive, hlogs⟩ :=
    oneShard_of_batchTensorMultiArityPrunedAccepts (M := M) (sys := sys') hshards1 hacc hcov
  have hst1 : hdr.stage1Commit = proof.stage1Commit :=
    ((shardOkTensorMultiArity_of_batchPrunedAccepts M sys' hacc).2 0 hdr proof hh hp).2.2.1
  have hok' : HeaderOk sys' B hdr := hpre'.header hdr (by rw [hhdr1]; simp)
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (starkShape sys' M.extData.d hdr.active hdr.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk (M := M) (sys := sys') hheightOk hok').trans htwo
  obtain ⟨hex1, hok, hsep⟩ := verifyBatchTensorMultiArityPrunedSpongeJ1O_good s₀ M sys' hcap θ B hplain h2
    hfixed hheightOk ((Nat.le_add_right _ _).trans htwo) hshards1
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hlb hθρ hgood' hf
    pa hcomp hacc hcov hdr proof hh hp
  refine ⟨hdr, proof, hh, hp, hhdr1, hpre', hst1, hex1, fun W hWball hWopen => ?_⟩
  obtain ⟨hcons, hbal⟩ := hok W hWball hWopen
  have hU0 : InShardBall M sys' (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
      hdr.stage1Commit default default θ w01 (projShard01 sys' (projShard12 M sys' W)) :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp
      (inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega)
        (inShardBall_projShardLE (fun c => Nat.le_add_right (w12 c) (qwOf M c)) hWball))
  refine ⟨?_, fun U hU hev => hsep U _ hU hU0 hev⟩
  exact oneShardFieldWitness_of_tuple (sys := sys') hhdr1 (fun i j => hWball.1 i _)
    (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_shapeOk hshape hactive hlogs) htwoH hθ hWball i hfix _ hj) hcons hbal

end Main

end Cryptix.CertiFRI.Exec.Stark
