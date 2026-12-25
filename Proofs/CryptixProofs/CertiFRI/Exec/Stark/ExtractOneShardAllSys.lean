import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardAllMulti
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorMultiSq

/-!
# Every member that opens to the proof is a witness (one shard, a fixed system)

The counterparts of `Exec/Stark/ExtractOneShardAll.lean` and
`Exec/Stark/ExtractOneShardAllMulti.lean` for a system fixed in advance, with no fixed column
(every preprocessed index is `none`): the verifier is `batchTensorPrunedSpongeAccepts` (binary
folding) or `batchTensorMultiArityPrunedSpongeAccepts` (variable arity) for the system itself, in
the experiments `batchExperimentTensorStarkPrunedSponge` and
`batchExperimentTensorMultiStarkPrunedSponge`, with no generation of a key. Without fixed columns
the condition of `OneShardFieldWitness` on the fixed coordinates is vacuous, for any fixed traces
`T`.

## Results

* `OneShardAllValidSys`, `GoodValidUSys`, `knowledge_tensorSys_all_sq` (binary folding);
* `OneShardAllValidSysMulti`, `GoodValidUSysMulti`, `knowledge_tensorSysMulti_all_sq` (variable
  arity).

Each bound is `(Qs + B.shards * shardQ) * εmax + 3 * (Q + B.shards * shardQ) ^ 2 / (2 |D|)`, the
bound of the generated-key theorems without the queries of the key generation.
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

/-- **Every member of the shard ball that opens to the proof is valid** under the log `l`, for the
binary verifier of the system `sys`. For every oracle `f` that agrees with `l` and accepts the
batch `a`: the batch has one header `hdr` and one proof, the preamble is within the bounds, the
header carries the stage-1 commitment of the proof; some member of the shard ball with quotients,
under the committed rows of `l`, opens to the values of the proof at the out-of-domain point `ζ`
of `f`; and every such member gives a field witness of the preamble whose stage-1 projection is
the only member of the stage-1 ball with its values at `ζ`. -/
def OneShardAllValidSys (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : BAttemptPruned F EF D) : Prop :=
  ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
    (∀ x y, l.dlookup x = some y → f x = y) →
    batchTensorPrunedSpongeAccepts s₀ M sys f a = true →
    ∃ (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.preamble.headers[0]? = some hdr ∧ a.proofs[0]? = some proof ∧
      a.preamble.headers = #[hdr] ∧ PreOk sys B a.preamble ∧
      hdr.stage1Commit = proof.stage1Commit ∧
      (∃ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
          hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W ∧
        OpensTo M sys hdr.active hdr.logDegrees proof (zetaOfBatchTensor s₀ M sys f a) W) ∧
      ∀ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
          hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W →
        OpensTo M sys hdr.active hdr.logDegrees proof (zetaOfBatchTensor s₀ M sys f a) W →
        OneShardFieldWitness M sys T a.preamble (oneShardTuple sys hdr (projShard12 M sys W)) ∧
          ∀ U : ShardTuple sys hdr.active w01 K,
            InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
              hdr.stage1Commit default default θ w01 U →
            (∀ i j, (U i j).eval (M.ext.toModel (zetaOfBatchTensor s₀ M sys f a)) =
              (projShard01 sys (projShard12 M sys W) i j).eval
                (M.ext.toModel (zetaOfBatchTensor s₀ M sys f a))) →
            U = projShard01 sys (projShard12 M sys W)

/-- **A good log for extraction from one shard of the system `sys`**: no joint hit, and every
member that opens to the proof is valid (`OneShardAllValidSys`). -/
def GoodValidUSys (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : BAttemptPruned F EF D) : Prop :=
  ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))) l ∧
    OneShardAllValidSys s₀ M sys T θ B l a

/-- **Every member of the shard ball that opens to the proof is valid**, for the variable-arity
verifier of the system `sys`: as `OneShardAllValidSys`, with
`batchTensorMultiArityPrunedSpongeAccepts` and its out-of-domain point
`zetaOfBatchTensorMulti`. -/
def OneShardAllValidSysMulti (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : BAttemptPruned F EF D) : Prop :=
  ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
    (∀ x y, l.dlookup x = some y → f x = y) →
    batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f a = true →
    ∃ (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.preamble.headers[0]? = some hdr ∧ a.proofs[0]? = some proof ∧
      a.preamble.headers = #[hdr] ∧ PreOk sys B a.preamble ∧
      hdr.stage1Commit = proof.stage1Commit ∧
      (∃ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
          hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W ∧
        OpensTo M sys hdr.active hdr.logDegrees proof (zetaOfBatchTensorMulti s₀ M sys f a) W) ∧
      ∀ W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
          hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => w12 c + qwOf M c) W →
        OpensTo M sys hdr.active hdr.logDegrees proof (zetaOfBatchTensorMulti s₀ M sys f a) W →
        OneShardFieldWitness M sys T a.preamble (oneShardTuple sys hdr (projShard12 M sys W)) ∧
          ∀ U : ShardTuple sys hdr.active w01 K,
            InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
              hdr.stage1Commit default default θ w01 U →
            (∀ i j, (U i j).eval (M.ext.toModel (zetaOfBatchTensorMulti s₀ M sys f a)) =
              (projShard01 sys (projShard12 M sys W) i j).eval
                (M.ext.toModel (zetaOfBatchTensorMulti s₀ M sys f a))) →
            U = projShard01 sys (projShard12 M sys W)

/-- **A good log for extraction from one shard of the system `sys`, variable arity**: no joint
hit, and every member that opens to the proof is valid (`OneShardAllValidSysMulti`). -/
def GoodValidUSysMulti (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : BAttemptPruned F EF D) : Prop :=
  ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))) l ∧
    OneShardAllValidSysMulti s₀ M sys T θ B l a

end Defs

/-! ## Knowledge soundness in the strong form -/

section Main

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)

/-- **Every member that opens to the proof is a witness, for a system without fixed columns
(binary folding).** Under the hypotheses of `soundness_verifyBatchTensorPrunedSpongeJ1` with the
round errors `roundErrJ1O` of the refined state function bounded by `εmax`, for a system whose
preprocessed indices are all `none`: the probability that the verifier accepts a batch within the
bounds while the final log is not `GoodValidUSys` is at most
`(Qs + B.shards * shardQ) * εmax + 3 * (Q + B.shards * shardQ) ^ 2 / (2 |D|)`. -/
theorem knowledge_tensorSys_all_sq [Fintype K] [Fintype D] [Nonempty D]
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
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hnf : ∀ ci, sys.preprocessedIndices.getD ci none = none)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true) ∧
          BatchCoveredPruned B (attempt out.1) ∧
          ¬ GoodValidUSys s₀ M sys T θ B l (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := sdoomedTensorJ1O M sys (batchVariant sys B N) θ B)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) h0
      (fun msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorJ1O hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit
          hquery hwidth hpcs hlen m hd).mono_right (hε msgs.length))
      (queryBound_batchExperimentTensorStarkPrunedSponge s₀ M sys B hadv attempt)
      (queryBoundOn_batchExperimentTensorStarkPrunedSponge s₀ M sys B _ hadvS attempt))
  rintro out l hout ⟨-, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  refine hnot ⟨hgood.2, fun f hf hacc => ?_⟩
  obtain ⟨hdr, proof, hh, hp, hhdr1, hpre', -, -, -⟩ :=
    oneShard_of_batchTensorPrunedAccepts (M := M) (sys := sys) hshards1 hacc hcov
  have hst1 : hdr.stage1Commit = proof.stage1Commit :=
    ((shardOkTensor_of_batchTensorPrunedAccepts M sys hacc).2 0 hdr proof hh hp).2.2.1
  obtain ⟨hex1, hok, hsep⟩ := verifyBatchTensorPrunedSpongeJ1O_good s₀ M sys θ B hplain h2
    hfixed hheightOk ((Nat.le_add_right _ _).trans htwo) hshards1
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hlb hθρ hgood hf
    (attempt a) hcomp hacc hcov hdr proof hh hp
  refine ⟨hdr, proof, hh, hp, hhdr1, hpre', hst1, hex1, fun W hWball hWopen => ?_⟩
  obtain ⟨hcons, hbal⟩ := hok W hWball hWopen
  have hU0 : InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
      hdr.stage1Commit default default θ w01 (projShard01 sys (projShard12 M sys W)) :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp
      (inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega)
        (inShardBall_projShardLE (fun c => Nat.le_add_right (w12 c) (qwOf M c)) hWball))
  refine ⟨?_, fun U hU hev => hsep U _ hU hU0 hev⟩
  exact oneShardFieldWitness_of_tuple (sys := sys) hhdr1 (fun i j => hWball.1 i _)
    (fun i hfix => by rw [hnf] at hfix; exact absurd hfix (by simp)) hcons hbal

variable (hcap : 0 < sys.fri.maxLogArity)

/-- **Every member that opens to the proof is a witness, for a system without fixed columns
(variable arity).** As `knowledge_tensorSys_all_sq`, for the variable-arity verifier, with the
round-by-round bound of the variable-arity opening protocol. -/
theorem knowledge_tensorSysMulti_all_sq [Fintype K] [Fintype D] [Nonempty D]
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
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hnf : ∀ ci, sys.preprocessedIndices.getD ci none = none)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true) ∧
          BatchCoveredPruned B (attempt out.1) ∧
          ¬ GoodValidUSysMulti s₀ M sys T θ B l (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B
          (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := sdoomedTensorMultiJ1O M sys hcap (batchVariant sys B N) θ B)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) h0
      (fun msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorMultiJ1O hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots
          hcommit hquery hwidth hpcs hlen m hd).mono_right (hε msgs.length))
      (queryBound_batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt)
      (queryBoundOn_batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B _ hadvS attempt))
  rintro out l hout ⟨-, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  refine hnot ⟨hgood.2, fun f hf hacc => ?_⟩
  obtain ⟨hdr, proof, hh, hp, hhdr1, hpre', -, -, -⟩ :=
    oneShard_of_batchTensorMultiArityPrunedAccepts (M := M) (sys := sys) hshards1 hacc hcov
  have hst1 : hdr.stage1Commit = proof.stage1Commit :=
    ((shardOkTensorMultiArity_of_batchPrunedAccepts M sys hacc).2 0 hdr proof hh hp).2.2.1
  obtain ⟨hex1, hok, hsep⟩ := verifyBatchTensorMultiArityPrunedSpongeJ1O_good s₀ M sys hcap θ B
    hplain h2 hfixed hheightOk ((Nat.le_add_right _ _).trans htwo) hshards1
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hlb hθρ hgood hf
    (attempt a) hcomp hacc hcov hdr proof hh hp
  refine ⟨hdr, proof, hh, hp, hhdr1, hpre', hst1, hex1, fun W hWball hWopen => ?_⟩
  obtain ⟨hcons, hbal⟩ := hok W hWball hWopen
  have hU0 : InShardBall M sys (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
      hdr.stage1Commit default default θ w01 (projShard01 sys (projShard12 M sys W)) :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp
      (inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega)
        (inShardBall_projShardLE (fun c => Nat.le_add_right (w12 c) (qwOf M c)) hWball))
  refine ⟨?_, fun U hU hev => hsep U _ hU hU0 hev⟩
  exact oneShardFieldWitness_of_tuple (sys := sys) hhdr1 (fun i j => hWball.1 i _)
    (fun i hfix => by rw [hnf] at hfix; exact absurd hfix (by simp)) hcons hbal

end Main

end Cryptix.CertiFRI.Exec.Stark
