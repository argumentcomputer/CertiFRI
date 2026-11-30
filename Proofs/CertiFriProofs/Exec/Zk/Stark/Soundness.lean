import CertiFriProofs.Exec.Zk.Stark.Good
import CertiFriProofs.P3.GoldilocksExt3Model
import CertiFriProofs.P3.DigestCard
import CertiFriP3.V6Zk

/-!
# Soundness of `CertiFri.Stark.verifyZk` (`v6-zk`) in the random-oracle model

End-to-end ROM soundness of the executable `v6-zk` STARK verifier
(`CertiFri.Stark.verifyZk`, with hiding commitment schemes `CertiFri.P3.hidingMmcs`
and multi-arity tensor-batched FRI on doubled domains):

## Generic (Johnson-ready, parameterized over `εpcs`)
* `verifyZk_good`: deterministic soundness in a good log (`GoodLogZk`).
* `soundness_verifyZk`: AIR constraint soundness under any `RbrSound` opening
  protocol error `εpcs` (Johnson drops in directly without refactoring).
* `soundness_verifyZk_lookups`: LogUp lookup balance on doubled-domain columns
  (`allItemsZk`) under any `εpcs`.

## Unconditional unique-decoding (`_ud`)
* `soundness_verifyZk_ud`: unconditional unique-decoding AIR constraint
  soundness (`2 * δ + (1 / 2) ^ logBlowup < 1`).
* `soundness_verifyZk_lookups_ud`: unconditional unique-decoding LogUp lookup
  balance.
* `soundness_verifyZk_oneCircuit_ud`, `soundness_verifyZk_oneCircuit_lookups_ud`:
  for a single-circuit system (`sys.circuits.size = 1`, the Endpoint 1 layout),
  `masked proof = false` is discharged automatically from `shapeOkZk`.

## Concrete Endpoint 1 (`Goldilocks` / `GoldilocksExt3` / `Digest`)
* `CertiFri.P3.GoldilocksExt3.soundness_verifyZk_ultraCompact400KBZk`:
  generic `εpcs` (Johnson-ready) EP1 instantiation for `FriParams.ultraCompact400KBZk`.
* `CertiFri.P3.GoldilocksExt3.soundness_verifyZk_ultraCompact400KBZk_ud` and
  `_lookups_ud`: unconditional unique-decoding EP1 soundness for
  `FriParams.ultraCompact400KBZk` with `v6ZkParams` and 256-bit `Digest` (`2 ^ 256`).
* `CertiFri.P3.GoldilocksExt3.soundness_verifyZk_compact400KBBalanced_ud`:
  unconditional unique-decoding EP1 soundness for `FriParams.compact400KBBalanced`.
-/

namespace CertiFri.Exec.Stark

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri
  CertiFri.Oracle CertiFri.Oracle.MerkleRO CertiFri.PcsRbr OracleComp Polynomial
open CertiFri.Exec.Transcript (answer)
open CertiFri.Compiled (augCom)
open CertiFri.P3.DomainSep (Salt16)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## 1. Attempts, experiment and error envelope -/

section SetupZk

/-- An attempt against `Stark.verifyZk` (with `HidingProof` openings): public
claims and a `v6-zk` proof. -/
structure SAttemptZk (F EF D : Type) where
  claims : Array (Array F)
  proof : Proof F EF D (HidingProof D) (HidingProof D)

/-- The public claims of a `v6-zk` attempt are within the size bounds `B`. -/
structure CoveredZk (B : Bounds) (a : SAttemptZk F EF D) : Prop where
  claims : a.claims.size ≤ B.claims
  claim_len : ∀ c ∈ a.claims, c.size ≤ B.len

variable (M : StarkModel F EF K) (sys : System F D)

/-- **`Stark.verifyZk` with `CertiFri.P3.hidingMmcs` against an oracle `f`.** -/
noncomputable def verifyZkAccepts (zp : ZkParams) (saltK : Salt16 → K)
    (f : ∀ x, STAns F EF D K fslots slots width x) (a : SAttemptZk F EF D) : Bool :=
  Stark.verifyZk zp (hidingMmcs (zkInputHasher M.toFieldModel saltK (hasherOf f)))
    (hidingMmcs (zkFriHasher M.toFieldModel saltK (hasherOf f)))
    (uChallengerTensor f M.toFieldModel) UStateTensor.init sys a.claims a.proof

/-- The two lookup challenges of a run of `Stark.verifyZk` against `f`. -/
noncomputable def lookupOfZk (f : ∀ x, STAns F EF D K fslots slots width x)
    (a : SAttemptZk F EF D) : EF × EF :=
  ((lookupChallenges (uChallengerTensor f M.toFieldModel)
      ((uChallengerTensor f M.toFieldModel).observeAll UStateTensor.init
        (firstMessage sys a.proof a.claims))).1,
    (lookupChallenges (uChallengerTensor f M.toFieldModel)
      ((uChallengerTensor f M.toFieldModel).observeAll UStateTensor.init
        (firstMessage sys a.proof a.claims))).2.1)

/-- Some AIR or LogUp constraint of an active circuit fails on the trace domain
for the doubled-domain polynomials committed in the salted trees of `l`. -/
def ViolatesZk (θ : ℝ) (zp : ZkParams) (l : Log (STAns F EF D K fslots slots width))
    (f : ∀ x, STAns F EF D K fslots slots width x) (a : SAttemptZk F EF D) : Prop :=
  ConstraintFailZk M sys θ zp.randomizerWidth (augCom (M.baseRows (committedRow l)))
    a.proof.active a.proof.logDegrees a.proof.stage1Commit a.proof.stage2Commit
    a.proof.quotientCommit (M.ext.toModel (lookupOfZk M sys f a).1)
    (M.ext.toModel (lookupOfZk M sys f a).2)
    (M.ext.toModel (claimsAccumulator (lookupOfZk M sys f a).1
      (lookupOfZk M sys f a).2 a.claims).2)
    (a.proof.intermediateAccumulators.map M.ext.toModel)

/-- The lookup messages of a `v6-zk` attempt (read off the doubled-domain columns
in the salted trees) are balanced against `l`. -/
def LookupsBalancedZk (θ : ℝ) (zp : ZkParams) (B : Bounds)
    (l : Log (STAns F EF D K fslots slots width)) (a : SAttemptZk F EF D) : Prop :=
  Balanced (allItemsZk M sys θ zp.randomizerWidth
    (augCom (M.baseRows (readMsg B (firstMessage sys a.proof a.claims) (committedRow l)).2))
    ⟨#[⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩], #[]⟩)

/-- **Soundness experiment for `Stark.verifyZk`** with `hidingMmcs`: run the
adversary `adv`, then run the `v6-zk` shard verification queries (`shardCompZk`). -/
noncomputable def experimentZkStark (hcap : 0 < sys.fri.maxLogArity) (zp : ZkParams)
    (saltK : Salt16 → K) {A : Type}
    (adv : OracleComp (STAns F EF D K fslots slots width) A)
    (attempt : A → SAttemptZk F EF D) :
    OracleComp (STAns F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (shardCompZk M sys hcap zp saltK (attempt a).proof
      (firstMessage sys (attempt a).proof (attempt a).claims) []).bind fun b => .pure (a, b)

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_experimentZkStark (hcap : 0 < sys.fri.maxLogArity) (zp : ZkParams)
    (saltK : Salt16 → K) {A : Type}
    {adv : OracleComp (STAns F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptZk F EF D) :
    (experimentZkStark M sys hcap zp saltK adv attempt).QueryBound
      (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    (queryBound_shardCompZk M sys hcap zp saltK _ _ _).bind fun _ => queryBound_pure _ 0

/-- **Per-round error envelope of `verifyZk`**, parameterized over the opening
protocol error `εpcs`. -/
noncomputable def starkErrZk [Fintype K] (B : Bounds) (εpcs : ℝ) : ℝ :=
  max ((2 * itemBound sys B : ℕ) / Fintype.card K)
    (max ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)
      (max ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)
        (max (((zetaBoundZk sys sys.maxLogDegree + cosetBoundZk sys sys.maxLogDegree : ℕ) : ℝ) /
          Fintype.card K) εpcs)))

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem roundErrZk_le_starkErrZk [Fintype K] (B : Bounds) (εpcs : ℝ) (i : ℕ) :
    roundErrZk M sys B εpcs i ≤ starkErrZk M sys B εpcs := by
  unfold roundErrZk starkErrZk
  split_ifs
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  · exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem starkErrZk_nonneg [Fintype K] (B : Bounds) (εpcs : ℝ) :
    0 ≤ starkErrZk M sys B εpcs := by
  refine le_max_of_le_left ?_
  positivity

/-- **Per-round error envelope of `verifyZk` in the unique-decoding regime.** -/
noncomputable def starkErrZkUd [Fintype K] (B : Bounds) (rw : ℕ) (δ : ℝ) : ℝ :=
  starkErrZk M sys B (pcsErrTensorZk (K := K) sys M.extData.d rw δ)

omit [TwoAdicOps F] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
/-- On a single-circuit system (`sys.circuits.size = 1`, e.g. Endpoint 1), every
proof passing `shapeOkZk` is unmasked (`masked proof = false`). -/
theorem masked_eq_false_of_circuits_one {InputProof CommitProof : Type} {zp : ZkParams}
    {sys : System F D} (hcirc : sys.circuits.size = 1)
    {proof : Proof F EF D InputProof CommitProof} (hshape : shapeOkZk zp sys proof = true) :
    masked proof = false := by
  have hsize : proof.active.size = 1 := (shapeOkZk_spec hshape).2.2.1.trans hcirc
  have hle : (activeIndices proof.active).length ≤ 1 := by
    unfold activeIndices
    calc (List.filter _ (List.range proof.active.size)).length
        ≤ (List.range proof.active.size).length := List.length_filter_le _ _
      _ = 1 := by rw [List.length_range, hsize]
  simp only [masked, decide_eq_false_iff_not]
  omega

end SetupZk

/-! ## 2. Deterministic good-log soundness (`verifyZk_good`) -/

section GoodZk

variable (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (θ : ℝ) (zp : ZkParams) (saltK : Salt16 → K) (B : Bounds)

/-- **In a good log, an accepted single-active-circuit `verifyZk` attempt
satisfies every constraint on its doubled-domain columns and its lookup
challenges are not roots of `balPoly` of `allItemsZk`.** -/
theorem verifyZk_good (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hmax : zp.maxLogDegree ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    {l : Log (STAns F EF D K fslots slots width)}
    (hgood : GoodLogZk M sys hcap (singleVariant sys B) θ zp B (maxRounds F) l)
    {f : ∀ x, STAns F EF D K fslots slots width x} (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : SAttemptZk F EF D) {l₀ : Log (STAns F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompZk M sys hcap zp saltK a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l)
    (hacc : verifyZkAccepts M sys zp saltK f a = true)
    (hmask : masked a.proof = false) (hcov : CoveredZk B a) :
    ¬ ViolatesZk M sys θ zp l f a ∧
      (¬ LookupsBalancedZk M sys θ zp B l a →
        ((balPoly (allItemsZk M sys θ zp.randomizerWidth
          (augCom (M.baseRows (readMsg B (firstMessage sys a.proof a.claims) (committedRow l)).2))
          ⟨#[⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩], #[]⟩)).eval
            (Polynomial.C (M.ext.toModel (lookupOfZk M sys f a).1))).eval
          (M.ext.toModel (lookupOfZk M sys f a).2) ≠ 0) := by
  simp only [verifyZkAccepts, Stark.verifyZk, Bool.and_eq_true] at hacc
  obtain ⟨⟨⟨hshape, -⟩, -⟩, -, hcheck⟩ := hacc
  have hhdr := headerOk_of_shapeOkZk sys B hheightOk hmax hshape hcov.claims hcov.claim_len
  have hdec : (singleVariant (EF := EF) sys B).dec0 (firstMessage sys a.proof a.claims) =
      some ⟨#[⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩], #[]⟩ := by
    rw [firstMessage_eq]
    exact singleVariant_dec0 M.base hN hcast hhdr
  have hpre : PreOk sys B
      ⟨#[⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩], #[]⟩ :=
    ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
      Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
  have hdigs := digestsOf_firstMessage (EF := EF) sys B hshards a.proof a.claims
  have a0 : UAtTensor (fun j => nextMsgZk M sys zp a.proof
        (firstMessage sys a.proof a.claims) [] j
        (fsTranscriptA f (nextMsgZk M sys zp a.proof
          (firstMessage sys a.proof a.claims) []) j))
      ((uChallengerTensor f M.toFieldModel).observeAll UStateTensor.init
        (firstMessage sys a.proof a.claims)) 0 (firstMessage sys a.proof a.claims) false 0 0 :=
    UAtTensor.init.observeAll f M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero f M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M f (firstMessage sys a.proof a.claims)
    (ms := fun j => nextMsgZk M sys zp a.proof
      (firstMessage sys a.proof a.claims) [] j
      (fsTranscriptA f (nextMsgZk M sys zp a.proof
        (firstMessage sys a.proof a.claims) []) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  exact shard_goodZk M sys hcap (singleVariant sys B) θ zp saltK B (maxRounds F) hfixed
    hheightOk hmax hθ hgood hf a.proof (firstMessage sys a.proof a.claims) []
    (fun o ho => absurd ho List.not_mem_nil) hout (List.prefix_refl l) hdec hpre
    (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩) rfl rfl rfl rfl
    (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    (Nat.le_refl _) hshape hmask _ _ _ _ hβ hγ hs rfl hcheck

end GoodZk

/-! ## 3. Generic (Johnson-ready) and unique-decoding soundness of `verifyZk` -/

section SoundnessZk

variable (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (zp : ZkParams) (saltK : Salt16 → K) (B : Bounds)

omit [DecidableEq K] [Inhabited D] [DecidableEq F] [DecidableEq EF] in
private theorem baseRows_readMsgZk (M : StarkModel F EF K) (B : Bounds) {m : RawMsg F EF D}
    (c : Compiled.Committed K D) {root : D} (h : root ∈ digestsOf B m) :
    augCom (M.baseRows (readMsg B m c).2) root = augCom (M.baseRows c) root := by
  funext dims mi i
  unfold augCom StarkModel.baseRows readMsg
  dsimp only
  rw [ite_eq_left h]

/-- **Generic ROM soundness of `Stark.verifyZk`** (parameterized over any
opening-protocol `RbrSound` error `εpcs`, ready for both unique decoding and
Johnson list decoding). -/
theorem soundness_verifyZk [Fintype K] [Fintype D] (θ : ℝ) {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hmax : zp.maxLogDegree ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBoundZk sys M.extData.d zp.randomizerWidth ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedZk M sys θ zp v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys zp hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    {A : Type} {adv : OracleComp (STAns F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → SAttemptZk F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAns F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyZkAccepts M sys zp saltK f (attempt out.1) = true ∧
          masked (attempt out.1).proof = false ∧
          CoveredZk B (attempt out.1) ∧
          ViolatesZk M sys θ zp l f (attempt out.1))
      (experimentZkStark M sys hcap zp saltK adv attempt) [] ≤
      (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) * starkErrZk M sys B εpcs +
        ((B.shards + 1) * maxRounds F + 3) *
          (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          ((Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) - 1) /
            (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogZk_le (M := M) (sys := sys) (hcap := hcap)
      (V := singleVariant sys B) (θ := θ) (zp := zp) (B := B) (r := maxRounds F)
      hεpcs htwo hfslots hslots hcommit hquery hwidth hpcs
      (roundErrZk_le_starkErrZk M sys B εpcs) (starkErrZk_nonneg M sys B εpcs)
      (queryBound_experimentZkStark M sys hcap zp saltK hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hmask, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact (verifyZk_good M sys hcap θ zp saltK B hfixed hheightOk hmax hshards hN hcast hθ
    hgood hf (attempt a) hcomp hacc hmask hcov).1 hviol

/-- **Generic ROM lookup balance of `Stark.verifyZk`** (parameterized over any
`RbrSound` opening-protocol error `εpcs`). -/
theorem soundness_verifyZk_lookups [Fintype K] [Fintype D] (θ : ℝ) {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hmax : zp.maxLogDegree ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBoundZk sys M.extData.d zp.randomizerWidth ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedZk M sys θ zp v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys zp hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    {A : Type} {adv : OracleComp (STAns F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → SAttemptZk F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAns F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyZkAccepts M sys zp saltK f (attempt out.1) = true ∧
          masked (attempt out.1).proof = false ∧
          CoveredZk B (attempt out.1) ∧
          ¬ LookupsBalancedZk M sys θ zp B l (attempt out.1))
      (experimentZkStark M sys hcap zp saltK adv attempt) [] ≤
      (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) * starkErrZk M sys B εpcs +
        ((B.shards + 1) * maxRounds F + 3) *
          (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          ((Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) - 1) /
            (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogZk_le (M := M) (sys := sys) (hcap := hcap)
      (V := singleVariant sys B) (θ := θ) (zp := zp) (B := B) (r := maxRounds F)
      hεpcs htwo hfslots hslots hcommit hquery hwidth hpcs
      (roundErrZk_le_starkErrZk M sys B εpcs) (starkErrZk_nonneg M sys B εpcs)
      (queryBound_experimentZkStark M sys hcap zp saltK hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hmask, hcov, hnb⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨hviol, hbal⟩ := verifyZk_good M sys hcap θ zp saltK B hfixed hheightOk hmax
    hshards hN hcast hθ hgood hf (attempt a) hcomp hacc hmask hcov
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero (hbal hnb)
  simp only [verifyZkAccepts, Stark.verifyZk, Bool.and_eq_true] at hacc
  obtain ⟨⟨⟨hshape, hres⟩, -⟩, hclaims, -⟩ := hacc
  have hitems : allItemsZk M sys θ zp.randomizerWidth
      (augCom (M.baseRows (readMsg B (firstMessage sys (attempt a).proof (attempt a).claims)
        (committedRow l)).2))
      ⟨#[⟨(attempt a).proof.active, (attempt a).proof.stage1Commit, (attempt a).proof.logDegrees,
        (attempt a).claims⟩], #[]⟩ =
      headerItemsZk M sys θ zp.randomizerWidth
        (augCom (M.baseRows (readMsg B (firstMessage sys (attempt a).proof (attempt a).claims)
          (committedRow l)).2))
        ⟨(attempt a).proof.active, (attempt a).proof.stage1Commit, (attempt a).proof.logDegrees,
          (attempt a).claims⟩ := by
    rw [allItemsZk]; exact (List.append_nil _).trans (List.flatMap_singleton _ _)
  rw [hitems] at hne hsum
  have hdigs := digestsOf_firstMessage (EF := EF) sys B hshards (attempt a).proof (attempt a).claims
  have hlast := toModel_residualZk M sys θ zp hplain h2 hheightOk hmax
    (com := augCom (M.baseRows (committedRow l)))
    (hdr := ⟨(attempt a).proof.active, (attempt a).proof.stage1Commit,
      (attempt a).proof.logDegrees, (attempt a).claims⟩)
    (β := (lookupOfZk M sys f (attempt a)).1)
    (γ := (lookupOfZk M sys f (attempt a)).2)
    hshape rfl rfl rfl
    (baseRows_readMsgZk M B _ (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self))
    (fun root hroot => baseRows_readMsgZk M B _
      (by rw [hdigs, hroot]; exact List.mem_append_left _ List.mem_cons_self))
    htwo hclaims hviol hne
  exact hsum (hlast.symm.trans (((M.ext.beq_iff _ _).mp hres).trans M.ext.map_zero))

/-- **Unconditional unique-decoding ROM soundness of `Stark.verifyZk`.** -/
theorem soundness_verifyZk_ud [Fintype K] [Fintype D] {δ : ℝ} (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hmax : zp.maxLogDegree ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBoundZk sys M.extData.d zp.randomizerWidth ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {A : Type}
    {adv : OracleComp (STAns F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptZk F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAns F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyZkAccepts M sys zp saltK f (attempt out.1) = true ∧
          masked (attempt out.1).proof = false ∧
          CoveredZk B (attempt out.1) ∧
          ViolatesZk M sys (1 - δ) zp l f (attempt out.1))
      (experimentZkStark M sys hcap zp saltK adv attempt) [] ≤
      (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          starkErrZkUd M sys B zp.randomizerWidth δ +
        ((B.shards + 1) * maxRounds F + 3) *
          (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          ((Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verifyZk M sys hcap zp saltK B (1 - δ)
    (pcsErrTensorZk_nonneg sys M.extData.d zp.randomizerWidth hδ) (by linarith) hfixed hheightOk
    hmax hshards hN hcast htwo hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorMultiZk_ud M sys zp hcap hδ hrate.le v hs.active hs)
    hadv attempt

/-- **Unconditional unique-decoding ROM lookup balance of `Stark.verifyZk`.** -/
theorem soundness_verifyZk_lookups_ud [Fintype K] [Fintype D] {δ : ℝ} (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hmax : zp.maxLogDegree ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBoundZk sys M.extData.d zp.randomizerWidth ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {A : Type}
    {adv : OracleComp (STAns F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptZk F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAns F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyZkAccepts M sys zp saltK f (attempt out.1) = true ∧
          masked (attempt out.1).proof = false ∧
          CoveredZk B (attempt out.1) ∧
          ¬ LookupsBalancedZk M sys (1 - δ) zp B l (attempt out.1))
      (experimentZkStark M sys hcap zp saltK adv attempt) [] ≤
      (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          starkErrZkUd M sys B zp.randomizerWidth δ +
        ((B.shards + 1) * maxRounds F + 3) *
          (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          ((Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verifyZk_lookups M sys hcap zp saltK B (1 - δ)
    (pcsErrTensorZk_nonneg sys M.extData.d zp.randomizerWidth hδ) (by linarith) hplain h2 hfixed
    hheightOk hmax hshards hN hcast htwo hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorMultiZk_ud M sys zp hcap hδ hrate.le v hs.active hs)
    hadv attempt

/-- **Single-circuit generic ROM soundness of `Stark.verifyZk`** (`sys.circuits.size = 1`,
discharging `masked = false` automatically). -/
theorem soundness_verifyZk_oneCircuit [Fintype K] [Fintype D] (θ : ℝ) {εpcs : ℝ}
    (hεpcs : 0 ≤ εpcs) (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    (hcirc : sys.circuits.size = 1) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hmax : zp.maxLogDegree ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBoundZk sys M.extData.d zp.randomizerWidth ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedZk M sys θ zp v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys zp hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    {A : Type} {adv : OracleComp (STAns F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → SAttemptZk F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAns F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyZkAccepts M sys zp saltK f (attempt out.1) = true ∧
          CoveredZk B (attempt out.1) ∧
          ViolatesZk M sys θ zp l f (attempt out.1))
      (experimentZkStark M sys hcap zp saltK adv attempt) [] ≤
      (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) * starkErrZk M sys B εpcs +
        ((B.shards + 1) * maxRounds F + 3) *
          (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          ((Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) - 1) /
            (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (soundness_verifyZk M sys hcap zp saltK B θ hεpcs hθ hfixed hheightOk hmax hshards hN hcast
      htwo hfslots hslots hcommit hquery hwidth hpcs hadv attempt)
  rintro out l _ ⟨f, hf, hacc, hcov, hviol⟩
  have hshape : shapeOkZk zp sys (attempt out.1).proof = true := by
    simp only [verifyZkAccepts, Stark.verifyZk, Bool.and_eq_true] at hacc
    exact hacc.1.1.1
  exact ⟨f, hf, hacc, masked_eq_false_of_circuits_one hcirc hshape, hcov, hviol⟩

/-- **Single-circuit unconditional unique-decoding ROM soundness of `Stark.verifyZk`.** -/
theorem soundness_verifyZk_oneCircuit_ud [Fintype K] [Fintype D] {δ : ℝ} (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hcirc : sys.circuits.size = 1)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hmax : zp.maxLogDegree ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBoundZk sys M.extData.d zp.randomizerWidth ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {A : Type}
    {adv : OracleComp (STAns F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptZk F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAns F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyZkAccepts M sys zp saltK f (attempt out.1) = true ∧
          CoveredZk B (attempt out.1) ∧
          ViolatesZk M sys (1 - δ) zp l f (attempt out.1))
      (experimentZkStark M sys hcap zp saltK adv attempt) [] ≤
      (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          starkErrZkUd M sys B zp.randomizerWidth δ +
        ((B.shards + 1) * maxRounds F + 3) *
          (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          ((Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) - 1) /
            (2 * Fintype.card D) :=
  soundness_verifyZk_oneCircuit M sys hcap zp saltK B (1 - δ)
    (pcsErrTensorZk_nonneg sys M.extData.d zp.randomizerWidth hδ) (by linarith) hcirc hfixed
    hheightOk hmax hshards hN hcast htwo hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorMultiZk_ud M sys zp hcap hδ hrate.le v hs.active hs)
    hadv attempt

/-- **Single-circuit unconditional unique-decoding ROM lookup balance of `Stark.verifyZk`.** -/
theorem soundness_verifyZk_oneCircuit_lookups_ud [Fintype K] [Fintype D] {δ : ℝ} (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hcirc : sys.circuits.size = 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk)
    (hmax : zp.maxLogDegree ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBoundZk sys M.extData.d zp.randomizerWidth ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {A : Type}
    {adv : OracleComp (STAns F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptZk F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAns F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyZkAccepts M sys zp saltK f (attempt out.1) = true ∧
          CoveredZk B (attempt out.1) ∧
          ¬ LookupsBalancedZk M sys (1 - δ) zp B l (attempt out.1))
      (experimentZkStark M sys hcap zp saltK adv attempt) [] ≤
      (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          starkErrZkUd M sys B zp.randomizerWidth δ +
        ((B.shards + 1) * maxRounds F + 3) *
          (Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          ((Q + shardQueriesPruned sys (TwoAdicOps.twoAdicity (F := F)) : ℕ) - 1) /
            (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (soundness_verifyZk_lookups_ud M sys hcap zp saltK B hδ hrate hplain h2 hfixed hheightOk hmax
      hshards hN hcast htwo hfslots hslots hcommit hquery hwidth hadv attempt)
  rintro out l _ ⟨f, hf, hacc, hcov, hnb⟩
  have hshape : shapeOkZk zp sys (attempt out.1).proof = true := by
    simp only [verifyZkAccepts, Stark.verifyZk, Bool.and_eq_true] at hacc
    exact hacc.1.1.1
  exact ⟨f, hf, hacc, masked_eq_false_of_circuits_one hcirc hshape, hcov, hnb⟩

end SoundnessZk

end CertiFri.Exec.Stark

/-! ## 4. Concrete Endpoint 1 (`Goldilocks` / `GoldilocksExt3` / `Digest`) instantiations -/

namespace CertiFri.P3.GoldilocksExt3

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri
  CertiFri.Exec CertiFri.Exec.Stark CertiFri.Oracle CertiFri.PcsRbr OracleComp
open CertiFri.P3.DomainSep (Salt16)

section Ep1Zk

variable {fslots slots width : ℕ} (B : Bounds)

/-- **Concrete Endpoint 1 (`FriParams.ultraCompact400KBZk`, `v6ZkParams`, `BLAKE3-256` `Digest`)
generic `εpcs` (Johnson-ready) ROM soundness of `Stark.verifyZk`** over `GoldilocksExt3`. -/
theorem soundness_verifyZk_ultraCompact400KBZk (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (saltK : Salt16 → Fp3Model)
    (θ : ℝ) {εpcs : ℝ} (hεpcs : 0 ≤ εpcs) (hθ : 1 + 1 / 16 < 2 * θ)
    (hcirc : sys.circuits.size = 1) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hmax : 27 ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBoundZk sys 3 4 ≤ fslots)
    (hslots : 56 ≤ slots) (hwidth : 32 ≤ width)
    (hpcs : ∀ (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
        (hs : SupportedZk starkModel sys θ (v6ZkParams FriParams.ultraCompact400KBZk) v),
      let hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri
              (v.shapeZk starkModel sys (v6ZkParams FriParams.ultraCompact400KBZk))))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk starkModel sys (v6ZkParams FriParams.ultraCompact400KBZk) hs
              hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptZk Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyZkAccepts starkModel sys (v6ZkParams FriParams.ultraCompact400KBZk) saltK f
              (attempt out.1) = true ∧
            CoveredZk B (attempt out.1) ∧
            ViolatesZk starkModel sys θ (v6ZkParams FriParams.ultraCompact400KBZk) l f
              (attempt out.1))
      (experimentZkStark starkModel sys hcap (v6ZkParams FriParams.ultraCompact400KBZk) saltK adv
        attempt) [] ≤
      (Q + shardQueriesPruned sys 32 : ℕ) * starkErrZk starkModel sys B εpcs +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + shardQueriesPruned sys 32 : ℕ) *
          ((Q + shardQueriesPruned sys 32 : ℕ) - 1) /
            (2 * (2 : ℝ) ^ 256) := by
  intro hcap
  have h := soundness_verifyZk_oneCircuit starkModel sys hcap
    (v6ZkParams FriParams.ultraCompact400KBZk) saltK B θ hεpcs
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; linarith)
    hcirc hfixed hheightOk hmax hshards hN (Fp3Model.natCast_inj_le hNp) htwo hfslots
    (by rw [hfri]; exact hslots)
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega)
    hwidth hpcs hadv attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- **Concrete Endpoint 1 (`FriParams.ultraCompact400KBZk`, `v6ZkParams`, `BLAKE3-256` `Digest`)
unconditional unique-decoding ROM soundness of `Stark.verifyZk`** over `GoldilocksExt3`. -/
theorem soundness_verifyZk_ultraCompact400KBZk_ud (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (saltK : Salt16 → Fp3Model)
    {δ : ℝ} (hδ : 0 ≤ δ) (hrate : 2 * δ + 1 / 16 < 1)
    (hcirc : sys.circuits.size = 1) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hmax : 27 ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBoundZk sys 3 4 ≤ fslots)
    (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptZk Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyZkAccepts starkModel sys (v6ZkParams FriParams.ultraCompact400KBZk) saltK f
              (attempt out.1) = true ∧
            CoveredZk B (attempt out.1) ∧
            ViolatesZk starkModel sys (1 - δ) (v6ZkParams FriParams.ultraCompact400KBZk) l f
              (attempt out.1))
      (experimentZkStark starkModel sys hcap (v6ZkParams FriParams.ultraCompact400KBZk) saltK adv
        attempt) [] ≤
      (Q + shardQueriesPruned sys 32 : ℕ) * starkErrZkUd starkModel sys B 4 δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + shardQueriesPruned sys 32 : ℕ) *
          ((Q + shardQueriesPruned sys 32 : ℕ) - 1) /
            (2 * (2 : ℝ) ^ 256) := by
  intro hcap
  have h := soundness_verifyZk_oneCircuit_ud starkModel sys hcap
    (v6ZkParams FriParams.ultraCompact400KBZk) saltK B hδ
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; linarith)
    hcirc hfixed hheightOk hmax hshards hN (Fp3Model.natCast_inj_le hNp) htwo hfslots
    (by rw [hfri]; exact hslots)
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega)
    hwidth hadv attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- **Concrete Endpoint 1 (`FriParams.ultraCompact400KBZk`, `v6ZkParams`, `BLAKE3-256` `Digest`)
unconditional unique-decoding lookup balance of `Stark.verifyZk`** over `GoldilocksExt3`. -/
theorem soundness_verifyZk_ultraCompact400KBZk_lookups_ud (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.ultraCompact400KBZk) (saltK : Salt16 → Fp3Model)
    {δ : ℝ} (hδ : 0 ≤ δ) (hrate : 2 * δ + 1 / 16 < 1)
    (hcirc : sys.circuits.size = 1) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hmax : 27 ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBoundZk sys 3 4 ≤ fslots)
    (hslots : 56 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptZk Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyZkAccepts starkModel sys (v6ZkParams FriParams.ultraCompact400KBZk) saltK f
              (attempt out.1) = true ∧
            CoveredZk B (attempt out.1) ∧
            ¬ LookupsBalancedZk starkModel sys (1 - δ) (v6ZkParams FriParams.ultraCompact400KBZk)
              B l (attempt out.1))
      (experimentZkStark starkModel sys hcap (v6ZkParams FriParams.ultraCompact400KBZk) saltK adv
        attempt) [] ≤
      (Q + shardQueriesPruned sys 32 : ℕ) * starkErrZkUd starkModel sys B 4 δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + shardQueriesPruned sys 32 : ℕ) *
          ((Q + shardQueriesPruned sys 32 : ℕ) - 1) /
            (2 * (2 : ℝ) ^ 256) := by
  intro hcap
  have h := soundness_verifyZk_oneCircuit_lookups_ud starkModel sys hcap
    (v6ZkParams FriParams.ultraCompact400KBZk) saltK B hδ
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; linarith)
    hcirc hplain Fp3Model.two_ne_zero hfixed hheightOk hmax hshards hN
    (Fp3Model.natCast_inj_le hNp) htwo hfslots
    (by rw [hfri]; exact hslots)
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega)
    hwidth hadv attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- **Concrete Endpoint 1 (`FriParams.compact400KBBalanced`, `v6ZkParams`, `BLAKE3-256` `Digest`)
unconditional unique-decoding ROM soundness of `Stark.verifyZk`** over `GoldilocksExt3`. -/
theorem soundness_verifyZk_compact400KBBalanced_ud (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (saltK : Salt16 → Fp3Model)
    {δ : ℝ} (hδ : 0 ≤ δ) (hrate : 2 * δ + 1 / 16 < 1)
    (hcirc : sys.circuits.size = 1) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hmax : 27 ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (htwo : sys.maxLogDegree ≤ 32) (hfslots : fslotsBoundZk sys 3 4 ≤ fslots)
    (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAns Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptZk Goldilocks GoldilocksExt3 Digest) :
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    prob (fun out l =>
        ∃ f : ∀ x, STAns Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            verifyZkAccepts starkModel sys (v6ZkParams FriParams.compact400KBBalanced) saltK f
              (attempt out.1) = true ∧
            CoveredZk B (attempt out.1) ∧
            ViolatesZk starkModel sys (1 - δ) (v6ZkParams FriParams.compact400KBBalanced) l f
              (attempt out.1))
      (experimentZkStark starkModel sys hcap (v6ZkParams FriParams.compact400KBBalanced) saltK adv
        attempt) [] ≤
      (Q + shardQueriesPruned sys 32 : ℕ) * starkErrZkUd starkModel sys B 4 δ +
        ((B.shards + 1) * maxRounds Goldilocks + 3) *
          (Q + shardQueriesPruned sys 32 : ℕ) *
          ((Q + shardQueriesPruned sys 32 : ℕ) - 1) /
            (2 * (2 : ℝ) ^ 256) := by
  intro hcap
  have h := soundness_verifyZk_oneCircuit_ud starkModel sys hcap
    (v6ZkParams FriParams.compact400KBBalanced) saltK B hδ
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; linarith)
    hcirc hfixed hheightOk hmax hshards hN (Fp3Model.natCast_inj_le hNp) htwo hfslots
    (by rw [hfri]; exact hslots)
    (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega)
    hwidth hadv attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end Ep1Zk

end CertiFri.P3.GoldilocksExt3
