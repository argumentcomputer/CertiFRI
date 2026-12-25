import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShard
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorJohnsonOpenMulti
import CryptixProofs.CertiFRI.Exec.Stark.OneShardFamilyMulti

/-!
# Straight-line extraction for the one-shard verifier with a generated key (variable arity)

The variable-arity counterpart of `Exec/Stark/ExtractOneShard.lean`, for the one-shard tensor
verifier with variable-arity folding (`tensorFixedMultiAccepts`,
`Exec/Stark/OneShardFamilyMulti.lean`). The selection rule is the same: from the log and the
attempt, the out-of-domain point of the run of the verifier (`extractZetaOneShardMulti`), and the
member of the shard ball with quotients, under the committed rows of the log, that opens to the
values of the proof at that point (`openSelect`). The refined state function is
`sdoomedTensorMultiJ1O`, with the round errors `roundErrJ1O`.

## Main results

* `extractOneShardMulti`: the extractor.
* `knowledge_tensorFixedMulti_field_unique_sq`: knowledge soundness with balance in the field and
  the stage-1 tuple determined by the openings.
* `knowledge_tensorFixedMulti_unique_sq`, `knowledge_tensorFixedMulti_sq`: the same for the
  statement of one shard, under the checks of integer balance.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## The keyed family -/

section Family

variable (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ)
  (B : Bounds) (N : ℕ)

/-- **The refined variable-arity single-shard state functions of the systems
`sys.withFixedCommit d`.** -/
def sdoomedTensorMultiJ1OFam (d : D) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  sdoomedTensorMultiJ1O M (sys.withFixedCommit d) hcap (batchVariant (sys.withFixedCommit d) B N)
    θ B msgs chals

omit [DecidableEq F] [DecidableEq EF] in
/-- The refined variable-arity state functions of a family of fixed-trace commitments are keyed
by `fixedKeyOf`. -/
theorem keyedFamily_sdoomedTensorMultiJ1O :
    KeyedFamily (sdoomedTensorMultiJ1OFam (fslots := fslots) (slots := slots) (width := width)
      M sys hcap θ B N) (fixedKeyOf (EF := EF) sys) where
  nil := fixedKeyOf_nil sys
  vacuous _ _ _ hk := fun _ hdec _ => absurd (fixedKeyOf_of_dec0 sys B N hdec) hk

/-- **Bad logs of the refined variable-arity family, charging the squeeze queries.** -/
theorem prob_not_goodLogTensorMultiJ1OFam_le_sq [Fintype K] [Fintype D] [Nonempty D] (s₀ : D)
    (r : ℕ) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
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
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {Nq Ns : ℕ}
    (hc : c.QueryBound Nq) (hcs : c.QueryBoundOn IsSqueezeQ Ns) :
    prob (fun _ l =>
        ¬ GoodLogSponge (doomedAll (sdoomedTensorMultiJ1OFam M sys hcap θ B N)) s₀ r l) c [] ≤
      Ns * εmax + 3 * (Nq : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le_sq h0
    (hstep_doomedAll (keyedFamily_sdoomedTensorMultiJ1O M sys hcap θ B N) h0
      fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorMultiJ1O (sys := sys.withFixedCommit d) (hcap := hcap) hheightOk
          htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth (hpcs d) hlen m
          hd).mono_right (hε msgs.length))
    hc hcs

end Family

/-! ## The extractor -/

section Extractor

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)

open Classical in
/-- **The out-of-domain point read off the log**: that of the run of the verifier on the attempt
`a = (d, batch)` against an oracle that agrees with `l` and accepts `a`, if there is one. -/
noncomputable def extractZetaOneShardMulti (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × BAttemptPruned F EF D) : Option EF :=
  if h : ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
      (∀ x y, l.dlookup x = some y → f x = y) ∧ tensorFixedMultiAccepts s₀ M sys T f a = true then
    some (zetaOfBatchTensorMulti s₀ M (sys.withFixedCommit a.1) (Classical.choose h) a.2)
  else none

/-- **The selected tuple of the shard** for the log `l` and the attempt `a`: the selection by the
openings at the point read off the log, under the committed rows of the log, for the header and
the proof of shard `0`. -/
noncomputable def extractOneShardTupleMulti (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × BAttemptPruned F EF D) (hdr : ShardHeader F D)
    (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) :
    ShardTuple (sys.withFixedCommit a.1) hdr.active (fun c => w12 c + qwOf M c) K :=
  match extractZetaOneShardMulti s₀ M sys T l a with
  | none => fun _ _ => 0
  | some ζ => openSelect M (sys.withFixedCommit a.1) θ (M.baseRows (spongeCommittedRow l)) hdr
      proof ζ

/-- **The extractor for the one-shard verifier with a key generated from the fixed traces `T`**:
from the log `l` and the attempt `a = (d, batch)`, the `pre`, `main` and `stage2` coordinates of
the selected tuple of shard `0`, as a family over the pairs of the preamble. -/
noncomputable def extractOneShardMulti (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × BAttemptPruned F EF D) :
    ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X] :=
  match a.2.preamble.headers[0]?, a.2.proofs[0]? with
  | some hdr, some proof => oneShardTuple (sys.withFixedCommit a.1) hdr
      (projShard12 M (sys.withFixedCommit a.1) (extractOneShardTupleMulti s₀ M sys T θ l a hdr proof))
  | _, _ => fun _ _ _ => 0

variable {s₀ M sys T θ}

/-- The point read off the log, when some oracle that agrees with it accepts: that of an oracle
that agrees with the log and accepts. -/
theorem extractZetaOneShardMulti_spec {l : Log (STAnsSponge F EF D K fslots slots width)}
    {a : D × BAttemptPruned F EF D}
    (h : ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
      (∀ x y, l.dlookup x = some y → f x = y) ∧ tensorFixedMultiAccepts s₀ M sys T f a = true) :
    ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
      (∀ x y, l.dlookup x = some y → f x = y) ∧ tensorFixedMultiAccepts s₀ M sys T f a = true ∧
        extractZetaOneShardMulti s₀ M sys T l a =
          some (zetaOfBatchTensorMulti s₀ M (sys.withFixedCommit a.1) f a.2) := by
  refine ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, ?_⟩
  unfold extractZetaOneShardMulti
  rw [dite_eq_left_of_eq_true (eq_true h)]

/-- **The extractor depends on the log only through its committed rows and the oracles that
agree with it.** -/
theorem extractOneShardMulti_congr {l l' : Log (STAnsSponge F EF D K fslots slots width)}
    (hrows : spongeCommittedRow l = spongeCommittedRow l')
    (hagree : ∀ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
      (∀ x y, l.dlookup x = some y → f x = y) ↔ (∀ x y, l'.dlookup x = some y → f x = y))
    (a : D × BAttemptPruned F EF D) :
    extractOneShardMulti s₀ M sys T θ l a = extractOneShardMulti s₀ M sys T θ l' a := by
  have hz : extractZetaOneShardMulti s₀ M sys T l a = extractZetaOneShardMulti s₀ M sys T l' a := by
    classical
    have hp : (fun f : ∀ x, STAnsSponge F EF D K fslots slots width x =>
        (∀ x y, l.dlookup x = some y → f x = y) ∧ tensorFixedMultiAccepts s₀ M sys T f a = true) =
        (fun f => (∀ x y, l'.dlookup x = some y → f x = y) ∧
          tensorFixedMultiAccepts s₀ M sys T f a = true) :=
      funext fun f => propext (and_congr_left' (hagree f))
    unfold extractZetaOneShardMulti
    exact congrArg (fun P : (∀ x, STAnsSponge F EF D K fslots slots width x) → Prop =>
      if h : ∃ f, P f then
        some (zetaOfBatchTensorMulti s₀ M (sys.withFixedCommit a.1) (Classical.choose h) a.2)
      else none) hp
  unfold extractOneShardMulti extractOneShardTupleMulti
  rw [hz, hrows]

end Extractor
/-! ## What acceptance gives without the log -/

section Accepts

variable {M : StarkModel F EF K} {sys : System F D}

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- **An accepted batch within the bounds of one shard has one header and one proof**, the
header agrees with the proof, and the preamble is within the bounds. -/
theorem oneShard_of_batchTensorMultiArityPrunedAccepts {f : ∀ x, STAns F EF D K fslots slots width x}
    {B : Bounds} (hshards1 : B.shards = 1) {a : BAttemptPruned F EF D}
    (hacc : batchTensorMultiArityPrunedAccepts M sys f a = true) (hcov : BatchCoveredPruned B a) :
    ∃ (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.preamble.headers[0]? = some hdr ∧ a.proofs[0]? = some proof ∧
      a.preamble.headers = #[hdr] ∧ PreOk sys B a.preamble ∧
      Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
      hdr.logDegrees = proof.logDegrees := by
  obtain ⟨hsz, hall⟩ := shardOkTensorMultiArity_of_batchPrunedAccepts M sys hacc
  have hne : a.preamble.headers.size ≠ 0 := by
    have h := hacc
    simp only [batchTensorMultiArityPrunedAccepts, Stark.verifyBatchTensorMultiArity,
      Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact h.1.1
  have hsz1 : a.preamble.headers.size = 1 := by
    have := hcov.shards
    omega
  have h0h : 0 < a.preamble.headers.size := by omega
  have h0p : 0 < a.proofs.size := by omega
  have hhdr : a.preamble.headers[0]? = some a.preamble.headers[0] := Array.getElem?_eq_getElem h0h
  have hproof : a.proofs[0]? = some a.proofs[0] := Array.getElem?_eq_getElem h0p
  obtain ⟨hshape, hactive, -, hlogs, -⟩ := hall 0 _ _ hhdr hproof
  refine ⟨a.preamble.headers[0], a.proofs[0], hhdr, hproof,
    array_eq_singleton_of_size_one' hsz1 hhdr, ?_, hshape, hactive, hlogs⟩
  refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
  obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
  have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
  obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
    hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
  exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.claims h hh).1
    (hcov.claims h hh).2

end Accepts

/-! ## Knowledge soundness -/

section Main

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ)

/-- **The stage-1 tuple of the extraction is determined by the log and the openings**: the point
`ζ` is read off the log, the selected tuple of shard `0` opens to the values of the proof at
`ζ`, and its `pre` and `main` coordinates are the only member of the stage-1 ball of the shard,
under the committed rows of the log, with their values at `ζ`. -/
def ExtractedStageOneUniqueMulti (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × BAttemptPruned F EF D) : Prop :=
  ∃ (ζ : EF) (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
    extractZetaOneShardMulti s₀ M sys T l a = some ζ ∧ a.2.preamble.headers[0]? = some hdr ∧
    a.2.proofs[0]? = some proof ∧
    InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) hdr.active
      hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
      (fun c => w12 c + qwOf M c) (extractOneShardTupleMulti s₀ M sys T θ l a hdr proof) ∧
    OpensTo M (sys.withFixedCommit a.1) hdr.active hdr.logDegrees proof ζ
      (extractOneShardTupleMulti s₀ M sys T θ l a hdr proof) ∧
    ∀ U : ShardTuple (sys.withFixedCommit a.1) hdr.active w01 K,
      InShardBall M (sys.withFixedCommit a.1) (M.baseRows (spongeCommittedRow l)) hdr.active
        hdr.logDegrees hdr.stage1Commit default default θ w01 U →
      (∀ i j, (U i j).eval (M.ext.toModel ζ) =
        (projShard01 (sys.withFixedCommit a.1) (projShard12 M (sys.withFixedCommit a.1)
          (extractOneShardTupleMulti s₀ M sys T θ l a hdr proof)) i j).eval (M.ext.toModel ζ)) →
      U = projShard01 (sys.withFixedCommit a.1) (projShard12 M (sys.withFixedCommit a.1)
        (extractOneShardTupleMulti s₀ M sys T θ l a hdr proof))

/-- **The extraction is valid with balance in the field**: the extracted family is a field
witness of the preamble, and the extracted stage-1 tuple is determined by the log and the
openings. -/
def ExtractedOneShardFieldValidMulti (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × BAttemptPruned F EF D) : Prop :=
  OneShardFieldWitness M sys T a.2.preamble (extractOneShardMulti s₀ M sys T θ l a) ∧
    ExtractedStageOneUniqueMulti s₀ M sys T θ l a

/-- **The extraction is valid**: the extracted family witnesses the statement of one shard
(`StatementWitness` for `oneShardBounds`, whose existence is `OneShardStatementHolds`), and the
extracted stage-1 tuple is determined by the log and the openings. -/
def ExtractedOneShardValidMulti (B : BatchBounds) (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : D × BAttemptPruned F EF D) : Prop :=
  StatementWitness M sys T (oneShardBounds sys B) a.2.preamble (extractOneShardMulti s₀ M sys T θ l a) ∧
    ExtractedStageOneUniqueMulti s₀ M sys T θ l a

/-- **Knowledge soundness of the one-shard verifier for a key generated from fixed traces, with
balance in the field and the stage-1 tuple determined by the openings, charging the squeeze
queries.** Under the hypotheses of `soundness_tensorFixed_sq` without the checks of integer
balance, with the round errors of the refined state function `roundErrJ1O` bounded by `εmax`:
for an adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability
that the verifier accepts an attempt `(d, a)`, `a` within the bounds, while the extraction from
the final log is not valid (`ExtractedOneShardFieldValidMulti`), is at most
`(Qs + B.shards * shardQ) * εmax + 3 * (Q + B.shards * shardQ + fixedRootQueries) ^ 2 / (2 |D|)`,
`shardQ = shardQueriesPrunedSponge`. -/
theorem knowledge_tensorFixedMulti_field_unique_sq [Fintype K] [Fintype D] [Nonempty D]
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
          ¬ ExtractedOneShardFieldValidMulti s₀ M sys T θ l (attempt out.1))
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
  rintro out l hout ⟨hex, hcov, hnot⟩ hgood
  obtain ⟨f, hf, hacc0, hz⟩ := extractZetaOneShardMulti_spec hex
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  have hacc := hacc0
  simp only [tensorFixedMultiAccepts, Bool.and_eq_true, beq_iff_eq] at hacc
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
  have hgood' : GoodLogSponge (sdoomedTensorMultiJ1OFam M sys hcap θ B N d) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  -- The shard of the batch.
  obtain ⟨hdr, proof, hh, hp, hhdr1, hpre', hshape, hactive, hlogs⟩ :=
    oneShard_of_batchTensorMultiArityPrunedAccepts (M := M) (sys := sys') hshards1 hacc hcov
  have hok' : HeaderOk sys' B hdr := hpre'.header hdr (by rw [hhdr1]; simp)
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (starkShape sys' M.extData.d hdr.active hdr.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk (M := M) (sys := sys') hheightOk hok').trans htwo
  obtain ⟨hex1, hok, hsep⟩ := verifyBatchTensorMultiArityPrunedSpongeJ1O_good s₀ M sys' hcap θ B hplain h2
    hfixed hheightOk ((Nat.le_add_right _ _).trans htwo) hshards1
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hlb hθρ hgood' hf
    pa hcomp hacc hcov hdr proof hh hp
  set ζ := zetaOfBatchTensorMulti s₀ M sys' f pa
  set W := extractOneShardTupleMulti s₀ M sys T θ l (attempt a) hdr proof with hWdef
  have hW : W = openSelect M sys' θ (M.baseRows (spongeCommittedRow l)) hdr proof ζ := by
    rw [hWdef]; unfold extractOneShardTupleMulti; rw [hz]
  obtain ⟨hWball, hWopen⟩ := openSelect_spec hex1
  rw [← hW] at hWball hWopen
  obtain ⟨hcons, hbal⟩ := hok W hWball hWopen
  have hext : extractOneShardMulti s₀ M sys T θ l (attempt a) =
      oneShardTuple sys' hdr (projShard12 M sys' W) := by
    rw [hWdef]; unfold extractOneShardMulti; rw [hh, hp]
  have hU0 : InShardBall M sys' (M.baseRows (spongeCommittedRow l)) hdr.active hdr.logDegrees
      hdr.stage1Commit default default θ w01 (projShard01 sys' (projShard12 M sys' W)) :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp
      (inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega)
        (inShardBall_projShardLE (fun c => Nat.le_add_right (w12 c) (qwOf M c)) hWball))
  refine hnot ⟨?_, ζ, hdr, proof, hz, hh, hp, hWball, hWopen,
    fun U hU hev => hsep U _ hU hU0 hev⟩
  rw [hext]
  refine oneShardFieldWitness_of_tuple (sys := sys') hhdr1 (fun i j => hWball.1 i _)
    (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_shapeOk hshape hactive hlogs) htwoH hθ hWball i hfix _ hj) hcons hbal

/-- **Knowledge soundness of the one-shard verifier for a key generated from fixed traces, with
the stage-1 tuple determined by the openings, charging the squeeze queries.** Under the
hypotheses of `knowledge_tensorFixedMulti_field_unique_sq` and the checks of integer balance for one
shard (`oneShardBalanceKeyOk`) in characteristic `char`, the probability that the verifier
accepts an attempt `(d, a)`, `a` within the bounds with claims and messages that pass
`statementOk`, while the extraction is not valid (`ExtractedOneShardValidMulti`: the extracted family
witnesses `OneShardStatementHolds`), is at most the same bound. -/
theorem knowledge_tensorFixedMulti_unique_sq [Fintype K] [Fintype D] [Nonempty D] {char : ℕ}
    [CharP K char] (B : BatchBounds) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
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
    (hε : ∀ i, roundErrJ1O M sys B.toBounds L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hkey : oneShardBalanceKeyOk char B sys = true) (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ M sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.preamble)
            (attempt out.1).2.preamble.messages = true ∧
          ¬ ExtractedOneShardValidMulti s₀ M sys T θ B l (attempt out.1))
      (batchExperimentTensorMultiFixed s₀ M sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono (fun out l ⟨hex, hcov, hstmt, hnot⟩ => ⟨hex, hcov, fun hv => hnot ⟨?_, hv.2⟩⟩)
    _ _).trans
    (knowledge_tensorFixedMulti_field_unique_sq s₀ M sys T hcap θ B.toBounds hplain h2 hfixed
      hheightOk htwo
      hshards1 hN hcast hlb hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
      hT hadv hadvS attempt)
  obtain ⟨f, -, hacc⟩ := hex
  simp only [tensorFixedMultiAccepts, Bool.and_eq_true] at hacc
  obtain ⟨hdr, -, -, -, hhdr1, hpre', -⟩ :=
    oneShard_of_batchTensorMultiArityPrunedAccepts (M := M) (sys := sys.withFixedCommit (attempt out.1).1)
      hshards1 hacc.2 hcov
  have hpre : PreOk sys B.toBounds (attempt out.1).2.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  exact statementWitness_of_fieldWitness hpre hhdr1 hv.1 hkey hstmt

/-- **Knowledge soundness of the one-shard verifier for a key generated from fixed traces.** The
probability that the verifier accepts while the extracted family does not witness the statement
of one shard is at most the bound of `knowledge_tensorFixedMulti_unique_sq`. -/
theorem knowledge_tensorFixedMulti_sq [Fintype K] [Fintype D] [Nonempty D] {char : ℕ}
    [CharP K char] (B : BatchBounds) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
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
    (hε : ∀ i, roundErrJ1O M sys B.toBounds L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hkey : oneShardBalanceKeyOk char B sys = true) (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ M sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.preamble)
            (attempt out.1).2.preamble.messages = true ∧
          ¬ StatementWitness M sys T (oneShardBounds sys B) (attempt out.1).2.preamble
            (extractOneShardMulti s₀ M sys T θ l (attempt out.1)))
      (batchExperimentTensorMultiFixed s₀ M sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  (prob_mono (fun _ _ ⟨hacc, hcov, hstmt, hnot⟩ => ⟨hacc, hcov, hstmt, fun h => hnot h.1⟩) _ _).trans
    (knowledge_tensorFixedMulti_unique_sq s₀ M sys T hcap θ B hplain h2 hfixed hheightOk htwo
      hshards1 hN
      hcast hlb hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0 hkey hT hadv
      hadvS attempt)

end Main

end Cryptix.CertiFRI.Exec.Stark
