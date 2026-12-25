import CryptixProofs.CertiFRI.Exec.Stark.ExtractOneShardPlain
import CryptixProofs.CertiFRI.Exec.Stark.BaseFieldStatement

/-!
# The one-shard extraction is base-valued and gives base-field tables

The committed words of a shard are base-valued: every column, the lookup and quotient columns
included, is committed as base-field columns (`circWord_baseRows_mem`). A member of the shard ball
agrees with these words on the pullbacks `M.shift * a ^ 2 ^ gap` of a dense set `A` of the top
subgroup. The pullback map is at most `2 ^ gap`-to-one (its fibres are roots of
`X ^ 2 ^ gap - C c`), so the agreement points of a circuit of height `2 ^ k` number more than
`2 ^ k` as soon as `1 < θ · 2 ^ lb`; they are base points with base values, and a polynomial of
degree at most `2 ^ k` through them has base-field coefficients (`coeff_mem_subfield_of_eval_mem`).
So the extracted tuples are base-valued (`TuplesBase`), and, with the plain statement, their
stage-1 projections are read off base-field tables on which every zero vanishes over any ring
reading `F` (`exists_stageOneTables`): an execution over the base field.

## Main results

* `inShardBall_coeff_mem_base`: every coordinate of every member of the shard ball under
  base-field rows has base-field coefficients.
* `tuplesBase_oneShardTuple`: the family of a member of the shard ball is base-valued.
* `knowledge_tensorFixed_fieldPlainBase_unique_sq`, `knowledge_tensorFixedMulti_fieldPlainBase_unique_sq`:
  the probability that the verifier accepts
  while the extraction has no base-field tables satisfying the plain field statement of one shard
  (`FieldWitnessPlain` and `StageOneTables`, the body of `BatchStatementHoldsFieldPlainBase` at
  the bounds of one shard), or its stage-1 tuple is not determined by the openings, is at most
  the bound of `knowledge_tensorFixed_fieldPlain_unique_sq`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## Members of the shard ball are base-valued -/

section Ball

variable (M : StarkModel F EF K)

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The pullback map is at most `2 ^ gap`-to-one**: the points `x` with
`M.shift * x ^ 2 ^ gap = c` are roots of `X ^ 2 ^ gap - C (M.shift⁻¹ * c)`. -/
theorem card_filter_shift_pow_le (A : Finset K) (gap : ℕ) (c : K) :
    (A.filter fun x => M.shift * x ^ 2 ^ gap = c).card ≤ 2 ^ gap := by
  classical
  set P : K[X] := X ^ 2 ^ gap - C (M.shift⁻¹ * c) with hP
  have hne : P ≠ 0 := X_pow_sub_C_ne_zero (Nat.two_pow_pos gap) _
  have hsub : (A.filter fun x => M.shift * x ^ 2 ^ gap = c) ⊆ P.roots.toFinset := by
    intro x hx
    have hx' : M.shift * x ^ 2 ^ gap = c := (Finset.mem_filter.mp hx).2
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, hP, eval_sub, eval_pow, eval_X,
      eval_C, ← hx', ← mul_assoc, inv_mul_cancel₀ (show M.shift ≠ 0 from M.shift_ne), one_mul,
      sub_self]
  calc (A.filter fun x => M.shift * x ^ 2 ^ gap = c).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ = 2 ^ gap := natDegree_X_pow_sub_C _

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **Every member of the shard ball under base-field rows has base-field coefficients**, on
every coordinate of every active circuit, when the top height exists in the field and
`1 < θ * 2 ^ lb`. -/
theorem inShardBall_coeff_mem_base {sys : System F D} {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {θ : ℝ}
    {W : Circuit F → ℕ} {U : ShardTuple sys active W K}
    (hU : InShardBall M sys (M.baseRows com) active logDegrees stage1 stage2 quot θ W U)
    (htwo : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup)
    (i : Fin (activeIndices active).length)
    (j : Fin (W (sys.circuits.getD (activeIndices active)[i] default))) (n : ℕ) :
    (U i j).coeff n ∈ Set.range M.base.toModel := by
  classical
  have hp := getElem_mem_zipIdx (activeIndices active) i
  obtain ⟨hdeg, A, hAsub, hcard, hagree⟩ := hU
  set lb := sys.fri.logBlowup with hlb
  set H := logMaxHeight lb (starkShape sys M.extData.d active logDegrees) with hHdef
  set k := logDegrees.getD i.val 0 with hkdef
  have hkH : k + lb ≤ H := height_le_logMaxHeight_of_mem (d := M.extData.d) hp
  set gap := H - (k + lb) with hgap
  have hsum : k + gap = H - lb := by omega
  rw [M.card_subgroup htwo] at hcard
  have hAcard : 2 ^ (H - lb) + 1 ≤ A.card := by
    have h1 : ((2 ^ (H - lb) : ℕ) : ℝ) < A.card := by
      have h2 : ((2 : ℝ) ^ H) = (2 : ℝ) ^ (H - lb) * 2 ^ lb := by
        rw [← pow_add, Nat.sub_add_cancel ((Nat.le_add_left lb k).trans hkH)]
      push_cast at hcard ⊢
      rw [h2] at hcard
      have h3 : (2 : ℝ) ^ (H - lb) < θ * ((2 : ℝ) ^ (H - lb) * 2 ^ lb) := by
        have hpos : (0 : ℝ) < 2 ^ (H - lb) := by positivity
        nlinarith
      linarith
    exact_mod_cast h1
  -- the agreement points of the circuit
  set S := A.image fun a => M.shift * a ^ 2 ^ gap with hS
  have hmul : A.card ≤ 2 ^ gap * S.card :=
    Finset.card_le_mul_card_image A (2 ^ gap) fun c _ => card_filter_shift_pow_le M A gap c
  have hScard : 2 ^ k + 1 ≤ S.card := by
    by_contra hlt
    have hle : S.card ≤ 2 ^ k := by omega
    have h1 : 2 ^ gap * S.card ≤ 2 ^ gap * 2 ^ k := Nat.mul_le_mul_left _ hle
    have h2 : 2 ^ gap * 2 ^ k = 2 ^ (H - lb) := by rw [← pow_add, Nat.add_comm, hsum]
    omega
  refine mem_baseField.mp (coeff_mem_subfield_of_eval_mem (baseField M) (s := S)
    ((hdeg i j).trans_le (by exact_mod_cast hScard)) (fun x hx => ?_) (fun x hx => ?_) n)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact mem_baseField_of_mem_coset M (shift_mul_pow_mem_coset M htwo hkH (hAsub ha))
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have h : circWord M sys (M.baseRows com) active logDegrees stage1 stage2 quot
        ((activeIndices active)[i], i.val) j (M.shift * a ^ 2 ^ gap) =
        (U i j).eval (M.shift * a ^ 2 ^ gap) := hagree a ha i j
    rw [← h]
    exact circWord_baseRows_mem M sys com active logDegrees stage1 stage2 quot _ _ _

end Ball

/-! ## The extracted family is base-valued -/

section Family

variable {M : StarkModel F EF K} {sys : System F D}

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The family of a member of the shard ball is base-valued**: for a preamble of one shard
with header `hdr`, the family over the pairs (`oneShardTuple`) of the `pre`, `main` and `stage2`
coordinates of a member of the shard ball with quotients under base-field rows has base-field
coefficients. -/
theorem tuplesBase_oneShardTuple {pre : BatchPreamble F D} {hdr : ShardHeader F D}
    (hhdr : pre.headers = #[hdr]) {com : Compiled.Committed K D} {stage2 quot : D} {θ : ℝ}
    {W : ShardTuple sys hdr.active (fun c => w12 c + qwOf M c) K}
    (hW : InShardBall M sys (M.baseRows com) hdr.active hdr.logDegrees hdr.stage1Commit stage2
      quot θ (fun c => w12 c + qwOf M c) W)
    (htwo : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d hdr.active hdr.logDegrees)
      ≤ TwoAdicOps.twoAdicity (F := F))
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup) :
    TuplesBase M pre (oneShardTuple sys hdr (projShard12 M sys W)) := by
  intro q hq j n
  obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr hq
  rw [oneShardTuple_pair]
  exact inShardBall_coeff_mem_base M hW htwo hθ i _ n

end Family

/-! ## Knowledge soundness with base-field tables -/

section Main

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)

/-- **The extraction is an execution over the base field**: the stage-1 projections of the
extracted family satisfy the plain field statement of one shard (`FieldWitnessPlain` at
`oneShardBounds`) and are read off base-field tables, through `ι`, on which every zero vanishes
(`StageOneTables`); and the extracted stage-1 tuple is determined by the log and the openings. -/
def ExtractedOneShardFieldPlainBaseValid {R : Type} [CommRing R] (ι : F → R) (B : BatchBounds)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : D × BAttemptPruned F EF D) : Prop :=
  (∃ t : ℕ × ShardHeader F D × (ℕ × ℕ) → ℕ → ℕ → F,
    FieldWitnessPlain M sys T (oneShardBounds sys B) a.2.preamble
        (fun h p => projTuple1 _ (extractOneShard s₀ M sys T θ l a h p)) ∧
      StageOneTables M sys T ι a.2.preamble
        (fun h p => projTuple1 _ (extractOneShard s₀ M sys T θ l a h p)) t) ∧
    ExtractedStageOneUnique s₀ M sys T θ l a

/-- **Knowledge soundness of the one-shard verifier for a key generated from fixed traces, with
base-field tables.** The hypotheses of `knowledge_tensorFixed_fieldPlain_unique_sq`, and a ring
`R` reading `F` through `ι` and mapped injectively into `K` by `φ` with
`φ (ι a) = M.base.toModel a`: the probability that the verifier accepts while the extraction is
not an execution over the base field (`ExtractedOneShardFieldPlainBaseValid`) is at most the
bound of `knowledge_tensorFixed_fieldPlain_unique_sq`. -/
theorem knowledge_tensorFixed_fieldPlainBase_unique_sq [Fintype K] [Fintype D] [Nonempty D]
    {R : Type} [CommRing R] {ι : F → R} {φ : R →+* K} (hφ : Function.Injective φ)
    (hι : ∀ a, φ (ι a) = M.base.toModel a)
    (B : BatchBounds) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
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
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M (sys.withFixedCommit d)))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M (sys.withFixedCommit d) hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B.toBounds L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOk sys T = true) (hplainC : Admissible.constraintsPlainOk sys = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedAccepts s₀ M sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ ExtractedOneShardFieldPlainBaseValid s₀ M sys T θ ι B l (attempt out.1))
      (batchExperimentTensorFixed s₀ M sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
      hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  refine (prob_mono (fun out l ⟨hex, hcov, hnot⟩ => ⟨hex, hcov, fun hv => hnot ⟨?_, hv.2⟩⟩)
    _ _).trans
    (knowledge_tensorFixed_fieldPlain_unique_sq s₀ M sys T θ B hplain h2 hfixed hheightOk htwo
      hshards1 hN hcast hlb hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
      hT hplainC hadv hadvS attempt)
  obtain ⟨f, -, hacc⟩ := hex
  simp only [tensorFixedAccepts, Bool.and_eq_true] at hacc
  obtain ⟨hdr, proof, hh, hp, hhdr1, hpre', -⟩ :=
    oneShard_of_batchTensorPrunedAccepts (M := M) (sys := sys.withFixedCommit (attempt out.1).1)
      hshards1 hacc.2 hcov
  obtain ⟨-, hdr', proof', -, hh', hp', hball, -⟩ := hv.2
  rw [hh] at hh'
  rw [hp] at hp'
  cases hh'
  cases hp'
  have hok : HeaderOk (sys.withFixedCommit (attempt out.1).1) B.toBounds hdr :=
    hpre'.header hdr (by rw [hhdr1]; simp)
  have htwoH : logMaxHeight sys.fri.logBlowup
      (starkShape (sys.withFixedCommit (attempt out.1).1) M.extData.d hdr.active hdr.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk (M := M) (sys := sys.withFixedCommit (attempt out.1).1)
      hheightOk hok).trans htwo
  have hext : extractOneShard s₀ M sys T θ l (attempt out.1) =
      oneShardTuple (sys.withFixedCommit (attempt out.1).1) hdr
        (projShard12 M (sys.withFixedCommit (attempt out.1).1)
          (extractOneShardTuple s₀ M sys T θ l (attempt out.1) hdr proof)) := by
    unfold extractOneShard; rw [hh, hp]
  have hbase : TuplesBase M (attempt out.1).2.preamble
      (extractOneShard s₀ M sys T θ l (attempt out.1)) := by
    rw [hext]
    exact tuplesBase_oneShardTuple hhdr1 hball htwoH hθ
  have hplainW := hv.1
  obtain ⟨-, hfix, hzero, -, -⟩ := hplainW
  have htwoP : ∀ q ∈ shardPairs (attempt out.1).2.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := F) := by
    intro q hq
    obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr1 hq
    exact (hok.logDegree_le _).trans ((Nat.le_add_right _ _).trans htwo)
  obtain ⟨t, ht⟩ := exists_stageOneTables (T := T) hφ hι hbase.proj hfix hzero htwoP
  exact ⟨t, hv.1, ht⟩

end Main

section MainMulti

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ)

/-- **The extraction is an execution over the base field**: the stage-1 projections of the
extracted family satisfy the plain field statement of one shard (`FieldWitnessPlain` at
`oneShardBounds`) and are read off base-field tables, through `ι`, on which every zero vanishes
(`StageOneTables`); and the extracted stage-1 tuple is determined by the log and the openings. -/
def ExtractedOneShardFieldPlainBaseValidMulti {R : Type} [CommRing R] (ι : F → R) (B : BatchBounds)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (a : D × BAttemptPruned F EF D) : Prop :=
  (∃ t : ℕ × ShardHeader F D × (ℕ × ℕ) → ℕ → ℕ → F,
    FieldWitnessPlain M sys T (oneShardBounds sys B) a.2.preamble
        (fun h p => projTuple1 _ (extractOneShardMulti s₀ M sys T θ l a h p)) ∧
      StageOneTables M sys T ι a.2.preamble
        (fun h p => projTuple1 _ (extractOneShardMulti s₀ M sys T θ l a h p)) t) ∧
    ExtractedStageOneUniqueMulti s₀ M sys T θ l a

/-- **Knowledge soundness of the one-shard variable-arity verifier for a key generated from fixed traces, with
base-field tables.** The hypotheses of `knowledge_tensorFixedMulti_fieldPlain_unique_sq`, and a ring
`R` reading `F` through `ι` and mapped injectively into `K` by `φ` with
`φ (ι a) = M.base.toModel a`: the probability that the verifier accepts while the extraction is
not an execution over the base field (`ExtractedOneShardFieldPlainBaseValidMulti`) is at most the
bound of `knowledge_tensorFixedMulti_fieldPlain_unique_sq`. -/
theorem knowledge_tensorFixedMulti_fieldPlainBase_unique_sq [Fintype K] [Fintype D] [Nonempty D]
    {R : Type} [CommRing R] {ι : F → R} {φ : R →+* K} (hφ : Function.Injective φ)
    (hι : ∀ a, φ (ι a) = M.base.toModel a)
    (B : BatchBounds) (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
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
    (hT : fixedTraceOk sys T = true) (hplainC : Admissible.constraintsPlainOk sys = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l =>
        (∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            tensorFixedMultiAccepts s₀ M sys T f (attempt out.1) = true) ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ ExtractedOneShardFieldPlainBaseValidMulti s₀ M sys T θ ι B l (attempt out.1))
      (batchExperimentTensorMultiFixed s₀ M sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
      hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  refine (prob_mono (fun out l ⟨hex, hcov, hnot⟩ => ⟨hex, hcov, fun hv => hnot ⟨?_, hv.2⟩⟩)
    _ _).trans
    (knowledge_tensorFixedMulti_fieldPlain_unique_sq s₀ M sys T hcap θ B hplain h2 hfixed
      hheightOk htwo
      hshards1 hN hcast hlb hθ0 hθ1 hgap hL hεpcs hfslots hslots hcommit hquery hwidth hpcs hε h0
      hT hplainC hadv hadvS attempt)
  obtain ⟨f, -, hacc⟩ := hex
  simp only [tensorFixedMultiAccepts, Bool.and_eq_true] at hacc
  obtain ⟨hdr, proof, hh, hp, hhdr1, hpre', -⟩ :=
    oneShard_of_batchTensorMultiArityPrunedAccepts (M := M) (sys := sys.withFixedCommit (attempt out.1).1)
      hshards1 hacc.2 hcov
  obtain ⟨-, hdr', proof', -, hh', hp', hball, -⟩ := hv.2
  rw [hh] at hh'
  rw [hp] at hp'
  cases hh'
  cases hp'
  have hok : HeaderOk (sys.withFixedCommit (attempt out.1).1) B.toBounds hdr :=
    hpre'.header hdr (by rw [hhdr1]; simp)
  have htwoH : logMaxHeight sys.fri.logBlowup
      (starkShape (sys.withFixedCommit (attempt out.1).1) M.extData.d hdr.active hdr.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk (M := M) (sys := sys.withFixedCommit (attempt out.1).1)
      hheightOk hok).trans htwo
  have hext : extractOneShardMulti s₀ M sys T θ l (attempt out.1) =
      oneShardTuple (sys.withFixedCommit (attempt out.1).1) hdr
        (projShard12 M (sys.withFixedCommit (attempt out.1).1)
          (extractOneShardTupleMulti s₀ M sys T θ l (attempt out.1) hdr proof)) := by
    unfold extractOneShardMulti; rw [hh, hp]
  have hbase : TuplesBase M (attempt out.1).2.preamble
      (extractOneShardMulti s₀ M sys T θ l (attempt out.1)) := by
    rw [hext]
    exact tuplesBase_oneShardTuple hhdr1 hball htwoH hθ
  have hplainW := hv.1
  obtain ⟨-, hfix, hzero, -, -⟩ := hplainW
  have htwoP : ∀ q ∈ shardPairs (attempt out.1).2.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := F) := by
    intro q hq
    obtain ⟨i, rfl⟩ := exists_eq_of_mem_shardPairs hhdr1 hq
    exact (hok.logDegree_le _).trans ((Nat.le_add_right _ _).trans htwo)
  obtain ⟨t, ht⟩ := exists_stageOneTables (T := T) hφ hι hbase.proj hfix hzero htwoP
  exact ⟨t, hv.1, ht⟩

end MainMulti

end Cryptix.CertiFRI.Exec.Stark
