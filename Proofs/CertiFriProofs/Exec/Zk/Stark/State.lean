import CertiFriProofs.Exec.Zk.Stark.View
import CertiFriProofs.Exec.Zk.Stark.Link

/-!
# State function and round-by-round soundness of the `v6-zk` STARK

The `v6-zk` counterpart of `Exec/MultiArity/StarkState.lean` §4–§5 (multi-arity
tensor-batched opening protocol), for proofs with one active circuit. What
changes:

* the shape of a shard is `ShardView.shapeZk` (doubled domains, the quotient of
  `2 * quotientDegreeZk` chunks, the randomizer), and its points
  `shapePointsZk`;
* the committed rows are read from the augmented (salted) trees (`augCom`),
  both the claims of round `0` and the words of the folding rounds;
* the constraint, out-of-domain and coset predicates are the `v6-zk` ones of
  `Exec/Zk/Stark/Shard.lean`, and the round errors `roundErrZk` use
  `zetaBoundZk` and `cosetBoundZk` at `sys.maxLogDegree`;
* the executable checks are `CheckZk` (shape, `masked = false`, the `v6-zk`
  constraint and out-of-domain checks).

The rounds of the lookup challenges are those of `v6`, unchanged.

* `sdoomedZk`, `sdoomedZk_nil`, `rbrSound_sdoomedZk` (any opening-protocol
  error `εpcs`: Johnson-ready), `rbrSound_sdoomedZk_ud`.
* `good_of_sdoomedZkL`: an accepted doomed transcript has no failing
  constraint (`claimsFail_of_zetaFailZk`).
* `GoodLogZk`, `prob_not_goodLogZk_le`.
-/

namespace CertiFri.Exec.Stark

open CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri CertiFri.Oracle CertiFri.PcsRbr
  OracleComp Polynomial
open CertiFri.Compiled (augCom)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]

/-- The error of each round of a `v6-zk` shard: the two lookup challenges and
the constraint challenge as in `v6`, the out-of-domain point with the `v6-zk`
bounds, and the rounds of the opening protocol. -/
noncomputable def roundErrZk [Fintype K] (M : StarkModel F EF K) (sys : System F D) (B : Bounds)
    (εpcs : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then (2 * itemBound sys B : ℕ) / Fintype.card K
  else if i = 1 then (2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K
  else if i = 2 then (constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K
  else if i = 3 then
    ((zetaBoundZk sys sys.maxLogDegree + cosetBoundZk sys sys.maxLogDegree : ℕ) : ℝ) /
      Fintype.card K
  else εpcs

/-! ## 4. Multi-arity tensor STARK state function (`sdoomedZk`) -/

section StateTensorMulti

variable {fslots slots width : ℕ} (M : StarkModel F EF K) (sys : System F D)
  (hcap : 0 < sys.fri.maxLogArity) (V : Variant F EF D) (θ : ℝ) (zp : ZkParams) (B : Bounds)
  (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))

variable {M sys θ zp}

/-- Round-`k` message of the multi-arity opening protocol of a shard, read off a tensor
STARK chain. -/
noncomputable def pcsMsgMultiZk {v : ShardView F EF D K} (hs : SupportedZk M sys θ zp v)
    (hcap : 0 < sys.fri.maxLogArity) :
    ℕ → PcsRbr.Msg K (hs.paramsMulti hcap).numClaims
  | 0 => (hs.paramsMulti hcap).read 0
      (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp) (scheduleOfShape sys.fri (v.shapeZk M sys zp))
        (firstMessage (v.commitments sys) (shapePointsZk (F := F) (v.shapeZk M sys zp) (rep M v.ζ))
          (valuesOf msgs)))
      (augCom (M.baseRows (comOf sys v msgs)))
  | k + 1 => (hs.paramsMulti hcap).read (k + 1)
      (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp) (scheduleOfShape sys.fri (v.shapeZk M sys zp))
        (rawAt msgs (4 + (k + 1))))
      (augCom (comAt msgs (4 + (k + 1))))

/-- The first `j` rounds of the multi-arity tensor-batched opening protocol of a shard,
read off a tensor STARK chain. -/
noncomputable def pcsTTensorMultiZk {v : ShardView F EF D K} (hs : SupportedZk M sys θ zp v)
    (hcap : 0 < sys.fri.maxLogArity) :
    (j : ℕ) → Transcript (PcsRbr.Msg K (hs.paramsMulti hcap).numClaims)
      (GrindChal (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp)))
        (ChalTensorMulti (hs.paramsMulti hcap).ldt (maxWidth (v.shapeZk M sys zp))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys zp))
          (hs.paramsMulti hcap).queries)) j
  | 0 => .nil
  | j + 1 => (pcsTTensorMultiZk hs hcap j).snoc (pcsMsgMultiZk msgs hs hcap j)
      (pcsChalTensorMulti (hs.paramsMulti hcap) (maxWidth (v.shapeZk M sys zp))
        (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys zp))
        (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp))) j (tAnsAt chals (4 + j)))

/-- The multi-arity tensor-batched opening protocol of a shard is in its doomed state. -/
def PcsDoomedTensorMultiZk {v : ShardView F EF D K} (hs : SupportedZk M sys θ zp v)
    (hcap : 0 < sys.fri.maxLogArity) : Prop :=
  grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp)))
    (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
      (starkTensorCoordMultiZk M sys zp hs hcap) θ (hs.paramsMulti hcap).queries)
    (min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2))
    (pcsTTensorMultiZk msgs chals hs hcap (min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2)))

/-- The part of the multi-arity tensor STARK state function about one shard. -/
def shardDoomedTensorMultiZk {v : ShardView F EF D K} (hs : SupportedZk M sys θ zp v)
    (hcap : 0 < sys.fri.maxLogArity) : Prop :=
  v.CFailZk M sys θ zp (M.baseRows (comOf sys v msgs)) →
    (msgs.length = 3 → v.AFailZk M sys θ zp (M.baseRows (comOf sys v msgs))) ∧
    (4 ≤ msgs.length → (v.ZFailZk M sys θ zp (M.baseRows (comOf sys v msgs)) ∧ v.OffZk M sys zp) ∧
      (5 ≤ msgs.length → v.CheckZk M sys zp (valuesOf msgs) → PcsDoomedTensorMultiZk msgs chals hs hcap))

variable (M sys θ zp)

/-- **The multi-arity tensor STARK state function**, on messages and challenges. -/
def sdoomedZkL : Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    (¬ Balanced (allItemsZk M sys θ zp.randomizerWidth (augCom (M.baseRows (comAt msgs 0))) pre) →
      (1 ≤ msgs.length →
        (balPoly (allItemsZk M sys θ zp.randomizerWidth (augCom (M.baseRows (comAt msgs 0))) pre)).eval
          (C (tFieldAt chals 0)) ≠ 0) ∧
      (2 ≤ msgs.length →
        ((balPoly (allItemsZk M sys θ zp.randomizerWidth (augCom (M.baseRows (comAt msgs 0))) pre)).eval
          (C (tFieldAt chals 0))).eval (tFieldAt chals 1) ≠ 0)) ∧
    (3 ≤ msgs.length → ∀ hdr, pre.headers[V.shard (rawAt msgs 2)]? = some hdr →
      ∀ hs : SupportedZk M sys θ zp (tViewOf M msgs chals hdr),
        shardDoomedTensorMultiZk msgs chals hs hcap)

/-- **The state function of the multi-arity tensor-batched STARK.** -/
def sdoomedZk (i : ℕ)
    (t : Transcript (IMsg F EF D K) (UTensorChal K fslots slots width) i) : Prop :=
  sdoomedZkL M sys hcap V θ zp B t.msgs (chalsOf t)

variable {M sys hcap V θ zp B msgs chals}

private theorem length_chalsOfTM {Msg U : Type} :
    ∀ {i : ℕ} (t : Transcript Msg (fun _ => U) i), (chalsOf t).length = i
  | _, .nil => rfl
  | _, .snoc t _ c => by
    show (chalsOf t ++ [c]).length = _
    rw [List.length_append, length_chalsOfTM t, List.length_singleton]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
private theorem rawAt_append_of_ltTM (m : IMsg F EF D K) {j : ℕ} (hj : j < msgs.length) :
    rawAt (msgs ++ [m]) j = rawAt msgs j := by
  unfold rawAt; rw [List.getElem?_append_left hj]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
private theorem comAt_append_of_ltTM (m : IMsg F EF D K) {j : ℕ} (hj : j < msgs.length) :
    comAt (msgs ++ [m]) j = comAt msgs j := by
  unfold comAt; rw [List.getElem?_append_left hj]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
private theorem rawAt_append_lengthTM (m : IMsg F EF D K) :
    rawAt (msgs ++ [m]) msgs.length = m.1 := by
  unfold rawAt; rw [List.getElem?_concat_length]; rfl

omit [DecidableEq K] in
private theorem tAnsAt_append_of_ltM (c : UTensorAns K fslots slots width) {j : ℕ}
    (hj : j < chals.length) : tAnsAt (chals ++ [c]) j = tAnsAt chals j := by
  unfold tAnsAt; rw [List.getElem?_append_left hj]

omit [DecidableEq K] in
private theorem tAnsAt_append_lengthM (c : UTensorAns K fslots slots width) :
    tAnsAt (chals ++ [c]) chals.length = c := by
  unfold tAnsAt; rw [List.getElem?_concat_length]; rfl

omit [DecidableEq K] in
private theorem tFieldAt_append_of_ltM (c : UTensorAns K fslots slots width) {j : ℕ}
    (hj : j < chals.length) : tFieldAt (chals ++ [c]) j = tFieldAt chals j := by
  unfold tFieldAt; rw [tAnsAt_append_of_ltM c hj]

omit [DecidableEq K] in
private theorem tFieldAt_append_lengthM (c : UTensorAns K fslots slots width) :
    tFieldAt (chals ++ [c]) chals.length = c.field := by
  unfold tFieldAt; rw [tAnsAt_append_lengthM]

omit [DecidableEq K] in
private theorem tFieldAt_append_of_gtM (c : UTensorAns K fslots slots width) {j : ℕ}
    (hj : chals.length < j) : tFieldAt (chals ++ [c]) j = tFieldAt chals j := by
  unfold tFieldAt tAnsAt
  rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega),
    List.getElem?_eq_none (by omega)]

omit [DecidableEq K] [DecidableEq D] in
private theorem tViewOf_append_twoM (hdr : ShardHeader F D) (hc : chals.length = 2)
    (c : UTensorAns K fslots slots width) :
    tViewOf M msgs (chals ++ [c]) hdr = { tViewOf M msgs chals hdr with α := c.field } := by
  have h0 := tFieldAt_append_of_ltM (chals := chals) c (show 0 < chals.length by omega)
  have h1 := tFieldAt_append_of_ltM (chals := chals) c (show 1 < chals.length by omega)
  have h2 : tFieldAt (chals ++ [c]) 2 = c.field := by
    have h := tFieldAt_append_lengthM (chals := chals) c; rwa [hc] at h
  have h3 := tFieldAt_append_of_gtM (chals := chals) c (show chals.length < 3 by omega)
  simp only [tViewOf, h0, h1, h2, h3]

omit [DecidableEq K] [DecidableEq D] in
private theorem tViewOf_append_threeM (hdr : ShardHeader F D) (hm : msgs.length = 3)
    (hc : chals.length = 3) (m : IMsg F EF D K) (c : UTensorAns K fslots slots width) :
    tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr =
      { tViewOf M msgs chals hdr with quot := (digestsIn m.1).getD 0 default, ζ := c.field } := by
  have r2 := rawAt_append_of_ltTM (msgs := msgs) m (show 2 < msgs.length by omega)
  have r3 : rawAt (msgs ++ [m]) 3 = m.1 := by
    have h := rawAt_append_lengthTM (msgs := msgs) m; rwa [hm] at h
  have h0 := tFieldAt_append_of_ltM (chals := chals) c (show 0 < chals.length by omega)
  have h1 := tFieldAt_append_of_ltM (chals := chals) c (show 1 < chals.length by omega)
  have h2 := tFieldAt_append_of_ltM (chals := chals) c (show 2 < chals.length by omega)
  have h3 : tFieldAt (chals ++ [c]) 3 = c.field := by
    have h := tFieldAt_append_lengthM (chals := chals) c; rwa [hc] at h
  simp only [tViewOf, r2, r3, h0, h1, h2, h3]

omit [DecidableEq K] [DecidableEq D] in
private theorem tViewOf_appendM (hdr : ShardHeader F D) (hm : 4 ≤ msgs.length)
    (hc : 4 ≤ chals.length) (m : IMsg F EF D K) (c : UTensorAns K fslots slots width) :
    tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr = tViewOf M msgs chals hdr := by
  have r2 := rawAt_append_of_ltTM (msgs := msgs) m (show 2 < msgs.length by omega)
  have r3 := rawAt_append_of_ltTM (msgs := msgs) m (show 3 < msgs.length by omega)
  have h0 := tFieldAt_append_of_ltM (chals := chals) c (show 0 < chals.length by omega)
  have h1 := tFieldAt_append_of_ltM (chals := chals) c (show 1 < chals.length by omega)
  have h2 := tFieldAt_append_of_ltM (chals := chals) c (show 2 < chals.length by omega)
  have h3 := tFieldAt_append_of_ltM (chals := chals) c (show 3 < chals.length by omega)
  simp only [tViewOf, r2, r3, h0, h1, h2, h3]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
private theorem valuesOf_appendTM (hm : 5 ≤ msgs.length) (m : IMsg F EF D K) :
    valuesOf (msgs ++ [m]) = valuesOf msgs := by
  unfold valuesOf; rw [rawAt_append_of_ltTM (msgs := msgs) m (by omega)]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] in
private theorem comOf_appendTM (sys : System F D) (v : ShardView F EF D K) (hm : 4 ≤ msgs.length)
    (m : IMsg F EF D K) : comOf sys v (msgs ++ [m]) = comOf sys v msgs := by
  unfold comOf
  rw [comAt_append_of_ltTM (msgs := msgs) m (by omega),
    comAt_append_of_ltTM (msgs := msgs) m (by omega),
    comAt_append_of_ltTM (msgs := msgs) m (by omega)]

omit [DecidableEq K] [Inhabited D] [DecidableEq D] in
private theorem baseRows_congrTM (M : StarkModel F EF K) {com com' : Compiled.Committed K D}
    {root : D} (h : com root = com' root) :
    M.baseRows com root = M.baseRows com' root := by
  funext dims mi i; unfold StarkModel.baseRows; rw [h]

omit [Inhabited D] [DecidableEq D] in
private theorem colPoly_congrTM (M : StarkModel F EF K) (lb : ℕ) (θ : ℝ)
    {com com' : Compiled.Committed K D} {root : D} (h : com root = com' root)
    (dims : Array Dimensions) (mi col ht : ℕ) :
    M.colPoly lb θ com root dims mi col ht = M.colPoly lb θ com' root dims mi col ht := by
  unfold StarkModel.colPoly StarkModel.colWord; rw [h]

omit [Inhabited D] [DecidableEq D] in
private theorem rowVals_congrTM {com com' : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} (quot' : D)
    {β γ acc0 : K} {accs : Array K} (h1 : com stage1 = com' stage1)
    (h2 : com stage2 = com' stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    rowValsZk M sys θ zp.randomizerWidth (augCom com) active logDegrees stage1 stage2 quot
        β γ acc0 accs =
      rowValsZk M sys θ zp.randomizerWidth (augCom com') active logDegrees stage1 stage2 quot'
        β γ acc0 accs := by
  have ha : ∀ {root : D}, com root = com' root → augCom com root = augCom com' root :=
    fun h => by unfold augCom; rw [h]
  funext pos ci x
  unfold rowValsZk pointRow
  have hmain : (shardColsZk M sys θ zp.randomizerWidth (augCom com) active logDegrees stage1
      stage2 quot pos ci).main =
      (shardColsZk M sys θ zp.randomizerWidth (augCom com') active logDegrees stage1 stage2 quot'
        pos ci).main :=
    funext fun j => colPoly_congrTM M _ _ (ha h1) _ _ _ _
  have hstage2 : (shardColsZk M sys θ zp.randomizerWidth (augCom com) active logDegrees stage1
      stage2 quot pos ci).stage2 =
      (shardColsZk M sys θ zp.randomizerWidth (augCom com') active logDegrees stage1 stage2 quot'
        pos ci).stage2 :=
    funext fun j => colPoly_congrTM M _ _ (ha h2) _ _ _ _
  have hpre : (shardColsZk M sys θ zp.randomizerWidth (augCom com) active logDegrees stage1
      stage2 quot pos ci).pre =
      (shardColsZk M sys θ zp.randomizerWidth (augCom com') active logDegrees stage1 stage2 quot'
        pos ci).pre := by
    funext j; unfold shardColsZk; dsimp only
    cases hpc : sys.preprocessedCommit with
    | none => rfl
    | some root => exact colPoly_congrTM M _ _ (ha (h3 root hpc)) _ _ _ _
  rw [hmain, hstage2, hpre]

omit [DecidableEq K] [Inhabited D] in
private theorem baseRows_comOf_appendTM (M : StarkModel F EF K) (sys : System F D)
    (v : ShardView F EF D K) (hm : 3 ≤ msgs.length) (m : IMsg F EF D K) {root : D}
    (hroot : root = v.hdr.stage1Commit ∨ sys.preprocessedCommit = some root ∨ root = v.stage2) :
    M.baseRows (comOf sys v (msgs ++ [m])) root = M.baseRows (comOf sys v msgs) root := by
  refine baseRows_congrTM M ?_
  unfold comOf
  rw [comAt_append_of_ltTM (msgs := msgs) m (by omega),
    comAt_append_of_ltTM (msgs := msgs) m (by omega)]
  by_cases h1 : root = v.hdr.stage1Commit ∨ sys.preprocessedCommit = some root
  · rw [ite_eq_left h1, ite_eq_left h1]
  · have h2 : root = v.stage2 := by tauto
    rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]

private theorem pcsMsgMultiZk_append {v : ShardView F EF D K} (hs : SupportedZk M sys θ zp v)
    (hcap : 0 < sys.fri.maxLogArity) (m : IMsg F EF D K) {k : ℕ} (hk : 4 + k < msgs.length) :
    pcsMsgMultiZk (msgs ++ [m]) hs hcap k = pcsMsgMultiZk msgs hs hcap k := by
  rcases k with _ | k
  · simp only [pcsMsgMultiZk, valuesOf_appendTM (show 5 ≤ msgs.length by omega) m,
      comOf_appendTM sys v (show 4 ≤ msgs.length by omega) m]
  · simp only [pcsMsgMultiZk, rawAt_append_of_ltTM (msgs := msgs) m hk,
      comAt_append_of_ltTM (msgs := msgs) m hk]

private theorem pcsTTensorMultiZk_append {v : ShardView F EF D K} (hs : SupportedZk M sys θ zp v)
    (hcap : 0 < sys.fri.maxLogArity) (m : IMsg F EF D K) (c : UTensorAns K fslots slots width) :
    ∀ j, 4 + j ≤ msgs.length → 4 + j ≤ chals.length →
      pcsTTensorMultiZk (msgs ++ [m]) (chals ++ [c]) hs hcap j = pcsTTensorMultiZk msgs chals hs hcap j
  | 0, _, _ => rfl
  | j + 1, hm, hc => by
    simp only [pcsTTensorMultiZk, pcsTTensorMultiZk_append hs hcap m c j (by omega) (by omega),
      pcsMsgMultiZk_append hs hcap m (show 4 + j < msgs.length by omega),
      tAnsAt_append_of_ltM (chals := chals) c (show 4 + j < chals.length by omega)]

private theorem pcsTTensorMultiZk_append_succ {v : ShardView F EF D K} (hs : SupportedZk M sys θ zp v)
    (hcap : 0 < sys.fri.maxLogArity) (m : IMsg F EF D K) (c : UTensorAns K fslots slots width)
    {j : ℕ} (hm : msgs.length = 4 + j) (hc : chals.length = 4 + j) :
    pcsTTensorMultiZk (msgs ++ [m]) (chals ++ [c]) hs hcap (j + 1) =
      (pcsTTensorMultiZk msgs chals hs hcap j).snoc (pcsMsgMultiZk (msgs ++ [m]) hs hcap j)
        (pcsChalTensorMulti (hs.paramsMulti hcap) (maxWidth (v.shapeZk M sys zp))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys zp))
          (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp))) j c) := by
  have hans : tAnsAt (chals ++ [c]) (4 + j) = c := by
    have h := tAnsAt_append_lengthM (chals := chals) c; rwa [hc] at h
  simp only [pcsTTensorMultiZk, pcsTTensorMultiZk_append (msgs := msgs) (chals := chals) hs hcap m c j
    (by omega) (by omega), hans]

private theorem pcsDoomedTensorMulti_iff {v : ShardView F EF D K} {hs : SupportedZk M sys θ zp v}
    {hcap : 0 < sys.fri.maxLogArity} {n : ℕ}
    (hn : min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2) = n) :
    PcsDoomedTensorMultiZk msgs chals hs hcap ↔
      grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk M sys zp hs hcap) θ (hs.paramsMulti hcap).queries) n
        (pcsTTensorMultiZk msgs chals hs hcap n) := by
  subst hn; rfl

private theorem shardDoomedTensorMultiZk_three {v : ShardView F EF D K} {hs : SupportedZk M sys θ zp v}
    {hcap : 0 < sys.fri.maxLogArity} (hm : msgs.length = 3) :
    shardDoomedTensorMultiZk msgs chals hs hcap ↔
      (v.CFailZk M sys θ zp (M.baseRows (comOf sys v msgs)) →
        v.AFailZk M sys θ zp (M.baseRows (comOf sys v msgs))) := by
  unfold shardDoomedTensorMultiZk
  exact ⟨fun h hcf => (h hcf).1 hm,
    fun h hcf => ⟨fun _ => h hcf, fun h4 => absurd h4 (by omega)⟩⟩

private theorem shardDoomedTensorMultiZk_four {v : ShardView F EF D K} {hs : SupportedZk M sys θ zp v}
    {hcap : 0 < sys.fri.maxLogArity} (hm : msgs.length = 4) :
    shardDoomedTensorMultiZk msgs chals hs hcap ↔
      (v.CFailZk M sys θ zp (M.baseRows (comOf sys v msgs)) →
        v.ZFailZk M sys θ zp (M.baseRows (comOf sys v msgs)) ∧ v.OffZk M sys zp) := by
  unfold shardDoomedTensorMultiZk
  exact ⟨fun h hcf => ((h hcf).2 (by omega)).1,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega),
      fun _ => ⟨h hcf, fun h5 => absurd h5 (by omega)⟩⟩⟩

private theorem shardDoomedTensorMultiZk_of_five_le {v : ShardView F EF D K}
    {hs : SupportedZk M sys θ zp v} {hcap : 0 < sys.fri.maxLogArity} (hm : 5 ≤ msgs.length) :
    shardDoomedTensorMultiZk msgs chals hs hcap ↔
      (v.CFailZk M sys θ zp (M.baseRows (comOf sys v msgs)) →
        (v.ZFailZk M sys θ zp (M.baseRows (comOf sys v msgs)) ∧ v.OffZk M sys zp) ∧
          (v.CheckZk M sys zp (valuesOf msgs) → PcsDoomedTensorMultiZk msgs chals hs hcap)) := by
  unfold shardDoomedTensorMultiZk
  exact ⟨fun h hcf => ⟨((h hcf).2 (by omega)).1, ((h hcf).2 (by omega)).2 hm⟩,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega), fun _ => ⟨(h hcf).1, fun _ => (h hcf).2⟩⟩⟩

/-! ### Round-by-round soundness of `sdoomedZk` -/

private theorem fractionLE_beta_roundTM [Fintype K] (hfpos : 0 < fslots) (m : IMsg F EF D K) :
    FractionLE (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedZkL M sys hcap V θ zp B [m] [c])
      ((2 * itemBound sys B : ℕ) / Fintype.card K) := by
  have h0 : (0 : ℝ) ≤ (2 * itemBound sys B : ℕ) / Fintype.card K := by positivity
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) _ :=
    FractionLE.false.mono_right h0
  have hraw : rawAt [m] 0 = m.1 := rfl
  rcases hdec : V.dec0 m.1 with _ | pre
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
  by_cases hgood : PreOk sys B pre ∧
      ¬ Balanced (allItemsZk M sys θ zp.randomizerWidth (augCom (M.baseRows m.2)) pre)
  · refine ((fractionLE_tensorField hfpos (fractionLE_balPoly_beta hgood.2)).mono_right ?_).mono_left
      fun c hc => ?_
    · exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (length_allItemsZk_le hgood.1))) (Nat.cast_nonneg _)
    · by_contra hne
      refine hc fun pre' hdec' _ => ?_
      rw [hraw, hdec] at hdec'; cases hdec'
      exact ⟨fun _ => ⟨fun _ => hne, fun h => absurd h (by simp)⟩, fun h => absurd h (by simp)⟩
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' hpre' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    exact ⟨fun hb => absurd ⟨hpre', hb⟩ hgood, fun h => absurd h (by simp)⟩

private theorem fractionLE_gamma_roundTM [Fintype K] (hfpos : 0 < fslots)
    (hd : sdoomedZkL M sys hcap V θ zp B msgs chals) (hm : msgs.length = 1)
    (hc : chals.length = 1) (m : IMsg F EF D K) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedZkL M sys hcap V θ zp B (msgs ++ [m]) (chals ++ [c]))
      ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K) := by
  have h0 : (0 : ℝ) ≤ (2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K := by positivity
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) _ :=
    FractionLE.false.mono_right h0
  have hraw : rawAt (msgs ++ [m]) 0 = rawAt msgs 0 := rawAt_append_of_ltTM m (by omega)
  have hcom : comAt (msgs ++ [m]) 0 = comAt msgs 0 := comAt_append_of_ltTM m (by omega)
  have hlen : (msgs ++ [m]).length = 2 := by rw [List.length_append, hm, List.length_singleton]
  rcases hdec : V.dec0 (rawAt msgs 0) with _ | pre
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
  by_cases hgood : PreOk sys B pre ∧
      ¬ Balanced (allItemsZk M sys θ zp.randomizerWidth (augCom (M.baseRows (comAt msgs 0))) pre)
  · have hβ := ((hd pre hdec hgood.1).1 hgood.2).1 (by omega)
    refine ((fractionLE_tensorField hfpos (fractionLE_balPoly_gamma (L := lenBound sys B)
      (length_args_allItemsZk_le hgood.1) hβ)).mono_right ?_).mono_left fun c hc' => ?_
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 2 (length_allItemsZk_le hgood.1)))) (Nat.cast_nonneg _)
    · by_contra hne
      refine hc' fun pre' hdec' _ => ?_
      rw [hraw, hdec] at hdec'; cases hdec'
      have h1 : tFieldAt (chals ++ [c]) 1 = c.field := by
        have h := tFieldAt_append_lengthM (chals := chals) c; rwa [hc] at h
      refine ⟨?_, fun h => absurd h (by omega)⟩
      rw [hcom, tFieldAt_append_of_ltM (chals := chals) c (by omega), h1]
      exact fun _ => ⟨fun _ => hβ, fun _ => hne⟩
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' hpre' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    refine ⟨fun hb => ?_, fun h => absurd h (by omega)⟩
    rw [hcom] at hb
    exact absurd ⟨hpre', hb⟩ hgood

private theorem sdoomedZkL_append {pre : BatchPreamble F D}
    (hd : sdoomedZkL M sys hcap V θ zp B msgs chals) (hdec : V.dec0 (rawAt msgs 0) = some pre)
    (hpre : PreOk sys B pre) (hm : 2 ≤ msgs.length) (hc : 2 ≤ chals.length)
    (m : IMsg F EF D K) (c : UTensorAns K fslots slots width)
    (h : ∀ hdr, pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? = some hdr →
      ∀ hs : SupportedZk M sys θ zp (tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr),
        shardDoomedTensorMultiZk (msgs ++ [m]) (chals ++ [c]) hs hcap) :
    sdoomedZkL M sys hcap V θ zp B (msgs ++ [m]) (chals ++ [c]) := by
  intro pre' hdec' _
  rw [rawAt_append_of_ltTM m (by omega), hdec] at hdec'
  cases hdec'
  refine ⟨?_, fun _ => h⟩
  rw [comAt_append_of_ltTM m (by omega),
    tFieldAt_append_of_ltM (chals := chals) c (by omega),
    tFieldAt_append_of_ltM (chals := chals) c (by omega)]
  exact fun hb => ⟨fun _ => ((hd _ hdec hpre).1 hb).1 (by omega),
    fun _ => ((hd _ hdec hpre).1 hb).2 hm⟩

private theorem fractionLE_of_shardTM [Fintype K] {ε : ℝ} (h0 : 0 ≤ ε)
    (hd : sdoomedZkL M sys hcap V θ zp B msgs chals) (hlen : chals.length = msgs.length)
    (hm : 2 ≤ msgs.length) (m : IMsg F EF D K)
    (h : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      ∀ hdr, pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? = some hdr →
        FractionLE
          (fun c : UTensorAns K fslots slots width =>
            ¬ ∀ hs : SupportedZk M sys θ zp (tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr),
              shardDoomedTensorMultiZk (msgs ++ [m]) (chals ++ [c]) hs hcap) ε) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedZkL M sys hcap V θ zp B (msgs ++ [m]) (chals ++ [c])) ε := by
  have hraw : rawAt (msgs ++ [m]) 0 = rawAt msgs 0 := rawAt_append_of_ltTM m (by omega)
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) ε :=
    FractionLE.false.mono_right h0
  rcases hdec : V.dec0 (rawAt msgs 0) with _ | pre
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
  by_cases hpre : PreOk sys B pre
  swap
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' hpre' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    exact absurd hpre' hpre
  rcases hh : pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? with _ | hdr
  · refine hnone.mono_left fun c hc => hc ?_
    refine sdoomedZkL_append hd hdec hpre hm (by omega) m c fun hdr' hh' => ?_
    rw [hh] at hh'; cases hh'
  · refine (h pre hdec hpre hdr hh).mono_left fun c hc hgood => hc ?_
    refine sdoomedZkL_append hd hdec hpre hm (by omega) m c fun hdr' hh' => ?_
    rw [hh] at hh'; cases hh'
    exact hgood

private theorem fractionLE_alpha_roundTM [Fintype K] (hfpos : 0 < fslots) {v : ShardView F EF D K}
    (hact : v.hdr.active.size ≤ sys.circuits.size) (hm : msgs.length = 3) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedZk M sys θ zp { v with α := c.field },
          shardDoomedTensorMultiZk msgs (chals ++ [c]) hs hcap)
      ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K) := by
  by_cases hCF : v.CFailZk M sys θ zp (M.baseRows (comOf sys v msgs))
  · refine (fractionLE_tensorField hfpos (fractionLE_alphaFailZk hact hCF)).mono_left
      fun c hc hAF => hc fun hs => ?_
    exact (shardDoomedTensorMultiZk_three hm).mpr fun _ => hAF
  · refine (FractionLE.false.mono_right (by positivity)).mono_left fun c hc => hc fun hs => ?_
    exact (shardDoomedTensorMultiZk_three hm).mpr fun hcf => absurd hcf hCF

private theorem fractionLE_zeta_roundTM [Fintype K] (hfpos : 0 < fslots)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F)) {v : ShardView F EF D K}
    (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, v.hdr.logDegrees.getD pos 0 ≤ sys.maxLogDegree) (hm : msgs.length = 3)
    (m : IMsg F EF D K) (q : D)
    (hd : ∀ hs : SupportedZk M sys θ zp v, shardDoomedTensorMultiZk msgs chals hs hcap) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedZk M sys θ zp { v with quot := q, ζ := c.field },
          shardDoomedTensorMultiZk (msgs ++ [m]) (chals ++ [c]) hs hcap)
      (((zetaBoundZk sys sys.maxLogDegree + cosetBoundZk sys sys.maxLogDegree : ℕ) : ℝ) / Fintype.card K) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (((zetaBoundZk sys sys.maxLogDegree + cosetBoundZk sys sys.maxLogDegree : ℕ) : ℝ) / Fintype.card K) :=
    FractionLE.false.mono_right (by positivity)
  have hlen : (msgs ++ [m]).length = 4 := by rw [List.length_append, hm, List.length_singleton]
  have h1 := baseRows_comOf_appendTM M sys v (le_of_eq hm.symm) m (.inl rfl)
  have h2 := baseRows_comOf_appendTM M sys v (le_of_eq hm.symm) m (.inr (.inr rfl))
  have h3 : ∀ root, sys.preprocessedCommit = some root →
      M.baseRows (comOf sys v (msgs ++ [m])) root = M.baseRows (comOf sys v msgs) root :=
    fun root hroot => baseRows_comOf_appendTM M sys v (le_of_eq hm.symm) m (.inr (.inl hroot))
  by_cases hsup : SupportedZk M sys θ zp v
  swap
  · exact hnone.mono_left fun c hc => hc fun hs =>
      absurd ⟨hs.two, hs.final, hs.margin, hs.active, hs.height⟩ hsup
  by_cases hCF : v.CFailZk M sys θ zp (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc => hc fun hs => ?_
    refine (shardDoomedTensorMultiZk_four hlen).mpr fun hcf => ?_
    have hcf' : v.CFailZk M sys θ zp (M.baseRows (comOf sys v msgs)) := by
      have hcf0 : ConstraintFailZk M sys θ zp.randomizerWidth (augCom (M.baseRows (comOf sys v (msgs ++ [m]))))
          v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2 q
          v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) := hcf
      unfold ShardView.CFailZk ConstraintFailZk
      unfold ConstraintFailZk at hcf0
      rwa [rowVals_congrTM (M := M) (sys := sys) (θ := θ) (zp := zp) v.quot h1 h2 h3] at hcf0
    exact absurd hcf' hCF
  have hAF : AlphaFailZk M sys θ zp.randomizerWidth (augCom (M.baseRows (comOf sys v (msgs ++ [m])))) v.hdr.active
      v.hdr.logDegrees v.hdr.stage1Commit v.stage2 q v.β v.γ (M.ext.toModel v.acc0)
      (v.accs.map M.ext.toModel) v.α := by
    have h0 := (shardDoomedTensorMultiZk_three hm).mp (hd hsup) hCF
    unfold ShardView.AFailZk AlphaFailZk at h0
    unfold AlphaFailZk
    rwa [rowVals_congrTM (M := M) (sys := sys) (θ := θ) (zp := zp) v.quot h1 h2 h3]
  refine ((fractionLE_tensorField hfpos ((fractionLE_zetaFailZk hact hdeg htwo hAF).or
    (fractionLE_offCosetsZk hsup.active hsup.height hsup.two))).mono_left
    fun c hc => ?_).mono_right (le_of_eq ?_)
  · by_contra hno
    rw [not_or, not_not, not_not] at hno
    exact hc fun hs => (shardDoomedTensorMultiZk_four hlen).mpr fun _ => hno
  · rw [Nat.cast_add, add_div]

private theorem fractionLE_pcs_roundTM [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBoundZk sys M.extData.d zp.randomizerWidth ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {v : ShardView F EF D K}
    (hs : SupportedZk M sys θ zp v)
    (hpcs : RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk M sys zp hs hcap) θ (hs.paramsMulti hcap).queries))
      fun _ => εpcs)
    (hm : 4 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : shardDoomedTensorMultiZk msgs chals hs hcap) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ shardDoomedTensorMultiZk (msgs ++ [m]) (chals ++ [c]) hs hcap) εpcs := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) εpcs :=
    FractionLE.false.mono_right hεpcs
  have hlen : (msgs ++ [m]).length = msgs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  have hcom : comOf sys v (msgs ++ [m]) = comOf sys v msgs := comOf_appendTM sys v hm m
  by_cases hCF : v.CFailZk M sys θ zp (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc' => hc' fun hcf => ?_
    rw [hcom] at hcf; exact absurd hcf hCF
  obtain ⟨hZF, hP⟩ := (hd hCF).2 hm
  have hZF' : v.ZFailZk M sys θ zp (M.baseRows (comOf sys v (msgs ++ [m]))) ∧ v.OffZk M sys zp := by
    rw [hcom]; exact hZF
  by_cases hCk : v.CheckZk M sys zp (valuesOf (msgs ++ [m]))
  swap
  · exact hnone.mono_left fun c hc' => hc' ((shardDoomedTensorMultiZk_of_five_le (by omega)).mpr
      fun _ => ⟨hZF', fun hck => absurd hck hCk⟩)
  rcases Nat.lt_or_ge (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2) with hj | hj
  · obtain ⟨j, hj'⟩ : ∃ j, msgs.length = 4 + j := ⟨msgs.length - 4, by omega⟩
    have hdoom : grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (starkTensorCoordMultiZk M sys zp hs hcap) θ (hs.paramsMulti hcap).queries) j
        (pcsTTensorMultiZk msgs chals hs hcap j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact grindDoomed_nil (doomedTensorMulti_zero _ _ _ _ _ _)
      · have h5 : 5 ≤ msgs.length := by omega
        rw [valuesOf_appendTM h5 m] at hCk
        exact (pcsDoomedTensorMulti_iff (by omega)).mp (hP h5 hCk)
    have hbits : powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp)) j ≤ width := by
      unfold powBitsMulti; split_ifs <;> omega
    have hfslots_v : tensorNumChallenges (maxWidth (v.shapeZk M sys zp)) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys zp)) ≤ fslots :=
      (tensorNumChallenges_starkShapeZk_le_fslotsBoundZk sys M.extData.d zp.randomizerWidth hs.active.le
        v.hdr.logDegrees).trans hfslots
    have hfpos : 0 < fslots := lt_of_lt_of_le (pos_fslotsBoundZk sys M.extData.d zp.randomizerWidth) hfslots
    have hbound := fractionLE_pcsChalTensorMulti (fslots := fslots) (slots := slots)
      (width := width) (hs.paramsMulti hcap) (maxWidth (v.shapeZk M sys zp))
      (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys zp))
      (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp))) j hfslots_v hfpos hslots
      hbits (hs.two.trans hwidth)
      (hpcs j (by omega) (pcsTTensorMultiZk msgs chals hs hcap j)
        (pcsMsgMultiZk (msgs ++ [m]) hs hcap j) hdoom)
    refine hbound.mono_left fun c hc' hgd => hc' ?_
    refine (shardDoomedTensorMultiZk_of_five_le (by omega)).mpr fun _ => ⟨hZF', fun _ => ?_⟩
    refine (pcsDoomedTensorMulti_iff (n := j + 1) (by omega)).mpr ?_
    rw [pcsTTensorMultiZk_append_succ hs hcap m c hj' (hc.trans hj')]
    exact hgd
  · have h5 : 5 ≤ msgs.length := by omega
    refine hnone.mono_left fun c hc' => hc' ?_
    refine (shardDoomedTensorMultiZk_of_five_le (by omega)).mpr fun _ => ⟨hZF', fun hck => ?_⟩
    rw [valuesOf_appendTM h5 m] at hck
    refine (pcsDoomedTensorMulti_iff (n := (hs.paramsMulti hcap).rounds + 2) (by omega)).mpr ?_
    rw [pcsTTensorMultiZk_append hs hcap m c ((hs.paramsMulti hcap).rounds + 2) (by omega) (by omega)]
    exact (pcsDoomedTensorMulti_iff (by omega)).mp (hP h5 hck)

theorem fractionLE_sdoomedZkL [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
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
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedZkL M sys hcap V θ zp B msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedZkL M sys hcap V θ zp B (msgs ++ [m]) (chals ++ [c]))
      (roundErrZk M sys B εpcs msgs.length) := by
  have hfpos : 0 < fslots := lt_of_lt_of_le (pos_fslotsBoundZk sys M.extData.d zp.randomizerWidth) hfslots
  unfold roundErrZk
  split_ifs with h0 h1 h2 h3
  · obtain rfl : msgs = [] := List.length_eq_zero_iff.mp h0
    obtain rfl : chals = [] := List.length_eq_zero_iff.mp hlen
    exact fractionLE_beta_roundTM hfpos m
  · exact fractionLE_gamma_roundTM hfpos hd h1 (hlen.trans h1) m
  · refine fractionLE_of_shardTM (by positivity) hd hlen (by omega) m
      fun pre hdec hpre hdr hh => ?_
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_alpha_roundTM (hcap := hcap) (θ := θ) (zp := zp) (msgs := msgs ++ [m]) (chals := chals)
      hfpos (v := tViewOf M (msgs ++ [m]) chals hdr) hok.active.le
      (by rw [List.length_append, h2, List.length_singleton])).mono_left
      fun c hc hgood => hc ?_
    rw [tViewOf_append_twoM hdr (hlen.trans h2) c]
    exact hgood
  · refine fractionLE_of_shardTM (by positivity) hd hlen (by omega) m
      fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltTM m (by omega)] at hh
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_zeta_roundTM (hcap := hcap) (zp := zp) hfpos htwo (v := tViewOf M msgs chals hdr)
      hok.active.le hok.logDegree_le h3 m ((digestsIn m.1).getD 0 default)
      ((hd pre hdec hpre).2 (by omega) hdr hh)).mono_left fun c hc hgood => hc ?_
    rw [tViewOf_append_threeM hdr h3 (hlen.trans h3) m c]
    exact hgood
  · have h4 : 4 ≤ msgs.length := by omega
    refine fractionLE_of_shardTM hεpcs hd hlen (by omega) m fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltTM m (by omega)] at hh
    have hv := fun c : UTensorAns K fslots slots width =>
      tViewOf_appendM (M := M) (chals := chals) hdr h4 (by omega) m c
    by_cases hsup : SupportedZk M sys θ zp (tViewOf M msgs chals hdr)
    · refine (fractionLE_pcs_roundTM (hcap := hcap) hεpcs hfslots hslots hcommit hquery hwidth
        hsup (hpcs _ hsup) h4 hlen m ((hd pre hdec hpre).2 (by omega) hdr hh hsup)).mono_left
        fun c hc hgood => hc ?_
      rw [hv c]
      exact fun _ => hgood
    · refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc ?_
      rw [hv c]
      exact fun hs => absurd hs hsup

variable (M sys hcap V θ zp B msgs chals)

/-- The empty multi-arity tensor STARK transcript is doomed. -/
theorem sdoomedZk_nil :
    sdoomedZk (fslots := fslots) (slots := slots) (width := width)
      M sys hcap V θ zp B 0 .nil :=
  fun _ _ _ => ⟨fun _ => ⟨fun h => (Nat.not_succ_le_zero _ h).elim,
    fun h => (Nat.not_succ_le_zero _ h).elim⟩, fun h => (Nat.not_succ_le_zero _ h).elim⟩

/-- **Round-by-round soundness of the multi-arity tensor-batched STARK.** -/
theorem rbrSound_sdoomedZk [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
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
    (r : ℕ) :
    RbrSound r (sdoomedZk (fslots := fslots) (slots := slots) (width := width)
        M sys hcap V θ zp B)
      (roundErrZk M sys B εpcs) := by
  intro i _ t m hd
  have h := fractionLE_sdoomedZkL (hcap := hcap) (V := V) (B := B) hεpcs htwo hfslots
    hslots hcommit hquery hwidth hpcs ((length_chalsOfTM t).trans t.length_msgs.symm) m hd
  rw [t.length_msgs] at h
  exact h

/-- **Unconditional unique-decoding round-by-round soundness of the multi-arity tensor-batched
STARK.** Requires zero proximity assumptions, matching the exact binary tensor error
`roundErrZk M sys B (pcsErrTensor sys d δ)` — directly instantiable by adaptive-ROM frameworks
such as `DynamicRom`. -/
theorem rbrSound_sdoomedZk_ud [Fintype K] {δ : ℝ} (hδ : 0 ≤ δ)
    (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup ≤ 1)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBoundZk sys M.extData.d zp.randomizerWidth ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) (r : ℕ) :
    RbrSound r (sdoomedZk (fslots := fslots) (slots := slots) (width := width)
        M sys hcap V (1 - δ) zp B)
      (roundErrZk M sys B (pcsErrTensorZk (K := K) sys M.extData.d zp.randomizerWidth δ)) :=
  rbrSound_sdoomedZk M sys hcap V (1 - δ) zp B (pcsErrTensorZk_nonneg sys M.extData.d zp.randomizerWidth hδ)
    htwo hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorMultiZk_ud M sys zp hcap hδ hrate v hs.active hs) r

variable {M sys hcap V θ zp B msgs chals}

/-- In a doomed multi-arity transcript of at least two rounds whose first message decodes
to a preamble within bounds, unbalanced lookup messages do not vanish at `(β, γ)`. -/
theorem balance_of_sdoomedZkL (hd : sdoomedZkL M sys hcap V θ zp B msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    (hlen : 2 ≤ msgs.length)
    (hbal : ¬ Balanced (allItemsZk M sys θ zp.randomizerWidth (augCom (M.baseRows (comAt msgs 0))) pre)) :
    ((balPoly (allItemsZk M sys θ zp.randomizerWidth (augCom (M.baseRows (comAt msgs 0))) pre)).eval
      (C (tFieldAt chals 0))).eval (tFieldAt chals 1) ≠ 0 :=
  ((hd pre hdec hpre).1 hbal).2 hlen

private theorem claimsOf_ungrind_pcsTTensorMultiZk {v : ShardView F EF D K}
    (hs : SupportedZk M sys θ zp v) (hcap : 0 < sys.fri.maxLogArity) :
    ∀ j, claimsOf (ungrind (pcsTTensorMultiZk msgs chals hs hcap (j + 1))) =
      (pcsMsgMultiZk msgs hs hcap 0).claims
  | 0 => rfl
  | j + 1 => claimsOf_ungrind_pcsTTensorMultiZk hs hcap j

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] in
private theorem map_commitment_openingClaimsTM (v : ShardView F EF D K)
    (proof : Proof F EF D Unit Unit) (ζ : EF) (h1 : proof.stage1Commit = v.hdr.stage1Commit)
    (h2 : proof.stage2Commit = v.stage2) (h3 : proof.quotientCommit = v.quot) :
    (openingClaims sys proof ζ).map (·.commitment) = v.commitments sys := by
  unfold openingClaims ShardView.commitments
  rw [h1, h2, h3]
  cases sys.preprocessedCommit <;> simp

private theorem claimsFailMulti_pcsMsgMultiZk (hfixed : sys.FixedOk) {v : ShardView F EF D K}
    (hs : SupportedZk M sys θ zp v) (hcap : 0 < sys.fri.maxLogArity)
    (hcheck : v.CheckZk M sys zp (valuesOf msgs))
    (hZF : v.ZFailZk M sys θ zp (M.baseRows (comOf sys v msgs))) (hoff : v.OffZk M sys zp) :
    ClaimsFailMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift θ
      (pcsMsgMultiZk msgs hs hcap 0).claims := by
  obtain ⟨proof, hact, hst1, hst2, hq, haccs, hlog, hshape, hmask, hvals, hcons, hzeta⟩ := hcheck
  have hrep : ∀ x : K, M.ext.toModel (rep M x) = x := fun x => Function.surjInv_eq M.surj x
  have heq : starkShapeZk sys M.extData.d zp.randomizerWidth proof.active proof.logDegrees =
      v.shapeZk M sys zp := by
    unfold ShardView.shapeZk; rw [hact, hlog]
  have hfl_ne : (v.shapeZk M sys zp).flatten ≠ [] := by
    intro h
    have hmem : (⟨v.hdr.logDegrees.foldl max 0 + 1, zp.randomizerWidth, 1⟩ : MatrixShape) ∈
        (v.shapeZk M sys zp).flatten := by
      unfold ShardView.shapeZk starkShapeZk
      exact List.mem_flatten.mpr ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_singleton_self _))),
        List.mem_append_right _ (List.mem_singleton_self _)⟩
    rw [h] at hmem
    cases hmem
  have hvalid : scheduleValid sys.fri (v.shapeZk M sys zp)
      (scheduleOfShape sys.fri (v.shapeZk M sys zp)) = true :=
    scheduleValid_scheduleOfShape hcap hfl_ne hs.final
  have hbin : ClaimsFail
      (modelParams M.toFieldModel sys.fri (v.shapeZk M sys zp) (M.wellFormed sys.fri _ hs.two)).ldt
      (modelParams M.toFieldModel sys.fri (v.shapeZk M sys zp) (M.wellFormed sys.fri _ hs.two)).shift
      θ
      ((modelParams M.toFieldModel sys.fri (v.shapeZk M sys zp) (M.wellFormed sys.fri _ hs.two)).claims
        (view M.toFieldModel sys.fri (v.shapeZk M sys zp)
          (firstMessage (v.commitments sys) (shapePointsZk (F := F) (v.shapeZk M sys zp) (rep M v.ζ))
            (valuesOf msgs)))
        (augCom (M.baseRows (comOf sys v msgs)))) := by
    have key : ∀ (shape : ClaimShape)
        (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F)),
        shape = v.shapeZk M sys zp →
        ClaimsFail (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).ldt
          (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).shift θ
          ((modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).claims
            (view M.toFieldModel sys.fri shape
              (firstMessage (v.commitments sys) (shapePointsZk (F := F) shape (rep M v.ζ))
                (valuesOf msgs)))
            (augCom (M.baseRows (comOf sys v msgs)))) →
        ClaimsFail
          (modelParams M.toFieldModel sys.fri (v.shapeZk M sys zp)
            (M.wellFormed sys.fri _ hs.two)).ldt
          (modelParams M.toFieldModel sys.fri (v.shapeZk M sys zp)
            (M.wellFormed sys.fri _ hs.two)).shift θ
          ((modelParams M.toFieldModel sys.fri (v.shapeZk M sys zp)
            (M.wellFormed sys.fri _ hs.two)).claims
            (view M.toFieldModel sys.fri (v.shapeZk M sys zp)
              (firstMessage (v.commitments sys)
                (shapePointsZk (F := F) (v.shapeZk M sys zp) (rep M v.ζ)) (valuesOf msgs)))
            (augCom (M.baseRows (comOf sys v msgs)))) := by
      intro shape htwo h; subst h; exact id
    have hZF' : ZetaFailZk M sys θ zp.randomizerWidth (augCom (M.baseRows (comOf sys v msgs)))
        proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
        (M.ext.toModel (rep M v.β)) (M.ext.toModel (rep M v.γ)) (M.ext.toModel v.acc0)
        (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel (rep M v.α))
        (M.ext.toModel (rep M v.ζ)) := by
      rw [hact, hlog, hst1, hst2, hq, haccs]; simp only [hrep]; exact hZF
    have hoff' : OffCosetsZk M sys zp.randomizerWidth proof.active proof.logDegrees
        (M.ext.toModel (rep M v.ζ)) := by
      rw [hact, hlog, hrep]; exact hoff
    have hcf := claimsFail_of_zetaFailZk (M := M) (θ := θ)
      (com := augCom (M.baseRows (comOf sys v msgs))) hfixed proof hshape hmask
      (rep M v.β) (rep M v.γ) v.acc0 (rep M v.α) (rep M v.ζ) hcons hzeta
      (by rw [heq]; exact hs.two) (by rw [heq]; exact hs.final) (by rw [heq]; exact hs.margin)
      hoff' hZF'
    rw [commitments_openingClaimsZk sys proof _ hmask, map_commitment_openingClaimsTM v proof _
      hst1 hst2 hq, claimPoints_openingClaimsZk sys proof hshape hmask, ← M.degree_eq,
      hvals] at hcf
    exact key _ (by rw [heq]; exact hs.two) heq hcf
  exact claimsFailMulti_of_claimsFail M.toFieldModel sys.fri (v.shapeZk M sys zp)
    (scheduleOfShape sys.fri (v.shapeZk M sys zp)) (M.wellFormed sys.fri _ hs.two) hvalid _ _
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap) hbin

/-- **An accepted multi-arity tensor STARK transcript that is doomed has no failing constraint.** -/
theorem good_of_sdoomedZkL (hfixed : sys.FixedOk)
    (hd : sdoomedZkL M sys hcap V θ zp B msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedZk M sys θ zp (tViewOf M msgs chals hdr))
    (hlen : msgs.length = 4 + ((hs.paramsMulti hcap).rounds + 2))
    (hcheck : (tViewOf M msgs chals hdr).CheckZk M sys zp (valuesOf msgs))
    (hpow : PowPasses (pcsTTensorMultiZk msgs chals hs hcap ((hs.paramsMulti hcap).rounds + 2)))
    (hacc : AcceptsTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
      (starkTensorCoordMultiZk M sys zp hs hcap)
      (ungrind (pcsTTensorMultiZk msgs chals hs hcap ((hs.paramsMulti hcap).rounds + 2)))) :
    ¬ (tViewOf M msgs chals hdr).CFailZk M sys θ zp
      (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) := by
  intro hCF
  obtain ⟨hZF, hP⟩ := ((hd pre hdec hpre).2 (by omega) hdr hhdr hs hCF).2 (by omega)
  have hgd := (pcsDoomedTensorMulti_iff (n := (hs.paramsMulti hcap).rounds + 2) (by omega)).mp
    (hP (by omega) hcheck)
  have hfail : ClaimsFailMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift θ
      (claimsOf (ungrind (pcsTTensorMultiZk msgs chals hs hcap
        ((hs.paramsMulti hcap).rounds + 2)))) := by
    rw [claimsOf_ungrind_pcsTTensorMultiZk hs hcap ((hs.paramsMulti hcap).rounds + 1)]
    exact claimsFailMulti_pcsMsgMultiZk hfixed hs hcap hcheck hZF.1 hZF.2
  exact not_grindDoomedTensorMulti_of_accepts _ hpow hfail hacc hgd

end StateTensorMulti

/-! ## 5. Good logs for the multi-arity tensor STARK experiment -/

section GoodLogMulti

variable [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ}
  (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (V : Variant F EF D) (θ : ℝ) (zp : ZkParams) (B : Bounds) (r : ℕ)

/-- A log without luck for the multi-arity tensor-batched STARK: no challenge entry flips
`sdoomedZk`, and no hash entry hits a digest in play. -/
def GoodLogZk (l : Log (STAns F EF D K fslots slots width)) : Prop :=
  ¬ HasBad (InterpFlips r (sdoomedZk M sys hcap V θ zp B) (interpTensor B r)) l ∧
    ¬ HasBad (Hit (fun _ => digestsOf B) r) l

variable {M sys hcap V θ zp B r}

/-- In a good log, every answered chain of at most `r` rounds is doomed. -/
theorem sdoomedZk_of_goodLogZk {l : Log (STAns F EF D K fslots slots width)}
    (hgood : GoodLogZk M sys hcap V θ zp B r l) {i : ℕ}
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) i) (hi : i ≤ r)
    (hs : Supports l t) :
    sdoomedZk M sys hcap V θ zp B i (t.mapIdx (interpTensor B r l)) :=
  doomed_mapIdx_of_supports (settles_interpTensor B r) hgood.1 hgood.2
    (sdoomedZk_nil M sys hcap V θ zp B) t hi hs

/-- **Probability of a bad log in the multi-arity tensor-batched STARK experiment.** -/
theorem prob_not_goodLogZk_le [Fintype K] [Fintype D] {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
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
    (hε : ∀ i, roundErrZk M sys B εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {α : Type}
    {c : OracleComp (STAns F EF D K fslots slots width) α} {N : ℕ} (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogZk M sys hcap V θ zp B r l) c []
      ≤ N * εmax + ((B.shards + 1) * r + 3) * N * (N - 1) / (2 * Fintype.card D) := by
  have hflip := prob_hasBad_interpFlips_le (interp := interpTensor B r)
    (rbrSound_sdoomedZk M sys hcap V θ zp B hεpcs htwo hfslots hslots hcommit hquery hwidth
      hpcs r)
    (fun i _ => hε i) h0 hc
  have hhit_pot := prob_hasBad_hit_le_potential
    (digestsOf := fun _ => digestsOf (F := F) (EF := EF) B) (r := r)
    (M := (B.shards + 1) * r) (fun x => by
      unfold chalDigests
      refine (MerkleRO.length_flatMap_zipIdx_le (fun _ => digestsOf B) (fun _ => B.shards + 1)
        (fun _ m => by unfold digestsOf; exact List.length_take_le _ _) _ 0).trans ?_
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (List.length_take_le _ _)) hc
  have hhit : prob (fun _ l => HasBad (Hit (fun _ => digestsOf B) r) l) c []
      ≤ (((B.shards + 1) * r + 3 : ℝ) * N * (N - 1)) / (2 * Fintype.card D) := by
    refine hhit_pot.trans ?_
    have hle := MerkleRO.hitPotential_zero_le_choose ((B.shards + 1) * r) N
    have hD : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
    have hdiv := div_le_div_of_nonneg_right hle hD
    push_cast at hdiv
    simpa only [div_div, mul_comm (2 : ℝ)] using hdiv
  refine le_trans (prob_le_add_of_outcome fun _ l _ hbad => ?_) (add_le_add hflip hhit)
  by_contra hno
  exact hbad ⟨fun h => hno (.inl h), fun h => hno (.inr h)⟩

end GoodLogMulti

end CertiFri.Exec.Stark
