import CryptixProofs.CertiFRI.Exec.Stark.OneShardOpenDefs
import CryptixProofs.CertiFRI.Exec.Stark.ZetaSeparates
import CryptixProofs.CertiFRI.Exec.Stark.SpongeGoodLogTensor

/-!
# Opening-selected single-shard Johnson state function: multi-arity round errors

The state function `sdoomedTensorMultiJ1O` (`Exec/Stark/OneShardOpenDefs.lean`) refines
`sdoomedTensorMultiJ1L` member by member over the shard ball. This file bounds its round errors:

* rounds `0` and `1` (`β`, `γ`) are those of `sdoomedTensorMultiJ1L`;
* round `2` (`α`): every member of the `w12` ball failing a constraint has a non-zero folded
  constraint except on a fraction `(constraintBound - 1) / |K|` of the challenges; the ball has at
  most `L` members;
* round `3` (`ζ`): every member of the `w12 + qw` ball whose projection fails a constraint has, by
  the `α` round, a non-zero folded constraint, so it fails the identity at `ζ` except on a
  fraction `zetaBound / |K|`; to this are added the points on the cosets and the points at which
  two distinct members of the stage-1 ball agree (`ZetaSeparates01`);
* the opening rounds are charged `εpcs` unconditionally: the opening protocol starts in its doomed
  state.

## Main results
* `sdoomedTensorMultiJ1O_nil`: the empty transcript is doomed.
* `fractionLE_sdoomedTensorMultiJ1O`: one round of `sdoomedTensorMultiJ1O` errs with at most
  `roundErrJ1O`.
* `prob_not_goodLogTensorMultiSpongeJ1O_le`: the `c = 3 / 2` sponge bound for
  `sdoomedTensorMultiJ1O`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO
  Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]

section MultiJ1O

variable {fslots slots width : ℕ}

/-! ## Rounds `0` and `1` -/

section Bal

variable {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
  {B : Bounds} {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}

omit [DecidableEq D] in
private theorem singleShardBalDoomed_append_ge_twoMO {pre : BatchPreamble F D}
    (hm : 2 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (c : UTensorAns K fslots slots width)
    (h : SingleShardBalDoomed M sys θ msgs chals pre) :
    SingleShardBalDoomed M sys θ (msgs ++ [m]) (chals ++ [c]) pre := by
  have hc0 : comAt (msgs ++ [m]) 0 = comAt msgs 0 := comAt_append_of_ltT m (by omega)
  have hf0 : tFieldAt (chals ++ [c]) 0 = tFieldAt chals 0 :=
    tFieldAt_append_of_lt chals c (by omega)
  have hf1 : tFieldAt (chals ++ [c]) 1 = tFieldAt chals 1 :=
    tFieldAt_append_of_lt chals c (by omega)
  intro hdr hhdr
  obtain ⟨h1, h2⟩ := h hdr hhdr
  rw [hc0, hf0, hf1]
  exact ⟨fun _ => h1 (by omega), fun _ => h2 (by omega)⟩

private theorem fractionLE_bal_round0MO [Fintype K] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hfpos : 0 < fslots) {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {V : Variant F EF D} (hm : msgs.length = 0) (hc : chals.length = 0) (m : IMsg F EF D K) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ pre, V.dec0 (rawAt (msgs ++ [m]) 0) = some pre → PreOk sys B pre →
          SingleShardBalDoomed M sys θ (msgs ++ [m]) (chals ++ [c]) pre)
      (L * ((2 * itemBound sys B : ℕ) / Fintype.card K)) := by
  obtain rfl : msgs = [] := List.eq_nil_of_length_eq_zero hm
  obtain rfl : chals = [] := List.eq_nil_of_length_eq_zero hc
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((2 * itemBound sys B : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  rcases hdec : V.dec0 m.1 with _ | pre
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' => ?_
    change V.dec0 m.1 = some pre' at hdec'; rw [hdec] at hdec'; cases hdec'
  by_cases hpre : PreOk sys B pre
  swap
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' hpre' => ?_
    change V.dec0 m.1 = some pre' at hdec'; rw [hdec] at hdec'; cases hdec'
    exact absurd hpre' hpre
  by_cases h1 : ∃ hdr, pre.headers = #[hdr]
  · obtain ⟨hdr, hhdr⟩ := h1
    have hmem : hdr ∈ pre.headers := by rw [hhdr]; simp
    refine (fractionLE_tensorField hfpos
      (fractionLE_shardBalPoly_beta (M := M) (com := M.baseRows m.2) hheightOk htwo hθ0 hθ1 hgap
        hL hpre hmem)).mono_left fun c hc' => ?_
    by_contra hno
    refine hc' fun pre' hdec' _ hdr' hhdr' => ?_
    change V.dec0 m.1 = some pre' at hdec'; rw [hdec] at hdec'; cases hdec'
    have hheq : hdr' = hdr := by
      have := congrArg Array.toList (hhdr.symm.trans hhdr')
      simpa using this.symm
    subst hheq
    refine ⟨fun _ U hU hnb h0 => hno ⟨U, hU, hnb, ?_⟩, fun h2 => absurd h2 (by simp)⟩
    have hf0 : tFieldAt ([] ++ [c]) 0 = c.field := by
      simpa using tFieldAt_append_length ([] : List (UTensorAns K fslots slots width)) c
    rwa [hf0] at h0
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' _ hdr hhdr => ?_
    change V.dec0 m.1 = some pre' at hdec'; rw [hdec] at hdec'; cases hdec'
    exact absurd ⟨hdr, hhdr⟩ h1

private theorem fractionLE_bal_round1MO [Fintype K] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hfpos : 0 < fslots) {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {V : Variant F EF D} (hm : msgs.length = 1) (hc : chals.length = 1) (m : IMsg F EF D K)
    (hd : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      SingleShardBalDoomed M sys θ msgs chals pre) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ pre, V.dec0 (rawAt (msgs ++ [m]) 0) = some pre → PreOk sys B pre →
          SingleShardBalDoomed M sys θ (msgs ++ [m]) (chals ++ [c]) pre)
      (L * ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)) := by
  have hraw : rawAt (msgs ++ [m]) 0 = rawAt msgs 0 := rawAt_append_of_ltT m (by omega)
  have hcom : comAt (msgs ++ [m]) 0 = comAt msgs 0 := comAt_append_of_ltT m (by omega)
  have hf0 : ∀ c : UTensorAns K fslots slots width,
      tFieldAt (chals ++ [c]) 0 = tFieldAt chals 0 := fun c =>
    tFieldAt_append_of_lt chals c (by omega)
  have hf1 : ∀ c : UTensorAns K fslots slots width,
      tFieldAt (chals ++ [c]) 1 = c.field := fun c => by
    have := tFieldAt_append_length chals c; rwa [hc] at this
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  rcases hdec : V.dec0 (rawAt msgs 0) with _ | pre
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
  by_cases hpre : PreOk sys B pre
  swap
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' hpre' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    exact absurd hpre' hpre
  by_cases h1 : ∃ hdr, pre.headers = #[hdr]
  · obtain ⟨hdr, hhdr⟩ := h1
    have hmem : hdr ∈ pre.headers := by rw [hhdr]; simp
    have hβ := (hd pre hdec hpre hdr hhdr).1 (by omega)
    refine (fractionLE_tensorField hfpos
      (fractionLE_shardBalPoly_gamma (M := M) (com := M.baseRows (comAt msgs 0)) hheightOk htwo
        hθ0 hθ1 hgap hL hpre hmem hβ)).mono_left fun c hc' => ?_
    by_contra hno
    refine hc' fun pre' hdec' _ hdr' hhdr' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    have hheq : hdr' = hdr := by
      have := congrArg Array.toList (hhdr.symm.trans hhdr')
      simpa using this.symm
    subst hheq
    rw [hcom, hf0 c, hf1 c]
    refine ⟨fun _ => hβ, fun _ U hU hnb h0 => hno ⟨U, hU, hnb, h0⟩⟩
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' _ hdr hhdr => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    exact absurd ⟨hdr, hhdr⟩ h1

end Bal

/-! ## One member of the ball at `α` and at `ζ` -/

section Members

variable {M : StarkModel F EF K} {sys : System F D}

/-- An entry of a list of numbers is at most their maximum. -/
private theorem le_foldr_maxMO {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

omit [DecidableEq D] in
/-- **One member at `α`**: a `w12` tuple failing a constraint has a non-zero `α`-folded
constraint except on a fraction `(constraintBound - 1) / |K|` of the challenges. -/
private theorem fractionLE_alphaMemMO [Fintype K] {v : ShardView F EF D K}
    (hact : v.hdr.active.size ≤ sys.circuits.size) {V : ShardTuple sys v.hdr.active w12 K}
    (h : v.CFailMem M sys V) :
    FractionLE (fun a : K => ¬ ({ v with α := a } : ShardView F EF D K).AFailMem M sys V)
      ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K) := by
  obtain ⟨i, r, hr, idx, hne⟩ := h
  have hp : ((activeIndices v.hdr.active)[i], i.val) ∈ (activeIndices v.hdr.active).zipIdx :=
    getElem_mem_zipIdx (activeIndices v.hdr.active) i
  have hsize : (circRowVals M sys v.hdr.logDegrees v.β v.γ (M.ext.toModel v.acc0)
      (v.accs.map M.ext.toModel) ((activeIndices v.hdr.active)[i], i.val)
      (colsOfTuple (sys.circuits.getD (activeIndices v.hdr.active)[i] default)
        (qwOf M (sys.circuits.getD (activeIndices v.hdr.active)[i] default)) (V i))
      (M.gen (v.hdr.logDegrees.getD i.val 0) ^ r)).size ≤ constraintBound sys M.extData.d := by
    rw [circRowVals, size_constraintVals]
    exact le_foldr_maxMO (List.mem_map_of_mem
      (f := fun c : Circuit F =>
        c.graph.zeros.size + lookupGroups c.graph.lookups.size c.lookupGroupSize * M.extData.d)
      (getD_mem_circuitsJ hact hp))
  have hle : (((circRowVals M sys v.hdr.logDegrees v.β v.γ (M.ext.toModel v.acc0)
      (v.accs.map M.ext.toModel) ((activeIndices v.hdr.active)[i], i.val)
      (colsOfTuple (sys.circuits.getD (activeIndices v.hdr.active)[i] default)
        (qwOf M (sys.circuits.getD (activeIndices v.hdr.active)[i] default)) (V i))
      (M.gen (v.hdr.logDegrees.getD i.val 0) ^ r)).size - 1 : ℕ) : ℝ) / Fintype.card K ≤
      ((constraintBound sys M.extData.d - 1 : ℕ) : ℝ) / Fintype.card K :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hsize 1))
      (Nat.cast_nonneg _)
  refine ((fractionLE_foldAlpha _ ⟨idx, hne⟩).mono_left fun a ha => ?_).mono_right hle
  by_contra hfold
  exact ha ⟨i, r, hr, hfold⟩

omit [DecidableEq D] in
/-- **One member at `ζ`**: a `w12 + qw` tuple of degrees below the trace heights whose projection
has a non-zero `α`-folded constraint fails the identity at `ζ` except on a fraction
`zetaBound / |K|` of the points. -/
private theorem fractionLE_zetaMemMO [Fintype K] {v : ShardView F EF D K} (q : D)
    (hact : v.hdr.active.size ≤ sys.circuits.size)
    (htwoS : logMaxHeight sys.fri.logBlowup
        (starkShape sys M.extData.d v.hdr.active v.hdr.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hdeg : ∀ pos, v.hdr.logDegrees.getD pos 0 ≤ sys.maxLogDegree)
    {W : ShardTuple sys v.hdr.active (fun c => w12 c + qwOf M c) K}
    (hWdeg : ∀ i j, (W i j).degree < (2 ^ v.hdr.logDegrees.getD i.val 0 + 1 : ℕ))
    (h : v.AFailMem M sys (projShard12 M sys W)) :
    FractionLE
      (fun z : K => ¬ ({ v with quot := q, ζ := z } : ShardView F EF D K).ZFailMem M sys W)
      (zetaBound sys / Fintype.card K) := by
  obtain ⟨i, hAi⟩ := h
  set c := sys.circuits.getD (activeIndices v.hdr.active)[i] default
  set k := v.hdr.logDegrees.getD i.val 0
  have hp : ((activeIndices v.hdr.active)[i], i.val) ∈ (activeIndices v.hdr.active).zipIdx :=
    getElem_mem_zipIdx (activeIndices v.hdr.active) i
  have hh : k + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) :=
    (height_le_logMaxHeight_of_mem hp).trans htwoS
  have hprim : IsPrimitiveRoot (M.gen k) (2 ^ k) :=
    M.generator _ ((Nat.le_add_right _ _).trans hh)
  have hbound : (c.zetaDegree (2 ^ k) (2 ^ k) : ℝ) / Fintype.card K ≤
      zetaBound sys / Fintype.card K := by
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    exact (le_foldr_maxMO (List.mem_map_of_mem
      (f := fun k => c.zetaDegree (2 ^ k) (2 ^ k))
      (List.mem_range.mpr (Nat.lt_succ_of_le (hdeg i.val))))).trans
      (le_foldr_maxMO (List.mem_map_of_mem
        (f := fun c : Circuit F =>
          ((List.range (sys.maxLogDegree + 1)).map fun k =>
            c.zetaDegree (2 ^ k) (2 ^ k)).foldr max 0)
        (getD_mem_circuitsJ hact hp)))
  obtain ⟨hpre, hmain, hs2⟩ := colsOfTuple_projTuple c (qwOf M c) (W i)
  obtain ⟨r, -, hne⟩ := (circAFail_congr hpre hmain hs2).mp hAi
  refine ((fractionLE_zeta (n := 2 ^ k) M.base.toModel M.extData.basis M.extData.d
    M.extData.table c (M.gen k) (degLE_colsOfTuple c (qwOf M c) (hWdeg i))
    (shardPublics M v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) i.val)
    (deltaScaled M.extData.d (2 ^ k) (M.gen k)
      (shardPublics M v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel) i.val)) v.α
    ⟨M.gen k ^ r, ?_, ?_⟩).mono_left fun z hz => ?_).mono_right hbound
  · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  · rw [eval_compPoly]; exact hne
  · by_contra hfail; exact hz ⟨i, hfail⟩

end Members

/-! ## The rounds of `sdoomedTensorMultiJ1O` -/

variable {M : StarkModel F EF K} {sys : System F D} {hcap : 0 < sys.fri.maxLogArity}
  {V : Variant F EF D} {θ : ℝ} {B : Bounds}
  {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}

private theorem pcsDoomedTensorMultiJointJ_iffMO {v : ShardView F EF D K}
    {hs : SupportedJ M sys v} {n : ℕ}
    (hn : min (msgs.length - 4) ((hs.sup.paramsMulti hcap).rounds + 2) = n) :
    PcsDoomedTensorMultiJointJ θ msgs chals hs hcap ↔
      grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
          (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries) n
        (pcsTTensorMulti msgs chals hs.sup hcap n) := by
  subst hn; rfl

private theorem shardDoomedTensorMultiOpen_threeMO {v : ShardView F EF D K}
    {hs : SupportedJ M sys v} (hm : msgs.length = 3) :
    shardDoomedTensorMultiOpen θ msgs chals hs hcap ↔
      (∀ V : ShardTuple sys v.hdr.active w12 K,
        InShardBall M sys (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees
          v.hdr.stage1Commit v.stage2 v.quot θ w12 V →
        v.CFailMem M sys V → v.AFailMem M sys V) := by
  unfold shardDoomedTensorMultiOpen
  exact ⟨fun h => h.1 hm, fun h => ⟨fun _ => h, fun h4 => absurd h4 (by omega)⟩⟩

private theorem shardDoomedTensorMultiOpen_four_leMO {v : ShardView F EF D K}
    {hs : SupportedJ M sys v} (hm : 4 ≤ msgs.length) :
    shardDoomedTensorMultiOpen θ msgs chals hs hcap ↔
      ((∀ W : ShardTuple sys v.hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M sys (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees
          v.hdr.stage1Commit v.stage2 v.quot θ (fun c => w12 c + qwOf M c) W →
        v.CFailMem M sys (projShard12 M sys W) → v.ZFailMem M sys W) ∧
      v.Off M sys ∧
      ZetaSeparates01 M sys θ (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees
        v.hdr.stage1Commit v.ζ ∧
      (5 ≤ msgs.length → PcsDoomedTensorMultiJointJ θ msgs chals hs hcap)) := by
  unfold shardDoomedTensorMultiOpen
  exact ⟨fun h => h.2 hm, fun h => ⟨fun h3 => absurd h3 (by omega), fun _ => h⟩⟩

private theorem pcsMsgMulti_appendMO {v : ShardView F EF D K} (hs : Supported M sys 1 v)
    (m : IMsg F EF D K) {j : ℕ} (hj : 4 + j < msgs.length) :
    pcsMsgMulti (msgs ++ [m]) hs hcap j = pcsMsgMulti msgs hs hcap j := by
  rcases j with _ | j
  · simp only [pcsMsgMulti, valuesOf_appendT (show 5 ≤ msgs.length by omega) m,
      comOf_appendT sys v (show 4 ≤ msgs.length by omega) m]
  · simp only [pcsMsgMulti, rawAt_append_of_ltT m hj, comAt_append_of_ltT m hj]

private theorem pcsTTensorMulti_appendMO {v : ShardView F EF D K} (hs : Supported M sys 1 v)
    (m : IMsg F EF D K) (c : UTensorAns K fslots slots width) :
    ∀ k, 4 + k ≤ msgs.length → 4 + k ≤ chals.length →
      pcsTTensorMulti (msgs ++ [m]) (chals ++ [c]) hs hcap k =
        pcsTTensorMulti msgs chals hs hcap k
  | 0, _, _ => rfl
  | k + 1, hm, hc => by
    simp only [pcsTTensorMulti, pcsTTensorMulti_appendMO hs m c k (by omega) (by omega),
      pcsMsgMulti_appendMO hs m (show 4 + k < msgs.length by omega),
      tAnsAt_append_of_lt chals c (show 4 + k < chals.length by omega)]

private theorem pcsTTensorMulti_append_succMO {v : ShardView F EF D K}
    (hs : Supported M sys 1 v) (m : IMsg F EF D K) (c : UTensorAns K fslots slots width)
    {j : ℕ} (hm : msgs.length = 4 + j) (hc : chals.length = 4 + j) :
    pcsTTensorMulti (msgs ++ [m]) (chals ++ [c]) hs hcap (j + 1) =
      (pcsTTensorMulti msgs chals hs hcap j).snoc (pcsMsgMulti (msgs ++ [m]) hs hcap j)
        (pcsChalTensorMulti (hs.paramsMulti hcap) (maxWidth (v.shape M sys))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.shape M sys))
          (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys))) j c) := by
  simp only [pcsTTensorMulti,
    pcsTTensorMulti_appendMO (msgs := msgs) (chals := chals) hs m c j (by omega) (by omega),
    show tAnsAt (chals ++ [c]) (4 + j) = c from hc ▸ tAnsAt_append_length chals c]

private theorem fractionLE_of_shardMO [Fintype K] {ε : ℝ} (h0 : 0 ≤ ε) (hm : 2 ≤ msgs.length)
    (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorMultiJ1O M sys hcap V θ B msgs chals)
    (h : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      ∀ hdr, pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? = some hdr →
        FractionLE
          (fun c : UTensorAns K fslots slots width =>
            ¬ ∀ hs : SupportedJ M sys (tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr),
              shardDoomedTensorMultiOpen θ (msgs ++ [m]) (chals ++ [c]) hs hcap) ε) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorMultiJ1O M sys hcap V θ B (msgs ++ [m]) (chals ++ [c])) ε := by
  have hraw : rawAt (msgs ++ [m]) 0 = rawAt msgs 0 := rawAt_append_of_ltT m (by omega)
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) ε :=
    FractionLE.false.mono_right h0
  rcases hdec : V.dec0 (rawAt msgs 0) with _ | pre
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
  by_cases hpre : PreOk sys B pre
  swap
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' hpre' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    exact absurd hpre' hpre
  have hbal : ∀ c : UTensorAns K fslots slots width,
      SingleShardBalDoomed M sys θ (msgs ++ [m]) (chals ++ [c]) pre := fun c =>
    singleShardBalDoomed_append_ge_twoMO hm hc m c (hd pre hdec hpre).1
  rcases hh : pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? with _ | hdr
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' _ => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    refine ⟨hbal c, fun _ hdr' hh' => ?_⟩
    rw [hh] at hh'; cases hh'
  · refine (h pre hdec hpre hdr hh).mono_left fun c hc' hgood => hc' fun pre' hdec' _ => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    refine ⟨hbal c, fun _ hdr' hh' => ?_⟩
    rw [hh] at hh'; cases hh'
    exact hgood

/-- Round `2`: union over the members of the `w12` ball. -/
private theorem fractionLE_alpha_roundMO [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hm : msgs.length = 3) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedJ M sys { v with α := c.field },
          shardDoomedTensorMultiOpen θ msgs (chals ++ [c]) hs hcap)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  by_cases htwo : logMaxHeight sys.fri.logBlowup (v.shape M sys) ≤ TwoAdicOps.twoAdicity (F := F)
  swap
  · exact hnone.mono_left fun c hc => hc fun hs => absurd hs.sup.two htwo
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallFinset (M := M) (sys := sys)
    (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit v.stage2
    v.quot w12 hθ0 hθ1 hgap hL htwo
  have hone : ∀ V ∈ S, FractionLE (fun a : K =>
      InShardBall M sys (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees
        v.hdr.stage1Commit v.stage2 v.quot θ w12 V ∧ v.CFailMem M sys V ∧
        ¬ ({ v with α := a } : ShardView F EF D K).AFailMem M sys V)
      ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K) := by
    intro V _
    by_cases hV : v.CFailMem M sys V
    · exact (fractionLE_alphaMemMO hact hV).mono_left fun a ha => ha.2.2
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun a ha => hV ha.2.1
  refine (fractionLE_tensorField hfpos
    (fractionLE_exists_mem_finset (by positivity) hS hone)).mono_left fun c hc => ?_
  by_contra hno
  refine hc fun hs => (shardDoomedTensorMultiOpen_threeMO hm).mpr fun V hV hCF => ?_
  by_contra hAF
  exact hno ⟨V, hmemS V hV, hV, hCF, hAF⟩

/-- Round `3`: union over the members of the `w12 + qw` ball, the cosets, and the separation of
the stage-1 ball. -/
private theorem fractionLE_zeta_roundMO [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, v.hdr.logDegrees.getD pos 0 ≤ sys.maxLogDegree) (hm : msgs.length = 3)
    (m : IMsg F EF D K) (q : D)
    (hd : ∀ hs : SupportedJ M sys v, shardDoomedTensorMultiOpen θ msgs chals hs hcap) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedJ M sys { v with quot := q, ζ := c.field },
          shardDoomedTensorMultiOpen θ (msgs ++ [m]) (chals ++ [c]) hs hcap)
      (L * (zetaBound sys / Fintype.card K) + cosetBound sys / Fintype.card K +
        L * (L * ((2 ^ sys.maxLogDegree : ℕ) / Fintype.card K))) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * (zetaBound sys / Fintype.card K) + cosetBound sys / Fintype.card K +
        L * (L * ((2 ^ sys.maxLogDegree : ℕ) / Fintype.card K))) :=
    FractionLE.false.mono_right (by positivity)
  have hlen : (msgs ++ [m]).length = 4 := by rw [List.length_append, hm, List.length_singleton]
  have h1 := baseRows_comOf_appendT M sys v (le_of_eq hm.symm) m (.inl rfl)
  have h2 := baseRows_comOf_appendT M sys v (le_of_eq hm.symm) m (.inr (.inr rfl))
  have h3 : ∀ root, sys.preprocessedCommit = some root →
      M.baseRows (comOf sys v (msgs ++ [m])) root = M.baseRows (comOf sys v msgs) root :=
    fun root hroot => baseRows_comOf_appendT M sys v (le_of_eq hm.symm) m (.inr (.inl hroot))
  by_cases hsup : SupportedJ M sys v
  swap
  · exact hnone.mono_left fun c hc => hc fun hs =>
      absurd (supportedJ_congr (v' := v) (v := { v with quot := q, ζ := c.field }) rfl hs) hsup
  have htwo := hsup.sup.two
  have hA := (shardDoomedTensorMultiOpen_threeMO hm).mp (hd hsup)
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallFinset (M := M) (sys := sys)
    (M.baseRows (comOf sys v (msgs ++ [m]))) v.hdr.active v.hdr.logDegrees v.hdr.stage1Commit
    v.stage2 q (fun c => w12 c + qwOf M c) hθ0 hθ1 hgap hL htwo
  have hone : ∀ W ∈ S, FractionLE (fun z : K =>
      InShardBall M sys (M.baseRows (comOf sys v (msgs ++ [m]))) v.hdr.active v.hdr.logDegrees
        v.hdr.stage1Commit v.stage2 q θ (fun c => w12 c + qwOf M c) W ∧
        v.CFailMem M sys (projShard12 M sys W) ∧
        ¬ ({ v with quot := q, ζ := z } : ShardView F EF D K).ZFailMem M sys W)
      (zetaBound sys / Fintype.card K) := by
    intro W _
    by_cases hW : InShardBall M sys (M.baseRows (comOf sys v (msgs ++ [m]))) v.hdr.active
        v.hdr.logDegrees v.hdr.stage1Commit v.stage2 q θ (fun c => w12 c + qwOf M c) W ∧
        v.CFailMem M sys (projShard12 M sys W)
    · have hV : InShardBall M sys (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees
          v.hdr.stage1Commit v.stage2 v.quot θ w12 (projShard12 M sys W) :=
        (inShardBall12_congr h1 h2 h3).mp (inShardBall_projShardLE _ hW.1)
      exact (fractionLE_zetaMemMO q hact htwo hdeg hW.1.1 (hA _ hV hW.2)).mono_left
        fun z hz => hz.2.2
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun z hz =>
        hW ⟨hz.1, hz.2.1⟩
  have hmem := fractionLE_exists_mem_finset (by positivity) hS hone
  have hoff := fractionLE_offCosets hsup.sup.active hsup.sup.height hsup.sup.two
  have hsep := fractionLE_zetaSeparates01 (M := M) (sys := sys) (θ := θ) (L := L)
    (com := M.baseRows (comOf sys v (msgs ++ [m]))) (active := v.hdr.active)
    (logDegrees := v.hdr.logDegrees) (stage1 := v.hdr.stage1Commit) hθ0 hθ1 hgap hL htwo hdeg
  refine (fractionLE_tensorField hfpos ((hmem.or hoff).or hsep)).mono_left fun c hc => ?_
  by_contra hno
  rw [not_or, not_or] at hno
  obtain ⟨⟨hno1, hno2⟩, hno3⟩ := hno
  refine hc fun hs => (shardDoomedTensorMultiOpen_four_leMO (by omega)).mpr
    ⟨fun W hW hCF => ?_, not_not.mp hno2, not_not.mp hno3, fun h5 => absurd h5 (by omega)⟩
  by_contra hZ
  exact hno1 ⟨W, hmemS W hW, hW, hCF, hZ⟩

/-- The opening rounds: the state of the opening protocol is doomed at its start, and advances
with error `εpcs`; the clauses of rounds `3` and `4` persist. -/
private theorem fractionLE_pcs_roundMO [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {v : ShardView F EF D K}
    (hs : SupportedJ M sys v)
    (hpcs : RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
          (hs.sup.paramsMulti hcap).queries))
      fun _ => εpcs)
    (hm : 4 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : shardDoomedTensorMultiOpen θ msgs chals hs hcap) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ shardDoomedTensorMultiOpen θ (msgs ++ [m]) (chals ++ [c]) hs hcap) εpcs := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) εpcs :=
    FractionLE.false.mono_right hεpcs
  have hlen : (msgs ++ [m]).length = msgs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  have hcom : comOf sys v (msgs ++ [m]) = comOf sys v msgs := comOf_appendT sys v hm m
  obtain ⟨hA, hOff, hSep, hP⟩ := (shardDoomedTensorMultiOpen_four_leMO hm).mp hd
  rcases Nat.lt_or_ge (msgs.length - 4) ((hs.sup.paramsMulti hcap).rounds + 2) with hj | hj
  · obtain ⟨j, hj'⟩ : ∃ j, msgs.length = 4 + j := ⟨msgs.length - 4, by omega⟩
    have hdoom : grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
        (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
          (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
          (hs.sup.paramsMulti hcap).queries) j
        (pcsTTensorMulti msgs chals hs.sup hcap j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact grindDoomed_nil (doomedTensorMultiJoint_zero _ _ _ _ _ _)
      · exact (pcsDoomedTensorMultiJointJ_iffMO (by omega)).mp (hP (by omega))
    have hbits : powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)) j ≤ width := by
      unfold powBitsMulti; split_ifs <;> omega
    have hfslots_v : tensorNumChallenges (maxWidth (v.shape M sys)) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.shape M sys)) ≤ fslots :=
      (tensorNumChallenges_starkShape_le_fslotsBound sys M.extData.d hs.sup.active.le
        v.hdr.logDegrees).trans hfslots
    have hfpos : 0 < fslots := lt_of_lt_of_le (pos_fslotsBound sys M.extData.d) hfslots
    have hbound := fractionLE_pcsChalTensorMulti (fslots := fslots) (slots := slots)
      (width := width) (hs.sup.paramsMulti hcap) (maxWidth (v.shape M sys))
      (maxOpeningsPerHeight sys.fri.logBlowup (v.shape M sys))
      (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys))) j hfslots_v hfpos hslots
      hbits (hs.sup.two.trans hwidth)
      (hpcs j (by omega) (pcsTTensorMulti msgs chals hs.sup hcap j)
        (pcsMsgMulti (msgs ++ [m]) hs.sup hcap j) hdoom)
    refine hbound.mono_left fun c hc' hgd => hc' ?_
    refine (shardDoomedTensorMultiOpen_four_leMO (by omega)).mpr
      ⟨(by rw [hcom]; exact hA), hOff, (by rw [hcom]; exact hSep), fun _ => ?_⟩
    refine (pcsDoomedTensorMultiJointJ_iffMO (n := j + 1) (by omega)).mpr ?_
    rw [pcsTTensorMulti_append_succMO hs.sup m c hj' (hc.trans hj')]
    exact hgd
  · have h5 : 5 ≤ msgs.length := by omega
    refine hnone.mono_left fun c hc' => hc' ?_
    refine (shardDoomedTensorMultiOpen_four_leMO (by omega)).mpr
      ⟨(by rw [hcom]; exact hA), hOff, (by rw [hcom]; exact hSep), fun _ => ?_⟩
    refine (pcsDoomedTensorMultiJointJ_iffMO (n := (hs.sup.paramsMulti hcap).rounds + 2)
      (by omega)).mpr ?_
    rw [pcsTTensorMulti_appendMO hs.sup m c ((hs.sup.paramsMulti hcap).rounds + 2) (by omega)
      (by omega)]
    exact (pcsDoomedTensorMultiJointJ_iffMO (by omega)).mp (hP h5)

/-- **One round of `sdoomedTensorMultiJ1O`** (multi-arity single-shard Johnson state function
with selection by the openings): the round errors are those of `roundErrJ1O`. -/
theorem fractionLE_sdoomedTensorMultiJ1O [Fintype K] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {L : ℕ} {εpcs : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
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
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorMultiJ1O M sys hcap V θ B msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorMultiJ1O M sys hcap V θ B (msgs ++ [m]) (chals ++ [c]))
      (roundErrJ1O M sys B L εpcs msgs.length) := by
  have hfpos : 0 < fslots := lt_of_lt_of_le (pos_fslotsBound sys M.extData.d) hfslots
  by_cases h0 : msgs.length = 0
  · have hr : roundErrJ1O M sys B L εpcs msgs.length =
        L * ((2 * itemBound sys B : ℕ) / Fintype.card K) := by
      simp [roundErrJ1O, roundErrJ1, h0]
    rw [hr]
    exact (fractionLE_bal_round0MO (V := V) hheightOk htwo hfpos hθ0 hθ1 hgap hL h0
      (hlen.trans h0) m).mono_left fun c hc hgood => hc fun pre hdec hpre =>
      ⟨hgood pre hdec hpre, fun h3' => absurd h3' (by rw [List.length_append, h0]; simp)⟩
  by_cases h1 : msgs.length = 1
  · have hr : roundErrJ1O M sys B L εpcs msgs.length =
        L * ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K) := by
      simp [roundErrJ1O, roundErrJ1, h1]
    rw [hr]
    exact (fractionLE_bal_round1MO (V := V) hheightOk htwo hfpos hθ0 hθ1 hgap hL h1
      (hlen.trans h1) m (fun pre hdec hpre => (hd pre hdec hpre).1)).mono_left
      fun c hc hgood => hc fun pre hdec hpre =>
      ⟨hgood pre hdec hpre, fun h3' => absurd h3' (by rw [List.length_append, h1]; simp)⟩
  by_cases h2 : msgs.length = 2
  · have hr : roundErrJ1O M sys B L εpcs msgs.length =
        L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K) := by
      simp [roundErrJ1O, roundErrJ1, h2]
    rw [hr]
    refine fractionLE_of_shardMO (by positivity) (by omega) hlen m hd
      fun pre hdec hpre hdr hh => ?_
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_alpha_roundMO (hcap := hcap) (θ := θ) (msgs := msgs ++ [m])
      (chals := chals) hfpos hθ0 hθ1 hgap hL (v := tViewOf M (msgs ++ [m]) chals hdr)
      hok.active.le (by rw [List.length_append, h2, List.length_singleton])).mono_left
      fun c hc hgood => hc ?_
    rw [tViewOf_append_two hdr (hlen.trans h2) c]
    exact hgood
  by_cases h3 : msgs.length = 3
  · have hr : roundErrJ1O M sys B L εpcs msgs.length =
        (L * (zetaBound sys / Fintype.card K) + cosetBound sys / Fintype.card K +
          L * (L * ((2 ^ sys.maxLogDegree : ℕ) / Fintype.card K)) : ℝ) := by
      simp [roundErrJ1O, roundErrJ1, h3]
    rw [hr]
    refine fractionLE_of_shardMO (by positivity) (by omega) hlen m hd
      fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_zeta_roundMO hfpos hθ0 hθ1 hgap hL (v := tViewOf M msgs chals hdr)
      hok.active.le hok.logDegree_le h3 m ((digestsIn m.1).getD 0 default)
      ((hd pre hdec hpre).2 (by omega) hdr hh)).mono_left fun c hc hgood => hc ?_
    rw [tViewOf_append_three hdr h3 (hlen.trans h3) m c]
    exact hgood
  have h4 : 4 ≤ msgs.length := by omega
  have hr : roundErrJ1O M sys B L εpcs msgs.length = εpcs := by
    simp [roundErrJ1O, roundErrJ1, h0, h1, h2, h3]
  rw [hr]
  refine fractionLE_of_shardMO hεpcs (by omega) hlen m hd fun pre hdec hpre hdr hh => ?_
  rw [rawAt_append_of_ltT m (by omega)] at hh
  have hv := fun c : UTensorAns K fslots slots width =>
    tViewOf_append (M := M) (chals := chals) hdr h4 (by omega) m c
  by_cases hsup : SupportedJ M sys (tViewOf M msgs chals hdr)
  · refine (fractionLE_pcs_roundMO hεpcs hfslots hslots hcommit hquery hwidth hsup
      (hpcs _ hsup) h4 hlen m ((hd pre hdec hpre).2 (by omega) hdr hh hsup)).mono_left
      fun c hc hgood => hc ?_
    rw [hv c]
    exact fun _ => hgood
  · refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc ?_
    rw [hv c]
    exact fun hs => absurd hs hsup

/-- The empty transcript is doomed for `sdoomedTensorMultiJ1O`. -/
theorem sdoomedTensorMultiJ1O_nil :
    sdoomedTensorMultiJ1O (fslots := fslots) (slots := slots) (width := width)
      M sys hcap V θ B [] [] :=
  fun _ _ _ => ⟨fun _ _ => ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩,
    fun h => absurd h (by simp)⟩

end MultiJ1O

/-! ## The sponge bound -/

section MultiJ1OSponge

variable {fslots slots width : ℕ} [DecidableEq F] [DecidableEq EF]
variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (θ : ℝ) (B : Bounds)

/-- **Concrete `c = 3 / 2` bound for multi-arity single-shard Johnson + LogUp with selection by
the openings (`sdoomedTensorMultiJ1O`).** -/
theorem prob_not_goodLogTensorMultiSpongeJ1O_le [Fintype K] [Fintype D] [Nonempty D]
    (V : Variant F EF D) (r : ℕ) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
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
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorMultiJ1O M sys hcap V θ B) s₀ r l) c [] ≤
      N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorMultiJ1O hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots
        hcommit hquery hwidth hpcs hlen m hd).mono_right (hε msgs.length))
    hc

end MultiJ1OSponge

end Cryptix.CertiFRI.Exec.Stark
