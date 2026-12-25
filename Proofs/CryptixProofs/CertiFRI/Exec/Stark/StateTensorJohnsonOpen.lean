import CryptixProofs.CertiFRI.Exec.Stark.ZetaSeparates
import CryptixProofs.CertiFRI.Exec.Stark.SpongeGoodLogTensor

/-!
# Round-by-round soundness of the single-shard state function with selection by the openings

The state function `sdoomedTensorJ1O` (`Exec/Stark/OneShardOpenDefs.lean`) charges the constraint
rounds member by member over the shard ball, adds the separation of the stage-1 ball at `ζ`, and
keeps the opening protocol doomed unconditionally. Each round is bounded as for `sdoomedTensorJ1L`:

* rounds `0` and `1` (`β`, `γ`) are the LogUp rounds of the stage-1 ball;
* round `2` (`α`): a member of the `w12` ball that fails a constraint has a non-zero `α`-fold
  except for at most `(constraintBound - 1) / |K|` of the challenges; a union over the at most `L`
  members of the ball;
* round `3` (`ζ`): a member of the `w12 + qw` ball whose projection fails a constraint has, by the
  state after round `2`, a projection with a non-zero `α`-fold, and then fails the identity at `ζ`
  except for at most `zetaBound / |K|` of the points; a union over the ball, plus the points on the
  cosets and the points at which two members of the stage-1 ball agree
  (`fractionLE_zetaSeparates01`);
* the opening rounds: the round-by-round soundness of the joint tensor opening protocol.

## Main results
* `fractionLE_shardAlphaFailMem`, `fractionLE_shardZetaFailMem`: the per-member `α` and `ζ`
  union bounds over the shard ball.
* `fractionLE_sdoomedTensorJ1O`, `sdoomedTensorJ1O_nil`: one round of `sdoomedTensorJ1O` costs at
  most `roundErrJ1O`, and the empty transcript is doomed.
* `sdoomedTensorJ1O_imp_J1L`: the state function refines `sdoomedTensorJ1L`.
* `prob_not_goodLogTensorSpongeJ1O_le`: the probability that a sponge computation produces a log
  that is not good for `sdoomedTensorJ1O`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr
  OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D]

/-! ## Per-member union bounds over the shard ball -/

section Members

variable {M : StarkModel F EF K} {sys : System F D}

private theorem le_foldr_maxO {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- **Round `2` (`α`), member by member**: the challenges `α` for which some member of the `w12`
shard ball fails a constraint but has a zero `α`-folded constraint for every active circuit form a
fraction at most `L · (constraintBound - 1) / |K|`. -/
theorem fractionLE_shardAlphaFailMem [Fintype K] {θ : ℝ} {L : ℕ} {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K}
    {accs : Array K} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwo : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hact : active.size ≤ sys.circuits.size) :
    FractionLE
      (fun α : K => ∃ V : ShardTuple sys active w12 K,
        InShardBall M sys com active logDegrees stage1 stage2 quot θ w12 V ∧
        (∃ i : Fin (activeIndices active).length,
          CircCFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (V i))) ∧
        ∀ i : Fin (activeIndices active).length,
          ¬ CircAFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (V i)) α)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallFinset (M := M) (sys := sys) com active logDegrees
    stage1 stage2 quot w12 hθ0 hθ1 hgap hL htwo
  have hone : ∀ V ∈ S, FractionLE (fun α : K =>
      InShardBall M sys com active logDegrees stage1 stage2 quot θ w12 V ∧
        (∃ i : Fin (activeIndices active).length,
          CircCFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (V i))) ∧
        ∀ i : Fin (activeIndices active).length,
          ¬ CircAFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (V i)) α)
      ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K) := by
    intro V _
    by_cases hV : InShardBall M sys com active logDegrees stage1 stage2 quot θ w12 V ∧
        ∃ i : Fin (activeIndices active).length,
          CircCFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (V i))
    · obtain ⟨-, i, r, hr, idx, hne⟩ := hV
      have hp : ((activeIndices active)[i], i.val) ∈ (activeIndices active).zipIdx :=
        getElem_mem_zipIdx (activeIndices active) i
      have hsize : (circRowVals M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
            (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (V i))
          (M.gen (logDegrees.getD i.val 0) ^ r)).size ≤ constraintBound sys M.extData.d := by
        rw [circRowVals, size_constraintVals]
        exact le_foldr_maxO (List.mem_map_of_mem
          (f := fun c : Circuit F =>
            c.graph.zeros.size + lookupGroups c.graph.lookups.size c.lookupGroupSize * M.extData.d)
          (getD_mem_circuitsJ hact hp))
      have hle : (((circRowVals M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
            (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (V i))
          (M.gen (logDegrees.getD i.val 0) ^ r)).size - 1 : ℕ) : ℝ) / Fintype.card K ≤
          ((constraintBound sys M.extData.d - 1 : ℕ) : ℝ) / Fintype.card K :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hsize 1))
          (Nat.cast_nonneg _)
      refine ((fractionLE_foldAlpha _ ⟨idx, hne⟩).mono_left fun α hα' => ?_).mono_right hle
      by_contra hfold
      exact hα'.2.2 i ⟨r, hr, hfold⟩
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun α h => hV ⟨h.1, h.2.1⟩
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun α hα => ?_
  obtain ⟨V, hV, hrest⟩ := hα
  exact ⟨V, hmemS V hV, hV, hrest⟩

/-- **Round `3` (`ζ`), member by member**: if every member of the `w12` ball that fails a
constraint has a non-zero `α`-folded constraint, then the points `ζ` for which some member of the
`w12 + qw` ball has a projection failing a constraint but satisfies the identity at `ζ` for every
active circuit form a fraction at most `L · zetaBound / |K|`. -/
theorem fractionLE_shardZetaFailMem [Fintype K] {θ : ℝ} {L : ℕ} {com : Compiled.Committed K D}
    {active : Array Bool} {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K}
    {accs : Array K} {α : K} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (htwoS : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d active logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F))
    (hact : active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, logDegrees.getD pos 0 ≤ sys.maxLogDegree)
    (h : ∀ V : ShardTuple sys active w12 K,
      InShardBall M sys com active logDegrees stage1 stage2 quot θ w12 V →
      (∃ i : Fin (activeIndices active).length,
        CircCFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
            (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (V i))) →
      ∃ i : Fin (activeIndices active).length,
        CircAFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
            (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (V i)) α) :
    FractionLE
      (fun ζ : K => ∃ W : ShardTuple sys active (fun c => w12 c + qwOf M c) K,
        InShardBall M sys com active logDegrees stage1 stage2 quot θ
          (fun c => w12 c + qwOf M c) W ∧
        (∃ i : Fin (activeIndices active).length,
          CircCFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default))
              (projShard12 M sys W i))) ∧
        ∀ i : Fin (activeIndices active).length,
          ¬ CircZFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (W i)) α ζ)
      (L * (zetaBound sys / Fintype.card K)) := by
  obtain ⟨S, hS, hmemS⟩ := exists_shardBallFinset (M := M) (sys := sys) com active logDegrees
    stage1 stage2 quot (fun c => w12 c + qwOf M c) hθ0 hθ1 hgap hL htwoS
  have hone : ∀ W ∈ S, FractionLE (fun ζ : K =>
      InShardBall M sys com active logDegrees stage1 stage2 quot θ (fun c => w12 c + qwOf M c) W ∧
        (∃ i : Fin (activeIndices active).length,
          CircCFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default))
              (projShard12 M sys W i))) ∧
        ∀ i : Fin (activeIndices active).length,
          ¬ CircZFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default)) (W i)) α ζ)
      (zetaBound sys / Fintype.card K) := by
    intro W _
    by_cases hW : InShardBall M sys com active logDegrees stage1 stage2 quot θ
        (fun c => w12 c + qwOf M c) W ∧
        ∃ i : Fin (activeIndices active).length,
          CircCFail M sys logDegrees β γ acc0 accs ((activeIndices active)[i], i.val)
            (colsOfTuple (sys.circuits.getD (activeIndices active)[i] default)
              (qwOf M (sys.circuits.getD (activeIndices active)[i] default))
              (projShard12 M sys W i))
    · obtain ⟨hW, hCF⟩ := hW
      obtain ⟨i, hAi⟩ := h (projShard12 M sys W) (inShardBall_projShardLE _ hW) hCF
      set c := sys.circuits.getD (activeIndices active)[i] default
      set k := logDegrees.getD i.val 0
      have hp : ((activeIndices active)[i], i.val) ∈ (activeIndices active).zipIdx :=
        getElem_mem_zipIdx (activeIndices active) i
      have hh : k + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) :=
        (height_le_logMaxHeight_of_mem hp).trans htwoS
      have hprim : IsPrimitiveRoot (M.gen k) (2 ^ k) :=
        M.generator _ ((Nat.le_add_right _ _).trans hh)
      have hbound : (c.zetaDegree (2 ^ k) (2 ^ k) : ℝ) / Fintype.card K ≤
          zetaBound sys / Fintype.card K := by
        refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
        exact (le_foldr_maxO (List.mem_map_of_mem
          (f := fun k => c.zetaDegree (2 ^ k) (2 ^ k))
          (List.mem_range.mpr (Nat.lt_succ_of_le (hdeg i.val))))).trans
          (le_foldr_maxO (List.mem_map_of_mem
            (f := fun c : Circuit F =>
              ((List.range (sys.maxLogDegree + 1)).map fun k =>
                c.zetaDegree (2 ^ k) (2 ^ k)).foldr max 0)
            (getD_mem_circuitsJ hact hp)))
      obtain ⟨hpre, hmain, hs2⟩ := colsOfTuple_projTuple c (qwOf M c) (W i)
      obtain ⟨r, -, hne⟩ := (circAFail_congr hpre hmain hs2).mp hAi
      refine ((fractionLE_zeta (n := 2 ^ k) M.base.toModel M.extData.basis M.extData.d
        M.extData.table c (M.gen k) (degLE_colsOfTuple c (qwOf M c) (hW.1 i))
        (shardPublics M β γ acc0 accs i.val)
        (deltaScaled M.extData.d (2 ^ k) (M.gen k) (shardPublics M β γ acc0 accs i.val)) α
        ⟨M.gen k ^ r, ?_, ?_⟩).mono_left fun ζ hζ' => ?_).mono_right hbound
      · rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
      · rw [eval_compPoly]; exact hne
      · by_contra hfail; exact hζ'.2.2 i hfail
    · exact (FractionLE.false.mono_right (by positivity)).mono_left fun ζ h => hW ⟨h.1, h.2.1⟩
  refine (fractionLE_exists_mem_finset (by positivity) hS hone).mono_left fun ζ hζ => ?_
  obtain ⟨W, hW, hrest⟩ := hζ
  exact ⟨W, hmemS W hW, hW, hrest⟩

end Members

/-! ## The state function, round by round -/

section BinaryJ1O

variable [DecidableEq D] {fslots slots width : ℕ} {M : StarkModel F EF K} {sys : System F D}
  {V : Variant F EF D} {θ : ℝ} {B : Bounds} {msgs : List (IMsg F EF D K)}
  {chals : List (UTensorAns K fslots slots width)}

omit [DecidableEq D] in
private theorem singleShardBalDoomed_append_ge_twoO {pre : BatchPreamble F D}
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

private theorem fractionLE_bal_round0O [Fintype K] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hfpos : 0 < fslots) {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hm : msgs.length = 0) (hc : chals.length = 0) (m : IMsg F EF D K) :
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

private theorem fractionLE_bal_round1O [Fintype K] (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hfpos : 0 < fslots) {L : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hm : msgs.length = 1) (hc : chals.length = 1) (m : IMsg F EF D K)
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

private theorem pcsDoomedTensorJointJ_iffO {v : ShardView F EF D K} {hs : SupportedJ M sys v}
    {n : ℕ} (hn : min (msgs.length - 4) (hs.sup.params.rounds + 2) = n) :
    PcsDoomedTensorJointJ θ msgs chals hs ↔
      grindDoomed (powBits sys.fri (v.shape M sys))
        (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries) n
        (pcsTTensor msgs chals hs.sup n) := by
  subst hn; rfl

private theorem shardDoomedTensorOpen_three {v : ShardView F EF D K} {hs : SupportedJ M sys v}
    (hm : msgs.length = 3) :
    shardDoomedTensorOpen θ msgs chals hs ↔
      ∀ V : ShardTuple sys v.hdr.active w12 K,
        InShardBall M sys (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees
          v.hdr.stage1Commit v.stage2 v.quot θ w12 V →
        v.CFailMem M sys V → v.AFailMem M sys V :=
  ⟨fun h => h.1 hm, fun h => ⟨fun _ => h, fun h4 => absurd h4 (by omega)⟩⟩

private theorem shardDoomedTensorOpen_four {v : ShardView F EF D K} {hs : SupportedJ M sys v}
    (hm : msgs.length = 4) :
    shardDoomedTensorOpen θ msgs chals hs ↔
      (∀ W : ShardTuple sys v.hdr.active (fun c => w12 c + qwOf M c) K,
        InShardBall M sys (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees
          v.hdr.stage1Commit v.stage2 v.quot θ (fun c => w12 c + qwOf M c) W →
        v.CFailMem M sys (projShard12 M sys W) → v.ZFailMem M sys W) ∧
      v.Off M sys ∧
      ZetaSeparates01 M sys θ (M.baseRows (comOf sys v msgs)) v.hdr.active v.hdr.logDegrees
        v.hdr.stage1Commit v.ζ :=
  ⟨fun h => ⟨(h.2 (by omega)).1, (h.2 (by omega)).2.1, (h.2 (by omega)).2.2.1⟩,
    fun h => ⟨fun h3 => absurd h3 (by omega),
      fun _ => ⟨h.1, h.2.1, h.2.2, fun h5 => absurd h5 (by omega)⟩⟩⟩

private theorem fractionLE_of_shardJ1O [Fintype K] {ε : ℝ} (h0 : 0 ≤ ε) (hm : 2 ≤ msgs.length)
    (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorJ1O M sys V θ B msgs chals)
    (h : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      ∀ hdr, pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? = some hdr →
        FractionLE
          (fun c : UTensorAns K fslots slots width =>
            ¬ ∀ hs : SupportedJ M sys (tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr),
              shardDoomedTensorOpen θ (msgs ++ [m]) (chals ++ [c]) hs) ε) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorJ1O M sys V θ B (msgs ++ [m]) (chals ++ [c])) ε := by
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
    singleShardBalDoomed_append_ge_twoO hm hc m c (hd pre hdec hpre).1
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

private theorem fractionLE_alpha_roundJ1O [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hm : msgs.length = 3) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedJ M sys { v with α := c.field },
          shardDoomedTensorOpen θ msgs (chals ++ [c]) hs)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  by_cases htwo : logMaxHeight sys.fri.logBlowup (v.shape M sys) ≤ TwoAdicOps.twoAdicity (F := F)
  swap
  · exact hnone.mono_left fun c hc => hc fun hs => absurd hs.sup.two htwo
  refine (fractionLE_tensorField hfpos
    (fractionLE_shardAlphaFailMem (com := M.baseRows (comOf sys v msgs))
      (stage1 := v.hdr.stage1Commit) (stage2 := v.stage2)
      (quot := v.quot) (β := v.β) (γ := v.γ) (acc0 := M.ext.toModel v.acc0)
      (accs := v.accs.map M.ext.toModel) hθ0 hθ1 hgap hL htwo hact)).mono_left
    fun c hc => ?_
  by_contra hno
  refine hc fun hs => (shardDoomedTensorOpen_three hm).mpr fun W hW hCF => ?_
  by_contra hAF
  exact hno ⟨W, hW, hCF, fun i hi => hAF ⟨i, hi⟩⟩

private theorem fractionLE_zeta_roundJ1O [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {v : ShardView F EF D K} (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, v.hdr.logDegrees.getD pos 0 ≤ sys.maxLogDegree) (hm : msgs.length = 3)
    (m : IMsg F EF D K) (q : D)
    (hd : ∀ hs : SupportedJ M sys v, shardDoomedTensorOpen θ msgs chals hs) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedJ M sys { v with quot := q, ζ := c.field },
          shardDoomedTensorOpen θ (msgs ++ [m]) (chals ++ [c]) hs)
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
  have hmem0 := (shardDoomedTensorOpen_three hm).mp (hd hsup)
  have hmem : ∀ V : ShardTuple sys v.hdr.active w12 K,
      InShardBall M sys (M.baseRows (comOf sys v (msgs ++ [m]))) v.hdr.active v.hdr.logDegrees
        v.hdr.stage1Commit v.stage2 q θ w12 V →
      v.CFailMem M sys V → v.AFailMem M sys V := fun V hV =>
    hmem0 V ((inShardBall12_congr h1 h2 h3).mp hV)
  have htwo := hsup.sup.two
  refine (fractionLE_tensorField hfpos
    (((fractionLE_shardZetaFailMem (com := M.baseRows (comOf sys v (msgs ++ [m])))
      (stage1 := v.hdr.stage1Commit)
      (stage2 := v.stage2) (quot := q) (β := v.β) (γ := v.γ) (acc0 := M.ext.toModel v.acc0)
      (accs := v.accs.map M.ext.toModel) (α := v.α) hθ0 hθ1 hgap hL htwo hact hdeg hmem).or
    (fractionLE_offCosets hsup.sup.active hsup.sup.height htwo)).or
    (fractionLE_zetaSeparates01 (com := M.baseRows (comOf sys v (msgs ++ [m])))
      (stage1 := v.hdr.stage1Commit) hθ0 hθ1 hgap hL htwo hdeg))).mono_left fun c hc => ?_
  by_contra hno
  simp only [not_or, not_not] at hno
  obtain ⟨⟨hZ, hoff⟩, hsep⟩ := hno
  refine hc fun hs => (shardDoomedTensorOpen_four hlen).mpr ⟨fun W hW hCF => ?_, hoff, hsep⟩
  by_contra hZF
  exact hZ ⟨W, hW, hCF, fun i hi => hZF ⟨i, hi⟩⟩

private theorem fractionLE_pcs_roundJ1O [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width) {v : ShardView F EF D K}
    (hs : SupportedJ M sys v)
    (hpcs : RbrSound (hs.sup.params.rounds + 2)
      (grindDoomed (powBits sys.fri (v.shape M sys))
        (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
      fun _ => εpcs)
    (hm : 4 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : shardDoomedTensorOpen θ msgs chals hs) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ shardDoomedTensorOpen θ (msgs ++ [m]) (chals ++ [c]) hs) εpcs := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) εpcs :=
    FractionLE.false.mono_right hεpcs
  have hlen : (msgs ++ [m]).length = msgs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  have hcom : comOf sys v (msgs ++ [m]) = comOf sys v msgs := comOf_appendT sys v hm m
  obtain ⟨hmem, hoff, hsep, hP⟩ := hd.2 hm
  have hext : ∀ c : UTensorAns K fslots slots width,
      PcsDoomedTensorJointJ θ (msgs ++ [m]) (chals ++ [c]) hs →
      shardDoomedTensorOpen θ (msgs ++ [m]) (chals ++ [c]) hs := by
    intro c hPc
    refine ⟨fun h3 => absurd h3 (by omega), fun _ => ?_⟩
    rw [hcom]
    exact ⟨hmem, hoff, hsep, fun _ => hPc⟩
  rcases Nat.lt_or_ge (msgs.length - 4) (hs.sup.params.rounds + 2) with hj | hj
  · obtain ⟨j, hj'⟩ : ∃ j, msgs.length = 4 + j := ⟨msgs.length - 4, by omega⟩
    have hdoom : grindDoomed (powBits sys.fri (v.shape M sys))
        (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
          (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries) j
        (pcsTTensor msgs chals hs.sup j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact grindDoomed_nil (doomedTensorJoint_zero _ _ _ _ _ _)
      · exact (pcsDoomedTensorJointJ_iffO (by omega)).mp (hP (by omega))
    have hbits : powBits sys.fri (v.shape M sys) j ≤ width := by
      unfold powBits; split_ifs <;> omega
    have hfslots_v : tensorNumChallenges (maxWidth (v.shape M sys)) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.shape M sys)) ≤ fslots :=
      (tensorNumChallenges_starkShape_le_fslotsBound sys M.extData.d hs.sup.active.le
        v.hdr.logDegrees).trans hfslots
    have hfpos : 0 < fslots := lt_of_lt_of_le (pos_fslotsBound sys M.extData.d) hfslots
    have hbound := fractionLE_pcsChalTensor (fslots := fslots) (slots := slots) (width := width)
      hs.sup.params (maxWidth (v.shape M sys))
      (maxOpeningsPerHeight sys.fri.logBlowup (v.shape M sys))
      (powBits sys.fri (v.shape M sys)) j hfslots_v hfpos hslots hbits (hs.sup.two.trans hwidth)
      (hpcs j (by omega) (pcsTTensor msgs chals hs.sup j) (pcsMsg (msgs ++ [m]) hs.sup j) hdoom)
    refine hbound.mono_left fun c hc' hgd => hc' (hext c ?_)
    refine (pcsDoomedTensorJointJ_iffO (n := j + 1) (by omega)).mpr ?_
    rw [pcsTTensor_append_succ hs.sup m c hj' (hc.trans hj')]
    exact hgd
  · have h5 : 5 ≤ msgs.length := by omega
    refine hnone.mono_left fun c hc' => hc' (hext c ?_)
    refine (pcsDoomedTensorJointJ_iffO (n := hs.sup.params.rounds + 2) (by omega)).mpr ?_
    rw [pcsTTensor_append hs.sup m c (hs.sup.params.rounds + 2) (by omega) (by omega)]
    exact (pcsDoomedTensorJointJ_iffO (by omega)).mp (hP h5)

/-- **One round of `sdoomedTensorJ1O`**: from a doomed transcript, a fresh challenge leaves the
state doomed except for a fraction at most `roundErrJ1O` of the challenges. -/
theorem fractionLE_sdoomedTensorJ1O [Fintype K] (hheightOk : sys.HeightOk)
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
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorJ1O M sys V θ B msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorJ1O M sys V θ B (msgs ++ [m]) (chals ++ [c]))
      (roundErrJ1O M sys B L εpcs msgs.length) := by
  have hfpos : 0 < fslots := lt_of_lt_of_le (pos_fslotsBound sys M.extData.d) hfslots
  rcases (by omega : msgs.length = 0 ∨ msgs.length = 1 ∨ msgs.length = 2 ∨ msgs.length = 3 ∨
    4 ≤ msgs.length) with h0 | h1 | h2 | h3 | h4
  · rw [roundErrJ1O, roundErrJ1, h0, ite_eq_left rfl, ite_eq_right (by omega), add_zero]
    refine (fractionLE_bal_round0O (V := V) hheightOk htwo hfpos hθ0 hθ1 hgap hL h0
      (hlen.trans h0) m).mono_left fun c hc hgood => hc fun pre hdec hpre =>
      ⟨hgood pre hdec hpre, fun h3' => absurd h3' (by rw [List.length_append, h0]; simp)⟩
  · rw [roundErrJ1O, roundErrJ1, h1, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), add_zero]
    refine (fractionLE_bal_round1O (V := V) hheightOk htwo hfpos hθ0 hθ1 hgap hL h1
      (hlen.trans h1) m (fun pre hdec hpre => (hd pre hdec hpre).1)).mono_left
      fun c hc hgood => hc fun pre hdec hpre =>
      ⟨hgood pre hdec hpre, fun h3' => absurd h3' (by rw [List.length_append, h1]; simp)⟩
  · rw [roundErrJ1O, roundErrJ1, h2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      ite_eq_right (by omega), add_zero]
    refine fractionLE_of_shardJ1O (by positivity) (by omega) hlen m hd
      fun pre hdec hpre hdr hh => ?_
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_alpha_roundJ1O (θ := θ) (msgs := msgs ++ [m]) (chals := chals) hfpos
      hθ0 hθ1 hgap hL (v := tViewOf M (msgs ++ [m]) chals hdr) hok.active.le
      (by rw [List.length_append, h2, List.length_singleton])).mono_left
      fun c hc hgood => hc ?_
    rw [tViewOf_append_two hdr (hlen.trans h2) c]
    exact hgood
  · rw [roundErrJ1O, roundErrJ1, h3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl, ite_eq_left rfl]
    refine fractionLE_of_shardJ1O (by positivity) (by omega) hlen m hd
      fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_zeta_roundJ1O hfpos hθ0 hθ1 hgap hL (v := tViewOf M msgs chals hdr)
      hok.active.le hok.logDegree_le h3 m ((digestsIn m.1).getD 0 default)
      ((hd pre hdec hpre).2 (by omega) hdr hh)).mono_left fun c hc hgood => hc ?_
    rw [tViewOf_append_three hdr h3 (hlen.trans h3) m c]
    exact hgood
  · rw [roundErrJ1O, roundErrJ1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    refine fractionLE_of_shardJ1O hεpcs (by omega) hlen m hd fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hv := fun c : UTensorAns K fslots slots width =>
      tViewOf_append (M := M) (chals := chals) hdr h4 (by omega) m c
    by_cases hsup : SupportedJ M sys (tViewOf M msgs chals hdr)
    · refine (fractionLE_pcs_roundJ1O hεpcs hfslots hslots hwidth hcommit hquery hsup
        (hpcs _ hsup) h4 hlen m ((hd pre hdec hpre).2 (by omega) hdr hh hsup)).mono_left
        fun c hc hgood => hc ?_
      rw [hv c]
      exact fun _ => hgood
    · refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc ?_
      rw [hv c]
      exact fun hs => absurd hs hsup

/-- The empty transcript is doomed for `sdoomedTensorJ1O`. -/
theorem sdoomedTensorJ1O_nil :
    sdoomedTensorJ1O (fslots := fslots) (slots := slots) (width := width) M sys V θ B [] [] :=
  fun _ _ _ => ⟨fun _ _ => ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩,
    fun h => absurd h (by simp)⟩

/-- **`sdoomedTensorJ1O` refines `sdoomedTensorJ1L`**: the member-by-member constraint rounds
imply the universal ones, and the unconditional opening clause implies the conditional one. -/
theorem sdoomedTensorJ1O_imp_J1L (hd : sdoomedTensorJ1O M sys V θ B msgs chals) :
    sdoomedTensorJ1L M sys V θ B msgs chals := by
  intro pre hdec hpre
  refine ⟨(hd pre hdec hpre).1, fun h3 hdr hh hs hCF => ?_⟩
  have hO := (hd pre hdec hpre).2 h3 hdr hh hs
  refine ⟨fun hm V hV => hO.1 hm V hV (hCF V hV), fun hm => ?_⟩
  obtain ⟨hmem, hoff, -, hP⟩ := hO.2 hm
  exact ⟨⟨fun W hW => hmem W hW (hCF _ (inShardBall_projShardLE _ hW)), hoff⟩,
    fun h5 _ => hP h5⟩

end BinaryJ1O

/-! ## The bad-log probability -/

section BinaryJ1OSponge

variable [DecidableEq D] [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ}
  (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- **The probability of a bad log for `sdoomedTensorJ1O`** in an `N`-query sponge computation,
when every round error `roundErrJ1O` is at most `εmax`. -/
theorem prob_not_goodLogTensorSpongeJ1O_le [Fintype K] [Fintype D] [Nonempty D]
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
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1O M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorJ1O M sys V θ B) s₀ r l) c [] ≤
      N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorJ1O hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit
        hquery hwidth hpcs hlen m hd).mono_right (hε msgs.length))
    hc

end BinaryJ1OSponge

end Cryptix.CertiFRI.Exec.Stark
