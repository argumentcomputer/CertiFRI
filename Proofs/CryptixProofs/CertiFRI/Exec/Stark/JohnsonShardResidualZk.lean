import CryptixProofs.CertiFRI.Exec.Stark.JohnsonShardBallZk

/-!
# The LogUp residual of a hiding shard tuple

The circuits of the hiding check (`System.hidingView`) differ from those of the system only in
`maxConstraintDegree`, which the constraint values on the rows of the trace do not read; so the
row constraints of the hiding check are those of the system (`circRowVals_hidingView`,
`circCFail_hidingView_iff`). Consequently a shard-wide tuple of a hiding proof satisfying every
row constraint of every active circuit telescopes its accumulators exactly as in
`Exec/Stark/JohnsonShardBall.lean`: the residual of the proof is the LogUp sum of the lookup
messages of the tuple's `pre ++ main` projection (`toModel_residual_of_shardTupleZk`). The
hypotheses on the proof are the facts `shapeOkZk` gives (`ShapeZkFacts`, `active_of_shapeOkZk`).

The rows of a trace of `2 ^ k` rows are the points of the subgroup of order `2 ^ k`, whatever the
degree of the columns; the identity holds for tuples of degree up to `2 ^ (k + 1)`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] {M : StarkModel F EF K} {sys : System F D}

omit [DecidableEq K] [Inhabited D] in
/-- The row constraint values of the hiding check are those of the system. -/
theorem circRowVals_hidingView (logDegrees : Array ℕ) (β γ acc0 : K) (accs : Array K)
    (p : ℕ × ℕ) (cols : Columns K) :
    circRowVals M sys.hidingView logDegrees β γ acc0 accs p cols =
      circRowVals M sys logDegrees β γ acc0 accs p cols := by
  funext x
  unfold circRowVals
  rcases lt_or_ge p.1 sys.circuits.size with hlt | hge
  · have h : sys.hidingView.circuits.getD p.1 default = (sys.circuits.getD p.1 default).hidingView := by
      simp [System.hidingView, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    rw [h]
    rfl
  · have h : sys.hidingView.circuits.getD p.1 default = default := by
      simp [System.hidingView, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_none (show sys.circuits.size ≤ p.1 from hge)]
    have h' : sys.circuits.getD p.1 default = default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge]
    rw [h, h']

omit [DecidableEq K] [Inhabited D] in
/-- A row constraint of the hiding check fails exactly when the same constraint of the system
fails. -/
theorem circCFail_hidingView_iff {logDegrees : Array ℕ} {β γ acc0 : K} {accs : Array K}
    {p : ℕ × ℕ} {cols : Columns K} :
    CircCFail M sys.hidingView logDegrees β γ acc0 accs p cols ↔
      CircCFail M sys logDegrees β γ acc0 accs p cols := by
  unfold CircCFail
  rw [circRowVals_hidingView]

omit [DecidableEq K] [Inhabited D] in
private theorem circRowVals_congrZk {logDegrees : Array ℕ} {β γ acc0 : K} {accs : Array K}
    {p : ℕ × ℕ} {cols cols' : Columns K} (hpre : cols.pre = cols'.pre)
    (hmain : cols.main = cols'.main) (hs2 : cols.stage2 = cols'.stage2) :
    circRowVals M sys logDegrees β γ acc0 accs p cols =
      circRowVals M sys logDegrees β γ acc0 accs p cols' := by
  funext x
  unfold circRowVals pointRow
  rw [hpre, hmain, hs2]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] in
private theorem colsOfTuple_hidingView (c : Circuit F) (qw qw' : ℕ) {m : ℕ} (v : Fin m → K[X]) :
    (colsOfTuple c.hidingView qw v).pre = (colsOfTuple c qw' v).pre ∧
      (colsOfTuple c.hidingView qw v).main = (colsOfTuple c qw' v).main ∧
      (colsOfTuple c.hidingView qw v).stage2 = (colsOfTuple c qw' v).stage2 :=
  ⟨rfl, rfl, rfl⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] in
private theorem colsOfTuple_proj01Zk (c : Circuit F) (qw : ℕ) (v : Fin (w12 c) → K[X]) :
    (colsOfTuple c 0 (fun j : Fin (w01 c) =>
        v (Fin.castLE (Nat.le_add_right (w01 c) c.stage2Width) j))).pre =
        (colsOfTuple c qw v).pre ∧
      (colsOfTuple c 0 (fun j : Fin (w01 c) =>
        v (Fin.castLE (Nat.le_add_right (w01 c) c.stage2Width) j))).main =
        (colsOfTuple c qw v).main := by
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · simp only [colsOfTuple]
    split_ifs with hj
    · unfold tupleAt
      rw [dite_eq_left (show j < w01 c by unfold w01; omega),
        dite_eq_left (show j < w12 c by unfold w12; omega)]
      rfl
    · rfl
  · simp only [colsOfTuple]
    split_ifs with hj
    · unfold tupleAt
      rw [dite_eq_left (show c.preprocessedWidth + j < w01 c by unfold w01; omega),
        dite_eq_left (show c.preprocessedWidth + j < w12 c by unfold w12; omega)]
      rfl
    · rfl

omit [DecidableEq K] [Inhabited D] in
private theorem rowAgree_tuplePlainRowZk [Inhabited D] (logDegrees : Array ℕ) (ci pos : ℕ)
    (v : Fin (w12 (sys.circuits.getD ci default)) → K[X]) (publics : Array K) (r : ℕ) :
    RowAgree
      (pointRow (sys.circuits.getD ci default) (2 ^ logDegrees.getD pos 0)
        (M.gen (logDegrees.getD pos 0))
        (colsOfTuple (sys.circuits.getD ci default) (qwOf M (sys.circuits.getD ci default)) v)
        publics (M.gen (logDegrees.getD pos 0) ^ r))
      (tuplePlainRow M sys logDegrees ci pos
        (fun j : Fin (w01 (sys.circuits.getD ci default)) =>
          v (Fin.castLE (Nat.le_add_right (w01 _) _) j)) r) := by
  obtain ⟨hpre, hmain⟩ := colsOfTuple_proj01Zk (sys.circuits.getD ci default)
    (qwOf M (sys.circuits.getD ci default)) v
  unfold tuplePlainRow pointRow
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · simp only [hpre]
  · simp only [hpre]
  · simp only [hmain]
  · simp only [hmain]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D] in
private theorem circuitItems_congr_of_plainZk (ι : F → K) {c : Circuit F}
    (hplain : c.LookupsPlain) {rows rows' : ℕ → RowValues K}
    (h : ∀ r, RowAgree (rows r) (rows' r)) (n : ℕ) :
    circuitItems ι c rows n = circuitItems ι c rows' n := by
  obtain ⟨k, hnodes, hlookups⟩ := hplain
  rw [circuitItems, circuitItems]
  refine List.flatMap_congr fun r _ => List.map_congr_left fun l hl => ?_
  obtain ⟨hm, hargs⟩ := hlookups l (Array.mem_toList_iff.mp hl)
  rw [getD_sweep_congr_of_plain ι _ k hnodes (h r) hm]
  refine congrArg _ (List.map_congr_left fun a ha => ?_)
  exact getD_sweep_congr_of_plain ι _ k hnodes (h r) (hargs a (Array.mem_toList_iff.mp ha))

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D] in
private theorem lookupSum_flatMap_finRangeZk (β γ : K) (a : ℕ → K)
    {n : ℕ} (f : Fin n → List (K × List K))
    (h : ∀ i : Fin n, a (i.val + 1) - a i.val = lookupSum β γ (f i)) :
    a n - a 0 = lookupSum β γ ((List.finRange n).flatMap f) := by
  induction n generalizing a with
  | zero => simp [lookupSum]
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, lookupSum_append]
    have h0 := h (0 : Fin (n + 1))
    simp only [Fin.val_zero, zero_add] at h0
    have hrest := ih (fun k => a (k + 1)) (fun i => f i.succ) (fun i => h i.succ)
    rw [← h0, ← hrest]
    ring

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D] in
private theorem accIn_succZk (acc0 : K) (accs : Array K) (pos : ℕ) :
    accIn acc0 accs (pos + 1) = accOut accs pos := by
  rw [accIn, ite_eq_right (Nat.succ_ne_zero pos), Nat.add_sub_cancel, accOut]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D] in
private theorem accIn_sizeZk (acc0 : K) (accs : Array K) :
    accIn acc0 accs accs.size = accs.back?.getD acc0 := by
  rw [accIn, Array.back?_eq_getElem?]
  split
  · next h0 => rw [Array.getElem?_eq_none (by omega)]; rfl
  · next h0 => rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl

/-- **The residual of a hiding proof from a constraint-satisfying shard tuple.** If a shard-wide
`pre ++ main ++ stage2` tuple `V` of a proof passing `shapeOkZk` satisfies every row constraint
of the hiding check for every active circuit, every circuit has `LookupsPlain`, `(2 : K) ≠ 0`,
and no lookup message of the tuple's `pre ++ main` projection has a zero denominator at
`(β, γ)`, then the residual of the proof is the LogUp sum of those messages. -/
theorem toModel_residual_of_shardTupleZk [DecidableEq D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    {InputProof CommitProof : Type} {prm : HidingParams}
    {proof : Proof F EF D InputProof CommitProof}
    {hdr : ShardHeader F D} (hshape : shapeOkZk prm sys proof = true)
    (hactive : hdr.active = proof.active) (hlogs : hdr.logDegrees = proof.logDegrees)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    {β γ : EF} (hclaims : (claimsAccumulator β γ hdr.claims).1 = true)
    (V : ShardTuple sys proof.active w12 K)
    (hok : ∀ i : Fin (activeIndices proof.active).length,
      ¬ CircCFail M sys.hidingView proof.logDegrees (M.ext.toModel β) (M.ext.toModel γ)
          (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel)
          ((activeIndices proof.active)[i], i.val)
          (colsOfTuple (sys.circuits.getD (activeIndices proof.active)[i] default).hidingView
            (qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default).hidingView)
            (V i)))
    (hne : ∀ it ∈ headerTupleItems M sys hdr (hactive ▸ projShard01 sys V),
      M.ext.toModel β + (fpPoly it.2).eval (M.ext.toModel γ) ≠ 0) :
    M.ext.toModel (Stark.residual proof) =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ)
        (headerTupleItems M sys hdr (hactive ▸ projShard01 sys V)) := by
  obtain ⟨act, stage1, logs, claims⟩ := hdr
  dsimp only at hactive hlogs hclaims hok hne
  subst hactive hlogs
  have hfacts := shapeZkFacts_of_shapeOkZk hshape
  have hsize := hfacts.active_size
  have hactNe := hfacts.act_ne
  have haccs := hfacts.accs_size
  have hactPos : 0 < (activeIndices proof.active).length :=
    List.length_pos_iff.mpr hactNe
  obtain ⟨-, hcl⟩ := messagesAccumulator_model M β γ _ hclaims
  have hmap : ((claims.toList.map fun claim => (claim, (1 : F))).map fun msg =>
      (M.base.toModel msg.2, msg.1.toList.map M.base.toModel)) =
      claims.toList.map fun c => ((1 : K), c.toList.map M.base.toModel) := by
    rw [List.map_map]
    refine List.map_congr_left fun c _ => ?_
    show (M.base.toModel 1, _) = _
    rw [M.base.map_one]
  rw [hmap] at hcl
  set βK := M.ext.toModel β
  set γK := M.ext.toModel γ
  set acc0K := M.ext.toModel (claimsAccumulator β γ claims).2
  set accsK := proof.intermediateAccumulators.map M.ext.toModel
  have hstep : ∀ i : Fin (activeIndices proof.active).length,
      accIn acc0K accsK (i.val + 1) - accIn acc0K accsK i.val =
        lookupSum βK γK
          (circuitItems M.base.toModel (sys.circuits.getD (activeIndices proof.active)[i] default)
            (tuplePlainRow M sys proof.logDegrees (activeIndices proof.active)[i] i.val
              (projShard01 sys V i))
            (2 ^ proof.logDegrees.getD i.val 0)) := by
    intro i
    have hp : ((activeIndices proof.active)[i], i.val) ∈ (activeIndices proof.active).zipIdx :=
      getElem_mem_zipIdx (activeIndices proof.active) i
    have hcircMem : sys.circuits.getD (activeIndices proof.active)[i] default ∈ sys.circuits :=
      Array.mem_toList_iff.mp (getD_mem_circuitsJ hsize.le hp)
    have hpl : (sys.circuits.getD (activeIndices proof.active)[i] default).LookupsPlain :=
      hplain _ hcircMem
    have hdeg_le : proof.logDegrees.getD i.val 0 ≤ TwoAdicOps.twoAdicity (F := F) :=
      (active_of_shapeOkZk hshape hp).2.1.trans htwo
    have hg : IsPrimitiveRoot (M.gen (proof.logDegrees.getD i.val 0))
        (2 ^ proof.logDegrees.getD i.val 0) := M.generator _ hdeg_le
    have hn : ((2 ^ proof.logDegrees.getD i.val 0 : ℕ) : K) ≠ 0 := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_ne_zero _ h2
    have hok' : ¬ CircCFail M sys proof.logDegrees βK γK acc0K accsK
        ((activeIndices proof.active)[i], i.val)
        (colsOfTuple (sys.circuits.getD (activeIndices proof.active)[i] default)
          (qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default)) (V i)) := by
      intro hc
      refine hok i (circCFail_hidingView_iff.mpr ?_)
      obtain ⟨hpre, hmain, hs2⟩ := colsOfTuple_hidingView
        (sys.circuits.getD (activeIndices proof.active)[i] default)
        (qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default).hidingView)
        (qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default)) (V i)
      unfold CircCFail at hc ⊢
      rw [circRowVals_congrZk hpre hmain hs2]
      exact hc
    have hcirc := logup_circuit_eq M.extData.isTable M.extData.basis_zero M.extData.d_pos
      M.base.toModel (sys.circuits.getD (activeIndices proof.active)[i] default) hg hn
      (colsOfTuple (sys.circuits.getD (activeIndices proof.active)[i] default)
        (qwOf M (sys.circuits.getD (activeIndices proof.active)[i] default)) (V i))
      (shardPublics M βK γK acc0K accsK i.val)
    rw [show asm M.extData.basis M.extData.d
          ((shardPublics M βK γK acc0K accsK i.val).extract 0 M.extData.d) = βK from
        M.extData.asm_publics_beta _ _ _ _,
      show asm M.extData.basis M.extData.d
          ((shardPublics M βK γK acc0K accsK i.val).extract M.extData.d (2 * M.extData.d)) = γK from
        M.extData.asm_publics_gamma _ _ _ _,
      show asm M.extData.basis M.extData.d
          ((shardPublics M βK γK acc0K accsK i.val).extract (2 * M.extData.d) (3 * M.extData.d)) =
          accIn acc0K accsK i.val from M.extData.asm_publics_acc _ _ _ _,
      show asm M.extData.basis M.extData.d
          ((shardPublics M βK γK acc0K accsK i.val).extract (3 * M.extData.d) (4 * M.extData.d)) =
          accOut accsK i.val from M.extData.asm_publics_next _ _ _ _,
      circuitItems_congr_of_plainZk M.base.toModel hpl
        (fun r => rowAgree_tuplePlainRowZk proof.logDegrees _ i.val (V i) _ r)] at hcirc
    rw [accIn_succZk]
    refine hcirc (fun r hr idx => ?_) fun it hit => hne it ?_
    · by_contra hval
      refine hok' ⟨r, hr, (sys.circuits.getD (activeIndices proof.active)[i] default).graph.zeros.size
        + idx, ?_⟩
      rw [circRowVals, getD_constraintVals_logup]
      exact hval
    · rw [headerTupleItems]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hit⟩)
  have htel := lookupSum_flatMap_finRangeZk βK γK (accIn acc0K accsK) _ hstep
  have haccs_sz : accsK.size = (activeIndices proof.active).length := by
    rw [Array.size_map]; exact haccs
  have haccEnd : accIn acc0K accsK (activeIndices proof.active).length =
      accsK.back?.getD acc0K := by
    rw [← haccs_sz, accIn_sizeZk]
  rw [haccEnd, show accIn acc0K accsK 0 = acc0K from ite_eq_left rfl] at htel
  have hlast : accsK.back?.getD acc0K = M.ext.toModel (Stark.residual proof) := by
    rw [Stark.residual, Array.back?_eq_getElem?, Array.back?_eq_getElem?, Array.size_map,
      Array.getElem?_map, Array.getElem?_eq_getElem (by omega)]
    rfl
  rw [headerTupleItems, lookupSum_append, ← hcl]
  show M.ext.toModel (Stark.residual proof) = acc0K + lookupSum βK γK _
  rw [← hlast]
  exact eq_add_of_sub_eq' htel

end Cryptix.CertiFRI.Exec.Stark
