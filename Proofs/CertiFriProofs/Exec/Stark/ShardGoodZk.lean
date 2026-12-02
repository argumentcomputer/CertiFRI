import CertiFriProofs.Exec.Stark.StateZk
import CertiFriProofs.Exec.Stark.HidingModel
import CertiFriProofs.Exec.MultiArity.StarkSoundness

/-!
# Deterministic soundness of one hiding shard

Hiding counterpart of the deterministic multi-arity shard lemmas of
`Exec/MultiArity/StarkSoundness.lean` (`shard_pcsTTensorMulti_of_check`,
`shard_goodTensorMultiJ_of_doomedL`). A hiding shard is checked against the opening claims
`openingClaimsZk` (shape `hidingShape`), and its commitments are salted: every Merkle tree of the
opening protocol commits to the matrices of `dims` followed by one salt matrix per height group
(`dimsZk dims`). A commitment is read through `unsaltCom (committedRow l)`, the rows of the real
matrices of a salted tree. The opening protocol is checked by the compiled verifier over salted
commitments, `verifyWithTensorZk` (`Exec/Stark/HidingModel.lean`).

The lemmas take what the hiding executable check computes against the oracle as hypotheses (the
run facts of `RunFactsZk`: the tensor cap, `zetaOkZk`, `constraintsOkZk`, the proof-of-work bits
and the model check of the opening protocol); the run lemma of the hiding verifier provides them.

The goodness of the hiding state function is a plug point (`GoodOfDoomedZk`): any state function
and shard failure event for which a doomed accepted full transcript has no failure. The instance
for systems with one circuit is `goodOfDoomedZk_sdoomedTensorMultiJLZk`
(`good_of_sdoomedTensorMultiJLZk`).

## Main definitions

* `nextMsgTensorMultiZk`: the raw message of round `i` of a hiding shard chain.
* `RunFactsZk`: what an accepted hiding check computes against an oracle.
* `GoodOfDoomedZk`, `FailCongrZk`: the plug point.

## Main results

* `shard_pcsTTensorMulti_of_runZk`: an accepted hiding shard has a supported view, passes the
  executable hiding checks (`CheckZk`), and its opening protocol transcript passes the
  proof-of-work checks and is accepted, read through `unsaltCom (committedRow l)`.
* `shard_goodTensorMultiJ_of_doomedLZk`: **in a doomed accepted hiding shard there is no shard
  failure**, for any plug point.
* `shard_goodTensorMultiJ_of_doomedLZk_one`: for a system with one circuit, every active circuit of
  an accepted hiding shard has a tuple of its Johnson ball satisfying its constraints.
-/

namespace CertiFri.Exec.Stark

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri
  CertiFri.Oracle CertiFri.Oracle.MerkleRO CertiFri.PcsRbr OracleComp Polynomial
open CertiFri.Exec.Transcript (answer)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] {fslots slots width : ℕ}

/-! ## The chain of a hiding shard -/

section ChainZk

variable (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)
  {InputProof CommitProof : Type} (proof : Proof F EF D InputProof CommitProof)
  (m0 mid : RawMsg F EF D)

/-- Raw message of round `i` of a hiding shard chain: the transcript of an ordinary shard, with
the opened values of the hiding claims and the folding schedule of the hiding shape. -/
noncomputable def nextMsgTensorMultiZk :
    (i : ℕ) → Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) i → RawMsg F EF D
  | 0, _ => m0
  | 1, t => [.ext (rep M (tLastField t))]
  | 2, t => .ext (rep M (tLastField t)) :: (mid ++ secondMessage proof)
  | 3, _ => [.digest proof.quotientCommit]
  | 4, t => (claimValues (openingClaimsZk sys proof (rep M (tLastField t)))).toList.map .ext
  | j + 5, _ => messagesMulti sys.fri
      (scheduleOfShape sys.fri (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
      #[] #[] #[] proof.openingProof (j + 1)

end ChainZk

/-! ## Helpers -/

section Helpers

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] in
private theorem tBits_eq_zeroZ (u : UTensorAns K fslots slots width) (k : ℕ) {b : ℕ}
    (hb : b = 0) : u.bits k b = 0 := by
  subst hb; exact Nat.lt_one_iff.mp (u.bits_lt k 0)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
private theorem digestsIn_of_baseZ {mid : RawMsg F EF D}
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a) : digestsIn mid = [] := by
  rw [digestsIn, List.filterMap_eq_nil_iff]
  intro o ho; obtain ⟨a, rfl⟩ := hmid o ho; rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
private theorem extsOf_of_baseZ {mid : RawMsg F EF D}
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a) : extsOf mid = [] := by
  rw [extsOf, List.filterMap_eq_nil_iff]
  intro o ho; obtain ⟨a, rfl⟩ := hmid o ho; rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
private theorem extsOf_map_extZ (l : List EF) :
    extsOf (l.map (Observation.ext (F := F) (D := D))) = l := by
  simp [extsOf, List.filterMap_map]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
/-- The commitments of the second message of a shard chain. -/
theorem digestsIn_secondZk {InputProof CommitProof : Type} (γ : EF) {mid : RawMsg F EF D}
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a) (proof : Proof F EF D InputProof CommitProof) :
    digestsIn (.ext γ :: (mid ++ secondMessage proof)) = [proof.stage2Commit] := by
  have h := digestsIn_of_baseZ hmid
  simp only [digestsIn] at h
  simp [digestsIn, secondMessage, List.filterMap_append, List.filterMap_map, h]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
private theorem extsOf_secondZ {InputProof CommitProof : Type} (γ : EF) {mid : RawMsg F EF D}
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a) (proof : Proof F EF D InputProof CommitProof) :
    extsOf (.ext γ :: (mid ++ secondMessage proof)) =
      γ :: proof.intermediateAccumulators.toList := by
  have h := extsOf_of_baseZ hmid
  simp only [extsOf] at h
  simp [extsOf, secondMessage, List.filterMap_append, List.filterMap_map, h]

private def forgetProofsZ {InputProof CommitProof : Type}
    (proof : Proof F EF D InputProof CommitProof) : Proof F EF D Unit Unit where
  active := proof.active
  stage1Commit := proof.stage1Commit
  stage2Commit := proof.stage2Commit
  quotientCommit := proof.quotientCommit
  intermediateAccumulators := proof.intermediateAccumulators
  logDegrees := proof.logDegrees
  quotientOpened := proof.quotientOpened
  preprocessedOpened := proof.preprocessedOpened
  stage1Opened := proof.stage1Opened
  stage2Opened := proof.stage2Opened
  openingProof := ⟨#[], #[], #[], #[], #[], 0⟩

omit [DecidableEq K] [Inhabited D] [DecidableEq D] in
private theorem checkZk_of_proof {InputProof CommitProof : Type} (M : StarkModel F EF K)
    (sys : System F D) (prm : HidingParams) (v : ShardView F EF D K)
    (proof : Proof F EF D InputProof CommitProof)
    (h1 : proof.active = v.hdr.active) (h2 : proof.stage1Commit = v.hdr.stage1Commit)
    (h3 : proof.stage2Commit = v.stage2) (h4 : proof.quotientCommit = v.quot)
    (h5 : proof.intermediateAccumulators = v.accs) (h6 : proof.logDegrees = v.hdr.logDegrees)
    (hshape : shapeOkZk prm sys proof = true)
    (hc : constraintsOkZk sys proof (rep M v.β) (rep M v.γ) v.acc0 (rep M v.α) (rep M v.ζ) =
      true)
    (hz : zetaOkZk sys proof (rep M v.ζ) = true) :
    v.CheckZk M sys prm (claimValues (openingClaimsZk sys proof (rep M v.ζ))) :=
  ⟨forgetProofsZ proof, h1, h2, h3, h4, h5, h6, hshape, rfl, hc, hz⟩

omit [DecidableEq K] [Inhabited D] [DecidableEq D] in
/-- The reading `M.baseRows` depends on the reading of a root only through that root. -/
theorem baseRows_congrZk (M : StarkModel F EF K) {com com' : Compiled.Committed K D}
    {root : D} (h : com root = com' root) :
    M.baseRows com root = M.baseRows com' root := by
  funext dims mi i; unfold StarkModel.baseRows; rw [h]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] in
private theorem comOf_eqZ {sys : System F D} {msgs : List (IMsg F EF D K)}
    {v : ShardView F EF D K} {c : Compiled.Committed K D}
    (h0 : ∀ root, root = v.hdr.stage1Commit ∨ sys.preprocessedCommit = some root →
      comAt msgs 0 root = c root)
    (h2 : comAt msgs 2 v.stage2 = c v.stage2) (h3 : comAt msgs 3 v.quot = c v.quot) {root : D}
    (hroot : root = v.hdr.stage1Commit ∨ root = v.stage2 ∨ root = v.quot ∨
      sys.preprocessedCommit = some root) : comOf sys v msgs root = c root := by
  unfold comOf
  by_cases h : root = v.hdr.stage1Commit ∨ sys.preprocessedCommit = some root
  · rw [ite_eq_left h]; exact h0 root h
  · rw [ite_eq_right h]
    by_cases h' : root = v.stage2
    · rw [ite_eq_left h', h']; exact h2
    · rw [ite_eq_right h']
      obtain rfl : root = v.quot := by tauto
      exact h3

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
private theorem mem_commitmentsZ {sys : System F D} {v : ShardView F EF D K} {root : D}
    (hroot : root ∈ (v.commitments sys).toList) :
    root = v.hdr.stage1Commit ∨ root = v.stage2 ∨ root = v.quot ∨
      sys.preprocessedCommit = some root := by
  unfold ShardView.commitments at hroot
  cases hpc : sys.preprocessedCommit with
  | none =>
    rw [hpc] at hroot
    simp only [Array.append_empty, List.mem_cons, List.not_mem_nil, or_false] at hroot
    tauto
  | some c =>
    rw [hpc] at hroot
    simp only [Array.toList_append, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hroot
    rcases hroot with (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (h ▸ rfl)))

omit [DecidableEq K] [DecidableEq D] in
private theorem inputRoots_mem_commitmentsZ (M : StarkModel F EF K) {sys : System F D}
    (prm : HidingParams) (v : ShardView F EF D K) (arities : List ℕ) (points values : Array EF)
    (b : Fin (v.shapeZk M sys prm).length) :
    (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys prm) arities
      (firstMessage (F := F) (v.commitments sys) points values)).inputRoots b ∈
        (v.commitments sys).toList := by
  have hsize : (v.commitments sys).toList.length = (v.shapeZk M sys prm).length := by
    unfold ShardView.commitments ShardView.shapeZk hidingShape
    cases sys.preprocessedCommit <;> rfl
  show (digestsIn (firstMessage (F := F) (v.commitments sys) points values)).getD b.val default ∈ _
  rw [Checks.digestsIn_firstMessage, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hsize]; exact b.isLt), Option.getD_some]
  exact List.getElem_mem _

omit [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] in
private theorem commitments_openingClaimsZ {InputProof CommitProof : Type} {sys : System F D}
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) :
    (openingClaimsZk sys proof ζ).map (·.commitment) =
      #[proof.stage1Commit, proof.stage2Commit, proof.quotientCommit] ++
        match sys.preprocessedCommit with
        | some c => #[c]
        | none => #[] := by
  unfold openingClaimsZk
  cases sys.preprocessedCommit <;> simp

omit [DecidableEq K] [Inhabited D] [DecidableEq D] in
/-- **A salted opening shows base-field rows through `unsaltCom`.** In a log without a
collision, a salted opening of base-field rows at a root whose reading is
`unsaltCom (committedRow l)` shows, through `M.baseRows`, the rows of the real matrices, read in
any prefix of the log that contains the opening. -/
theorem baseRows_of_opensZk (M : StarkModel F EF K) {Mq : Type} {Cq : ℕ → Type}
    [DecidableEq (FSQuery Mq Cq (HashQuery K D))]
    {l l₁ : Log (MerkleAnswer Mq Cq K D)} (hl₁ : l₁ <+: l)
    (hl : ¬ LogCollision hashObs l) {com : Compiled.Committed K D} {root : D}
    (hcom : com root = unsaltCom (committedRow l) root) {dims : Array Dimensions} {index : ℕ}
    {rows : Array (Array F)} {salts : Array (Array K)}
    (h : Opens l₁ root (dimsZk dims) index (rows.map (·.map M.base.toModel) ++ salts))
    (hsz : rows.size = dims.size) {m : ℕ} {d : Dimensions} (hd : dims[m]? = some d) :
    M.baseRows com root dims m (index >>> (Merkle.maxLogHeight dims.toList - d.logHeight)) =
      unsaltCom (committedRow l₁) root dims m
        (index >>> (Merkle.maxLogHeight dims.toList - d.logHeight)) := by
  have hsz' : (rows.map (·.map M.base.toModel)).size = dims.size := by rw [Array.size_map, hsz]
  have h₁ := unsaltCom_committedRow_of_opens (fun hcol => hl (hcol.of_prefix hl₁)) h hsz' hd
  have h₂ := unsaltCom_committedRow_of_opens hl (h.of_prefix hl₁) hsz' hd
  unfold StarkModel.baseRows
  rw [hcom, h₂, h₁, Array.getElem?_map]
  cases rows[m]? with
  | none => rfl
  | some row =>
    rw [Option.map_some, Option.bind_some]
    refine ite_eq_left fun x hx => ?_
    rw [Array.toList_map, List.mem_map] at hx
    obtain ⟨a, -, rfl⟩ := hx
    exact Set.mem_range_self a

end Helpers

/-! ## The opening protocol transcript of an accepted hiding shard -/

section PcsZk

variable {M : StarkModel F EF K} {sys : System F D} {prm : HidingParams}

private theorem ungrind_pcsTTensorMultiZk {msgs : List (IMsg F EF D K)}
    {chals : List (UTensorAns K fslots slots width)}
    {v : ShardView F EF D K} (hs : SupportedZk M sys prm v) (hcap : 0 < sys.fri.maxLogArity)
    (j : ℕ) :
    ungrind (pcsTTensorMultiZk msgs chals hs hcap j) =
      mkTTM (pcsMsgMultiZk msgs hs hcap) (fun i =>
        (pcsChalTensorMulti (hs.paramsMulti hcap) (maxWidth (v.shapeZk M sys prm))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys prm))
          (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm))) i
          (tAnsAt chals (4 + i))).2) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pcsTTensorMultiZk, PcsRbr.ungrind_snoc, ih, mkTTM]

private theorem powPasses_pcsTTensorMultiZk {msgs : List (IMsg F EF D K)}
    {chals : List (UTensorAns K fslots slots width)}
    {v : ShardView F EF D K} (hs : SupportedZk M sys prm v) (hcap : 0 < sys.fri.maxLogArity)
    (j : ℕ) :
    PowPasses (pcsTTensorMultiZk msgs chals hs hcap j) ↔
      ∀ i < j, (tAnsAt chals (4 + i)).bits 0
        (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys prm)) i) = 0 := by
  induction j with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => trivial⟩
  | succ j ih =>
    rw [pcsTTensorMultiZk, PcsRbr.powPasses_snoc, ih]
    constructor
    · rintro ⟨h, hj⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h i hi
      · exact hj
    · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h j (Nat.lt_succ_self j)⟩

private theorem accepts_pcsTTensorMultiZk {msgs : List (IMsg F EF D K)}
    {chals : List (UTensorAns K fslots slots width)}
    {v : ShardView F EF D K} (hs : SupportedZk M sys prm v) (hcap : 0 < sys.fri.maxLogArity)
    {Mq : Type} {Cq : ℕ → Type} [DecidableEq (FSQuery Mq Cq (HashQuery K D))]
    {pf : MultiProofZk K D (hs.paramsMulti hcap).batches (hs.paramsMulti hcap).queries}
    {l' l₁ : Log (MerkleAnswer Mq Cq K D)} (pm : ℕ → RawMsg F EF D)
    (ans : ℕ → UTensorAns K fslots slots width)
    (hans : ∀ j < 4 + ((hs.paramsMulti hcap).rounds + 2), tAnsAt chals j = ans j)
    (hmin : ∀ j, pm (min j ((hs.paramsMulti hcap).rounds + 1)) = pm j)
    (h0 : pm 0 = firstMessage (v.commitments sys)
      (shapePointsZk (F := F) (v.shapeZk M sys prm) (rep M v.ζ)) (valuesOf msgs))
    (hraw : ∀ k ≤ (hs.paramsMulti hcap).rounds, rawAt msgs (4 + (k + 1)) = pm (k + 1))
    (hrun : Outcome (verifyWithTensorZk (M' := Mq) (C := Cq) (hs.paramsMulti hcap)
      (maxWidth (v.shapeZk M sys prm))
      (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys prm))
      (starkTensorCoordMultiZk M sys prm hs hcap) pf
      (fun j => viewMulti M.toFieldModel sys.fri (v.shapeZk M sys prm)
        (scheduleOfShape sys.fri (v.shapeZk M sys prm)) (pm j))
      (tensorChalOfAns (maxWidth (v.shapeZk M sys prm))
        (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys prm)) (ans 4))
      (fun i => if i < (hs.paramsMulti hcap).rounds then (ans (5 + i)).field else 0)
      (fun k => (ans (5 + (hs.paramsMulti hcap).rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (hs.paramsMulti hcap).n)) l' true l₁)
    (hl : ¬ LogCollision hashObs l₁)
    (hc : ∀ (b : Fin (hs.paramsMulti hcap).batches) (k : Fin (hs.paramsMulti hcap).queries)
        (mi : ℕ) (d : Dimensions), ((hs.paramsMulti hcap).dims b)[mi]? = some d →
      M.baseRows (comOf sys v msgs)
          ((viewMulti M.toFieldModel sys.fri (v.shapeZk M sys prm)
            (scheduleOfShape sys.fri (v.shapeZk M sys prm)) (pm 0)).inputRoots b)
          ((hs.paramsMulti hcap).dims b) mi
          ((ans (5 + (hs.paramsMulti hcap).rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (hs.paramsMulti hcap).n >>>
              ((hs.paramsMulti hcap).n - d.logHeight)) =
        unsaltCom (committedRow l₁) ((viewMulti M.toFieldModel sys.fri (v.shapeZk M sys prm)
            (scheduleOfShape sys.fri (v.shapeZk M sys prm)) (pm 0)).inputRoots b)
          ((hs.paramsMulti hcap).dims b) mi
          ((ans (5 + (hs.paramsMulti hcap).rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (hs.paramsMulti hcap).n >>>
              ((hs.paramsMulti hcap).n - d.logHeight)))
    (hw : ∀ k < (hs.paramsMulti hcap).rounds,
      comAt msgs (4 + (k + 1))
          (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys prm)
            (scheduleOfShape sys.fri (v.shapeZk M sys prm)) (pm (k + 1))).commitRoot =
        unsaltCom (committedRow l₁) (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys prm)
          (scheduleOfShape sys.fri (v.shapeZk M sys prm)) (pm (k + 1))).commitRoot) :
    AcceptsTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
      (starkTensorCoordMultiZk M sys prm hs hcap)
      (ungrind (pcsTTensorMultiZk msgs chals hs hcap ((hs.paramsMulti hcap).rounds + 2))) := by
  let P := hs.paramsMulti hcap
  have hP_rounds : P.rounds = (hs.paramsMulti hcap).rounds := rfl
  let arities := scheduleOfShape sys.fri (v.shapeZk M sys prm)
  let W := maxWidth (v.shapeZk M sys prm)
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys prm)
  have hr : tensorOfMulti (mkTTM pm (fun i =>
      (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
        (tAnsAt chals (4 + i))).2)
      (P.rounds + 2)) = tensorChalOfAns W Mopen (ans 4) := by
    rw [tensorOfMulti_mkTTM, tensor_pcsChalTensorMulti _ _ _ _ _ _ rfl, hans (4 + 0) (by omega)]
    rfl
  have hβ : betasOfTensorMulti (mkTTM pm (fun i =>
      (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
        (tAnsAt chals (4 + i))).2)
      (P.rounds + 2)) =
      fun i => if i < P.rounds then (ans (5 + i)).field else 0 := by
    funext i
    rw [betasOfTensorMulti_mkTTM]
    rcases Nat.lt_trichotomy i P.rounds with hi | rfl | hi
    · rw [ite_eq_left (by omega), ite_eq_left hi,
        field_pcsChalTensorMulti _ _ _ _ _ _ (Nat.succ_ne_zero _) (Nat.succ_le_of_lt hi),
        hans (4 + (i + 1)) (by omega), show 4 + (i + 1) = 5 + i by omega]
    · rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _),
        field_pcsChalTensorMulti_of_not_le _ _ _ _ _ _ (Nat.not_succ_le_self _)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hq : (fun k => P.indexOf (queriesOfTensorMulti (mkTTM pm (fun i =>
      (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
        (tAnsAt chals (4 + i))).2)
      (P.rounds + 2)) k)) =
      fun k => (ans (5 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n := by
    funext k
    rw [queriesOfTensorMulti_mkTTM, indexOf_points_pcsChalTensorMulti _ _ _ _ _ _
        (Nat.not_succ_le_self _),
      show powBitsMulti sys.fri arities (P.rounds + 1) = sys.fri.queryPowBits from
        powBitsMulti_last sys.fri arities,
      hans (4 + (P.rounds + 1)) (by omega),
      show 4 + (P.rounds + 1) = 5 + P.rounds by omega]
  have hmsg : (fun j => viewMulti M.toFieldModel sys.fri (v.shapeZk M sys prm) arities
      (Compiled.msgAt (mkTTM pm (fun i =>
        (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
          (tAnsAt chals (4 + i))).2)
        (P.rounds + 2)) j)) =
      fun j => viewMulti M.toFieldModel sys.fri (v.shapeZk M sys prm) arities (pm j) := by
    funext j
    rw [msgAt_mkTTM, hmin]
  have hacc := acceptsTensorMulti_of_outcome_verifyWithTensorZk_view_com P
    (W := W) (M := Mopen) (coord := starkTensorCoordMultiZk M sys prm hs hcap) (pf := pf)
    (l := l') (l' := l₁)
    (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys prm) arities)
    (mkTTM pm (fun i =>
      (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
        (tAnsAt chals (4 + i))).2)
      (P.rounds + 2))
    (by rw [hmsg, hr, hβ, hq]; exact hrun) hl (M.baseRows (comOf sys v msgs))
    (fun b k mi d hd => by
      rw [congrFun hq k, msgAt_mkTTM, Nat.zero_min]
      exact hc b k mi d hd)
  rw [mapIdx_mkTTM] at hacc
  rw [ungrind_pcsTTensorMultiZk]
  refine acceptsTensorMulti_mkTTM_congr ?_ (fun k hk => ?_) hacc
  · show (P.read 0 (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys prm) arities (firstMessage
      (v.commitments sys) (shapePointsZk (F := F) (v.shapeZk M sys prm) (rep M v.ζ))
      (valuesOf msgs))) (M.baseRows (comOf sys v msgs))).claims = _
    rw [← h0]; rfl
  · show (P.read (k + 1) (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys prm) arities
      (rawAt msgs (4 + (k + 1)))) (comAt msgs (4 + (k + 1)))).word =
      (P.read (k + 1) (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys prm) arities
        (pm (k + 1))) (unsaltCom (committedRow l₁))).word
    rw [hraw k (Nat.le_of_lt_succ hk)]
    rcases Nat.lt_or_ge k P.rounds with hlt | hge
    · exact ((P.read_word_of_lt hlt _ _).trans
        (congrArg (fun c => P.commitWord k (c (P.commitDims k) 0))
          (hw k hlt))).trans (P.read_word_of_lt hlt _ _).symm
    · obtain rfl : k = P.rounds := by omega
      exact (P.read_word_last _ _).trans (P.read_word_last _ _).symm

end PcsZk

/-! ## The plug point -/

section Plug

variable (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)
  (hcap : 0 < sys.fri.maxLogArity) (V : Variant F EF D) (B : Bounds)

/-- **A hiding state function `P` rules out the shard failure `Fail` on accepted transcripts**:
in a full transcript in state `P` of a supported hiding shard, on which the executable hiding
checks pass (`CheckZk`), the proof-of-work checks pass and the opening protocol accepts, the
shard does not fail. -/
def GoodOfDoomedZk
    (P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop)
    (Fail : ShardView F EF D K → Compiled.Committed K D → Prop) : Prop :=
  ∀ msgs chals, P msgs chals →
    ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      ∀ hdr, pre.headers[V.shard (rawAt msgs 2)]? = some hdr →
        ∀ hs : SupportedZk M sys prm (tViewOf M msgs chals hdr),
          msgs.length = 4 + ((hs.paramsMulti hcap).rounds + 2) →
          (tViewOf M msgs chals hdr).CheckZk M sys prm (valuesOf msgs) →
          PowPasses (pcsTTensorMultiZk msgs chals hs hcap ((hs.paramsMulti hcap).rounds + 2)) →
          AcceptsTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M sys prm hs hcap)
            (ungrind (pcsTTensorMultiZk msgs chals hs hcap ((hs.paramsMulti hcap).rounds + 2))) →
          ¬ Fail (tViewOf M msgs chals hdr)
            (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs))

/-- A shard failure event reads the committed rows only at the commitments of the shard. -/
def FailCongrZk (Fail : ShardView F EF D K → Compiled.Committed K D → Prop) : Prop :=
  ∀ (v : ShardView F EF D K) (com com' : Compiled.Committed K D),
    com v.hdr.stage1Commit = com' v.hdr.stage1Commit → com v.stage2 = com' v.stage2 →
    com v.quot = com' v.quot →
    (∀ root, sys.preprocessedCommit = some root → com root = com' root) →
    (Fail v com ↔ Fail v com')

variable {M sys prm hcap V B}

/-- **The hiding state function of a system with one circuit rules out `CFailJZk`.** -/
theorem goodOfDoomedZk_sdoomedTensorMultiJLZk {θ : ℝ} (hfixed : sys.FixedOk)
    (hone : sys.circuits.size ≤ 1) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1) :
    GoodOfDoomedZk (fslots := fslots) (slots := slots) (width := width) M sys prm hcap V B
      (sdoomedTensorMultiJLZk M sys prm hcap V θ B)
      (fun v com => v.CFailJZk M sys prm θ com) :=
  fun _ _ hd _ hdec hpre _ hhdr hs hlen hcheck hpow hacc =>
    good_of_sdoomedTensorMultiJLZk hfixed hone hθρ hθ1 hd hdec hpre hhdr hs hlen hcheck hpow hacc

omit [Inhabited D] [DecidableEq D] in
/-- `CFailJZk` reads the committed rows only at the commitments of the shard. -/
theorem failCongrZk_cFailJZk {θ : ℝ} :
    FailCongrZk sys (fun v com => v.CFailJZk M sys prm θ com) :=
  fun v _ _ h1 h2 _ h3 => cFailJZk_congr (θ := θ) v.quot h1 h2 h3

end Plug

/-! ## Deterministic soundness of a hiding shard -/

section ShardZk

/-- **The opening protocol transcript of an accepted hiding shard.** From what the hiding check
computes against the oracle (the tensor cap, `zetaOkZk`, `constraintsOkZk`, the proof-of-work
bits, and the model check `modelChecksTensorMultiZk` of the opening protocol, for model proof
data `pf` whose input rows are base-field rows), and a run of the salted compiled verifier in a
log without a collision: the view of the shard is supported, the executable hiding checks pass on
it, its commitments are read through `unsaltCom (committedRow l_h)`, and the transcript of its
opening protocol passes the proof-of-work checks and is accepted. -/
theorem shard_pcsTTensorMulti_of_runZk (M : StarkModel F EF K) (sys : System F D)
    (prm : HidingParams) (hcap : 0 < sys.fri.maxLogArity) (hheightOk : sys.HeightOk)
    {Mq : Type} {Cq : ℕ → Type} [DecidableEq (FSQuery Mq Cq (HashQuery K D))]
    {l_h l_h' l_h₁ : Log (MerkleAnswer Mq Cq K D)}
    (hl₁ : l_h₁ <+: l_h) (hcol : ¬ LogCollision hashObs l_h)
    {fFS : ∀ x, STAns F EF D K fslots slots width x}
    {f_h : ∀ x : FSQuery Mq Cq (HashQuery K D), MerkleAnswer Mq Cq K D x}
    (hf_h : ∀ x y, l_h₁.dlookup x = some y → f_h x = y)
    (hhash_eq : hasherOf f_h = hasherOf fFS)
    {InputProof CommitProof : Type} (proof : Proof F EF D InputProof CommitProof)
    (mid : RawMsg F EF D) (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {ms : ℕ → RawMsg F EF D} {claims : Array (Array F)}
    {shape : ClaimShape}
    (hsh : shape = hidingShape sys M.extData.d prm proof.active proof.logDegrees)
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    {R : ℕ} (hR : R = (scheduleOfShape sys.fri shape).length)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : msgs.length = 4 + (R + 2))
    (hraw : ∀ j < msgs.length, rawAt msgs j = ms j)
    (hans : ∀ j < msgs.length, tAnsAt chals j = answer fFS ms j)
    (hc0 : ∀ root, root = proof.stage1Commit ∨ sys.preprocessedCommit = some root →
      comAt msgs 0 root = unsaltCom (committedRow l_h) root)
    (hc2 : comAt msgs 2 proof.stage2Commit = unsaltCom (committedRow l_h) proof.stage2Commit)
    (hc3 : comAt msgs 3 proof.quotientCommit =
      unsaltCom (committedRow l_h) proof.quotientCommit)
    (hcK : ∀ k < R,
      comAt msgs (4 + (k + 1)) (proof.openingProof.commitPhaseCommits.getD k default) =
        unsaltCom (committedRow l_h₁) (proof.openingProof.commitPhaseCommits.getD k default))
    (hshape : shapeOkZk prm sys proof = true) (β γ acc : EF) {α ζ : EF}
    (hβ : β = Function.surjInv M.surj (answer fFS ms 0).field)
    (hγ : γ = Function.surjInv M.surj (answer fFS ms 1).field)
    (hα : α = Function.surjInv M.surj (answer fFS ms 2).field)
    (hζ : ζ = Function.surjInv M.surj (answer fFS ms 3).field)
    (h2 : ms 2 = .ext γ :: (mid ++ secondMessage proof))
    (h3 : ms 3 = [.digest proof.quotientCommit])
    (h4 : ms 4 = (claimValues (openingClaimsZk sys proof ζ)).toList.map .ext)
    (h5 : ∀ j, ms (5 + j) =
      messagesMulti sys.fri (scheduleOfShape sys.fri shape) #[] #[] #[] proof.openingProof (j + 1))
    (hacc : acc = (claimsAccumulator β γ claims).2)
    (hfinal : ∀ m ∈ shape.flatten, sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup)
    (hcapT : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape) ≤
      defaultTensorChallengeCap)
    (hz : zetaOkZk sys proof ζ = true) (hc : constraintsOkZk sys proof β γ acc α ζ = true)
    (hpowC : sys.fri.commitPowBits ≠ 0 → ∀ i < R,
      (answer fFS ms (5 + i)).bits 0 sys.fri.commitPowBits = 0)
    (hpowQ : sys.fri.queryPowBits ≠ 0 →
      (answer fFS ms (5 + R)).bits 0 sys.fri.queryPowBits = 0)
    (pf : MultiProofZk K D shape.length sys.fri.numQueries)
    (hpf : ∀ b t, ∃ rows : Array (Array F), pf.inputRows b t = rows.map (·.map M.base.toModel))
    {b : Bool}
    {rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)}
    {bF : ℕ → K} {idx : Fin sys.fri.numQueries → ℕ}
    (hrT : rT = tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
      (answer fFS ms 4))
    (hbF : ∀ i, bF i = if i < R then (answer fFS ms (5 + i)).field else 0)
    (hidx : ∀ k, idx k = (answer fFS ms (5 + R)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (logMaxHeight sys.fri.logBlowup shape))
    (hmc : modelChecksTensorMultiZk (modelParamsMulti M.toFieldModel sys.fri shape
        (scheduleOfShape sys.fri shape) (M.wellFormed sys.fri shape htwo)
        (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap))
      (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
      (tensorCoordMulti sys.fri shape (scheduleOfShape sys.fri shape)) (hasherOf fFS) pf
      (fun j => viewMulti M.toFieldModel sys.fri shape (scheduleOfShape sys.fri shape)
        (messagesMulti sys.fri (scheduleOfShape sys.fri shape)
          ((openingClaimsZk sys proof ζ).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof ζ))
          (claimValues (openingClaimsZk sys proof ζ)) proof.openingProof j))
      (tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (answer fFS ms 4))
      (fun i => if i < R then (answer fFS ms (5 + i)).field else 0)
      (fun k => (answer fFS ms (5 + R)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (logMaxHeight sys.fri.logBlowup shape)) = true)
    (hrun : Outcome (verifyWithTensorZk (M' := Mq) (C := Cq) (modelParamsMulti M.toFieldModel
        sys.fri shape (scheduleOfShape sys.fri shape) (M.wellFormed sys.fri shape htwo)
        (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap))
      (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
      (tensorCoordMulti sys.fri shape (scheduleOfShape sys.fri shape)) pf
      (fun j => viewMulti M.toFieldModel sys.fri shape (scheduleOfShape sys.fri shape)
        (messagesMulti sys.fri (scheduleOfShape sys.fri shape)
          ((openingClaimsZk sys proof ζ).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof ζ))
          (claimValues (openingClaimsZk sys proof ζ)) proof.openingProof j)) rT bF idx)
      l_h' b l_h₁) :
    ∃ hsj : SupportedZk M sys prm (tViewOf M msgs chals
        ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩),
      proof.stage2Commit = (digestsIn (rawAt msgs 2)).getD 0 default ∧
      proof.quotientCommit = (digestsIn (rawAt msgs 3)).getD 0 default ∧
      proof.intermediateAccumulators = ((extsOf (rawAt msgs 2)).drop 1).toArray ∧
      (∀ root, (root = proof.stage1Commit ∨
          root = (digestsIn (rawAt msgs 2)).getD 0 default ∨
          root = (digestsIn (rawAt msgs 3)).getD 0 default ∨
          sys.preprocessedCommit = some root) →
        comOf sys (tViewOf M msgs chals
          ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩) msgs root =
          unsaltCom (committedRow l_h) root) ∧
      (tViewOf M msgs chals ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩).CheckZk
        M sys prm (valuesOf msgs) ∧
      PowPasses (pcsTTensorMultiZk msgs chals hsj hcap ((hsj.paramsMulti hcap).rounds + 2)) ∧
      AcceptsTensorMulti (hsj.paramsMulti hcap).ldt (hsj.paramsMulti hcap).shift
        (starkTensorCoordMultiZk M sys prm hsj hcap)
        (ungrind (pcsTTensorMultiZk msgs chals hsj hcap
          ((hsj.paramsMulti hcap).rounds + 2))) := by
  have hfield : ∀ j < msgs.length, tFieldAt chals j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hβ' : β = rep M (tFieldAt chals 0) := by rw [hβ, hfield 0 (by omega)]; rfl
  have hγ' : γ = rep M (tFieldAt chals 1) := by rw [hγ, hfield 1 (by omega)]; rfl
  have hα' : α = rep M (tFieldAt chals 2) := by rw [hα, hfield 2 (by omega)]; rfl
  have hζ' : ζ = rep M (tFieldAt chals 3) := by rw [hζ, hfield 3 (by omega)]; rfl
  subst hsh hR hrT hβ' hγ' hα' hζ' hacc
  obtain rfl : bF = _ := funext hbF
  obtain rfl : idx = _ := funext hidx
  obtain rfl : b = true := by
    refine (hrun.run_eq hf_h).symm.trans ((run_verifyWithTensorZk _ _ _ _ f_h _ _ _ _ _).trans ?_)
    rw [hhash_eq]; exact hmc
  have hf := shapeZkFacts_of_shapeOkZk hshape
  have hsj : SupportedZk M sys prm (tViewOf M msgs chals
      ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩) :=
    ⟨htwo, hfinal, hf.active_size, logMaxHeight_hidingShape_le hheightOk hshape _, hcapT⟩
  have hlen' : msgs.length = 4 + ((hsj.paramsMulti hcap).rounds + 2) := hlen
  have hv2 : proof.stage2Commit = (digestsIn (rawAt msgs 2)).getD 0 default := by
    rw [hraw 2 (by omega), h2, digestsIn_secondZk _ hmid proof]; rfl
  have hv3 : proof.quotientCommit = (digestsIn (rawAt msgs 3)).getD 0 default := by
    rw [hraw 3 (by omega), h3]; rfl
  have hva : proof.intermediateAccumulators = ((extsOf (rawAt msgs 2)).drop 1).toArray := by
    rw [hraw 2 (by omega), h2, extsOf_secondZ _ hmid proof]; rfl
  have hvals : valuesOf msgs =
      claimValues (openingClaimsZk sys proof (rep M (tFieldAt chals 3))) := by
    rw [valuesOf, hraw 4 (by omega), h4, extsOf_map_extZ]
  have hc2' : comAt msgs 2 ((digestsIn (rawAt msgs 2)).getD 0 default) =
      unsaltCom (committedRow l_h) ((digestsIn (rawAt msgs 2)).getD 0 default) := by
    rw [← hv2]; exact hc2
  have hc3' : comAt msgs 3 ((digestsIn (rawAt msgs 3)).getD 0 default) =
      unsaltCom (committedRow l_h) ((digestsIn (rawAt msgs 3)).getD 0 default) := by
    rw [← hv3]; exact hc3
  have hcomOf : ∀ root, (root = proof.stage1Commit ∨ root = _ ∨ root = _ ∨
      sys.preprocessedCommit = some root) → comOf sys (tViewOf M msgs chals
        ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩) msgs root =
        unsaltCom (committedRow l_h) root := fun root h => comOf_eqZ hc0 hc2' hc3' h
  obtain ⟨pm, hpm⟩ : ∃ pm : ℕ → RawMsg F EF D, pm = messagesMulti sys.fri
      (scheduleOfShape sys.fri (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
      ((openingClaimsZk sys proof (rep M (tFieldAt chals 3))).map (·.commitment))
      (claimPoints (openingClaimsZk sys proof (rep M (tFieldAt chals 3))))
      (claimValues (openingClaimsZk sys proof (rep M (tFieldAt chals 3)))) proof.openingProof :=
    ⟨_, rfl⟩
  rw [← hpm] at hrun
  have hpm0 : pm 0 = firstMessage (ShardView.commitments sys (tViewOf M msgs chals
      ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩))
      (shapePointsZk (F := F) (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
        (rep M (tFieldAt chals 3))) (valuesOf msgs) := by
    rw [hpm]
    refine (ite_eq_left rfl).trans ?_
    rw [commitments_openingClaimsZ, claimPoints_openingClaimsZk prm sys proof hshape,
      ← M.degree_eq, ← hvals, hv2, hv3]
    rfl
  have hpmraw : ∀ k ≤ (hsj.paramsMulti hcap).rounds, rawAt msgs (4 + (k + 1)) = pm (k + 1) :=
    fun k hk => by
      rw [hraw _ (by omega), show 4 + (k + 1) = 5 + k by omega, h5 k, hpm]
      exact messagesMulti_succ_congr _ _ _ _ _ _ _ _ _ _
  have hpmmin : ∀ j, pm (min j ((hsj.paramsMulti hcap).rounds + 1)) = pm j := fun j => by
    rw [hpm]; exact messagesMulti_min _ _ _ _ _ _ j
  have hout := outcome_verifyWithTensorZk (hsj.paramsMulti hcap) hrun
  have haccP := accepts_pcsTTensorMultiZk hsj hcap (pf := pf) pm (answer fFS ms)
    (fun j hj => hans j (by omega))
    hpmmin hpm0 hpmraw hrun (fun h => hcol (h.of_prefix hl₁))
    (fun b k mi d hd => by
      have hopen := hout.1 b k
      have hsized := hout.2.1 b k
      obtain ⟨rows, hrows⟩ := hpf b k
      rw [hrows] at hopen hsized
      rw [Array.size_map] at hsized
      rw [hpm0] at hopen ⊢
      have h := baseRows_of_opensZk M hl₁ hcol
        (hcomOf _ (mem_commitmentsZ (inputRoots_mem_commitmentsZ M prm _ _ _ _ b))) hopen
        hsized hd
      have hle := Merkle.le_maxLogHeight
        (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hd))
      have hH := (hsj.paramsMulti hcap).height_le b
      rw [← Nat.shiftRight_add, show (hsj.paramsMulti hcap).n -
          Merkle.maxLogHeight ((hsj.paramsMulti hcap).dims b).toList +
        (Merkle.maxLogHeight ((hsj.paramsMulti hcap).dims b).toList - d.logHeight) =
          (hsj.paramsMulti hcap).n - d.logHeight by omega] at h
      exact h)
    (fun k hk => by
      have hk' : k < (scheduleOfShape sys.fri
          (hidingShape sys M.extData.d prm proof.active proof.logDegrees)).length := hk
      have hroot : (viewMulti M.toFieldModel sys.fri
          (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
          (scheduleOfShape sys.fri
            (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
          (pm (k + 1))).commitRoot =
          proof.openingProof.commitPhaseCommits.getD k default := by
        rw [hpm, messagesMulti_succ_of_lt _ _ _ _ _ _ hk']
        rfl
      show comAt msgs (4 + (k + 1)) (viewMulti M.toFieldModel sys.fri
          (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
          (scheduleOfShape sys.fri
            (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
          (pm (k + 1))).commitRoot =
        unsaltCom (committedRow l_h₁) (viewMulti M.toFieldModel sys.fri
          (hidingShape sys M.extData.d prm proof.active proof.logDegrees)
          (scheduleOfShape sys.fri
            (hidingShape sys M.extData.d prm proof.active proof.logDegrees))
          (pm (k + 1))).commitRoot
      rw [hroot]
      exact hcK k hk')
  have hpow : PowPasses (pcsTTensorMultiZk msgs chals hsj hcap
      ((hsj.paramsMulti hcap).rounds + 2)) := by
    refine (powPasses_pcsTTensorMultiZk hsj hcap _).mpr fun i hi => ?_
    rw [hans (4 + i) (by omega)]
    rcases i with _ | i
    · exact tBits_eq_zeroZ _ _ (powBitsMulti_zero sys.fri _)
    · rcases Nat.lt_or_ge i (hsj.paramsMulti hcap).rounds with hlt | hge
      · refine (congrArg (UTensorAns.bits _ 0) (powBitsMulti_succ_of_lt sys.fri _ hlt)).trans ?_
        by_cases hb : sys.fri.commitPowBits = 0
        · exact tBits_eq_zeroZ _ _ hb
        · have h := hpowC hb i hlt
          rwa [show 5 + i = 4 + (i + 1) by omega] at h
      · obtain rfl : i = (hsj.paramsMulti hcap).rounds := by omega
        refine (congrArg (UTensorAns.bits _ 0) (powBitsMulti_last sys.fri _)).trans ?_
        by_cases hb : sys.fri.queryPowBits = 0
        · exact tBits_eq_zeroZ _ _ hb
        · have h : (answer fFS ms (5 + (hsj.paramsMulti hcap).rounds)).bits 0
              sys.fri.queryPowBits = 0 := hpowQ hb
          rwa [show 5 + (hsj.paramsMulti hcap).rounds =
            4 + ((hsj.paramsMulti hcap).rounds + 1) by omega] at h
  exact ⟨hsj, hv2, hv3, hva, hcomOf, by
    rw [hvals]
    exact checkZk_of_proof M sys prm _ proof rfl rfl hv2 hv3 hva rfl hshape hc hz, hpow, haccP⟩

/-- **Deterministic soundness of a hiding shard from a doomed logical transcript.** For any
state function `P` and shard failure `Fail` with the plug point `GoodOfDoomedZk`: an accepted
hiding shard (the run facts of `shard_pcsTTensorMulti_of_runZk`) whose logical transcript is in
state `P` does not fail, read through `unsaltCom (committedRow l_h)`. The view of the shard has
the commitments and accumulators of the proof. -/
theorem shard_goodTensorMultiJ_of_doomedLZk (M : StarkModel F EF K) (sys : System F D)
    (prm : HidingParams) (hcap : 0 < sys.fri.maxLogArity) (V : Variant F EF D) (B : Bounds)
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    {Fail : ShardView F EF D K → Compiled.Committed K D → Prop}
    (hgoodP : GoodOfDoomedZk M sys prm hcap V B P Fail) (hFail : FailCongrZk sys Fail)
    (hheightOk : sys.HeightOk)
    {Mq : Type} {Cq : ℕ → Type} [DecidableEq (FSQuery Mq Cq (HashQuery K D))]
    {l_h l_h' l_h₁ : Log (MerkleAnswer Mq Cq K D)}
    (hl₁ : l_h₁ <+: l_h) (hcol : ¬ LogCollision hashObs l_h)
    {fFS : ∀ x, STAns F EF D K fslots slots width x}
    {f_h : ∀ x : FSQuery Mq Cq (HashQuery K D), MerkleAnswer Mq Cq K D x}
    (hf_h : ∀ x y, l_h₁.dlookup x = some y → f_h x = y)
    (hhash_eq : hasherOf f_h = hasherOf fFS)
    {InputProof CommitProof : Type} (proof : Proof F EF D InputProof CommitProof)
    (m0 mid : RawMsg F EF D) (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {ms : ℕ → RawMsg F EF D} {claims : Array (Array F)}
    (hhdr : pre.headers[V.shard (ms 2)]? =
      some ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩)
    {shape : ClaimShape}
    (hsh : shape = hidingShape sys M.extData.d prm proof.active proof.logDegrees)
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    {R : ℕ} (hR : R = (scheduleOfShape sys.fri shape).length)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : msgs.length = 4 + (R + 2))
    (hraw : ∀ j < msgs.length, rawAt msgs j = ms j)
    (hans : ∀ j < msgs.length, tAnsAt chals j = answer fFS ms j)
    (hdl : P msgs chals)
    (hc0 : ∀ root, root = proof.stage1Commit ∨ sys.preprocessedCommit = some root →
      comAt msgs 0 root = unsaltCom (committedRow l_h) root)
    (hc2 : comAt msgs 2 proof.stage2Commit = unsaltCom (committedRow l_h) proof.stage2Commit)
    (hc3 : comAt msgs 3 proof.quotientCommit =
      unsaltCom (committedRow l_h) proof.quotientCommit)
    (hcK : ∀ k < R,
      comAt msgs (4 + (k + 1)) (proof.openingProof.commitPhaseCommits.getD k default) =
        unsaltCom (committedRow l_h₁) (proof.openingProof.commitPhaseCommits.getD k default))
    (hshape : shapeOkZk prm sys proof = true) (β γ acc : EF) {α ζ : EF}
    (hβ : β = Function.surjInv M.surj (answer fFS ms 0).field)
    (hγ : γ = Function.surjInv M.surj (answer fFS ms 1).field)
    (hα : α = Function.surjInv M.surj (answer fFS ms 2).field)
    (hζ : ζ = Function.surjInv M.surj (answer fFS ms 3).field) (h0 : ms 0 = m0)
    (h2 : ms 2 = .ext γ :: (mid ++ secondMessage proof))
    (h3 : ms 3 = [.digest proof.quotientCommit])
    (h4 : ms 4 = (claimValues (openingClaimsZk sys proof ζ)).toList.map .ext)
    (h5 : ∀ j, ms (5 + j) =
      messagesMulti sys.fri (scheduleOfShape sys.fri shape) #[] #[] #[] proof.openingProof (j + 1))
    (hacc : acc = (claimsAccumulator β γ claims).2)
    (hfinal : ∀ m ∈ shape.flatten, sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup)
    (hcapT : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape) ≤
      defaultTensorChallengeCap)
    (hz : zetaOkZk sys proof ζ = true) (hc : constraintsOkZk sys proof β γ acc α ζ = true)
    (hpowC : sys.fri.commitPowBits ≠ 0 → ∀ i < R,
      (answer fFS ms (5 + i)).bits 0 sys.fri.commitPowBits = 0)
    (hpowQ : sys.fri.queryPowBits ≠ 0 →
      (answer fFS ms (5 + R)).bits 0 sys.fri.queryPowBits = 0)
    (pf : MultiProofZk K D shape.length sys.fri.numQueries)
    (hpf : ∀ b t, ∃ rows : Array (Array F), pf.inputRows b t = rows.map (·.map M.base.toModel))
    {b : Bool}
    {rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)}
    {bF : ℕ → K} {idx : Fin sys.fri.numQueries → ℕ}
    (hrT : rT = tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
      (answer fFS ms 4))
    (hbF : ∀ i, bF i = if i < R then (answer fFS ms (5 + i)).field else 0)
    (hidx : ∀ k, idx k = (answer fFS ms (5 + R)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (logMaxHeight sys.fri.logBlowup shape))
    (hmc : modelChecksTensorMultiZk (modelParamsMulti M.toFieldModel sys.fri shape
        (scheduleOfShape sys.fri shape) (M.wellFormed sys.fri shape htwo)
        (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap))
      (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
      (tensorCoordMulti sys.fri shape (scheduleOfShape sys.fri shape)) (hasherOf fFS) pf
      (fun j => viewMulti M.toFieldModel sys.fri shape (scheduleOfShape sys.fri shape)
        (messagesMulti sys.fri (scheduleOfShape sys.fri shape)
          ((openingClaimsZk sys proof ζ).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof ζ))
          (claimValues (openingClaimsZk sys proof ζ)) proof.openingProof j))
      (tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (answer fFS ms 4))
      (fun i => if i < R then (answer fFS ms (5 + i)).field else 0)
      (fun k => (answer fFS ms (5 + R)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (logMaxHeight sys.fri.logBlowup shape)) = true)
    (hrun : Outcome (verifyWithTensorZk (M' := Mq) (C := Cq) (modelParamsMulti M.toFieldModel
        sys.fri shape (scheduleOfShape sys.fri shape) (M.wellFormed sys.fri shape htwo)
        (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap))
      (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
      (tensorCoordMulti sys.fri shape (scheduleOfShape sys.fri shape)) pf
      (fun j => viewMulti M.toFieldModel sys.fri shape (scheduleOfShape sys.fri shape)
        (messagesMulti sys.fri (scheduleOfShape sys.fri shape)
          ((openingClaimsZk sys proof ζ).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof ζ))
          (claimValues (openingClaimsZk sys proof ζ)) proof.openingProof j)) rT bF idx)
      l_h' b l_h₁) :
    proof.stage2Commit = (digestsIn (rawAt msgs 2)).getD 0 default ∧
      proof.quotientCommit = (digestsIn (rawAt msgs 3)).getD 0 default ∧
      proof.intermediateAccumulators = ((extsOf (rawAt msgs 2)).drop 1).toArray ∧
      ¬ Fail (tViewOf M msgs chals ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩)
        (M.baseRows (unsaltCom (committedRow l_h))) := by
  obtain ⟨hsj, hv2, hv3, hva, hcomOf, hchk, hpow, haccP⟩ :=
    shard_pcsTTensorMulti_of_runZk M sys prm hcap hheightOk hl₁ hcol hf_h hhash_eq proof mid hmid
      hsh htwo hR hlen hraw hans hc0 hc2 hc3 hcK hshape β γ acc hβ hγ hα hζ h2 h3 h4 h5 hacc
      hfinal hcapT hz hc hpowC hpowQ pf hpf hrT hbF hidx hmc hrun
  subst hsh hR
  have hlen' : msgs.length = 4 + ((hsj.paramsMulti hcap).rounds + 2) := hlen
  have hdec' : V.dec0 (rawAt msgs 0) = some pre := by rw [hraw 0 (by omega), h0]; exact hdec
  have hgl := hgoodP msgs chals hdl pre hdec' hpre _ (by rw [hraw 2 (by omega)]; exact hhdr) hsj
    hlen' hchk hpow haccP
  refine ⟨hv2, hv3, hva, fun hfail => hgl ((hFail _ _ _ ?_ ?_ ?_ ?_).mpr hfail)⟩
  · exact baseRows_congrZk M (hcomOf _ (.inl rfl))
  · exact baseRows_congrZk M (hcomOf _ (.inr (.inl rfl)))
  · exact baseRows_congrZk M (hcomOf _ (.inr (.inr (.inl rfl))))
  · exact fun root hroot => baseRows_congrZk M (hcomOf _ (.inr (.inr (.inr hroot))))

end ShardZk

end CertiFri.Exec.Stark
