import CertiFriProofs.Exec.Zk.Stark.Hiding

/-!
# Deterministic `v6-zk` shard soundness and lookup balance

The `v6-zk` counterpart of `Exec/MultiArity/StarkSoundness.lean` §3 and the
lookup meaning lemmas of `Exec/Stark/{Meaning,Lookups}.lean`:

* `logDegree_le_of_shapeOkZk`, `logMaxHeight_starkShapeZk_le`,
  `headerOk_of_shapeOkZk`: shape-check height bounds (valid whenever either
  `zp.maxLogDegree ≤ sys.maxLogDegree` or every circuit of `sys` has a positive
  fixed trace height, as in Endpoint 1).
* `run_of_checkZk`: an accepting run of `checkAfterChallengesZk` over
  `hidingMmcs` restores the salted Merkle paths (`restoreShardPathsZkM`) and
  passes `Compiled.MultiParams.verifyWithTensorHiding`.
* `shard_goodZk`: in a good log (`GoodLogZk`), an accepted single-active-circuit
  `v6-zk` shard satisfies every AIR and LogUp constraint on its decoded
  doubled-domain columns (`¬ ConstraintFailZk ...`) and its lookup challenges
  do not annihilate `balPoly` of `allItemsZk`.
* `lookupSum_of_not_constraintFailZk`, `toModel_residualZk`: plain-lookup
  balance on doubled-domain columns (`shardColsZk`).
* `logup_circuit_masked_eq`, `lookupSum_masked_telescope`: first-row-selector
  masked LogUp telescoping across `n` circuits via `CertiFri.Exec.Zk.sum_maskedDelta`.
-/

namespace CertiFri.Exec.Stark

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri
  CertiFri.Oracle CertiFri.Oracle.MerkleRO CertiFri.PcsRbr OracleComp Polynomial
open CertiFri.Exec.Transcript (answer)
open CertiFri.Compiled (augCom)
open CertiFri.P3.Hiding (augmentDims)
open CertiFri.P3.DomainSep (Salt16)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## 1. Height and header bounds from `shapeOkZk` -/

section ShapeBoundsZk

omit [TwoAdicOps F] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
/-- For a proof passing `shapeOkZk`, every active circuit's log trace height is
at most `sys.maxLogDegree`, provided either `zp.maxLogDegree ≤ sys.maxLogDegree`
or every circuit of `sys` has a positive fixed trace height. -/
theorem logDegree_le_of_shapeOkZk {InputProof CommitProof : Type} {zp : ZkParams}
    {sys : System F D} (hheightOk : sys.HeightOk)
    (hmax : zp.maxLogDegree ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    {proof : Proof F EF D InputProof CommitProof} (h : shapeOkZk zp sys proof = true)
    {p : ℕ × ℕ} (hp : p ∈ (activeIndices proof.active).zipIdx) :
    proof.logDegrees.getD p.2 0 ≤ sys.maxLogDegree := by
  obtain ⟨hci, -, -, -, -, -, -, hle_zp, -, hpre⟩ := shapeOkZk_active h hp
  rcases hmax with hzp | hpos
  · exact hle_zp.trans hzp
  · have hmem : sys.circuits.getD p.1 default ∈ sys.circuits := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci, Option.getD_some]
      exact Array.getElem_mem hci
    have hgt := hpos _ hmem
    rcases hpre with h0 | hpow
    · omega
    · have hlog := congrArg Nat.log2 hpow
      rw [Nat.log2_two_pow] at hlog
      rw [hlog]
      exact hheightOk p.1

omit [TwoAdicOps F] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
theorem logDegree_getD_le_of_shapeOkZk {InputProof CommitProof : Type} {zp : ZkParams}
    {sys : System F D} (hheightOk : sys.HeightOk)
    (hmax : zp.maxLogDegree ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    {proof : Proof F EF D InputProof CommitProof} (h : shapeOkZk zp sys proof = true)
    (pos : ℕ) : proof.logDegrees.getD pos 0 ≤ sys.maxLogDegree := by
  have hlogs := (shapeOkZk_spec h).2.2.2.2.1
  by_cases hpos : pos < (activeIndices proof.active).length
  · have hp : ((activeIndices proof.active)[pos], pos) ∈ (activeIndices proof.active).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      exact List.getElem?_eq_getElem hpos
    exact logDegree_le_of_shapeOkZk hheightOk hmax h hp
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.zero_le _

private theorem foldl_max_le_of_forallZk {l : List ℕ} {init bound : ℕ} (hi : init ≤ bound)
    (h : ∀ x ∈ l, x ≤ bound) : l.foldl max init ≤ bound := by
  induction l generalizing init with
  | nil => exact hi
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih (max_le hi (h a List.mem_cons_self)) fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem foldr_max_leZk {l : List ℕ} {bound : ℕ} (h : ∀ a ∈ l, a ≤ bound) :
    l.foldr max 0 ≤ bound := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

omit [TwoAdicOps F] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
/-- **The first domain of a `v6-zk` opening is at most `2 ^ (maxLogDegree + 1 + logBlowup)`.** -/
theorem logMaxHeight_starkShapeZk_le {InputProof CommitProof : Type} {zp : ZkParams}
    {sys : System F D} (hheightOk : sys.HeightOk)
    (hmax : zp.maxLogDegree ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    {proof : Proof F EF D InputProof CommitProof} (h : shapeOkZk zp sys proof = true) (d : ℕ) :
    logMaxHeight sys.fri.logBlowup
      (starkShapeZk sys d zp.randomizerWidth proof.active proof.logDegrees) ≤
        sys.maxLogDegree + 1 + sys.fri.logBlowup := by
  have htr : ∀ (width : ℕ → ℕ) (n : ℕ),
      ∀ m ∈ (traceShapes (activeIndices proof.active) proof.logDegrees width n).map
        CertiFri.Exec.Zk.MatrixShape.double, m.logDegree ≤ sys.maxLogDegree + 1 := by
    intro width n m hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm'
    exact Nat.add_le_add_right (logDegree_le_of_shapeOkZk hheightOk hmax h hp) 1
  have hrand : proof.logDegrees.foldl max 0 + 1 ≤ sys.maxLogDegree + 1 := by
    refine Nat.add_le_add_right ?_ 1
    rw [← Array.foldl_toList]
    refine foldl_max_le_of_forallZk (Nat.zero_le _) fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hx)
    have hle := logDegree_getD_le_of_shapeOkZk hheightOk hmax h i
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at hle
  have hfix : ∀ m ∈ (fixedShapes sys (activeIndices proof.active) proof.logDegrees).map
      CertiFri.Exec.Zk.MatrixShape.double, m.logDegree ≤ sys.maxLogDegree + 1 := by
    intro m hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    obtain ⟨ci, -, hm'⟩ := List.mem_filterMap.mp hm'
    split at hm'
    · cases hm'
    · cases hidx : (activeIndices proof.active).idxOf? ci with
      | some pos =>
        rw [hidx, Option.some.injEq] at hm'
        subst hm'
        exact Nat.add_le_add_right
          (logDegree_le_of_shapeOkZk hheightOk hmax h (mem_zipIdx_of_idxOf?Zk hidx)) 1
      | none =>
        rw [hidx, Option.some.injEq] at hm'
        subst hm'
        exact Nat.add_le_add_right (hheightOk ci) 1
  refine foldr_max_leZk fun a ha => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  refine Nat.add_le_add_right ?_ _
  obtain ⟨mats, hmats, hmem⟩ := List.mem_flatten.mp hm
  rw [starkShapeZk] at hmats
  rcases List.mem_append.mp hmats with hmats | hmats
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmats
    rcases hmats with rfl | rfl | rfl
    · exact htr _ _ m hmem
    · exact htr _ _ m hmem
    · rcases List.mem_append.mp hmem with hmem | hmem
      · exact htr _ _ m hmem
      · obtain rfl := List.mem_singleton.mp hmem
        exact hrand
  · cases hpc : sys.preprocessedCommit with
    | none => rw [hpc] at hmats; cases hmats
    | some c =>
      rw [hpc] at hmats
      obtain rfl := List.mem_singleton.mp hmats
      exact hfix m hmem

omit [TwoAdicOps F] [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
theorem headerOk_of_shapeOkZk {InputProof CommitProof : Type} {zp : ZkParams}
    (sys : System F D) (B : Bounds) (hheightOk : sys.HeightOk)
    (hmax : zp.maxLogDegree ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    {proof : Proof F EF D InputProof CommitProof} (hshape : shapeOkZk zp sys proof = true)
    {claims : Array (Array F)} (hclaims : claims.size ≤ B.claims)
    (hlen : ∀ c ∈ claims, c.size ≤ B.len) :
    HeaderOk sys B ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ :=
  ⟨(shapeOkZk_spec hshape).2.2.1, (shapeOkZk_spec hshape).2.2.2.2.1,
    logDegree_getD_le_of_shapeOkZk hheightOk hmax hshape, hclaims, hlen⟩

end ShapeBoundsZk

/-! ## 2. Exec `checkAfterChallengesZk` over `hidingMmcs` to restored paths and hiding checks -/

section RunCheckZk

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
private theorem messagesMulti_succ_of_ltZk {InputProof CommitProof : Type} (params : FriParams)
    (arities : List ℕ) (commitments : Array D) (points values : Array EF)
    (proof : FriProof F EF D InputProof CommitProof) {i : ℕ} (hi : i < arities.length) :
    messagesMulti params arities commitments points values proof (i + 1) =
      .digest (proof.commitPhaseCommits.getD i default) ::
        (if params.commitPowBits = 0 then []
          else [.base (proof.commitPowWitnesses.getD i 0)]) := by
  rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (Nat.succ_le_of_lt hi),
    Nat.add_sub_cancel]

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
private theorem messagesMulti_of_gtZk {InputProof CommitProof : Type} (params : FriParams)
    (arities : List ℕ) (commitments : Array D) (points values : Array EF)
    (proof : FriProof F EF D InputProof CommitProof) {j : ℕ} (hj : arities.length < j) :
    messagesMulti params arities commitments points values proof j =
      finalMessageMulti arities proof.finalPoly ++
        (if params.queryPowBits = 0 then [] else [.base proof.queryPowWitness]) := by
  rw [messagesMulti, ite_eq_right (by omega), ite_eq_right (by omega)]

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
private theorem messagesMulti_succ_congrZk {InputProof CommitProof : Type} (params : FriParams)
    (arities : List ℕ) (commitments commitments' : Array D) (points points' values values' : Array EF)
    (proof : FriProof F EF D InputProof CommitProof) (j : ℕ) :
    messagesMulti params arities commitments points values proof (j + 1) =
      messagesMulti params arities commitments' points' values' proof (j + 1) := by
  rw [messagesMulti, messagesMulti, ite_eq_right (Nat.succ_ne_zero j),
    ite_eq_right (Nat.succ_ne_zero j)]

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
private theorem messagesMulti_minZk {InputProof CommitProof : Type} (params : FriParams)
    (arities : List ℕ) (commitments : Array D) (points values : Array EF)
    (proof : FriProof F EF D InputProof CommitProof) (j : ℕ) :
    messagesMulti params arities commitments points values proof (min j (arities.length + 1)) =
      messagesMulti params arities commitments points values proof j := by
  rcases Nat.lt_or_ge (arities.length + 1) j with h | h
  · rw [min_eq_right h.le, messagesMulti_of_gtZk _ _ _ _ _ _ (Nat.lt_succ_self _),
      messagesMulti_of_gtZk _ _ _ _ _ _ (by omega)]
  · rw [min_eq_left h]

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
private theorem digestsIn_messagesMulti_ne_nilZk {InputProof CommitProof : Type}
    (params : FriParams) (arities : List ℕ) (commitments : Array D) (points values : Array EF)
    (proof : FriProof F EF D InputProof CommitProof) {i : ℕ} (hi : i < arities.length) :
    digestsIn (messagesMulti params arities commitments points values proof (i + 1)) ≠ [] := by
  rw [messagesMulti_succ_of_ltZk _ _ _ _ _ _ hi]
  exact List.cons_ne_nil (proof.commitPhaseCommits.getD i default) _

omit [DecidableEq F] [DecidableEq EF] in
/-- **Core hiding bridge for one `v6-zk` shard:** from an accepting executable
run of `checkAfterChallengesZk` over `hidingMmcs`, the salted paths restore and
`Compiled.MultiParams.verifyWithTensorHiding` runs to `true`. -/
theorem run_of_checkZk (M : StarkModel F EF K) (sys : System F D)
    (hcap : 0 < sys.fri.maxLogArity) (zp : ZkParams) (saltK : Salt16 → K)
    (f : ∀ x, STAns F EF D K fslots slots width x)
    (pproof : Proof F EF D (HidingProof D) (HidingProof D)) (m0 mid : RawMsg F EF D)
    (hshape : shapeOkZk zp sys pproof = true) (hmask : masked pproof = false)
    (β γ acc : EF) (s : UStateTensor F EF D)
    (hγ : γ = Function.surjInv M.surj
      (answer f (fun j => nextMsgZk M sys zp pproof m0 mid j
        (fsTranscriptA f (nextMsgZk M sys zp pproof m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgZk M sys zp pproof m0 mid j
      (fsTranscriptA f (nextMsgZk M sys zp pproof m0 mid) j)) s 2 (.ext γ :: mid) false 0 0)
    (hcheck : checkAfterChallengesZk
      (hidingMmcs (zkInputHasher M.toFieldModel saltK (hasherOf f)))
      (hidingMmcs (zkFriHasher M.toFieldModel saltK (hasherOf f)))
      (uChallengerTensor f M.toFieldModel) sys pproof s β γ acc = true) :
    ∃ (htwo : logMaxHeight sys.fri.logBlowup
        (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees) ≤
          TwoAdicOps.twoAdicity (F := F))
      (inPaths comPaths : Array (Array (List D))),
      (∀ m ∈ (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees).flatten,
        sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup) ∧
      zetaOkZk sys pproof (Function.surjInv M.surj
        (answer f (fun j => nextMsgZk M sys zp pproof m0 mid j
          (fsTranscriptA f (nextMsgZk M sys zp pproof m0 mid) j)) 3).field) = true ∧
      constraintsOkZk sys pproof β γ acc
        (Function.surjInv M.surj (answer f (fun j => nextMsgZk M sys zp pproof m0 mid j
          (fsTranscriptA f (nextMsgZk M sys zp pproof m0 mid) j)) 2).field)
        (Function.surjInv M.surj (answer f (fun j => nextMsgZk M sys zp pproof m0 mid j
          (fsTranscriptA f (nextMsgZk M sys zp pproof m0 mid) j)) 3).field) = true ∧
      (∀ (b : Fin (shardParamsZk M sys hcap zp pproof htwo).batches)
         (k : Fin (shardParamsZk M sys hcap zp pproof htwo).queries),
        ((modelProofMulti M.toFieldModel sys.fri
          (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees)
          pproof.openingProof.unhide).inputRows b k).size =
          ((shardParamsZk M sys hcap zp pproof htwo).dims b).size) ∧
      (restoreShardPathsZkM M sys hcap zp saltK pproof htwo
        (fsTranscriptA f (nextMsgZk M sys zp pproof m0 mid)
          (4 + ((shardParamsZk M sys hcap zp pproof htwo).rounds + 2)))).run f =
        some (inPaths, comPaths) ∧
      (shardVerifyZkM M sys hcap zp saltK pproof htwo
        (fsTranscriptA f (nextMsgZk M sys zp pproof m0 mid)
          (4 + ((shardParamsZk M sys hcap zp pproof htwo).rounds + 2)))
        inPaths comPaths).run f = true ∧
      (sys.fri.commitPowBits ≠ 0 →
        ∀ i < (scheduleOfShape sys.fri
          (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees)).length,
        (answer f (fun j => nextMsgZk M sys zp pproof m0 mid j
          (fsTranscriptA f (nextMsgZk M sys zp pproof m0 mid) j)) (5 + i)).bits 0
          sys.fri.commitPowBits = 0) ∧
      (sys.fri.queryPowBits ≠ 0 →
        (answer f (fun j => nextMsgZk M sys zp pproof m0 mid j
          (fsTranscriptA f (nextMsgZk M sys zp pproof m0 mid) j))
          (5 + (scheduleOfShape sys.fri
            (starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees)).length)).bits
          0 sys.fri.queryPowBits = 0) := by
  let next := nextMsgZk (fslots := fslots) (slots := slots) (width := width) M sys zp pproof m0 mid
  let ms := fun j => next j (fsTranscriptA f next j)
  let shape := starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let ζ := Function.surjInv M.surj (answer f ms 3).field
  have hlast : ∀ j, tLastField (fsTranscriptA f next (j + 1)) = (answer f ms j).field := fun j => by
    show UTensorAns.field (f (.chal (fsTranscriptA f next j) (next j (fsTranscriptA f next j)))) =
      UTensorAns.field (f (.chal (fsTranscript f ms j) (next j (fsTranscriptA f next j))))
    rw [← fsTranscriptA_eq_fsTranscript]
  have hsh : claimShape (openingClaimsZk
      (InputProof := (hidingMmcs (zkInputHasher M.toFieldModel saltK (hasherOf f))).MultiProof)
      (CommitProof := (hidingMmcs (zkFriHasher M.toFieldModel saltK (hasherOf f))).MultiProof)
      sys pproof ζ) = shape := by
    change claimShape (openingClaimsZk sys pproof ζ) = shape
    rw [claimShape_openingClaimsZk sys pproof hshape hmask ζ, ← M.degree_eq]
  have h2 : ms 2 = (.ext γ :: mid) ++ secondMessage pproof := by
    show Observation.ext (rep M (tLastField (fsTranscriptA f next 2))) ::
      (mid ++ secondMessage pproof) = _
    rw [hlast 1, hγ]; rfl
  have h4 : ms 4 = (claimValues (openingClaimsZk sys pproof ζ)).toList.map .ext := by
    show List.map Observation.ext (claimValues (openingClaimsZk sys pproof
      (rep M (tLastField (fsTranscriptA f next 4))))).toList = _
    rw [hlast 3]; rfl
  have hC : ∀ i < arities.length,
      ms (5 + i) = .digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
        (if sys.fri.commitPowBits = 0 then []
          else [.base (pproof.openingProof.commitPowWitnesses.getD i 0)]) := fun i hi => by
    rw [Nat.add_comm 5 i]
    show messagesMulti sys.fri arities #[] #[] #[] pproof.openingProof (i + 1) = _
    exact messagesMulti_succ_of_ltZk _ _ _ _ _ _ hi
  have hF : ms (5 + arities.length) =
      finalMessageMulti arities pproof.openingProof.finalPoly ++
        (if sys.fri.queryPowBits = 0 then [] else [.base pproof.openingProof.queryPowWitness]) := by
    rw [Nat.add_comm 5 arities.length]
    show messagesMulti sys.fri arities #[] #[] #[] pproof.openingProof (arities.length + 1) = _
    exact messagesMulti_of_gtZk _ _ _ _ _ _ (Nat.lt_succ_self _)
  obtain ⟨hz, hc, -, hfs, ch, -, hw, hcol, hopen, hcolW, hopenW, hβ, hpow, hidx⟩ :=
    checkAfterChallengesZk_ufreeTensor M zp f
      (hidingMmcs (zkInputHasher M.toFieldModel saltK (hasherOf f)))
      (hidingMmcs (zkFriHasher M.toFieldModel saltK (hasherOf f)))
      sys pproof hshape hmask β γ acc hs h2 rfl h4 (by rw [hsh]; exact hC) (by rw [hsh]; exact hF)
      hcheck
  rw [hsh] at hfs hw hcol hopen hcolW hopenW hβ hpow hidx
  obtain ⟨htwo, hfinal⟩ : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F) ∧
      ∀ m ∈ shape.flatten, sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup := by
    have h := hfs
    simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.2, fun m hm => (h.1.1.1.1.1.1.1.1.1.1.1.1.2 m hm).2⟩
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  let t := fsTranscriptA f next (4 + (P.rounds + 2))
  have hlen_ch : ∀ {n : ℕ}
      (tr : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) n),
      (chalsOf tr).length = n := by
    intro n tr
    induction tr with
    | nil => rfl
    | snoc _ _ _ ih =>
      show (chalsOf _ ++ [_]).length = _
      rw [List.length_append, ih, List.length_singleton]
  have hch_at : ∀ n (k : ℕ), k < n →
      tAnsAt (chalsOf (fsTranscript f ms n)) k = answer f ms k := by
    intro n
    induction n with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
    | succ n ih =>
      intro k hk
      show ((chalsOf (fsTranscript f ms n) ++ [answer f ms n])[k]?).getD _ = answer f ms k
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hEq
      · rw [List.getElem?_append_left (by rw [hlen_ch]; exact hlt)]
        exact ih k hlt
      · subst hEq
        have heq := List.getElem?_concat_length (l := chalsOf (fsTranscript f ms k))
          (a := answer f ms k)
        rw [hlen_ch] at heq
        rw [heq]; rfl
  have hans : ∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer f ms j := fun j hj => by
    rw [show t = fsTranscript f ms (4 + (P.rounds + 2)) from fsTranscriptA_eq_fsTranscript f next _]
    exact hch_at _ j hj
  have hζ_eq : rep M (tFieldAt (chalsOf t) 3) = ζ := by
    show rep M (tAnsAt (chalsOf t) 3).field = _
    rw [hans 3 (by omega)]; rfl
  have hcolSz : ch.schedule.colChallenges.size = tensorNumChallenges W := by
    rw [hcol, List.size_toArray, List.length_map, List.length_range]
  have hopenSz : ch.schedule.openChallenges.size = tensorNumChallenges Mopen := by
    rw [hopen, List.size_toArray, List.length_map, List.length_range]
  let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 4)
  let βM : ℕ → K := fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0
  let idxM : Fin P.queries → ℕ := fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
    (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
  let ζt := rep M (tFieldAt (chalsOf t) 3)
  let coms := (openingClaimsZk sys pproof ζt).map (·.commitment)
  let pts := claimPoints (openingClaimsZk sys pproof ζt)
  let vals := claimValues (openingClaimsZk sys pproof ζt)
  let msgM : ℕ → Compiled.Msg K D shape.length :=
    fun j => viewMulti M.toFieldModel sys.fri shape arities
      (messagesMulti sys.fri arities coms pts vals pproof.openingProof j)
  have hfs_t : Fri.shapeOkMultiArity (F := F) arities sys.fri shape coms pts vals
      pproof.openingProof = true := by
    dsimp only [coms, pts, vals, ζt]; rw [hζ_eq]; exact hfs
  have hw_t : verifyWithTensorMulti
      (hidingMmcs (zkInputHasher M.toFieldModel saltK (hasherOf f)))
      (hidingMmcs (zkFriHasher M.toFieldModel saltK (hasherOf f)))
      sys.fri shape arities coms pts vals pproof.openingProof ch = true := by
    dsimp only [coms, pts, vals, ζt]; rw [hζ_eq]; exact hw
  have hag0 : AgreesTensorMulti M.toFieldModel sys.fri shape arities coms pts vals
      pproof.openingProof.unhide ch msgM rT βM idxM :=
    { msg := fun _ _ => rfl
      colSize := hcolSz
      openSize := hopenSz
      colWeights := hcolW
      openWeights := hopenW
      colChals := fun b => by
        dsimp only [rT, tensorChalOfAns]
        rw [hans 4 (by omega)]
        have hlt : b.val < ch.schedule.colChallenges.size := by rw [hcolSz]; exact b.isLt
        have hg : ch.schedule.colChallenges[b.val]'hlt =
            Function.surjInv M.surj ((answer f ms 4).fieldAt b.val) := by
          have := Transcript.getD_map_range (fun k =>
            Function.surjInv M.surj ((answer f ms 4).fieldAt k)) (tensorNumChallenges W) b.val 0
          rw [ite_eq_left b.isLt] at this
          rw [← this, ← hcol, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hg, Function.surjInv_eq M.surj]
      openChals := fun b => by
        dsimp only [rT, tensorChalOfAns]
        rw [hans 4 (by omega)]
        have hlt : b.val < ch.schedule.openChallenges.size := by rw [hopenSz]; exact b.isLt
        have hg : ch.schedule.openChallenges[b.val]'hlt =
            Function.surjInv M.surj ((answer f ms 4).fieldAt (tensorNumChallenges W + b.val)) := by
          have := Transcript.getD_map_range (fun k =>
            Function.surjInv M.surj ((answer f ms 4).fieldAt (tensorNumChallenges W + k)))
            (tensorNumChallenges Mopen) b.val 0
          rw [ite_eq_left b.isLt] at this
          rw [← this, ← hopen, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hg, Function.surjInv_eq M.surj]
      beta := fun i hi => by
        dsimp only [βM]
        have hi' : i < P.rounds := hi
        rw [ite_eq_left hi', tFieldAt, hans (5 + i) (by omega), hβ, Transcript.getD_map_range,
          ite_eq_left hi, Function.surjInv_eq M.surj]
      index := fun k => by
        dsimp only [idxM]
        rw [hans (5 + P.rounds) (by omega), hidx, Transcript.getD_map_range, ite_eq_left k.isLt]
        rfl }
  obtain ⟨hpowOk, hsz, inPaths, comPaths, hinMapM, hcomMapM, hrunVer⟩ :=
    verifyWithTensorHiding_of_hidingMmcs M.toFieldModel sys.fri shape arities
      (M.wellFormed sys.fri shape htwo) (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
      saltK f hfs_t hag0 hw_t
  refine ⟨htwo, inPaths, comPaths, hfinal, hz, hc, hsz, ?_, hrunVer, (hpow hpowOk).1,
    (hpow hpowOk).2⟩
  unfold restoreShardPathsZkM
  simp only [run_bind, run_mapM_oc, run_restorePathsM]
  refine (congrArg (OracleComp.run f)
    (congrArg₂ (fun a b => match a, b with
        | some inL, some comL =>
          (OracleComp.pure (some (inL.toArray, comL.toArray)) :
            OracleComp (STAns F EF D K fslots slots width) _)
        | _, _ => .pure none)
      hinMapM hcomMapM)).trans ?_
  simp

end RunCheckZk

/-! ## 3. Deterministic `v6-zk` shard soundness (`shard_goodZk`) -/

section ShardGoodZk

section BuildZk

variable {Msg Msg' : Type} {C : ℕ → Type}

private def mkTZk (m : ℕ → Msg) (c : ∀ j, C j) : (i : ℕ) → Transcript Msg C i
  | 0 => .nil
  | i + 1 => (mkTZk m c i).snoc (m i) (c i)

private theorem msgs_mkTZk (m : ℕ → Msg) (c : ∀ j, C j) (i : ℕ) :
    (mkTZk m c i).msgs = (List.range i).map m := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [mkTZk, Transcript.msgs_snoc, ih, List.range_succ, List.map_append, List.map_singleton]

private theorem mapIdx_mkTZk (g : ℕ → Msg → Msg') (m : ℕ → Msg) (c : ∀ j, C j) (i : ℕ) :
    (mkTZk m c i).mapIdx g = mkTZk (fun j => g j (m j)) c i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [mkTZk, Transcript.mapIdx_snoc, ih, mkTZk]

private theorem msgAt_mkTZk (m : ℕ → Msg) (c : ∀ j, C j) (i j : ℕ) :
    Compiled.msgAt (mkTZk m c (i + 1)) j = m (min j i) := by
  rw [mkTZk, Compiled.msgAt, msgs_mkTZk, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases Nat.lt_or_ge j i with h | h
  · rw [List.getElem?_range h, min_eq_left h.le]; rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range]; exact h), min_eq_right h]; rfl

private theorem getElem?_msgs_mapIdx_mkTZk (g : ℕ → Msg → Msg') (m : ℕ → Msg) (c : ∀ j, C j)
    {i j : ℕ} (hj : j < i) : ((mkTZk m c i).mapIdx g).msgs[j]? = some (g j (m j)) := by
  rw [mapIdx_mkTZk, msgs_mkTZk, List.getElem?_map, List.getElem?_range hj]; rfl

private theorem mentions_of_supports_mkTZk {X' : Type} {Y' : X' → Type}
    [DecidableEq (FSQuery Msg C X')] {l : Log (FSAnswer (Msg := Msg) C Y')} {m : ℕ → Msg}
    {c : ∀ j, C j} : ∀ {i : ℕ}, Supports l (mkTZk m c i) → ∀ j < i, Mentions l j (m j)
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | i + 1, h, j, hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact mentions_of_supports_mkTZk h.1 j hlt
    · refine ⟨_, List.of_mem_dlookup h.2, ?_⟩
      have hlast := List.getElem?_concat_length (l := (mkTZk m c j).msgs) (a := m j)
      rwa [Transcript.length_msgs] at hlast

private theorem fsTranscript_eq_mkTZk {X' : Type} {Y' : X' → Type}
    (f : ∀ x : FSQuery Msg C X', FSAnswer C Y' x) (ms : ℕ → Msg) (i : ℕ) :
    fsTranscript f ms i = mkTZk ms (answer f ms) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t => t.snoc (ms i) (answer f ms i)) ih

private theorem chalsOf_mkTZk {U : Type} (m : ℕ → Msg) (c : ℕ → U) (i : ℕ) :
    chalsOf (mkTZk (C := fun _ => U) m c i) = (List.range i).map c := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [mkTZk, chalsOf, ih, List.range_succ, List.map_append, List.map_singleton]

variable {nc : ℕ → ℕ} {S : MultiLdtInstance K} {W M q : ℕ}

omit [DecidableEq K] in
private theorem claimsOf_mkTZk (m : ℕ → PcsRbr.Msg K nc) (c : ∀ j, C j) (i : ℕ) :
    claimsOf (mkTZk m c (i + 1)) = (m 0).claims := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

omit [DecidableEq K] in
private theorem wordsOf_mkTZk (m : ℕ → PcsRbr.Msg K nc) (c : ∀ j, C j) (i k : ℕ) :
    wordsOf (mkTZk m c i) k = if k + 1 < i then (m (k + 1)).word else 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [mkTZk, PcsRbr.wordsOf_snoc_succ]
      by_cases hk : k = i
      · subst hk; rw [Function.update_self, ite_eq_left (Nat.lt_succ_self _)]
      · rw [Function.update_of_ne hk, ih]
        by_cases hlt : k + 1 < i + 1
        · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]

omit [DecidableEq K] in
private theorem tensorOfMulti_mkTZk (m : ℕ → Msg) (c : ∀ j, ChalTensorMulti S W M q j) (i : ℕ) :
    tensorOfMulti (mkTZk m c (i + 1)) = (c 0).tensor := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

omit [DecidableEq K] in
private theorem betasOfTensorMulti_mkTZk (m : ℕ → Msg) (c : ∀ j, ChalTensorMulti S W M q j)
    (i k : ℕ) :
    betasOfTensorMulti (mkTZk m c i) k = if k + 1 < i then (c (k + 1)).field else 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [mkTZk, PcsRbr.betasOfTensorMulti_snoc_succ]
      by_cases hk : k = i
      · subst hk; rw [Function.update_self, ite_eq_left (Nat.lt_succ_self _)]
      · rw [Function.update_of_ne hk, ih]
        by_cases hlt : k + 1 < i + 1
        · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]

omit [DecidableEq K] in
private theorem queriesOfTensorMulti_mkTZk (m : ℕ → Msg) (c : ∀ j, ChalTensorMulti S W M q j)
    (i : ℕ) : queriesOfTensorMulti (mkTZk m c (i + 1)) = (c i).points := rfl

omit [DecidableEq K] in
private theorem acceptsTensorMulti_mkTZk_congr
    {coord : ∀ j, Fin (nc j) → Fin M × Fin W} {m m' : ℕ → PcsRbr.Msg K nc}
    {c : ∀ j, ChalTensorMulti S W M q j} {i : ℕ} {s : K} (h0 : (m' 0).claims = (m 0).claims)
    (hw : ∀ k < i, (m' (k + 1)).word = (m (k + 1)).word)
    (h : AcceptsTensorMulti S s coord (mkTZk m c (i + 1))) :
    AcceptsTensorMulti S s coord (mkTZk m' c (i + 1)) := by
  have hc : claimsOf (mkTZk m' c (i + 1)) = claimsOf (mkTZk m c (i + 1)) := by
    rw [claimsOf_mkTZk, claimsOf_mkTZk, h0]
  have hwo : wordsOf (mkTZk m' c (i + 1)) = wordsOf (mkTZk m c (i + 1)) := by
    funext k
    rw [wordsOf_mkTZk, wordsOf_mkTZk]
    by_cases hk : k + 1 < i + 1
    · rw [ite_eq_left hk, ite_eq_left hk, hw k (by omega)]
    · rw [ite_eq_right hk, ite_eq_right hk]
  have hr : tensorOfMulti (mkTZk m' c (i + 1)) = tensorOfMulti (mkTZk m c (i + 1)) := by
    rw [tensorOfMulti_mkTZk, tensorOfMulti_mkTZk]
  have hβ : betasOfTensorMulti (mkTZk m' c (i + 1)) = betasOfTensorMulti (mkTZk m c (i + 1)) := by
    funext k; rw [betasOfTensorMulti_mkTZk, betasOfTensorMulti_mkTZk]
  unfold AcceptsTensorMulti
  rw [hc, hwo, hr, hβ, queriesOfTensorMulti_mkTZk]
  exact h

end BuildZk

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D] in
private theorem rawAt_interpTensorZk (B : Bounds) (r : ℕ)
    (l : Log (STAns F EF D K fslots slots width)) (m : ℕ → RawMsg F EF D)
    (c : ℕ → UTensorAns K fslots slots width) {i j : ℕ} (hj : j < i) :
    rawAt ((mkTZk (C := UTensorChal K fslots slots width) m c i).mapIdx
      (interpTensor B r l)).msgs j = m j := by
  rw [rawAt, getElem?_msgs_mapIdx_mkTZk _ _ _ hj]; rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D] in
private theorem comAt_interpTensorZk (B : Bounds) (r : ℕ)
    (l : Log (STAns F EF D K fslots slots width)) (m : ℕ → RawMsg F EF D)
    (c : ℕ → UTensorAns K fslots slots width) {i j : ℕ} (hj : j < i) (hr : j < r) :
    comAt ((mkTZk (C := UTensorChal K fslots slots width) m c i).mapIdx
      (interpTensor B r l)).msgs j = (readMsg B (m j) (committedRow l)).2 := by
  rw [comAt, getElem?_msgs_mapIdx_mkTZk _ _ _ hj, interpTensor, ite_eq_left hr]; rfl

omit [DecidableEq K] in
private theorem tAnsAt_chalsOf_mkTZk {Msg : Type} (m : ℕ → Msg)
    (c : ℕ → UTensorAns K fslots slots width) {i j : ℕ} (hj : j < i) :
    tAnsAt (chalsOf (mkTZk (C := UTensorChal K fslots slots width) m c i)) j = c j := by
  rw [chalsOf_mkTZk, tAnsAt, List.getElem?_map, List.getElem?_range hj]; rfl

omit [DecidableEq K] in
private theorem tAnsAt_chalsOf_fsTranscriptAZk {Msg X' : Type} {Y' : X' → Type}
    (f : ∀ x : FSQuery Msg (UTensorChal K fslots slots width) X',
      FSAnswer (UTensorChal K fslots slots width) Y' x)
    (next : ∀ i, Transcript Msg (UTensorChal K fslots slots width) i → Msg) {i j : ℕ} (hj : j < i) :
    tAnsAt (chalsOf (fsTranscriptA f next i)) j =
      answer f (fun i => next i (fsTranscriptA f next i)) j := by
  rw [fsTranscriptA_eq_fsTranscript, fsTranscript_eq_mkTZk]
  exact tAnsAt_chalsOf_mkTZk _ _ hj

omit [DecidableEq K] in
private theorem tLastField_fsTranscriptAZk {Msg X' : Type} {Y' : X' → Type}
    (f : ∀ x : FSQuery Msg (UTensorChal K fslots slots width) X',
      FSAnswer (UTensorChal K fslots slots width) Y' x)
    (next : ∀ i, Transcript Msg (UTensorChal K fslots slots width) i → Msg) (j : ℕ) :
    tLastField (fsTranscriptA f next (j + 1)) =
      (answer f (fun i => next i (fsTranscriptA f next i)) j).field := by
  show UTensorAns.field (f (.chal (fsTranscriptA f next j) (next j (fsTranscriptA f next j)))) =
    UTensorAns.field (f (.chal (fsTranscript f (fun i => next i (fsTranscriptA f next i)) j)
      (next j (fsTranscriptA f next j))))
  rw [← fsTranscriptA_eq_fsTranscript]

omit [Field K] [DecidableEq K] in
private theorem tBits_eq_zeroZk (u : UTensorAns K fslots slots width) (k : ℕ) {b : ℕ} (hb : b = 0) :
    u.bits k b = 0 := by
  subst hb; exact Nat.lt_one_iff.mp (u.bits_lt k 0)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq F] [DecidableEq EF] in
private theorem readMsg_snd_of_memZk (B : Bounds) {m : RawMsg F EF D}
    (com : Compiled.Committed K D) {root : D} (h : root ∈ digestsOf B m) :
    (readMsg B m com).2 root = com root :=
  ite_eq_left h

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
private theorem getD_zero_mem_digestsOfZk (B : Bounds) {m : RawMsg F EF D} (h : digestsIn m ≠ []) :
    (digestsIn m).getD 0 default ∈ digestsOf B m := by
  unfold digestsOf
  cases hd : digestsIn m with
  | nil => exact absurd hd h
  | cons d ds => exact List.mem_cons_self (a := d) (l := List.take B.shards ds)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D] in
private theorem committedRow_of_mentionsZk (B : Bounds) (r : ℕ)
    {l l₁ : Log (STAns F EF D K fslots slots width)} (hl₁ : l₁ <+: l)
    (hno : ¬ HasBad (Hit (fun _ => digestsOf (F := F) (EF := EF) B) r) l) {j : ℕ}
    {m : RawMsg F EF D} (hm : Mentions l₁ j m) (hj : j < r) {root : D}
    (hroot : root ∈ digestsOf B m) :
    committedRow l root = committedRow l₁ root := by
  obtain ⟨s, rfl⟩ := hl₁
  funext dims
  exact committedRow_append_of_not_hit (present_of_mentions hm hj hroot)
    (fun h => hno h.hasBad) dims

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
private theorem digestsIn_of_baseZk {mid : RawMsg F EF D}
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a) : digestsIn mid = [] := by
  rw [digestsIn, List.filterMap_eq_nil_iff]
  intro o ho; obtain ⟨a, rfl⟩ := hmid o ho; rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
private theorem extsOf_of_baseZk {mid : RawMsg F EF D}
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a) : extsOf mid = [] := by
  rw [extsOf, List.filterMap_eq_nil_iff]
  intro o ho; obtain ⟨a, rfl⟩ := hmid o ho; rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
private theorem extsOf_map_extZk (l : List EF) :
    extsOf (l.map (Observation.ext (F := F) (D := D))) = l := by
  simp [extsOf, List.filterMap_map]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
private theorem digestsIn_secondZk {InputProof CommitProof : Type} (γ : EF) {mid : RawMsg F EF D}
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a) (proof : Proof F EF D InputProof CommitProof) :
    digestsIn (.ext γ :: (mid ++ secondMessage proof)) = [proof.stage2Commit] := by
  have h := digestsIn_of_baseZk hmid
  simp only [digestsIn] at h
  simp [digestsIn, secondMessage, List.filterMap_append, List.filterMap_map, h]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
private theorem extsOf_secondZk {InputProof CommitProof : Type} (γ : EF) {mid : RawMsg F EF D}
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a) (proof : Proof F EF D InputProof CommitProof) :
    extsOf (.ext γ :: (mid ++ secondMessage proof)) =
      γ :: proof.intermediateAccumulators.toList := by
  have h := extsOf_of_baseZk hmid
  simp only [extsOf] at h
  simp [extsOf, secondMessage, List.filterMap_append, List.filterMap_map, h]

private def forgetProofsZk {InputProof CommitProof : Type}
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

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem checkZk_of_proof {InputProof CommitProof : Type} (M : StarkModel F EF K)
    (sys : System F D) (zp : ZkParams) (v : ShardView F EF D K)
    (proof : Proof F EF D InputProof CommitProof)
    (h1 : proof.active = v.hdr.active) (h2 : proof.stage1Commit = v.hdr.stage1Commit)
    (h3 : proof.stage2Commit = v.stage2) (h4 : proof.quotientCommit = v.quot)
    (h5 : proof.intermediateAccumulators = v.accs) (h6 : proof.logDegrees = v.hdr.logDegrees)
    (hshape : shapeOkZk zp sys proof = true) (hmask : masked proof = false)
    (hc : constraintsOkZk sys proof (rep M v.β) (rep M v.γ) v.acc0 (rep M v.α) (rep M v.ζ) = true)
    (hz : zetaOkZk sys proof (rep M v.ζ) = true) :
    v.CheckZk M sys zp (claimValues (openingClaimsZk sys proof (rep M v.ζ))) :=
  ⟨forgetProofsZk proof, h1, h2, h3, h4, h5, h6, hshape, hmask, rfl, hc, hz⟩

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem augCom_baseRows_congrZk (M : StarkModel F EF K) {com com' : Compiled.Committed K D}
    {root : D} (h : com root = com' root) :
    augCom (M.baseRows com) root = augCom (M.baseRows com') root := by
  funext dims mi i; unfold augCom StarkModel.baseRows; rw [h]

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem colPoly_congrZk (M : StarkModel F EF K) (lb : ℕ) (θ : ℝ)
    {com com' : Compiled.Committed K D} {root : D} (h : com root = com' root)
    (dims : Array Dimensions) (mi col ht : ℕ) :
    M.colPoly lb θ com root dims mi col ht = M.colPoly lb θ com' root dims mi col ht := by
  unfold StarkModel.colPoly StarkModel.colWord; rw [h]

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem constraintFailZk_congr {M : StarkModel F EF K} {sys : System F D} {θ : ℝ} {rw : ℕ}
    {com com' : Compiled.Committed K D} {active : Array Bool} {logDegrees : Array ℕ}
    {stage1 stage2 quot quot' : D} {β γ acc0 : K} {accs : Array K}
    (h1 : com stage1 = com' stage1) (h2 : com stage2 = com' stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    ConstraintFailZk M sys θ rw com active logDegrees stage1 stage2 quot β γ acc0 accs ↔
      ConstraintFailZk M sys θ rw com' active logDegrees stage1 stage2 quot' β γ acc0 accs := by
  have hvals : rowValsZk M sys θ rw com active logDegrees stage1 stage2 quot β γ acc0 accs =
      rowValsZk M sys θ rw com' active logDegrees stage1 stage2 quot' β γ acc0 accs := by
    funext pos ci x; unfold rowValsZk pointRow
    have hmain : (shardColsZk M sys θ rw com active logDegrees stage1 stage2 quot pos ci).main =
        (shardColsZk M sys θ rw com' active logDegrees stage1 stage2 quot' pos ci).main :=
      funext fun j => colPoly_congrZk M _ _ h1 _ _ _ _
    have hstage2 : (shardColsZk M sys θ rw com active logDegrees stage1 stage2 quot pos ci).stage2 =
        (shardColsZk M sys θ rw com' active logDegrees stage1 stage2 quot' pos ci).stage2 :=
      funext fun j => colPoly_congrZk M _ _ h2 _ _ _ _
    have hpre : (shardColsZk M sys θ rw com active logDegrees stage1 stage2 quot pos ci).pre =
        (shardColsZk M sys θ rw com' active logDegrees stage1 stage2 quot' pos ci).pre := by
      funext j; unfold shardColsZk; dsimp only
      cases hpc : sys.preprocessedCommit with
      | none => rfl
      | some root => exact colPoly_congrZk M _ _ (h3 root hpc) _ _ _ _
    rw [hmain, hstage2, hpre]
  unfold ConstraintFailZk; rw [hvals]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem mem_commitmentsZk {sys : System F D} {v : ShardView F EF D K} {root : D}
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

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq F] [DecidableEq EF] in
private theorem comOf_eqZk {sys : System F D} {msgs : List (IMsg F EF D K)}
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

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem inputRoots_mem_commitmentsZk (M : StarkModel F EF K) {sys : System F D}
    (zp : ZkParams) (v : ShardView F EF D K) (arities : List ℕ) (points values : Array EF)
    (b : Fin (v.shapeZk M sys zp).length) :
    (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp) arities
      (firstMessage (F := F) (v.commitments sys) points values)).inputRoots b ∈
        (v.commitments sys).toList := by
  have hsize : (v.commitments sys).toList.length = (v.shapeZk M sys zp).length := by
    unfold ShardView.commitments ShardView.shapeZk starkShapeZk
    cases sys.preprocessedCommit <;> rfl
  show (digestsIn (firstMessage (F := F) (v.commitments sys) points values)).getD b.val default ∈ _
  rw [Checks.digestsIn_firstMessage, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hsize]; exact b.isLt), Option.getD_some]
  exact List.getElem_mem _

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem commitments_openingClaimsZk_eq {InputProof CommitProof : Type} {sys : System F D}
    (proof : Proof F EF D InputProof CommitProof) (ζ : EF) (hmask : masked proof = false) :
    (openingClaimsZk sys proof ζ).map (·.commitment) =
      #[proof.stage1Commit, proof.stage2Commit, proof.quotientCommit] ++
        match sys.preprocessedCommit with
        | some c => #[c]
        | none => #[] := by
  rw [commitments_openingClaimsZk sys proof ζ hmask]
  unfold openingClaims
  cases sys.preprocessedCommit <;> simp

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- For a hiding input batch opening of `rows ++ saltRows` where `rows` has
`dims.size` base-field rows, every real matrix row in `augCom (M.baseRows com)`
agrees with `augCom (committedRow l₁)`. -/
private theorem baseRows_of_opensZk (M : StarkModel F EF K) {Mq : Type} {Cq : ℕ → Type}
    [DecidableEq (FSQuery Mq Cq (HashQuery K D))]
    {l l₁ : Log (MerkleAnswer Mq Cq K D)} (hl₁ : l₁ <+: l)
    (hl : ¬ LogCollision hashObs l) {com : Compiled.Committed K D} {root : D}
    (hcom : com root = committedRow l root) {dims : Array Dimensions} {index : ℕ}
    {rows : Array (Array F)} {saltRows : Array (Array K)}
    (hsz : rows.size = dims.size)
    (h : Opens l₁ root (augmentDims dims) index (rows.map (·.map M.base.toModel) ++ saltRows))
    {m : ℕ} {d : Dimensions} (hd : dims[m]? = some d) :
    augCom (M.baseRows com) root dims m (index >>> (Merkle.maxLogHeight dims.toList - d.logHeight)) =
      augCom (committedRow l₁) root dims m
        (index >>> (Merkle.maxLogHeight dims.toList - d.logHeight)) := by
  have hd_aug : (augmentDims dims)[m]? = some d := Hiding.augmentDims_getElem? hd
  have hm : m < rows.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hd).1
  have h₁ := committedRow_of_opens (fun hcol => hl (hcol.of_prefix hl₁)) h hd_aug
  have h₂ := committedRow_of_opens hl (h.of_prefix hl₁) hd_aug
  rw [Hiding.maxLogHeight_augmentDims] at h₁ h₂
  unfold augCom StarkModel.baseRows
  rw [hcom, h₂, h₁, Array.getElem?_append_left (by simp [hm]), Array.getElem?_map,
    Array.getElem?_eq_getElem hm, Option.map_some, Option.bind_some]
  refine ite_eq_left fun x hx => ?_
  rw [Array.toList_map, List.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  exact Set.mem_range_self a

omit [DecidableEq F] [DecidableEq EF] in
private theorem ungrind_pcsTTensorMultiZk {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    {zp : ZkParams} {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    {v : ShardView F EF D K} (hs : SupportedZk M sys θ zp v) (hcap : 0 < sys.fri.maxLogArity)
    (j : ℕ) :
    ungrind (pcsTTensorMultiZk msgs chals hs hcap j) =
      mkTZk (pcsMsgMultiZk msgs hs hcap) (fun i =>
        (pcsChalTensorMulti (hs.paramsMulti hcap) (maxWidth (v.shapeZk M sys zp))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys zp))
          (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp))) i
          (tAnsAt chals (4 + i))).2) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pcsTTensorMultiZk, PcsRbr.ungrind_snoc, ih, mkTZk]

omit [DecidableEq F] [DecidableEq EF] in
private theorem powPasses_pcsTTensorMultiZk {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    {zp : ZkParams} {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    {v : ShardView F EF D K} (hs : SupportedZk M sys θ zp v) (hcap : 0 < sys.fri.maxLogArity)
    (j : ℕ) :
    PowPasses (pcsTTensorMultiZk msgs chals hs hcap j) ↔
      ∀ i < j, (tAnsAt chals (4 + i)).bits 0
        (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shapeZk M sys zp)) i) = 0 := by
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

omit [DecidableEq F] [DecidableEq EF] in
private theorem accepts_pcsTTensorMultiZk {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    {zp : ZkParams} {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    {v : ShardView F EF D K} (hs : SupportedZk M sys θ zp v) (hcap : 0 < sys.fri.maxLogArity)
    {Mq : Type} {Cq : ℕ → Type} [DecidableEq (FSQuery Mq Cq (HashQuery K D))]
    {pf : Compiled.MultiProof K D (hs.paramsMulti hcap).batches (hs.paramsMulti hcap).queries}
    {salts : ℕ → Fin (hs.paramsMulti hcap).queries → Array (Array K)}
    {l' l₁ : Log (MerkleAnswer Mq Cq K D)} (pm : ℕ → RawMsg F EF D)
    (ans : ℕ → UTensorAns K fslots slots width)
    (hans : ∀ j < 4 + ((hs.paramsMulti hcap).rounds + 2), tAnsAt chals j = ans j)
    (hmin : ∀ j, pm (min j ((hs.paramsMulti hcap).rounds + 1)) = pm j)
    (h0 : pm 0 = firstMessage (v.commitments sys)
      (shapePointsZk (F := F) (v.shapeZk M sys zp) (rep M v.ζ)) (valuesOf msgs))
    (hraw : ∀ k ≤ (hs.paramsMulti hcap).rounds, rawAt msgs (4 + (k + 1)) = pm (k + 1))
    (hrun : Outcome ((hs.paramsMulti hcap).verifyWithTensorHiding (M' := Mq) (C := Cq)
      (maxWidth (v.shapeZk M sys zp)) (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys zp))
      (starkTensorCoordMultiZk M sys zp hs hcap) pf salts
      (fun j => viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp)
        (scheduleOfShape sys.fri (v.shapeZk M sys zp)) (pm j))
      (tensorChalOfAns (maxWidth (v.shapeZk M sys zp))
        (maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys zp)) (ans 4))
      (fun i => if i < (hs.paramsMulti hcap).rounds then (ans (5 + i)).field else 0)
      (fun k => (ans (5 + (hs.paramsMulti hcap).rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (hs.paramsMulti hcap).n)) l' true l₁)
    (hl : ¬ LogCollision hashObs l₁)
    (hc : ∀ (b : Fin (hs.paramsMulti hcap).batches) (k : Fin (hs.paramsMulti hcap).queries)
        (mi : ℕ) (d : Dimensions), ((hs.paramsMulti hcap).dims b)[mi]? = some d →
      augCom (M.baseRows (comOf sys v msgs))
          ((viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp)
            (scheduleOfShape sys.fri (v.shapeZk M sys zp)) (pm 0)).inputRoots b)
          ((hs.paramsMulti hcap).dims b) mi
          ((ans (5 + (hs.paramsMulti hcap).rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (hs.paramsMulti hcap).n >>>
              ((hs.paramsMulti hcap).n - d.logHeight)) =
        augCom (committedRow l₁) ((viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp)
            (scheduleOfShape sys.fri (v.shapeZk M sys zp)) (pm 0)).inputRoots b)
          ((hs.paramsMulti hcap).dims b) mi
          ((ans (5 + (hs.paramsMulti hcap).rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (hs.paramsMulti hcap).n >>>
              ((hs.paramsMulti hcap).n - d.logHeight)))
    (hw : ∀ k < (hs.paramsMulti hcap).rounds,
      comAt msgs (4 + (k + 1))
          (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp)
            (scheduleOfShape sys.fri (v.shapeZk M sys zp)) (pm (k + 1))).commitRoot =
        committedRow l₁ (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp)
          (scheduleOfShape sys.fri (v.shapeZk M sys zp)) (pm (k + 1))).commitRoot) :
    AcceptsTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
      (starkTensorCoordMultiZk M sys zp hs hcap)
      (ungrind (pcsTTensorMultiZk msgs chals hs hcap ((hs.paramsMulti hcap).rounds + 2))) := by
  let P := hs.paramsMulti hcap
  have hPr : P.rounds = (hs.paramsMulti hcap).rounds := rfl
  let arities := scheduleOfShape sys.fri (v.shapeZk M sys zp)
  let W := maxWidth (v.shapeZk M sys zp)
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup (v.shapeZk M sys zp)
  have hr : tensorOfMulti (mkTZk pm (fun i =>
      (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
        (tAnsAt chals (4 + i))).2)
      (P.rounds + 2)) = tensorChalOfAns W Mopen (ans 4) := by
    rw [tensorOfMulti_mkTZk, tensor_pcsChalTensorMulti _ _ _ _ _ _ rfl, hans (4 + 0) (by omega)]
    rfl
  have hβ : betasOfTensorMulti (mkTZk pm (fun i =>
      (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
        (tAnsAt chals (4 + i))).2)
      (P.rounds + 2)) =
      fun i => if i < P.rounds then (ans (5 + i)).field else 0 := by
    funext i
    rw [betasOfTensorMulti_mkTZk]
    rcases Nat.lt_trichotomy i P.rounds with hi | rfl | hi
    · rw [ite_eq_left (by omega), ite_eq_left hi,
        field_pcsChalTensorMulti _ _ _ _ _ _ (Nat.succ_ne_zero _) (Nat.succ_le_of_lt hi),
        hans (4 + (i + 1)) (by omega), show 4 + (i + 1) = 5 + i by omega]
    · rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _),
        field_pcsChalTensorMulti_of_not_le _ _ _ _ _ _ (Nat.not_succ_le_self _)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hq : (fun k => P.indexOf (queriesOfTensorMulti (mkTZk pm (fun i =>
      (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
        (tAnsAt chals (4 + i))).2)
      (P.rounds + 2)) k)) =
      fun k => (ans (5 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n := by
    funext k
    rw [queriesOfTensorMulti_mkTZk, indexOf_points_pcsChalTensorMulti _ _ _ _ _ _
        (Nat.not_succ_le_self _),
      show powBitsMulti sys.fri arities (P.rounds + 1) = sys.fri.queryPowBits from
        powBitsMulti_last sys.fri arities,
      hans (4 + (P.rounds + 1)) (by omega),
      show 4 + (P.rounds + 1) = 5 + P.rounds by omega]
  have hmsg : (fun j => viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp) arities
      (Compiled.msgAt (mkTZk pm (fun i =>
        (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
          (tAnsAt chals (4 + i))).2)
        (P.rounds + 2)) j)) =
      fun j => viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp) arities (pm j) := by
    funext j
    rw [msgAt_mkTZk, hmin]
  have hacc := P.acceptsTensorMulti_of_outcome_verifyWithTensorHiding_view_com
    (W := W) (M := Mopen) (coord := starkTensorCoordMultiZk M sys zp hs hcap) (pf := pf)
    (salts := salts) (l := l') (l' := l₁)
    (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp) arities)
    (mkTZk pm (fun i =>
      (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
        (tAnsAt chals (4 + i))).2)
      (P.rounds + 2))
    (by rw [hmsg, hr, hβ, hq]; exact hrun) hl (augCom (M.baseRows (comOf sys v msgs)))
    (fun b k mi d hd => by
      rw [congrFun hq k, msgAt_mkTZk, Nat.zero_min]
      exact hc b k mi d hd)
  rw [mapIdx_mkTZk] at hacc
  rw [ungrind_pcsTTensorMultiZk]
  refine acceptsTensorMulti_mkTZk_congr ?_ (fun k hk => ?_) hacc
  · show (P.read 0 (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp) arities (firstMessage
      (v.commitments sys) (shapePointsZk (F := F) (v.shapeZk M sys zp) (rep M v.ζ)) (valuesOf msgs)))
      (augCom (M.baseRows (comOf sys v msgs)))).claims = _
    rw [← h0]; rfl
  · show (P.read (k + 1) (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp) arities
      (rawAt msgs (4 + (k + 1)))) (augCom (comAt msgs (4 + (k + 1))))).word =
      (P.read (k + 1) (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp) arities (pm (k + 1)))
        (augCom (committedRow l₁))).word
    rw [hraw k (Nat.le_of_lt_succ hk)]
    rcases Nat.lt_or_ge k P.rounds with hlt | hge
    · have haug : augCom (comAt msgs (4 + (k + 1)))
          (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp) arities (pm (k + 1))).commitRoot =
        augCom (committedRow l₁)
          (viewMulti M.toFieldModel sys.fri (v.shapeZk M sys zp) arities (pm (k + 1))).commitRoot := by
        unfold augCom; rw [hw k hlt]
      exact ((P.read_word_of_lt hlt _ _).trans
        (congrArg (fun c => P.commitWord k (c (P.commitDims k) 0)) haug)).trans
        (P.read_word_of_lt hlt _ _).symm
    · obtain rfl : k = P.rounds := by omega
      exact (P.read_word_last _ _).trans (P.read_word_last _ _).symm

private theorem outcome_verifyWithTensorHiding_congr {F D : Type} [Field F] [DecidableEq F]
    [DecidableEq D] {Mq : Type} {Cq : ℕ → Type}
    [DecidableEq (FSQuery Mq Cq (HashQuery F D))]
    {P : Compiled.MultiParams F} {W M : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin M × Fin W}
    {pf₁ pf₂ : Compiled.MultiProof F D P.batches P.queries}
    {s₁ s₂ : ℕ → Fin P.queries → Array (Array F)}
    {m₁ m₂ : ℕ → Compiled.Msg F D P.batches}
    {r₁ r₂ : TensorChal F W M} {β₁ β₂ : ℕ → F} {idx₁ idx₂ : Fin P.queries → ℕ}
    {l l' : Log (MerkleAnswer Mq Cq F D)} {b : Bool}
    (hpf : pf₁ = pf₂) (hs : s₁ = s₂) (hm : m₁ = m₂) (hr : r₁ = r₂) (hβ : β₁ = β₂)
    (hidx : idx₁ = idx₂)
    (h : Outcome (P.verifyWithTensorHiding W M coord pf₁ s₁ m₁ r₁ β₁ idx₁) l b l') :
    Outcome (P.verifyWithTensorHiding W M coord pf₂ s₂ m₂ r₂ β₂ idx₂) l b l' := by
  subst hpf hs hm hr hβ hidx; exact h

/-- **Deterministic `v6-zk` shard soundness in a good log.** -/
theorem shard_goodZk (M : StarkModel F EF K) (sys : System F D)
    (hcap : 0 < sys.fri.maxLogArity) (V : Variant F EF D) (θ : ℝ) (zp : ZkParams)
    (saltK : Salt16 → K) (B : Bounds) (r : ℕ)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hmax : zp.maxLogDegree ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    {l : Log (STAns F EF D K fslots slots width)}
    (hgood : GoodLogZk M sys hcap V θ zp B r l)
    {f : ∀ x, STAns F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (HidingProof D) (HidingProof D)) (m0 mid : RawMsg F EF D)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAns F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompZk M sys hcap zp saltK pproof m0 mid) l₀ b l₁) (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgZk M sys zp pproof m0 mid 2
      (fsTranscriptA f (nextMsgZk M sys zp pproof m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = pproof.active) (hstage1 : hdr.stage1Commit = pproof.stage1Commit)
    (hlogs : hdr.logDegrees = pproof.logDegrees)
    (hdig : pproof.stage1Commit ∈ digestsOf B m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsOf B m0)
    (hr : 4 + (TwoAdicOps.twoAdicity (F := F) + 2) ≤ r)
    (hshape : shapeOkZk zp sys pproof = true) (hmask : masked pproof = false)
    (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer f (fun j => nextMsgZk M sys zp pproof m0 mid j
        (fsTranscriptA f (nextMsgZk M sys zp pproof m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer f (fun j => nextMsgZk M sys zp pproof m0 mid j
        (fsTranscriptA f (nextMsgZk M sys zp pproof m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgZk M sys zp pproof m0 mid j
      (fsTranscriptA f (nextMsgZk M sys zp pproof m0 mid) j)) s 2 (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesZk
      (hidingMmcs (zkInputHasher M.toFieldModel saltK (hasherOf f)))
      (hidingMmcs (zkFriHasher M.toFieldModel saltK (hasherOf f)))
      (uChallengerTensor f M.toFieldModel) sys pproof s β γ acc = true) :
    ¬ ConstraintFailZk M sys θ zp.randomizerWidth (augCom (M.baseRows (committedRow l)))
        pproof.active pproof.logDegrees pproof.stage1Commit pproof.stage2Commit
        pproof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ) (M.ext.toModel acc)
        (pproof.intermediateAccumulators.map M.ext.toModel) ∧
      (¬ Balanced (allItemsZk M sys θ zp.randomizerWidth
          (augCom (M.baseRows (readMsg B m0 (committedRow l)).2)) pre) →
        ((balPoly (allItemsZk M sys θ zp.randomizerWidth
          (augCom (M.baseRows (readMsg B m0 (committedRow l)).2)) pre)).eval
          (C (M.ext.toModel β))).eval (M.ext.toModel γ) ≠ 0) := by
  obtain ⟨act, stage1, logs, claims⟩ := hdr
  dsimp only at hactive hstage1 hlogs hacc
  subst hactive hstage1 hlogs
  let next := nextMsgZk (fslots := fslots) (slots := slots) (width := width) M sys zp pproof m0 mid
  let ms := fun j => next j (fsTranscriptA f next j)
  let shape := starkShapeZk sys M.extData.d zp.randomizerWidth pproof.active pproof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  obtain ⟨htwo, inPaths, comPaths, hfinal, hz, hc, hsz, hrunRest, hrunVer, hpowC, hpowQ⟩ :=
    run_of_checkZk M sys hcap zp saltK f pproof m0 mid hshape hmask β γ acc s hγ hs hcheck
  unfold shardCompZk at hout
  rw [dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨t, l', hder, hrest_bind⟩ := hout
  obtain ⟨opt, l'', hrest, hver⟩ := outcome_bind.mp hrest_bind
  have hfl₁ : ∀ x y, l₁.dlookup x = some y → f x = y := fun x y h =>
    hf x y (dlookup_of_prefix h hl₁)
  have hfl'' : ∀ x y, l''.dlookup x = some y → f x = y := fun x y h =>
    hfl₁ x y (dlookup_of_prefix h hver.prefix)
  have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y h =>
    hfl'' x y (dlookup_of_prefix h hrest.prefix)
  obtain rfl := hder.eq_fsTranscriptA hfl'
  have hopt : opt = some (inPaths, comPaths) := (hrest.run_eq hfl'').symm.trans hrunRest
  subst hopt
  obtain rfl : b = true := (hver.run_eq hfl₁).symm.trans hrunVer
  unfold shardVerifyZkM at hver
  let P := shardParamsZk M sys hcap zp pproof htwo
  have hsup := (supports_of_outcome_deriveA hder).of_prefix (hrest.prefix.trans hver.prefix)
  rw [fsTranscriptA_eq_fsTranscript] at hsup
  have hr' : 4 + (P.rounds + 2) ≤ r := by
    have hle : P.rounds ≤ logMaxHeight sys.fri.logBlowup shape :=
      scheduleOfShape_length_le_logMaxHeight hcap
    have htwo' : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F) := htwo
    omega
  have hd := sdoomedZk_of_goodLogZk hgood _ hr' (hsup.of_prefix hl₁)
  rw [fsTranscript_eq_mkTZk] at hd hsup
  obtain ⟨msgs, chals, hlen, hraw, hcom, hans, hment, hdl⟩ :
      ∃ (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)),
        msgs.length = 4 + (P.rounds + 2) ∧ (∀ j < msgs.length, rawAt msgs j = ms j) ∧
        (∀ j < msgs.length, comAt msgs j = (readMsg B (ms j) (committedRow l)).2) ∧
        (∀ j < msgs.length, tAnsAt chals j = answer f ms j) ∧
        (∀ j < msgs.length, Mentions l₁ j (ms j)) ∧
        sdoomedZkL M sys hcap V θ zp B msgs chals := by
    have hlen := Transcript.length_msgs
      ((mkTZk (C := UTensorChal K fslots slots width) ms (answer f ms) (4 + (P.rounds + 2))).mapIdx
        (interpTensor B r l))
    exact ⟨_, _, hlen, fun j hj => rawAt_interpTensorZk B r l ms _ (hlen ▸ hj),
      fun j hj => comAt_interpTensorZk B r l ms _ (hlen ▸ hj) (by omega),
      fun j hj => by
        rw [mapIdx_mkTZk]
        exact tAnsAt_chalsOf_mkTZk _ _ (hlen ▸ hj),
      fun j hj => mentions_of_supports_mkTZk hsup j (hlen ▸ hj), hd⟩
  have hcol : ¬ LogCollision hashObs l := not_logCollision_of_not_hasBad_hit hgood.2
  have hfield : ∀ j < msgs.length, tFieldAt chals j = (answer f ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hlast := tLastField_fsTranscriptAZk f next
  have h0 : ms 0 = m0 := rfl
  have h2 : ms 2 = .ext γ :: (mid ++ secondMessage pproof) := by
    show Observation.ext (rep M (tLastField (fsTranscriptA f next 2))) ::
      (mid ++ secondMessage pproof) = _
    rw [hlast 1, hγ]; rfl
  have h3 : ms 3 = [.digest pproof.quotientCommit] := rfl
  have h4 : ms 4 = (claimValues (openingClaimsZk sys pproof
      (Function.surjInv M.surj (answer f ms 3).field))).toList.map .ext := by
    show List.map Observation.ext (claimValues (openingClaimsZk sys pproof
      (rep M (tLastField (fsTranscriptA f next 4))))).toList = _
    rw [hlast 3]; rfl
  have h5 : ∀ j, ms (5 + j) =
      messagesMulti sys.fri arities #[] #[] #[] pproof.openingProof (j + 1) := fun j => by
    rw [Nat.add_comm 5 j]; rfl
  have hβ' : β = rep M (tFieldAt chals 0) := by rw [hβ, hfield 0 (by omega)]; rfl
  have hγ' : γ = rep M (tFieldAt chals 1) := by rw [hγ, hfield 1 (by omega)]; rfl
  have hζ' : Function.surjInv M.surj (answer f ms 3).field = rep M (tFieldAt chals 3) := by
    rw [hfield 3 (by omega)]; rfl
  have hα' : Function.surjInv M.surj (answer f ms 2).field = rep M (tFieldAt chals 2) := by
    rw [hfield 2 (by omega)]; rfl
  have hheight := logMaxHeight_starkShapeZk_le hheightOk hmax hshape M.extData.d
  have hmargin : ∀ m ∈ shape.flatten,
      StrictMargin (M.coset (m.logDegree + sys.fri.logBlowup)) (2 ^ m.logDegree) θ :=
    fun m hm => M.strictMargin_coset ((CertiFri.Exec.le_logMaxHeight hm).trans htwo) hθ
  have hact_sz : pproof.active.size = sys.circuits.size := (shapeOkZk_spec hshape).2.2.1
  have hsv : SupportedZk M sys θ zp (tViewOf M msgs chals
      ⟨pproof.active, pproof.stage1Commit, pproof.logDegrees, claims⟩) :=
    ⟨htwo, hfinal, hmargin, hact_sz, hheight⟩
  have hv2 : pproof.stage2Commit = (digestsIn (rawAt msgs 2)).getD 0 default := by
    rw [hraw 2 (by omega), h2, digestsIn_secondZk _ hmid pproof]; rfl
  have hv3 : pproof.quotientCommit = (digestsIn (rawAt msgs 3)).getD 0 default := by
    rw [hraw 3 (by omega), h3]; rfl
  have hva : pproof.intermediateAccumulators = ((extsOf (rawAt msgs 2)).drop 1).toArray := by
    rw [hraw 2 (by omega), h2, extsOf_secondZk _ hmid pproof]; rfl
  have hvals : valuesOf msgs =
      claimValues (openingClaimsZk sys pproof (rep M (tFieldAt chals 3))) := by
    rw [valuesOf, hraw 4 (by omega), h4, hζ', extsOf_map_extZk]
  have hc0 : ∀ root, root = pproof.stage1Commit ∨ sys.preprocessedCommit = some root →
      comAt msgs 0 root = committedRow l root := fun root hroot => by
    rw [hcom 0 (by omega), h0]
    exact readMsg_snd_of_memZk B _ (hroot.elim (fun h => h ▸ hdig) (hdigFixed root))
  have hc2 : comAt msgs 2 ((digestsIn (rawAt msgs 2)).getD 0 default) =
      committedRow l ((digestsIn (rawAt msgs 2)).getD 0 default) := by
    rw [← hv2, hcom 2 (by omega)]
    have hmem : pproof.stage2Commit ∈ digestsOf B (ms 2) := by
      have h := getD_zero_mem_digestsOfZk B (m := ms 2)
        (by rw [h2, digestsIn_secondZk _ hmid pproof]; exact List.cons_ne_nil _ _)
      simpa [h2, digestsIn_secondZk _ hmid pproof] using h
    exact readMsg_snd_of_memZk B _ hmem
  have hc3 : comAt msgs 3 ((digestsIn (rawAt msgs 3)).getD 0 default) =
      committedRow l ((digestsIn (rawAt msgs 3)).getD 0 default) := by
    rw [← hv3, hcom 3 (by omega)]
    have hmem : pproof.quotientCommit ∈ digestsOf B (ms 3) := by
      have h := getD_zero_mem_digestsOfZk B (m := ms 3)
        (by rw [h3]; exact List.cons_ne_nil pproof.quotientCommit [])
      simpa [h3, digestsIn] using h
    exact readMsg_snd_of_memZk B _ hmem
  have hcomOf : ∀ root, (root = pproof.stage1Commit ∨ root = _ ∨ root = _ ∨
      sys.preprocessedCommit = some root) → comOf sys (tViewOf M msgs chals
        ⟨pproof.active, pproof.stage1Commit, pproof.logDegrees, claims⟩) msgs root =
        committedRow l root := fun root h => comOf_eqZk hc0 hc2 hc3 h
  have hcK : ∀ k < P.rounds,
      comAt msgs (4 + (k + 1)) (pproof.openingProof.commitPhaseCommits.getD k default) =
        committedRow l₁ (pproof.openingProof.commitPhaseCommits.getD k default) := fun k hk => by
    have hj : 4 + (k + 1) < msgs.length := by omega
    have hms : ms (4 + (k + 1)) =
        messagesMulti sys.fri arities #[] #[] #[] pproof.openingProof (k + 1) := by
      rw [show 4 + (k + 1) = 5 + k by omega, h5 k]
    have hlt : k < arities.length := hk
    have hmem : pproof.openingProof.commitPhaseCommits.getD k default ∈
        digestsOf B (ms (4 + (k + 1))) := by
      have h := getD_zero_mem_digestsOfZk B (m := ms (4 + (k + 1)))
        (by rw [hms]; exact digestsIn_messagesMulti_ne_nilZk _ _ _ _ _ _ hlt)
      simpa [hms, messagesMulti_succ_of_ltZk _ _ _ _ _ _ hlt, digestsIn] using h
    rw [hcom _ hj]
    refine (readMsg_snd_of_memZk B _ hmem).trans ?_
    exact committedRow_of_mentionsZk B r hl₁ hgood.2 (hment _ hj) (by omega) hmem
  have ht_ans : ∀ j < 4 + (P.rounds + 2),
      tAnsAt (chalsOf (fsTranscriptA f next (4 + (P.rounds + 2)))) j = answer f ms j := fun j hj =>
    tAnsAt_chalsOf_fsTranscriptAZk f next hj
  have ht_field : ∀ j < 4 + (P.rounds + 2),
      tFieldAt (chalsOf (fsTranscriptA f next (4 + (P.rounds + 2)))) j = (answer f ms j).field :=
    fun j hj => congrArg UTensorAns.field (ht_ans j hj)
  have hζt_eq : rep M (tFieldAt (chalsOf (fsTranscriptA f next (4 + (P.rounds + 2)))) 3) =
      rep M (tFieldAt chals 3) := by
    rw [ht_field 3 (by omega), hfield 3 (by omega)]
  let pm : ℕ → RawMsg F EF D := messagesMulti sys.fri arities
    ((openingClaimsZk sys pproof (rep M (tFieldAt chals 3))).map (·.commitment))
    (claimPoints (openingClaimsZk sys pproof (rep M (tFieldAt chals 3))))
    (claimValues (openingClaimsZk sys pproof (rep M (tFieldAt chals 3)))) pproof.openingProof
  have hver' : Outcome ((hsv.paramsMulti hcap).verifyWithTensorHiding
      (maxWidth (ShardView.shapeZk M sys zp _))
      (maxOpeningsPerHeight sys.fri.logBlowup (ShardView.shapeZk M sys zp _))
      (starkTensorCoordMultiZk M sys zp hsv hcap)
      (modelProofZk M.toFieldModel sys.fri shape saltK pproof.openingProof
        (fun k => (answer f ms (5 + P.rounds)).bits
          (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) inPaths comPaths)
      (comSaltRows saltK pproof.openingProof P
        (fun k => (answer f ms (5 + P.rounds)).bits
          (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n))
      (fun j => viewMulti M.toFieldModel sys.fri shape arities (pm j))
      (tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (answer f ms 4))
      (fun i => if i < P.rounds then (answer f ms (5 + i)).field else 0)
      (fun k => (answer f ms (5 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n)) l'' true l₁ := by
    have h4eq : tAnsAt (chalsOf (fsTranscriptA f next (4 + (P.rounds + 2)))) 4 = answer f ms 4 :=
      ht_ans 4 (by omega)
    have h5eq : (fun i => if i < P.rounds then
          tFieldAt (chalsOf (fsTranscriptA f next (4 + (P.rounds + 2)))) (5 + i) else 0) =
        (fun i => if i < P.rounds then (answer f ms (5 + i)).field else 0) :=
      funext fun i => ite_congr rfl (fun hi => ht_field (5 + i) (by omega)) fun _ => rfl
    have hidx_eq : (fun k : Fin P.queries =>
          (tAnsAt (chalsOf (fsTranscriptA f next (4 + (P.rounds + 2)))) (5 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) =
        (fun k : Fin P.queries => (answer f ms (5 + P.rounds)).bits
          (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) :=
      funext fun k => congrArg (fun u : UTensorAns K fslots slots width => u.bits _ _)
        (ht_ans (5 + P.rounds) (by omega))
    have hpf :
        modelProofZk M.toFieldModel sys.fri shape saltK pproof.openingProof
          (fun k => (tAnsAt (chalsOf (fsTranscriptA f next (4 + (P.rounds + 2)))) (5 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) inPaths comPaths =
        modelProofZk M.toFieldModel sys.fri shape saltK pproof.openingProof
          (fun k => (answer f ms (5 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) inPaths comPaths :=
      congrArg (fun idx => modelProofZk M.toFieldModel sys.fri shape saltK pproof.openingProof
        idx inPaths comPaths) hidx_eq
    have hsalts :
        comSaltRows saltK pproof.openingProof P
          (fun k => (tAnsAt (chalsOf (fsTranscriptA f next (4 + (P.rounds + 2)))) (5 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) =
        comSaltRows saltK pproof.openingProof P
          (fun k => (answer f ms (5 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) :=
      congrArg (comSaltRows saltK pproof.openingProof P) hidx_eq
    have hmsgs :
        (fun j => viewMulti M.toFieldModel sys.fri shape arities
          (messagesMulti sys.fri arities
            ((openingClaimsZk sys pproof
              (rep M (tFieldAt (chalsOf (fsTranscriptA f next (4 + (P.rounds + 2)))) 3))).map (·.commitment))
            (claimPoints (openingClaimsZk sys pproof
              (rep M (tFieldAt (chalsOf (fsTranscriptA f next (4 + (P.rounds + 2)))) 3))))
            (claimValues (openingClaimsZk sys pproof
              (rep M (tFieldAt (chalsOf (fsTranscriptA f next (4 + (P.rounds + 2)))) 3))))
            pproof.openingProof j)) =
        (fun j => viewMulti M.toFieldModel sys.fri shape arities (pm j)) := by
      funext j; dsimp only [pm]; rw [hζt_eq]
    have hrT :
        tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
          (tAnsAt (chalsOf (fsTranscriptA f next (4 + (P.rounds + 2)))) 4) =
        tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
          (answer f ms 4) :=
      congrArg (tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)) h4eq
    exact outcome_verifyWithTensorHiding_congr hpf hsalts hmsgs hrT h5eq hidx_eq hver
  have hpm0 : pm 0 = firstMessage (ShardView.commitments sys (tViewOf M msgs chals
      ⟨pproof.active, pproof.stage1Commit, pproof.logDegrees, claims⟩))
      (shapePointsZk (F := F) shape (rep M (tFieldAt chals 3))) (valuesOf msgs) := by
    dsimp only [pm]
    refine (ite_eq_left rfl).trans ?_
    rw [commitments_openingClaimsZk_eq pproof _ hmask,
      claimPoints_openingClaimsZk sys pproof hshape hmask, ← M.degree_eq, ← hvals, hv2, hv3]
    rfl
  have hPr_eq : (hsv.paramsMulti hcap).rounds = P.rounds := rfl
  have hPr_ar : (hsv.paramsMulti hcap).rounds = arities.length := rfl
  have hpmraw : ∀ k ≤ (hsv.paramsMulti hcap).rounds, rawAt msgs (4 + (k + 1)) = pm (k + 1) :=
    fun k hk => by
      rw [hraw _ (by omega), show 4 + (k + 1) = 5 + k by omega, h5 k]
      exact messagesMulti_succ_congrZk _ _ _ _ _ _ _ _ _ _
  have hpmmin : ∀ j, pm (min j ((hsv.paramsMulti hcap).rounds + 1)) = pm j := fun j =>
    messagesMulti_minZk _ _ _ _ _ _ j
  have hacc_pcs := accepts_pcsTTensorMultiZk hsv hcap pm (answer f ms)
    (fun j hj => hans j (by omega)) hpmmin hpm0 hpmraw hver'
    (fun h => hcol (h.of_prefix hl₁))
    (fun b k mi d hd => by
      have hopen := ((hsv.paramsMulti hcap).outcome_verifyWithTensorHiding hver').1 b k
      rw [Hiding.maxLogHeight_augmentDims] at hopen
      have hroot_eq :
          (viewMulti M.toFieldModel sys.fri shape arities (pm 0)).inputRoots b =
          (viewMulti M.toFieldModel sys.fri shape arities
            (firstMessage (ShardView.commitments sys (tViewOf M msgs chals
              ⟨pproof.active, pproof.stage1Commit, pproof.logDegrees, claims⟩))
              (shapePointsZk (F := F) shape (rep M (tFieldAt chals 3))) (valuesOf msgs))).inputRoots b :=
        congrArg (fun m => (viewMulti M.toFieldModel sys.fri shape arities m).inputRoots b) hpm0
      have hroot_eq' :
          (viewMulti M.toFieldModel sys.fri
            (ShardView.shapeZk M sys zp (tViewOf M msgs chals
              ⟨pproof.active, pproof.stage1Commit, pproof.logDegrees, claims⟩))
            (scheduleOfShape sys.fri (ShardView.shapeZk M sys zp (tViewOf M msgs chals
              ⟨pproof.active, pproof.stage1Commit, pproof.logDegrees, claims⟩))) (pm 0)).inputRoots b =
          (viewMulti M.toFieldModel sys.fri
            (ShardView.shapeZk M sys zp (tViewOf M msgs chals
              ⟨pproof.active, pproof.stage1Commit, pproof.logDegrees, claims⟩))
            (scheduleOfShape sys.fri (ShardView.shapeZk M sys zp (tViewOf M msgs chals
              ⟨pproof.active, pproof.stage1Commit, pproof.logDegrees, claims⟩)))
            (firstMessage (ShardView.commitments sys (tViewOf M msgs chals
              ⟨pproof.active, pproof.stage1Commit, pproof.logDegrees, claims⟩))
              (shapePointsZk (F := F) shape (rep M (tFieldAt chals 3))) (valuesOf msgs))).inputRoots b :=
        hroot_eq
      rw [hroot_eq] at hopen
      rw [hroot_eq']
      have hsz_bk : ((queryRows pproof.openingProof.unhide k.val).getD b.val #[]).size =
          ((hsv.paramsMulti hcap).dims b).size := by
        have h := hsz b k
        rw [modelProofMulti, Array.size_map] at h
        exact h
      have h := baseRows_of_opensZk M hl₁ hcol
        (hcomOf _ (mem_commitmentsZk (inputRoots_mem_commitmentsZk M zp _ _ _ _ b))) hsz_bk hopen hd
      have hle := Merkle.le_maxLogHeight
        (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hd))
      have hH := (hsv.paramsMulti hcap).height_le b
      rw [← Nat.shiftRight_add, show (hsv.paramsMulti hcap).n -
          Merkle.maxLogHeight ((hsv.paramsMulti hcap).dims b).toList +
        (Merkle.maxLogHeight ((hsv.paramsMulti hcap).dims b).toList - d.logHeight) =
          (hsv.paramsMulti hcap).n - d.logHeight by omega] at h
      exact h)
    (fun k hk => by
      have hk' : k < arities.length := hPr_ar ▸ hk
      have hroot : (viewMulti M.toFieldModel sys.fri shape arities (pm (k + 1))).commitRoot =
          pproof.openingProof.commitPhaseCommits.getD k default := by
        dsimp only [pm]
        rw [messagesMulti_succ_of_ltZk _ _ _ _ _ _ hk']
        rfl
      show comAt msgs (4 + (k + 1))
          (viewMulti M.toFieldModel sys.fri shape arities (pm (k + 1))).commitRoot =
        committedRow l₁
          (viewMulti M.toFieldModel sys.fri shape arities (pm (k + 1))).commitRoot
      rw [hroot]
      exact hcK k (hPr_eq ▸ hk))
  have hpow : PowPasses (pcsTTensorMultiZk msgs chals hsv hcap
      ((hsv.paramsMulti hcap).rounds + 2)) := by
    refine (powPasses_pcsTTensorMultiZk hsv hcap _).mpr fun i hi => ?_
    rw [hans (4 + i) (by omega)]
    rcases i with _ | i
    · exact tBits_eq_zeroZk _ _ (powBitsMulti_zero sys.fri _)
    · rcases Nat.lt_or_ge i (hsv.paramsMulti hcap).rounds with hlt | hge
      · refine (congrArg (UTensorAns.bits _ 0) (powBitsMulti_succ_of_lt sys.fri _ hlt)).trans ?_
        by_cases hb : sys.fri.commitPowBits = 0
        · exact tBits_eq_zeroZk _ _ hb
        · have h := hpowC hb i hlt
          rwa [show 5 + i = 4 + (i + 1) by omega] at h
      · obtain rfl : i = (hsv.paramsMulti hcap).rounds := by omega
        refine (congrArg (UTensorAns.bits _ 0) (powBitsMulti_last sys.fri _)).trans ?_
        by_cases hb : sys.fri.queryPowBits = 0
        · exact tBits_eq_zeroZk _ _ hb
        · exact (congrArg (fun n => (answer f ms n).bits 0 sys.fri.queryPowBits)
            (show 4 + ((hsv.paramsMulti hcap).rounds + 1) = 5 + arities.length by omega)).trans
            (hpowQ hb)
  have hdec' : V.dec0 (rawAt msgs 0) = some pre := by rw [hraw 0 (by omega), h0]; exact hdec
  have e0 : M.ext.toModel (rep M (tFieldAt chals 0)) = tFieldAt chals 0 :=
    Function.surjInv_eq M.surj _
  have e1 : M.ext.toModel (rep M (tFieldAt chals 1)) = tFieldAt chals 1 :=
    Function.surjInv_eq M.surj _
  have hgl := good_of_sdoomedZkL hfixed hdl hdec' hpre
    (by rw [hraw 2 (by omega)]; exact hhdr) hsv hlen
    (by
      rw [hvals]
      exact checkZk_of_proof M sys zp _ pproof rfl rfl hv2 hv3 hva rfl hshape hmask
        (by dsimp only [tViewOf]; rw [← hβ', ← hγ', ← hα', ← hζ', ← hacc]; exact hc)
        (by dsimp only [tViewOf]; rw [← hζ']; exact hz))
    hpow hacc_pcs
  unfold ShardView.CFailZk at hgl
  dsimp only [tViewOf] at hgl
  refine ⟨fun hfail => ?_, fun hbal => ?_⟩
  · rw [hacc, hβ', hγ', e0, e1, hv2, hv3, hva] at hfail
    exact hgl ((constraintFailZk_congr
      (augCom_baseRows_congrZk M (hcomOf _ (.inl rfl)).symm)
      (augCom_baseRows_congrZk M (hcomOf _ (.inr (.inl rfl))).symm)
      fun root hroot => augCom_baseRows_congrZk M (hcomOf _ (.inr (.inr (.inr hroot)))).symm).mp
      hfail)
  · rw [hβ', hγ', e0, e1]
    have hcom0 : comAt msgs 0 = (readMsg B m0 (committedRow l)).2 := by
      rw [hcom 0 (by omega), h0]
    rw [← hcom0] at hbal ⊢
    exact balance_of_sdoomedZkL hdl hdec' hpre (by omega) hbal

end ShardGoodZk

/-! ## 4. Lookup balance on doubled-domain columns and masked telescoping -/

section LookupsZk

variable (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (rw : ℕ)
  (com : Compiled.Committed K D)

/-- The row `r` of active circuit `ci` at position `pos` on the doubled-domain
columns (`shardColsZk`), restricted to the fixed trace, main trace and selectors. -/
noncomputable def plainRowZk (active : Array Bool) (logDegrees : Array ℕ) (stage1 : D)
    (pos ci r : ℕ) : RowValues K :=
  pointRow (sys.circuits.getD ci default) (2 ^ logDegrees.getD pos 0)
    (M.gen (logDegrees.getD pos 0))
    { pre := (shardColsZk M sys θ rw com active logDegrees stage1 stage1 stage1 pos ci).pre
      main := (shardColsZk M sys θ rw com active logDegrees stage1 stage1 stage1 pos ci).main
      stage2 := fun _ => 0
      quotient := fun _ => 0 }
    #[] (M.gen (logDegrees.getD pos 0) ^ r)

/-- The lookup messages sent by the active circuits on the doubled-domain columns. -/
noncomputable def shardLookupItemsZk (active : Array Bool) (logDegrees : Array ℕ) (stage1 : D) :
    List (K × List K) :=
  (activeIndices active).zipIdx.flatMap fun p =>
    circuitItems M.base.toModel (sys.circuits.getD p.1 default)
      (fun r => plainRowZk M sys θ rw com active logDegrees stage1 p.2 p.1 r)
      (2 ^ logDegrees.getD p.2 0)

variable {M sys θ rw com}

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem rowAgree_plainRowZk {com' : Compiled.Committed K D}
    (active : Array Bool) (logDegrees : Array ℕ) (stage1 stage2 quot : D)
    (h1 : com stage1 = com' stage1)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root)
    (publics : Array K) (pos ci r : ℕ) :
    RowAgree
      (pointRow (sys.circuits.getD ci default) (2 ^ logDegrees.getD pos 0)
        (M.gen (logDegrees.getD pos 0))
        (shardColsZk M sys θ rw com active logDegrees stage1 stage2 quot pos ci) publics
        (M.gen (logDegrees.getD pos 0) ^ r))
      (plainRowZk M sys θ rw com' active logDegrees stage1 pos ci r) := by
  have hmain : (shardColsZk M sys θ rw com active logDegrees stage1 stage2 quot pos ci).main =
      (shardColsZk M sys θ rw com' active logDegrees stage1 stage1 stage1 pos ci).main :=
    funext fun j => colPoly_congrZk M _ _ h1 _ _ _ _
  have hpre : (shardColsZk M sys θ rw com active logDegrees stage1 stage2 quot pos ci).pre =
      (shardColsZk M sys θ rw com' active logDegrees stage1 stage1 stage1 pos ci).pre := by
    funext j; unfold shardColsZk; dsimp only
    cases hpc : sys.preprocessedCommit with
    | none => rfl
    | some root => exact colPoly_congrZk M _ _ (h3 root hpc) _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · exact congrArg (fun cols : ℕ → K[X] =>
      Array.ofFn (n := (sys.circuits.getD ci default).preprocessedWidth) fun j =>
        (cols j.val).eval (M.gen (logDegrees.getD pos 0) ^ r)) hpre
  · exact congrArg (fun cols : ℕ → K[X] =>
      Array.ofFn (n := (sys.circuits.getD ci default).preprocessedWidth) fun j =>
        (cols j.val).eval (M.gen (logDegrees.getD pos 0) ^ r * M.gen (logDegrees.getD pos 0)))
      hpre
  · exact congrArg (fun cols : ℕ → K[X] =>
      Array.ofFn (n := (sys.circuits.getD ci default).mainWidth) fun j =>
        (cols j.val).eval (M.gen (logDegrees.getD pos 0) ^ r)) hmain
  · exact congrArg (fun cols : ℕ → K[X] =>
      Array.ofFn (n := (sys.circuits.getD ci default).mainWidth) fun j =>
        (cols j.val).eval (M.gen (logDegrees.getD pos 0) ^ r * M.gen (logDegrees.getD pos 0)))
      hmain

omit [FieldOps F] [TwoAdicOps F] [DecidableEq K] [DecidableEq F] in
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

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem headerItemsZk_eq {com' : Compiled.Committed K D} {h : ShardHeader F D}
    (hplain : ∀ p ∈ (activeIndices h.active).zipIdx,
      (sys.circuits.getD p.1 default).LookupsPlain)
    (h1 : com h.stage1Commit = com' h.stage1Commit)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    headerItemsZk M sys θ rw com h =
      (h.claims.toList.map fun c => ((1 : K), c.toList.map M.base.toModel)) ++
        shardLookupItemsZk M sys θ rw com' h.active h.logDegrees h.stage1Commit := by
  rw [headerItemsZk, shardLookupItemsZk]
  refine congrArg _ (List.flatMap_congr fun p hp => ?_)
  exact circuitItems_congr_of_plainZk M.base.toModel (hplain p hp)
    (fun r => rowAgree_plainRowZk h.active h.logDegrees h.stage1Commit default default
      h1 h3 #[] p.2 p.1 r) _

omit [DecidableEq K] in
private theorem lookupSum_flatMap_zipIdxZk {α : Type} (β γ : K) (a : ℕ → K)
    (f : α × ℕ → List (K × List K)) (l : List α) (n : ℕ)
    (h : ∀ p ∈ l.zipIdx n, a (p.2 + 1) - a p.2 = lookupSum β γ (f p)) :
    a (n + l.length) - a n = lookupSum β γ ((l.zipIdx n).flatMap f) := by
  induction l generalizing n with
  | nil => rw [List.length_nil, Nat.add_zero, sub_self]; rfl
  | cons x l ih =>
    have hx := h (x, n) (by rw [List.zipIdx_cons]; exact List.mem_cons_self)
    have hl := ih (n + 1) fun p hp =>
      h p (by rw [List.zipIdx_cons]; exact List.mem_cons_of_mem _ hp)
    rw [List.zipIdx_cons, List.flatMap_cons, lookupSum_append, ← hx, ← hl, List.length_cons,
      show n + (l.length + 1) = n + 1 + l.length by omega]
    ring

omit [DecidableEq K] in
private theorem accIn_succZk (acc0 : K) (accs : Array K) (pos : ℕ) :
    accIn acc0 accs (pos + 1) = accOut accs pos := by
  rw [accIn, ite_eq_right (Nat.succ_ne_zero pos), Nat.add_sub_cancel, accOut]

omit [DecidableEq K] in
private theorem accIn_sizeZk (acc0 : K) (accs : Array K) :
    accIn acc0 accs accs.size = accs.back?.getD acc0 := by
  rw [accIn, Array.back?_eq_getElem?]
  split
  · next h0 => rw [Array.getElem?_eq_none (by omega)]; rfl
  · next h0 => rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The lookup sums of a `v6-zk` proof add up** on the doubled-domain columns
(`shardColsZk`). -/
theorem lookupSum_of_not_constraintFailZk (h2 : (2 : K) ≠ 0) {active : Array Bool}
    {logDegrees : Array ℕ} {stage1 stage2 quot : D} {β γ acc0 : K} {accs : Array K}
    (h : ¬ ConstraintFailZk M sys θ rw com active logDegrees stage1 stage2 quot β γ acc0 accs)
    (hplain : ∀ p ∈ (activeIndices active).zipIdx,
      (sys.circuits.getD p.1 default).LookupsPlain)
    (htwo : ∀ p ∈ (activeIndices active).zipIdx,
      logDegrees.getD p.2 0 ≤ TwoAdicOps.twoAdicity (F := F))
    (hsize : accs.size = (activeIndices active).length)
    (hne : ∀ it ∈ shardLookupItemsZk M sys θ rw com active logDegrees stage1,
      β + (fpPoly it.2).eval γ ≠ 0) :
    (accs.back?.getD acc0) =
      acc0 + lookupSum β γ (shardLookupItemsZk M sys θ rw com active logDegrees stage1) := by
  have hstep : ∀ p ∈ (activeIndices active).zipIdx,
      accIn acc0 accs (p.2 + 1) - accIn acc0 accs p.2 =
        lookupSum β γ (circuitItems M.base.toModel (sys.circuits.getD p.1 default)
          (fun r => plainRowZk M sys θ rw com active logDegrees stage1 p.2 p.1 r)
          (2 ^ logDegrees.getD p.2 0)) := by
    intro p hp
    have hg : IsPrimitiveRoot (M.gen (logDegrees.getD p.2 0)) (2 ^ logDegrees.getD p.2 0) :=
      M.generator _ (htwo p hp)
    have hn : ((2 ^ logDegrees.getD p.2 0 : ℕ) : K) ≠ 0 := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact pow_ne_zero _ h2
    have hcirc := logup_circuit_eq M.extData.isTable M.extData.basis_zero M.extData.d_pos
      M.base.toModel (sys.circuits.getD p.1 default) hg hn
      (shardColsZk M sys θ rw com active logDegrees stage1 stage2 quot p.2 p.1)
      (shardPublics M β γ acc0 accs p.2)
    rw [show asm M.extData.basis M.extData.d
          ((shardPublics M β γ acc0 accs p.2).extract 0 M.extData.d) = β from
        M.extData.asm_publics_beta _ _ _ _,
      show asm M.extData.basis M.extData.d
          ((shardPublics M β γ acc0 accs p.2).extract M.extData.d (2 * M.extData.d)) = γ from
        M.extData.asm_publics_gamma _ _ _ _,
      show asm M.extData.basis M.extData.d
          ((shardPublics M β γ acc0 accs p.2).extract (2 * M.extData.d) (3 * M.extData.d)) =
          accIn acc0 accs p.2 from M.extData.asm_publics_acc _ _ _ _,
      show asm M.extData.basis M.extData.d
          ((shardPublics M β γ acc0 accs p.2).extract (3 * M.extData.d) (4 * M.extData.d)) =
          accOut accs p.2 from M.extData.asm_publics_next _ _ _ _,
      circuitItems_congr_of_plainZk M.base.toModel (hplain p hp) (fun r =>
        rowAgree_plainRowZk active logDegrees stage1 stage2 quot rfl (fun _ _ => rfl)
          (shardPublics M β γ acc0 accs p.2) p.2 p.1 r)] at hcirc
    rw [accIn_succZk]
    refine hcirc (fun r hr i => ?_) fun it hit => hne it (List.mem_flatMap.mpr ⟨p, hp, hit⟩)
    by_contra hval
    refine h ⟨p, hp, r, hr, (sys.circuits.getD p.1 default).graph.zeros.size + i, ?_⟩
    rw [rowValsZk, getD_constraintVals_logup]
    exact hval
  have htel := lookupSum_flatMap_zipIdxZk β γ (accIn acc0 accs)
    (fun p : ℕ × ℕ => circuitItems M.base.toModel (sys.circuits.getD p.1 default)
      (fun r => plainRowZk M sys θ rw com active logDegrees stage1 p.2 p.1 r)
      (2 ^ logDegrees.getD p.2 0)) (activeIndices active) 0 hstep
  rw [Nat.zero_add, ← hsize, accIn_sizeZk, show accIn acc0 accs 0 = acc0 from ite_eq_left rfl]
    at htel
  exact eq_add_of_sub_eq' htel

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The residual of a `v6-zk` shard is the lookup sum of its `headerItemsZk`.** -/
theorem toModel_residualZk (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (zp : ZkParams)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hheightOk : sys.HeightOk)
    (hmax : zp.maxLogDegree ≤ sys.maxLogDegree ∨ ∀ c ∈ sys.circuits, 0 < c.preprocessedHeight)
    {com com' : Compiled.Committed K D} {InputProof CommitProof : Type}
    {proof : Proof F EF D InputProof CommitProof} {hdr : ShardHeader F D}
    (hshape : shapeOkZk zp sys proof = true) (hactive : hdr.active = proof.active)
    (hstage1 : hdr.stage1Commit = proof.stage1Commit) (hlogs : hdr.logDegrees = proof.logDegrees)
    (h1 : com' proof.stage1Commit = com proof.stage1Commit)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com' root = com root)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    {β γ : EF} (hclaims : (claimsAccumulator β γ hdr.claims).1 = true)
    (hfail : ¬ ConstraintFailZk M sys θ zp.randomizerWidth com proof.active proof.logDegrees
      proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
      (M.ext.toModel γ) (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel))
    (hne : ∀ it ∈ headerItemsZk M sys θ zp.randomizerWidth com' hdr,
      M.ext.toModel β + (fpPoly it.2).eval (M.ext.toModel γ) ≠ 0) :
    M.ext.toModel (Stark.residual proof) =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ)
        (headerItemsZk M sys θ zp.randomizerWidth com' hdr) := by
  have hspec := shapeOkZk_spec hshape
  have hsize := hspec.2.2.1
  have hact_ne := hspec.2.2.2.1
  have haccs := hspec.2.2.2.2.2.2.2.2.2.2
  have hact : 0 < (activeIndices proof.active).length := Nat.pos_of_ne_zero hact_ne
  obtain ⟨act, stage1, logs, claims⟩ := hdr
  dsimp only at hactive hstage1 hlogs hclaims hfail
  subst hactive hstage1 hlogs
  have hpl : ∀ p ∈ (activeIndices proof.active).zipIdx,
      (sys.circuits.getD p.1 default).LookupsPlain := fun p hp => by
    have hci := (shapeOkZk_active hshape hp).1
    have hmem : sys.circuits.getD p.1 default ∈ sys.circuits := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci, Option.getD_some]
      exact Array.getElem_mem hci
    exact hplain _ hmem
  rw [headerItemsZk_eq (h := ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩) hpl h1
    h3] at hne ⊢
  obtain ⟨-, hcl⟩ := messagesAccumulator_model M β γ _ hclaims
  have hmap : ((claims.toList.map fun claim => (claim, (1 : F))).map fun msg =>
      (M.base.toModel msg.2, msg.1.toList.map M.base.toModel)) =
      claims.toList.map fun c => ((1 : K), c.toList.map M.base.toModel) := by
    rw [List.map_map]
    refine List.map_congr_left fun c _ => ?_
    show (M.base.toModel 1, _) = _
    rw [M.base.map_one]
  rw [hmap] at hcl
  have hsum := lookupSum_of_not_constraintFailZk h2 hfail hpl
    (fun p hp => (logDegree_le_of_shapeOkZk hheightOk hmax hshape hp).trans htwo)
    (by rw [Array.size_map]; exact haccs) fun it hit => hne it (List.mem_append_right _ hit)
  have hlast : (proof.intermediateAccumulators.map M.ext.toModel).back?.getD
      (M.ext.toModel (claimsAccumulator β γ claims).2) =
      M.ext.toModel (Stark.residual proof) := by
    rw [Stark.residual, Array.back?_eq_getElem?, Array.back?_eq_getElem?, Array.size_map,
      Array.getElem?_map, Array.getElem?_eq_getElem (by omega)]
    rfl
  rw [lookupSum_append, ← hcl, ← hlast, hsum]
  rfl

/-! ### Masked multi-circuit LogUp telescoping (`sum_maskedDelta`) -/

/-- The masked boundary vector of a circuit in `v6-zk` (`masked = true`),
normalised by `1 / n` for first-row injection: coordinate `j` is
`(acc_{p+1} - acc_p + maskDelta_p)_j * n⁻¹`. -/
def deltaScaledMasked (d n : ℕ) (publics md : Array K) : Array K :=
  Array.ofFn (n := d) fun j =>
    (publics.getD (3 * d + j.val) 0 - publics.getD (2 * d + j.val) 0 + md.getD j.val 0) * (n : K)⁻¹

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] [Inhabited D]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem getD_extractZk (a : Array K) {i j k : ℕ} (hk : i + k < j) :
    (a.extract i j).getD k 0 = a.getD (i + k) 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split
  · rfl
  · next h => rw [Array.getElem?_eq_none (by omega)]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] [Inhabited D]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem asm_deltaScaledMasked (e : ℕ → K) (d n : ℕ) (publics md : Array K) :
    asm e d (deltaScaledMasked d n publics md) =
      (asm e d (publics.extract (3 * d) (4 * d)) - asm e d (publics.extract (2 * d) (3 * d)) +
        asm e d md) * (n : K)⁻¹ := by
  rw [asm, asm, asm, asm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [deltaScaledMasked, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hk',
    Option.getD_some, getD_extractZk _ (by omega), getD_extractZk _ (by omega)]
  ring

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] [Inhabited D]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem sum_map_eq_sum_rangeZk {α : Type} (f : α → K) (dflt : α) (l : List α) :
    (l.map f).sum = ∑ j ∈ Finset.range l.length, f (l.getD j dflt) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] [Inhabited D]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem messageVal_eq_fpPolyZk (β γ : K) (buf : Array K) (l : Lookup) :
    messageVal β γ buf l = β + (fpPoly (l.args.toList.map fun a => buf.getD a 0)).eval γ := by
  rw [messageVal, eval_fpPoly_eq_sum, List.length_map, Array.length_toList]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
    Array.getD_eq_getD_getElem? (xs := l.args),
    Array.getElem?_eq_getElem (Finset.mem_range.mp hi)]
  rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] [Inhabited D]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem lookupSum_rowZk (β γ : K) (lookups : Array Lookup) (buf : Array K) :
    lookupSum β γ (lookups.toList.map fun l =>
        (buf.getD l.multiplicity 0, l.args.toList.map fun a => buf.getD a 0)) =
      ∑ j ∈ Finset.range lookups.size,
        buf.getD (lookups.getD j default).multiplicity 0 /
          messageVal β γ buf (lookups.getD j default) := by
  rw [lookupSum, List.map_map, sum_map_eq_sum_rangeZk _ default, Array.length_toList]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [messageVal_eq_fpPolyZk, List.getD_eq_getElem?_getD, Array.getElem?_toList,
    ← Array.getD_eq_getD_getElem?]
  rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] [Inhabited D]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem lookupSum_flatMap_rangeZk (β γ : K) (f : ℕ → List (K × List K)) (n : ℕ) :
    lookupSum β γ ((List.range n).flatMap f) = ∑ r ∈ Finset.range n, lookupSum β γ (f r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, lookupSum_append, ih, Finset.sum_range_succ,
      List.flatMap_singleton]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] [Inhabited D]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **Masked LogUp sum of one circuit (first-row boundary injection).** If the
masked lookup constraints (`isFirstRow` selector, `1 / n` normalisation, mask
correction `md`) vanish on every row of the trace domain `H_n` and no message
has a zero denominator, then the masked boundary term `acc_out - acc_in + asm md`
equals the lookup sum of the circuit's messages. -/
theorem logup_circuit_masked_eq {e : ℕ → K} {d : ℕ} {T : Array K} (hT : IsTable e d T)
    (h0 : e 0 = 1) (hd : 0 < d) (ι : F → K) (c : Circuit F) {n : ℕ} {g : K}
    (hg : IsPrimitiveRoot g n) (hn : (n : K) ≠ 0) (cols : Columns K) (publics md : Array K)
    (hzero : ∀ r < n, ∀ i,
      (logupValues d T c.graph.lookups
        (sweep ι c.graph.nodes (pointRow c n g cols publics (g ^ r)))
        (pointRow c n g cols publics (g ^ r)).stage2
        (pointRow c n g cols publics (g ^ r)).stage2Next publics
        (deltaScaledMasked d n publics md)
        (pointRow c n g cols publics (g ^ r)).isFirstRow c.lookupGroupSize).getD i 0 = 0)
    (hne : ∀ it ∈ circuitItems ι c (fun r => pointRow c n g cols publics (g ^ r)) n,
      asm e d (publics.extract 0 d)
        + (fpPoly it.2).eval (asm e d (publics.extract d (2 * d))) ≠ 0) :
    asm e d (publics.extract (3 * d) (4 * d)) - asm e d (publics.extract (2 * d) (3 * d)) +
        asm e d md =
      lookupSum (asm e d (publics.extract 0 d)) (asm e d (publics.extract d (2 * d)))
        (circuitItems ι c (fun r => pointRow c n g cols publics (g ^ r)) n) := by
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have hrow : ∀ r ∈ Finset.range n,
      asm e d (pointRow c n g cols publics (g ^ (r + 1))).stage2
          - asm e d (pointRow c n g cols publics (g ^ r)).stage2
          + (if r = 0 then (n : K) else 0) * asm e d (deltaScaledMasked d n publics md) =
        lookupSum (asm e d (publics.extract 0 d)) (asm e d (publics.extract d (2 * d)))
          (c.graph.lookups.toList.map fun l =>
            ((sweep ι c.graph.nodes (pointRow c n g cols publics (g ^ r))).getD l.multiplicity 0,
              l.args.toList.map fun a =>
                (sweep ι c.graph.nodes (pointRow c n g cols publics (g ^ r))).getD a 0)) := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have hnext : (pointRow c n g cols publics (g ^ r)).stage2Next =
        (pointRow c n g cols publics (g ^ (r + 1))).stage2 := by
      rw [pow_succ]; rfl
    have hfirst : (pointRow c n g cols publics (g ^ r)).isFirstRow =
        if r = 0 then (n : K) else 0 := selector_first_pow hg hr'
    have h := logup_row_eq hT h0 hd c.graph.lookups
      (sweep ι c.graph.nodes (pointRow c n g cols publics (g ^ r)))
      (pointRow c n g cols publics (g ^ r)).stage2
      (pointRow c n g cols publics (g ^ r)).stage2Next publics (deltaScaledMasked d n publics md)
      (pointRow c n g cols publics (g ^ r)).isFirstRow c.lookupGroupSize (hzero r hr') ?_
    · rw [hnext, hfirst] at h
      rw [lookupSum_rowZk, ← h]
      ring
    · intro j hj
      rw [messageVal_eq_fpPolyZk]
      refine hne (_, _) (List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr',
        List.mem_map.mpr ⟨c.graph.lookups.getD j default, ?_, rfl⟩⟩)
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
      exact Array.getElem_mem_toList hj
  rw [circuitItems, lookupSum_flatMap_rangeZk, ← Finset.sum_congr rfl hrow, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun r => asm e d (pointRow c n g cols publics (g ^ r)).stage2),
    hg.pow_eq_one, pow_zero, sub_self, zero_add, ← Finset.sum_mul,
    Finset.sum_eq_single 0, ite_eq_left rfl, asm_deltaScaledMasked]
  · rw [mul_left_comm (n : K), mul_inv_cancel₀ hn, mul_one]
  · intro r _ hr0; exact ite_eq_right hr0
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn0)) hmem

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] [Inhabited D]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **Telescoping of masked lookup sums across `n` active circuits via
`CertiFri.Exec.Zk.sum_maskedDelta`.** The per-circuit masks `U p` cancel out,
leaving `acc n = acc 0 + lookupSum β γ ((List.range n).flatMap items)`. -/
theorem lookupSum_masked_telescope (n : ℕ) (β γ : K) (acc U : ℕ → K)
    (items : ℕ → List (K × List K))
    (hstep : ∀ p < n,
      acc (p + 1) - acc p +
        ((if p + 1 < n then -U p else 0) + (if 0 < p then U (p - 1) else 0)) =
      lookupSum β γ (items p)) :
    acc n = acc 0 + lookupSum β γ ((List.range n).flatMap items) := by
  rw [lookupSum_flatMap_rangeZk]
  have hsum : ∑ p ∈ Finset.range n, lookupSum β γ (items p) = acc n - acc 0 := by
    rw [← CertiFri.Exec.Zk.sum_maskedDelta n acc U]
    exact Finset.sum_congr rfl fun p hp => (hstep p (Finset.mem_range.mp hp)).symm
  rw [hsum]
  ring

end LookupsZk

end CertiFri.Exec.Stark
