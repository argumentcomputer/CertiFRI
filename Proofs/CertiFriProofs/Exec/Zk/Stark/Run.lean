import CertiFriProofs.Exec.Zk.Stark.State
import CertiFriProofs.Exec.MultiArity.StarkSoundness

/-!
# The `v6-zk` checks after the lookup challenges, with `uChallengerTensor`

* `checkAfterChallengesZk_ufreeTensor`: the counterpart of
  `checkAfterChallengesTensorMultiArity_ufreeTensor` for `checkAfterChallengesZk`
  (for one active circuit): the challenges are the answers of the chain, and
  the executable checks and the opening-protocol verifier pass on the `v6-zk`
  claims.
* `nextMsgZk`: the raw messages of a `v6-zk` shard chain.
-/

namespace CertiFri.Exec.Stark

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Stark.Model CertiFri.Fri
  CertiFri.Oracle CertiFri.Oracle.MerkleRO CertiFri.PcsRbr OracleComp Polynomial
open CertiFri.Exec.Transcript (answer)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

section RunZk

omit [FieldOps EF] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem mem_claimValuesTM {claims : Array (CommitmentOpening EF D)}
    {c : CommitmentOpening EF D} {m : MatrixOpening EF} {po : PointOpening EF} {x : EF}
    (hc : c ∈ claims.toList) (hm : m ∈ c.matrices.toList) (hpo : po ∈ m.points.toList)
    (hx : x ∈ po.values.toList) : x ∈ (claimValues claims).toList := by
  simp only [claimValues, List.mem_flatMap]
  exact ⟨c, hc, m, hm, po, hpo, hx⟩

omit [FieldOps EF] [DecidableEq F] [DecidableEq EF] in
private theorem exists_value_matrixOpeningTM (k : ℕ) (ζ : EF) {rows : Array (Array EF)} {w : ℕ}
    (hw : 0 < w) (h : rowsOk rows 1 w = true) :
    ∃ po ∈ (matrixOpening k [ζ] rows).points.toList, ∃ x, x ∈ po.values.toList := by
  obtain ⟨rs⟩ := rows
  simp only [rowsOk, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨hsize, hall⟩ := h
  cases rs with
  | nil => cases hsize
  | cons r rs =>
    have hr : r.size = w := hall r (Array.mem_toList_iff.mp List.mem_cons_self)
    exact ⟨⟨ζ, r⟩, List.mem_cons_self, r[0]'(by omega), Array.getElem_mem_toList _⟩

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The `v6-zk` claims have a value: the randomizer is opened at `ζ`. -/
theorem claimValues_openingClaimsZk_ne_nil {zp : ZkParams} {InputProof CommitProof : Type}
    (sys : System F D) (proof : Proof F EF D InputProof CommitProof)
    (hshape : shapeOkZk zp sys proof = true) (hm : masked proof = false) (ζ : EF) :
    (claimValues (openingClaimsZk sys proof ζ)).toList ≠ [] := by
  obtain ⟨-, hrw, -, -, -, -, -, -, -, hrand, -⟩ := shapeOkZk_spec hshape
  rw [CertiFri.Exec.Zk.openingClaimsZk_unmasked sys proof ζ hm,
    CertiFri.Exec.Zk.claimValues_doubleDomains]
  obtain ⟨po, hpo, x, hx⟩ := exists_value_matrixOpeningTM (maxLogDegreeOf proof) ζ
    (w := zp.randomizerWidth) (by unfold zkRandomizerWidthMin at hrw; omega) hrand
  have hsz : 2 < (openingClaims sys proof ζ).size := by
    have : 3 ≤ (openingClaims sys proof ζ).size := by
      unfold openingClaims
      simp [Array.size_append]
    omega
  refine List.ne_nil_of_mem (mem_claimValuesTM
    (c := { (openingClaims sys proof ζ)[2] with
      matrices := (openingClaims sys proof ζ)[2].matrices.push (matrixOpening (maxLogDegreeOf proof)
        [ζ] (proof.quotientOpened.getD (activeIndices proof.active).length #[])) }) ?_ ?_ hpo hx)
  · refine Array.mem_toList_iff.mpr (Array.mem_of_getElem? (i := 2) ?_)
    rw [Array.getElem?_modify, ite_eq_left rfl, Array.getElem?_eq_getElem hsz]
    rfl
  · simp

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The checks after the lookup challenges for `checkAfterChallengesZk`.** -/
theorem checkAfterChallengesZk_ufreeTensor (M : StarkModel F EF K) (zp : ZkParams)
    (f : ∀ x : FSQuery (RawMsg F EF D) (UTensorChal K fslots slots width) (HashQuery K D),
      MerkleAnswer (RawMsg F EF D) (UTensorChal K fslots slots width) K D x)
    (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D) (sys : System F D)
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof)
    (hshape : shapeOkZk zp sys proof = true) (hmask : masked proof = false)
    {ms : ℕ → RawMsg F EF D}
    {s : UStateTensor F EF D} {cur : RawMsg F EF D} (β γ acc : EF)
    (hs : UAtTensor ms s 2 cur false 0 0)
    (h2 : ms 2 = cur ++ secondMessage proof) (h3 : ms 3 = [.digest proof.quotientCommit])
    (h4 : ms 4 = (claimValues (openingClaimsZk sys proof
      (Function.surjInv M.surj (answer f ms 3).field))).toList.map .ext)
    (hC : ∀ i < (scheduleOfShape sys.fri (claimShape (openingClaimsZk sys proof
        (Function.surjInv M.surj (answer f ms 3).field)))).length,
      ms (5 + i) = .digest (proof.openingProof.commitPhaseCommits.getD i default) ::
        (if sys.fri.commitPowBits = 0 then []
          else [.base (proof.openingProof.commitPowWitnesses.getD i 0)]))
    (hF : ms (5 + (scheduleOfShape sys.fri (claimShape (openingClaimsZk sys proof
        (Function.surjInv M.surj (answer f ms 3).field)))).length) =
      finalMessageMulti (scheduleOfShape sys.fri (claimShape (openingClaimsZk sys proof
          (Function.surjInv M.surj (answer f ms 3).field)))) proof.openingProof.finalPoly ++
        (if sys.fri.queryPowBits = 0 then [] else [.base proof.openingProof.queryPowWitness]))
    (h : checkAfterChallengesZk inputMmcs friMmcs
      (uChallengerTensor f M.toFieldModel) sys proof s β γ acc = true) :
    let ζ := Function.surjInv M.surj (answer f ms 3).field
    let sh := claimShape (openingClaimsZk sys proof ζ)
    let arities := scheduleOfShape sys.fri sh
    zetaOkZk sys proof ζ = true ∧
      constraintsOkZk sys proof β γ acc (Function.surjInv M.surj (answer f ms 2).field) ζ = true ∧
      widthsUniform (openingClaimsZk sys proof ζ) = true ∧
      Fri.shapeOkMultiArity arities sys.fri sh ((openingClaimsZk sys proof ζ).map (·.commitment))
        (claimPoints (openingClaimsZk sys proof ζ)) (claimValues (openingClaimsZk sys proof ζ))
        proof.openingProof = true ∧
      ∃ ch : TensorChallenges EF,
        ch = transcriptFromTensorMulti (uChallengerTensor f M.toFieldModel)
          (mainChallenges (uChallengerTensor f M.toFieldModel) s proof).state sys.fri sh arities
          (claimValues (openingClaimsZk sys proof ζ)) proof.openingProof ∧
        verifyWithTensorMulti inputMmcs friMmcs sys.fri sh arities
          ((openingClaimsZk sys proof ζ).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof ζ)) (claimValues (openingClaimsZk sys proof ζ))
          proof.openingProof ch = true ∧
        ch.schedule.colChallenges =
          ((List.range (tensorNumChallenges (maxWidth sh))).map fun k =>
            Function.surjInv M.surj ((answer f ms 4).fieldAt k)).toArray ∧
        ch.schedule.openChallenges =
          ((List.range (tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup sh))).map fun k =>
            Function.surjInv M.surj ((answer f ms 4).fieldAt
              (tensorNumChallenges (maxWidth sh) + k))).toArray ∧
        ch.schedule.colWeights = tensorWeights ch.schedule.colChallenges (maxWidth sh) ∧
        ch.schedule.openWeights = tensorWeights ch.schedule.openChallenges
          (maxOpeningsPerHeight sys.fri.logBlowup sh) ∧
        ch.betas = ((List.range arities.length).map fun i =>
          Function.surjInv M.surj (answer f ms (5 + i)).field).toArray ∧
        (ch.powOk = true →
          (sys.fri.commitPowBits ≠ 0 → ∀ i < arities.length,
            (answer f ms (5 + i)).bits 0 sys.fri.commitPowBits = 0) ∧
          (sys.fri.queryPowBits ≠ 0 →
            (answer f ms (5 + arities.length)).bits 0 sys.fri.queryPowBits = 0)) ∧
        ch.indices = ((List.range sys.fri.numQueries).map fun t =>
          (answer f ms (5 + arities.length)).bits
            (t + if sys.fri.queryPowBits = 0 then 0 else 1)
            (logMaxHeight sys.fri.logBlowup sh)).toArray := by
  have a2 : UAtTensor ms ((uChallengerTensor f M.toFieldModel).observeAll s (secondMessage proof))
      2 (ms 2) false 0 0 := by
    rw [h2]; exact hs.observeAll f M.toFieldModel _
  obtain ⟨hα, a2'⟩ := a2.sampleExt_zero f M.toFieldModel
  have a3 : UAtTensor ms ((uChallengerTensor f M.toFieldModel).observe
      ((uChallengerTensor f M.toFieldModel).sampleExt
        ((uChallengerTensor f M.toFieldModel).observeAll s (secondMessage proof))).2
      (.digest proof.quotientCommit)) 3 (ms 3) false 0 0 := by
    rw [h3]; exact a2'.observe_next f M.toFieldModel _
  obtain ⟨hζ, a3'⟩ := a3.sampleExt_zero f M.toFieldModel
  simp only [checkAfterChallengesZk, mainChallenges, Bool.and_eq_true] at h
  rw [hα, hζ] at h
  obtain ⟨⟨⟨hz, _htcap⟩, hv⟩, hc⟩ := h
  rw [verifyClaimsFromTensorMultiArity, Bool.and_eq_true] at hv
  obtain ⟨hu, hvf⟩ := hv
  rw [verifyFromTensorMultiArity, verifyFromTensorWithSchedule, Bool.and_eq_true] at hvf
  obtain ⟨hsh, hw⟩ := hvf
  have hne : (claimValues (openingClaimsZk sys proof
      (Function.surjInv M.surj (answer f ms 3).field))).toList.map
        (Observation.ext (F := F) (D := D)) ≠ [] := fun h0 =>
    claimValues_openingClaimsZk_ne_nil sys proof hshape hmask _
      (List.map_eq_nil_iff.mp h0)
  have a4 := a3'.observeAll_next f M.toFieldModel hne
  have a4' : UAtTensor ms _ 4 (ms 4) false 0 0 :=
    ⟨a4.round, a4.hist, a4.cur.trans h4.symm, a4.squeezed, a4.nfields, a4.nbits⟩
  have hfinal : proof.openingProof.finalPoly.size ≠ 0 := by
    have hsh' := hsh
    simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, beq_iff_eq] at hsh'
    rw [hsh'.1.1.2]
    exact (Nat.two_pow_pos _).ne'
  have hpos : 0 < tensorNumChallenges (maxWidth (claimShape (openingClaimsZk sys proof
      (Function.surjInv M.surj (answer f ms 3).field)))) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (claimShape (openingClaimsZk sys
        proof (Function.surjInv M.surj (answer f ms 3).field)))) := by
    rw [claimShape_openingClaimsZk sys proof hshape hmask, ← M.degree_eq]
    exact Nat.add_pos_left (pos_tensorNumChallenges_starkShapeZk sys M.extData.d
      (shapeOkZk_spec hshape).2.1 proof.active proof.logDegrees) _
  obtain ⟨tcol, topen, tcolW, topenW, tβ, tpow, tidx⟩ :=
    transcriptTailTensorMulti_ufreeTensor f M.toFieldModel sys.fri
      (claimShape (openingClaimsZk sys proof (Function.surjInv M.surj (answer f ms 3).field)))
      (scheduleOfShape sys.fri (claimShape (openingClaimsZk sys proof
        (Function.surjInv M.surj (answer f ms 3).field))))
      proof.openingProof 4 a4' hpos hC hF hfinal
  exact ⟨hz, hc, hu, hsh, _, rfl, hw, tcol, topen, tcolW, topenW, tβ, tpow, tidx⟩


end RunZk

/-! ## The chain of a `v6-zk` shard -/

section ChainZk

variable (M : StarkModel F EF K) (sys : System F D) (zp : ZkParams) {InputProof CommitProof : Type}
  (proof : Proof F EF D InputProof CommitProof) (m0 mid : RawMsg F EF D)

/-- Raw message of round `i` of a `v6-zk` shard chain. -/
noncomputable def nextMsgZk :
    (i : ℕ) → Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) i → RawMsg F EF D
  | 0, _ => m0
  | 1, t => [.ext (rep M (tLastField t))]
  | 2, t => .ext (rep M (tLastField t)) :: (mid ++ secondMessage proof)
  | 3, _ => [.digest proof.quotientCommit]
  | 4, t => (claimValues (openingClaimsZk sys proof (rep M (tLastField t)))).toList.map .ext
  | j + 5, _ => messagesMulti sys.fri
      (scheduleOfShape sys.fri
        (starkShapeZk sys M.extData.d zp.randomizerWidth proof.active proof.logDegrees))
      #[] #[] #[] proof.openingProof (j + 1)

end ChainZk

end CertiFri.Exec.Stark
