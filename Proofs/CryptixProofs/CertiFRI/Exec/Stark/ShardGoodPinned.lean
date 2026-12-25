import CryptixProofs.CertiFRI.Exec.Stark.StatePinned

/-!
# An accepted shard of the pinned batch verifier, in a good log

The executable side of the pinned batch verifier (`Cryptix/CertiFRI/Stark/Pinned.lean`) run against the
idealised challenger `uChallengerTensor`, and its link with the state function of
`Exec/Stark/StatePinned.lean`.

## The chain of a shard

`nextMsgPinned multiArity`: the messages of the rounds of a shard of the pinned batch verifier,
binary or with variable-arity folding. Round `0`:
the first message of the batch (its challenge is `z₀`); round `1`: the claimed values at `z₀`
(`β`); round `2`: `β` (`γ`); round `3`: `γ`, the position of the shard and the commitment to the
lookup traces with the lookup sums (`α`); round `4`: the commitment to the quotients (`ζ`);
round `5`: the values of the pinned opening claims, at `ζ`, its successor and `z₀`; then the
rounds of the opening protocol of the pinned shape (`pinnedTailMsg`), binary or variable-arity.

## Contents

* `verifyClaimsFromTensor_ufree`, `run_of_verifyClaimsFromTensor`: an accepted opening proof for
  any claims under `uChallengerTensor`, with the challenges read off the chain, and the run of
  the compiled verifier it gives. Shared by the shard of the pinned verifier and any other
  claims.
* `pinnedChallenges_ufree`, `mainChallenges_ufree`: the shared challenges `z₀`, `β`, `γ` and the
  challenges `α`, `ζ` of a shard.
* `shard_goodPinned_of_doomedL`: **an accepted shard whose logical chain is in the pinned state
  has, for every active circuit, a tuple of its Johnson ball that takes the claimed values at
  `z₀` and satisfies every constraint.**
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle OracleComp
  Polynomial
open Cryptix.CertiFRI.Exec.Transcript (answer)
open Cryptix.CertiFRI.PcsRbr (TensorChal ChalTensor GrindChal tensorOf betasOfTensor queriesOfTensor
  claimsOf wordsOf AcceptsTensor PowPasses ungrind)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## The chain of a shard of the pinned batch verifier -/

section Chain

variable (multiArity : Bool) (M : StarkModel F EF K) (sys : System F D)
  (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 pm mid : RawMsg F EF D)
  (pins : Array (Array EF))

/-- The messages of the opening protocol of the pinned shape `shape` after its first one (the
claimed values): those of the binary protocol (`messages`) or, with `multiArity`, of the
variable-arity protocol with the schedule of the shape (`messagesMulti`). -/
def pinnedTailMsg {InputProof CommitProof : Type} (params : FriParams) (shape : ClaimShape)
    (fp : FriProof F EF D InputProof CommitProof) (j : ℕ) : RawMsg F EF D :=
  bif multiArity then messagesMulti params (scheduleOfShape params shape) #[] #[] #[] fp j
  else messages params shape #[] #[] #[] fp j

/-- Raw message of round `i` of the chain of a shard of the pinned batch verifier, binary or,
with `multiArity`, variable-arity. -/
noncomputable def nextMsgPinned :
    (i : ℕ) → Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) i → RawMsg F EF D
  | 0, _ => m0
  | 1, _ => pm
  | 2, t => [.ext (rep M (tLastField t))]
  | 3, t => .ext (rep M (tLastField t)) :: (mid ++ secondMessage proof)
  | 4, _ => [.digest proof.quotientCommit]
  | 5, t => (claimValues (openingClaimsPinned sys proof (rep M (tLastField t))
      (rep M (tFieldAt (chalsOf t) 0)) pins)).toList.map .ext
  | j + 6, _ => pinnedTailMsg multiArity sys.fri
      (starkShapePinned sys M.extData.d proof.active proof.logDegrees) proof.openingProof (j + 1)

end Chain

/-! ## An accepted opening proof under the idealised challenger -/

section Pcs

variable (M : StarkModel F EF K)
  (f : ∀ x : FSQuery (RawMsg F EF D) (UTensorChal K fslots slots width) (HashQuery K D),
    MerkleAnswer (RawMsg F EF D) (UTensorChal K fslots slots width) K D x)

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **An accepted opening proof for any claims, under `uChallengerTensor`.** The challenger is
squeezed in round `j`; the claimed values are the message of round `j + 1`, the commitments of
the folding rounds and the final polynomial those of the rounds after it. Then the claims pass the
shape checks and the tensor checks for the challenges of the chain. -/
theorem verifyClaimsFromTensor_ufree (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (params : FriParams) (claims : Array (CommitmentOpening EF D))
    (proof : FriProof F EF D inputMmcs.MultiProof friMmcs.MultiProof)
    {ms : ℕ → RawMsg F EF D} {s : UStateTensor F EF D} {j nf nb : ℕ}
    (hs : UAtTensor ms s j (ms j) true nf nb)
    (hne : (claimValues claims).toList.map (Observation.ext (F := F) (D := D)) ≠ [])
    (hpos : 0 < tensorNumChallenges (maxWidth (claimShape claims)) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (hV : ms (j + 1) = (claimValues claims).toList.map .ext)
    (hC : ∀ i < numRounds params (claimShape claims),
      ms (j + 1 + 1 + i) = .digest (proof.commitPhaseCommits.getD i default) ::
        (if params.commitPowBits = 0 then [] else [.base (proof.commitPowWitnesses.getD i 0)]))
    (hF : ms (j + 1 + 1 + numRounds params (claimShape claims)) =
      finalMessage (numRounds params (claimShape claims)) proof.finalPoly ++
        (if params.queryPowBits = 0 then [] else [.base proof.queryPowWitness]))
    (h : verifyClaimsFromTensor inputMmcs friMmcs (uChallengerTensor f M.toFieldModel) s params
      claims proof = true) :
    let sh := claimShape claims
    widthsUniform claims = true ∧
      Fri.shapeOk params sh (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        proof = true ∧
      ∃ ch : TensorChallenges EF,
        ch = transcriptFromTensor (uChallengerTensor f M.toFieldModel) s params sh
          (claimValues claims) proof ∧
        verifyWithTensor inputMmcs friMmcs params sh (claims.map (·.commitment))
          (claimPoints claims) (claimValues claims) proof ch = true ∧
        ch.schedule.colChallenges =
          ((List.range (tensorNumChallenges (maxWidth sh))).map fun k =>
            Function.surjInv M.surj ((answer f ms (j + 1)).fieldAt k)).toArray ∧
        ch.schedule.openChallenges =
          ((List.range (tensorNumChallenges (maxOpeningsPerHeight params.logBlowup sh))).map
            fun k => Function.surjInv M.surj ((answer f ms (j + 1)).fieldAt
              (tensorNumChallenges (maxWidth sh) + k))).toArray ∧
        ch.schedule.colWeights = tensorWeights ch.schedule.colChallenges (maxWidth sh) ∧
        ch.schedule.openWeights = tensorWeights ch.schedule.openChallenges
          (maxOpeningsPerHeight params.logBlowup sh) ∧
        ch.betas = ((List.range (numRounds params sh)).map fun i =>
          Function.surjInv M.surj (answer f ms (j + 1 + 1 + i)).field).toArray ∧
        (ch.powOk = true →
          (params.commitPowBits ≠ 0 → ∀ i < numRounds params sh,
            (answer f ms (j + 1 + 1 + i)).bits 0 params.commitPowBits = 0) ∧
          (params.queryPowBits ≠ 0 →
            (answer f ms (j + 1 + 1 + numRounds params sh)).bits 0 params.queryPowBits = 0)) ∧
        ch.indices = ((List.range params.numQueries).map fun t =>
          (answer f ms (j + 1 + 1 + numRounds params sh)).bits
            (t + if params.queryPowBits = 0 then 0 else 1)
            (logMaxHeight params.logBlowup sh)).toArray := by
  rw [verifyClaimsFromTensor, Bool.and_eq_true] at h
  obtain ⟨hu, hvf⟩ := h
  rw [verifyFromTensor, Bool.and_eq_true] at hvf
  obtain ⟨hsh, hw⟩ := hvf
  have a4 := hs.observeAll_next f M.toFieldModel hne
  have a4' : UAtTensor ms _ (j + 1) (ms (j + 1)) false 0 0 :=
    ⟨a4.round, a4.hist, a4.cur.trans hV.symm, a4.squeezed, a4.nfields, a4.nbits⟩
  have hfinal : proof.finalPoly.size ≠ 0 := by
    have hsh' := hsh
    simp only [Fri.shapeOk, Bool.and_eq_true, beq_iff_eq] at hsh'
    rw [hsh'.1.1.2]
    exact (Nat.two_pow_pos _).ne'
  obtain ⟨tcol, topen, tcolW, topenW, tβ, tpow, tidx⟩ :=
    transcriptTailTensor_ufreeTensor f M.toFieldModel params (claimShape claims) proof (j + 1) a4'
      hpos hC hF hfinal
  exact ⟨hu, hsh, _, rfl, hw, tcol, topen, tcolW, topenW, tβ, tpow, tidx⟩

omit [DecidableEq F] [DecidableEq EF] in
/-- **The compiled run of an accepted opening proof** with Merkle paths, for any claims, under
`uChallengerTensor`: the first domain exists in the field, no column is shorter than the final
height, the compiled tensor verifier accepts with the challenges of the chain, and the
proof-of-work bits of the chain are zero. -/
theorem run_of_verifyClaimsFromTensor (params : FriParams) (claims : Array (CommitmentOpening EF D))
    (proof : FriProof F EF D (Array (List D)) (Array (List D))) {shape : ClaimShape}
    (hsh : claimShape claims = shape)
    {ms : ℕ → RawMsg F EF D} {s : UStateTensor F EF D} {j nf nb : ℕ}
    (hs : UAtTensor ms s j (ms j) true nf nb)
    (hne : (claimValues claims).toList.map (Observation.ext (F := F) (D := D)) ≠ [])
    (hpos : 0 < tensorNumChallenges (maxWidth (claimShape claims)) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (hV : ms (j + 1) = (claimValues claims).toList.map .ext)
    (hC : ∀ i < numRounds params (claimShape claims),
      ms (j + 1 + 1 + i) = .digest (proof.commitPhaseCommits.getD i default) ::
        (if params.commitPowBits = 0 then [] else [.base (proof.commitPowWitnesses.getD i 0)]))
    (hF : ms (j + 1 + 1 + numRounds params (claimShape claims)) =
      finalMessage (numRounds params (claimShape claims)) proof.finalPoly ++
        (if params.queryPowBits = 0 then [] else [.base proof.queryPowWitness]))
    (h : verifyClaimsFromTensor (merkleMmcs (inputHasher M.toFieldModel (hasherOf f)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf f))) (uChallengerTensor f M.toFieldModel) s
      params claims proof = true) :
    ∃ htwo : logMaxHeight params.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F),
      (∀ m ∈ shape.flatten, params.logFinalHeight ≤ m.logDegree + params.logBlowup) ∧
      ((modelParams M.toFieldModel params shape (M.wellFormed params shape htwo)).verifyWithTensor
        (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape) (tensorCoord params shape)
        (modelProof M.toFieldModel params shape proof)
        (fun i => view M.toFieldModel params shape (messages params shape
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof i))
        (tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)
          (answer f ms (j + 1)))
        (fun i => if i < numRounds params shape then (answer f ms (j + 1 + 1 + i)).field else 0)
        (fun k => (answer f ms (j + 1 + 1 + numRounds params shape)).bits
          (k.val + if params.queryPowBits = 0 then 0 else 1)
          (logMaxHeight params.logBlowup shape))).run f = true ∧
      (params.commitPowBits ≠ 0 → ∀ i < numRounds params shape,
        (answer f ms (j + 1 + 1 + i)).bits 0 params.commitPowBits = 0) ∧
      (params.queryPowBits ≠ 0 →
        (answer f ms (j + 1 + 1 + numRounds params shape)).bits 0 params.queryPowBits = 0) := by
  obtain ⟨-, hfs, ch, -, hw, hcol, hopen, hcolW, hopenW, hβ, hpow, hidx⟩ :=
    verifyClaimsFromTensor_ufree M f (merkleMmcs (inputHasher M.toFieldModel (hasherOf f)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf f))) params claims proof hs hne hpos hV hC hF h
  rw [hsh] at hfs hw hcol hopen hcolW hopenW hβ hpow hidx
  obtain ⟨htwo, hfinal⟩ : logMaxHeight params.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F) ∧
      ∀ m ∈ shape.flatten, params.logFinalHeight ≤ m.logDegree + params.logBlowup := by
    have h := hfs
    simp only [Fri.shapeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1.1.1.1.1.2, fun m hm => (h.1.1.1.1.1.1.1.1.1.1.1.2 m hm).2⟩
  have hcolSz : ch.schedule.colChallenges.size = tensorNumChallenges (maxWidth shape) := by
    rw [hcol, List.size_toArray, List.length_map, List.length_range]
  have hopenSz : ch.schedule.openChallenges.size =
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) := by
    rw [hopen, List.size_toArray, List.length_map, List.length_range]
  obtain ⟨hpowOk, hmc⟩ := modelChecksTensor_of_verifyWithTensor_exec M.toFieldModel params shape
    (M.wellFormed params shape htwo) f hfs hcolSz hopenSz hcolW hopenW hw
  refine ⟨htwo, hfinal, ?_, (hpow hpowOk).1, (hpow hpowOk).2⟩
  refine Eq.trans (congrArg (OracleComp.run f) ?_)
    (((modelParams M.toFieldModel params shape _).run_verifyWithTensor _ _ _ f _ _ _ _ _).trans hmc)
  congr 1
  · refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
    · dsimp only [tensorChalOfAns]
      rw [hcol, Transcript.getD_map_range, ite_eq_left b.isLt, Function.surjInv_eq M.surj]
    · dsimp only [tensorChalOfAns]
      rw [hopen, Transcript.getD_map_range, ite_eq_left b.isLt, Function.surjInv_eq M.surj]
  · funext i
    rw [hβ, Transcript.getD_map_range, apply_ite M.ext.toModel, M.ext.map_zero,
      Function.surjInv_eq M.surj]
  · funext k
    rw [hidx, Transcript.getD_map_range,
      ite_eq_left (show k.val < params.numQueries from k.isLt)]

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The shared challenges of the pinned batch verifier** under `uChallengerTensor`: `z₀` is the
challenge of round `0` (the first message), `β` that of round `1` (the claimed values, a non-empty
message), `γ` that of round `2` (`β`); after them the challenger is in round `3`, having absorbed
`γ`. -/
theorem pinnedChallenges_ufree (m0 pm : RawMsg F EF D) {ms : ℕ → RawMsg F EF D}
    (h0 : ms 0 = m0) (h1 : ms 1 = pm) (hpm : pm ≠ [])
    (h2 : ms 2 = [.ext (Function.surjInv M.surj (answer f ms 1).field)]) :
    let z := (uChallengerTensor f M.toFieldModel).sampleExt
      ((uChallengerTensor f M.toFieldModel).observeAll UStateTensor.init m0)
    let lc := lookupChallenges (uChallengerTensor f M.toFieldModel)
      ((uChallengerTensor f M.toFieldModel).observeAll z.2 pm)
    z.1 = Function.surjInv M.surj (answer f ms 0).field ∧
      lc.1 = Function.surjInv M.surj (answer f ms 1).field ∧
      lc.2.1 = Function.surjInv M.surj (answer f ms 2).field ∧
      UAtTensor ms lc.2.2 3 [.ext lc.2.1] false 0 0 := by
  intro z lc
  have a0 : UAtTensor ms ((uChallengerTensor f M.toFieldModel).observeAll UStateTensor.init m0)
      0 (ms 0) false 0 0 := by
    rw [h0]
    exact (UAtTensor.init (ms := ms)).observeAll f M.toFieldModel m0
  obtain ⟨hz, a0'⟩ := a0.sampleExt_zero f M.toFieldModel
  have a1 : UAtTensor ms ((uChallengerTensor f M.toFieldModel).observeAll z.2 pm) 1 (ms 1)
      false 0 0 := by
    rw [h1]
    exact a0'.observeAll_next f M.toFieldModel hpm
  obtain ⟨hβ, a1'⟩ := a1.sampleExt_zero f M.toFieldModel
  have a2 : UAtTensor ms ((uChallengerTensor f M.toFieldModel).observe
      ((uChallengerTensor f M.toFieldModel).sampleExt
        ((uChallengerTensor f M.toFieldModel).observeAll z.2 pm)).2 (.ext lc.1)) 2 (ms 2)
      false 0 0 := by
    rw [h2, ← hβ]
    exact a1'.observe_next f M.toFieldModel _
  obtain ⟨hγ, a2'⟩ := a2.sampleExt_zero f M.toFieldModel
  exact ⟨hz, hβ, hγ, a2'.observe_next f M.toFieldModel _⟩

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The challenges `α` and `ζ` of a shard** under `uChallengerTensor`: from round `r`, where the
second message of the proof is absorbed, `α` is the challenge of round `r` and `ζ` that of round
`r + 1` (the commitment to the quotients). -/
theorem mainChallenges_ufree {IP CP : Type} (proof : Proof F EF D IP CP) {ms : ℕ → RawMsg F EF D}
    {s : UStateTensor F EF D} {r : ℕ} {cur : RawMsg F EF D} (hs : UAtTensor ms s r cur false 0 0)
    (h2 : ms r = cur ++ secondMessage proof) (h3 : ms (r + 1) = [.digest proof.quotientCommit]) :
    (mainChallenges (uChallengerTensor f M.toFieldModel) s proof).alpha =
        Function.surjInv M.surj (answer f ms r).field ∧
      (mainChallenges (uChallengerTensor f M.toFieldModel) s proof).zeta =
        Function.surjInv M.surj (answer f ms (r + 1)).field ∧
      UAtTensor ms (mainChallenges (uChallengerTensor f M.toFieldModel) s proof).state (r + 1)
        (ms (r + 1)) true 1 0 := by
  have a2 : UAtTensor ms ((uChallengerTensor f M.toFieldModel).observeAll s (secondMessage proof))
      r (ms r) false 0 0 := by
    rw [h2]; exact hs.observeAll f M.toFieldModel _
  obtain ⟨hα, a2'⟩ := a2.sampleExt_zero f M.toFieldModel
  have a3 : UAtTensor ms ((uChallengerTensor f M.toFieldModel).observe
      ((uChallengerTensor f M.toFieldModel).sampleExt
        ((uChallengerTensor f M.toFieldModel).observeAll s (secondMessage proof))).2
      (.digest proof.quotientCommit)) (r + 1) (ms (r + 1)) false 0 0 := by
    rw [h3]; exact a2'.observe_next f M.toFieldModel _
  obtain ⟨hζ, a3'⟩ := a3.sampleExt_zero f M.toFieldModel
  exact ⟨hα, hζ, a3'⟩

end Pcs

/-! ## The pinned claims are not empty and draw a tensor challenge -/

section ClaimsPinned

omit [FieldOps EF] [Inhabited D] [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem mem_claimValuesP {claims : Array (CommitmentOpening EF D)}
    {c : CommitmentOpening EF D} {m : MatrixOpening EF} {po : PointOpening EF} {x : EF}
    (hc : c ∈ claims.toList) (hm : m ∈ c.matrices.toList) (hpo : po ∈ m.points.toList)
    (hx : x ∈ po.values.toList) : x ∈ (claimValues claims).toList := by
  simp only [claimValues, List.mem_flatMap]
  exact ⟨c, hc, m, hm, po, hpo, hx⟩

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq K]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem exists_value_matrixOpeningP [FieldOps EF] (k : ℕ) (ζ : EF)
    {rows : Array (Array EF)} {w : ℕ} (hw : 0 < w) (h : rowsOk rows 1 w = true) :
    ∃ po ∈ (matrixOpening k [ζ] rows).points.toList, ∃ x, x ∈ po.values.toList := by
  obtain ⟨rs⟩ := rows
  simp only [rowsOk, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨hsize, hall⟩ := h
  cases rs with
  | nil => cases hsize
  | cons r rs =>
    have hr : r.size = w := hall r (Array.mem_toList_iff.mp List.mem_cons_self)
    exact ⟨⟨ζ, r⟩, List.mem_cons_self, r[0]'(by omega), Array.getElem_mem_toList _⟩

omit [Inhabited D] [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- `claimValues_openingClaimsPinned_ne_nil`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem claimValues_openingClaimsPinned_ne_nilWith {qlog : Circuit F → ℕ}
    {IP CP : Type} (sys : System F D)
    (proof : Proof F EF D IP CP) (hshape : Stark.shapeOkWith qlog sys proof = true)
    (hd : 0 < ExtensionOps.degree (F := F) (EF := EF)) (ζ z0 : EF) (pins : Array (Array EF)) :
    (claimValues (openingClaimsPinned sys proof ζ z0 pins)).toList ≠ [] := by
  simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true] at hshape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hne⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hall⟩ := hshape
  cases hact : activeIndices proof.active with
  | nil => rw [hact] at hne; cases hne
  | cons ci rest =>
    have hp : (ci, 0) ∈ (activeIndices proof.active).zipIdx := by
      rw [hact, List.zipIdx_cons]; exact List.mem_cons_self
    obtain ⟨-, hq⟩ := hall (ci, 0) hp
    obtain ⟨po, hpo, x, hx⟩ := exists_value_matrixOpeningP (proof.logDegrees.getD 0 0) ζ
      (Nat.mul_pos (Nat.pos_of_isPowerOfTwo (Nat.isPowerOfTwo_nextPowerOfTwo _)) hd) hq
    refine List.ne_nil_of_mem (mem_claimValuesP
      (c := ⟨proof.quotientCommit, ((activeIndices proof.active).zipIdx.map fun p : ℕ × ℕ =>
        matrixOpening (proof.logDegrees.getD p.2 0) [ζ]
          (proof.quotientOpened.getD p.2 #[])).toArray⟩) ?_ ?_ hpo hx)
    · simp only [openingClaimsPinned, Array.toList_append]
      exact List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact List.mem_map.mpr ⟨(ci, 0), hp, rfl⟩

omit [Inhabited D] [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The pinned claims of a proof that passes the shape check have a value: the quotient of the
first active circuit is opened at `ζ` on one row of positive width. -/
theorem claimValues_openingClaimsPinned_ne_nil {IP CP : Type} (sys : System F D)
    (proof : Proof F EF D IP CP) (hshape : Stark.shapeOk sys proof = true)
    (hd : 0 < ExtensionOps.degree (F := F) (EF := EF)) (ζ z0 : EF) (pins : Array (Array EF)) :
    (claimValues (openingClaimsPinned sys proof ζ z0 pins)).toList ≠ [] :=
  claimValues_openingClaimsPinned_ne_nilWith (qlog := Stark.quotientLog) (sys := sys)
    (proof := proof) (hshape := hshape) (hd := hd) (ζ := ζ) (z0 := z0) (pins := pins)

omit [FieldOps EF] [ExtensionOps F EF] [TwoAdicOps F] [Field K] [Inhabited D] [DecidableEq K]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem le_foldr_max_of_memP {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

omit [FieldOps F] [FieldOps EF] [ExtensionOps F EF] [TwoAdicOps F] [Field K] [Inhabited D]
  [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- With an active circuit, the pinned shape draws at least one tensor challenge: the main trace
of the first active circuit is opened at three points of one height. -/
theorem pos_tensorChallenges_starkShapePinned (sys : System F D) (d : ℕ) {active : Array Bool}
    (hne : ¬ (activeIndices active).isEmpty) (logDegrees : Array ℕ) :
    0 < tensorNumChallenges (maxWidth (starkShapePinned sys d active logDegrees)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup
        (starkShapePinned sys d active logDegrees)) := by
  have h2 : 2 ≤ maxOpeningsPerHeight sys.fri.logBlowup (starkShapePinned sys d active logDegrees) := by
    cases hact : activeIndices active with
    | nil => rw [hact] at hne; exact absurd rfl hne
    | cons ci rest =>
      set shape := starkShapePinned sys d active logDegrees
      set k := logDegrees.getD 0 0
      set p : PointRef := ⟨0, 0, k + sys.fri.logBlowup, (sys.circuits.getD ci default).mainWidth⟩
      have hpr_prefix : ∃ tail, pointRefs sys.fri.logBlowup shape = p :: p :: tail := by
        have hshape_hd : shape =
            (⟨k, (sys.circuits.getD ci default).mainWidth, 3⟩ ::
              ((rest.zipIdx 1).map fun q =>
                ⟨logDegrees.getD q.2 0, (sys.circuits.getD q.1 default).mainWidth, 3⟩)) ::
            [traceShapes (ci :: rest) logDegrees
              (fun c => (sys.circuits.getD c default).stage2Width) 2,
             traceShapes (ci :: rest) logDegrees
               (fun c => (sys.circuits.getD c default).quotientDegree * d) 1] ++
            match sys.preprocessedCommit with
            | some _ => [fixedShapesPinned sys (ci :: rest) logDegrees]
            | none => [] := by
          dsimp only [shape, starkShapePinned, k]
          rw [hact]
          congr 1
        rw [pointRefs, hshape_hd]
        simp only [List.cons_append, List.zipIdx_cons, List.flatMap_cons, List.replicate,
          List.nil_append]
        exact ⟨_, rfl⟩
      obtain ⟨tail, hpr⟩ := hpr_prefix
      have hp_mem : p ∈ pointRefs sys.fri.logBlowup shape := by
        rw [hpr]; exact List.mem_cons_self
      have hflt_ge : 2 ≤ ((pointRefs sys.fri.logBlowup shape).filter
          fun q => q.logHeight == p.logHeight).length := by
        rw [hpr]
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
        omega
      have hmem_map : ((pointRefs sys.fri.logBlowup shape).filter
          fun q => q.logHeight == p.logHeight).length ∈
          (pointRefs sys.fri.logBlowup shape).map fun r =>
            ((pointRefs sys.fri.logBlowup shape).filter
              fun q => q.logHeight == r.logHeight).length :=
        List.mem_map.mpr ⟨p, hp_mem, rfl⟩
      exact hflt_ge.trans (le_foldr_max_of_memP hmem_map)
  have h1 : 1 ≤ tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup
      (starkShapePinned sys d active logDegrees)) :=
    le_trans (by decide : 1 ≤ tensorNumChallenges 2) (tensorNumChallenges_mono h2)
  omega

end ClaimsPinned

/-! ## The opening protocol of a pinned chain -/

section OpeningPinned

variable {M : StarkModel F EF K} {sys : System F D} {msgs : List (IMsg F EF D K)}
  {chals : List (UTensorAns K fslots slots width)} {v : ShardView F EF D K} {z0 : EF}

omit [DecidableEq F] [DecidableEq EF] in
theorem ungrind_pcsTP (hs : SupportedP M sys v) (j : ℕ) :
    ungrind (pcsTP msgs chals z0 hs j) =
      mkTT (pcsMsgP msgs z0 hs) (fun i =>
        (pcsChalTensor hs.params (maxWidth (v.pshape M sys))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys))
          (powBits sys.fri (v.pshape M sys)) i (tAnsAt chals (4 + i))).2) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pcsTP, PcsRbr.ungrind_snoc, ih, mkTT]

omit [DecidableEq F] [DecidableEq EF] in
theorem powPasses_pcsTP (hs : SupportedP M sys v) (j : ℕ) :
    PowPasses (pcsTP msgs chals z0 hs j) ↔
      ∀ i < j, (tAnsAt chals (4 + i)).bits 0 (powBits sys.fri (v.pshape M sys) i) = 0 := by
  induction j with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => trivial⟩
  | succ j ih =>
    rw [pcsTP, PcsRbr.powPasses_snoc, ih]
    constructor
    · rintro ⟨h, hj⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h i hi
      · exact hj
    · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h j (Nat.lt_succ_self j)⟩

omit [DecidableEq F] [DecidableEq EF] in
/-- The opening protocol of a pinned chain accepts when the compiled tensor verifier, run on the
messages and challenges of the chain, accepts in a log without collision whose committed rows are
those the chain reads. -/
theorem accepts_pcsTP (hs : SupportedP M sys v) {Mq : Type} {Cq : ℕ → Type}
    [DecidableEq (FSQuery Mq Cq (HashQuery K D))]
    {pf : Compiled.Proof K D hs.params.batches hs.params.queries}
    {l' l₁ : Log (MerkleAnswer Mq Cq K D)} (pm : ℕ → RawMsg F EF D)
    (ans : ℕ → UTensorAns K fslots slots width)
    (hans : ∀ j < 4 + (hs.params.rounds + 2), tAnsAt chals j = ans j)
    (hmin : ∀ j, pm (min j (hs.params.rounds + 1)) = pm j)
    (h0 : pm 0 = firstMessage (v.commitments sys)
      (shapePointsP (F := F) (v.pshape M sys) (rep M v.ζ) z0) (valuesOf msgs))
    (hraw : ∀ k ≤ hs.params.rounds, rawAt msgs (4 + (k + 1)) = pm (k + 1))
    (hrun : Outcome (hs.params.verifyWithTensor (M' := Mq) (C := Cq)
      (maxWidth (v.pshape M sys)) (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys))
      (pinTensorCoord M sys hs) pf
      (fun j => view M.toFieldModel sys.fri (v.pshape M sys) (pm j))
      (tensorChalOfAns (maxWidth (v.pshape M sys))
        (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys)) (ans 4))
      (fun i => if i < hs.params.rounds then (ans (5 + i)).field else 0)
      (fun k => (ans (5 + hs.params.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) hs.params.n)) l' true l₁)
    (hl : ¬ LogCollision hashObs l₁)
    (hc : ∀ (b : Fin hs.params.batches) (k : Fin hs.params.queries) (mi : ℕ) (d : Dimensions),
      (hs.params.dims b)[mi]? = some d →
      M.baseRows (comOf sys v msgs)
          ((view M.toFieldModel sys.fri (v.pshape M sys) (pm 0)).inputRoots b) (hs.params.dims b)
          mi
          ((ans (5 + hs.params.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) hs.params.n >>>
              (hs.params.n - d.logHeight)) =
        committedRow l₁ ((view M.toFieldModel sys.fri (v.pshape M sys) (pm 0)).inputRoots b)
          (hs.params.dims b) mi
          ((ans (5 + hs.params.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) hs.params.n >>>
              (hs.params.n - d.logHeight)))
    (hw : ∀ k < hs.params.rounds,
      comAt msgs (4 + (k + 1))
          (view M.toFieldModel sys.fri (v.pshape M sys) (pm (k + 1))).commitRoot =
        committedRow l₁ (view M.toFieldModel sys.fri (v.pshape M sys) (pm (k + 1))).commitRoot) :
    AcceptsTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs)
      (ungrind (pcsTP msgs chals z0 hs (hs.params.rounds + 2))) := by
  let W := maxWidth (v.pshape M sys)
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys)
  have hr : tensorOf (mkTT pm (fun i =>
      (pcsChalTensor hs.params W Mopen (powBits sys.fri (v.pshape M sys)) i
        (tAnsAt chals (4 + i))).2)
      (hs.params.rounds + 2)) = tensorChalOfAns W Mopen (ans 4) := by
    rw [tensorOf_mkTT, tensor_pcsChalTensor _ _ _ _ _ _ rfl, hans (4 + 0) (by omega)]
    rfl
  have hβ : betasOfTensor (mkTT pm (fun i =>
      (pcsChalTensor hs.params W Mopen (powBits sys.fri (v.pshape M sys)) i
        (tAnsAt chals (4 + i))).2)
      (hs.params.rounds + 2)) =
      fun i => if i < hs.params.rounds then (ans (5 + i)).field else 0 := by
    funext i
    rw [betasOfTensor_mkTT]
    rcases Nat.lt_trichotomy i hs.params.rounds with hi | rfl | hi
    · rw [ite_eq_left (by omega), ite_eq_left hi,
        field_pcsChalTensor _ _ _ _ _ _ (Nat.succ_ne_zero _) (Nat.succ_le_of_lt hi),
        hans (4 + (i + 1)) (by omega), show 4 + (i + 1) = 5 + i by omega]
    · rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _),
        field_pcsChalTensor_of_not_le _ _ _ _ _ _ (Nat.not_succ_le_self _)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hq : (fun k => hs.params.indexOf (queriesOfTensor (mkTT pm (fun i =>
      (pcsChalTensor hs.params W Mopen (powBits sys.fri (v.pshape M sys)) i
        (tAnsAt chals (4 + i))).2)
      (hs.params.rounds + 2)) k)) =
      fun k => (ans (5 + hs.params.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) hs.params.n := by
    funext k
    rw [queriesOfTensor_mkTT, indexOf_points_pcsChalTensor _ _ _ _ _ _ (Nat.not_succ_le_self _),
      show powBits sys.fri (v.pshape M sys) (hs.params.rounds + 1) = sys.fri.queryPowBits from
        powBits_last sys.fri (v.pshape M sys),
      hans (4 + (hs.params.rounds + 1)) (by omega),
      show 4 + (hs.params.rounds + 1) = 5 + hs.params.rounds by omega]
  have hmsg : (fun j => view M.toFieldModel sys.fri (v.pshape M sys) (Compiled.msgAt (mkTT pm
      (fun i => (pcsChalTensor hs.params W Mopen (powBits sys.fri (v.pshape M sys)) i
        (tAnsAt chals (4 + i))).2)
      (hs.params.rounds + 2)) j)) =
      fun j => view M.toFieldModel sys.fri (v.pshape M sys) (pm j) := by
    funext j
    rw [msgAt_mkTT, hmin]
  have hacc := hs.params.acceptsTensor_of_outcome_verifyWithTensor_view_com
    (W := W) (M := Mopen) (coord := pinTensorCoord M sys hs) (pf := pf) (l := l') (l' := l₁)
    (view M.toFieldModel sys.fri (v.pshape M sys))
    (mkTT pm (fun i =>
      (pcsChalTensor hs.params W Mopen (powBits sys.fri (v.pshape M sys)) i
        (tAnsAt chals (4 + i))).2)
      (hs.params.rounds + 2))
    (by rw [hmsg, hr, hβ, hq]; exact hrun) hl (M.baseRows (comOf sys v msgs))
    (fun b k mi d hd => by
      rw [congrFun hq k, msgAt_mkTT, Nat.zero_min]
      exact hc b k mi d hd)
  rw [mapIdx_mkTT] at hacc
  rw [ungrind_pcsTP]
  refine acceptsTensor_mkTT_congr ?_ (fun k hk => ?_) hacc
  · show (hs.params.read 0 (view M.toFieldModel sys.fri (v.pshape M sys) (firstMessage
      (v.commitments sys) (shapePointsP (F := F) (v.pshape M sys) (rep M v.ζ) z0)
        (valuesOf msgs)))
      (M.baseRows (comOf sys v msgs))).claims = _
    rw [← h0]; rfl
  · show (hs.params.read (k + 1) (view M.toFieldModel sys.fri (v.pshape M sys)
      (rawAt msgs (4 + (k + 1)))) (comAt msgs (4 + (k + 1)))).word =
      (hs.params.read (k + 1) (view M.toFieldModel sys.fri (v.pshape M sys) (pm (k + 1)))
        (committedRow l₁)).word
    rw [hraw k (Nat.le_of_lt_succ hk)]
    rcases Nat.lt_or_ge k hs.params.rounds with hlt | hge
    · exact ((hs.params.read_word_of_lt hlt _ _).trans
        (congrArg (fun c => hs.params.commitWord k (c (hs.params.commitDims k) 0))
          (hw k hlt))).trans (hs.params.read_word_of_lt hlt _ _).symm
    · obtain rfl : k = hs.params.rounds := by omega
      exact (hs.params.read_word_last _ _).trans (hs.params.read_word_last _ _).symm

end OpeningPinned

/-! ## The deterministic shard theorem under pinning -/

section ShardPinned

variable {InputProof CommitProof : Type}

/-- A proof with its opening proof forgotten. -/
def forgetProofsP (proof : Proof F EF D InputProof CommitProof) : Proof F EF D Unit Unit where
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

omit [DecidableEq F] [DecidableEq EF] [Inhabited D] [DecidableEq D] in
/-- `ConstraintFailJW` reads the commitments to the main, fixed and lookup traces only. -/
theorem constraintFailJW_congr {M : StarkModel F EF K} {sys : System F D}
    {ok : ℕ × ℕ → (ℕ → K[X]) → Prop} {θ : ℝ}
    {com com' : Compiled.Committed K D} {active : Array Bool} {logDegrees : Array ℕ}
    {stage1 stage2 quot quot' : D} {β γ acc0 : K} {accs : Array K}
    (h1 : com stage1 = com' stage1) (h2 : com stage2 = com' stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    ConstraintFailJW M sys ok θ com active logDegrees stage1 stage2 quot β γ acc0 accs ↔
      ConstraintFailJW M sys ok θ com' active logDegrees stage1 stage2 quot' β γ acc0 accs := by
  unfold ConstraintFailJW
  exact exists_congr fun p => and_congr_right fun _ => forall_congr' fun w =>
    imp_congr_left (inBall_quot_congr h1 h2 h3)

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem inputRoots_mem_commitmentsP (M : StarkModel F EF K) {sys : System F D}
    (v : ShardView F EF D K) (points values : Array EF) (b : Fin (v.pshape M sys).length) :
    (view M.toFieldModel sys.fri (v.pshape M sys)
      (firstMessage (F := F) (v.commitments sys) points values)).inputRoots b ∈
        (v.commitments sys).toList := by
  have hsize : (v.commitments sys).toList.length = (v.pshape M sys).length := by
    unfold ShardView.commitments ShardView.pshape starkShapePinned
    cases sys.preprocessedCommit <;> rfl
  show (digestsIn (firstMessage (F := F) (v.commitments sys) points values)).getD b.val default ∈ _
  rw [Checks.digestsIn_firstMessage, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hsize]; exact b.isLt), Option.getD_some]
  exact List.getElem_mem _

omit [DecidableEq F] [DecidableEq EF] in
/-- `shard_goodPinned_of_doomedL`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem shard_goodPinned_of_doomedLWith {qlog : Circuit F → ℕ}
    (M : StarkModel F EF K) (sys : System F D)
    (V : Variant F EF D) (θ : ℝ) (B : Bounds) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {Mq : Type} {Cq : ℕ → Type} [DecidableEq (FSQuery Mq Cq (HashQuery K D))]
    {l_h l_h' l_h₁ : Log (MerkleAnswer Mq Cq K D)}
    (hl₁ : l_h₁ <+: l_h) (hcol : ¬ LogCollision hashObs l_h)
    {fFS : ∀ x, STAns F EF D K fslots slots width x}
    {f_h : ∀ x : FSQuery Mq Cq (HashQuery K D), MerkleAnswer Mq Cq K D x}
    (hf_h : ∀ x y, l_h₁.dlookup x = some y → f_h x = y)
    (hhash_eq : hasherOf f_h = hasherOf fFS)
    (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {ms : ℕ → RawMsg F EF D} {claims : Array (Array F)}
    (hhdr : pre.headers[V.shard (ms 3)]? =
      some ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩)
    {y : RawMsg F EF D} {pins : Array (Array EF)}
    (hy : (pinsOf sys pre y).getD (V.shard (ms 3)) #[] = pins)
    (hpins : shardPinsOk sys proof.active pins = true)
    {shape : ClaimShape}
    (hsh : shape = starkShapePinned sys M.extData.d proof.active proof.logDegrees)
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    {R : ℕ} (hR : R = numRounds sys.fri shape)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : msgs.length = 4 + (R + 2))
    (hraw0 : rawAt msgs 0 = ms 0)
    (hraw : ∀ j, j + 1 < msgs.length → rawAt msgs (j + 1) = ms (j + 2))
    (hans : ∀ j < msgs.length, tAnsAt chals j = answer fFS ms (j + 1))
    {z0 : EF} (hdl : sdoomedPinShardLWith qlog M sys (pinPcsBin M sys θ) V θ B z0 y msgs chals)
    (hc0 : ∀ root, root = proof.stage1Commit ∨ sys.preprocessedCommit = some root →
      comAt msgs 0 root = committedRow l_h root)
    (hc2 : comAt msgs 2 proof.stage2Commit = committedRow l_h proof.stage2Commit)
    (hc3 : comAt msgs 3 proof.quotientCommit = committedRow l_h proof.quotientCommit)
    (hcK : ∀ k < R,
      comAt msgs (4 + (k + 1)) (proof.openingProof.commitPhaseCommits.getD k default) =
        committedRow l_h₁ (proof.openingProof.commitPhaseCommits.getD k default))
    (hshape : Stark.shapeOkWith qlog sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    {ζ : EF}
    (hβ : β = Function.surjInv M.surj (answer fFS ms 1).field)
    (hγ : γ = Function.surjInv M.surj (answer fFS ms 2).field)
    (hζ : ζ = Function.surjInv M.surj (answer fFS ms 4).field) (h0 : ms 0 = m0)
    (h3 : ms 3 = .ext γ :: (mid ++ secondMessage proof))
    (h4 : ms 4 = [.digest proof.quotientCommit])
    (h5 : ms 5 = (claimValues (openingClaimsPinned sys proof ζ z0 pins)).toList.map .ext)
    (h6 : ∀ j, ms (6 + j) = messages sys.fri shape #[] #[] #[] proof.openingProof (j + 1))
    (hs : UAtTensor ms s 3 (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ claims).2)
    (hcheck : checkAfterChallengesPinned false
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))) (uChallengerTensor fFS M.toFieldModel)
      sys proof s β γ acc z0 pins = true)
    {b : Bool}
    {rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)}
    {bF : ℕ → K} {idx : Fin sys.fri.numQueries → ℕ}
    (hrT : rT = tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
      (answer fFS ms 5))
    (hbF : ∀ i, bF i = if i < R then (answer fFS ms (6 + i)).field else 0)
    (hidx : ∀ k, idx k = (answer fFS ms (6 + R)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (logMaxHeight sys.fri.logBlowup shape))
    (hrun : Outcome ((modelParams M.toFieldModel sys.fri shape
        (M.wellFormed sys.fri shape htwo)).verifyWithTensor (M' := Mq) (C := Cq)
      (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape) (tensorCoord sys.fri shape)
      (modelProof M.toFieldModel sys.fri shape proof.openingProof)
      (fun j => view M.toFieldModel sys.fri shape (messages sys.fri shape
        ((openingClaimsPinned sys proof ζ z0 pins).map (·.commitment))
        (claimPoints (openingClaimsPinned sys proof ζ z0 pins))
        (claimValues (openingClaimsPinned sys proof ζ z0 pins)) proof.openingProof j))
      rT bF idx) l_h' b l_h₁) :
    ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ
        (M.baseRows (committedRow l_h)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) := by
  have hfield : ∀ j < msgs.length, tFieldAt chals j = (answer fFS ms (j + 1)).field :=
    fun j hj => congrArg UTensorAns.field (hans j hj)
  have hβ' : β = rep M (tFieldAt chals 0) := by rw [hβ, hfield 0 (by omega)]; rfl
  have hγ' : γ = rep M (tFieldAt chals 1) := by rw [hγ, hfield 1 (by omega)]; rfl
  have hζ' : ζ = rep M (tFieldAt chals 3) := by rw [hζ, hfield 3 (by omega)]; rfl
  have hα : rep M (tFieldAt chals 2) = Function.surjInv M.surj (answer fFS ms 3).field := by
    rw [hfield 2 (by omega)]; rfl
  -- The checks of the shard.
  have hcheck' := hcheck
  simp only [checkAfterChallengesPinned, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte]
    at hcheck'
  obtain ⟨⟨⟨⟨hz, hpp⟩, htcap⟩, hv⟩, hc⟩ := hcheck'
  obtain ⟨hαs, hζs, a4⟩ := mainChallenges_ufree
    (IP := (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS))).MultiProof)
    (CP := (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))).MultiProof) M fFS proof hs
    (by rw [h3]; rfl) h4
  rw [hζs, ← hζ] at hz htcap hv
  rw [hαs, hζs, ← hζ] at hc
  have hshP : claimShape (openingClaimsPinned sys proof ζ z0 pins) = shape := by
    rw [(claimShape_openingClaimsPinnedWith (qlog := qlog)) sys proof hshape hfixed ζ z0 pins hpins, ← M.degree_eq, hsh]
  have hshP' : claimShape (openingClaimsPinned
      (InputProof := (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS))).MultiProof)
      (CommitProof := (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))).MultiProof)
      sys proof ζ z0 pins) = shape := hshP
  have hact_ne : ¬ (activeIndices proof.active).isEmpty := by
    have h := hshape
    simp only [Stark.shapeOkWith, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  have hne := claimValues_openingClaimsPinned_ne_nilWith (qlog := qlog) sys proof hshape
    (M.degree_eq ▸ M.extData.d_pos) ζ z0 pins
  have hpos : 0 < tensorNumChallenges (maxWidth (claimShape (openingClaimsPinned sys proof ζ z0
      pins))) + tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup
        (claimShape (openingClaimsPinned sys proof ζ z0 pins))) := by
    rw [hshP, hsh]
    exact pos_tensorChallenges_starkShapePinned sys M.extData.d hact_ne proof.logDegrees
  obtain ⟨_, hfinal, hrunf, hpowC, hpowQ⟩ := run_of_verifyClaimsFromTensor M fFS sys.fri _
    proof.openingProof hshP' a4 (fun h => hne (List.map_eq_nil_iff.mp h)) hpos h5
    (fun i hi => by
      rw [hshP'] at hi
      rw [show 3 + 1 + 1 + 1 + i = 6 + i by omega, h6 i, messages_succ_of_ltT _ _ _ _ _ _ hi])
    (by
      rw [hshP', show 3 + 1 + 1 + 1 + numRounds sys.fri shape = 6 + numRounds sys.fri shape by omega,
        h6, messages_of_gtT _ _ _ _ _ _ (Nat.lt_succ_self _)])
    hv
  rw [show (3 : ℕ) + 1 + 1 + 1 = 6 from rfl] at hrunf hpowC hpowQ
  subst hsh hR hrT hacc
  obtain rfl : bF = _ := funext hbF
  obtain rfl : idx = _ := funext hidx
  have hrunf_h := ((modelParams M.toFieldModel sys.fri _
      (M.wellFormed sys.fri _ htwo)).run_verifyWithTensor _ _ _ f_h _ _ _ _ _).symm.trans
    (hrun.run_eq hf_h)
  rw [hhash_eq] at hrunf_h
  have hrunf' := ((modelParams M.toFieldModel sys.fri _
      (M.wellFormed sys.fri _ htwo)).run_verifyWithTensor _ _ _ fFS _ _ _ _ _).symm.trans
    hrunf
  obtain rfl : b = true := hrunf_h.symm.trans hrunf'
  -- The view of the shard and its support.
  have hheight : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d proof.active proof.logDegrees) ≤
        sys.maxLogDegree + sys.fri.logBlowup := by
    rw [logMaxHeight_starkShapePinned]
    exact logMaxHeight_starkShape_leWith (qlog := qlog) hheightOk hshape M.extData.d
  have hactive : proof.active.size = sys.circuits.size := by
    have h := hshape
    simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.1.2
  have hcap : tensorNumChallenges
        (maxWidth (starkShapePinned sys M.extData.d proof.active proof.logDegrees)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup
        (starkShapePinned sys M.extData.d proof.active proof.logDegrees)) ≤
      defaultTensorChallengeCap := by
    rw [hshP'] at htcap
    simp only [tensorCapOk, Bool.and_eq_true, decide_eq_true_eq] at htcap
    exact htcap.2
  set v := tViewOf M msgs chals ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩
    with hv_def
  have hsp : SupportedP M sys v := ⟨htwo, hfinal, hactive, hheight, hcap⟩
  have hRr : hsp.params.rounds =
      numRounds sys.fri (starkShapePinned sys M.extData.d proof.active proof.logDegrees) := rfl
  have hlen' : msgs.length = 4 + (hsp.params.rounds + 2) := hlen
  have hr2 : rawAt msgs 2 = ms 3 := hraw 1 (by omega)
  have hv2 : proof.stage2Commit = (digestsIn (rawAt msgs 2)).getD 0 default := by
    rw [hr2, h3, digestsIn_secondT _ hmid proof]; rfl
  have hv3 : proof.quotientCommit = (digestsIn (rawAt msgs 3)).getD 0 default := by
    rw [hraw 2 (by omega), h4]; rfl
  have hva : proof.intermediateAccumulators = ((extsOf (rawAt msgs 2)).drop 1).toArray := by
    rw [hr2, h3, extsOf_secondT _ hmid proof]; rfl
  have hvals : valuesOf msgs =
      claimValues (openingClaimsPinned sys proof (rep M (tFieldAt chals 3)) z0 pins) := by
    rw [valuesOf, hraw 3 (by omega), h5, extsOf_map_extT, ← hζ']
  have hc2' : comAt msgs 2 ((digestsIn (rawAt msgs 2)).getD 0 default) =
      committedRow l_h ((digestsIn (rawAt msgs 2)).getD 0 default) := by
    rw [← hv2]; exact hc2
  have hc3' : comAt msgs 3 ((digestsIn (rawAt msgs 3)).getD 0 default) =
      committedRow l_h ((digestsIn (rawAt msgs 3)).getD 0 default) := by
    rw [← hv3]; exact hc3
  have hcomOf : ∀ root, (root = proof.stage1Commit ∨ root = v.stage2 ∨ root = v.quot ∨
      sys.preprocessedCommit = some root) → comOf sys v msgs root = committedRow l_h root :=
    fun root h => comOf_eqT hc0 hc2' hc3' h
  obtain ⟨pm, hpm⟩ : ∃ pm : ℕ → RawMsg F EF D, pm = messages sys.fri
      (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
      ((openingClaimsPinned sys proof (rep M (tFieldAt chals 3)) z0 pins).map (·.commitment))
      (claimPoints (openingClaimsPinned sys proof (rep M (tFieldAt chals 3)) z0 pins))
      (claimValues (openingClaimsPinned sys proof (rep M (tFieldAt chals 3)) z0 pins))
      proof.openingProof :=
    ⟨_, rfl⟩
  rw [hζ'] at hrun
  rw [← hpm] at hrun
  have hpm0 : pm 0 = firstMessage (v.commitments sys)
      (shapePointsP (F := F) (v.pshape M sys) (rep M v.ζ) z0) (valuesOf msgs) := by
    rw [hpm]
    refine (ite_eq_left rfl).trans ?_
    rw [commitments_openingClaimsPinned,
      claimPoints_openingClaimsPinnedWith (qlog := qlog) sys proof hshape hfixed _ _ pins hpins, ← M.degree_eq,
      ← hvals, hv2, hv3]
    rfl
  have hpmraw : ∀ k ≤ hsp.params.rounds, rawAt msgs (4 + (k + 1)) = pm (k + 1) := fun k hk => by
    rw [show 4 + (k + 1) = (4 + k) + 1 by omega, hraw _ (by omega),
      show 4 + k + 2 = 6 + k by omega, h6 k, hpm]
    exact messages_succ_congrT _ _ _ _ _ _ _ _ _ _
  have hpmmin : ∀ j, pm (min j (hsp.params.rounds + 1)) = pm j := fun j => by
    rw [hpm]; exact messages_minT _ _ _ _ _ _ j
  have hacc := accepts_pcsTP hsp pm (fun j => answer fFS ms (j + 1))
    (fun j hj => hans j (by omega)) hpmmin hpm0 hpmraw
    (by
      have hR6 : ∀ i, answer fFS ms (5 + i + 1) = answer fFS ms (6 + i) := fun i => by
        rw [show 5 + i + 1 = 6 + i by omega]
      simp only [hR6]
      exact hrun)
    (fun h => hcol (h.of_prefix hl₁))
    (fun b k mi d hd => by
      have hopen := (hsp.params.outcome_verifyWithTensor hrun).1 b k
      rw [hpm0] at hopen ⊢
      have h := baseRows_of_opensT M hl₁ hcol
        (hcomOf _ (mem_commitmentsT (inputRoots_mem_commitmentsP M _ _ _ b))) hopen hd
      have hle := Merkle.le_maxLogHeight
        (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hd))
      have hH := hsp.params.height_le b
      rw [← Nat.shiftRight_add, show hsp.params.n -
          Merkle.maxLogHeight (hsp.params.dims b).toList +
        (Merkle.maxLogHeight (hsp.params.dims b).toList - d.logHeight) =
          hsp.params.n - d.logHeight by omega] at h
      rw [show 6 + numRounds sys.fri (starkShapePinned sys M.extData.d proof.active
        proof.logDegrees) = 5 + hsp.params.rounds + 1 by omega]
        at h
      exact h)
    (fun k hk => by
      have hk' : k < numRounds sys.fri
          (starkShapePinned sys M.extData.d proof.active proof.logDegrees) := hk
      have hroot : (view M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
            (pm (k + 1))).commitRoot =
          proof.openingProof.commitPhaseCommits.getD k default := by
        rw [hpm, messages_succ_of_ltT _ _ _ _ _ _ hk']
        rfl
      show comAt msgs (4 + (k + 1)) (view M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
          (pm (k + 1))).commitRoot =
        committedRow l_h₁ (view M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d proof.active proof.logDegrees) (pm (k + 1))).commitRoot
      rw [hroot]
      exact hcK k hk')
  have hpow : PowPasses (pcsTP msgs chals z0 hsp (hsp.params.rounds + 2)) := by
    refine (powPasses_pcsTP hsp _).mpr fun i hi => ?_
    rw [hans (4 + i) (by omega)]
    rcases i with _ | i
    · exact tBits_eq_zero _ _ (powBits_zero sys.fri _)
    · rcases Nat.lt_or_ge i hsp.params.rounds with hlt | hge
      · refine (congrArg (UTensorAns.bits _ 0) (powBits_succ_of_lt sys.fri _ hlt)).trans ?_
        by_cases hb : sys.fri.commitPowBits = 0
        · exact tBits_eq_zero _ _ hb
        · have h := hpowC hb i hlt
          rwa [show 6 + i = 4 + (i + 1) + 1 by omega] at h
      · obtain rfl : i = hsp.params.rounds := by omega
        refine (congrArg (UTensorAns.bits _ 0) (powBits_last sys.fri _)).trans ?_
        by_cases hb : sys.fri.queryPowBits = 0
        · exact tBits_eq_zero _ _ hb
        · have h := hpowQ hb
          rwa [show 6 + numRounds sys.fri (starkShapePinned sys M.extData.d proof.active
            proof.logDegrees) = 4 + (hsp.params.rounds + 1) + 1 by omega] at h
  have hdec' : V.dec0 (rawAt msgs 0) = some pre := by rw [hraw0, h0]; exact hdec
  have hhdr' : pre.headers[V.shard (rawAt msgs 2)]? = some v.hdr := by rw [hr2]; exact hhdr
  have hpinsv : (pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[] = pins := by rw [hr2]; exact hy
  have hc' : constraintsOk sys proof (rep M v.β) (rep M v.γ) v.acc0 (rep M v.α) (rep M v.ζ) =
      true := by
    show constraintsOk sys proof (rep M (tFieldAt chals 0)) (rep M (tFieldAt chals 1))
      (claimsAccumulator (rep M (tFieldAt chals 0)) (rep M (tFieldAt chals 1)) claims).2
      (rep M (tFieldAt chals 2)) (rep M (tFieldAt chals 3)) = true
    rw [← hζ', hα, ← hβ', ← hγ']; exact hc
  have hz' : zetaOk proof (rep M v.ζ) = true := by
    show zetaOk proof (rep M (tFieldAt chals 3)) = true
    rw [← hζ']; exact hz
  have hgl := good_of_sdoomedPinShardLWith (qlog := qlog) hfixed hθρ hθ1 hdl hdec' hpre hhdr' hsp hlen'
    (by
      rw [hpinsv, hvals]
      exact ⟨forgetProofsP proof, rfl, rfl, hv2, hv3, hva, rfl, hshape, hpins, rfl, hc', hz', hpp⟩)
    hpow hacc
  rw [hpinsv] at hgl
  have e0 : M.ext.toModel (rep M (tFieldAt chals 0)) = tFieldAt chals 0 :=
    Function.surjInv_eq M.surj _
  have e1 : M.ext.toModel (rep M (tFieldAt chals 1)) = tFieldAt chals 1 :=
    Function.surjInv_eq M.surj _
  intro hfail
  refine hgl ?_
  rw [hβ', hγ', e0, e1, hv2, hv3, hva] at hfail
  exact (constraintFailJW_congr
    (baseRows_congr M (hcomOf _ (.inl rfl)).symm)
    (baseRows_congr M (hcomOf _ (.inr (.inl rfl))).symm)
    fun root hroot => baseRows_congr M (hcomOf _ (.inr (.inr (.inr hroot)))).symm).mp hfail

omit [DecidableEq F] [DecidableEq EF] in
/-- **Johnson-regime deterministic shard soundness under pinning, from a logical chain in the
pinned state.** Let a shard of the pinned verifier (the chain `ms` of `nextMsgPinned`, at the
challenges of the oracle `fFS`) pass its checks after the shared challenges, with Merkle paths,
and let the logical chain without its second round (`msgs`, `chals`) be in the shard part of the
pinned state, at `z₀` and with the claimed values `pins` of the shard. If the compiled verifier
of the opening proof ran on the hash log, then every active circuit of the shard has a tuple of
its Johnson ball under the committed rows of the log that takes the claimed values at `z₀` and
satisfies every constraint. -/
theorem shard_goodPinned_of_doomedL (M : StarkModel F EF K) (sys : System F D)
    (V : Variant F EF D) (θ : ℝ) (B : Bounds) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {Mq : Type} {Cq : ℕ → Type} [DecidableEq (FSQuery Mq Cq (HashQuery K D))]
    {l_h l_h' l_h₁ : Log (MerkleAnswer Mq Cq K D)}
    (hl₁ : l_h₁ <+: l_h) (hcol : ¬ LogCollision hashObs l_h)
    {fFS : ∀ x, STAns F EF D K fslots slots width x}
    {f_h : ∀ x : FSQuery Mq Cq (HashQuery K D), MerkleAnswer Mq Cq K D x}
    (hf_h : ∀ x y, l_h₁.dlookup x = some y → f_h x = y)
    (hhash_eq : hasherOf f_h = hasherOf fFS)
    (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {ms : ℕ → RawMsg F EF D} {claims : Array (Array F)}
    (hhdr : pre.headers[V.shard (ms 3)]? =
      some ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩)
    {y : RawMsg F EF D} {pins : Array (Array EF)}
    (hy : (pinsOf sys pre y).getD (V.shard (ms 3)) #[] = pins)
    (hpins : shardPinsOk sys proof.active pins = true)
    {shape : ClaimShape}
    (hsh : shape = starkShapePinned sys M.extData.d proof.active proof.logDegrees)
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    {R : ℕ} (hR : R = numRounds sys.fri shape)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : msgs.length = 4 + (R + 2))
    (hraw0 : rawAt msgs 0 = ms 0)
    (hraw : ∀ j, j + 1 < msgs.length → rawAt msgs (j + 1) = ms (j + 2))
    (hans : ∀ j < msgs.length, tAnsAt chals j = answer fFS ms (j + 1))
    {z0 : EF} (hdl : sdoomedPinShardL M sys (pinPcsBin M sys θ) V θ B z0 y msgs chals)
    (hc0 : ∀ root, root = proof.stage1Commit ∨ sys.preprocessedCommit = some root →
      comAt msgs 0 root = committedRow l_h root)
    (hc2 : comAt msgs 2 proof.stage2Commit = committedRow l_h proof.stage2Commit)
    (hc3 : comAt msgs 3 proof.quotientCommit = committedRow l_h proof.quotientCommit)
    (hcK : ∀ k < R,
      comAt msgs (4 + (k + 1)) (proof.openingProof.commitPhaseCommits.getD k default) =
        committedRow l_h₁ (proof.openingProof.commitPhaseCommits.getD k default))
    (hshape : Stark.shapeOk sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D) {ζ : EF}
    (hβ : β = Function.surjInv M.surj (answer fFS ms 1).field)
    (hγ : γ = Function.surjInv M.surj (answer fFS ms 2).field)
    (hζ : ζ = Function.surjInv M.surj (answer fFS ms 4).field) (h0 : ms 0 = m0)
    (h3 : ms 3 = .ext γ :: (mid ++ secondMessage proof))
    (h4 : ms 4 = [.digest proof.quotientCommit])
    (h5 : ms 5 = (claimValues (openingClaimsPinned sys proof ζ z0 pins)).toList.map .ext)
    (h6 : ∀ j, ms (6 + j) = messages sys.fri shape #[] #[] #[] proof.openingProof (j + 1))
    (hs : UAtTensor ms s 3 (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ claims).2)
    (hcheck : checkAfterChallengesPinned false
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))) (uChallengerTensor fFS M.toFieldModel)
      sys proof s β γ acc z0 pins = true)
    {b : Bool}
    {rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)}
    {bF : ℕ → K} {idx : Fin sys.fri.numQueries → ℕ}
    (hrT : rT = tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
      (answer fFS ms 5))
    (hbF : ∀ i, bF i = if i < R then (answer fFS ms (6 + i)).field else 0)
    (hidx : ∀ k, idx k = (answer fFS ms (6 + R)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (logMaxHeight sys.fri.logBlowup shape))
    (hrun : Outcome ((modelParams M.toFieldModel sys.fri shape
        (M.wellFormed sys.fri shape htwo)).verifyWithTensor (M' := Mq) (C := Cq)
      (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape) (tensorCoord sys.fri shape)
      (modelProof M.toFieldModel sys.fri shape proof.openingProof)
      (fun j => view M.toFieldModel sys.fri shape (messages sys.fri shape
        ((openingClaimsPinned sys proof ζ z0 pins).map (·.commitment))
        (claimPoints (openingClaimsPinned sys proof ζ z0 pins))
        (claimValues (openingClaimsPinned sys proof ζ z0 pins)) proof.openingProof j))
      rT bF idx) l_h' b l_h₁) :
    ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ
        (M.baseRows (committedRow l_h)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) :=
  shard_goodPinned_of_doomedLWith (qlog := Stark.quotientLog) (M := M) (sys := sys) (V := V)
    (θ := θ) (B := B) (hfixed := hfixed) (hheightOk := hheightOk) (hθρ := hθρ) (hθ1 := hθ1)
    (hl₁ := hl₁) (hcol := hcol) (hf_h := hf_h) (hhash_eq := hhash_eq) (proof := proof) (m0 := m0)
    (mid := mid) (hmid := hmid) (hdec := hdec) (hpre := hpre) (hhdr := hhdr) (hy := hy)
    (hpins := hpins) (hsh := hsh) (htwo := htwo) (hR := hR) (hlen := hlen) (hraw0 := hraw0)
    (hraw := hraw) (hans := hans) (hdl := hdl) (hc0 := hc0) (hc2 := hc2) (hc3 := hc3) (hcK := hcK)
    (hshape := hshape) (β := β) (γ := γ) (acc := acc) (s := s) (hβ := hβ) (hγ := hγ) (hζ := hζ)
    (h0 := h0) (h3 := h3) (h4 := h4) (h5 := h5) (h6 := h6) (hs := hs) (hacc := hacc)
    (hcheck := hcheck) (hrT := hrT) (hbF := hbF) (hidx := hidx) (hrun := hrun)

end ShardPinned

end Cryptix.CertiFRI.Exec.Stark
