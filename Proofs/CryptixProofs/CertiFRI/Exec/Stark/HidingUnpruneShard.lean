import CryptixProofs.CertiFRI.Exec.Stark.HidingUnprune
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessTensorSpongeZk

/-!
# Unpruning the check of a hiding shard

* `checkAfterChallengesTensorMultiArityZk_ufreeTensor`: the facts an accepted hiding check
  after the lookup challenges gives against the idealized challenger, for any commitment schemes:
  `zetaOkZk`, `constraintsOkZk`, the tensor cap, the shape of the opening proof, and the challenges
  of the opening protocol read off the answers of the oracle.
* `unpruneZk`: **every hiding shard with salted pruned openings that the hiding check accepts on
  its chain unprunes** (`UnpruneZk`): the restoration `restoreShardPathsMultiHashMZk` on the hash
  queries of the oracle returns explicit paths, and the run facts `RunFactsZk` hold for the proof
  with these paths.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO OracleComp
open Cryptix.CertiFRI.Exec.Transcript (answer)
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer mapHashToSponge)

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]
  {fslots slots width : ℕ}

omit [DecidableEq K] [DecidableEq D] in
/-- **The checks after the lookup challenges of a hiding proof, against the idealized
challenger.** -/
theorem checkAfterChallengesTensorMultiArityZk_ufreeTensor (M : StarkModel F EF K)
    (prm : HidingParams)
    (f : ∀ x : FSQuery (RawMsg F EF D) (UTensorChal K fslots slots width) (HashQuery K D),
      MerkleAnswer (RawMsg F EF D) (UTensorChal K fslots slots width) K D x)
    (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D) (sys : System F D)
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof)
    (hshape : shapeOkZk prm sys proof = true) {ms : ℕ → RawMsg F EF D}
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
    (h : checkAfterChallengesTensorMultiArityZk inputMmcs friMmcs
      (uChallengerTensor f M.toFieldModel) sys proof s β γ acc = true) :
    let ζ := Function.surjInv M.surj (answer f ms 3).field
    let sh := claimShape (openingClaimsZk sys proof ζ)
    let arities := scheduleOfShape sys.fri sh
    zetaOkZk sys proof ζ = true ∧
      constraintsOkZk sys proof β γ acc (Function.surjInv M.surj (answer f ms 2).field) ζ = true ∧
      tensorCapOk sys.fri sh = true ∧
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
          ((List.range (tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup sh))).map
            fun k => Function.surjInv M.surj ((answer f ms 4).fieldAt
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
  simp only [checkAfterChallengesTensorMultiArityZk, mainChallenges, Bool.and_eq_true] at h
  rw [hα, hζ] at h
  obtain ⟨⟨⟨hz, htcap⟩, hv⟩, hc⟩ := h
  rw [verifyClaimsFromTensorMultiArity, Bool.and_eq_true] at hv
  obtain ⟨hu, hvf⟩ := hv
  rw [verifyFromTensorMultiArity, verifyFromTensorWithSchedule, Bool.and_eq_true] at hvf
  obtain ⟨hsh, hw⟩ := hvf
  have hne : (claimValues (openingClaimsZk sys proof
      (Function.surjInv M.surj (answer f ms 3).field))).toList.map
        (Observation.ext (F := F) (D := D)) ≠ [] := fun h0 =>
    claimValues_openingClaimsZk_ne_nil prm sys proof hshape _ (List.map_eq_nil_iff.mp h0)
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
    rw [claimShape_openingClaimsZk prm sys proof hshape]
    exact pos_tensorChallenges_hidingShape sys _ prm
      (shapeZkFacts_of_shapeOkZk hshape).randomizerWidth _ _
  obtain ⟨tcol, topen, tcolW, topenW, tβ, tpow, tidx⟩ :=
    transcriptTailTensorMulti_ufreeTensor f M.toFieldModel sys.fri
      (claimShape (openingClaimsZk sys proof (Function.surjInv M.surj (answer f ms 3).field)))
      (scheduleOfShape sys.fri (claimShape (openingClaimsZk sys proof
        (Function.surjInv M.surj (answer f ms 3).field))))
      proof.openingProof 4 a4' hpos hC hF hfinal
  exact ⟨hz, hc, htcap, hu, hsh, _, rfl, hw, tcol, topen, tcolW, topenW, tβ, tpow, tidx⟩

/-! ## Unpruning the check of a hiding shard -/

/-- `restorePathsZk` is congruent in its proof data, messages and challenges. Stated over arbitrary
parameters `P`, so that the coordinate map is matched once against `P.numClaims`. -/
private theorem restorePathsZk_congr {Kf Dg : Type} [Field Kf] {H : MerkleHasher Kf Dg}
    {P : Compiled.MultiParams Kf} {sw W Mo : ℕ} {coord : ∀ j, Fin (P.numClaims j) → Fin Mo × Fin W}
    {pf pf' : MultiProofZk Kf Dg P.batches P.queries} {msg msg' : Compiled.Msg Kf Dg P.batches}
    {r r' : PcsRbr.TensorChal Kf W Mo} {β β' : ℕ → Kf} {idx idx' : Fin P.queries → ℕ}
    {inPr comPr : ℕ → PrunedPaths Dg}
    {x : Option (Array (Array (List Dg)) × Array (Array (List Dg)))}
    (hpf : pf = pf') (hmsg : msg = msg') (hr : r = r') (hβ : β = β') (hidx : idx = idx')
    (h : restorePathsZk H P sw W Mo coord pf' msg' r' β' idx' inPr comPr = x) :
    restorePathsZk H P sw W Mo coord pf msg r β idx inPr comPr = x := by
  subst hpf hmsg hr hβ hidx
  exact h

/-- `modelChecksTensorMultiZk` reads its proof data up to equality. Stated over arbitrary
parameters `P`, so that the coordinate map is matched once against `P.numClaims`. -/
private theorem modelChecksTensorMultiZk_of_pf_eq {Kf Dg : Type} [Field Kf] [DecidableEq Kf]
    [DecidableEq Dg] {P : Compiled.MultiParams Kf} {sw W Mo : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mo × Fin W} {H : MerkleHasher Kf Dg}
    {pf pf' : MultiProofZk Kf Dg P.batches P.queries} {msg : ℕ → Compiled.Msg Kf Dg P.batches}
    {r : PcsRbr.TensorChal Kf W Mo} {β : ℕ → Kf} {idx : Fin P.queries → ℕ} (hpf : pf' = pf)
    (h : modelChecksTensorMultiZk P sw W Mo coord H pf' msg r β idx = true) :
    modelChecksTensorMultiZk P sw W Mo coord H pf msg r β idx = true := by
  subst hpf
  exact h

section Unprune

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D)
  (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw) (hcap : 0 < sys.fri.maxLogArity)

-- The claim counts `numClaims` of the FRI parameters are lengths of `levelClaims` lists. With
-- `levelClaims` folded, the types indexed by them unify syntactically instead of by evaluating the
-- claim list of a symbolic shape.
attribute [local irreducible] levelClaims in
/-- **Unpruning the hiding check of a shard.** A hiding proof with salted pruned openings that
passes `shapeOkZk` and whose check after the lookup challenges passes, on the hiding chain of a
shard at a challenger state reached by that chain, has the unpruning facts `UnpruneFactsZk`. -/
theorem unpruneFactsZk_of_check (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (pproof : Proof F EF D (HidingMultiProof S (PrunedPaths D))
      (HidingMultiProof S (PrunedPaths D))) (m0 mid : RawMsg F EF D) (β γ acc : EF)
    (s : UStateTensor F EF D)
    (hshape : shapeOkZk prm sys pproof = true)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMultiZk M sys prm pproof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm pproof m0 mid) j))
        1).field)
    (hs : UAtTensor (fun j => nextMsgTensorMultiZk M sys prm pproof m0 mid j
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMultiZk M sys prm pproof m0 mid) j)) s 2
      (.ext γ :: mid) false 0 0)
    (hcheck : checkAfterChallengesTensorMultiArityZk
      (hidingMmcs (prunedMmcs (inputHasherZk M.toFieldModel ι (hasherOf (spongeToFS s₀ f)))))
      (hidingMmcs (prunedMmcs (friHasherZk M.toFieldModel ι (hasherOf (spongeToFS s₀ f)))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc = true) :
    UnpruneFactsZk s₀ M sys prm ι hcap f pproof m0 mid β γ acc := by
  set fFS := spongeToFS s₀ f
  set next := nextMsgTensorMultiZk (fslots := fslots) (slots := slots) (width := width)
    M sys prm pproof m0 mid
  set ms := fun j => next j (fsTranscriptA fFS next j)
  set shape := hidingShape sys M.extData.d prm pproof.active pproof.logDegrees
  set arities := scheduleOfShape sys.fri shape
  set ζ := Function.surjInv M.surj (answer fFS ms 3).field
  have hlast : ∀ j, tLastField (fsTranscriptA fFS next (j + 1)) = (answer fFS ms j).field :=
    fun j => by
      show UTensorAns.field (fFS (.chal (fsTranscriptA fFS next j)
          (next j (fsTranscriptA fFS next j)))) =
        UTensorAns.field (fFS (.chal (fsTranscript fFS ms j) (next j (fsTranscriptA fFS next j))))
      rw [← fsTranscriptA_eq_fsTranscript]
  have hsh : claimShape (openingClaimsZk sys pproof ζ) = shape := by
    rw [claimShape_openingClaimsZk prm sys pproof hshape ζ, ← M.degree_eq]
  have h2 : ms 2 = (.ext γ :: mid) ++ secondMessage pproof := by
    show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
      (mid ++ secondMessage pproof) = _
    rw [hlast 1, hγ]; rfl
  have h4 : ms 4 = (claimValues (openingClaimsZk sys pproof ζ)).toList.map .ext := by
    show List.map Observation.ext (claimValues (openingClaimsZk sys pproof
      (rep M (tLastField (fsTranscriptA fFS next 4))))).toList = _
    rw [hlast 3]; rfl
  have hC : ∀ i < arities.length,
      ms (5 + i) = .digest (pproof.openingProof.commitPhaseCommits.getD i default) ::
        (if sys.fri.commitPowBits = 0 then []
          else [.base (pproof.openingProof.commitPowWitnesses.getD i 0)]) := fun i hi => by
    rw [Nat.add_comm 5 i]
    show messagesMulti sys.fri arities #[] #[] #[] pproof.openingProof (i + 1) = _
    rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (Nat.succ_le_of_lt hi),
      Nat.add_sub_cancel]
  have hF : ms (5 + arities.length) =
      finalMessageMulti arities pproof.openingProof.finalPoly ++
        (if sys.fri.queryPowBits = 0 then [] else [.base pproof.openingProof.queryPowWitness]) := by
    rw [Nat.add_comm 5 arities.length]
    show messagesMulti sys.fri arities #[] #[] #[] pproof.openingProof (arities.length + 1) = _
    rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.not_succ_le_self _)]
  have hsh' : claimShape (openingClaimsZk
      (InputProof := (hidingMmcs (prunedMmcs (inputHasherZk M.toFieldModel ι (hasherOf fFS)))).MultiProof)
      (CommitProof := (hidingMmcs (prunedMmcs (friHasherZk M.toFieldModel ι (hasherOf fFS)))).MultiProof)
      sys pproof (Function.surjInv M.surj (answer fFS ms 3).field)) = shape := hsh
  obtain ⟨hz, hc, htcap, -, hfs, ch, -, hw, hcol, hopen, hcolW, hopenW, hβ, hpow, hidx⟩ :=
    checkAfterChallengesTensorMultiArityZk_ufreeTensor M prm fFS
      (hidingMmcs (prunedMmcs (inputHasherZk M.toFieldModel ι (hasherOf fFS))))
      (hidingMmcs (prunedMmcs (friHasherZk M.toFieldModel ι (hasherOf fFS))))
      sys pproof hshape β γ acc hs h2 rfl h4 (by rw [hsh']; exact hC) (by rw [hsh']; exact hF)
      hcheck
  rw [hsh'] at hfs hw hcol hopen hcolW hopenW hβ hpow hidx htcap
  have htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F) := by
    have h := hfs
    simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.2
  have hfinal : ∀ m ∈ shape.flatten, sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup := by
    have h := hfs
    simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at h
    exact fun m hm => (h.1.1.1.1.1.1.1.1.1.1.1.1.2 m hm).2
  set P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  set W := maxWidth shape
  set Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  have hcolSz : ch.schedule.colChallenges.size = tensorNumChallenges W := by
    rw [hcol, List.size_toArray, List.length_map, List.length_range]
  have hopenSz : ch.schedule.openChallenges.size = tensorNumChallenges Mopen := by
    rw [hopen, List.size_toArray, List.length_map, List.length_range]
  let coms := (openingClaimsZk sys pproof ζ).map (·.commitment)
  let pts := claimPoints (openingClaimsZk sys pproof ζ)
  let vals := claimValues (openingClaimsZk sys pproof ζ)
  let msgA : ℕ → Compiled.Msg K D shape.length := fun j =>
    viewMulti M.toFieldModel sys.fri shape arities
      (messagesMulti sys.fri arities coms pts vals pproof.openingProof j)
  let rA := tensorChalOfAns W Mopen (answer fFS ms 4)
  let βA : ℕ → K := fun i => if i < arities.length then (answer fFS ms (5 + i)).field else 0
  let idxA : Fin sys.fri.numQueries → ℕ := fun k => (answer fFS ms (5 + arities.length)).bits
    (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (logMaxHeight sys.fri.logBlowup shape)
  have hag : AgreesTensorMulti M.toFieldModel sys.fri shape arities coms pts vals
      pproof.openingProof ch msgA rA βA idxA :=
    { msg := fun _ _ => rfl
      colSize := hcolSz
      openSize := hopenSz
      colWeights := hcolW
      openWeights := hopenW
      colChals := fun b => by
        dsimp only [rA, tensorChalOfAns]
        have hlt : b.val < ch.schedule.colChallenges.size := by rw [hcolSz]; exact b.isLt
        have hg : ch.schedule.colChallenges[b.val]'hlt =
            Function.surjInv M.surj ((answer fFS ms 4).fieldAt b.val) := by
          have := Transcript.getD_map_range (fun k =>
            Function.surjInv M.surj ((answer fFS ms 4).fieldAt k)) (tensorNumChallenges W) b.val 0
          rw [ite_eq_left b.isLt] at this
          rw [← this, ← hcol, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hg, Function.surjInv_eq M.surj]
      openChals := fun b => by
        dsimp only [rA, tensorChalOfAns]
        have hlt : b.val < ch.schedule.openChallenges.size := by rw [hopenSz]; exact b.isLt
        have hg : ch.schedule.openChallenges[b.val]'hlt =
            Function.surjInv M.surj ((answer fFS ms 4).fieldAt (tensorNumChallenges W + b.val)) := by
          have := Transcript.getD_map_range (fun k =>
            Function.surjInv M.surj ((answer fFS ms 4).fieldAt (tensorNumChallenges W + k)))
            (tensorNumChallenges Mopen) b.val 0
          rw [ite_eq_left b.isLt] at this
          rw [← this, ← hopen, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem hlt, Option.getD_some]
        rw [hg, Function.surjInv_eq M.surj]
      beta := fun i hi => by
        dsimp only [βA]
        rw [ite_eq_left hi, hβ, Transcript.getD_map_range, ite_eq_left hi,
          Function.surjInv_eq M.surj]
      index := fun k => by
        dsimp only [idxA]
        rw [hidx, Transcript.getD_map_range, ite_eq_left k.isLt] }
  obtain ⟨hpowOk, inPaths, comPaths, hrest, hmodel⟩ :=
    restoreVerifyZk_of_verifyWithTensorMulti_pruned M.toFieldModel ι sys.fri shape arities
      (M.wellFormed sys.fri shape htwo) (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
      (hasherOf fFS) hfs hag hw
  -- the chain, read off the transcript
  set t := fsTranscriptA fFS next (4 + (P.rounds + 2))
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
      tAnsAt (chalsOf (fsTranscript fFS ms n)) k = answer fFS ms k := by
    intro n
    induction n with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
    | succ n ih =>
      intro k hk
      show ((chalsOf (fsTranscript fFS ms n) ++ [answer fFS ms n])[k]?).getD _ = answer fFS ms k
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hEq
      · rw [List.getElem?_append_left (by rw [hlen_ch]; exact hlt)]
        exact ih k hlt
      · subst hEq
        have heq := List.getElem?_concat_length (l := chalsOf (fsTranscript fFS ms k))
          (a := answer fFS ms k)
        rw [hlen_ch] at heq
        rw [heq]; rfl
  have hans : ∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer fFS ms j := fun j hj => by
    rw [show t = fsTranscript fFS ms (4 + (P.rounds + 2)) from
      fsTranscriptA_eq_fsTranscript fFS next _]
    exact hch_at _ j hj
  have hζt : rep M (tFieldAt (chalsOf t) 3) = ζ := by
    show rep M (tAnsAt (chalsOf t) 3).field = _
    rw [hans 3 (by omega)]; rfl
  have hrT : tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 4) = rA := by
    rw [hans 4 (by omega)]
  have hβT : (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0) = βA := by
    funext i
    dsimp only [βA]
    by_cases hi : i < arities.length
    · rw [ite_eq_left (show i < P.rounds from hi), ite_eq_left hi]
      show (tAnsAt (chalsOf t) (5 + i)).field = _
      rw [hans (5 + i) (by have : i < P.rounds := hi; omega)]
    · rw [ite_eq_right (show ¬ i < P.rounds from hi), ite_eq_right hi]
  have hidxT : (fun k : Fin P.queries => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) = idxA := by
    funext k
    dsimp only [idxA]
    rw [hans (5 + P.rounds) (by omega)]
    rfl
  have hidxT' : (fun k : Fin sys.fri.numQueries => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
      (logMaxHeight sys.fri.logBlowup shape)) = idxA := hidxT
  refine ⟨htwo, inPaths, comPaths, ?_, ?_⟩
  · rw [Cryptix.CertiFRI.Sponge.run_mapHashToSponge]
    simp only [restoreShardPathsMultiHashMZk]
    refine (run_restorePathsZkM (Cryptix.CertiFRI.Sponge.projHashFun f) _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    exact restorePathsZk_congr (by rw [hidxT]) (by rw [hζt]) hrT hβT hidxT hrest
  · refine ⟨hfinal, ?_, hz, hc, (hpow hpowOk).1, (hpow hpowOk).2, fun b t => ⟨_, rfl⟩, ?_⟩
    · simp only [tensorCapOk, Bool.and_eq_true, decide_eq_true_eq] at htcap
      exact htcap.2
    · exact modelChecksTensorMultiZk_of_pf_eq (by rw [hidxT']; rfl) hmodel

end Unprune

end Cryptix.CertiFRI.Exec.Stark
