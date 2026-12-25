import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteChain
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonZk

/-!
# Every query check passes on the honest single proof

The check of query `t` (`Fri.checkQueryTensorMulti`) is the conjunction of four tests:

* `widthsOk`: every opened row has the width of its matrix. The opened rows of the honest proof
  are the rows of the committed batches at the shifted query index, and the batches have the
  dimensions of the claims (`InputShapeOk`);
* `distinct`: no opening point is a query point. Every opening point of the hiding claims is `ζ`
  or `g ζ` for a two-adic generator `g ≠ 0` (on a first domain of at most `2 ^ 32` points), so
  it lies off the base field when `ζ` does, while every query point is in the base field;
* `constOk`: the final polynomial is not constant (`logFinalPolyLen ≠ 0`);
* `finalOk`: the fold chain ends on the final polynomial at the final point, which is the last
  conjunct of `FriFaithful` through `chain_honest`.

* `widthsOk_of_inputs`, `distinct_of_offBase`, `offBase_claimPoints_openingClaimsZk`,
  `finalOk_honest`: the four tests;
* `queryOk_honest`: **every query check of the honest proof passes**, the third conjunct of
  `FriRest`.
-/

namespace Cryptix.CertiFRI.Zk.HidingComplete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)

/-! ## Widths of the opened rows -/

/-- **The opened rows have the widths of the claims**, for input openings of batches whose
dimensions are those the claims give, whose rows have their widths, opened inside. -/
theorem widthsOk_of_inputs (G : DomainSep.KeyedInput → Digest) (params : FriParams)
    (shape : ClaimShape) (bs : List (List (Matrix Goldilocks) × SaltTape)) (indices : Array ℕ)
    (fp : FriProof Goldilocks Ext Digest Wire.HidingPaths Wire.HidingPaths)
    (hfp : fp.inputOpenings = (bs.map (inputOpening G params shape indices)).toArray)
    (hlen : shape.length = bs.length)
    (hdims : ∀ b (hb : b < bs.length),
      batchDims params.logBlowup (shape.getD b []) = dimsOf bs[b].1)
    (hwidth : ∀ b ∈ bs, ∀ M ∈ b.1, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width)
    (hidx : ∀ b ∈ bs, ∀ i ∈ inputIdx params shape indices b.1,
      i < 2 ^ Merkle.maxLogHeight (dimsOf b.1).toList)
    {t : ℕ} (ht : t < params.numQueries) :
    (openingRefs params.logBlowup shape).all (fun o =>
      (openedRow (queryRows fp t) o.batch o.matrix).size == o.width) = true := by
  rw [List.all_eq_true]
  intro o ho
  obtain ⟨mats, ms, hmats, hms, -, hw, -⟩ := exists_numPoints_of_mem_openingRefs ho
  have hb : o.batch < bs.length := hlen ▸ (List.getElem?_eq_some_iff.mp hmats).1
  have hmem : bs[o.batch] ∈ bs := List.getElem_mem hb
  have hd := hdims o.batch hb
  rw [List.getD_eq_getElem?_getD, hmats, Option.getD_some] at hd
  have hj : o.matrix < bs[o.batch].1.length := by
    have h1 := congrArg Array.size hd
    simp only [batchDims, List.size_toArray, List.length_map, Merkle.size_dimsOf] at h1
    rw [← h1]
    exact (List.getElem?_eq_some_iff.mp hms).1
  have hdim := congrArg (·[o.matrix]?) hd
  simp only [batchDims, List.getElem?_toArray, List.getElem?_map, hms, Option.map_some,
    Merkle.getElem?_dimsOf, List.getElem?_eq_getElem hj, Option.some.injEq,
    Dimensions.mk.injEq] at hdim
  have hti : t < (inputIdx params shape indices bs[o.batch].1).size := by
    simp only [inputIdx, Array.size_ofFn]
    exact ht
  have hin : (inputIdx params shape indices bs[o.batch].1)[t] <
      2 ^ Merkle.maxLogHeight (dimsOf bs[o.batch].1).toList :=
    hidx _ hmem _ (Array.getElem_mem hti)
  have hrow : openedRow (queryRows fp t) o.batch o.matrix =
      bs[o.batch].1[o.matrix].row ((inputIdx params shape indices bs[o.batch].1)[t] >>>
        (Merkle.maxLogHeight (dimsOf bs[o.batch].1).toList -
          bs[o.batch].1[o.matrix].logHeight)) := by
    simp only [openedRow, queryRows, hfp, Array.getD_eq_getD_getElem?, Array.getElem?_map,
      List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hb, Option.map_some,
      Option.getD_some, inputOpening, Array.getElem?_eq_getElem hti, Merkle.getElem?_rowsAt,
      List.getElem?_eq_getElem hj]
  rw [hrow, hwidth _ hmem _ (List.getElem_mem hj) _
    (shiftRight_lt_two_pow hin (Merkle.logHeight_le_maxLogHeight (List.getElem_mem hj))),
    hw, ← hdim.1, beq_self_eq_true]

/-! ## The opening points are not query points -/

/-- **No opening point is a query point**, when every opening point is off the base field and
there is one opening point per point reference. -/
theorem distinct_of_offBase (lb n : ℕ) (shape : ClaimShape) (points : Array Ext)
    (hsz : points.size = (pointRefs lb shape).length)
    (hoff : ∀ x ∈ points,
      GoldilocksExt3.toModel x ∉ (algebraMap GoldilocksField Fp3Model).range)
    (index : ℕ) :
    (pointRefs lb shape).zipIdx.all (fun (p, pointIdx) =>
      !(points.getD pointIdx 0 -
        cosetPoint (F := Goldilocks) n (n - p.logHeight) (index >>> (n - p.logHeight)) == 0)) =
      true := by
  rw [List.all_eq_true]
  rintro ⟨p, i⟩ hmem
  have hi : i < points.size := by
    rw [hsz]
    exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
  have hx : points.getD i 0 = points[i] := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  dsimp only
  rw [hx, Bool.not_eq_true', ← Bool.not_eq_true, goldilocksExt3_refines.beq_iff,
    goldilocksExt3_refines.map_sub, goldilocksExt3_refines.map_zero, sub_eq_zero]
  intro h
  refine hoff _ (Array.getElem_mem hi)
    ⟨Goldilocks.toZMod (TwoAdicOps.cosetShift * domainPoint (F := Goldilocks) n
      (n - p.logHeight) (index >>> (n - p.logHeight))), ?_⟩
  exact ((h.trans (goldilocksExt3_fieldModel.embed _))).symm

/-- **The opening points of the hiding claims are off the base field**, when `ζ` is and the
first domain has at most `2 ^ 32` points: each is `ζ` or `ζ` times a two-adic generator, which
is not zero. -/
theorem offBase_claimPoints_openingClaimsZk {InputProof CommitProof : Type}
    (sys : System Goldilocks Digest) (proof : Proof Goldilocks Ext Digest InputProof CommitProof)
    (ζ : Ext) (lb : ℕ) (hn : logMaxHeight lb (claimShape (openingClaimsZk sys proof ζ)) ≤ 32)
    (hζ : GoldilocksExt3.toModel ζ ∉ (algebraMap GoldilocksField Fp3Model).range) :
    ∀ x ∈ claimPoints (openingClaimsZk sys proof ζ),
      GoldilocksExt3.toModel x ∉ (algebraMap GoldilocksField Fp3Model).range := by
  intro x hx
  simp only [claimPoints, List.mem_toArray, List.mem_flatMap, List.mem_map,
    Array.mem_toList_iff] at hx
  obtain ⟨c, hc, m, hm, po, hpo, rfl⟩ := hx
  rcases Exec.Stark.point_of_mem_openingClaimsZk proof ζ hc hm hpo with h | h
  · rw [h]
    exact hζ
  · have hmem : (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape) ∈
        (claimShape (openingClaimsZk sys proof ζ)).flatten :=
      List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (Array.mem_toList_iff.mpr hc),
        List.mem_map_of_mem (Array.mem_toList_iff.mpr hm)⟩
    have hle := Exec.le_logMaxHeight (lb := lb) hmem
    have hk : m.logDegree - 1 ≤ 32 := by dsimp only at hle; omega
    have hg : Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks)
        (m.logDegree - 1)) ≠ 0 :=
      (goldilocks_twoAdicGenerator_isPrimitiveRoot _ hk).ne_zero (by positivity)
    rw [h, nextPoint, GoldilocksExt3.toModel_mul]
    rintro ⟨y, hy⟩
    refine hζ ⟨y / Goldilocks.toZMod (TwoAdicOps.twoAdicGenerator (F := Goldilocks)
      (m.logDegree - 1)), ?_⟩
    have he : GoldilocksExt3.toModel (ExtensionOps.embed (TwoAdicOps.twoAdicGenerator
        (F := Goldilocks) (m.logDegree - 1))) =
        algebraMap GoldilocksField Fp3Model (Goldilocks.toZMod
          (TwoAdicOps.twoAdicGenerator (F := Goldilocks) (m.logDegree - 1))) :=
      goldilocksExt3_fieldModel.embed _
    rw [he] at hy
    rw [map_div₀, hy, mul_div_cancel_right₀ _
      ((map_ne_zero (algebraMap GoldilocksField Fp3Model)).mpr hg)]

/-! ## The check of one query from its four tests -/

/-- The check of one query passes when its four tests do. -/
theorem ok_checkQueryTensorMulti {InputProof CommitProof : Type} (params : FriParams)
    (shape : ClaimShape) (arities : List ℕ) (levels : ℕ → List OpeningRef)
    (points values : Array Ext) (proof : FriProof Goldilocks Ext Digest InputProof CommitProof)
    (ch : TensorChallenges Ext) (t index : ℕ)
    (hw : (openingRefs params.logBlowup shape).all (fun o =>
      (openedRow (queryRows proof t) o.batch o.matrix).size == o.width) = true)
    (hd : (pointRefs params.logBlowup shape).zipIdx.all (fun (p, pointIdx) =>
      !(points.getD pointIdx 0 -
        cosetPoint (F := Goldilocks) (logMaxHeight params.logBlowup shape)
          (logMaxHeight params.logBlowup shape - p.logHeight)
          (index >>> (logMaxHeight params.logBlowup shape - p.logHeight)) == 0)) = true)
    (hc : params.logFinalPolyLen ≠ 0)
    (hf : ((foldChainMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape) arities
        (reducedOpeningsTensorMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape)
          arities levels ch.schedule points values (queryRows proof t) index)
        (fun i => siblingsMulti proof i t) ch.betas index arities.length).1 ==
      horner proof.finalPoly
        (ExtensionOps.embed (domainPoint (F := Goldilocks) (logMaxHeight params.logBlowup shape)
          arities.sum (index >>> arities.sum)))) = true) :
    (checkQueryTensorMulti (F := Goldilocks) params shape arities levels points values proof ch t
      index).ok = true := by
  have hc' : (params.logFinalPolyLen != 0) = true := by simpa using hc
  unfold checkQueryTensorMulti
  dsimp only
  rw [hw, hd, hc', Bool.true_or, hf]
  rfl

/-! ## The fold chain ends on the final polynomial -/

section Honest

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (a : HidingAlg)
  (salts : HidingSalts) (claims : Claims) (fuel : ℕ)

/-- **The fold chain of the honest proof ends on its final polynomial** at the final point, for
an engine faithful at the run challenges. -/
theorem finalOk_honest (hF : FriFaithful pk a (runChalOf G pk a salts claims fuel)) {t : ℕ}
    (ht : t < pk.pub.sys.fri.numQueries) :
    ((foldChainMulti (F := Goldilocks)
        (logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims)))
        (honestArities G pk a salts claims)
        (reducedOpeningsTensorMulti (F := Goldilocks)
          (logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims)))
          (honestArities G pk a salts claims)
          (fun r => (Array.ofFn (n := (honestArities G pk a salts claims).length + 1) fun r =>
            levelOpenings pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims))
              (logMaxHeight pk.pub.sys.fri.logBlowup
                (claimShape (honestClaims G pk a salts claims)))
              (cumLogArity (honestArities G pk a salts claims) r.val)).getD r [])
          (runChalOf G pk a salts claims fuel).sched
          (claimPoints (honestClaims G pk a salts claims))
          (claimValues (honestClaims G pk a salts claims))
          (queryRows (hidingSingleProofOf G pk a salts claims fuel).openingProof t)
          ((runChalOf G pk a salts claims fuel).indices.getD t 0))
        (fun i => siblingsMulti (hidingSingleProofOf G pk a salts claims fuel).openingProof i t)
        (runChalOf G pk a salts claims fuel).betas
        ((runChalOf G pk a salts claims fuel).indices.getD t 0)
        (honestArities G pk a salts claims).length).1 ==
      horner (hidingSingleProofOf G pk a salts claims fuel).openingProof.finalPoly
        (ExtensionOps.embed (domainPoint (F := Goldilocks)
          (logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims)))
          (honestArities G pk a salts claims).sum
          ((runChalOf G pk a salts claims fuel).indices.getD t 0 >>>
            (honestArities G pk a salts claims).sum)))) = true := by
  have hL : ∀ r ≤ (honestArities G pk a salts claims).length,
      (Array.ofFn (n := (honestArities G pk a salts claims).length + 1) fun r =>
        levelOpenings pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims))
          (logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims)))
          (cumLogArity (honestArities G pk a salts claims) r.val)).getD r [] =
        levelOpenings pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims))
          (logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims)))
          (cumLogArity (honestArities G pk a salts claims) r) := by
    intro r hr
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some]
  rw [chain_honest G pk a salts claims fuel hL t]
  have hsch : pubSchedule pk.pub = honestArities G pk a salts claims :=
    (scheduleOfShape_claimsOfRun _ _ _).symm
  have hlog : pubLogMaxHeight pk.pub =
      logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims)) :=
    (logMaxHeight_claimsOfRun _ _ _).symm
  have hfin := (hF t ht).2
  rw [hsch, hlog] at hfin
  have hfp : (hidingSingleProofOf G pk a salts claims fuel).openingProof.finalPoly =
      a.finalPoly (runChalOf G pk a salts claims fuel).stark
        (runChalOf G pk a salts claims fuel).sched (runChalOf G pk a salts claims fuel).betas :=
    rfl
  rw [hfin, hfp]
  exact (goldilocksExt3_refines.beq_iff _ _).mpr rfl

/-- **Every query check of the honest proof passes**: the third conjunct of `FriRest`, for an
engine faithful at the run challenges, with `ζ` off the base field, input batches of the shape
of the claims, a first domain of at most `2 ^ 32` points and a final polynomial that is not
constant. -/
theorem queryOk_honest (hn : pubLogMaxHeight pk.pub ≤ 32)
    (hfin : pk.pub.sys.fri.logFinalPolyLen ≠ 0)
    (hF : FriFaithful pk a (runChalOf G pk a salts claims fuel))
    (hζ : ZetaGood G pk a salts claims fuel) (hin : InputShapeOk G pk a salts claims fuel) :
    let p := hidingSingleProofOf G pk a salts claims fuel
    let cl := honestClaims G pk a salts claims
    let params := pk.pub.sys.fri
    let shape := claimShape cl
    let arities := honestArities G pk a salts claims
    let fr := honestFri G pk a salts claims fuel
    let ch : TensorChallenges Ext :=
      { schedule := fr.sched, betas := fr.rounds.betas,
        powOk := fr.rounds.powOk && fr.queryPowOk, indices := fr.indices }
    let n := logMaxHeight params.logBlowup shape
    let levelArr := Array.ofFn (n := arities.length + 1) fun r =>
      levelOpenings params.logBlowup shape n (cumLogArity arities r.val)
    let results := Array.ofFn (n := params.numQueries) fun t =>
      checkQueryTensorMulti (F := Goldilocks) params shape arities (fun r => levelArr.getD r [])
        (claimPoints cl) (claimValues cl) p.openingProof ch t.val (ch.indices.getD t.val 0)
    results.all (·.ok) = true := by
  intro p cl params shape arities fr ch n levelArr results
  obtain ⟨hlen, hdims, -, hwidth, hidx⟩ := hin
  have hn' : logMaxHeight pk.pub.sys.fri.logBlowup
      (claimShape (honestClaims G pk a salts claims)) ≤ 32 := by
    rw [logMaxHeight_claimsOfRun]
    exact hn
  have hoff := offBase_claimPoints_openingClaimsZk pk.pub.sys
    (shardWith pk.pub (starkRun G pk a salts claims)
      (a.opened (starkRun G pk a salts claims).ch) emptyFri)
    (starkRun G pk a salts claims).ch.zeta pk.pub.sys.fri.logBlowup hn' hζ.2
  have hsz := Exec.Stark.size_claimPointsZk pk.pub.sys.fri.logBlowup
    (honestClaims G pk a salts claims)
  rw [Array.all_eq_true]
  intro t ht
  simp only [results, Array.size_ofFn] at ht
  simp only [results, Array.getElem_ofFn]
  exact ok_checkQueryTensorMulti params shape arities (fun r => levelArr.getD r [])
    (claimPoints cl) (claimValues cl) p.openingProof ch t (ch.indices.getD t 0)
    (widthsOk_of_inputs G params shape (inputBatches pk a salts (starkRun G pk a salts claims).ch)
      fr.indices p.openingProof (inputOpenings_honest G pk a salts claims fuel) hlen hdims hwidth
      hidx ht)
    (distinct_of_offBase params.logBlowup n shape (claimPoints cl) hsz hoff _)
    hfin (finalOk_honest G pk a salts claims fuel hF ht)

end Honest

end Cryptix.CertiFRI.Zk.HidingComplete
