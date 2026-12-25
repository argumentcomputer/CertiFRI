import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteQueryOk
import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteRounds
import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteShapeMulti

/-!
# `FaithfulQueries` from the input and STARK shapes

`FaithfulQueries` says that faithfulness of the folding rounds at the run challenges and a good
`ζ` give the FRI checks of `FriRest`. Its four conjuncts are proved in
`HidingCompleteShapeMulti.lean` (uniform widths, multi-arity shape), `HidingCompleteQueryOk.lean`
(every query check) and `HidingCompleteRounds.lean` (the round commitment checks).

The query check also tests `constOk`: the final polynomial is not constant, or the reduced
opening at the last level vanishes. Here it holds for every `logFinalPolyLen`: when it is `0`, the
schedule folds down to log-height `logBlowup`, while every matrix of a hiding shape has a positive
log degree and so is committed above `logBlowup`; the last level has no opening group and its
reduced opening is the empty sum.

* `logDegree_pos_of_mem_hidingShape`: every matrix of a hiding shape has a positive log degree;
* `queryOk_honest_all`: every query check passes, with no condition on `logFinalPolyLen`;
* `faithfulQueries_of`: **`FaithfulQueries` from `StarkShapeOk`, `InputShapeOk`, the dimensions
  of the round matrices, the size of the final polynomial and runnable parameter conditions.**
-/

namespace Cryptix.CertiFRI.Zk.HidingComplete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Exec.Stark (hidingShape zkTraceShapes zkFixedShapes shapeZkFacts_of_shapeOkZk
  hidingShape_flatten_ne_nil)
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)

/-- Every matrix of a hiding shape has a positive log degree: it is committed at twice the
height of a trace. -/
theorem logDegree_pos_of_mem_hidingShape {F D : Type} (sys : System F D) (d : ℕ)
    (hp : HidingParams) (active : Array Bool) (logDegrees : Array ℕ) :
    ∀ m ∈ (hidingShape sys d hp active logDegrees).flatten, 0 < m.logDegree := by
  intro m hm
  rcases hc : sys.preprocessedCommit with _ | c <;>
  simp [hidingShape, zkTraceShapes, zkFixedShapes, hc] at hm
  · rcases hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl <;> simp
  · rcases hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl |
      ⟨_, _, _, h⟩
    all_goals try simp
    split at h <;> (simp only [Option.some.injEq] at h; subst h; simp)

/-- The reduced opening of a level with no opening group is `0`. -/
theorem getD_reducedOpeningsTensorMulti_nil {n : ℕ} {arities : List ℕ}
    {L : ℕ → List OpeningRef} (hL : L arities.length = []) (sched : TensorSchedule Ext)
    (points values : Array Ext) (rows : Array (Array (Array Goldilocks))) (idx : ℕ) :
    (reducedOpeningsTensorMulti (F := Goldilocks) n arities L sched points values rows
      idx).getD arities.length 0 = 0 := by
  rw [reducedOpeningsTensorMulti, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left (Nat.lt_succ_self _), Option.getD_some]
  dsimp only
  rw [hL]
  rfl

/-- The check of one query passes when its four tests do, `constOk` in its general form. -/
theorem ok_checkQueryTensorMulti_of_const {InputProof CommitProof : Type} (params : FriParams)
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
    (hc : (params.logFinalPolyLen != 0 ||
      (reducedOpeningsTensorMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape)
        arities levels ch.schedule points values (queryRows proof t) index).getD
          arities.length 0 == 0) = true)
    (hf : ((foldChainMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape) arities
        (reducedOpeningsTensorMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape)
          arities levels ch.schedule points values (queryRows proof t) index)
        (fun i => siblingsMulti proof i t) ch.betas index arities.length).1 ==
      horner proof.finalPoly
        (ExtensionOps.embed (domainPoint (F := Goldilocks) (logMaxHeight params.logBlowup shape)
          arities.sum (index >>> arities.sum)))) = true) :
    (checkQueryTensorMulti (F := Goldilocks) params shape arities levels points values proof ch t
      index).ok = true := by
  unfold checkQueryTensorMulti
  dsimp only
  rw [hw, hd, hc, hf]
  rfl

section Honest

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (a : HidingAlg)
  (salts : HidingSalts) (claims : Claims) (fuel : ℕ)

/-- With a constant final polynomial, the last level of the honest schedule has no opening
group: the schedule ends at log-height `logBlowup`, below every committed matrix. -/
theorem lastLevel_nil_honest {hp : HidingParams}
    (hshape : StarkShapeOk G pk a salts claims fuel hp) (ha : pk.pub.sys.fri.maxLogArity ≠ 0)
    (h0 : pk.pub.sys.fri.logFinalPolyLen = 0) :
    levelOpenings pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims))
      (logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims)))
      (cumLogArity (honestArities G pk a salts claims)
        (honestArities G pk a salts claims).length) = [] := by
  have hz := shapeOkZk_honestEmpty G pk a salts claims fuel hshape
  have hsh := claimShape_honest_hidingShape G pk a salts claims fuel hshape
  have hact := (shapeZkFacts_of_shapeOkZk hz).act_ne
  have hpos : ∀ m ∈ (claimShape (honestClaims G pk a salts claims)).flatten,
      0 < m.logDegree := by
    rw [hsh]; exact logDegree_pos_of_mem_hidingShape _ _ _ _ _
  have hne : (claimShape (honestClaims G pk a salts claims)).flatten ≠ [] := by
    rw [hsh]; exact hidingShape_flatten_ne_nil _ _ _ hact _
  have hsv := scheduleValid_scheduleOfShape (params := pk.pub.sys.fri)
    (shape := claimShape (honestClaims G pk a salts claims)) (Nat.pos_of_ne_zero ha) hne
    (fun m _ => by unfold FriParams.logFinalHeight; omega)
  unfold scheduleValid at hsv
  simp only [Bool.and_eq_true, beq_iff_eq] at hsv
  obtain ⟨⟨-, hsum⟩, -⟩ := hsv
  rw [cumLogArity_length]
  unfold levelOpenings
  rw [List.filter_eq_nil_iff]
  intro o ho
  obtain ⟨mats, ms, h1, h2, hh, -, -⟩ :=
    exists_numPoints_of_mem_openingRefs ho
  have hm : ms ∈ (claimShape (honestClaims G pk a salts claims)).flatten :=
    List.mem_flatten.mpr ⟨mats, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩
  have := hpos ms hm
  unfold FriParams.logFinalHeight at hsum
  intro heq
  simp only [beq_iff_eq] at heq
  have hs2 : (honestArities G pk a salts claims).sum +
      (pk.pub.sys.fri.logBlowup + pk.pub.sys.fri.logFinalPolyLen) =
      logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims)) :=
    hsum
  omega

/-- **Every query check of the honest proof passes**, for every length of the final polynomial:
the third conjunct of `FriRest`, for an engine faithful at the run challenges, with `ζ` off the
base field, the STARK and input shapes, a positive arity cap and a first domain of at most
`2 ^ 32` points. -/
theorem queryOk_honest_all {hp : HidingParams} (hn : pubLogMaxHeight pk.pub ≤ 32)
    (ha : pk.pub.sys.fri.maxLogArity ≠ 0)
    (hF : FriFaithful pk a (runChalOf G pk a salts claims fuel))
    (hζ : ZetaGood G pk a salts claims fuel) (hshape : StarkShapeOk G pk a salts claims fuel hp)
    (hin : InputShapeOk G pk a salts claims fuel) :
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
  refine ok_checkQueryTensorMulti_of_const params shape arities (fun r => levelArr.getD r [])
    (claimPoints cl) (claimValues cl) p.openingProof ch t (ch.indices.getD t 0)
    (widthsOk_of_inputs G params shape (inputBatches pk a salts (starkRun G pk a salts claims).ch)
      fr.indices p.openingProof (inputOpenings_honest G pk a salts claims fuel) hlen hdims hwidth
      hidx ht)
    (distinct_of_offBase params.logBlowup n shape (claimPoints cl) hsz hoff _) ?_
    (finalOk_honest G pk a salts claims fuel hF ht)
  by_cases h0 : pk.pub.sys.fri.logFinalPolyLen = 0
  · have hnil : (fun r => levelArr.getD r []) arities.length = [] := by
      simp only [levelArr, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
        dite_eq_left (Nat.lt_succ_self _), Option.getD_some]
      exact lastLevel_nil_honest G pk a salts claims fuel hshape ha h0
    rw [getD_reducedOpeningsTensorMulti_nil hnil, (goldilocksExt3_refines.beq_iff _ _).mpr rfl,
      Bool.or_true]
  · simp [params, h0]

/-- **`FaithfulQueries` holds** for any algebraic part whose STARK and input shapes hold, whose
round matrices have the dimensions of the schedule at the run challenges and whose final
polynomials have `finalPolyLen` coefficients, under the runnable parameter conditions: at least
one query, a positive arity cap, a final polynomial no longer than any committed trace and a
first domain of at most `2 ^ 32` points. -/
theorem faithfulQueries_of {hp : HidingParams}
    (hshape : StarkShapeOk G pk a salts claims fuel hp)
    (hin : InputShapeOk G pk a salts claims fuel)
    (hd : RoundDims pk a (runChalOf G pk a salts claims fuel))
    (hq : pk.pub.sys.fri.numQueries ≠ 0) (ha : pk.pub.sys.fri.maxLogArity ≠ 0)
    (hfin : ∀ d ∈ (pubLogDegrees pk.pub).flatten, pk.pub.sys.fri.logFinalPolyLen ≤ d)
    (hn : pubLogMaxHeight pk.pub ≤ 32)
    (hfp : ∀ ch sched betas, (a.finalPoly ch sched betas).size = pk.pub.sys.fri.finalPolyLen) :
    FaithfulQueries G pk a salts claims fuel := by
  intro hF hζ
  obtain ⟨h1, h2⟩ := friRest_widths_shape G pk a salts claims fuel hshape hin hq ha hfin hn hfp
  unfold FriRest
  exact ⟨h1, h2, queryOk_honest_all G pk a salts claims fuel hn ha hF hζ hshape hin,
    commitChecks_honest G pk a salts claims fuel hF hd⟩

end Honest

end Cryptix.CertiFRI.Zk.HidingComplete
