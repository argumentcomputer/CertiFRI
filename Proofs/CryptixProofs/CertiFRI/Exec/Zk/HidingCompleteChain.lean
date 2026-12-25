import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteFinal

/-!
# The verifier's fold chain on the honest single proof

The query checks of the honest single proof read its opened input rows, the sibling values of its
folding rounds and its final polynomial: the algebraic part of the proof. That part is the
algebraic part of the engine at the run challenges (`algPartOf_hidingSingleProofOf`), so the fold
chain the verifier computes for query `t` is the chain `foldChainAt` of `FriFaithful`.

* `algPartOf_hidingSingleProofOf`: `algPartOf` of the honest proof is `algPartAt` at the run
  challenges;
* `claimPoints_claimsOfRun_ch`, `claimValues_claimsOfRun_ch`: the opening points and claimed
  values of a run depend on it only through its challenges;
* `chain_honest`: the verifier's fold chain on the honest proof is `foldChainAt`.
-/

namespace Cryptix.CertiFRI.Zk.HidingComplete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)

/-- The opening points of a run depend on it only through its challenges. -/
theorem claimPoints_claimsOfRun_ch (pub : SinglePublic) (sr sr' : StarkRun) (op : Opened)
    (h : sr.ch = sr'.ch) :
    claimPoints (claimsOfRun pub sr op) = claimPoints (claimsOfRun pub sr' op) := by
  unfold claimsOfRun
  rw [h]
  unfold openingClaimsZk claimPoints
  rcases pub.sys.preprocessedCommit with _ | c <;>
  simp only [Array.toList_append, List.flatMap_append] <;> rfl

/-- The claimed values of a run depend on it only through its challenges. -/
theorem claimValues_claimsOfRun_ch (pub : SinglePublic) (sr sr' : StarkRun) (op : Opened)
    (h : sr.ch = sr'.ch) :
    claimValues (claimsOfRun pub sr op) = claimValues (claimsOfRun pub sr' op) := by
  unfold claimsOfRun
  rw [h]
  unfold openingClaimsZk claimValues
  rcases pub.sys.preprocessedCommit with _ | c <;>
  simp only [Array.toList_append, List.flatMap_append] <;> rfl

section Generic

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (a : HidingAlg)
  (salts : HidingSalts) (claims : Claims) (fuel : ℕ)

theorem map_inputBatches_fst (ch : StarkChal) :
    (inputBatches pk a salts ch).map (·.1) = inputMats pk a ch := by
  unfold inputBatches inputMats
  cases pk.pub.sys.preprocessedCommit <;> rfl

/-- The claim shape of the honest run is that of the run at its challenges. -/
theorem claimShape_honest :
    claimShape (honestClaims G pk a salts claims) =
      claimShape (claimsOfRun pk.pub (srAt (runChalOf G pk a salts claims fuel))
        (a.opened (runChalOf G pk a salts claims fuel).stark)) :=
  claimShape_claimsOfRun_ch _ _ _ _ rfl

/-- **The algebraic part of the honest proof is the algebraic part of the engine at the run
challenges.** -/
theorem algPartOf_hidingSingleProofOf :
    algPartOf (hidingSingleProofOf G pk a salts claims fuel) =
      algPartAt pk a (runChalOf G pk a salts claims fuel) := by
  have hsh := claimShape_honest G pk a salts claims fuel
  unfold algPartOf hidingSingleProofOf shardWith algPartAt
  simp only [AlgPart.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, rfl⟩
  · simp only [List.map_toArray, List.map_map, Function.comp_def]
    rw [← map_inputBatches_fst pk a salts, List.map_map]
    rw [← hsh]
    rfl
  · simp only [List.map_toArray, List.map_map, Function.comp_def]
    rw [← hsh]
    refine congrArg List.toArray (List.map_congr_left fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    simp only [roundOpening, roundMatrix, sibVals]
    rw [friRun_betas_eq_betasBefore G a salts _ _ _ _ _ hi'.le]
    rfl

/-- The reduced openings read the levels only up to the number of rounds. -/
theorem reducedOpeningsTensorMulti_congr {n : ℕ} {arities : List ℕ}
    {L₁ L₂ : ℕ → List OpeningRef} (hL : ∀ r ≤ arities.length, L₁ r = L₂ r)
    (sched : TensorSchedule Ext) (points values : Array Ext)
    (rows : Array (Array (Array Goldilocks))) (idx : ℕ) :
    reducedOpeningsTensorMulti (F := Goldilocks) n arities L₁ sched points values rows idx =
      reducedOpeningsTensorMulti (F := Goldilocks) n arities L₂ sched points values rows idx := by
  unfold reducedOpeningsTensorMulti
  congr 1
  funext r
  rw [hL r.val (Nat.lt_succ_iff.mp r.isLt)]

/-- **The verifier's fold chain of query `t` on a proof with the algebraic part of `a` at `c`**
is `foldChainAt`, for the shape, opening points, claimed values, schedule and levels of the run
at `c`. -/
theorem chain_of_algPart {p : ZkShardProof} {c : RunChal} {shape : ClaimShape}
    {arities : List ℕ} {n : ℕ} {points values : Array Ext} {L : ℕ → List OpeningRef}
    (hpart : algPartOf p = algPartAt pk a c)
    (hsh : claimShape (claimsOfRun pk.pub (srAt c) (a.opened c.stark)) = shape)
    (hpt : claimPoints (claimsOfRun pk.pub (srAt c) (a.opened c.stark)) = points)
    (hvl : claimValues (claimsOfRun pk.pub (srAt c) (a.opened c.stark)) = values)
    (har : scheduleOfShape pk.pub.sys.fri shape = arities)
    (hn : logMaxHeight pk.pub.sys.fri.logBlowup shape = n)
    (hL : ∀ r ≤ arities.length,
      L r = levelOpenings pk.pub.sys.fri.logBlowup shape n (cumLogArity arities r)) (t : ℕ) :
    foldChainMulti (F := Goldilocks) n arities
        (reducedOpeningsTensorMulti (F := Goldilocks) n arities L c.sched points values
          (queryRows p.openingProof t) (c.indices.getD t 0))
        (fun i => siblingsMulti p.openingProof i t) c.betas (c.indices.getD t 0) =
      foldChainAt pk a c t := by
  subst hsh hpt hvl har hn
  have hrows : (algPartAt pk a c).inputRows.map (fun o => o.getD t #[]) =
      queryRows p.openingProof t := by
    rw [← hpart]
    simp only [algPartOf, queryRows, Array.map_map, Function.comp_def]
  have hsib : (fun i => ((algPartAt pk a c).siblings.getD i #[]).getD t #[]) =
      fun i => siblingsMulti p.openingProof i t := by
    funext i
    rw [← hpart]
    simp only [algPartOf, siblingsMulti, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    rcases p.openingProof.commitPhaseOpenings[i]? with _ | o <;> rfl
  unfold foldChainAt
  dsimp only
  rw [hrows, ← hsib, reducedOpeningsTensorMulti_congr hL]

/-- **The verifier's fold chain of query `t` on the honest proof is `foldChainAt`** at the run
challenges. -/
theorem chain_honest {L : ℕ → List OpeningRef}
    (hL : ∀ r ≤ (honestArities G pk a salts claims).length,
      L r = levelOpenings pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims))
        (logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims)))
        (cumLogArity (honestArities G pk a salts claims) r)) (t : ℕ) :
    foldChainMulti (F := Goldilocks)
        (logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims)))
        (honestArities G pk a salts claims)
        (reducedOpeningsTensorMulti (F := Goldilocks)
          (logMaxHeight pk.pub.sys.fri.logBlowup (claimShape (honestClaims G pk a salts claims)))
          (honestArities G pk a salts claims)
          L
          (runChalOf G pk a salts claims fuel).sched
          (claimPoints (honestClaims G pk a salts claims))
          (claimValues (honestClaims G pk a salts claims))
          (queryRows (hidingSingleProofOf G pk a salts claims fuel).openingProof t)
          ((runChalOf G pk a salts claims fuel).indices.getD t 0))
        (fun i => siblingsMulti (hidingSingleProofOf G pk a salts claims fuel).openingProof i t)
        (runChalOf G pk a salts claims fuel).betas
        ((runChalOf G pk a salts claims fuel).indices.getD t 0) =
      foldChainAt pk a (runChalOf G pk a salts claims fuel) t :=
  chain_of_algPart pk a (algPartOf_hidingSingleProofOf G pk a salts claims fuel)
    (claimShape_honest G pk a salts claims fuel).symm
    (claimPoints_claimsOfRun_ch pk.pub (srAt (runChalOf G pk a salts claims fuel))
      (starkRun G pk a salts claims) (a.opened (runChalOf G pk a salts claims fuel).stark) rfl)
    (claimValues_claimsOfRun_ch pk.pub (srAt (runChalOf G pk a salts claims fuel))
      (starkRun G pk a salts claims) (a.opened (runChalOf G pk a salts claims fuel).stark) rfl)
    rfl rfl hL t

end Generic

end Cryptix.CertiFRI.Zk.HidingComplete
