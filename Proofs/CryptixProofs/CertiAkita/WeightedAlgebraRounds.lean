import CryptixProofs.CertiAkita.WeightedAlgebraLinked
import CryptixProofs.CertiAkita.WeightedRecorderSteps

/-!
# Three algebraic sum-check updates in the first weighted round

Only an α that turns a false sum into a true folded sum is marked.
The real proof bytes supply each degree-two message and the recorded
absorption supplies its challenge. The error bound is pointwise in
the previous transcript, the current message and the candidate list.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Multilinear Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI Cryptix.CertiWHIR.WhirMCA
open Cryptix.CertiFRI.Qrom
open scoped Classical


/-- At stage m, each candidate is transformed at the same coordinates
and in the same order as the weight. -/
structure Stage (m : ℕ) where
  weight : (Fin m → Bool) → Fp5Model
  table : Fp5Model[X] → (Fin m → Bool) → Fp5Model

namespace Stage

variable {m : ℕ} (s : Stage (m+1))

def start (w : (Fin 23 → Bool) → Fp5Model) : Stage 23 :=
  ⟨w,polyTable 23⟩

def update (α : EF) : Stage m :=
  ⟨foldFirst α.toModel s.weight,fun P => foldFirst α.toModel (s.table P)⟩

def exactAt {m : ℕ} (st : Stage m) (P : Fp5Model[X]) (v : EF) : Prop :=
  whirClaimSum st.weight (st.table P) = v.toModel

def bad (L : Finset Fp5Model[X]) (v a b : EF) (y : WhirQromY) : Prop :=
  match xofScanExt5 (wordsOf y) 0 with
  | none => True
  | some (_,α) => scStepBad L s.table s.weight v.toModel a.toModel b.toModel α.toModel

set_option exponentiation.threshold 400 in
theorem bad_rate {L : Finset Fp5Model[X]} (hl : L.card ≤ listBound) (v a b : EF) :
    FractionLE (s.bad L v a b) (1/(2:ℝ)^313) := by
  refine (fractionLE_whirQromY_abs_ext5
    (fractionLE_scStepBad L hl s.table s.weight v.toModel a.toModel b.toModel)).mono_right ?_
  rw [Fp5Model.card_fp5Model,costs.2.2.2.1]
  norm_num [Goldilocks.order]

theorem back {L : Finset Fp5Model[X]} {P : Fp5Model[X]} {v v' a b α : EF}
    {y : WhirQromY} {H : WhirHashOracle} {t t' : V7Challenger}
    (hP : P ∈ L) (clean : ¬s.bad L v a b y)
    (hal : XofStreamAligned H (wordsOf y) (chFlushWith H t) 0)
    (run : sampleChallengeExt5With H t = some (t',α))
    (step : v' = sumcheckEvalDeg2 a (sumcheckRecoverC1 v a b) b α)
    (out : (s.update α).exactAt P v') : s.exactAt P v := by
  unfold bad at clean
  cases e : xofScanExt5 (wordsOf y) 0 with
  | none => rw [e] at clean;exact False.elim (clean trivial)
  | some d =>
    rw [e] at clean
    have eq := (sampleChallengeExt5With_eq_of_aligned_some hal e run).1
    by_contra wrong
    refine clean ⟨P,hP,Ne.symm wrong,?_⟩
    rw [← eq,← Qrom.sumcheckEvalDeg2_refines,← step]
    exact out.symm

end Stage

/-- This unrolled representation keeps all three recorded absorption
keys, the input and final cursors, and the exact intervening claims. -/
structure Updates where
  cur : Fin 4 → TwoCursor
  ch : Fin 4 → V7Challenger
  value : Fin 4 → EF
  c₀ : Fin 3 → EF
  c₂ : Fin 3 → EF
  alphas : Array EF
  len : alphas.size = 3
  msg : Fin 3 → WhirQromY
  block : Fin 3 → WhirQromY

namespace Updates

variable (u : Updates)

def alpha (j : Fin 3) : EF := u.alphas[j.val]'(by have := u.len;omega)

def before (D : Table) (j : Fin 3) :=
  observeTaggedWith (whirOracleOfDbFor 5 D) (u.ch j.castSucc) .whirSumcheck
    (encodeSumcheckRound (u.c₀ j) (u.c₂ j))

def Read (D : Table) (j : Fin 3) : Prop :=
  ∃ mid, (u.cur j.castSucc).readFrontExt5 = some (mid,u.c₀ j) ∧
    mid.readFrontExt5 = some (u.cur j.succ,u.c₂ j) ∧
    D (scHashKey (u.c₀ j) (u.c₂ j)) = some (u.msg j) ∧
    D (absorb1Key (2 + (j.val+1).toUInt64) (u.ch j.castSucc).state (u.msg j 0)) =
      some (u.block j) ∧
    XofStreamAligned (whirOracleOfDbFor 5 D) (wordsOf (u.block j))
      (chFlushWith (whirOracleOfDbFor 5 D) (u.before D j)) 0 ∧
    sampleChallengeExt5With (whirOracleOfDbFor 5 D) (u.before D j) =
      some (u.ch j.succ,u.alpha j) ∧
    u.value j.succ = sumcheckEvalDeg2 (u.c₀ j)
      (sumcheckRecoverC1 (u.value j.castSucc) (u.c₀ j) (u.c₂ j)) (u.c₂ j) (u.alpha j)

def Replay (D : Table) (cur : TwoCursor) (ch : V7Challenger) (claim : EF) : Prop :=
  u.cur 0 = cur ∧ u.ch 0 = ch ∧ u.value 0 = claim ∧
    runSumcheckRoundsWith (whirOracleOfDbFor 5 D) cur ch claim 3 =
      some (u.cur 3,u.ch 3,u.value 3,u.alphas) ∧
    (∀ j, u.Read D j) ∧ ChMeta (u.ch 3) 5 (u.ch 3).state .empty

end Updates

attribute [local irreducible] AllQueriesInDb chFlushWith XofStreamAligned
  sampleChallengeExt5With runSumcheckRoundsWith observeTaggedWith absorb1Key scHashKey

private theorem sc_alignment {D : Table} (nc : ¬ DbHasCollision whirObs D) (j : Fin 3)
    {t : V7Challenger} {a b : EF} {y z : WhirQromY}
    (prior : ChMeta t (2 + j.val.toUInt64) t.state .empty)
    (key : D (scHashKey a b) = some y)
    (absorb : D (absorb1Key (2 + (j.val+1).toUInt64) t.state (y 0)) = some z) :
    let O := whirOracleOfDbFor 5 D
    XofStreamAligned O (wordsOf z)
      (chFlushWith O (observeTaggedWith O t .whirSumcheck (encodeSumcheckRound a b))) 0 := by
  unfold scHashKey at key
  have data : (whirOracleOfDbFor 5 D).hashBytes .whirSumcheck
      (encodeSumcheckRound a b) = y 0 :=
    whirOracleOfDbFor_hashBytes_ne_sqz (by decide) (scRoundBytes_size_le _ _) key
  have pre : ChMeta (observeTaggedWith (whirOracleOfDbFor 5 D) t .whirSumcheck
      (encodeSumcheckRound a b)) (2 + j.val.toUInt64) t.state (digest64Bytes (y 0)) := by
    unfold observeTaggedWith
    rw [data]
    exact observeDigest64_meta_empty prior _
  have role : ∀ i : Fin 3, isWhirAbsSqzRoundFor 5 (2 + i.val.toUInt64 + 1) = true := by
    decide +kernel
  have plus : ∀ i : Fin 3, (2 : UInt64) + (i.val+1).toUInt64 = 2 + i.val.toUInt64 + 1 := by
    decide +kernel
  rw [plus] at absorb
  unfold absorb1Key at absorb
  exact (chFlushWith_aligned_abs_for (R := 5) nc pre
    (by rw [digest64Bytes_size];decide) (role j)
    (absorbMsg_digest64_size_le _ _ _) absorb).2

theorem first_updates {H : Answers} {D : Table} {c : TwoCursor} {t : V7Challenger}
    {claim : EF} (nc : ¬ DbHasCollision whirObs D) (hm : ChMeta t 2 t.state .empty)
    (run : FirstRound H D c t claim) : ∃ u : Updates, u.Replay D c t claim := by
  obtain ⟨cs,ts,v,a,b,xs,len,c0,t0,v0,run,_,last,db,steps⟩ := run
  let msg := fun i => (db i).choose
  let blk := fun i => (db i).choose_spec.choose
  have witnesses (i : Fin 3) : D (scHashKey (a i) (b i)) = some (msg i) ∧
      D (absorb1Key (2 + (i.val + 1).toUInt64) (ts i.castSucc).state (msg i 0)) = some (blk i) ∧
      ChMeta (ts i.succ) (2 + (i.val + 1).toUInt64) (blk i 0) .empty :=
    (db i).choose_spec.choose_spec
  let out : Updates := ⟨cs,ts,v,a,b,xs,len,msg,blk⟩
  refine ⟨out,c0,t0,v0,run,?_,last⟩
  intro j
  obtain ⟨mid,m,n,sample,eq⟩ := steps j
  obtain ⟨key,absorb,_⟩ := witnesses j
  refine ⟨mid,m,n,key,absorb,?_,sample,eq⟩
  have prior (i : Fin 3) :
      ChMeta (ts i.castSucc) (2 + i.val.toUInt64) (ts i.castSucc).state .empty := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.castSucc_zero,t0]
      exact hm
    · have prev := (witnesses j.castSucc).2.2
      rw [← prev.2.2.2.1] at prev
      exact prev
  exact sc_alignment nc j (prior j) key absorb

namespace Updates

variable (u : Updates) (L : Finset Fp5Model[X]) (w : (Fin 23 → Bool) → Fp5Model)

/-- Only earlier coordinates are used. The message of the present
round is fixed before inspecting y. -/
def badStep : Fin 3 → WhirQromY → Prop
  | ⟨0,_⟩ => (Stage.start w).bad L (u.value 0) (u.c₀ 0) (u.c₂ 0)
  | ⟨1,_⟩ => ((Stage.start w).update (u.alpha 0)).bad L (u.value 1) (u.c₀ 1) (u.c₂ 1)
  | ⟨2,_⟩ => (((Stage.start w).update (u.alpha 0)).update (u.alpha 1)).bad
      L (u.value 2) (u.c₀ 2) (u.c₂ 2)

theorem badStep_rate (hL : L.card ≤ listBound) (j : Fin 3) :
    FractionLE (u.badStep L w j) (1/(2:ℝ)^313) := by
  rcases j with ⟨j,h⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;>
    rw [badStep] <;> exact Stage.bad_rate _ hL _ _ _

def afterThree :=
  (((Stage.start w).update (u.alpha 0)).update (u.alpha 1)).update (u.alpha 2)

/-- The residual scalar actually returned by the first sum-check must
agree with the weighted polynomial folded at all three drawn points. -/
def finalClaim (P : Fp5Model[X]) := (u.afterThree w).exactAt P (u.value 3)

variable {D : Table} {c : TwoCursor} {t : V7Challenger} {claim : EF}

private theorem back {m : ℕ} (j : Fin 3) (r : Stage (m+1)) {P : Fp5Model[X]}
    (run : u.Replay D c t claim) (mem : P ∈ L)
    (clean : ¬ r.bad L (u.value j.castSucc) (u.c₀ j) (u.c₂ j) (u.block j))
    (out : (r.update (u.alpha j)).exactAt P (u.value j.succ)) :
    r.exactAt P (u.value j.castSucc) := by
  obtain ⟨_,_,_,_,_,aligned,sample,step⟩ := run.2.2.2.2.1 j
  exact r.back mem clean aligned sample step out

theorem backward {P : Fp5Model[X]} (run : u.Replay D c t claim) (mem : P ∈ L)
    (clean : ∀ j, ¬u.badStep L w j (u.block j)) (out : u.finalClaim w P) :
    whirClaimSum w (polyTable 23 P) = claim.toModel := by
  let a := Stage.start w
  let b := a.update (u.alpha 0)
  let d := b.update (u.alpha 1)
  have h₂ := u.back L 2 d run mem (clean 2) out
  have h₁ := u.back L 1 b run mem (clean 1) h₂
  have h₀ := u.back L 0 a run mem (clean 0) h₁
  rw [←run.2.2.1]
  exact h₀

/-- If the three-fold claim is true but the original one is false,
one of the three actual absorbed messages and its stored answer is bad. -/
theorem discrepancy {P : Fp5Model[X]} (run : u.Replay D c t claim) (mem : P ∈ L)
    (out : u.finalClaim w P) (wrong : whirClaimSum w (polyTable 23 P) ≠ claim.toModel) :
    ∃ (j : Fin 3) (msg y : WhirQromY),
      D (scHashKey (u.c₀ j) (u.c₂ j)) = some msg ∧
      D (absorb1Key (2 + (j.val+1).toUInt64) (u.ch j.castSucc).state (msg 0)) = some y ∧
      u.badStep L w j y := by
  have bad : ∃ j, u.badStep L w j (u.block j) :=
    Classical.byContradiction fun h => wrong (u.backward L w run mem
      (fun j h' => h ⟨j,h'⟩) out)
  obtain ⟨j,hj⟩ := bad
  obtain ⟨_,_,_,key,absorb,_⟩ := run.2.2.2.2.1 j
  exact ⟨j,u.msg j,u.block j,key,absorb,hj⟩

end Updates

end Cryptix.CertiAkita.BlindedHop.Weighted
