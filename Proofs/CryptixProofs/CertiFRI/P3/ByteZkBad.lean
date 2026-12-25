import CryptixProofs.CertiFRI.P3.ByteZkObligations
import CryptixProofs.CertiFRI.P3.DecodeZk
import CryptixProofs.CertiFRI.P3.GoldilocksExt3ConjPow

/-!
# Bad challenges of the byte-level hiding prover, several heights

`P3/ByteZkObligations.lean` proves byte-level HVZK of the hiding STARK of several heights with
the multi-arity FRI view (`lazyHvzk_heightsFri`) from the bad-challenge bound
`BadA samp encView init (HeightsFriGood C dec rs Q Pq s) ε`. This file reduces that bound to the
law of the algebraic sample the byte challenger draws, and bounds it with the uniform bound of
`P3/DecodeZk.lean`.

## The reduction

* `AlgLawClose samp encView init toAlg δ`: for every choice of the commitments and of the view,
  the algebraic sample `toAlg c` of the challenge vector `c` of the first `k` rounds of the byte
  run has, against every test with values in `[0, 1]`, expectation at most that of a uniform
  `AlgSample` plus `δ`.
* `badA_of_algLaw` (proved): if every challenge vector whose algebraic sample is not bad
  (`AlgBad ∨ BetaBad`) is good, then `BadA` holds with
  `ε = algBad kOpen + 2 / p³ + δ` (`avg_algBad_betaBad_le`).

## Good decoded challenges

* `FriShapeOk`: the conditions of `hiding_hvzk_heights_fri` that hold for every challenge (the
  folding schedule and the query structure).
* `ShippedShape`: what the challenges of the verifier satisfy for every draw: the schedule is
  sampled by `Fri.TensorSchedule.sample` with at least `W_R` columns and the randomizer group
  among its groups, the row counts, a first arity `2 ^ j`, `β₀` the first folding challenge,
  layer-1 positions in the base field, and `FriShapeOk`.
* `heightsFriGood_of_not_bad` (proved): under `ShippedShape`, a draw whose algebraic sample
  (`algSampleOf`) is not bad decodes (`decH`) to `HeightsFriGood`: `HGood` and `hβ` by
  `hGood_of_not_bad`, `hinj` and `hdisj` by `hinj_of_not_mem_range` and
  `hdisj_of_not_mem_range` (`ζ` outside the base field).
* `algSampleK kOpen c`: `algSampleOf c` at a fixed number `kOpen` of opening challenges;
  `algSampleK_eq` identifies the two when the schedule has `kOpen` opening challenges.
* `badA_heightsFri` (proved): `BadA` for `HeightsFriGood` of the decoded challenges, with
  `ε = algBad kOpen + 2 / p³ + δ`, from `AlgLawClose` at `algSampleK kOpen ∘ toC`.

## Not covered

`AlgLawClose` at the shipped challenger, with `δ` the sum of the chain-collision term
(`chainBad nT`) and the rejection term (`rejBad nBase`): that the transcript queries of a run are
fresh up to `nT² / 2^256`, that a fresh uniform digest gives four uniform words, and that
rejection sampling of uniform words is uniform on the field given success
(`ChallengerUniform.prob_rejectM_some`), failing with probability `rejectProb 256` per base
element; and the map `toC` from the round challenges to the verifier's `zkChallenges`.
-/

namespace Cryptix.CertiFRI.P3.ByteZk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program
open ByteOracle DecodeZk
open scoped Polynomial
open Polynomial Module Cryptix.CertiFRI.Zk Cryptix.CertiFRI.Zk.HidingHeights

/-! ## The reduction to the law of the algebraic sample -/

section Law

variable {Ch : ℕ → Type} {k : ℕ} {Vw : Type}

/-- **The algebraic sample is close to uniform**: for every choice of the commitments `hs` and
of the view `V`, and every test `f` with values in `[0, 1]`, the expectation of `f` at the
algebraic sample `toAlg c` of the challenge vector `c` of the first `k` rounds is at most its
average over uniform samples plus `δ`. -/
def AlgLawClose {kOpen : ℕ}
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (encView : Vw → ByteArray) (init : ChallengerState)
    (toAlg : (∀ j : Fin k, Ch j) → AlgSample kOpen) (δ : ℝ) : Prop :=
  ∀ (hs : Fin k → Digest) (V : (∀ j : Fin k, Ch j) → Vw) (f : AlgSample kOpen → ℝ),
    (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      expect (fun p _ => f (toAlg (Zk.Hiding.chals p.1)))
          (byteFsProve (encMsg encView) samp (Zk.Hiding.hNext k hs V) k init) [] ≤
        avg f + δ

/-- **`BadA` from the law of the algebraic sample.** -/
theorem badA_of_algLaw {kOpen : ℕ} (oR : Fin (2 ^ kOpen))
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (encView : Vw → ByteArray) (init : ChallengerState)
    (toAlg : (∀ j : Fin k, Ch j) → AlgSample kOpen) {δ : ℝ}
    (hlaw : AlgLawClose samp encView init toAlg δ) {Good : (∀ j : Fin k, Ch j) → Prop}
    (hgood : ∀ c, ¬ (AlgBad oR (toAlg c) ∨ BetaBad (toAlg c)) → Good c) :
    BadA samp encView init Good (algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 + δ) := by
  intro hs V
  have hpt : ∀ (p : Transcript (Digest ⊕ Vw) Ch k × ChallengerState) (l : Log ByteAns),
      (fun p (_ : Log ByteAns) => @ite ℝ (¬ Good (Zk.Hiding.chals p.1))
        (Classical.propDecidable _) 1 0) p l ≤
        (fun p (_ : Log ByteAns) => ind (AlgBad oR (toAlg (Zk.Hiding.chals p.1)) ∨
          BetaBad (toAlg (Zk.Hiding.chals p.1)))) p l := by
    intro p _
    have h1 : @ite ℝ (¬ Good (Zk.Hiding.chals p.1)) (Classical.propDecidable _) 1 0 =
        ind (¬ Good (Zk.Hiding.chals p.1)) := by
      unfold ind
      split_ifs <;> rfl
    dsimp only
    rw [h1]
    exact ind_mono fun hng => by
      by_contra hb
      exact hng (hgood _ hb)
  calc prob (fun p _ => ¬ Good (Zk.Hiding.chals p.1))
        (byteFsProve (encMsg encView) samp (Zk.Hiding.hNext k hs V) k init) []
      ≤ expect (fun p _ => ind (AlgBad oR (toAlg (Zk.Hiding.chals p.1)) ∨
          BetaBad (toAlg (Zk.Hiding.chals p.1))))
          (byteFsProve (encMsg encView) samp (Zk.Hiding.hNext k hs V) k init) [] :=
        expect_mono hpt _ _
    _ ≤ avg (fun s : AlgSample kOpen => ind (AlgBad oR s ∨ BetaBad s)) + δ :=
        hlaw hs V (fun s => ind (AlgBad oR s ∨ BetaBad s)) (fun _ => ind_nonneg _)
          (fun _ => by unfold ind; split <;> norm_num)
    _ ≤ algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 + δ := by
        linarith [avg_algBad_betaBad_le oR]

end Law

/-! ## Good decoded challenges -/

section Good

variable {n w S P R : ℕ}

/-- The conditions of `hiding_hvzk_heights_fri` that hold for every challenge: the folding
schedule, the query structure and the degree budgets. -/
structure FriShapeOk (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) {WR : ℕ}
    (ch : HChal C WR) (rs : List (ℕ × Fp3Model)) (Q : ℕ → Set Fp3Model)
    (Pq : ℕ → Finset Fp3Model) (s : Fin R → Fp3Model) : Prop where
  hlen : rs.length = R
  hrs : ∀ p ∈ rs, 0 < p.1
  hA : 2 ≤ mrArity rs 0
  hQP : ∀ j i, j < i → i ≤ R → ∀ y ∈ Q j, y ^ mrSeg rs j i ∈ Pq i
  hxQ : ∀ k, algebraMap GoldilocksField Fp3Model (ch.xs 0 k) ∈ Q 0
  hD : finrank GoldilocksField Fp3Model + ch.mq 0 + 1 ≤ 2 * C.N 0
  hEdeg : mrArity rs 0 * (finrank GoldilocksField Fp3Model - 1 + (Pq 1).card) + 1 <
    2 * C.N 0 - 1
  hPt : ∀ k : Fin R, ∀ y ∈ Pq ((k : ℕ) + 1), s k * y ∈ rollPts ch k
  hnW : ∀ k : Fin R, (rollDeg C k - 1) * mrSeg rs 0 ((k : ℕ) + 1) < 2 * C.N 0 - 1

/-- **What the challenges of the verifier satisfy for every draw**: the batching schedule is
sampled with at least `W_R` columns and the randomizer group `L.oR` among its groups, the row
counts of the queries, a first arity `2 ^ j`, the first folding challenge `β₀` of the draw, the
layer-1 positions in the base field, and `FriShapeOk`. -/
structure ShippedShape {σ D : Type} (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (WR : ℕ) (L : Layout n w S P R) (nLog : ℕ)
    (chal : Challenger σ Goldilocks GoldilocksExt3 D)
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3)
    (rs : List (ℕ × Fp3Model)) (Q : ℕ → Set Fp3Model) (Pq : ℕ → Finset Fp3Model)
    (s : Fin R → Fp3Model) : Prop where
  sched : ∃ (st : σ) (mw mo : ℕ), c.2.schedule = (Fri.TensorSchedule.sample chal st mw mo).1 ∧
    WR ≤ mw ∧ L.oR < mo
  count : ∀ h, 2 * 3 + 2 * c.2.indices.size ≤ C.N h
  mask : 3 + (R + 1) * c.2.indices.size + 1 ≤ 2 * C.N C.lm
  arity : ∃ j, mrArity rs 0 = 2 ^ j
  beta0 : mrChal rs 0 = GoldilocksExt3.toModel (c.2.betas.getD 0 0)
  pqBase : ∀ y ∈ Pq 1, y ∈ (algebraMap GoldilocksField Fp3Model).range
  shape : FriShapeOk C (decH C WR L nLog c) rs Q Pq s

/-- **Good decoded challenges from a good algebraic sample.** -/
theorem heightsFriGood_of_not_bad {σ D : Type} (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (WR : ℕ) (L : Layout n w S P R) (nLog : ℕ)
    (chal : Challenger σ Goldilocks GoldilocksExt3 D)
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3)
    (rs : List (ℕ × Fp3Model)) (Q : ℕ → Set Fp3Model) (Pq : ℕ → Finset Fp3Model)
    (s : Fin R → Fp3Model) (hWR : 4 ≤ WR) (kN : Fin (R + 1) → ℕ) (hN : ∀ h, C.N h = 2 ^ kN h)
    (hk : ∀ h, kN h ≤ 32) (hn : nLog ≤ 32) (hDen : ∀ i, C.Den i = X ^ C.N (C.lay i) - 1)
    (hsh : ShippedShape C WR L nLog chal c rs Q Pq s)
    (hbad : ∀ h : L.oR < 2 ^ c.2.schedule.openChallenges.size,
      ¬ (AlgBad ⟨L.oR, h⟩ (algSampleOf c) ∨ BetaBad (algSampleOf c))) :
    HGood C (decH C WR L nLog c) ∧ FriGood C (decH C WR L nLog c) rs Q Pq s := by
  obtain ⟨st, mw, mo, hsched, hmw, hoR⟩ := hsh.sched
  obtain ⟨hG, hβ⟩ := hGood_of_not_bad C WR L nLog chal st c hsched hWR hmw hoR kN hN hk hn hDen
    hsh.count hsh.mask hbad
  obtain ⟨j, hA⟩ := hsh.arity
  have hζ := hG.ζ_out
  refine ⟨hG, ⟨hsh.shape.hlen, hsh.shape.hrs, hsh.shape.hA, hsh.shape.hQP, hsh.shape.hxQ,
    ?_, hinj_of_not_mem_range hζ hA, hdisj_of_not_mem_range hζ hA Pq hsh.pqBase, hsh.shape.hD,
    hsh.shape.hEdeg, hsh.shape.hPt, hsh.shape.hnW⟩⟩
  rw [hsh.beta0]
  exact hβ

/-- The algebraic sample of a draw at a fixed number `kOpen` of opening challenges (`0` past the
opening challenges of the draw). -/
noncomputable def algSampleK {σ : Type} (kOpen : ℕ)
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3) :
    AlgSample kOpen :=
  (GoldilocksExt3.toModel c.1.zeta,
    (GoldilocksExt3.toModel (c.2.schedule.colChallenges.getD 0 0),
      GoldilocksExt3.toModel (c.2.schedule.colChallenges.getD 1 0)),
    fun b => GoldilocksExt3.toModel (c.2.schedule.openChallenges.getD b 0),
    GoldilocksExt3.toModel (c.2.betas.getD 0 0))

/-- At the number of opening challenges of the draw, `algSampleK` is `algSampleOf`. -/
theorem algSampleK_eq {σ : Type}
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3) :
    algSampleK c.2.schedule.openChallenges.size c = algSampleOf c := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun b => ?_) rfl))
  show GoldilocksExt3.toModel (c.2.schedule.openChallenges.getD b 0) =
    GoldilocksExt3.toModel c.2.schedule.openChallenges[b.val]
  rw [Array.getD_eq_getD_getElem?, getElem?_pos c.2.schedule.openChallenges b.val b.isLt,
    Option.getD_some]

/-- A bad sample at a fixed number of opening challenges is a bad sample of the draw. -/
theorem not_bad_algSampleOf {σ : Type} {kOpen : ℕ} (oR : Fin (2 ^ kOpen))
    (c : Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3)
    (hsize : c.2.schedule.openChallenges.size = kOpen)
    (hb : ¬ (AlgBad oR (algSampleK kOpen c) ∨ BetaBad (algSampleK kOpen c)))
    (h : oR.val < 2 ^ c.2.schedule.openChallenges.size) :
    ¬ (AlgBad ⟨oR.val, h⟩ (algSampleOf c) ∨ BetaBad (algSampleOf c)) := by
  subst hsize
  rw [← algSampleK_eq c]
  exact hb

end Good

/-! ## The bad-challenge bound for the decoded challenges -/

section Bound

variable {Ch : ℕ → Type} {k : ℕ} {Vw : Type} {n w S P R : ℕ}

/-- **The bad-challenge bound of several heights with the multi-arity FRI view.** If every
round-challenge vector `c` maps (`toC`) to a draw of the verifier of the shipped shape with
`kOpen` opening challenges, and the algebraic sample of the draw is within `δ` of uniform, then
the decoded challenges `decH (toC c)` are `HeightsFriGood` except with probability
`algBad kOpen + 2 / p³ + δ`. -/
theorem badA_heightsFri {σ D : Type} (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (WR : ℕ) (L : Layout n w S P R) (nLog : ℕ)
    (chal : Challenger σ Goldilocks GoldilocksExt3 D) {kOpen : ℕ} (oR : Fin (2 ^ kOpen))
    (hoR : oR.val = L.oR)
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (encView : Vw → ByteArray) (init : ChallengerState)
    (toC : (∀ j : Fin k, Ch j) →
      Stark.Challenges σ GoldilocksExt3 × Fri.TensorChallenges GoldilocksExt3)
    (rs : (∀ j : Fin k, Ch j) → List (ℕ × Fp3Model)) (Q : (∀ j : Fin k, Ch j) → ℕ → Set Fp3Model)
    (Pq : (∀ j : Fin k, Ch j) → ℕ → Finset Fp3Model) (s : (∀ j : Fin k, Ch j) → Fin R → Fp3Model)
    (hWR : 4 ≤ WR) (kN : Fin (R + 1) → ℕ) (hN : ∀ h, C.N h = 2 ^ kN h) (hk : ∀ h, kN h ≤ 32)
    (hn : nLog ≤ 32) (hDen : ∀ i, C.Den i = X ^ C.N (C.lay i) - 1)
    (hsize : ∀ c, (toC c).2.schedule.openChallenges.size = kOpen)
    (hsh : ∀ c, ShippedShape C WR L nLog chal (toC c) (rs c) (Q c) (Pq c) (s c)) {δ : ℝ}
    (hlaw : AlgLawClose samp encView init (fun c => algSampleK kOpen (toC c)) δ) :
    BadA samp encView init (HeightsFriGood C (fun c => decH C WR L nLog (toC c)) rs Q Pq s)
      (algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 + δ) := by
  refine badA_of_algLaw oR samp encView init _ hlaw fun c hb => ?_
  refine heightsFriGood_of_not_bad C WR L nLog chal (toC c) (rs c) (Q c) (Pq c) (s c) hWR kN
    hN hk hn hDen (hsh c) fun h => ?_
  have h' : oR.val < 2 ^ (toC c).2.schedule.openChallenges.size := hoR ▸ h
  have := not_bad_algSampleOf oR (toC c) (hsize c) hb h'
  simp only [hoR] at this
  exact this

end Bound

/-! ## The law of one draw over uniform words -/

section Draw

open ChallengerUniform

theorem ind_eq_one {p : Prop} (h : p) : ind p = 1 := by
  unfold ind
  simp [h]

/-- The expectation of the indicator of an event is its probability. -/
theorem expect_ind_eq_prob {α : Type} {X : Type} {Y : X → Type} [DecidableEq X]
    [∀ x, Fintype (Y x)] (E : α → Prop) (c : OracleComp Y α) (l : Log Y) :
    expect (fun a _ => ind (E a)) c l = prob (fun a _ => E a) c l := rfl

/-- **A draw with point masses at most `A` and failure at most `ρ`**: the expectation of a test
`g` that reads a returned element through `emb` (and is at most `1` on failure) is at most
`A · Σ f + ρ`. -/
theorem expect_draw_le {α X : Type} [Fintype X] {c : OracleComp WordAns (Option (α × ℕ))}
    {l : Log WordAns} (emb : α → X) (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (g : Option (α × ℕ) → ℝ) (hg : ∀ a j, g (some (a, j)) = f (emb a)) (hgn : g none ≤ 1)
    {A ρ : ℝ} (hA : ∀ x, prob (fun r _ => r.map (fun p => emb p.1) = some x) c l ≤ A)
    (hρ : prob (fun r _ => r = none) c l ≤ ρ) :
    expect (fun r _ => g r) c l ≤ A * ∑ x, f x + ρ := by
  classical
  have hpt : ∀ (r : Option (α × ℕ)) (l' : Log WordAns), g r ≤
      ∑ x, f x * ind (r.map (fun p => emb p.1) = some x) + ind (r = none) := by
    intro r _
    rcases r with _ | ⟨a, j⟩
    · rw [ind_eq_one (rfl : (none : Option (α × ℕ)) = none)]
      have h0 : ∀ x, f x * ind ((none : Option (α × ℕ)).map (fun p => emb p.1) = some x) = 0 :=
        fun x => by
          rw [ind_of_not (p := (none : Option (α × ℕ)).map (fun p => emb p.1) = some x)
            (by simp), mul_zero]
      simp only [h0, Finset.sum_const_zero, zero_add]
      exact hgn
    · rw [hg, ind_of_not (p := (some (a, j) : Option (α × ℕ)) = none) (by simp), add_zero]
      rw [Finset.sum_eq_single (emb a)]
      · rw [ind_eq_one (p := (some (a, j) : Option (α × ℕ)).map (fun p => emb p.1) =
          some (emb a)) (by simp), mul_one]
      · intro x _ hx
        rw [ind_of_not (p := (some (a, j) : Option (α × ℕ)).map (fun p => emb p.1) = some x)
          (by simp only [Option.map_some, Option.some.injEq]; exact fun h => hx h.symm),
          mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  calc expect (fun r _ => g r) c l
      ≤ expect (fun r _ => ∑ x, f x * ind (r.map (fun p => emb p.1) = some x) +
          ind (r = none)) c l := expect_mono hpt c l
    _ = ∑ x, f x * prob (fun r _ => r.map (fun p => emb p.1) = some x) c l +
          prob (fun r _ => r = none) c l := by
        rw [expect_add, expect_finsetSum]
        simp only [expect_const_mul, expect_ind_eq_prob]
    _ ≤ ∑ x, f x * A + ρ := by
        refine add_le_add (Finset.sum_le_sum fun x _ => ?_) hρ
        exact mul_le_mul_of_nonneg_left (hA x) (hf0 x)
    _ = A * ∑ x, f x + ρ := by rw [← Finset.sum_mul, mul_comm]

/-- An event of a point of an injective reading has probability at most that of the point. -/
theorem prob_map_some_le {α X : Type} {c : OracleComp WordAns (Option (α × ℕ))}
    {l : Log WordAns} (emb : α → X) (hemb : Function.Injective emb) {A : ℝ} (hA0 : 0 ≤ A)
    (hpt : ∀ a, prob (fun r _ => r.map Prod.fst = some a) c l ≤ A) (x : X) :
    prob (fun r _ => r.map (fun p => emb p.1) = some x) c l ≤ A := by
  by_cases hx : ∃ a, emb a = x
  · obtain ⟨a, rfl⟩ := hx
    refine le_trans (prob_mono (fun r _ h => ?_) c l) (hpt a)
    rcases r with _ | ⟨b, j⟩
    · simp at h
    · simp only [Option.map_some, Option.some.injEq] at h ⊢
      exact hemb h
  · rw [prob_eq_zero_of_outcome fun r _ _ h => hx ?_]
    · exact hA0
    rcases r with _ | ⟨b, j⟩
    · simp at h
    · simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨b, h⟩

/-- **Rejection sampling of uniform words is uniform up to its failure probability**: for a
reading `emb` of `Goldilocks` into a type of `p` elements and a test `f` with values in `[0, 1]`
on it (and at most `1` on failure), the expectation is at most the uniform average of `f` plus
`rejectProb n`. -/
theorem expect_rejectM_le {X : Type} [Fintype X] (emb : Goldilocks → X)
    (hemb : Function.Injective emb) (hX : (Fintype.card X : ℝ) = (Goldilocks.order : ℝ))
    (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (g : Option (Goldilocks × ℕ) → ℝ)
    (hg : ∀ a j, g (some (a, j)) = f (emb a)) (hgn : g none ≤ 1) (n i : ℕ) (l : Log WordAns)
    (hl : FreshFrom i l) :
    expect (fun r _ => g r) (rejectM n i) l ≤ avg f + rejectProb n := by
  refine (expect_draw_le emb f hf0 g hg hgn
    (prob_map_some_le emb hemb (acceptProb_nonneg n)
      (fun a => le_of_eq (prob_rejectM_some a n i l hl)))
    (le_of_eq (prob_rejectM_none n i l hl))).trans ?_
  have hsum : 0 ≤ ∑ x, f x := Finset.sum_nonneg fun x _ => hf0 x
  have h1 : acceptProb n * ∑ x, f x ≤ avg f := by
    unfold avg
    rw [hX, div_eq_mul_inv, mul_comm (∑ x, f x)]
    exact mul_le_mul_of_nonneg_right ((acceptProb_le n).trans_eq (one_div _)) hsum
  linarith

/-- The failure probability of a draw that is rejection sampling followed by a continuation that
fails with probability at most `ε` from every fresh log. -/
theorem prob_none_bind_rejectM {β : Type} (k : Option (Goldilocks × ℕ) → OracleComp WordAns β)
    {bad : β → Prop} (hk : ∀ l', prob (fun r _ => bad r) (k none) l' ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hcont : ∀ b j l', FreshFrom j l' → prob (fun r _ => bad r) (k (some (b, j))) l' ≤ ε)
    (n i : ℕ) (l : Log WordAns) (hl : FreshFrom i l) :
    prob (fun r _ => bad r) ((rejectM n i).bind k) l ≤ rejectProb n + ε := by
  have hpt : ∀ r l', Outcome (rejectM n i) l r l' →
      prob (fun r _ => bad r) (k r) l' ≤ ind (r = none) + ε := by
    intro r l' hout
    rcases r with _ | ⟨b, j⟩
    · rw [ind_eq_one (rfl : (none : Option (Goldilocks × ℕ)) = none)]
      linarith [hk l']
    · rw [ind_of_not (p := (some (b, j) : Option (Goldilocks × ℕ)) = none) (by simp), zero_add]
      exact hcont b j l' (freshFrom_of_outcome_rejectM hl hout)
  calc prob (fun r _ => bad r) ((rejectM n i).bind k) l
      = expect (fun r l' => prob (fun r _ => bad r) (k r) l') (rejectM n i) l := by
        unfold prob
        rw [expect_bind]
    _ ≤ expect (fun r _ => ind (r = none) + ε) (rejectM n i) l := expect_mono_of_outcome hpt
    _ = rejectProb n + ε := by
        rw [expect_add, expect_const, expect_ind_eq_prob, prob_rejectM_none n i l hl]

/-- **Sampling a cubic-extension element fails with probability at most `3 · rejectProb n`.** -/
theorem prob_ext3M_none_le (n i : ℕ) (l : Log WordAns) (hl : FreshFrom i l) :
    prob (fun r _ => r = none) (ext3M n i) l ≤ 3 * rejectProb n := by
  have hR := rejectProb_nonneg n
  unfold ext3M
  refine (prob_none_bind_rejectM (ε := 2 * rejectProb n) _ (fun _ => prob_le_one _ _ _)
    (by positivity) (fun c0 i₁ l₁ hl₁ => ?_) n i l hl).trans (le_of_eq (by ring))
  refine (prob_none_bind_rejectM (ε := rejectProb n) _ (fun _ => prob_le_one _ _ _) hR
    (fun c1 i₂ l₂ hl₂ => ?_) n i₁ l₁ hl₁).trans (le_of_eq (by ring))
  refine (prob_none_bind_rejectM (ε := 0) _ (fun _ => prob_le_one _ _ _) le_rfl
    (fun c2 i₃ l₃ _ => ?_) n i₂ l₂ hl₂).trans (le_of_eq (by ring))
  refine le_of_eq (prob_eq_zero_of_outcome fun r _ h hr => ?_)
  obtain ⟨rfl, -⟩ := h
  exact Option.some_ne_none _ hr

/-- **Sampling a cubic-extension element from uniform words is uniform up to its failure
probability**: for a reading `emb` of `GoldilocksExt3` into a type of `p³` elements and a test
`f` with values in `[0, 1]` (at most `1` on failure), the expectation is at most the uniform
average of `f` plus `3 · rejectProb n`. -/
theorem expect_ext3M_le {X : Type} [Fintype X] (emb : GoldilocksExt3 → X)
    (hemb : Function.Injective emb)
    (hX : (Fintype.card X : ℝ) = (Goldilocks.order : ℝ) ^ 3) (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (g : Option (GoldilocksExt3 × ℕ) → ℝ) (hg : ∀ e j, g (some (e, j)) = f (emb e))
    (hgn : g none ≤ 1) (n i : ℕ) (l : Log WordAns) (hl : FreshFrom i l) :
    expect (fun r _ => g r) (ext3M n i) l ≤ avg f + 3 * rejectProb n := by
  have hA0 : 0 ≤ acceptProb n ^ 3 := pow_nonneg (acceptProb_nonneg n) 3
  refine (expect_draw_le emb f hf0 g hg hgn
    (prob_map_some_le emb hemb hA0 (fun e => le_of_eq (prob_ext3M_some e n i l hl)))
    (prob_ext3M_none_le n i l hl)).trans ?_
  have hsum : 0 ≤ ∑ x, f x := Finset.sum_nonneg fun x _ => hf0 x
  have hA : acceptProb n ^ 3 ≤ (1 / (Goldilocks.order : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (acceptProb_nonneg n) (acceptProb_le n) 3
  have h1 : acceptProb n ^ 3 * ∑ x, f x ≤ avg f := by
    unfold avg
    rw [hX, div_eq_mul_inv, mul_comm (∑ x, f x), ← inv_pow, ← one_div]
    exact mul_le_mul_of_nonneg_right hA hsum
  linarith

end Draw

/-! ## The byte challenger against uniform words -/

section ByteDraw

open ChallengerUniform

/-- **One base draw of the byte challenger is close to rejection sampling over uniform words**:
from a state that hashes next (empty output buffer, not exhausted) whose transcript query is not
in the log `l`, the expectation of every test with values in `[0, 1]` of the sampled element
exceeds its expectation under `rejectM n` over fresh uniform words by at most `δ l.length`.
The expected `δ m` is `⌈n / 4⌉ · (m + n) / 2^256`: the draw hashes at most `⌈n / 4⌉` times, a
fresh uniform digest gives four uniform words (`DigestWords.digestWords`), and a later hash
input, a fresh digest, is a key of the log with probability at most `(m + n) / 2^256`. -/
def BaseDrawClose (sep : DomainSep) (n : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ (s : ChallengerState) (l : Log ByteAns), s.output = [] → s.exhausted = false →
    l.dlookup (sep.transcriptInput s.input) = none →
    ∀ g : Option Goldilocks → ℝ, (∀ y, 0 ≤ g y) → (∀ y, g y ≤ 1) →
      expect (fun r _ => g (r.map Prod.fst)) (sampleBaseWithO sep n s) l ≤
        expect (fun r _ => g (r.map Prod.fst)) (rejectM n 0) [] + δ l.length

/-- **One extension draw of the byte challenger is close to `ext3M` over uniform words**, in the
sense of `BaseDrawClose` (a failed draw marks the state exhausted and is read as
`none`). The expected `δ m` is `3 · ⌈n / 4⌉ · (m + 3 n) / 2^256`. -/
def Ext3DrawClose (sep : DomainSep) (n : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ (s : ChallengerState) (l : Log ByteAns), s.output = [] → s.exhausted = false →
    l.dlookup (sep.transcriptInput s.input) = none →
    ∀ g : Option GoldilocksExt3 → ℝ, (∀ y, 0 ≤ g y) → (∀ y, g y ≤ 1) →
      expect (fun r _ => if r.2.exhausted then g none else g (some r.1)) (sampleExt3O sep s) l ≤
        expect (fun r _ => g (r.map Prod.fst)) (ext3M n 0) [] + δ l.length

end ByteDraw

end Cryptix.CertiFRI.P3.ByteZk
