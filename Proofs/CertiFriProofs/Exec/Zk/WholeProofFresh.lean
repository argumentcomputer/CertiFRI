import CertiFriProofs.Exec.Zk.WholeProofResiduals
import CertiFriP3.ZkFreshChecks

/-!
# Freshness of programmed runs, counted

A programmed run is fresh (`ProgFresh`) when none of its queries finds its key in the log. The
honest prover makes a number of queries that depends on the answers (the proof-of-work search
stops at the first witness, a base sample rejects a random number of words), so no fixed count
`N` is reached on almost every path, and the bound of `avg_not_progFresh_le` by the probability
that the log does not grow by `N` is of no use. Here the run counts its own queries.

* `withCount c`: `c` returning, with its result, the number of queries it made.
* `progRun_withCount`: the counted run has the result and the log of the run.
* `progFresh_iff_count`: a programmed run is fresh exactly when its log grows by the number of
  queries it made (each fresh query appends one entry, a repeated one none).
* `avg_not_progFresh_eq_count`: **the probability over `B` uniform answers that the programmed run
  repeats a query is the lazily sampled probability that the log does not grow by the count**,
  for a computation with at most `N ≤ B` queries.
* `realFresh_of_lazyCount`, `dummyFresh_of_lazyCount`: `RealFresh` and `DummyFresh` from that
  lazily sampled probability.

## Two conditions of freshness, as runnable checks

* `DimsFit H L hs`: every height group `h` of a committed tree has `h < H` and `2 ^ h ≤ L`, so the
  salt of every leaf is a coordinate of the uniform salt table `SaltRnd nF H L` (`tapeOf_eq`)
  rather than the default salt; checked by `dimsFitB`.
* `FixedSaltsDistinct hs`: the public salts `KeygenZk.preprocessedSalt h j` of the fixed tree, over
  the leaves of the height groups `hs`, are pairwise distinct, so no two fixed leaves have the same
  leaf input; checked by `fixedSaltsDistinctB` (the salts read as numbers, sorted, strictly
  increasing; the checks are in `CertiFriP3/ZkFreshChecks.lean`).
-/

namespace CertiFri.Zk.WholeProof

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 400000

open CertiFri CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Oracle.Program CertiFri.P3
open CertiFri.P3.ByteOracle
open CertiFri.P3.ByteZk (progRun progRun_queryBind_of_lookup expect_eq_avg_progRun)
open CertiFri.Zk.HidingProver
open CertiFri.Zk.HidingHeights
open Polynomial

/-! ## Counted runs -/

section Count

universe u v w

variable {X : Type u} {Ans : Type v} [DecidableEq X] [Inhabited Ans]

/-- `c`, returning with its result the number of queries it made. -/
def withCount {α : Type w} :
    OracleComp (fun _ : X => Ans) α → OracleComp (fun _ : X => Ans) (α × ℕ)
  | .pure a => .pure (a, 0)
  | .queryBind x k => .queryBind x fun y => (withCount (k y)).bind fun p => .pure (p.1, p.2 + 1)

/-- The counted run has the result and the log of the run. -/
theorem progRun_withCount {α : Type w} (c : OracleComp (fun _ : X => Ans) α) :
    ∀ (l : Log (fun _ : X => Ans)) (ω : List Ans),
      (progRun (withCount c) l ω).1.1 = (progRun c l ω).1 ∧
        (progRun (withCount c) l ω).2 = (progRun c l ω).2 := by
  induction c with
  | pure a => exact fun _ _ => ⟨rfl, rfl⟩
  | queryBind x k ih =>
    intro l ω
    rw [withCount]
    cases hx : l.dlookup x with
    | some y =>
      rw [progRun_queryBind_of_lookup hx, progRun_queryBind_of_lookup hx, progRun_bind_pure]
      exact ih y l ω
    | none =>
      rw [progRun_queryBind_fresh' hx, progRun_queryBind_fresh' hx, progRun_bind_pure]
      exact ih _ _ _

/-- **A programmed run is fresh exactly when its log grows by the number of its queries**; the
log never grows by more. -/
theorem progFresh_iff_count {α : Type w} (c : OracleComp (fun _ : X => Ans) α) :
    ∀ (l : Log (fun _ : X => Ans)) (ω : List Ans),
      (progRun c l ω).2.length ≤ l.length + (progRun (withCount c) l ω).1.2 ∧
        (ProgFresh c l ω ↔
          (progRun c l ω).2.length = l.length + (progRun (withCount c) l ω).1.2) := by
  induction c with
  | pure a => exact fun l _ => ⟨Nat.le_add_right _ _, ⟨fun _ => rfl, fun _ => trivial⟩⟩
  | queryBind x k ih =>
    intro l ω
    rw [withCount]
    cases hx : l.dlookup x with
    | some y =>
      rw [progRun_queryBind_of_lookup hx, progRun_queryBind_of_lookup hx, progRun_bind_pure]
      obtain ⟨h1, -⟩ := ih y l ω
      dsimp only
      refine ⟨by omega, ⟨fun h => ?_, fun h => ?_⟩⟩
      · obtain ⟨hn, -⟩ := h
        rw [hx] at hn
        cases hn
      · omega
    | none =>
      rw [progRun_queryBind_fresh' hx, progRun_queryBind_fresh' hx, progRun_bind_pure]
      obtain ⟨h1, h2⟩ := ih (ω.headD default) (l ++ [⟨x, ω.headD default⟩]) ω.tail
      simp only [List.length_append, List.length_singleton] at h1 h2
      dsimp only
      refine ⟨by omega, ⟨fun h => ?_, fun h => ⟨hx, h2.mpr (by omega)⟩⟩⟩
      obtain ⟨-, hk⟩ := h
      have := h2.mp hk
      omega

omit [DecidableEq X] [Inhabited Ans] in
theorem queryBound_withCount {α : Type w} (c : OracleComp (fun _ : X => Ans) α) :
    ∀ {N : ℕ}, c.QueryBound N → (withCount c).QueryBound N := by
  induction c with
  | pure a => exact fun _ => queryBound_pure _ _
  | queryBind x k ih =>
    intro N h
    cases N with
    | zero => exact absurd h (queryBound_queryBind_zero (Y := fun _ : X => Ans) x k)
    | succ n =>
      rw [withCount]
      exact fun y => (ih y (h y)).bind fun _ => queryBound_pure _ 0

/-- **Stream freshness from lazily sampled freshness, counted.** For a computation with at most
`N ≤ B` queries, the probability over `B` uniform answers that the programmed run repeats a query
is the lazily sampled probability that the log does not grow by the number of queries made. -/
theorem avg_not_progFresh_eq_count [Fintype Ans] {α : Type w}
    (c : OracleComp (fun _ : X => Ans) α) {N B : ℕ} (hc : c.QueryBound N) (hNB : N ≤ B)
    (l : Log (fun _ : X => Ans)) :
    avg (fun ω : Fin B → Ans => DecodeZk.ind (¬ ProgFresh c l (List.ofFn ω))) =
      prob (fun r l' => l'.length ≠ l.length + r.2) (withCount c) l := by
  unfold prob
  rw [expect_eq_avg_progRun _ (withCount c) N B (queryBound_withCount c hc) hNB l]
  congr 1
  funext ω
  obtain ⟨-, hiff⟩ := progFresh_iff_count c l (List.ofFn ω)
  obtain ⟨-, hlog⟩ := progRun_withCount c l (List.ofFn ω)
  rw [hlog]
  by_cases hf : ProgFresh c l (List.ofFn ω)
  · rw [DecodeZk.ind_of_not (not_not.mpr hf)]
    have he := hiff.mp hf
    simp [he]
  · have he : ¬ ((progRun c l (List.ofFn ω)).2.length =
        l.length + (progRun (withCount c) l (List.ofFn ω)).1.2) := fun h => hf (hiff.mpr h)
    unfold DecodeZk.ind
    simp [hf, he]

end Count

/-! ## `RealFresh` and `DummyFresh` from counted lazy sampling -/

section Lazy

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- **`RealFresh` from counted lazily sampled freshness.** If the whole prover makes at most
`N ≤ B` queries and, under the premises, its lazily sampled run from the empty log ends with a log
shorter than its number of queries with average probability at most `ε`, then `RealFresh … ε`. -/
theorem realFresh_of_lazyCount (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) {N : ℕ} {ε : ℝ}
    (hq : WholeQueryBound C pk fuel algOf nF H L N) (hNB : N ≤ B)
    (hlazy : ∀ cl wt, CompPremises C claimsOf pk fuel algOf dummy toC dec V lay pub cl wt →
      avg (fun ρ : Rand C WR × SaltRnd nF H L =>
        prob (fun r l' => l'.length ≠ r.2)
          (withCount (wholeProve C pk fuel algOf nF H L cl wt ρ)) []) ≤ ε) :
    RealFresh C claimsOf pk fuel algOf dummy toC dec V lay pub nF H L B ε := by
  intro cl wt hprem
  refine le_trans ?_ (hlazy cl wt hprem)
  refine (avg_swap3 (fun (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) =>
    DecodeZk.ind (¬ ProgFresh (wholeProve C pk fuel algOf nF H L cl wt (r, σ)) []
      (List.ofFn ω)))).symm.trans_le (avg_mono fun ρ => ?_)
  obtain ⟨r, σ⟩ := ρ
  have := avg_not_progFresh_eq_count (wholeProve C pk fuel algOf nF H L cl wt (r, σ))
    (hq cl wt (r, σ)) hNB []
  simp only [List.length_nil, zero_add] at this
  exact this.le

/-- **`DummyFresh` from counted lazily sampled freshness.** -/
theorem dummyFresh_of_lazyCount (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg) {N : ℕ} {ε : ℝ}
    (hq : ∀ cl (σ : SaltRnd nF H L),
      (hidingSingleProve pk dummy (saltsOf σ) cl fuel).QueryBound N) (hNB : N ≤ B)
    (hlazy : ∀ cl, avg (fun σ : SaltRnd nF H L =>
      prob (fun r l' => l'.length ≠ r.2)
        (withCount (hidingSingleProve pk dummy (saltsOf σ) cl fuel)) []) ≤ ε) :
    DummyFresh pk fuel dummy nF H L B ε := by
  intro cl
  refine le_trans ?_ (hlazy cl)
  refine (avg_prod _).trans_le (avg_mono fun σ => ?_)
  have := avg_not_progFresh_eq_count (hidingSingleProve pk dummy (saltsOf σ) cl fuel) (hq cl σ)
    hNB []
  simp only [List.length_nil, zero_add] at this
  exact this.le

/-- The expected freshness loss of a run with `LS` salted queries and `M` queries in all: a salted
query hits a key already present with probability at most `M / 2 ^ 128` (its salt is uniform
and unseen), any other query starts with an answer digest not seen before it, which a later key
repeats with probability at most `M / 2 ^ 256`. -/
noncomputable def freshLoss (LS M : ℕ) : ℝ :=
  (LS : ℝ) * ((M : ℝ) / 2 ^ 128) + (M : ℝ) ^ 2 / 2 ^ 256

/-- **Counted lazily sampled freshness at the loss `ε`**: run from the log `l` against a lazily
sampled oracle, `c` ends with a log that did not grow by its number of queries (some query found
its key) with probability at most `ε`. With `ε = freshLoss LS M` for the memoized prover on a
generated key, under `DimsFit` of its trees in the salt table and `FixedSaltsDistinct` of the fixed
tree, this is the hypothesis `hlazy` of `realFresh_of_lazyCount` and `dummyFresh_of_lazyCount`. -/
def LazyCountFresh {α : Type} (c : OracleComp ByteAns α) (l : Log ByteAns) (ε : ℝ) : Prop :=
  prob (fun r l' => l'.length ≠ l.length + r.2) (withCount c) l ≤ ε

end Lazy

/-! ## The salts of committed trees -/

section Checks

open CertiFri.P3.ZkFreshChecks

/-- Every height group `h` of `hs` has `h < H` and at most `L` rows. -/
def DimsFit (H L : ℕ) (hs : List ℕ) : Prop :=
  ∀ h ∈ hs, h < H ∧ 2 ^ h ≤ L

theorem dimsFit_of_check {H L : ℕ} {hs : List ℕ} (h : dimsFitB H L hs = true) :
    DimsFit H L hs := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using this

/-- Inside the table, the salt tape reads the uniform salt. -/
theorem tapeOf_eq {H L : ℕ} (σt : Fin H → Fin L → Wire.Salt) {h j : ℕ} (hh : h < H)
    (hj : j < L) : tapeOf σt h j = σt ⟨h, hh⟩ ⟨j, hj⟩ := by
  simp [tapeOf, hh, hj]

/-- **With fitting dimensions every leaf salt is a uniform salt**: the leaf `j < 2 ^ h` of a
height group `h` of `hs` has the salt at coordinate `(h, j)` of the table. -/
theorem tapeOf_of_dimsFit {H L : ℕ} {hs : List ℕ} (hfit : DimsFit H L hs)
    (σt : Fin H → Fin L → Wire.Salt) {h j : ℕ} (hh : h ∈ hs) (hj : j < 2 ^ h) :
    ∃ (ih : Fin H) (jh : Fin L), ih.val = h ∧ jh.val = j ∧ tapeOf σt h j = σt ih jh := by
  obtain ⟨h1, h2⟩ := hfit h hh
  exact ⟨⟨h, h1⟩, ⟨j, by omega⟩, rfl, rfl, tapeOf_eq σt h1 (by omega)⟩

/-- **The public salts of the fixed tree are pairwise distinct** over the leaves of `hs`. -/
def FixedSaltsDistinct (hs : List ℕ) : Prop :=
  (fixedSalts hs).Nodup

theorem pairwise_of_strictAsc : ∀ l : List ℕ, strictAsc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: t, h => by
    simp only [strictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_strictAsc (b :: t) h.2
    refine List.Pairwise.cons (fun x hx => ?_) ih
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

theorem fixedSaltsDistinct_of_check {hs : List ℕ} (h : fixedSaltsDistinctB hs = true) :
    FixedSaltsDistinct hs := by
  have hp := pairwise_of_strictAsc _ h
  have hnd : (((fixedSalts hs).map saltKey).mergeSort (fun a b => decide (a ≤ b))).Nodup :=
    hp.imp fun hab => ne_of_lt hab
  have hk := (List.mergeSort_perm ((fixedSalts hs).map saltKey)
    (fun a b => decide (a ≤ b))).nodup_iff.mp hnd
  exact List.Nodup.of_map saltKey hk

end Checks

end CertiFri.Zk.WholeProof
