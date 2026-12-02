import CertiFriProofs.Exec.Zk.WholeProofZk

/-!
# The hybrid step of whole-proof zero knowledge

`SaltedFsComposition` (`WholeProofZk.lean`) compares the lazily sampled honest prover
`wholeProve` with the programming simulator `wholeProofSim`. This file proves it from smaller
statements about programmed runs (`progRun`, fresh queries answered by a stream `ω`).

## Programmed runs

* `outcome_progRun`: a programmed run is an outcome of the lazily sampled run.
* `progRun_fst_eq_run`: **the result of a programmed run is the run against the oracle of its
  own final log**, for every run (a repeated query reads the logged answer, which is the first
  entry of its key). `progRun_hidingSingleProve`: the bytes of the programmed honest run are
  `Wire.encodeZkSingle (hidingSingleProofOf G …)` with `G = logOracle` of its log, the oracle
  whose challenges `streamChal` reads.
* `ProgFresh c l ω`: every query of the programmed run is fresh. `streamRun_eq_progRun` (with
  fresh queries, the stream run, which answers every query from the stream, is the programmed
  run) and `avg_not_progFresh_le` (the stream probability of a repeated query is at most the
  lazily sampled probability that the final log is shorter than `N` new entries, the form of
  `avg_prob_notFresh_mmcs`).

## Hidden keys

`abs_avg_accept_sub_le`: two families of outputs whose proofs agree and whose logs agree with a
common middle log outside hidden keys, except on a bad event, are separated by every
distinguisher by at most the bad probability plus the probabilities that the distinguisher,
run from the middle log, queries a hidden key.

## The composition

* `saltedFsComposition_of_layHybrid`: `SaltedFsComposition … εfs` from a query bound `N ≤ B`
  of the prover and `LayHybridClose … εfs`, the hybrid that replaces the honest algebraic part
  `algOf wt r` by the layout `lay c (realView … r)` of its own view at the challenges `c` of
  the stream run on `dummy`. The lazily sampled prover is its programmed run on `B` uniform
  answers (`expect_eq_avg_progRun`); the layout run of the honest view and the simulator differ
  only in the law of the view, by at most `g (toC c)` (`AlgGapLe`).
* `layHybridClose_of_parts`: `LayHybridClose` from three freshness bounds (`RealFresh`,
  `DummyFresh`, `LayoutFresh`), the deterministic agreement of fresh runs (`FreshAgree`) and the
  hidden-key bound (`HiddenUnhit`).
* `saltedFsComposition_of_parts`: the two composed.
* `realFresh_of_lazy`, `dummyFresh_of_lazy`: the freshness bounds of the runs whose algebraic
  part does not depend on the answers, from lazily sampled freshness bounds.
-/

namespace CertiFri.Zk.WholeProof

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 400000

open CertiFri CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Oracle.Program CertiFri.P3
open CertiFri.P3.ByteOracle
open CertiFri.P3.ByteZk (progRun progRun_pure progRun_queryBind_of_lookup
  progRun_queryBind_of_fresh expect_eq_avg_progRun)
open CertiFri.Zk.HidingProver
open CertiFri.Zk.HidingHeights
open Polynomial

/-! ## Programmed runs -/

section ProgRun

universe u v w w'

variable {X : Type u} {Ans : Type v} {α : Type w} [DecidableEq X] [Inhabited Ans]

theorem progRun_queryBind_of_fresh_nil {x : X} {l : Log (fun _ : X => Ans)}
    (h : l.dlookup x = none) (k : Ans → OracleComp (fun _ : X => Ans) α) :
    progRun (.queryBind x k) l [] = progRun (k default) (l ++ [⟨x, default⟩]) [] := by
  simp only [progRun, h]

/-- A programmed run is an outcome of the lazily sampled run. -/
theorem outcome_progRun (c : OracleComp (fun _ : X => Ans) α) :
    ∀ (l : Log (fun _ : X => Ans)) (ω : List Ans),
      Outcome c l (progRun c l ω).1 (progRun c l ω).2 := by
  induction c with
  | pure a => exact fun l ω => ⟨rfl, rfl⟩
  | queryBind x k ih =>
    intro l ω
    cases hx : l.dlookup x with
    | some y =>
      rw [progRun_queryBind_of_lookup hx, outcome_queryBind_of_lookup hx]
      exact ih y l ω
    | none =>
      rw [outcome_queryBind_of_fresh hx]
      cases ω with
      | nil =>
        rw [progRun_queryBind_of_fresh_nil hx]
        exact ⟨default, ih default _ []⟩
      | cons y ω =>
        rw [progRun_queryBind_of_fresh hx]
        exact ⟨y, ih y _ ω⟩

/-- **The programmed run is the run against the oracle of its log.** The result of
`progRun c l ω` is the result of `c` against the function its final log defines, completed by
any `f`: a query found in the log reads the logged answer, a fresh one appends the answer it
gets, and a key's first entry is the answer the function gives. -/
theorem progRun_fst_eq_run (c : OracleComp (fun _ : X => Ans) α) (l : Log (fun _ : X => Ans))
    (ω : List Ans) (f : X → Ans) :
    (progRun c l ω).1 = c.run (Log.toFun (progRun c l ω).2 f) :=
  ((outcome_progRun c l ω).run_toFun f).symm

/-- A programmed run appends at most the query bound to the log. -/
theorem progRun_length_le {c : OracleComp (fun _ : X => Ans) α} {N : ℕ} (hc : c.QueryBound N)
    (l : Log (fun _ : X => Ans)) (ω : List Ans) :
    (progRun c l ω).2.length ≤ l.length + N :=
  (outcome_progRun c l ω).length_le hc

/-- A programmed run followed by a function of its result. -/
theorem progRun_bind_pure {β : Type w'} (c : OracleComp (fun _ : X => Ans) α) (g : α → β) :
    ∀ (l : Log (fun _ : X => Ans)) (ω : List Ans),
      progRun (c.bind fun a => .pure (g a)) l ω = (g (progRun c l ω).1, (progRun c l ω).2) := by
  induction c with
  | pure a => exact fun l ω => rfl
  | queryBind x k ih =>
    intro l ω
    rw [queryBind_bind]
    cases hx : l.dlookup x with
    | some y =>
      rw [progRun_queryBind_of_lookup hx, progRun_queryBind_of_lookup hx]
      exact ih y l ω
    | none =>
      cases ω with
      | nil =>
        rw [progRun_queryBind_of_fresh_nil hx, progRun_queryBind_of_fresh_nil hx]
        exact ih default _ []
      | cons y ω =>
        rw [progRun_queryBind_of_fresh hx, progRun_queryBind_of_fresh hx]
        exact ih y _ ω

/-- Every query of the programmed run `progRun c l ω` is fresh: none finds its key in the log. -/
def ProgFresh : OracleComp (fun _ : X => Ans) α → Log (fun _ : X => Ans) → List Ans → Prop
  | .pure _, _, _ => True
  | .queryBind x k, l, ω => l.dlookup x = none ∧
      ProgFresh (k (ω.headD default)) (l ++ [⟨x, ω.headD default⟩]) ω.tail

/-- **With fresh queries the stream run is the programmed run**: the stream run answers every
query, fresh or not, by the next answer of the stream, the programmed run only the fresh ones. -/
theorem streamRun_eq_progRun [Fintype Ans] (c : OracleComp (fun _ : X => Ans) α) :
    ∀ (l : Log (fun _ : X => Ans)) (ω : List Ans), ProgFresh c l ω →
      streamRun default c ω l = progRun c l ω := by
  induction c with
  | pure a => exact fun l ω _ => rfl
  | queryBind x k ih =>
    intro l ω hf
    obtain ⟨hx, hk⟩ := hf
    cases ω with
    | nil =>
      rw [progRun_queryBind_of_fresh_nil hx]
      exact ih default _ [] hk
    | cons y ω =>
      rw [progRun_queryBind_of_fresh hx]
      exact ih y _ ω hk

/-- A programmed run with at most `N` queries that appends `N` entries has fresh queries only:
the log grows by one entry at each fresh query and by none at a repeated one. -/
theorem progFresh_of_length {c : OracleComp (fun _ : X => Ans) α} :
    ∀ {N : ℕ}, c.QueryBound N → ∀ (l : Log (fun _ : X => Ans)) (ω : List Ans),
      (progRun c l ω).2.length = l.length + N → ProgFresh c l ω := by
  induction c with
  | pure a => exact fun _ _ _ _ => trivial
  | queryBind x k ih =>
    intro N hc l ω hlen
    cases N with
    | zero => exact absurd hc (queryBound_queryBind_zero (Y := fun _ : X => Ans) x k)
    | succ M =>
      cases hx : l.dlookup x with
      | some y =>
        rw [progRun_queryBind_of_lookup hx] at hlen
        have := progRun_length_le (hc y) l ω
        omega
      | none =>
        refine ⟨hx, ?_⟩
        cases ω with
        | nil =>
          rw [progRun_queryBind_of_fresh_nil hx] at hlen
          show ProgFresh (k default) (l ++ [⟨x, default⟩]) []
          refine ih default (hc default) _ [] ?_
          simp only [List.length_append, List.length_singleton] at hlen ⊢
          omega
        | cons y ω =>
          rw [progRun_queryBind_of_fresh hx] at hlen
          show ProgFresh (k y) (l ++ [⟨x, y⟩]) ω
          refine ih y (hc y) _ ω ?_
          simp only [List.length_append, List.length_singleton] at hlen ⊢
          omega

/-- **Stream freshness from lazily sampled freshness.** For a computation with at most `N ≤ B`
queries, the probability over `B` uniform answers that the programmed run repeats a query is at
most the lazily sampled probability that the run does not append `N` entries to the log. -/
theorem avg_not_progFresh_le [Fintype Ans] (c : OracleComp (fun _ : X => Ans) α) {N B : ℕ}
    (hc : c.QueryBound N) (hNB : N ≤ B) (l : Log (fun _ : X => Ans)) :
    avg (fun ω : Fin B → Ans => DecodeZk.ind (¬ ProgFresh c l (List.ofFn ω))) ≤
      prob (fun _ l' => l'.length ≠ l.length + N) c l := by
  unfold prob
  rw [expect_eq_avg_progRun _ c N B hc hNB l]
  refine avg_mono fun ω => ?_
  by_cases hf : ProgFresh c l (List.ofFn ω)
  · rw [DecodeZk.ind_of_not (not_not.mpr hf)]
    split <;> norm_num
  · have hne : (progRun c l (List.ofFn ω)).2.length ≠ l.length + N := fun h =>
      hf (progFresh_of_length hc l _ h)
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
    unfold DecodeZk.ind
    split <;> norm_num

end ProgRun

/-! ## The programmed honest run -/

section Honest

/-- **The programmed honest run reads one oracle.** The bytes of the programmed run of
`hidingSingleProve` are the encoding of `hidingSingleProofOf G`, for `G` the oracle of its log;
`streamChal` reads its challenges `runChalOf G` from the same oracle. -/
theorem progRun_hidingSingleProve (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (cl : ByteZk.Claims) (fuel : ℕ) (l : Log ByteAns) (ω : List Digest) :
    progRun (hidingSingleProve pk alg salts cl fuel) l ω =
      (Wire.encodeZkSingle (hidingSingleProofOf
          (logOracle (progRun (hidingSingleProofO pk alg salts cl fuel) l ω).2) pk alg salts cl
          fuel),
        (progRun (hidingSingleProofO pk alg salts cl fuel) l ω).2) := by
  unfold hidingSingleProve
  rw [progRun_bind_pure]
  congr 2
  rw [progRun_fst_eq_run _ l ω (fun _ => default), run_hidingSingleProofO]
  rfl

/-- The challenges of the stream run are those of its programmed log. -/
theorem streamChal_eq {nF H L B : ℕ} (pk : ProvingKey) (fuel : ℕ) (alg : HidingAlg)
    (cl : ByteZk.Claims) (σ : SaltRnd nF H L) (ω : Fin B → Digest) :
    streamChal pk fuel alg cl σ ω =
      runChalOf (logOracle (progRun (hidingSingleProve pk alg (saltsOf σ) cl fuel) []
        (List.ofFn ω)).2) pk alg (saltsOf σ) cl fuel := by
  rw [progRun_hidingSingleProve]
  rfl

end Honest

/-! ## Averages -/

section Avg

/-- The average of a function of one coordinate of a uniform family is its uniform average. -/
theorem avg_pi_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)] (i : ι) (f : F i → ℝ) :
    avg (fun ρ : (∀ j, F j) => f (ρ i)) = avg f := by
  rw [← avg_equiv (Equiv.piSplitAt i F).symm (fun ρ => f (ρ i)), avg_prod]
  have e : ∀ a : F i, avg (fun b : ∀ j : {j // j ≠ i}, F j =>
      f ((Equiv.piSplitAt i F).symm (a, b) i)) = f a := fun a => by
    have h : ∀ b : ∀ j : {j // j ≠ i}, F j, (Equiv.piSplitAt i F).symm (a, b) i = a := fun b =>
      congrArg Prod.fst ((Equiv.piSplitAt i F).apply_symm_apply (a, b))
    simp only [h]
    exact avg_const _
  exact congrArg avg (funext e)

/-- Three averages, regrouped. -/
theorem avg_swap3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    avg (fun p : A × B => avg (fun c => f p.1 p.2 c)) =
      avg (fun q : B × C => avg (fun a => f a q.1 q.2)) :=
  calc _ = avg (fun a => avg (fun b => avg (fun c => f a b c))) :=
        avg_prod (fun p : A × B => avg (fun c => f p.1 p.2 c))
    _ = avg (fun b => avg (fun a => avg (fun c => f a b c))) :=
        avg_comm (fun a b => avg (fun c => f a b c))
    _ = avg (fun b => avg (fun c => avg (fun a => f a b c))) :=
        congrArg avg (funext fun b => avg_comm (fun a c => f a b c))
    _ = _ := (avg_prod (fun q : B × C => avg (fun a => f a q.1 q.2))).symm

end Avg

/-! ## Hidden keys -/

section Hidden

universe u v

variable {X : Type u} {Y : X → Type v} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]

/-- **Logs that agree with a middle log outside hidden keys.** If `A₁` and `A₂` agree with `M`
outside the keys `H₁`, resp. `H₂`, a distinguisher accepts from them with probabilities within
the probabilities that, run from `M`, it ends with a key of `H₁`, resp. `H₂`, in its log. -/
theorem abs_expect_accept_sub_le {Pf : Type*} (D : Pf → OracleComp Y Bool) (π : Pf)
    (A₁ A₂ M : Log Y) (H₁ H₂ : X → Prop) (h₁ : ∀ x, ¬ H₁ x → A₁.dlookup x = M.dlookup x)
    (h₂ : ∀ x, ¬ H₂ x → A₂.dlookup x = M.dlookup x) :
    |expect accept (D π) A₁ - expect accept (D π) A₂| ≤
      prob (fun _ L => ∃ x ∈ L.keys, H₁ x) (D π) M +
        prob (fun _ L => ∃ x ∈ L.keys, H₂ x) (D π) M := by
  have g0 : ∀ b : Bool, (0 : ℝ) ≤ if b then 1 else 0 := fun b => by split <;> norm_num
  have g1 : ∀ b : Bool, (if b then (1 : ℝ) else 0) ≤ 1 := fun b => by split <;> norm_num
  have e₁ := abs_expect_agree_sub_le_prob (g := fun b : Bool => if b then (1 : ℝ) else 0)
    g0 g1 A₁ M H₁ h₁ (D π) []
  have e₂ := abs_expect_agree_sub_le_prob (g := fun b : Bool => if b then (1 : ℝ) else 0)
    g0 g1 A₂ M H₂ h₂ (D π) []
  simp only [List.append_nil] at e₁ e₂
  have e₁' : |expect accept (D π) A₁ - expect accept (D π) M| ≤
      prob (fun _ L => ∃ x ∈ L.keys, H₁ x) (D π) M := e₁
  have e₂' : |expect accept (D π) A₂ - expect accept (D π) M| ≤
      prob (fun _ L => ∃ x ∈ L.keys, H₂ x) (D π) M := e₂
  rw [abs_sub_comm] at e₂'
  exact (abs_sub_le _ _ _).trans (add_le_add e₁' e₂')

/-- **Two families of outputs that agree outside hidden keys.** Over a finite space `Ω`, if on
the event `Good` the two outputs carry the same proof and logs that agree with the middle log
`M s` outside the keys `H₁ s`, resp. `H₂ s`, every distinguisher accepts with average
probabilities within the probability of `¬ Good` plus the average probability that, run on the
second proof from `M s`, it ends with a hidden key in its log. -/
theorem abs_avg_accept_sub_le {Ω Pf : Type*} [Fintype Ω] (D : Pf → OracleComp Y Bool)
    (o₁ o₂ : Ω → Pf × Log Y) (M : Ω → Log Y) (H₁ H₂ : Ω → X → Prop) (Good : Ω → Prop)
    (hag : ∀ s, Good s → (o₁ s).1 = (o₂ s).1 ∧
      (∀ x, ¬ H₁ s x → (o₁ s).2.dlookup x = (M s).dlookup x) ∧
      (∀ x, ¬ H₂ s x → (o₂ s).2.dlookup x = (M s).dlookup x)) :
    |avg (fun s => expect accept (D (o₁ s).1) (o₁ s).2) -
        avg (fun s => expect accept (D (o₂ s).1) (o₂ s).2)| ≤
      avg (fun s => DecodeZk.ind (¬ Good s)) +
        avg (fun s => prob (fun _ L => ∃ x ∈ L.keys, H₁ s x) (D (o₂ s).1) (M s) +
          prob (fun _ L => ∃ x ∈ L.keys, H₂ s x) (D (o₂ s).1) (M s)) := by
  rw [← avg_add]
  refine (abs_avg_sub_le_avg _ _).trans (avg_mono fun s => ?_)
  have p₁ := prob_nonneg (fun _ L => ∃ x ∈ L.keys, H₁ s x) (D (o₂ s).1) (M s)
  have p₂ := prob_nonneg (fun _ L => ∃ x ∈ L.keys, H₂ s x) (D (o₂ s).1) (M s)
  by_cases hg : Good s
  · obtain ⟨hπ, h₁, h₂⟩ := hag s hg
    rw [DecodeZk.ind_of_not (not_not.mpr hg), zero_add, hπ]
    exact abs_expect_accept_sub_le D (o₂ s).1 _ _ (M s) (H₁ s) (H₂ s) h₁ h₂
  · have hi : DecodeZk.ind (¬ Good s) = 1 := by unfold DecodeZk.ind; simp [hg]
    rw [hi]
    have a0 := expect_nonneg_of accept_nonneg (D (o₁ s).1) (o₁ s).2
    have a1 := expect_le_one_of accept_le_one (D (o₁ s).1) (o₁ s).2
    have b0 := expect_nonneg_of accept_nonneg (D (o₂ s).1) (o₂ s).2
    have b1 := expect_le_one_of accept_le_one (D (o₂ s).1) (o₂ s).2
    rw [abs_le]
    constructor <;> linarith

/-- `abs_avg_accept_sub_le` over a product space, as iterated averages. -/
theorem abs_avg_accept_sub_le₂ {Ω₁ Ω₂ Pf : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (D : Pf → OracleComp Y Bool) (o₁ o₂ : Ω₁ → Ω₂ → Pf × Log Y) (M : Ω₁ → Ω₂ → Log Y)
    (H₁ H₂ : Ω₁ → Ω₂ → X → Prop) (Good : Ω₁ → Ω₂ → Prop)
    (hag : ∀ a b, Good a b → (o₁ a b).1 = (o₂ a b).1 ∧
      (∀ x, ¬ H₁ a b x → (o₁ a b).2.dlookup x = (M a b).dlookup x) ∧
      (∀ x, ¬ H₂ a b x → (o₂ a b).2.dlookup x = (M a b).dlookup x)) :
    |avg (fun a => avg (fun b => expect accept (D (o₁ a b).1) (o₁ a b).2)) -
        avg (fun a => avg (fun b => expect accept (D (o₂ a b).1) (o₂ a b).2))| ≤
      avg (fun a => avg (fun b => DecodeZk.ind (¬ Good a b))) +
        avg (fun a => avg (fun b =>
          prob (fun _ L => ∃ x ∈ L.keys, H₁ a b x) (D (o₂ a b).1) (M a b) +
            prob (fun _ L => ∃ x ∈ L.keys, H₂ a b x) (D (o₂ a b).1) (M a b))) := by
  have h := abs_avg_accept_sub_le D (fun s : Ω₁ × Ω₂ => o₁ s.1 s.2) (fun s => o₂ s.1 s.2)
    (fun s => M s.1 s.2) (fun s => H₁ s.1 s.2) (fun s => H₂ s.1 s.2) (fun s => Good s.1 s.2)
    (fun s hs => hag s.1 s.2 hs)
  simpa only [avg_prod] using h

end Hidden

/-- The indicator of a failed conjunction, averaged: the union bound. -/
theorem avg_ind_and3_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (p q r : Ω₁ → Ω₂ → Prop) {a b c : ℝ}
    (hp : avg (fun x => avg (fun y => DecodeZk.ind (¬ p x y))) ≤ a)
    (hq : avg (fun x => avg (fun y => DecodeZk.ind (¬ q x y))) ≤ b)
    (hr : avg (fun x => avg (fun y => DecodeZk.ind (¬ r x y))) ≤ c) :
    avg (fun x => avg (fun y => DecodeZk.ind (¬ (p x y ∧ q x y ∧ r x y)))) ≤ a + b + c := by
  have hpt : ∀ x y, DecodeZk.ind (¬ (p x y ∧ q x y ∧ r x y)) ≤
      DecodeZk.ind (¬ p x y) + DecodeZk.ind (¬ q x y) + DecodeZk.ind (¬ r x y) := fun x y => by
    refine (DecodeZk.ind_mono fun h => ?_).trans
      ((DecodeZk.ind_or_le _ _).trans (add_le_add (DecodeZk.ind_or_le _ _) le_rfl))
    by_cases hx : p x y
    · by_cases hy : q x y
      · exact Or.inr fun hz => h ⟨hx, hy, hz⟩
      · exact Or.inl (Or.inr hy)
    · exact Or.inl (Or.inl hx)
  refine (avg_mono fun x => avg_mono fun y => hpt x y).trans ?_
  simp only [avg_add]
  linarith

/-! ## The runs of the hybrid -/

section Runs

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- The programmed run of the whole prover on the algebraic randomness `r`, the salts `σ` and the
answers `ω`. -/
def realRun (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (cl : ByteZk.Claims) (wt : Wit n w P)
    (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) : ByteArray × Log ByteAns :=
  progRun (wholeProve C pk fuel algOf nF H L cl wt (r, σ)) [] (List.ofFn ω)

/-- The layout of the honest view: `lay c` of the honest view of `wt` under `r` at the record
`toC c`, for `c` the challenges of the stream run on `dummy`. -/
noncomputable def layAlg (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey)
    (fuel : ℕ) (dummy : HidingAlg) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (cl : ByteZk.Claims)
    (wt : Wit n w P) (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) : HidingAlg :=
  lay (streamChal pk fuel dummy cl σ ω)
    (realView C (dec (toC (streamChal pk fuel dummy cl σ ω)))
      (V (toC (streamChal pk fuel dummy cl σ ω))) wt.1 wt.2 r)

/-- The programmed run of the honest code on the layout of the honest view. -/
noncomputable def layRun (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey)
    (fuel : ℕ) (dummy : HidingAlg) (toC : RunChal → Cf) (dec : Cf → HChal C WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg) (cl : ByteZk.Claims)
    (wt : Wit n w P) (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) :
    ByteArray × Log ByteAns :=
  progRun (hidingSingleProve pk (layAlg C pk fuel dummy toC dec V lay cl wt r σ ω) (saltsOf σ)
    cl fuel) [] (List.ofFn ω)

/-- The premises of `SaltedFsComposition` at the claims `cl` and the witness `wt`. -/
def CompPremises (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) (cl : ByteZk.Claims)
    (wt : Wit n w P) : Prop :=
  wholeRel C claimsOf cl wt ∧ AlgRealizesRun C pk algOf cl fuel toC dec V pub wt ∧
    LayOpens C pk cl fuel toC dec lay pub ∧ (∀ r c v, SameDims (algOf wt r) (lay c v)) ∧
    (∀ c v, SameDims dummy (lay c v))

end Runs

/-! ## The residual statements -/

section Residual

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- **A uniform query bound of the whole prover**: on every claims, witness and randomness, the
whole prover makes at most `N` oracle queries on every path. -/
def WholeQueryBound (C : HCircuit GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey)
    (fuel : ℕ) (algOf : Wit n w P → Rand C WR → HidingAlg) (nF H L N : ℕ) : Prop :=
  ∀ cl wt ρ, (wholeProve C pk fuel algOf nF H L cl wt ρ).QueryBound N

/-- **The layout hybrid.** Under the premises of `SaltedFsComposition`, every distinguisher with
at most `Q2` queries separates the programmed run of the whole prover (on `B` answers `ω`) from
the programmed run of the honest code on the layout of the honest view at the challenges of the
stream run on `dummy` (`layRun`), both averaged over salts, answers and algebraic randomness, by
at most `ε`. -/
def LayHybridClose (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) (nF H L B Q2 : ℕ) (ε : ℝ) : Prop :=
  ∀ cl wt, CompPremises C claimsOf pk fuel algOf dummy toC dec V lay pub cl wt →
    ∀ D : ByteArray → OracleComp ByteAns Bool, (∀ π, (D π).QueryBound Q2) →
      |avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
          expect accept (D (realRun C pk fuel algOf cl wt r σω.1 σω.2).1)
            (realRun C pk fuel algOf cl wt r σω.1 σω.2).2)) -
        avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
          expect accept (D (layRun C pk fuel dummy toC dec V lay cl wt r σω.1 σω.2).1)
            (layRun C pk fuel dummy toC dec V lay cl wt r σω.1 σω.2).2))| ≤ ε

/-- **Freshness of the real stream run.** Under the premises, the programmed run of the whole
prover repeats a query with probability at most `ε` over uniform algebraic randomness, salts and
`B` answers. -/
def RealFresh (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) (nF H L B : ℕ) (ε : ℝ) : Prop :=
  ∀ cl wt, CompPremises C claimsOf pk fuel algOf dummy toC dec V lay pub cl wt →
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
      DecodeZk.ind (¬ ProgFresh (wholeProve C pk fuel algOf nF H L cl wt (r, σω.1)) []
        (List.ofFn σω.2)))) ≤ ε

/-- **Freshness of the stream run on `dummy`.** For every claims, the programmed run of the
honest code on `dummy` repeats a query with probability at most `ε` over uniform salts and `B`
answers. -/
def DummyFresh (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg) (nF H L B : ℕ) (ε : ℝ) :
    Prop :=
  ∀ cl : ByteZk.Claims, avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
    DecodeZk.ind (¬ ProgFresh (hidingSingleProve pk dummy (saltsOf σω.1) cl fuel) []
      (List.ofFn σω.2))) ≤ ε

/-- **Freshness of the layout run.** Under the premises, the programmed run of the honest code
on the layout of the honest view (`layAlg`) repeats a query with probability at most `ε` over
uniform algebraic randomness, salts and `B` answers. -/
def LayoutFresh (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) (nF H L B : ℕ) (ε : ℝ) : Prop :=
  ∀ cl wt, CompPremises C claimsOf pk fuel algOf dummy toC dec V lay pub cl wt →
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
      DecodeZk.ind (¬ ProgFresh (hidingSingleProve pk
        (layAlg C pk fuel dummy toC dec V lay cl wt r σω.1 σω.2) (saltsOf σω.1) cl fuel) []
        (List.ofFn σω.2)))) ≤ ε

/-- **Fresh runs agree outside hidden keys** (deterministic). Under the premises, whenever the
programmed runs of the whole prover, of the honest code on `dummy` and of the honest code on the
layout `layAlg` all have fresh queries, the real and the layout run output the same bytes, the
log of the real run agrees with the middle log `M` outside the keys `H₁`, and the log of the
layout run agrees with `M` outside the keys `H₂`. (Expected instance: `M` the log without the
entries of unopened salted leaves, `H₁`, `H₂` the keys of the unopened leaves of the two runs.) -/
def FreshAgree (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : ByteZk.Claims → Wit n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      Log ByteAns)
    (H₁ H₂ : ByteZk.Claims → Wit n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) : Prop :=
  ∀ cl wt, CompPremises C claimsOf pk fuel algOf dummy toC dec V lay pub cl wt →
    ∀ r σ ω, ProgFresh (wholeProve C pk fuel algOf nF H L cl wt (r, σ)) [] (List.ofFn ω) →
      ProgFresh (hidingSingleProve pk dummy (saltsOf σ) cl fuel) [] (List.ofFn ω) →
      ProgFresh (hidingSingleProve pk (layAlg C pk fuel dummy toC dec V lay cl wt r σ ω)
        (saltsOf σ) cl fuel) [] (List.ofFn ω) →
      (realRun C pk fuel algOf cl wt r σ ω).1 =
          (layRun C pk fuel dummy toC dec V lay cl wt r σ ω).1 ∧
        (∀ x, ¬ H₁ cl wt r σ ω x →
          (realRun C pk fuel algOf cl wt r σ ω).2.dlookup x = (M cl wt r σ ω).dlookup x) ∧
        (∀ x, ¬ H₂ cl wt r σ ω x →
          (layRun C pk fuel dummy toC dec V lay cl wt r σ ω).2.dlookup x =
            (M cl wt r σ ω).dlookup x)

/-- **The hidden keys stay unqueried.** Under the premises, every distinguisher with at most `Q2`
queries, run on the bytes of the layout run from the middle log `M`, ends with a key of `H₁` in
its log, plus the same for `H₂`, with average probability at most `ε` over uniform algebraic
randomness, salts and `B` answers. -/
def HiddenUnhit (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : ByteZk.Claims → Wit n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      Log ByteAns)
    (H₁ H₂ : ByteZk.Claims → Wit n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) (Q2 : ℕ) (ε : ℝ) : Prop :=
  ∀ cl wt, CompPremises C claimsOf pk fuel algOf dummy toC dec V lay pub cl wt →
    ∀ D : ByteArray → OracleComp ByteAns Bool, (∀ π, (D π).QueryBound Q2) →
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
        prob (fun _ L' => ∃ x ∈ L'.keys, H₁ cl wt r σω.1 σω.2 x)
            (D (layRun C pk fuel dummy toC dec V lay cl wt r σω.1 σω.2).1)
            (M cl wt r σω.1 σω.2) +
          prob (fun _ L' => ∃ x ∈ L'.keys, H₂ cl wt r σω.1 σω.2 x)
            (D (layRun C pk fuel dummy toC dec V lay cl wt r σω.1 σω.2).1)
            (M cl wt r σω.1 σω.2))) ≤ ε

end Residual

/-! ## The composition -/

section Composition

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf] {β : Type}

/-- **The hybrid step from the layout hybrid.** If the whole prover makes at most `N ≤ B`
queries, `LayHybridClose … ε` gives `SaltedFsComposition … ε`: the lazily sampled prover is its
programmed run on `B` uniform answers, and the layout run of the honest view and the simulator
differ, at fixed salts and answers, only in the law of the view at the record `toC c`. -/
theorem saltedFsComposition_of_layHybrid (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) {N Q2 : ℕ} {ε : ℝ}
    (hq : WholeQueryBound C pk fuel algOf nF H L N) (hNB : N ≤ B)
    (hhyb : LayHybridClose C claimsOf pk fuel algOf dummy toC dec V lay pub nF H L B Q2 ε) :
    SaltedFsComposition C claimsOf pk fuel algOf dummy toC dec V lay pub nF H L B Q2 ε := by
  intro cl wt hR hreal hlay hdimR hdimD g _ hgap D hD
  have hprem : CompPremises C claimsOf pk fuel algOf dummy toC dec V lay pub cl wt :=
    ⟨hR, hreal, hlay, hdimR, hdimD⟩
  -- the test of the view at fixed salts and answers
  let T : (σω : SaltRnd nF H L × (Fin B → Digest)) →
      HView (dec (toC (streamChal pk fuel dummy cl σω.1 σω.2))) β → ℝ := fun σω v =>
    expect accept (D (progRun (hidingSingleProve pk (lay (streamChal pk fuel dummy cl σω.1 σω.2)
        v) (saltsOf σω.1) cl fuel) [] (List.ofFn σω.2)).1)
      (progRun (hidingSingleProve pk (lay (streamChal pk fuel dummy cl σω.1 σω.2) v)
        (saltsOf σω.1) cl fuel) [] (List.ofFn σω.2)).2
  have hT0 : ∀ σω v, 0 ≤ T σω v := fun _ _ => expect_nonneg_of accept_nonneg _ _
  have hT1 : ∀ σω v, T σω v ≤ 1 := fun _ _ => expect_le_one_of accept_le_one _ _
  -- the real side is the programmed run on uniform answers
  have hreal' : avg (fun ρ : Rand C WR × SaltRnd nF H L =>
      expect (fun π P => expect accept (D π) P) (wholeProve C pk fuel algOf nF H L cl wt ρ) []) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
        expect accept (D (realRun C pk fuel algOf cl wt r σω.1 σω.2).1)
          (realRun C pk fuel algOf cl wt r σω.1 σω.2).2)) := by
    have e : ∀ ρ : Rand C WR × SaltRnd nF H L,
        expect (fun π P => expect accept (D π) P) (wholeProve C pk fuel algOf nF H L cl wt ρ) [] =
          avg (fun ω : Fin B → Digest =>
            expect accept (D (realRun C pk fuel algOf cl wt ρ.1 ρ.2 ω).1)
              (realRun C pk fuel algOf cl wt ρ.1 ρ.2 ω).2) := fun ρ =>
      expect_eq_avg_progRun (fun π P => expect accept (D π) P) _ N B (hq cl wt ρ) hNB []
    refine (congrArg avg (funext e)).trans ?_
    exact avg_swap3 (fun r σ ω => expect accept (D (realRun C pk fuel algOf cl wt r σ ω).1)
      (realRun C pk fuel algOf cl wt r σ ω).2)
  -- the simulated side is the layout run of the simulated view
  have hsim : avg (fun ρ' : (∀ x : Cf, HCore (dec x)) × SaltRnd nF H L × (Fin B → Digest) =>
      expect accept (D (wholeProofSim C pk fuel dummy toC dec V lay nF H L B cl ρ').1)
        (wholeProofSim C pk fuel dummy toC dec V lay nF H L B cl ρ').2) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        avg (fun core : HCore (dec (toC (streamChal pk fuel dummy cl σω.1 σω.2))) =>
          T σω (assemble (dec (toC (streamChal pk fuel dummy cl σω.1 σω.2)))
            (V (toC (streamChal pk fuel dummy cl σω.1 σω.2))) core))) := by
    refine (avg_prod _).trans ((avg_comm _).trans (congrArg avg (funext fun σω => ?_)))
    exact avg_pi_eval (F := fun x => HCore (dec x)) (toC (streamChal pk fuel dummy cl σω.1 σω.2))
      (fun core => T σω (assemble (dec (toC (streamChal pk fuel dummy cl σω.1 σω.2)))
        (V (toC (streamChal pk fuel dummy cl σω.1 σω.2))) core))
  -- the layout side of the hybrid, as the test of the honest view
  have hlayT : avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
      expect accept (D (layRun C pk fuel dummy toC dec V lay cl wt r σω.1 σω.2).1)
        (layRun C pk fuel dummy toC dec V lay cl wt r σω.1 σω.2).2)) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
        T σω (realView C (dec (toC (streamChal pk fuel dummy cl σω.1 σω.2)))
          (V (toC (streamChal pk fuel dummy cl σω.1 σω.2))) wt.1 wt.2 r))) := rfl
  have hgapAvg : |avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
      T σω (realView C (dec (toC (streamChal pk fuel dummy cl σω.1 σω.2)))
        (V (toC (streamChal pk fuel dummy cl σω.1 σω.2))) wt.1 wt.2 r))) -
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        avg (fun core : HCore (dec (toC (streamChal pk fuel dummy cl σω.1 σω.2))) =>
          T σω (assemble (dec (toC (streamChal pk fuel dummy cl σω.1 σω.2)))
            (V (toC (streamChal pk fuel dummy cl σω.1 σω.2))) core)))| ≤
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        g (toC (streamChal pk fuel dummy cl σω.1 σω.2))) :=
    (abs_avg_sub_le_avg _ _).trans (avg_mono fun σω =>
      hgap (toC (streamChal pk fuel dummy cl σω.1 σω.2)) (T σω) (hT0 σω) (hT1 σω))
  have hh := hhyb cl wt hprem D hD
  rw [hlayT] at hh
  rw [hreal', hsim]
  exact (abs_sub_le _ _ _).trans (add_le_add hh hgapAvg)

omit [Fintype Cf] [DecidableEq Cf] in
/-- **The layout hybrid from freshness, agreement and hidden keys.** -/
theorem layHybridClose_of_parts (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : ByteZk.Claims → Wit n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      Log ByteAns)
    (H₁ H₂ : ByteZk.Claims → Wit n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) {Q2 : ℕ} {εr εd εl εh : ℝ}
    (hfr : RealFresh C claimsOf pk fuel algOf dummy toC dec V lay pub nF H L B εr)
    (hfd : DummyFresh pk fuel dummy nF H L B εd)
    (hfl : LayoutFresh C claimsOf pk fuel algOf dummy toC dec V lay pub nF H L B εl)
    (hag : FreshAgree C claimsOf pk fuel algOf dummy toC dec V lay pub M H₁ H₂)
    (hhid : HiddenUnhit C claimsOf pk fuel algOf dummy toC dec V lay pub M H₁ H₂ Q2 εh) :
    LayHybridClose C claimsOf pk fuel algOf dummy toC dec V lay pub nF H L B Q2
      (εr + εd + εl + εh) := by
  intro cl wt hprem D hD
  have key := abs_avg_accept_sub_le₂ D
    (fun (σω : SaltRnd nF H L × (Fin B → Digest)) (r : Rand C WR) =>
      realRun C pk fuel algOf cl wt r σω.1 σω.2)
    (fun σω r => layRun C pk fuel dummy toC dec V lay cl wt r σω.1 σω.2)
    (fun σω r => M cl wt r σω.1 σω.2) (fun σω r => H₁ cl wt r σω.1 σω.2)
    (fun σω r => H₂ cl wt r σω.1 σω.2)
    (fun σω r =>
      ProgFresh (wholeProve C pk fuel algOf nF H L cl wt (r, σω.1)) [] (List.ofFn σω.2) ∧
      ProgFresh (hidingSingleProve pk dummy (saltsOf σω.1) cl fuel) [] (List.ofFn σω.2) ∧
      ProgFresh (hidingSingleProve pk (layAlg C pk fuel dummy toC dec V lay cl wt r σω.1 σω.2)
        (saltsOf σω.1) cl fuel) [] (List.ofFn σω.2))
    (fun σω r hs => hag cl wt hprem r σω.1 σω.2 hs.1 hs.2.1 hs.2.2)
  refine key.trans ?_
  have hbad := avg_ind_and3_le (a := εr) (b := εd) (c := εl)
    (fun (σω : SaltRnd nF H L × (Fin B → Digest)) (r : Rand C WR) =>
      ProgFresh (wholeProve C pk fuel algOf nF H L cl wt (r, σω.1)) [] (List.ofFn σω.2))
    (fun σω _ => ProgFresh (hidingSingleProve pk dummy (saltsOf σω.1) cl fuel) []
      (List.ofFn σω.2))
    (fun σω r => ProgFresh (hidingSingleProve pk
      (layAlg C pk fuel dummy toC dec V lay cl wt r σω.1 σω.2) (saltsOf σω.1) cl fuel) []
      (List.ofFn σω.2))
    (hfr cl wt hprem) (by simpa only [avg_const] using hfd cl) (hfl cl wt hprem)
  have hhid' := hhid cl wt hprem D hD
  exact (add_le_add hbad hhid').trans_eq (by ring)

/-- **The hybrid step from its parts.** `SaltedFsComposition` with `εfs = εr + εd + εl + εh`,
from a query bound `N ≤ B` of the whole prover, the freshness bounds of the real, dummy and
layout stream runs, the agreement of fresh runs outside hidden keys and the hidden-key bound. -/
theorem saltedFsComposition_of_parts (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart)
    (M : ByteZk.Claims → Wit n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      Log ByteAns)
    (H₁ H₂ : ByteZk.Claims → Wit n w P → Rand C WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) {N Q2 : ℕ} {εr εd εl εh : ℝ}
    (hq : WholeQueryBound C pk fuel algOf nF H L N) (hNB : N ≤ B)
    (hfr : RealFresh C claimsOf pk fuel algOf dummy toC dec V lay pub nF H L B εr)
    (hfd : DummyFresh pk fuel dummy nF H L B εd)
    (hfl : LayoutFresh C claimsOf pk fuel algOf dummy toC dec V lay pub nF H L B εl)
    (hag : FreshAgree C claimsOf pk fuel algOf dummy toC dec V lay pub M H₁ H₂)
    (hhid : HiddenUnhit C claimsOf pk fuel algOf dummy toC dec V lay pub M H₁ H₂ Q2 εh) :
    SaltedFsComposition C claimsOf pk fuel algOf dummy toC dec V lay pub nF H L B Q2
      (εr + εd + εl + εh) :=
  saltedFsComposition_of_layHybrid C claimsOf pk fuel algOf dummy toC dec V lay pub hq hNB
    (layHybridClose_of_parts C claimsOf pk fuel algOf dummy toC dec V lay pub M H₁ H₂ hfr hfd
      hfl hag hhid)

end Composition

/-! ## Freshness from lazy sampling -/

section Lazy

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- **`RealFresh` from lazily sampled freshness.** If the whole prover makes at most `N ≤ B`
queries and, under the premises, its lazily sampled run appends fewer than `N` entries with
average probability at most `ε`, then `RealFresh … ε`. -/
theorem realFresh_of_lazy (C : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (claimsOf : Wit n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (algOf : Wit n w P → Rand C WR → HidingAlg) (dummy : HidingAlg) (toC : RunChal → Cf)
    (dec : Cf → HChal C WR) (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (c : RunChal) → HView (dec (toC c)) β → HidingAlg)
    (pub : (c : RunChal) → HView (dec (toC c)) β → AlgPart) {N : ℕ} {ε : ℝ}
    (hq : WholeQueryBound C pk fuel algOf nF H L N) (hNB : N ≤ B)
    (hlazy : ∀ cl wt, CompPremises C claimsOf pk fuel algOf dummy toC dec V lay pub cl wt →
      avg (fun ρ : Rand C WR × SaltRnd nF H L =>
        prob (fun _ l' => l'.length ≠ N) (wholeProve C pk fuel algOf nF H L cl wt ρ) []) ≤ ε) :
    RealFresh C claimsOf pk fuel algOf dummy toC dec V lay pub nF H L B ε := by
  intro cl wt hprem
  refine le_trans ?_ (hlazy cl wt hprem)
  refine (avg_swap3 (fun (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) =>
    DecodeZk.ind (¬ ProgFresh (wholeProve C pk fuel algOf nF H L cl wt (r, σ)) []
      (List.ofFn ω)))).symm.trans_le (avg_mono fun ρ => ?_)
  obtain ⟨r, σ⟩ := ρ
  have := avg_not_progFresh_le (wholeProve C pk fuel algOf nF H L cl wt (r, σ)) (hq cl wt (r, σ))
    hNB []
  simpa only [List.length_nil, zero_add] using this

/-- **`DummyFresh` from lazily sampled freshness.** If the honest code on `dummy` makes at most
`N ≤ B` queries and its lazily sampled run appends fewer than `N` entries with average
probability at most `ε` over the salts, then `DummyFresh … ε`. -/
theorem dummyFresh_of_lazy (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg) {N : ℕ} {ε : ℝ}
    (hq : ∀ cl (σ : SaltRnd nF H L),
      (hidingSingleProve pk dummy (saltsOf σ) cl fuel).QueryBound N) (hNB : N ≤ B)
    (hlazy : ∀ cl, avg (fun σ : SaltRnd nF H L =>
      prob (fun _ l' => l'.length ≠ N) (hidingSingleProve pk dummy (saltsOf σ) cl fuel) []) ≤ ε) :
    DummyFresh pk fuel dummy nF H L B ε := by
  intro cl
  refine le_trans ?_ (hlazy cl)
  refine (avg_prod _).trans_le (avg_mono fun σ => ?_)
  have := avg_not_progFresh_le (hidingSingleProve pk dummy (saltsOf σ) cl fuel) (hq cl σ) hNB []
  simpa only [List.length_nil, zero_add] using this

end Lazy

end CertiFri.Zk.WholeProof
