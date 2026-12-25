import CryptixProofs.CertiFRI.Theory.Oracle.Prob

/-!
# Stateful simulation of one oracle by another

`simulate sim c s` runs the computation `c`, which queries an oracle with answer types `Y`, and
answers each of its queries `x` by running `sim s x`, a computation against another oracle with
answer types `Y'` that returns an answer to `x` and a new simulator state. This is how a reduction
answers the queries of an adversary from a different oracle.

## Exactness

`SimInv sim Inv` says that the invariant `Inv l s l'` between a log `l` of the simulated oracle,
the simulator state `s` and a log `l'` of the real oracle is kept by every query, and that the
simulator answers like a lazily sampled random oracle:

* a query `x` found in `l` gets its logged answer (`logged`);
* a fresh query gets an answer whose distribution, over the real oracle from `l'`, is uniform on
  `Y x` (`uniform`), and every outcome extends the invariant by the new entry (`fresh`).

Under `SimInv`, the simulation has the distribution of `c` (`expect_simulate`, `prob_simulate`),
and every outcome of the simulation is an outcome of `c` with the invariant between the final logs
(`Outcome.of_simulate`). A stateless relabelling (`OracleComp.mapQueries`,
`Theory/Oracle/Relabel.lean`) is the special case with one real query per simulated query.

## Memoisation

`memo step` keeps the log of the simulated oracle in its state, answers a repeated query from it,
and calls `step` on fresh queries only. `simInv_memo` reduces `SimInv` for `memo step` to the
fresh queries: `step` must keep the invariant and answer uniformly. `uniform_of_query_equiv` gives
uniformity for a step that makes one fresh real query and reads its answer through a bijection.

## Simulating an experiment

`prob_le_of_simulation`: a computation `exp` against `Y` (an adversary followed by a verifier) is
simulated against `Y'`; an event `E` of `exp` is at most an event `E'` after the simulation
followed by a continuation `cont`, plus the probabilities of two bad events, one of the
simulated log and one of the real log, provided `E`, on an outcome of `exp` with its final log
related to the real log by the invariant and both logs good, makes `E'` certain under `cont`.
-/

namespace Cryptix.CertiFRI.Oracle

namespace OracleComp

variable {X X' : Type} {Y : X → Type} {Y' : X' → Type} {σ α β : Type}

/-- Run `c` from the simulator state `s`, answering each query `x` by `sim s x`, which returns
the answer and the next simulator state. -/
def simulate (sim : σ → (x : X) → OracleComp Y' (Y x × σ)) :
    OracleComp Y α → σ → OracleComp Y' (α × σ)
  | .pure a, s => .pure (a, s)
  | .queryBind x k, s => (sim s x).bind fun p => simulate sim (k p.1) p.2

@[simp] theorem simulate_pure (sim : σ → (x : X) → OracleComp Y' (Y x × σ)) (a : α) (s : σ) :
    simulate sim (.pure a) s = .pure (a, s) := rfl

theorem simulate_queryBind (sim : σ → (x : X) → OracleComp Y' (Y x × σ)) (x : X)
    (k : Y x → OracleComp Y α) (s : σ) :
    simulate sim (.queryBind x k) s = (sim s x).bind fun p => simulate sim (k p.1) p.2 := rfl

/-- Simulating `c.bind g` simulates `c`, then `g` from the state `c` left. -/
theorem simulate_bind (sim : σ → (x : X) → OracleComp Y' (Y x × σ)) (c : OracleComp Y α)
    (g : α → OracleComp Y β) (s : σ) :
    simulate sim (c.bind g) s = (simulate sim c s).bind fun p => simulate sim (g p.1) p.2 := by
  induction c generalizing s with
  | pure a => rfl
  | queryBind x k ih =>
    simp only [queryBind_bind, simulate_queryBind, bind_assoc, ih]

/-- **Query count of a simulation.** If every simulated query costs at most `k` real queries, a
computation with at most `n` queries is simulated with at most `n * k`. -/
theorem queryBound_simulate {sim : σ → (x : X) → OracleComp Y' (Y x × σ)} {k : ℕ}
    (hsim : ∀ s x, (sim s x).QueryBound k) :
    ∀ (c : OracleComp Y α) (n : ℕ) (s : σ), c.QueryBound n → (simulate sim c s).QueryBound (n * k)
  | .pure _, _, _, _ => trivial
  | .queryBind _ _, 0, _, h => h.elim
  | .queryBind x kq, n + 1, s, h => by
    rw [simulate_queryBind, Nat.succ_mul, Nat.add_comm]
    exact (hsim s x).bind fun p => queryBound_simulate hsim (kq p.1) n p.2 (h p.1)

section Exact

variable [DecidableEq X] [DecidableEq X']

/-- **A simulator answers like a lazily sampled random oracle**, for the invariant `Inv` between
the simulated log, the simulator state and the real log. -/
structure SimInv [∀ x, Fintype (Y x)] [∀ x', Fintype (Y' x')]
    (sim : σ → (x : X) → OracleComp Y' (Y x × σ)) (Inv : Log Y → σ → Log Y' → Prop) : Prop where
  /-- A logged query gets its logged answer and keeps the invariant. -/
  logged : ∀ l s l' x y, Inv l s l' → l.dlookup x = some y →
    ∀ p l'', Outcome (sim s x) l' p l'' → p.1 = y ∧ Inv l p.2 l''
  /-- A fresh query extends the invariant by its answer. -/
  fresh : ∀ l s l' x, Inv l s l' → l.dlookup x = none →
    ∀ p l'', Outcome (sim s x) l' p l'' → Inv (l ++ [⟨x, p.1⟩]) p.2 l''
  /-- A fresh query gets a uniform answer. -/
  uniform : ∀ l s l' x, Inv l s l' → l.dlookup x = none → ∀ h : Y x → ℝ,
    expect (fun p _ => h p.1) (sim s x) l' = (∑ y, h y) / Fintype.card (Y x)

variable {sim : σ → (x : X) → OracleComp Y' (Y x × σ)} {Inv : Log Y → σ → Log Y' → Prop}

/-- **Every outcome of a simulation is an outcome of the simulated computation**, with the
invariant between the final logs. -/
theorem Outcome.of_simulate [∀ x, Fintype (Y x)] [∀ x', Fintype (Y' x')] (hS : SimInv sim Inv) :
    ∀ (c : OracleComp Y α) (l : Log Y) (s : σ) (l' : Log Y') (a : α) (s₁ : σ) (l'' : Log Y'),
      Inv l s l' → Outcome (simulate sim c s) l' (a, s₁) l'' →
        ∃ l₁, Outcome c l a l₁ ∧ Inv l₁ s₁ l''
  | .pure a₀, l, s, l', a, s₁, l'', hinv, h => by
    obtain ⟨hp, rfl⟩ := outcome_pure.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨l, ⟨rfl, rfl⟩, hinv⟩
  | .queryBind x k, l, s, l', a, s₁, l'', hinv, h => by
    rw [simulate_queryBind] at h
    obtain ⟨p, l₂, hp, hk⟩ := outcome_bind.mp h
    cases hx : l.dlookup x with
    | some y =>
      obtain ⟨hy, hinv₂⟩ := hS.logged l s l' x y hinv hx p l₂ hp
      obtain ⟨l₁, h₁, h₁'⟩ := Outcome.of_simulate hS (k p.1) l p.2 l₂ a s₁ l'' hinv₂ hk
      refine ⟨l₁, ?_, h₁'⟩
      rw [outcome_queryBind_of_lookup hx, ← hy]
      exact h₁
    | none =>
      have hinv₂ := hS.fresh l s l' x hinv hx p l₂ hp
      obtain ⟨l₁, h₁, h₁'⟩ :=
        Outcome.of_simulate hS (k p.1) (l ++ [⟨x, p.1⟩]) p.2 l₂ a s₁ l'' hinv₂ hk
      exact ⟨l₁, (outcome_queryBind_of_fresh hx k a l₁).mpr ⟨p.1, h₁⟩, h₁'⟩

variable [∀ x, Fintype (Y x)] [∀ x', Fintype (Y' x')] [∀ x', Nonempty (Y' x')]

/-- **A simulation preserves expectations.** If `g` at a simulator state and a real log is `f`
at every simulated log related to them by the invariant, the expectation of `g` over the
simulation is the expectation of `f` over the simulated computation. -/
theorem expect_simulate (hS : SimInv sim Inv) (f : α → Log Y → ℝ) (g : α × σ → Log Y' → ℝ)
    (hfg : ∀ a l s l', Inv l s l' → g (a, s) l' = f a l) :
    ∀ (c : OracleComp Y α) (l : Log Y) (s : σ) (l' : Log Y'), Inv l s l' →
      expect g (simulate sim c s) l' = expect f c l
  | .pure a, l, s, l', hinv => hfg a l s l' hinv
  | .queryBind x k, l, s, l', hinv => by
    rw [simulate_queryBind, expect_bind]
    cases hx : l.dlookup x with
    | some y =>
      rw [expect_queryBind_of_lookup hx]
      refine (expect_congr_of_outcome fun p l₂ hp => ?_).trans (expect_const _ _ _)
      obtain ⟨hy, hinv₂⟩ := hS.logged l s l' x y hinv hx p l₂ hp
      rw [← hy]
      exact expect_simulate hS f g hfg (k p.1) l p.2 l₂ hinv₂
    | none =>
      rw [expect_queryBind_of_fresh hx]
      refine (expect_congr_of_outcome (g := fun p _ => expect f (k p.1) (l ++ [⟨x, p.1⟩]))
        fun p l₂ hp => ?_).trans
        (hS.uniform l s l' x hinv hx fun y => expect f (k y) (l ++ [⟨x, y⟩]))
      exact expect_simulate hS f g hfg (k p.1) _ p.2 l₂ (hS.fresh l s l' x hinv hx p l₂ hp)

/-- **A simulation preserves probabilities**, for an event of the simulation that is the event
of the simulated computation at every simulated log related to the final state and real log. -/
theorem prob_simulate (hS : SimInv sim Inv) (E : α → Log Y → Prop) (E' : α × σ → Log Y' → Prop)
    (hE : ∀ a l s l', Inv l s l' → (E' (a, s) l' ↔ E a l)) (c : OracleComp Y α) (l : Log Y)
    (s : σ) (l' : Log Y') (hinv : Inv l s l') :
    prob E' (simulate sim c s) l' = prob E c l := by
  classical
  unfold prob
  refine expect_simulate hS _ _ (fun a l s l' h => ?_) c l s l' hinv
  simp only [hE a l s l' h]

end Exact

/-! ## Memoisation -/

section Memo

variable [DecidableEq X]

/-- The simulator that keeps the simulated log in its state: a logged query is answered from it,
a fresh one by `step`, whose answer is appended. -/
def memo (step : σ → Log Y → (x : X) → OracleComp Y' (Y x × σ)) (p : σ × Log Y) (x : X) :
    OracleComp Y' (Y x × (σ × Log Y)) :=
  match p.2.dlookup x with
  | some y => .pure (y, p)
  | none => (step p.1 p.2 x).bind fun q => .pure (q.1, (q.2, p.2 ++ [⟨x, q.1⟩]))

theorem memo_of_lookup (step : σ → Log Y → (x : X) → OracleComp Y' (Y x × σ)) {s : σ}
    {l : Log Y} {x : X} {y : Y x} (h : l.dlookup x = some y) :
    memo step (s, l) x = .pure (y, (s, l)) := by
  simp only [memo, h]

theorem memo_of_fresh (step : σ → Log Y → (x : X) → OracleComp Y' (Y x × σ)) {s : σ}
    {l : Log Y} {x : X} (h : l.dlookup x = none) :
    memo step (s, l) x = (step s l x).bind fun q => .pure (q.1, (q.2, l ++ [⟨x, q.1⟩])) := by
  simp only [memo, h]

theorem queryBound_memo {step : σ → Log Y → (x : X) → OracleComp Y' (Y x × σ)} {k : ℕ}
    (h : ∀ s l x, (step s l x).QueryBound k) (p : σ × Log Y) (x : X) :
    (memo step p x).QueryBound k := by
  obtain ⟨s, l⟩ := p
  cases hx : l.dlookup x with
  | some y => rw [memo_of_lookup step hx]; trivial
  | none =>
    rw [memo_of_fresh step hx]
    exact ((h s l x).bind fun _ => queryBound_pure _ 0).mono le_rfl

variable [DecidableEq X'] [∀ x, Fintype (Y x)] [∀ x', Fintype (Y' x')]

/-- **`SimInv` for a memoised simulator**: the simulated log is the one in the state, and `step`
keeps the invariant `Inv` and answers uniformly on fresh queries. -/
theorem simInv_memo {step : σ → Log Y → (x : X) → OracleComp Y' (Y x × σ)}
    {Inv : Log Y → σ → Log Y' → Prop}
    (hfresh : ∀ l s l' x, Inv l s l' → l.dlookup x = none →
      ∀ q l'', Outcome (step s l x) l' q l'' → Inv (l ++ [⟨x, q.1⟩]) q.2 l'')
    (huniform : ∀ l s l' x, Inv l s l' → l.dlookup x = none → ∀ h : Y x → ℝ,
      expect (fun q _ => h q.1) (step s l x) l' = (∑ y, h y) / Fintype.card (Y x)) :
    SimInv (memo step) fun l p l' => p.2 = l ∧ Inv l p.1 l' where
  logged := by
    rintro l ⟨s, r⟩ l' x y ⟨rfl, hinv⟩ hx p l'' hp
    rw [memo_of_lookup step hx] at hp
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hp
    exact ⟨rfl, rfl, hinv⟩
  fresh := by
    rintro l ⟨s, r⟩ l' x ⟨rfl, hinv⟩ hx p l'' hp
    rw [memo_of_fresh step hx] at hp
    obtain ⟨q, l₂, hq, hp'⟩ := outcome_bind.mp hp
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hp'
    exact ⟨rfl, hfresh _ s l' x hinv hx q _ hq⟩
  uniform := by
    rintro l ⟨s, r⟩ l' x ⟨rfl, hinv⟩ hx h
    rw [memo_of_fresh step hx, expect_bind]
    exact huniform _ s l' x hinv hx h

omit [DecidableEq X] in
/-- **A step that makes one fresh real query and reads the answer through a bijection answers
uniformly.** -/
theorem uniform_of_query_equiv {x : X} {q : X'} {l' : Log Y'} (hq : l'.dlookup q = none)
    (e : Y' q ≃ Y x) (upd : Y' q → σ) (h : Y x → ℝ) :
    expect (fun p _ => h p.1)
        ((query q).bind fun z => (.pure (e z, upd z) : OracleComp Y' (Y x × σ))) l' =
      (∑ y, h y) / Fintype.card (Y x) := by
  rw [query_bind, expect_queryBind_of_fresh hq, Fintype.card_congr e]
  simp only [expect_pure]
  rw [Equiv.sum_comp e h]

end Memo

/-! ## Simulating an experiment -/

section Experiment

variable [DecidableEq X] [DecidableEq X'] [∀ x, Fintype (Y x)] [∀ x', Fintype (Y' x')]
  [∀ x', Nonempty (Y' x')]

/-- **An event of a simulated experiment, bounded through the simulation.**

`exp` runs against `Y` and is simulated by `sim` from the state `s₀` (with `Inv [] s₀ []`); the
continuation `cont` runs after the simulation against `Y'`. An event `E` of `exp` has at most the
probability of the event `E'` after the continuation, plus the probability of `BadY` on the final
log of `exp` and that of `BadY'` on the final real log of the simulation, if: whenever `E` holds
at an outcome `a` of `exp` with final log `l` related by the invariant to a final state and real
log `l'` with neither log bad, every run of the continuation from `l'` satisfies `E'`; and
`BadY` at the final log, read through the state (`hbad`), is the event of `exp`. -/
theorem prob_le_of_simulation {sim : σ → (x : X) → OracleComp Y' (Y x × σ)}
    {Inv : Log Y → σ → Log Y' → Prop} (hS : SimInv sim Inv) (s₀ : σ) (hinit : Inv [] s₀ [])
    (exp : OracleComp Y α) (cont : α → OracleComp Y' β)
    (E : α → Prop) (E' : β → Log Y' → Prop) (BadY : Log Y → Prop) (BadY' : Log Y' → Prop)
    (badOf : σ → Log Y) (hbad : ∀ l s l', Inv l s l' → badOf s = l)
    (hcont : ∀ a l s l', Outcome exp [] a l → Inv l s l' → E a → ¬ BadY l → ¬ BadY' l' →
      ∀ b l'', Outcome (cont a) l' b l'' → E' b l'') :
    prob (fun a _ => E a) exp [] ≤
      prob E' ((simulate sim exp s₀).bind fun p => cont p.1) [] +
        (prob (fun _ l => BadY l) exp [] + prob (fun _ l' => BadY' l') (simulate sim exp s₀) []) := by
  classical
  have hexact : prob (fun a _ => E a) exp [] =
      prob (fun p _ => E p.1) (simulate sim exp s₀) [] :=
    (prob_simulate hS _ _ (fun a l s l' _ => Iff.rfl) exp [] s₀ [] hinit).symm
  have hbadY : prob (fun p _ => BadY (badOf p.2)) (simulate sim exp s₀) [] =
      prob (fun _ l => BadY l) exp [] :=
    prob_simulate hS _ _ (fun a l s l' h => by rw [hbad l s l' h]) exp [] s₀ [] hinit
  rw [hexact, ← hbadY]
  refine (prob_le_add_of_outcome (E₁ := fun p l' => E p.1 ∧ ¬ BadY (badOf p.2) ∧ ¬ BadY' l')
    (E₂ := fun p l' => BadY (badOf p.2) ∨ BadY' l') fun p l' _ hE => ?_).trans
    (add_le_add ?_ (prob_or_le _ _ _ _))
  · by_cases h₁ : BadY (badOf p.2)
    · exact .inr (.inl h₁)
    · by_cases h₂ : BadY' l'
      · exact .inr (.inr h₂)
      · exact .inl ⟨hE, h₁, h₂⟩
  · rw [prob_bind]
    refine expect_mono_of_outcome fun p l' hp => ?_
    split_ifs with hG
    · obtain ⟨hE, h₁, h₂⟩ := hG
      obtain ⟨l₁, hl₁, hinv⟩ := Outcome.of_simulate hS exp [] s₀ [] p.1 p.2 l' hinit hp
      rw [hbad l₁ p.2 l' hinv] at h₁
      exact (prob_eq_one_of_outcome fun b l'' hb => hcont p.1 l₁ p.2 l' hl₁ hinv hE h₁ h₂ b l''
        hb).ge
    · exact prob_nonneg _ _ _

end Experiment

end OracleComp

end Cryptix.CertiFRI.Oracle
