import CryptixProofs.CertiFRI.Theory.Oracle.Simulate

/-!
# Weighted query counts

`QueryBound c n` charges every query of `c` one unit. `QueryCost w c n` charges the query `x` the
weight `w x`: on every path, the weights of the queries `c` makes add up to at most `n`. A
repeated query is charged each time it is made.

A weighted count is what a simulation that spends a different number of real queries on different
simulated queries needs: if the simulator answers `x` with at most `κ x` real queries, a
computation of `κ`-cost `n` is simulated with at most `n` real queries
(`queryBound_simulate_of_cost`), however large `κ` is on queries the computation makes rarely.

## Main results

* `QueryCost.mono`, `QueryCost.bind`, `QueryCost.of_le`: the cost can be raised, adds along `bind`,
  and bounds every smaller weight.
* `QueryBound.queryCost`: `n` queries of weight at most `k` cost at most `n * k`.
* `QueryCost.add`, `QueryCost.add_const`: weights add, and a constant weight `k` adds `k` per
  query to the cost.
* `queryBound_simulate_of_cost`, `queryBound_memo_of_cost`: a simulator that answers `x` with at
  most `κ x` real queries makes at most `n` real queries on a computation of `κ`-cost `n`.
-/

namespace Cryptix.CertiFRI.Oracle

namespace OracleComp

universe u v w w'

variable {X : Type u} {Y : X → Type v} {α : Type w} {β : Type w'}

/-- `c` makes queries of total weight at most `n` under the weight `w`, on every path. -/
def QueryCost (wt : X → ℕ) : OracleComp Y α → ℕ → Prop
  | .pure _, _ => True
  | .queryBind x k, n => wt x ≤ n ∧ ∀ y, QueryCost wt (k y) (n - wt x)

variable {wt : X → ℕ}

@[simp] theorem queryCost_pure (a : α) (n : ℕ) :
    (OracleComp.pure a : OracleComp Y α).QueryCost wt n := trivial

theorem queryCost_queryBind_iff (x : X) (k : Y x → OracleComp Y α) (n : ℕ) :
    (OracleComp.queryBind x k).QueryCost wt n ↔
      wt x ≤ n ∧ ∀ y, (k y).QueryCost wt (n - wt x) :=
  Iff.rfl

/-- A query of weight `wt x` followed by `k` costs `wt x + n` when every `k y` costs `n`. -/
theorem queryCost_queryBind {x : X} {k : Y x → OracleComp Y α} {n : ℕ}
    (h : ∀ y, (k y).QueryCost wt n) : (OracleComp.queryBind x k).QueryCost wt (wt x + n) :=
  ⟨Nat.le_add_right _ _, fun y => by rw [Nat.add_sub_cancel_left]; exact h y⟩

/-- A cost can be raised. -/
theorem QueryCost.mono {c : OracleComp Y α} {n m : ℕ} (h : c.QueryCost wt n) (hnm : n ≤ m) :
    c.QueryCost wt m := by
  induction c generalizing n m with
  | pure a => trivial
  | queryBind x k ih =>
    exact ⟨h.1.trans hnm, fun y => ih y (h.2 y) (Nat.sub_le_sub_right hnm _)⟩

/-- Costs add along `bind`. -/
theorem QueryCost.bind {c : OracleComp Y α} {g : α → OracleComp Y β} {n m : ℕ}
    (hc : c.QueryCost wt n) (hg : ∀ a, (g a).QueryCost wt m) : (c.bind g).QueryCost wt (n + m) := by
  induction c generalizing n with
  | pure a => exact (hg a).mono (Nat.le_add_left m n)
  | queryBind x k ih =>
    refine ⟨hc.1.trans (Nat.le_add_right _ _), fun y => ?_⟩
    have h := ih y (hc.2 y)
    rwa [Nat.sub_add_comm hc.1]

/-- A cost under a weight bounds the cost under every smaller weight. -/
theorem QueryCost.of_le {wt' : X → ℕ} {c : OracleComp Y α} {n : ℕ} (h : c.QueryCost wt n)
    (hw : ∀ x, wt' x ≤ wt x) : c.QueryCost wt' n := by
  induction c generalizing n with
  | pure a => trivial
  | queryBind x k ih =>
    exact ⟨(hw x).trans h.1, fun y => (ih y (h.2 y)).mono (Nat.sub_le_sub_left (hw x) n)⟩

/-- **`n` queries of weight at most `k` cost at most `n * k`.** -/
theorem QueryBound.queryCost {c : OracleComp Y α} {n k : ℕ} (h : c.QueryBound n)
    (hw : ∀ x, wt x ≤ k) : c.QueryCost wt (n * k) := by
  induction c generalizing n with
  | pure a => trivial
  | queryBind x kq ih =>
    cases n with
    | zero => exact absurd h (queryBound_queryBind_zero x kq)
    | succ n =>
      refine ⟨(hw x).trans (by rw [Nat.succ_mul]; omega), fun y => (ih y (h y)).mono ?_⟩
      have := hw x
      rw [Nat.succ_mul]
      omega

/-- **Weights add**: costs `n₁` under `w₁` and `n₂` under `w₂` give the cost `n₁ + n₂` under
`w₁ + w₂`. -/
theorem QueryCost.add {w₁ w₂ : X → ℕ} {c : OracleComp Y α} {n₁ n₂ : ℕ} (h₁ : c.QueryCost w₁ n₁)
    (h₂ : c.QueryCost w₂ n₂) : c.QueryCost (fun x => w₁ x + w₂ x) (n₁ + n₂) := by
  induction c generalizing n₁ n₂ with
  | pure a => trivial
  | queryBind x k ih =>
    refine ⟨Nat.add_le_add h₁.1 h₂.1, fun y => ?_⟩
    have h := ih y (h₁.2 y) (h₂.2 y)
    rwa [show n₁ - w₁ x + (n₂ - w₂ x) = n₁ + n₂ - (w₁ x + w₂ x) by
      have := h₁.1; have := h₂.1; omega] at h

/-- **A constant weight `k` adds `k` per query**: a cost `n` under `w` and at most `m` queries give
the cost `n + m * k` under `w + k`. -/
theorem QueryCost.add_const {c : OracleComp Y α} {n m : ℕ} (h : c.QueryCost wt n)
    (hm : c.QueryBound m) (k : ℕ) : c.QueryCost (fun x => wt x + k) (n + m * k) :=
  h.add (hm.queryCost (wt := fun _ => k) fun _ => le_rfl)

end OracleComp

/-! ## Simulations -/

namespace OracleComp

variable {X X' : Type} {Y : X → Type} {Y' : X' → Type} {σ α : Type}

/-- **Real queries of a simulation from a weighted count.** If the simulator answers the query
`x` with at most `κ x` real queries, a computation of `κ`-cost `n` is simulated with at most `n`
real queries. -/
theorem queryBound_simulate_of_cost {sim : σ → (x : X) → OracleComp Y' (Y x × σ)} {κ : X → ℕ}
    (hsim : ∀ s x, (sim s x).QueryBound (κ x)) :
    ∀ (c : OracleComp Y α) (n : ℕ) (s : σ), c.QueryCost κ n → (simulate sim c s).QueryBound n
  | .pure _, _, _, _ => trivial
  | .queryBind x kq, n, s, h => by
    rw [simulate_queryBind]
    exact ((hsim s x).bind fun p => queryBound_simulate_of_cost hsim (kq p.1) (n - κ x) p.2
      (h.2 p.1)).mono (by have := h.1; omega)

/-- The memoised step answers a query `x` with at most `κ x` real queries when the step does. -/
theorem queryBound_memo_of_cost [DecidableEq X]
    {step : σ → Log Y → (x : X) → OracleComp Y' (Y x × σ)} {κ : X → ℕ}
    (h : ∀ s l x, (step s l x).QueryBound (κ x)) (p : σ × Log Y) (x : X) :
    (memo step p x).QueryBound (κ x) := by
  obtain ⟨s, l⟩ := p
  cases hx : l.dlookup x with
  | some y => rw [memo_of_lookup step hx]; trivial
  | none =>
    rw [memo_of_fresh step hx]
    exact ((h s l x).bind fun _ => queryBound_pure _ 0).mono le_rfl

end OracleComp

end Cryptix.CertiFRI.Oracle
