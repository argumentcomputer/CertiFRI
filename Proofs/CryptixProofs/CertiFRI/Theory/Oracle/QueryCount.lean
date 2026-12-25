import CryptixProofs.CertiFRI.Theory.Oracle.BadEvent
import CryptixProofs.CertiFRI.Theory.Oracle.Split

/-!
# Counting the queries of one kind

`QueryBound c n` counts every query of `c`. `QueryBoundOn P c n` counts only the queries that
satisfy the predicate `P`: on every path, `c` makes at most `n` queries `x` with `P x`, and any
number of others. A repeated query counts each time it is made.

The count matters for a bad event that only queries of one kind can trigger: if no answer to a
query outside `P` is bad, the queries outside `P` cost nothing in the bad-event theorem
(`prob_hasBad_le_on`, the analogue of `prob_hasBad_le` of `Theory/Oracle/BadEvent.lean`).

## Main results

* `QueryBound.queryBoundOn`, `QueryBoundOn.mono`, `QueryBoundOn.bind`: a query bound counts the
  queries of every kind; the count can be raised; counts add along `bind`.
* `queryBoundOn_simulate`, `queryBoundOn_memo`: a simulation of a computation with at most `n`
  queries by a simulator that makes at most `k` queries of a kind per simulated query makes at most
  `n * k` queries of that kind.
* `queryBoundOn_merge`: run against the original oracle by `merge`, a computation against the
  coordinate oracle (`Theory/Oracle/Split.lean`) makes a query `x` of a kind for each coordinate
  query `⟨x, i⟩` of that kind.
* `prob_hasBadFrom_le_on`, `prob_hasBad_le_on`: if no answer to a query outside `P` is bad, and at
  most a fraction `ε` of the answers to a fresh query in `P` is, a computation with at most `n`
  queries in `P` samples a bad entry with probability at most `n * ε`.
-/

namespace Cryptix.CertiFRI.Oracle

namespace OracleComp

universe u v w w'

variable {X : Type u} {Y : X → Type v} {α : Type w} {β : Type w'}

/-- `c` makes at most `n` queries that satisfy `P` on every path. A repeated query counts each
time it is made; the queries outside `P` are not counted. -/
def QueryBoundOn (P : X → Prop) : OracleComp Y α → ℕ → Prop
  | .pure _, _ => True
  | .queryBind x k, n =>
    ∀ y, (P x → ∃ m, n = m + 1 ∧ QueryBoundOn P (k y) m) ∧ (¬ P x → QueryBoundOn P (k y) n)

variable {P : X → Prop}

@[simp] theorem queryBoundOn_pure (a : α) (n : ℕ) :
    (OracleComp.pure a : OracleComp Y α).QueryBoundOn P n := trivial

theorem queryBoundOn_queryBind_iff (x : X) (k : Y x → OracleComp Y α) (n : ℕ) :
    (OracleComp.queryBind x k).QueryBoundOn P n ↔
      ∀ y, (P x → ∃ m, n = m + 1 ∧ (k y).QueryBoundOn P m) ∧ (¬ P x → (k y).QueryBoundOn P n) :=
  Iff.rfl

/-- A query in `P` followed by `k` meets the bound `n + 1` when every `k y` meets `n`. -/
theorem queryBoundOn_queryBind_of_mem {x : X} (hx : P x) {k : Y x → OracleComp Y α} {n : ℕ}
    (h : ∀ y, (k y).QueryBoundOn P n) : (OracleComp.queryBind x k).QueryBoundOn P (n + 1) :=
  fun y => ⟨fun _ => ⟨n, rfl, h y⟩, fun hn => absurd hx hn⟩

/-- A query outside `P` followed by `k` meets the bound `n` when every `k y` does. -/
theorem queryBoundOn_queryBind_of_not {x : X} (hx : ¬ P x) {k : Y x → OracleComp Y α} {n : ℕ}
    (h : ∀ y, (k y).QueryBoundOn P n) : (OracleComp.queryBind x k).QueryBoundOn P n :=
  fun y => ⟨fun hp => absurd hp hx, fun _ => h y⟩

/-- A count of the queries in `P` can be raised. -/
theorem QueryBoundOn.mono {c : OracleComp Y α} {n m : ℕ} (h : c.QueryBoundOn P n)
    (hnm : n ≤ m) : c.QueryBoundOn P m := by
  induction c generalizing n m with
  | pure a => trivial
  | queryBind x k ih =>
    intro y
    refine ⟨fun hx => ?_, fun hx => ih y ((h y).2 hx) hnm⟩
    obtain ⟨n', rfl, hn'⟩ := (h y).1 hx
    exact ⟨m - 1, by omega, ih y hn' (by omega)⟩

/-- A bound on all queries bounds the queries in `P`. -/
theorem QueryBound.queryBoundOn {c : OracleComp Y α} {n : ℕ} (h : c.QueryBound n) :
    c.QueryBoundOn P n := by
  induction c generalizing n with
  | pure a => trivial
  | queryBind x k ih =>
    cases n with
    | zero => exact absurd h (queryBound_queryBind_zero x k)
    | succ n =>
      intro y
      exact ⟨fun _ => ⟨n, rfl, ih y (h y)⟩, fun _ => (ih y (h y)).mono (Nat.le_succ n)⟩

/-- Counts of the queries in `P` add along `bind`. -/
theorem QueryBoundOn.bind {c : OracleComp Y α} {g : α → OracleComp Y β} {n m : ℕ}
    (hc : c.QueryBoundOn P n) (hg : ∀ a, (g a).QueryBoundOn P m) :
    (c.bind g).QueryBoundOn P (n + m) := by
  induction c generalizing n with
  | pure a => exact (hg a).mono (Nat.le_add_left m n)
  | queryBind x k ih =>
    intro y
    refine ⟨fun hx => ?_, fun hx => ih y ((hc y).2 hx)⟩
    obtain ⟨n', rfl, hn'⟩ := (hc y).1 hx
    exact ⟨n' + m, by omega, ih y hn'⟩

/-- A single query outside `P` makes no query in `P`. -/
theorem queryBoundOn_query_of_not {x : X} (hx : ¬ P x) :
    (query x : OracleComp Y (Y x)).QueryBoundOn P 0 :=
  queryBoundOn_queryBind_of_not hx fun _ => trivial

/-- A count of the queries in `P` bounds the queries of any kind contained in `P`. -/
theorem QueryBoundOn.of_imp {P' : X → Prop} {c : OracleComp Y α} {n : ℕ} (h : c.QueryBoundOn P n)
    (himp : ∀ x, P' x → P x) : c.QueryBoundOn P' n := by
  induction c generalizing n with
  | pure a => trivial
  | queryBind x k ih =>
    intro y
    by_cases hx : P x
    · obtain ⟨n', rfl, hn'⟩ := (h y).1 hx
      exact ⟨fun _ => ⟨n', rfl, ih y hn'⟩, fun _ => (ih y hn').mono (Nat.le_succ n')⟩
    · have hx' : ¬ P' x := fun h' => hx (himp x h')
      exact ⟨fun h' => absurd h' hx', fun _ => ih y ((h y).2 hx)⟩

end OracleComp

/-! ## Simulations and coordinates -/

namespace OracleComp

variable {X X' : Type} {Y : X → Type} {Y' : X' → Type} {σ α : Type}

/-- **Count of a kind of queries of a simulation.** If every simulated query costs at most `k`
real queries in `P`, a computation with at most `n` queries is simulated with at most `n * k`. -/
theorem queryBoundOn_simulate {P : X' → Prop} {sim : σ → (x : X) → OracleComp Y' (Y x × σ)}
    {k : ℕ} (hsim : ∀ s x, (sim s x).QueryBoundOn P k) :
    ∀ (c : OracleComp Y α) (n : ℕ) (s : σ), c.QueryBound n →
      (simulate sim c s).QueryBoundOn P (n * k)
  | .pure _, _, _, _ => trivial
  | .queryBind _ _, 0, _, h => h.elim
  | .queryBind x kq, n + 1, s, h => by
    rw [simulate_queryBind, Nat.succ_mul, Nat.add_comm]
    exact (hsim s x).bind fun p => queryBoundOn_simulate hsim (kq p.1) n p.2 (h p.1)

theorem queryBoundOn_memo [DecidableEq X] {P : X' → Prop}
    {step : σ → Log Y → (x : X) → OracleComp Y' (Y x × σ)} {k : ℕ}
    (h : ∀ s l x, (step s l x).QueryBoundOn P k) (p : σ × Log Y) (x : X) :
    (memo step p x).QueryBoundOn P k := by
  obtain ⟨s, l⟩ := p
  cases hx : l.dlookup x with
  | some y => rw [memo_of_lookup step hx]; trivial
  | none =>
    rw [memo_of_fresh step hx]
    exact ((h s l x).bind fun _ => queryBoundOn_pure _ 0).mono le_rfl

variable {n : X' → ℕ} {B : (x : X') → Fin (n x) → Type}

/-- **Count of a kind of queries of `merge`.** A coordinate query `⟨x, i⟩` becomes the query `x`
of the original oracle, so a computation with at most `m` coordinate queries of queries in `P`
makes at most `m` queries in `P`. -/
theorem queryBoundOn_merge {P : X' → Prop} (e : ∀ x, Y' x ≃ ∀ i, B x i) :
    ∀ (c : OracleComp (SplitAns B) α) (m : ℕ),
      c.QueryBoundOn (fun p => P p.1) m → (merge e c).QueryBoundOn P m
  | .pure _, _, _ => trivial
  | .queryBind p k, m, h => fun y =>
    ⟨fun hx => by
      obtain ⟨m', rfl, hm'⟩ := (h (e p.1 y p.2)).1 hx
      exact ⟨m', rfl, queryBoundOn_merge e _ m' hm'⟩,
     fun hx => queryBoundOn_merge e _ m ((h (e p.1 y p.2)).2 hx)⟩

end OracleComp

/-! ## The bad-event theorem for queries of one kind -/

section Bound

open OracleComp

universe u v w

variable {X : Type u} {Y : X → Type v} {α : Type w}
  [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]

/-- **The bad-event theorem, counting the queries in `P`.** Suppose no answer to a query outside
`P` is bad, and for every log `l` and every query `x` in `P` not in `l`, at most a fraction `ε` of
the answers to `x` is bad with respect to `l`. Then a computation that makes at most `n` queries
in `P`, run from the log `l`, samples an entry that is bad with respect to the entries before it
with probability at most `n * ε`. -/
theorem prob_hasBadFrom_le_on {P : X → Prop} {bad : Log Y → (x : X) → Y x → Prop} {ε : ℝ}
    (hε : 0 ≤ ε) (hout : ∀ (l : Log Y) (x : X) (y : Y x), ¬ P x → ¬ bad l x y)
    (hbad : ∀ (l : Log Y) (x : X), l.dlookup x = none → P x → FractionLE (bad l x) ε)
    {c : OracleComp Y α} {n : ℕ} (hc : c.QueryBoundOn P n) (l : Log Y) :
    prob (fun _ l' => HasBadFrom bad l.length l') c l ≤ n * ε := by
  classical
  induction c generalizing l n with
  | pure a =>
    rw [prob_pure, ite_eq_right (not_hasBadFrom_of_length_le le_rfl)]
    positivity
  | queryBind x k ih =>
    have hcard : (0 : ℝ) < Fintype.card (Y x) := Nat.cast_pos.mpr Fintype.card_pos
    -- Bound for the run after a fresh answer `y`: the new entry is bad, or a later one is.
    have hstep : ∀ (y : Y x) (m : ℕ), (k y).QueryBoundOn P m →
        prob (fun _ l' => HasBadFrom bad l.length l') (k y) (l ++ [⟨x, y⟩])
          ≤ (if bad l x y then 1 else 0) + m * ε := by
      intro y m hm
      by_cases hb : bad l x y
      · rw [ite_eq_left hb]
        exact (prob_le_one _ _ _).trans (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right hb, zero_add]
        refine le_trans (prob_mono_of_outcome fun a l' ha h => ?_)
          ((ih y hm (l ++ [⟨x, y⟩])).trans le_rfl)
        obtain ⟨t, rfl⟩ := ha.prefix
        rw [List.append_assoc, List.singleton_append] at h ⊢
        rw [List.length_append, List.length_singleton]
        exact (hasBadFrom_length_cons h).resolve_left hb
    by_cases hx : P x
    · obtain ⟨m, rfl, -⟩ := (hc (Classical.ofNonempty)).1 hx
      have hk : ∀ y, (k y).QueryBoundOn P m := fun y => by
        obtain ⟨m', hm', hk⟩ := (hc y).1 hx
        rwa [Nat.succ_inj.mp hm']
      cases hl : l.dlookup x with
      | some y =>
        rw [prob_queryBind_of_lookup hl]
        refine (ih y (hk y) l).trans ?_
        push_cast
        linarith
      | none =>
        rw [prob_queryBind_of_fresh hl, div_le_iff₀ hcard]
        calc ∑ y, prob (fun _ l' => HasBadFrom bad l.length l') (k y) (l ++ [⟨x, y⟩])
            ≤ ∑ y, ((if bad l x y then 1 else 0) + m * ε) :=
              Finset.sum_le_sum fun y _ => hstep y m (hk y)
          _ = (∑ y, if bad l x y then (1 : ℝ) else 0) + Fintype.card (Y x) * (m * ε) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ε * Fintype.card (Y x) + Fintype.card (Y x) * (m * ε) :=
            add_le_add_left (hbad l x hl hx).sum_ite_le _
          _ = ((m + 1 : ℕ) * ε) * Fintype.card (Y x) := by push_cast; ring
    · have hk : ∀ y, (k y).QueryBoundOn P n := fun y => (hc y).2 hx
      cases hl : l.dlookup x with
      | some y =>
        rw [prob_queryBind_of_lookup hl]
        exact ih y (hk y) l
      | none =>
        rw [prob_queryBind_of_fresh hl, div_le_iff₀ hcard]
        calc ∑ y, prob (fun _ l' => HasBadFrom bad l.length l') (k y) (l ++ [⟨x, y⟩])
            ≤ ∑ _y : Y x, (n * ε) := Finset.sum_le_sum fun y _ => by
              have h := hstep y n (hk y)
              rwa [ite_eq_right (hout l x y hx), zero_add] at h
          _ = (n * ε) * Fintype.card (Y x) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **The bad-event theorem counting the queries in `P`, from the empty log.** -/
theorem prob_hasBad_le_on {P : X → Prop} {bad : Log Y → (x : X) → Y x → Prop} {ε : ℝ}
    (hε : 0 ≤ ε) (hout : ∀ (l : Log Y) (x : X) (y : Y x), ¬ P x → ¬ bad l x y)
    (hbad : ∀ (l : Log Y) (x : X), l.dlookup x = none → P x → FractionLE (bad l x) ε)
    {c : OracleComp Y α} {n : ℕ} (hc : c.QueryBoundOn P n) :
    prob (fun _ l' => HasBad bad l') c [] ≤ n * ε :=
  prob_hasBadFrom_le_on hε hout hbad hc []

end Bound

end Cryptix.CertiFRI.Oracle
